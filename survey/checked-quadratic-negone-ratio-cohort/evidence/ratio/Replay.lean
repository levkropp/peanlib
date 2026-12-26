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
v n4
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n5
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
s 27
v n3
= 28 29
= 2 0
= 11 0
imp 31 32
+ 1 3
= 34 2
imp 35 7
all 36
imp 37 7
s 11
+ 39 3
= 40 2
imp 41 7
all 42
imp 43 7
* 2 27
+ 45 3
= 46 5
imp 47 7
imp 44 48
imp 49 7
imp 50 7
all 51
imp 52 7
imp 38 53
imp 54 7
imp 33 55
imp 56 7
* 1 11
s 58
= 4 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 1
= 27 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
+ 28 3
v n6
= 73 74
imp 75 7
all 76
imp 77 7
* 28 29
s 79
= 40 80
imp 81 7
all 82
imp 83 7
* 3 80
+ 85 11
= 5 86
imp 87 7
all 88
imp 89 7
imp 90 7
imp 84 91
imp 92 7
v n7
* 11 94
s 95
+ 96 3
s 28
* 98 29
s 99
= 97 100
imp 101 7
all 102
imp 103 7
* 3 100
+ 105 95
= 5 106
imp 107 7
all 108
imp 109 7
imp 110 7
imp 104 111
imp 112 7
imp 93 113
imp 78 114
all 115
all 116
s 29
+ 118 3
s 5
* 120 11
s 121
= 119 122
imp 123 7
all 124
imp 125 7
* 3 122
+ 127 29
= 27 128
imp 129 7
all 130
imp 131 7
imp 132 7
imp 126 133
imp 134 7
imp 135 7
imp 117 136
imp 137 7
imp 138 7
imp 72 139
imp 140 7
imp 141 7
all 142
imp 143 7
imp 144 7
all 145
imp 146 7
* 27 27
* 74 11
+ 148 149
* 74 3
+ 13 151
= 150 152
imp 153 7
all 154
imp 155 7
imp 156 7
all 157
imp 158 7
imp 159 7
all 160
imp 161 7
s 2
s 163
* 164 11
+ 13 165
* 164 3
+ 163 167
= 166 168
imp 169 7
all 170
imp 171 7
imp 172 7
all 173
imp 174 7
imp 175 7
imp 162 176
imp 176 162
imp 178 7
imp 177 179
imp 180 7
imp 147 181
imp 57 182
imp 30 183
imp 26 184
all 185
all 186
all 187
all 188
= 4 74
imp 190 7
all 191
imp 192 7
= 12 94
imp 194 7
all 195
imp 196 7
= 3 74
imp 19 198
imp 197 199
all 200
imp 201 7
imp 193 202
imp 203 7
= 120 13
= 29 0
imp 31 206
* 2 5
+ 208 3
= 209 74
imp 210 7
imp 44 211
imp 212 7
imp 213 7
all 214
imp 215 7
imp 38 216
imp 217 7
imp 207 218
imp 219 7
v n8
= 73 221
imp 222 7
all 223
imp 224 7
v n9
* 11 226
s 227
+ 228 3
= 229 100
imp 230 7
all 231
imp 232 7
+ 105 227
= 5 234
imp 235 7
all 236
imp 237 7
imp 238 7
imp 233 239
imp 240 7
imp 93 241
imp 225 242
all 243
all 244
s 13
+ 246 3
s 74
* 248 11
s 249
= 247 250
imp 251 7
all 252
imp 253 7
* 3 250
+ 255 13
= 27 256
imp 257 7
all 258
imp 259 7
imp 260 7
imp 254 261
imp 262 7
imp 263 7
imp 245 264
imp 265 7
imp 266 7
imp 72 267
imp 268 7
imp 269 7
all 270
imp 271 7
imp 272 7
all 273
imp 274 7
* 94 11
+ 27 276
* 94 3
+ 0 278
= 277 279
imp 280 7
all 281
imp 282 7
imp 283 7
all 284
imp 285 7
imp 286 7
* 29 29
+ 288 148
+ 289 276
= 290 279
imp 291 7
all 292
imp 293 7
imp 294 7
all 295
imp 296 7
+ 94 165
= 298 168
imp 299 7
all 300
imp 301 7
imp 302 7
all 303
imp 304 7
imp 305 7
imp 297 306
imp 287 307
imp 275 308
imp 220 309
imp 205 310
imp 204 311
all 312
all 313
all 314
all 315
all 316
all 317
imp 189 318"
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
+ 51 1
= 226 5
imp 227 89
all 228
imp 229 89
= 25 69
imp 231 89
all 232
imp 233 89
imp 230 234
all 235
all 236
= 70 5
imp 238 89
all 239
imp 240 89
imp 202 118
imp 241 242
all 243
all 244
= 48 5
imp 246 89
all 247
imp 248 89
imp 249 201
all 250
= 59 17
imp 252 89
all 253
imp 254 89
imp 255 114
imp 241 256
all 257
all 258
= 70 137
imp 260 89
all 261
imp 262 89
= 70 122
imp 264 89
all 265
imp 266 89
v n5
= 59 268
imp 269 89
all 270
imp 271 89
= 59 137
imp 273 89
all 274
imp 275 89
= 59 122
imp 277 89
all 278
imp 279 89
imp 276 280
imp 272 281
all 282
imp 283 89
imp 267 284
imp 285 89
imp 286 89
imp 263 287
imp 288 89
imp 276 255
imp 272 290
all 291
imp 292 89
imp 280 293
imp 294 89
imp 295 89
imp 276 296
imp 297 89
imp 298 114
imp 289 299
all 300
all 301
all 302
all 303
= 8 0
imp 305 89
all 306
imp 307 89
imp 308 201
all 309
imp 255 255
imp 102 311
all 312
imp 313 89
imp 92 314
imp 315 89
imp 316 89
imp 102 317
imp 318 89
all 319
imp 230 207
all 321
= 226 6
imp 323 89
all 324
imp 325 89
all 326
s 122
= 7 328
imp 329 89
all 330
imp 331 89
* 328 1
+ 333 5
= 334 17
imp 335 89
all 336
imp 337 89
imp 338 89
imp 332 339
imp 340 89
imp 341 89
all 342
imp 343 89
all 344
all 345
= 7 122
imp 347 89
all 348
imp 349 89
+ 69 1
= 351 122
imp 352 89
imp 350 353
imp 354 89
imp 355 89
all 356
imp 357 89
imp 358 89
all 359
imp 360 89
imp 230 361
all 362
all 363
= 17 0
= 1 122
imp 365 366
= 226 122
imp 368 89
all 369
imp 370 89
* 122 1
+ 372 5
= 373 137
imp 374 89
all 375
imp 376 89
imp 377 89
imp 350 378
imp 379 89
imp 371 380
imp 381 89
imp 367 382
imp 383 89
imp 355 384
all 385
all 386
all 387
all 388
= 5 0
= 1 17
imp 390 391
= 226 17
imp 393 89
all 394
imp 395 89
= 7 17
imp 397 89
all 398
imp 399 89
+ 70 5
= 401 122
imp 402 89
all 403
imp 404 89
imp 405 89
imp 400 406
imp 407 89
imp 396 408
imp 409 89
imp 392 410
imp 411 89
imp 412 89
all 413
imp 414 89
all 415
all 416
imp 183 118
all 418
all 419
= 372 17
imp 421 89
all 422
imp 423 89
= 372 18
imp 425 89
all 426
imp 427 89
= 372 5
imp 429 89
all 430
imp 431 89
imp 428 432
imp 424 433
all 434
all 435
all 436
imp 428 424
imp 432 438
all 439
all 440
all 441
+ 17 158
+ 0 372
= 443 444
imp 445 89
all 446
imp 447 89
imp 448 89
all 449
imp 450 89
imp 451 241
all 452
all 453
* 268 5
+ 137 455
* 268 1
+ 122 457
= 456 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
+ 122 455
+ 17 457
= 466 467
imp 468 89
all 469
imp 470 89
imp 471 89
all 472
imp 473 89
= 456 467
imp 475 89
all 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 474 481
imp 465 482
all 483
all 484
all 485
all 486
* 137 5
+ 122 488
* 137 1
+ 17 490
= 489 491
imp 492 89
all 493
imp 494 89
imp 495 89
all 496
imp 497 89
+ 17 488
+ 122 490
= 499 500
imp 501 89
all 502
imp 503 89
imp 504 89
all 505
imp 506 89
imp 498 507
all 508
all 509
all 510
= 490 122
imp 512 89
all 513
imp 514 89
imp 498 474
imp 515 516
all 517
all 518
all 519
all 520
imp 241 451
all 522
all 523
imp 272 255
imp 276 525
all 526
imp 527 89
imp 276 528
imp 529 89
imp 530 89
imp 280 531
imp 532 89
imp 280 525
all 534
imp 535 89
imp 276 536
imp 537 89
imp 538 89
imp 255 539
imp 540 89
imp 533 541
imp 465 542
all 543
all 544
all 545
all 546
imp 365 390
= 7 137
imp 549 89
all 550
imp 551 89
* 122 17
+ 553 1
= 554 137
imp 555 89
imp 552 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 371 561
imp 562 89
imp 548 563
imp 564 89
imp 355 565
all 566
all 567
all 568
all 569
imp 390 201
imp 396 358
imp 572 89
imp 571 573
imp 574 89
imp 575 89
all 576
imp 577 89
all 578
all 579
imp 210 400
all 581
all 582
s 137
+ 584 1
s 268
= 585 586
imp 587 89
all 588
imp 589 89
* 584 5
+ 591 122
= 592 268
* 584 1
+ 594 17
= 595 268
imp 596 214
imp 593 597
imp 590 598
all 599
all 600
all 601
all 602
all 603
all 604
+ 328 1
= 606 268
imp 607 89
all 608
imp 609 89
* 137 122
+ 611 17
= 612 268
imp 613 89
imp 610 614
imp 615 89
= 7 268
imp 617 89
all 618
imp 619 89
+ 488 1
= 621 268
imp 622 89
imp 620 623
imp 624 89
= 122 5
= 17 1
imp 627 89
imp 626 628
imp 629 89
imp 625 630
imp 616 631
all 632
all 633
all 634
all 635
all 636
all 637
imp 384 355
imp 565 639
imp 371 640
all 641
all 642
all 643
all 644
imp 384 352
imp 565 646
all 647
all 648
all 649
all 650
+ 137 372
= 443 652
imp 653 89
all 654
imp 655 89
imp 656 89
all 657
imp 658 89
imp 412 659
all 660
all 661
all 662
imp 280 255
imp 276 664
all 665
imp 666 89
imp 255 667
imp 668 89
imp 669 89
imp 280 670
imp 671 89
imp 280 290
all 673
imp 674 89
imp 280 675
imp 676 89
imp 677 89
imp 255 678
imp 679 89
imp 672 680
all 681
all 682
all 683
v n8
* 685 268
+ 686 137
v n7
= 687 688
* 685 17
+ 611 690
* 685 1
+ 488 692
v n6
+ 693 694
= 691 695
+ 17 455
* 685 697
* 688 122
+ 698 699
* 268 122
+ 1 701
* 685 702
* 688 5
+ 703 704
+ 705 694
= 700 706
imp 696 707
imp 689 708
all 709
all 710
all 711
all 712
all 713
all 714
all 715
all 716
all 717
= 123 137
imp 719 89
all 720
imp 721 89
* 694 122
* 268 17
+ 723 724
* 694 5
+ 726 457
+ 727 137
= 725 728
imp 729 89
all 730
imp 731 89
imp 732 89
all 733
imp 734 89
imp 735 89
all 736
imp 737 89
imp 738 89
all 739
imp 740 89
imp 672 741
imp 722 742
all 743
all 744
all 745
all 746
all 742
all 748
all 749
+ 724 488
= 751 500
imp 752 89
all 753
imp 754 89
imp 755 89
all 756
imp 757 89
imp 758 89
all 759
imp 760 89
imp 396 761
imp 672 762
all 763
all 764
all 765
* 17 137
+ 767 455
* 17 122
+ 769 457
= 768 770
imp 771 89
all 772
imp 773 89
imp 774 89
all 775
imp 776 89
imp 465 777
all 778
all 779
all 780
all 781
+ 156 455
+ 553 457
= 783 784
imp 785 89
all 786
imp 787 89
imp 788 89
all 789
imp 790 89
imp 465 791
all 792
all 793
all 794
all 795
* 694 17
+ 797 455
= 798 458
imp 799 89
all 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 805 89
imp 552 806
imp 807 89
imp 808 89
all 809
imp 810 89
imp 371 811
imp 241 812
imp 289 813
all 814
all 815
all 816
all 817
imp 114 241
all 819
all 820
= 1 51
imp 255 822
imp 280 823
all 824
= 55 17
imp 826 89
all 827
imp 828 89
= 59 51
imp 830 89
all 831
imp 832 89
imp 255 833
imp 280 834
all 835
imp 836 89
imp 97 837
imp 838 89
imp 839 89
imp 829 840
imp 841 89
imp 825 842
all 843
all 844
imp 280 822
imp 255 846
all 847
imp 825 848
all 849
all 850
s 51
+ 852 1
= 853 17
imp 854 89
all 855
imp 856 89
imp 822 89
imp 858 391
imp 280 859
all 860
imp 861 89
imp 857 862
imp 863 89
imp 241 89
imp 825 865
imp 865 825
imp 867 89
imp 866 868
imp 869 89
imp 864 870
all 871
all 872
+ 143 455
+ 122 17
+ 875 457
= 874 876
imp 877 89
all 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 465
all 884
all 885
all 886
all 887
= 178 122
* 122 122
* 17 17
+ 890 891
+ 892 455
+ 0 457
= 893 894
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
+ 890 455
* 137 891
+ 903 457
= 902 904
imp 905 89
all 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 901 911
imp 889 912
all 913
all 914
all 915
all 916
+ 268 726
* 694 1
+ 137 919
= 918 920
imp 921 89
all 922
imp 923 89
imp 924 89
all 925
imp 926 89
+ 122 726
+ 17 919
= 928 929
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
+ 701 726
+ 156 919
= 937 938
imp 939 89
all 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 936 945
imp 927 946
all 947
all 948
all 949
all 950
all 951
= 853 137
imp 953 89
all 954
imp 955 89
= 1 137
imp 858 957
imp 272 958
all 959
imp 960 89
imp 956 961
imp 962 89
= 697 894
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 970 89
+ 891 726
+ 268 919
= 972 973
imp 974 89
all 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 901 983
imp 971 984
imp 889 985
imp 963 986
all 987
all 988
all 989
all 990
* 685 5
+ 891 992
+ 688 692
= 993 994
imp 995 89
all 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
s 852
s 1005
* 1006 5
+ 688 1007
* 1006 1
+ 1005 1009
= 1008 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1004 1018
imp 1018 1004
imp 1020 89
imp 1019 1021
* 51 5
s 1023
= 853 1024
imp 1025 89
all 1026
imp 1027 89
* 1 1024
+ 1029 51
= 17 1030
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
imp 1028 1035
imp 1036 89
= 179 685
imp 1038 89
all 1039
imp 1040 89
* 178 122
s 1042
= 7 1043
imp 1044 89
all 1045
imp 1046 89
* 1 1043
+ 1048 5
= 137 1049
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 1047 1054
imp 1055 89
v n9
* 5 1057
s 1058
+ 1059 1
s 178
* 1061 122
s 1062
= 1060 1063
imp 1064 89
all 1065
imp 1066 89
* 1 1063
+ 1068 1058
= 137 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1067 1074
imp 1075 89
imp 1056 1076
imp 1041 1077
all 1078
all 1079
+ 586 1
s 694
* 1082 5
s 1083
= 1081 1084
imp 1085 89
all 1086
imp 1087 89
* 1 1084
+ 1089 268
= 17 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1088 1095
imp 1096 89
imp 1097 89
imp 1080 1098
imp 1099 89
imp 1100 89
imp 1037 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
= 852 0
= 122 0
imp 1110 1111
= 226 852
imp 1113 89
all 1114
imp 1115 89
= 7 852
imp 1117 89
all 1118
imp 1119 89
* 852 137
+ 1121 1
= 1122 694
imp 1123 89
imp 1120 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 1116 1129
imp 1130 89
imp 1112 1131
imp 1132 89
= 584 268
= 853 694
imp 1135 89
all 1136
imp 1137 89
= 59 688
imp 1139 89
all 1140
imp 1141 89
= 1 694
imp 858 1143
imp 1142 1144
all 1145
imp 1146 89
imp 1138 1147
imp 1148 89
= 853 688
imp 1150 89
all 1151
imp 1152 89
= 59 685
imp 1154 89
all 1155
imp 1156 89
= 1 688
imp 858 1158
imp 1157 1159
all 1160
imp 1161 89
imp 1153 1162
imp 1163 89
= 586 694
= 137 0
imp 1110 1166
* 852 268
+ 1168 1
= 1169 688
imp 1170 89
imp 1120 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1116 1176
imp 1177 89
imp 1167 1178
imp 1179 89
= 179 1057
imp 1181 89
all 1182
imp 1183 89
v n10
* 5 1185
s 1186
+ 1187 1
= 1188 1063
imp 1189 89
all 1190
imp 1191 89
+ 1068 1186
= 137 1193
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
imp 1192 1198
imp 1199 89
imp 1056 1200
imp 1184 1201
all 1202
all 1203
s 688
* 1205 5
s 1206
= 606 1207
imp 1208 89
all 1209
imp 1210 89
* 1 1207
+ 1212 122
= 17 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1211 1218
imp 1219 89
imp 1220 89
imp 1204 1221
imp 1222 89
imp 1223 89
imp 1037 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
* 1057 5
+ 891 1233
* 1057 1
+ 685 1235
= 1234 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
+ 685 1007
= 1247 1010
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1246 1255
imp 1255 1246
imp 1257 89
imp 1256 1258
imp 1259 89
imp 1232 1260
imp 1180 1261
imp 1165 1262
imp 1164 1263
= 853 685
imp 1265 89
all 1266
imp 1267 89
= 59 1057
imp 1269 89
all 1270
imp 1271 89
= 1 685
imp 858 1273
imp 1272 1274
all 1275
imp 1276 89
imp 1268 1277
imp 1278 89
= 1082 688
imp 1110 390
* 852 17
+ 1282 1
= 1283 685
imp 1284 89
imp 1120 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1116 1290
imp 1291 89
imp 1281 1292
imp 1293 89
= 179 694
imp 1295 89
all 1296
imp 1297 89
v n11
* 5 1299
s 1300
+ 1301 1
= 1302 1063
imp 1303 89
all 1304
imp 1305 89
+ 1068 1300
= 137 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1056 1314
imp 1298 1315
all 1316
all 1317
s 591
= 606 1319
imp 1320 89
all 1321
imp 1322 89
* 1 1319
+ 1324 122
= 17 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
imp 1323 1330
imp 1331 89
imp 1332 89
imp 1318 1333
imp 1334 89
imp 1335 89
imp 1037 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
* 1185 5
+ 891 1345
* 1185 1
+ 1057 1347
= 1346 1348
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
+ 1057 1007
= 1359 1010
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1358 1367
imp 1367 1358
imp 1369 89
imp 1368 1370
imp 1371 89
imp 1344 1372
imp 1294 1373
imp 1280 1374
imp 1279 1375
all 1376
= 853 1057
imp 1378 89
all 1379
imp 1380 89
= 59 1185
imp 1382 89
all 1383
imp 1384 89
= 1 1057
imp 858 1386
imp 1385 1387
all 1388
imp 1389 89
imp 1381 1390
imp 1391 89
= 178 685
= 1283 1057
imp 1394 89
imp 1120 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1116 1400
imp 1401 89
imp 1281 1402
imp 1403 89
* 5 688
s 1405
+ 1406 1
= 1407 1063
imp 1408 89
all 1409
imp 1410 89
+ 1068 1405
= 137 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 1411 1417
imp 1418 89
imp 1056 1419
imp 1298 1420
all 1421
all 1422
imp 1423 1333
imp 1424 89
imp 1425 89
imp 1037 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
* 1299 5
+ 891 1435
* 1299 1
+ 268 1437
= 1436 1438
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
+ 1185 1007
= 1449 1010
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 1448 1457
imp 1457 1448
imp 1459 89
imp 1458 1460
imp 1461 89
imp 1434 1462
imp 1404 1463
imp 1393 1464
imp 1392 1465
all 1466
all 1467
= 1283 137
imp 1469 89
imp 1120 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1116 1475
imp 1476 89
imp 1281 1477
imp 1478 89
+ 268 1007
= 1480 1010
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 983 1488
imp 1488 983
imp 1490 89
imp 1489 1491
imp 1492 89
imp 1434 1493
imp 1479 1494
imp 889 1495
imp 963 1496
all 1497
all 1498
all 1499
hyp
spec 1500 268 1501
spec 1468 137 1502
spec 1377 122 1503
spec 1264 17 1504
mp 1149 1505 1501
mp 1134 1506 1501
mp 1133 1507 1501
mp 1109 1508 1501
mp 1019 1501 1501
intro 1510
intro 1511
mp 1022 1509 1512
intro 1513
dne 1514
+ 892 704
* 688 1
+ 0 1517
= 1516 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
+ 17 704
= 1526 1518
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
+ 17 992
+ 0 692
= 1535 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
* 137 137
+ 1545 891
+ 1546 992
= 1547 1536
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1554 1246
imp 1544 1555
imp 1165 1556
imp 1164 1557
+ 17 1233
+ 0 1235
= 1559 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
+ 892 1233
= 1569 1560
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 1358
imp 1568 1577
imp 1280 1578
imp 1279 1579
all 1580
+ 17 1345
+ 0 1347
= 1582 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
+ 892 1345
= 1592 1583
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1599 1448
imp 1591 1600
imp 1393 1601
imp 1392 1602
all 1603
all 1604
spec 990 268 1501
spec 1605 137 1606
spec 1581 5 1607
spec 1558 1 1608
mp 1149 1609 1501
mp 1134 1610 1501
mp 1534 1611 1501
mp 1525 1612 1501
mp 1004 1515 1613
intro 1614
intro 1615
intro 1616
intro 1617
intro 1618
intro 1619
gen 1620
gen 1621
gen 1622
gen 1623
gen 1624
gen 1625
intro 1626
intro 1627
+ 553 726
+ 51 919
= 1629 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 620 1638
imp 1639 89
imp 1640 89
all 1641
= 226 137
imp 1643 89
all 1644
imp 1645 89
= 55 51
imp 1647 89
all 1648
imp 1649 89
= 55 137
imp 1651 89
all 1652
imp 1653 89
imp 272 833
imp 255 1655
all 1656
imp 1657 89
imp 1654 1658
imp 1659 89
imp 1660 89
imp 97 1661
imp 1662 89
= 55 268
imp 1664 89
all 1665
imp 1666 89
= 59 694
imp 1668 89
all 1669
imp 1670 89
imp 1671 833
imp 280 1672
all 1673
imp 1674 89
imp 1667 1675
imp 1676 89
imp 1677 89
imp 829 1678
imp 1679 89
= 226 268
imp 1681 89
all 1682
imp 1683 89
= 7 694
imp 1685 89
all 1686
imp 1687 89
+ 156 704
+ 122 1517
= 1689 1690
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1688 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1684 1703
imp 97 1704
imp 1680 1705
= 70 694
imp 1707 89
all 1708
imp 1709 89
imp 1142 280
imp 276 1711
all 1712
imp 1713 89
imp 1710 1714
imp 1715 89
imp 1716 89
imp 267 1717
imp 1718 89
= 226 694
imp 1720 89
all 1721
imp 1722 89
= 7 688
imp 1724 89
all 1725
imp 1726 89
+ 724 992
+ 122 692
= 1728 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1727 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1723 1742
imp 241 1743
imp 1719 1744
all 1745
spec 817 1 1501
spec 816 122 1747
spec 1746 51 1748
spec 1706 51 1749
imp 272 822
imp 255 1751
all 1752
spec 844 1 1501
spec 843 122 1754
imp 272 823
all 1756
imp 1671 823
all 1758
imp 1671 822
imp 255 1760
all 1761
imp 1759 1762
spec 850 122 1501
spec 1763 1 1764
= 490 5
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 1757 1770
imp 1770 1757
imp 1772 89
imp 1771 1773
= 853 268
imp 1775 89
all 1776
imp 1777 89
= 1 268
imp 858 1779
imp 1671 1780
all 1781
imp 1782 89
imp 1778 1783
imp 1784 89
= 457 5
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1759 1790
imp 1790 1759
imp 1792 89
imp 1791 1793
imp 1794 89
imp 1785 1795
spec 872 122 1501
spec 1796 1 1797
mp 963 1798 1501
mp 1772 1501 1501
intro 1800
intro 1801
mp 1774 1799 1802
intro 1803
dne 1804
+ 17 726
+ 0 919
= 1806 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1789 1814
spec 523 122 1501
spec 1815 1 1816
mp 1769 1817 1501
mp 970 1501 1818
intro 1819
mp 1770 1805 1820
mp 1757 1765 1821
mp 1753 1755 1822
mp 1663 1750 1823
spec 97 51 1501
mp 1650 1824 1825
= 853 5
imp 1827 89
all 1828
imp 1829 89
imp 1830 230
imp 1116 1831
imp 118 230
imp 396 1833
all 1834
spec 135 51 1501
spec 1835 852 1836
spec 1832 122 1837
= 2 51
imp 1839 89
all 1840
imp 1841 89
imp 112 326
spec 185 0 1501
spec 1843 51 1844
spec 112 51 1501
mp 1842 1845 1846
mp 1116 1838 1847
mp 956 1501 1501
intro 1849
intro 1850
mp 962 1501 1851
intro 1852
dne 1853
mp 956 1848 1854
mp 1646 1826 1855
+ 891 704
+ 694 1517
= 1857 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
* 156 156
+ 1869 726
= 1870 973
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
spec 1866 70 1501
* 553 553
* 268 1879
+ 1880 726
= 1881 973
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
+ 1880 919
= 1870 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
* 701 701
+ 1897 704
* 611 611
* 694 1899
+ 1900 1517
= 1898 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
+ 1900 704
+ 17 1517
= 1909 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
= 1898 1910
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1917 1924
imp 1908 1925
* 694 137
* 1927 1927
+ 1928 992
= 1929 1729
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
+ 122 992
+ 17 692
= 1937 1938
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
= 1929 1938
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1945 1952
imp 1936 1953
all 1954
* 59 59
* 122 1956
+ 137 1233
+ 122 1235
= 1958 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
+ 122 1233
+ 17 1235
= 1967 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
= 1958 1968
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1975 1982
imp 1966 1983
all 1984
all 1985
* 70 70
spec 486 137 1501
spec 1986 1987 1988
spec 1955 1957 1989
spec 1926 122 1990
* 5 5
* 122 1992
* 1 1
* 1993 1994
* 903 1992
= 1996 1
* 5 122
* 5 1998
* 1 1999
* 1 2000
* 69 69
* 137 2002
= 1 2003
= 2003 1
* 1 1992
* 1 2006
* 122 2007
* 5 891
* 5 2009
* 137 2010
= 2011 1
* 122 2006
* 1 2013
* 137 2009
* 5 2015
= 2016 59
= 2015 1
* 1 1993
* 5 903
= 2020 59
= 903 1
* 5 158
* 17 156
= 2024 70
* 1 137
= 490 2026
spec 66 122 1501
spec 2027 5 2028
refl 2023
law 2030
subst 2025 158 1998 2029 2031
* 1998 5
* 767 1
* 17 490
= 2034 2035
* 158 1
* 122 59
= 2037 2038
all 2039
spec 86 5 1501
spec 2040 122 2041
spec 2036 5 2042
* 158 5
* 156 17
* 1 17
= 2045 2046
refl 2044
law 2048
subst 2047 158 1998 2029 2049
= 1 2045
* 156 1
* 137 70
= 2052 2053
* 455 1
* 268 59
= 2055 2056
all 2057
spec 86 122 1501
spec 2058 5 2059
spec 2054 5 2060
subst 2051 2044 1993 2061 2049
subst 2022 2044 2033 2050 2062
subst 2022 2033 2023 2043 2063
subst 2022 2023 1999 2032 2064
refl 2019
law 2066
subst 2021 1993 1999 2065 2067
* 1 122
* 2069 1992
* 5 137
* 2071 1
* 5 490
= 2072 2073
spec 86 1 1501
spec 85 122 2075
spec 2074 1992 2076
* 372 1992
* 488 891
* 1 891
= 2079 2080
spec 2027 1 2028
refl 2078
law 2083
subst 2081 372 2069 2082 2084
= 1 2079
* 488 1
* 137 59
= 2087 2088
spec 2058 1 2059
spec 2089 1992 2090
subst 2086 2078 2013 2091 2084
subst 2018 2078 2070 2085 2092
subst 2018 2070 2019 2077 2093
subst 2018 2019 2000 2068 2094
refl 2014
law 2096
subst 2017 2013 2000 2095 2097
* 2069 2006
spec 2074 2006 2076
* 372 2006
* 488 2009
* 1 2009
= 2102 2103
refl 2101
law 2105
subst 2104 372 2069 2082 2106
= 1 2102
spec 2089 2006 2090
subst 2108 2101 2008 2109 2106
subst 2012 2101 2099 2107 2110
subst 2012 2099 2014 2100 2111
subst 2012 2014 2001 2098 2112
= 2003 490
= 2002 1
* 64 64
* 5 17
* 2117 2117
= 2118 1
* 5 64
* 1 2120
* 17 2117
* 5 2122
= 2123 59
= 2122 1
* 64 5
* 2117 1
* 5 70
= 2127 2128
spec 85 5 2075
spec 2129 5 2130
* 59 5
* 69 17
= 2133 2046
= 70 2046
spec 66 5 1501
spec 2135 1 2136
refl 2132
law 2138
subst 2134 59 64 2137 2139
= 1 2133
spec 2040 1 2041
spec 84 5 2142
subst 2141 2132 2120 2143 2139
subst 2125 2132 2126 2140 2144
subst 2125 2126 2006 2131 2145
refl 2121
law 2147
subst 2124 2120 2006 2146 2148
spec 2129 64 2130
subst 2119 2121 2007 2149 2150
* 64 59
* 2117 69
= 2153 2127
refl 2152
law 2155
subst 2154 59 64 2137 2156
* 1 69
= 2002 2158
refl 1956
law 2160
subst 2159 59 64 2137 2161
subst 2115 2152 2116 2157 2162
subst 2115 2116 2007 2151 2163
refl 1957
law 2165
subst 2114 1956 2007 2164 2166
subst 2005 2008 2001 2113 2167
subst 2004 1957 2001 2168 2166
* 1999 1994
* 17 767
* 2171 1992
= 2172 1
* 1 1998
* 1 2174
* 5 2175
* 5 767
* 5 2177
* 17 2178
= 2179 1
* 5 2174
* 1 2181
* 17 2177
* 5 2183
= 2184 59
= 2183 1
* 64 1998
spec 2129 1998 2130
* 59 1998
* 69 767
* 1 767
= 2190 2191
refl 2189
law 2193
subst 2192 59 64 2137 2194
= 1 2190
spec 84 1998 2142
subst 2196 2189 2181 2197 2194
subst 2186 2189 2187 2195 2198
subst 2186 2187 2000 2188 2199
refl 2182
law 2201
subst 2185 2181 2000 2200 2202
* 64 2174
spec 2129 2174 2130
* 59 2174
* 69 2177
* 1 2177
= 2207 2208
refl 2206
law 2210
subst 2209 59 64 2137 2211
= 1 2207
spec 84 2174 2142
subst 2213 2206 2176 2214 2211
subst 2180 2206 2204 2212 2215
subst 2180 2204 2182 2205 2216
subst 2180 2182 2001 2203 2217
* 1998 1994
* 5 2219
* 767 1992
* 17 2221
= 2222 70
= 2221 1
* 1 2069
* 5 2225
* 5 2071
* 17 2227
= 2228 1
* 5 2069
* 1 2230
* 17 2071
* 5 2232
= 2233 59
= 2232 1
* 64 122
spec 2129 122 2130
* 59 122
* 69 137
= 2239 2026
refl 2238
law 2241
subst 2240 59 64 2137 2242
= 1 2239
spec 84 122 2142
subst 2244 2238 2230 2245 2242
subst 2235 2238 2236 2243 2246
subst 2235 2236 2174 2237 2247
refl 2231
law 2249
subst 2234 2230 2174 2248 2250
* 64 2069
spec 2129 2069 2130
* 59 2069
* 69 2071
* 1 2071
= 2255 2256
refl 2254
law 2258
subst 2257 59 64 2137 2259
= 1 2255
spec 84 2069 2142
subst 2261 2254 2226 2262 2259
subst 2229 2254 2252 2260 2263
subst 2229 2252 2231 2253 2264
subst 2229 2231 2175 2251 2265
* 122 1994
* 5 2267
* 137 1992
* 17 2269
= 2270 70
= 2269 1
* 1 372
* 5 488
= 2274 59
refl 2273
law 2276
subst 2275 372 2069 2082 2277
* 2069 1
spec 2074 1 2076
* 372 1
* 488 5
= 2282 64
refl 2281
law 2284
subst 2283 372 2069 2082 2285
= 1 2282
spec 2089 1 2090
subst 2287 2281 2267 2288 2285
subst 2272 2281 2279 2286 2289
subst 2272 2279 2273 2280 2290
subst 2272 2273 2225 2278 2291
refl 2268
law 2293
subst 2271 2267 2225 2292 2294
spec 2036 1994 2042
subst 2224 2268 2226 2295 2296
subst 2224 2226 2175 2266 2297
refl 2220
law 2299
subst 2223 2219 2175 2298 2300
* 2171 1
* 17 2034
= 2302 2303
spec 2040 1998 2041
spec 2304 1994 2305
subst 2173 2220 2176 2301 2306
subst 2173 2176 2001 2218 2307
= 1996 2006
refl 1995
law 2310
subst 2309 1993 1999 2065 2311
subst 1997 2170 2001 2308 2312
subst 1997 2001 1957 2169 2313
* 694 1545
* 2315 890
+ 2316 1517
= 1526 2317
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
* 891 1994
* 890 1992
= 2326 1
* 1 2080
* 158 158
= 1 2329
= 2329 1
* 2046 2046
* 1998 1998
= 2333 1
* 17 2046
* 1 2335
* 122 1998
* 5 2337
= 2338 59
= 2337 1
* 2046 17
* 1998 1
* 5 372
= 2342 2343
spec 85 17 2075
spec 2344 17 2345
* 70 17
* 158 122
= 2348 2069
= 372 2069
spec 66 17 1501
spec 2350 1 2351
refl 2347
law 2353
subst 2349 70 2046 2352 2354
= 1 2348
all 2089
spec 86 17 1501
spec 2357 1 2358
spec 2039 17 2359
subst 2356 2347 2335 2360 2354
subst 2340 2347 2341 2355 2361
subst 2340 2341 2080 2346 2362
refl 2336
law 2364
subst 2339 2335 2080 2363 2365
spec 2344 2046 2345
subst 2334 2336 2328 2366 2367
* 2046 70
* 1998 158
= 2370 2342
refl 2369
law 2372
subst 2371 70 2046 2352 2373
* 1 158
= 2329 2375
refl 1987
law 2377
subst 2376 70 2046 2352 2378
subst 2331 2369 2332 2374 2379
subst 2331 2332 2328 2368 2380
subst 2330 1987 2328 2381 2378
* 1 2046
* 17 2383
* 122 1999
= 2385 1
* 70 2046
* 158 1998
= 2388 2174
refl 2387
law 2390
subst 2389 70 2046 2352 2391
= 1 2388
spec 2039 2046 2359
subst 2393 2387 2384 2394 2391
subst 2386 2387 2332 2392 2395
subst 2386 2332 2336 2367 2396
subst 2386 2336 2328 2366 2397
* 17 1994
* 17 2399
* 122 1993
= 2401 372
= 1993 1
* 1 70
= 2023 59
refl 2404
law 2406
subst 2405 70 2046 2352 2407
* 2046 1
spec 2344 1 2345
* 70 1
= 2044 64
refl 2411
law 2413
subst 2412 70 2046 2352 2414
= 1 2044
spec 2039 1 2359
subst 2416 2411 2399 2417 2414
subst 2403 2411 2409 2415 2418
subst 2403 2409 2404 2410 2419
subst 2403 2404 2383 2408 2420
refl 2400
law 2422
subst 2402 2399 2383 2421 2423
* 890 1
* 122 372
= 2425 2426
spec 2357 17 2358
spec 2427 1994 2428
subst 2327 2400 2384 2424 2429
subst 2327 2384 2328 2398 2430
subst 2327 2328 1987 2382 2431
+ 1545 726
* 268 890
+ 2434 919
= 2433 2435
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
* 268 268
+ 2443 704
+ 2315 1517
= 2444 2445
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
* 2443 17
+ 2453 704
* 2315 17
+ 2455 1517
= 2454 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2452 2463
* 694 694
+ 2465 992
= 2466 1729
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
* 2465 17
+ 2474 992
+ 553 692
= 2475 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2473 2483
all 2484
+ 156 1233
+ 553 1235
= 2486 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 1966 2494
all 2495
all 2496
spec 795 137 1501
spec 2497 891 2498
spec 2485 1993 2499
spec 2464 1994 2500
+ 1545 890
+ 2502 726
= 2503 1807
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
= 328 137
+ 2443 891
+ 2512 704
= 2513 1518
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
* 694 891
+ 2521 1517
= 2444 2522
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2520 2529
imp 1134 2530
+ 892 992
= 2532 1536
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
+ 890 992
* 688 891
+ 2541 692
= 2540 2542
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2539 2549
imp 1165 2550
all 2551
= 178 688
+ 890 1233
+ 903 1235
= 2554 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 1576 2562
imp 2553 2563
all 2564
all 2565
spec 916 137 1501
spec 2566 122 2567
spec 2552 17 2568
spec 2531 5 2569
mp 2511 2570 1501
mp 2510 2571 1501
mp 2442 2501 2572
subst 2324 2325 1987 2432 2573
subst 1924 1995 1957 2314 2574
mp 1896 1991 2575
* 122 51
spec 53 122 1501
* 694 51
+ 2579 1517
= 1526 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
+ 1879 726
= 2588 1630
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
+ 1899 704
+ 51 1517
= 2596 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
* 17 1899
+ 2605 704
* 17 51
+ 2607 1517
= 2606 2608
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2604 2615
* 268 137
* 2617 2617
+ 2618 992
= 2619 1729
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
* 17 2618
+ 2627 992
+ 769 692
= 2628 2629
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2626 2636
all 2637
+ 767 1233
+ 769 1235
= 2639 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 1966 2647
all 2648
all 2649
spec 781 137 1501
spec 2650 1956 2651
spec 2638 51 2652
spec 2616 122 2653
= 2596 1910
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
* 51 51
spec 56 51 1501
+ 2662 1517
= 1526 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
+ 611 704
= 2672 2597
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
= 2672 1910
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
* 51 17
+ 2687 1517
= 2596 2688
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2686 2695
imp 2679 2696
+ 2617 992
+ 51 692
= 2698 2699
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
* 2617 122
+ 2707 992
+ 2687 692
= 2708 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 1945 2716
imp 2706 2717
all 2718
* 694 268
+ 2720 1233
+ 137 1235
= 2721 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
* 2720 122
+ 2730 1233
+ 156 1235
= 2731 2732
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 1975 2739
imp 2729 2740
all 2741
all 2742
+ 268 1345
+ 137 1347
= 2744 2745
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
+ 122 1345
+ 17 1347
= 2753 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
+ 701 1345
+ 156 1347
= 2762 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2761 2770
imp 2752 2771
all 2772
all 2773
all 2774
spec 951 137 1501
spec 2775 59 2776
spec 2743 51 2777
spec 2719 59 2778
spec 2697 51 2779
mp 1637 2780 1501
mp 1637 2781 1501
subst 2671 1956 1956 2161 2782
subst 2661 2662 51 2663 2783
mp 2595 2654 2784
subst 2587 1957 1957 2166 2785
subst 1917 2577 122 2578 2786
mp 1888 2576 2787
mp 1877 1878 2788
intro 2789
intro 2790
mp 1637 1501 1501
intro 2792
intro 2793
mp 1639 1501 2794
intro 2795
dne 2796
mp 1637 2791 2797
intro 2798
mp 620 1501 1501
intro 2800
intro 2801
mp 1639 1501 2802
intro 2803
dne 2804
mp 620 2799 2805
intro 2806
mp 1640 2807 1501
mp 1868 1501 2808
intro 2809
gen 2810
mp 1642 1856 2811
intro 2812
dne 2813
intro 2814
intro 2815
intro 2816
intro 2817
gen 2818
gen 2819
gen 2820
gen 2821
mp 991 1628 2822
intro 2823
+ 611 726
= 2825 938
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
+ 611 919
= 937 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
+ 1927 704
+ 2617 1517
= 2841 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
+ 2617 704
= 2850 1910
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
= 2841 1910
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2857 2864
imp 2849 2865
* 688 268
+ 2867 992
= 2868 1729
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
= 2868 1938
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 1945 2882
imp 2875 2883
all 2884
spec 1986 158 1988
spec 2885 69 2886
spec 2866 70 2887
+ 694 704
+ 268 1517
= 2889 2890
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
+ 797 704
+ 724 1517
= 2898 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2897 2906
+ 688 992
= 2908 1729
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
* 688 17
+ 2916 992
= 2917 2476
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2915 2924
all 2925
spec 2497 122 2498
spec 2926 17 2927
spec 2907 5 2928
mp 927 2929 1501
mp 2840 2888 2930
+ 137 704
= 2932 1690
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
+ 767 704
+ 769 1517
= 2940 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2939 2948
+ 268 992
= 2950 1729
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
* 17 268
+ 2958 992
= 2959 2629
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2957 2966
all 2967
spec 2650 5 2651
spec 2968 1 2969
spec 2949 17 2970
mp 936 2971 1501
mp 2832 2931 2972
intro 2973
intro 2974
gen 2975
gen 2976
gen 2977
gen 2978
gen 2979
mp 952 2824 2980
intro 2981
+ 903 891
+ 2983 457
= 893 2984
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
+ 1545 17
+ 2992 726
+ 2434 17
+ 2994 919
= 2993 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 2442
+ 2443 17
+ 3004 704
+ 875 1517
= 3005 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
= 2444 1690
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3013 3020
all 3021
+ 143 992
+ 875 692
= 3023 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
+ 137 992
= 3032 1729
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3031 3039
all 3040
all 3041
spec 887 122 1501
spec 3042 1992 3043
spec 3022 2399 3044
spec 3003 1994 3045
+ 0 455
= 3047 2984
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
+ 0 726
= 3055 929
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
= 2503 929
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3062 3069
imp 2510 3070
+ 2399 1994
+ 2443 1545
+ 3073 704
= 3074 1690
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
+ 122 704
= 3082 1910
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
= 3074 1910
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3089 3096
imp 3081 3097
all 3098
= 3032 1938
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 1945 3106
imp 3039 3107
all 3108
all 3109
+ 1992 1994
spec 486 122 1501
spec 3110 3111 3112
spec 3099 0 3113
spec 3071 3072 3114
mp 901 3115 1501
+ 2983 455
= 3117 894
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
+ 2434 890
+ 3125 726
= 3126 929
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
+ 3125 919
= 1806 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3133 3141
= 1526 1690
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3089 3149
all 3150
spec 510 122 1501
spec 3151 3072 3152
spec 3142 0 3153
* 178 1994
* 328 1992
= 3156 1
+ 1994 2383
+ 1993 1992
= 1 3159
= 3159 1
+ 2383 1994
+ 1999 1
+ 1 1999
= 3163 3164
spec 15 2383 1501
spec 3165 1994 3166
+ 1 1992
= 3159 3168
refl 3072
law 3170
subst 3169 2399 2383 2421 3171
subst 3161 3162 3158 3167 3172
subst 3160 3072 3158 3173 3171
+ 51 17
* 3175 1994
+ 51 122
* 3177 1992
= 3178 1
* 51 1994
+ 3180 2399
* 51 1992
+ 3182 1993
= 3183 1
+ 1994 2399
+ 1992 1993
+ 1992 1
= 3186 3187
refl 3185
law 3189
subst 3188 2399 2383 2421 3190
+ 1 1993
= 3183 3192
spec 56 1994 1501
refl 3181
law 3195
subst 3193 3180 1994 3194 3196
subst 3184 3185 3158 3191 3197
* 3177 1
+ 55 372
= 3199 3200
+ 51 5
* 3202 1
+ 55 59
= 3203 3204
all 3205
spec 80 51 1501
spec 3206 17 3207
spec 3201 1994 3208
subst 3179 3181 3158 3198 3209
= 3156 2006
= 328 1
+ 17 51
+ 1 122
= 123 3214
spec 15 17 1501
spec 3215 51 3216
+ 122 51
= 1 3218
= 3218 1
+ 17 0
s 3221
+ 122 0
s 3223
= 3224 203
add0 17
law 3226
refl 3222
law 3228
subst 3225 3221 17 3227 3229
addS 17 0
law 3231
subst 3220 3222 178 3230 3232
refl 3213
law 3234
subst 3219 3213 178 3233 3235
subst 3212 3213 3175 3217 3236
refl 3155
law 3238
subst 3211 178 3175 3237 3239
subst 3157 3176 3158 3210 3240
subst 3157 3158 3072 3174 3241
= 2006 3156
= 1 328
refl 178
law 3245
subst 3244 178 122 1501 3246
refl 122
law 3248
subst 957 122 178 3247 3249
subst 3243 178 122 3250 3239
subst 2272 3155 3072 3242 3251
= 490 2269
imp 3253 89
all 3254
imp 3255 89
spec 1815 2267 1816
= 2267 2267
spec 3254 1994 1501
refl 2267
law 3260
mp 3258 3259 3261
intro 3262
mp 3256 3257 3263
subst 1814 2267 3072 3252 3264
mp 3124 3154 3265
mp 3054 3116 3266
mp 2991 3046 3267
intro 3268
intro 3269
gen 3270
gen 3271
gen 3272
gen 3273
mp 917 2982 3274
intro 3275
+ 268 797
= 3277 920
imp 3278 89
all 3279
imp 3280 89
spec 2895 5 1501
spec 3279 1 1501
+ 17 456
+ 17 458
= 3284 3285
+ 1 3277
+ 137 726
+ 1 3288
= 3287 3289
= 3277 3288
imp 3290 3291
+ 694 699
+ 1 3293
= 3294 13
= 3293 5
imp 3295 3296
all 3297
spec 46 456 1501
spec 3298 458 3299
spec 3292 17 3300
+ 122 3277
= 3302 1
+ 268 122
+ 3304 797
= 3305 1
+ 137 122
+ 3307 726
= 3308 1
* 1 268
+ 17 122
+ 3310 3311
+ 122 3288
= 1 3313
= 3313 1
+ 3310 122
+ 17 3316
* 5 694
+ 3318 1
+ 122 3319
+ 3318 123
= 3320 3321
+ 137 8
+ 5 138
= 3323 3324
all 3325
spec 34 17 1501
spec 3326 3310 3327
spec 3322 122 3328
= 3313 123
= 3288 1
+ 122 3310
+ 1 137
= 138 3333
spec 15 122 1501
spec 3334 3310 3335
= 3288 138
* 1 694
= 919 3338
spec 66 268 1501
spec 3339 1 3340
refl 458
law 3342
subst 3337 457 3310 3341 3343
subst 3331 3332 3316 3336 3344
refl 3285
law 3346
subst 3330 458 3316 3345 3347
subst 3315 3317 3312 3329 3348
subst 3314 3285 3312 3349 3347
+ 3311 3310
+ 122 137
+ 3352 3318
= 3353 1
+ 17 3332
+ 137 3318
+ 122 3356
= 3357 123
refl 3355
law 3359
subst 3358 3332 3316 3336 3360
+ 3352 1
+ 122 138
= 3362 3363
+ 137 5
+ 3365 1
= 3366 3323
all 3367
spec 23 17 1501
spec 3368 122 3369
spec 3364 3310 3370
subst 3354 3355 3317 3361 3371
subst 3354 3317 3312 3329 3372
+ 3311 457
+ 3352 726
= 3375 3362
refl 3374
law 3377
subst 3376 457 3310 3341 3378
+ 1 726
= 3308 3380
spec 3334 17 3335
refl 876
law 3383
subst 3381 875 3311 3382 3384
subst 3309 3374 3351 3379 3385
subst 3309 3351 3312 3373 3386
subst 3309 3312 3285 3350 3387
subst 3306 876 3285 3388 1501
* 5 268
+ 17 137
+ 3390 3391
= 1 3305
+ 3391 3390
+ 122 268
* 17 694
+ 3395 3396
= 3397 1
+ 3390 137
+ 17 3399
+ 3396 1
+ 122 3401
+ 3396 123
= 3402 3403
spec 3326 3390 3327
spec 3404 137 3405
+ 137 3390
+ 17 3407
+ 268 3396
+ 122 3409
= 3410 123
+ 268 1
+ 1 268
= 3412 3413
spec 15 137 1501
spec 3414 3390 3415
refl 3408
law 3417
subst 3411 3407 3399 3416 3418
+ 3395 1
+ 122 3412
= 3420 3421
spec 3368 137 3369
spec 3422 3390 3423
subst 3398 3408 3400 3419 3424
subst 3398 3400 3392 3406 3425
+ 3391 455
+ 3395 797
= 3428 3420
spec 3339 5 3340
refl 3427
law 3431
subst 3429 455 3390 3430 3432
+ 1 797
= 3305 3434
spec 3414 17 3415
refl 874
law 3437
subst 3435 143 3391 3436 3438
subst 3306 3427 3394 3433 3439
subst 3306 3394 3392 3426 3440
subst 3393 874 3392 3441 3438
= 3302 123
= 3277 1
= 3277 3412
refl 456
law 3446
subst 3445 455 3390 3430 3447
subst 3444 3407 3399 3416 3448
refl 3284
law 3450
subst 3443 456 3399 3449 3451
subst 3303 3400 3392 3406 3452
subst 3303 3392 874 3442 3453
subst 3303 874 3285 3389 3454
mp 3286 3301 3455
mp 459 3283 3456
intro 3457
mp 3281 3282 3458
intro 3459
mp 2897 1501 3460
intro 3461
gen 3462
mp 879 1501 3463
intro 3464
dne 3465
mp 927 1501 3466
intro 3467
gen 3468
mp 882 1501 3469
intro 3470
dne 3471
intro 3472
gen 3473
gen 3474
gen 3475
gen 3476
mp 888 3276 3477
intro 3478
= 5 51
= 51 5
= 51 1
imp 3482 89
imp 1830 3483
spec 199 51 1501
spec 3484 5 3485
mp 857 1501 1501
intro 3487
intro 3488
mp 863 1501 3489
intro 3490
dne 3491
mp 857 3486 3492
refl 5
law 3494
subst 391 5 51 1501 3495
mp 3481 3493 3496
intro 3497
= 70 17
imp 3499 89
all 3500
imp 3501 89
spec 824 5 1501
spec 92 5 1501
mp 3502 3503 3504
mp 241 3505 1501
mp 3480 3498 3506
intro 3507
intro 3508
mp 866 1501 3509
imp 858 366
imp 276 3511
= 853 122
imp 3513 89
all 3514
imp 3515 89
all 3512
imp 3517 89
imp 3516 3518
mp 3517 1501 1501
intro 3520
intro 3521
mp 3519 1501 3522
intro 3523
dne 3524
spec 3512 1 3525
mp 280 3526 1501
mp 858 3527 1501
subst 280 1 17 3528 1501
mp 424 1501 3529
intro 3530
dne 3531
intro 3532
intro 3533
gen 3534
intro 3535
mp 867 3510 3536
intro 3537
intro 3538
gen 3539
gen 3540
mp 873 3479 3541
intro 3542
imp 276 846
spec 3544 1 1501
mp 280 3545 1501
mp 255 3546 1501
intro 3547
intro 3548
gen 3549
intro 3550
gen 3551
gen 3552
mp 851 3543 3553
intro 3554
spec 97 5 1501
mp 829 1501 3556
spec 97 1 1501
mp 97 1501 3558
spec 820 1 1501
spec 819 51 3560
mp 822 3561 3547
intro 3562
intro 3563
gen 3564
mp 836 3559 3565
intro 3566
mp 839 3557 3567
intro 3568
intro 3569
gen 3570
gen 3571
mp 845 3555 3572
intro 3573
subst 432 5 1 1501 3504
intro 3575
gen 3576
gen 3577
mp 821 3574 3578
intro 3579
+ 2916 726
= 3581 920
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
imp 620 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
= 3581 973
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
= 372 268
imp 3604 89
all 3605
imp 3606 89
= 372 137
imp 3608 89
all 3609
imp 3610 89
imp 272 276
imp 1671 3612
all 3613
imp 3614 89
imp 3611 3615
imp 3616 89
imp 3617 89
imp 3607 3618
imp 3619 89
imp 1671 255
imp 1142 3621
all 3622
imp 3623 89
imp 272 3624
imp 3625 89
imp 3626 89
imp 1671 3627
imp 3628 89
+ 690 704
= 3630 1690
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 1684 3640
imp 3629 3641
imp 1157 664
all 3643
imp 3644 89
imp 255 3645
imp 3646 89
imp 3647 89
imp 1142 3648
imp 3649 89
* 1057 17
+ 3651 488
= 3652 500
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 396 3662
imp 3650 3663
all 3664
spec 765 137 1501
spec 3665 122 3666
spec 3642 17 3667
mp 3620 3668 1501
mp 1646 3669 1501
= 3630 2890
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 1688 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
= 268 0
= 1 2117
imp 3684 3685
+ 919 5
= 3687 769
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
imp 1688 3692
imp 3693 89
imp 1723 3694
imp 3695 89
imp 3686 3696
imp 3697 89
imp 3698 89
all 3699
= 1 769
imp 390 3701
* 122 137
= 401 3703
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 400 3708
imp 3709 89
imp 396 3710
imp 3711 89
imp 3702 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
spec 416 64 1501
spec 3717 137 3718
+ 3651 992
+ 694 692
= 3720 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
imp 1727 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
spec 3732 1 1501
mp 3695 1501 1501
intro 3736
intro 3737
mp 3697 1501 3738
intro 3739
dne 3740
mp 1723 3741 1501
mp 1688 1501 1501
intro 3743
intro 3744
mp 3693 3742 3745
intro 3746
dne 3747
mp 1688 1501 3748
* 685 3703
+ 3750 704
= 3751 2890
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
+ 3750 1517
= 3630 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
* 1057 122
+ 3767 992
* 137 268
* 1057 3769
+ 3770 692
= 3768 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
+ 3770 992
= 3779 1938
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
= 3768 1938
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3786 3793
imp 3778 3794
* 1185 137
+ 3796 1233
= 3797 1959
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
= 3797 1968
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 1975 3811
imp 3804 3812
all 3813
* 694 2117
+ 137 1345
+ 122 1347
= 3816 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
= 3816 2754
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 2761 3831
imp 3824 3832
all 3833
all 3834
spec 486 268 1501
spec 3835 919 3836
spec 3814 3815 3837
spec 3795 122 3838
+ 3703 1517
= 1526 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
+ 3769 692
= 1937 3848
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
+ 769 992
* 17 3769
+ 3857 692
= 3856 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3855 3865
+ 767 1345
+ 769 1347
= 3867 3868
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3824 3875
all 3876
all 3877
spec 781 268 1501
spec 3878 1 3879
spec 2649 2117 3880
spec 3866 694 3881
= 694 0
imp 3883 3701
= 226 688
imp 3885 89
all 3886
imp 3887 89
+ 1517 5
= 3889 3703
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 1727 3894
imp 3895 89
imp 3888 3896
imp 3897 89
imp 3884 3898
imp 3899 89
= 1535 3848
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3900 3907
= 1 3703
imp 390 3909
= 401 3769
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 400 3915
imp 3916 89
imp 396 3917
imp 3918 89
imp 3910 3919
imp 3920 89
* 268 694
+ 3922 372
= 443 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3921 3930
all 3931
spec 662 2117 1501
spec 3932 268 3933
spec 3908 1 3934
mp 3698 3935 1501
mp 3847 3882 3936
mp 3766 3839 3937
+ 2867 692
= 1535 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
* 726 17
* 2916 122
= 3948 1
* 5 3396
* 688 769
= 1 3951
= 3951 1
* 5 797
* 17 699
= 3955 70
* 1 688
= 1517 3957
spec 66 694 1501
spec 3958 17 3959
refl 3954
law 3961
subst 3956 797 3396 3960 3962
* 3318 17
* 17 688
* 3965 1
* 17 1517
= 3966 3967
spec 2040 694 2041
spec 3968 17 3969
= 3948 2069
spec 3958 5 3959
refl 3947
law 3973
subst 3971 726 3318 3972 3974
= 1 3948
* 2916 1
* 688 70
= 3977 3978
* 992 1
* 685 59
= 3980 3981
all 3982
spec 86 694 1501
spec 3983 5 3984
spec 3979 17 3985
subst 3976 3947 3815 3986 3974
subst 3953 3947 3964 3975 3987
subst 3953 3964 3954 3970 3988
subst 3953 3954 3950 3963 3989
refl 3815
law 3991
subst 3952 3815 3950 3990 3992
* 3965 122
= 3994 1
subst 3995 3954 3950 3963 3970
subst 3949 3964 3950 3996 3975
subst 3949 3950 3815 3993 3997
* 685 122
+ 3999 704
= 4000 1858
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
* 1057 137
+ 4008 992
= 4009 994
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
* 4008 17
+ 4017 992
+ 2916 692
= 4018 4019
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4016 4026
* 1185 268
+ 4028 1233
= 4029 1959
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
* 4028 17
+ 4037 1233
= 4038 2487
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4036 4045
all 4046
+ 156 1345
+ 553 1347
= 4048 4049
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 3824 4056
all 4057
all 4058
spec 795 268 1501
spec 4059 726 4060
spec 4047 137 4061
spec 4027 17 4062
mp 4007 4063 1501
subst 3946 3947 3815 3998 4064
subst 3786 156 122 1501 4065
mp 3758 3938 4066
mp 3677 3749 4067
intro 4068
mp 3680 3735 4069
intro 4070
mp 3734 1501 4071
intro 4072
gen 4073
mp 3700 3719 4074
intro 4075
dne 4076
mp 3683 1501 4077
intro 4078
gen 4079
mp 3603 3670 4080
intro 4081
dne 4082
mp 3594 1501 4083
intro 4084
gen 4085
mp 240 1501 4086
intro 4087
dne 4088
intro 4089
intro 4090
intro 4091
gen 4092
gen 4093
gen 4094
gen 4095
mp 818 3580 4096
intro 4097
* 694 553
+ 701 4099
= 4100 2833
imp 4101 89
all 4102
imp 4103 89
spec 2847 69 1501
* 268 69
+ 156 4106
* 268 70
+ 553 4108
= 4107 4109
spec 4102 70 1501
= 4100 1
* 456 17
* 3277 122
= 4114 1
* 458 17
* 3288 122
= 4117 1
* 1 2958
+ 4119 769
* 694 158
+ 611 4121
= 1 4122
= 4122 1
+ 769 4119
+ 3703 1
+ 1 3703
= 4126 4127
spec 15 769 1501
spec 4128 4119 4129
+ 769 4108
+ 3703 4121
= 4132 4126
= 4121 1
* 268 2046
* 694 1998
= 4136 1
* 1 724
* 5 723
= 4139 59
spec 3339 17 3340
refl 4138
law 4142
subst 4140 724 2958 4141 4143
* 3310 17
* 3318 1
* 5 919
= 4146 4147
spec 85 268 2075
spec 4148 17 4149
* 457 17
* 726 122
= 4152 2069
refl 4151
law 4154
subst 4153 457 3310 3341 4155
= 1 4152
* 726 1
* 694 59
= 4158 4159
* 704 1
* 688 59
= 4161 4162
all 4163
spec 86 268 1501
spec 4164 1 4165
spec 4160 17 4166
subst 4157 4151 4135 4167 4155
subst 4137 4151 4145 4156 4168
subst 4137 4145 4138 4150 4169
subst 4137 4138 4119 4144 4170
= 4121 919
refl 4108
law 4173
subst 4172 70 2046 2352 4174
subst 4134 4135 4119 4171 4175
refl 4131
law 4177
subst 4133 4108 4119 4176 4178
+ 1 4121
= 4122 4180
spec 2027 17 2028
refl 4109
law 4183
subst 4181 553 769 4182 4184
subst 4124 4131 4125 4179 4185
subst 4124 4125 4120 4130 4186
subst 4123 4109 4120 4187 4184
* 3316 17
+ 3318 137
* 4190 122
= 4191 1
+ 4145 553
* 3318 122
+ 4194 611
= 4195 1
+ 4119 553
* 122 694
* 5 4198
+ 4199 611
+ 4199 1
= 4200 4201
refl 4197
law 4203
subst 4202 553 769 4182 4204
+ 1 611
= 4195 4206
= 4194 1
subst 4208 4138 4119 4144 4150
refl 4193
law 4210
subst 4207 4145 4119 4209 4211
subst 4196 4197 4120 4205 4212
* 4190 1
+ 4146 490
= 4214 4215
+ 3965 5
* 4217 1
+ 3966 59
= 4218 4219
all 4220
spec 80 3310 1501
spec 4221 122 4222
spec 4216 17 4223
subst 4192 4193 4120 4213 4224
= 4117 2069
refl 4116
law 4227
subst 4226 458 3316 3345 4228
subst 4118 4189 4120 4225 4229
subst 4118 4120 4109 4188 4230
= 4114 2069
refl 4113
law 4233
subst 4232 456 458 1501 4234
subst 4115 4116 4109 4231 4235
* 5 2958
+ 4237 767
= 1 4114
* 3399 17
+ 3396 268
* 4241 122
= 4242 1
* 3390 17
+ 4244 156
* 3396 122
+ 4246 701
= 4247 1
+ 4237 156
* 17 4198
+ 4250 701
+ 4250 1
= 4251 4252
= 457 3310
spec 66 137 1501
spec 4254 17 4255
refl 4249
law 4257
subst 4253 156 767 4256 4258
= 4247 702
= 4246 1
* 5 724
* 17 723
= 4263 70
refl 4262
law 4265
subst 4264 724 2958 4141 4266
* 3396 1
* 17 919
= 4268 4269
spec 2040 268 2041
spec 4270 17 4271
subst 4261 4262 4237 4267 4272
refl 4245
law 4274
subst 4260 4244 4237 4273 4275
subst 4248 4249 4238 4259 4276
* 4241 1
+ 4268 457
= 4278 4279
* 122 688
+ 4281 5
* 4282 1
* 4281 1
+ 4284 59
= 4283 4285
all 4286
spec 80 3390 1501
spec 4287 137 4288
spec 4280 17 4289
subst 4243 4245 4238 4277 4290
subst 4232 456 3399 3449 4234
subst 4115 4240 4238 4291 4292
subst 4239 4113 4238 4293 4234
+ 767 4237
* 122 268
+ 4296 1
+ 1 4296
= 4297 4298
spec 15 767 1501
spec 4299 4237 4300
+ 767 4106
+ 4296 4099
= 4303 4297
= 4099 1
* 268 2117
* 694 769
= 4307 1
* 455 17
* 797 122
= 4310 2069
refl 4309
law 4312
subst 4311 455 3390 3430 4313
= 1 4310
* 797 1
* 694 70
= 4316 4317
spec 4164 5 4165
spec 4318 17 4319
subst 4315 4309 4306 4320 4313
subst 4308 4309 4244 4314 4321
subst 4308 4244 4262 4272 4322
subst 4308 4262 4237 4267 4323
= 4099 919
spec 2350 5 2351
refl 4106
law 4327
subst 4325 69 2117 4326 4328
subst 4305 4306 4237 4324 4329
refl 4302
law 4331
subst 4304 4106 4237 4330 4332
+ 1 4099
= 4100 4334
refl 4107
law 4336
subst 4335 156 767 4256 4337
subst 4112 4302 4295 4333 4338
subst 4112 4295 4238 4301 4339
subst 4112 4238 4113 4294 4340
subst 4112 4113 4109 4236 4341
mp 4110 4111 4342
intro 4343
mp 4104 4105 4344
intro 4345
mp 2849 1501 4346
intro 4347
gen 4348
mp 461 1501 4349
intro 4350
dne 4351
mp 2840 1501 4352
intro 4353
gen 4354
mp 464 1501 4355
intro 4356
dne 4357
intro 4358
gen 4359
gen 4360
gen 4361
gen 4362
mp 796 4098 4363
intro 4364
+ 4296 726
+ 3703 919
= 4366 4367
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
* 137 694
+ 4375 704
+ 3769 1517
= 4376 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
= 4303 4367
imp 4385 89
all 4386
imp 4387 89
spec 4382 69 1501
= 4302 4131
spec 4386 70 1501
= 4303 1
* 17 456
* 122 3277
= 4394 1
* 17 458
* 122 3288
= 4397 1
= 1 4132
= 4132 1
subst 4400 4125 4120 4130 4179
subst 4399 4131 4120 4401 4178
* 17 3316
* 122 4190
= 4404 1
* 17 3310
+ 4406 769
* 122 3318
+ 4408 3703
= 4409 4127
= 4408 1
* 2046 268
spec 2344 268 2345
* 70 268
* 158 694
= 4415 3338
refl 4414
law 4417
subst 4416 70 2046 2352 4418
= 1 4415
spec 2039 268 2359
subst 4420 4414 4406 4421 4418
subst 4411 4414 4412 4419 4422
subst 4411 4412 4119 4413 4423
refl 4407
law 4425
subst 4410 4406 4119 4424 4426
* 122 3319
+ 4408 372
= 4428 4429
* 137 8
+ 488 490
= 4431 4432
all 4433
spec 74 17 1501
spec 4434 3310 4435
spec 4430 122 4436
subst 4405 4407 4120 4427 4437
= 4397 372
refl 4396
law 4440
subst 4439 458 3316 3345 4441
subst 4398 4403 4120 4438 4442
subst 4398 4120 4131 4402 4443
= 4394 372
refl 4393
law 4446
subst 4445 456 458 1501 4447
subst 4395 4396 4131 4444 4448
= 1 4394
* 17 3399
* 122 4241
= 4452 1
* 17 3390
+ 4454 767
* 122 3396
+ 4456 4296
= 4457 4298
= 4456 1
* 2117 268
* 769 1
* 17 372
= 4461 4462
spec 2040 17 2041
spec 4463 268 4464
* 69 268
* 553 694
= 4467 3338
refl 4466
law 4469
subst 4468 69 2117 4326 4470
= 1 4467
* 553 1
* 122 70
= 4473 4474
spec 2357 5 2358
spec 4475 268 4476
subst 4472 4466 4454 4477 4470
subst 4459 4466 4460 4471 4478
subst 4459 4460 4237 4465 4479
refl 4455
law 4481
subst 4458 4454 4237 4480 4482
* 122 3401
+ 4456 372
= 4484 4485
spec 4434 3390 4435
spec 4486 137 4487
subst 4453 4455 4238 4483 4488
subst 4445 456 3399 3449 4447
subst 4395 4451 4238 4489 4490
subst 4450 4393 4238 4491 4447
subst 4392 4295 4238 4301 4333
subst 4392 4238 4393 4492 4493
subst 4392 4393 4131 4449 4494
mp 4390 4391 4495
intro 4496
mp 4388 4389 4497
intro 4498
mp 4384 1501 4499
intro 4500
gen 4501
mp 461 1501 4502
intro 4503
dne 4504
mp 4374 1501 4505
intro 4506
gen 4507
mp 464 1501 4508
intro 4509
dne 4510
intro 4511
gen 4512
gen 4513
gen 4514
gen 4515
mp 782 4365 4516
intro 4517
+ 699 797
+ 704 919
+ 4520 137
= 4519 4521
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 298 4534
imp 1671 664
all 4536
imp 4537 89
imp 255 4538
imp 4539 89
imp 4540 89
imp 272 4541
imp 4542 89
+ 3999 724
+ 992 457
+ 4545 137
= 4544 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4543 4559
all 4560
spec 749 17 1501
spec 4561 5 4562
spec 4535 1 4563
mp 672 4564 1501
+ 137 457
= 798 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 3603 89
= 3630 1858
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
= 3720 994
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
= 694 203
imp 4598 89
all 4599
spec 321 268 1501
mp 1723 4601 1501
* 1185 17
+ 4603 1233
= 4604 1236
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
+ 694 767
* 1057 4615
+ 4616 992
= 4617 994
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
+ 137 2046
spec 4612 4625 1501
+ 268 1998
* 685 4627
* 688 137
+ 4628 4629
= 4630 1858
imp 4631 89
all 4632
imp 4633 89
spec 4622 122 1501
* 688 4625
+ 4636 723
+ 2916 5
* 694 4638
+ 268 4639
= 4637 4640
spec 4632 4638 1501
= 4630 1
+ 4629 723
* 1517 17
+ 4644 4645
+ 686 4629
* 992 122
+ 4647 4648
= 4649 1
+ 3581 268
+ 4651 4645
+ 3999 2046
+ 4653 694
+ 4654 4648
+ 3999 17
* 1 4656
+ 694 4657
= 4655 4658
refl 694
law 4660
subst 1158 694 203 1501 4661
* 6 17
+ 3999 4663
+ 4664 694
+ 4665 4648
= 4666 1
* 1 3965
+ 3965 268
+ 5 4669
+ 4668 4670
+ 64 4671
* 203 4638
+ 268 4673
* 6 4656
+ 694 4675
= 1 4676
= 4676 1
+ 5 3965
+ 4668 4679
+ 64 4680
+ 268 4681
* 122 685
* 5 4683
+ 17 4683
+ 4684 4685
+ 2117 4686
+ 694 4687
= 4688 1
+ 268 4680
+ 64 4690
+ 694 4686
+ 2117 4692
+ 2117 1
= 4693 4694
= 4692 1
+ 268 4679
+ 4668 4697
+ 694 4685
+ 4684 4699
+ 4684 1
= 4700 4701
= 4699 1
+ 268 3965
+ 5 4704
+ 694 4683
+ 17 4706
= 4707 25
+ 694 1
+ 1 694
= 4709 4710
spec 15 268 1501
spec 4711 3965 4712
refl 4705
law 4714
subst 4708 4704 4669 4713 4715
+ 694 25
+ 17 4709
= 4717 4718
+ 688 8
+ 688 1
+ 5 4721
= 4720 4722
all 4723
spec 34 268 1501
spec 4724 5 4725
spec 4719 3965 4726
subst 4703 4705 4670 4716 4727
refl 4698
law 4729
subst 4702 4697 4670 4728 4730
+ 694 4701
+ 4684 4709
= 4732 4733
spec 4724 4668 4725
spec 4734 4679 4735
subst 4696 4698 4671 4731 4736
refl 4691
law 4738
subst 4695 4690 4671 4737 4739
+ 694 4694
+ 2117 4709
= 4741 4742
spec 4724 64 4725
spec 4743 4680 4744
subst 4689 4691 4672 4740 4745
= 4676 4709
= 4675 1
* 226 4679
* 3202 4685
= 4750 1
+ 64 4668
+ 4679 4752
+ 2117 4684
+ 4685 4754
= 4755 1
+ 4668 3965
+ 64 4757
+ 5 4758
+ 4684 4683
+ 2117 4760
+ 17 4761
= 4762 1
+ 5 4757
+ 64 4764
+ 17 4760
+ 2117 4766
= 4767 4694
+ 17 4701
+ 4684 25
= 4769 4770
+ 122 8
+ 5 123
= 4772 4773
all 4774
spec 34 5 1501
spec 4775 4668 4776
spec 4771 3965 4777
refl 4765
law 4779
subst 4768 4764 4680 4778 4780
+ 17 4694
+ 2117 25
= 4782 4783
spec 4775 64 4776
spec 4784 4757 4785
subst 4763 4765 4681 4781 4786
+ 3965 4752
+ 5 4788
+ 4683 4754
+ 17 4790
= 4791 25
= 4790 1
+ 3965 4668
+ 64 4794
+ 4683 4684
+ 2117 4796
= 4797 4694
+ 4683 1
+ 1 4683
= 4799 4800
spec 15 3965 1501
spec 4801 4668 4802
refl 4795
law 4804
subst 4798 4794 4757 4803 4805
+ 4683 4694
+ 2117 4799
= 4807 4808
* 137 1057
+ 4810 8
+ 4810 1
+ 5 4812
= 4811 4813
all 4814
spec 34 3965 1501
spec 4815 64 4816
spec 4809 4668 4817
subst 4793 4795 4758 4806 4818
refl 4789
law 4820
subst 4792 4788 4758 4819 4821
+ 4685 1
+ 17 4799
= 4823 4824
= 169 4772
all 4826
spec 23 5 1501
spec 4827 3965 4828
spec 4825 4752 4829
subst 4756 4789 4759 4822 4830
subst 4756 4759 4681 4787 4831
* 51 4679
* 1 4679
+ 4833 4834
* 51 4685
* 5 4685
+ 4836 4837
= 4838 1
+ 4679 4834
+ 4685 4837
= 4841 4823
* 5 25
+ 2117 59
= 4843 4844
spec 74 1 1501
spec 73 5 4846
spec 4845 3965 4847
refl 4840
law 4849
subst 4842 4834 4752 4848 4850
+ 1 4837
= 4838 4852
= 4836 1
* 51 3965
+ 1023 4855
* 51 4683
+ 2687 4857
= 4858 1
+ 5 4855
+ 17 4857
= 4861 25
spec 56 3965 1501
refl 4860
law 4864
subst 4862 4855 3965 4863 4865
+ 1 4857
= 4858 4867
spec 56 5 1501
refl 4856
law 4870
subst 4868 1023 5 4869 4871
subst 4859 4860 4679 4866 4872
* 51 25
+ 2687 55
= 4874 4875
* 51 8
+ 1023 55
= 4877 4878
all 4879
spec 74 51 1501
spec 4880 5 4881
spec 4876 3965 4882
subst 4854 4856 4679 4873 4883
refl 4835
law 4885
subst 4853 4833 4679 4884 4886
subst 4839 4840 4753 4851 4887
spec 3206 1 3207
spec 3205 4679 4889
subst 4751 4835 4753 4888 4890
subst 4751 4753 4681 4832 4891
* 226 4638
* 3202 4656
= 4894 3203
= 4656 1
spec 4801 5 4802
= 4656 42
* 1 685
= 692 4899
spec 66 688 1501
spec 4900 17 4901
refl 4638
law 4903
subst 4898 2916 3965 4902 4904
subst 4896 4217 4679 4897 4905
refl 4893
law 4907
subst 4895 4638 4679 4906 4908
= 4675 4657
= 6 1
+ 1 51
spec 15 1 1501
spec 14 51 4913
+ 5 51
= 1 4915
= 4915 1
+ 1 0
s 4918
+ 5 0
s 4920
= 4921 203
add0 1
law 4923
refl 4919
law 4925
subst 4922 4918 1 4924 4926
addS 1 0
law 4928
subst 4917 4919 203 4927 4929
refl 4912
law 4931
subst 4916 4912 203 4930 4932
subst 4911 4912 226 4914 4933
refl 4673
law 4935
subst 4910 203 226 4934 4936
subst 4748 4893 4749 4909 4937
subst 4748 4749 4681 4892 4938
refl 4674
law 4940
subst 4747 4673 4681 4939 4941
subst 4678 4682 4672 4746 4942
subst 4677 4674 4672 4943 4941
+ 64 4670
+ 4945 4668
+ 4683 694
+ 17 4947
+ 2117 4948
+ 4949 4684
= 4950 1
+ 4670 4668
+ 64 4952
+ 4948 4684
+ 2117 4954
= 4955 4694
= 4954 1
+ 4668 4669
+ 5 4958
spec 4771 4669 4777
+ 4669 4668
+ 5 4961
+ 4947 4684
+ 17 4963
= 4964 25
= 4963 1
+ 4668 268
+ 3965 4967
+ 4683 4701
+ 4684 4799
= 4969 4970
spec 4815 4668 4816
spec 4971 268 4972
+ 268 4668
+ 3965 4974
+ 694 4684
+ 4683 4976
= 4977 4799
spec 4711 4668 4712
refl 4975
law 4980
subst 4978 4974 4967 4979 4981
+ 4947 1
+ 4683 4709
= 4983 4984
+ 4810 5
+ 4986 1
= 4987 4811
all 4988
spec 23 3965 1501
spec 4989 268 4990
spec 4985 4668 4991
subst 4966 4975 4968 4982 4992
subst 4966 4968 4958 4973 4993
refl 4962
law 4995
subst 4965 4961 4958 4994 4996
+ 4948 1
+ 17 4983
= 4998 4999
spec 4827 4669 4828
spec 5000 4668 5001
subst 4957 4962 4959 4997 5002
subst 4957 4959 4671 4960 5003
refl 4953
law 5005
subst 4956 4952 4671 5004 5006
+ 4949 1
+ 2117 4998
= 5008 5009
+ 769 5
+ 5011 1
+ 769 8
= 5012 5013
all 5014
spec 23 64 1501
spec 5015 4670 5016
spec 5010 4668 5017
subst 4951 4953 4672 5007 5018
+ 4945 4645
+ 4949 4648
= 5021 5008
= 4648 1
* 3957 17
* 5 685
* 5025 122
= 5026 1
* 1 2916
* 5 3999
= 5029 59
refl 5028
law 5031
subst 5030 2916 3965 4902 5032
* 5025 1
* 5 692
= 5034 5035
spec 85 688 2075
spec 5036 17 5037
subst 5027 5028 4668 5033 5038
= 4648 2069
spec 4900 1 4901
refl 4645
law 5042
subst 5040 1517 3957 5041 5043
subst 5023 5024 4668 5039 5044
refl 5020
law 5046
subst 5022 4645 4668 5045 5047
+ 1 4648
= 4666 5049
* 203 5
+ 2916 5051
+ 5052 268
= 4665 1
+ 64 4679
+ 5055 268
+ 2117 4685
+ 5057 694
= 5058 1
+ 4679 268
+ 64 5060
+ 4685 694
+ 2117 5062
= 5063 4694
spec 4825 268 4829
refl 5061
law 5066
subst 5064 5060 4670 5065 5067
+ 5057 1
+ 2117 4823
= 5069 5070
spec 5015 4679 5016
spec 5071 268 5072
subst 5059 5061 4945 5068 5073
= 4665 4710
= 4664 1
+ 64 5
+ 3965 5077
+ 2117 17
+ 4683 5079
= 5080 1
+ 64 4217
+ 4683 17
+ 2117 5083
= 5084 4694
refl 5082
law 5086
subst 5085 4217 4679 4897 5087
spec 4809 5 4817
subst 5081 5082 5055 5088 5089
+ 3965 5051
+ 4683 4663
= 5092 4799
= 4663 1
* 226 5
* 3202 17
= 5096 1
+ 5 64
= 25 42
spec 15 5 1501
spec 5099 64 5100
+ 1023 64
+ 2687 2117
+ 1 2117
= 5103 5104
refl 5102
law 5106
subst 5105 1023 5 4869 5107
spec 3205 5 4889
subst 5097 5102 5098 5108 5109
subst 5097 5098 5077 5101 5110
= 4663 2046
refl 5051
law 5113
subst 5112 203 226 4934 5114
subst 5094 5095 5077 5111 5115
refl 5091
law 5117
subst 5093 5051 5077 5116 5118
+ 1 4663
= 4664 5120
refl 5052
law 5122
subst 5121 2916 3965 4902 5123
subst 5076 5091 5078 5119 5124
subst 5076 5078 5055 5090 5125
refl 5053
law 5127
subst 5075 5052 5055 5126 5128
subst 5054 5056 4945 5074 5129
+ 5053 4645
refl 5131
law 5132
subst 5050 5053 4945 5130 5133
subst 4667 5020 4946 5048 5134
subst 4667 4946 4672 5019 5135
subst 4667 4672 4674 4944 5136
subst 4659 203 694 4662 5137
= 4649 5049
refl 4646
law 5140
subst 5139 4644 4651 1501 5141
subst 4650 4652 4640 5138 5142
* 137 688
+ 4198 5144
+ 4668 5145
= 1 4649
+ 5145 4668
* 268 685
+ 5144 5149
+ 5150 4684
= 5151 1
+ 4668 5144
+ 4198 5153
+ 5144 4701
+ 5144 1
+ 4684 5156
= 5155 5157
+ 5149 8
+ 5149 1
+ 5 5160
= 5159 5161
all 5162
spec 34 4198 1501
spec 5163 4668 5164
spec 5158 5144 5165
+ 5144 4668
+ 4198 5167
+ 5149 4684
+ 5144 5169
= 5170 5156
+ 1 5149
= 5160 5172
spec 15 5144 1501
spec 5173 4668 5174
refl 5168
law 5176
subst 5171 5167 5153 5175 5177
+ 5150 1
+ 5144 5160
= 5179 5180
+ 5149 5
+ 5182 1
= 5183 5159
all 5184
spec 23 4198 1501
spec 5185 5144 5186
spec 5181 4668 5187
subst 5152 5168 5154 5178 5188
subst 5152 5154 5146 5166 5189
+ 5145 4645
+ 5150 4648
= 5192 5179
refl 5191
law 5194
subst 5193 4645 4668 5045 5195
= 4647 1
+ 5144 4198
spec 5173 4198 5174
+ 5144 723
+ 5149 4629
= 5201 5160
spec 3958 122 3959
refl 5200
law 5204
subst 5202 723 4198 5203 5205
+ 1 4629
= 4647 5207
spec 4900 137 4901
refl 4644
law 5210
subst 5208 4629 5144 5209 5211
subst 5197 5200 5198 5206 5212
subst 5197 5198 5145 5199 5213
subst 5139 4644 5145 5214 5141
subst 4650 5191 5148 5196 5215
subst 4650 5148 5146 5190 5216
subst 5147 4646 5146 5217 5141
+ 5153 4198
+ 4684 5149
+ 5220 5144
= 5221 1
+ 4668 5198
+ 5149 5144
+ 4684 5224
= 5225 4701
refl 5223
law 5227
subst 5226 5198 5145 5199 5228
+ 5220 1
+ 4684 5160
= 5230 5231
* 17 4810
+ 5233 5
+ 5234 1
+ 5233 8
= 5235 5236
all 5237
spec 23 4668 1501
spec 5238 5144 5239
spec 5232 4198 5240
subst 5222 5223 5146 5229 5241
+ 5153 723
+ 5220 4629
= 5244 5230
refl 5243
law 5246
subst 5245 723 4198 5203 5247
= 4630 5207
= 4628 1
+ 2046 137
* 688 5251
+ 1998 268
* 685 5253
= 5254 1
* 688 2046
+ 5256 4629
* 685 1998
+ 5258 686
= 5259 1
+ 4668 4629
+ 4684 686
= 5262 4701
refl 5261
law 5264
subst 5263 4629 5144 5209 5265
+ 1 686
= 5259 5267
= 5258 1
= 1 4648
* 1233 1
* 1057 59
= 5271 5272
all 5273
spec 86 688 1501
spec 5274 1 5275
spec 3982 17 5276
subst 5270 4645 5256 5277 5043
subst 5269 4645 5024 5044 5278
subst 5269 5024 5028 5038 5279
subst 5269 5028 4668 5033 5280
refl 5257
law 5282
subst 5268 5256 4668 5281 5283
subst 5260 5261 5153 5266 5284
+ 1998 1
* 685 5286
+ 5258 692
= 5287 5288
* 1057 8
+ 1233 1235
= 5290 5291
all 5292
spec 74 688 1501
spec 5293 2046 5294
spec 5289 137 5295
subst 5255 5257 5153 5285 5296
= 4628 692
spec 3414 2046 3415
refl 4636
law 5300
subst 5298 4625 5251 5299 5301
subst 5250 5252 5153 5297 5302
refl 4637
law 5304
subst 5249 4636 5153 5303 5305
subst 4643 5243 5219 5248 5306
subst 4643 5219 5146 5242 5307
subst 4643 5146 4646 5218 5308
subst 4643 4646 4640 5143 5309
mp 4641 4642 5310
intro 5311
mp 4634 4635 5312
intro 5313
mp 4624 4626 5314
intro 5315
mp 4614 1501 5316
intro 5317
gen 5318
mp 4600 4602 5319
intro 5320
dne 5321
mp 4597 1501 5322
intro 5323
gen 5324
mp 731 1501 5325
intro 5326
dne 5327
mp 4587 1501 5328
intro 5329
gen 5330
mp 734 1501 5331
intro 5332
dne 5333
mp 4577 1501 5334
intro 5335
gen 5336
mp 737 1501 5337
intro 5338
dne 5339
mp 4576 1501 5340
intro 5341
gen 5342
mp 740 4565 5343
intro 5344
dne 5345
intro 5346
intro 5347
gen 5348
gen 5349
gen 5350
mp 766 4518 5351
intro 5352
= 123 122
imp 5354 89
all 5355
imp 5356 89
= 138 137
imp 5358 89
all 5359
imp 5360 89
imp 5361 4535
= 3412 268
imp 5363 89
all 5364
imp 5365 89
imp 5366 4560
all 5367
= 123 694
imp 5369 89
all 5370
imp 5371 89
imp 5372 742
all 5373
all 5374
spec 746 17 1501
spec 5375 17 5376
spec 5368 5 5377
spec 5362 1 5378
spec 107 17 1501
mp 5357 5379 5380
mp 672 5381 1501
intro 5382
gen 5383
gen 5384
gen 5385
mp 750 5353 5386
intro 5387
= 123 584
imp 5389 89
all 5390
imp 5391 89
imp 5392 742
all 5393
all 5394
all 5395
imp 746 5396
all 5397
= 123 0
imp 5399 89
all 5400
imp 5401 89
imp 5402 742
all 5403
all 5404
all 5405
ind 746
* 268 0
+ 5408 156
+ 455 490
+ 5410 122
= 5409 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
spec 739 0 1501
* 137 0
+ 5423 2577
+ 488 372
+ 5425 17
= 5424 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
spec 5419 51 1501
* 122 0
+ 5435 2607
+ 5435 70
+ 5437 5
= 5436 5438
imp 5439 89
all 5440
imp 5441 89
spec 5431 0 1501
* 17 0
* 5 51
+ 5444 5445
* 5 0
+ 5444 5447
+ 5448 1
= 5446 5449
spec 5440 0 1501
+ 5435 5444
+ 5452 1
= 5436 5453
= 1 5
imp 280 280
imp 276 5456
all 5457
imp 5458 89
imp 3502 5459
imp 5460 89
imp 5461 89
imp 267 5462
imp 5463 89
= 70 268
imp 5465 89
all 5466
imp 5467 89
imp 272 280
imp 1671 5469
all 5470
imp 5471 89
imp 263 5472
imp 5473 89
imp 5474 89
imp 5468 5475
imp 5476 89
imp 1671 525
all 5478
imp 5479 89
imp 276 5480
imp 5481 89
imp 5482 89
imp 272 5483
imp 5484 89
imp 5485 114
imp 5477 5486
all 5487
imp 1142 281
all 5489
imp 5490 89
imp 267 5491
imp 5492 89
imp 5493 89
imp 1710 5494
imp 5495 89
imp 1142 290
all 5497
imp 5498 89
imp 280 5499
imp 5500 89
imp 5501 89
imp 1671 5502
imp 5503 89
imp 5504 114
imp 5496 5505
all 5506
all 5507
spec 303 17 1501
spec 5508 5 5509
spec 5488 1 5510
spec 300 5 5511
mp 672 5512 1501
= 372 122
imp 5514 89
all 5515
imp 5516 89
imp 276 276
imp 255 5518
all 5519
imp 5520 89
imp 5517 5521
imp 5522 89
imp 5523 89
imp 432 5524
imp 5525 89
spec 309 17 1501
mp 5402 5527 1501
refl 17
law 5529
subst 366 17 0 5528 5530
spec 319 5 1501
subst 5526 0 17 5531 5532
mp 5464 5513 5533
refl 1
law 5535
subst 5455 1 5 5534 5536
= 5436 1
+ 5448 5
+ 5452 17
= 1 5540
= 5540 1
+ 0 5
spec 3 5 1501
= 5540 42
= 5452 1
+ 0 0
add0 0
law 5548
+ 0 5447
+ 0 5444
= 5551 2
mul0 5
law 5553
refl 5550
law 5555
subst 5552 5447 0 5554 5556
+ 1 5444
= 5452 5558
mul0 17
law 5560
refl 5448
law 5562
subst 5559 5444 0 5561 5563
subst 5546 5550 5547 5557 5564
subst 5546 5547 0 5549 5565
refl 5539
law 5567
subst 5545 5448 0 5566 5568
subst 5542 5543 5 5544 5569
subst 5541 5539 5 5570 5568
+ 0 5445
+ 0 2607
= 5573 2
spec 53 5 1501
refl 5572
law 5576
subst 5574 5445 5 5575 5577
+ 1 2607
= 5436 5579
refl 5446
law 5581
subst 5580 5444 0 5561 5582
subst 5538 5572 5543 5578 5583
subst 5538 5543 5 5544 5584
subst 5538 5 5539 5571 5585
subst 5454 5 1 5537 5586
mp 5450 5451 5587
intro 5588
mp 5442 5443 5589
intro 5590
mp 5433 5434 5591
intro 5592
mp 5421 5422 5593
intro 5594
intro 5595
intro 5596
gen 5597
gen 5598
gen 5599
mp 5406 5407 5600
imp 365 89
imp 1111 391
+ 490 5
= 5604 122
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 552 5609
imp 5610 89
imp 1646 5611
imp 5612 89
imp 5603 5613
imp 5614 89
imp 5615 89
all 5616
imp 390 366
= 401 137
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 400 5623
imp 5624 89
imp 396 5625
imp 5626 89
imp 5618 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
spec 416 5 1501
spec 5632 17 5633
+ 4520 268
= 4519 5635
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
+ 3999 2916
+ 992 1517
+ 5650 694
= 5649 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
= 179 268
imp 5665 89
all 5666
imp 5667 89
imp 5668 5606
imp 5669 89
+ 701 690
+ 455 692
+ 5672 694
= 5671 5673
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 1671 276
imp 280 5686
all 5687
imp 5688 89
imp 3607 5689
imp 5690 89
imp 5691 89
imp 424 5692
imp 5693 89
= 25 694
imp 5695 89
all 5696
imp 5697 89
= 123 688
imp 5699 89
all 5700
imp 5701 89
imp 1142 255
imp 276 5703
all 5704
imp 5705 89
imp 1671 5706
imp 5707 89
imp 5708 89
imp 280 5709
imp 5710 89
+ 723 3651
+ 726 1235
+ 5713 137
= 5712 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5711 5727
imp 5702 5728
= 138 685
imp 5730 89
all 5731
imp 5732 89
imp 272 664
all 5734
imp 5735 89
imp 255 5736
imp 5737 89
imp 5738 89
imp 276 5739
imp 5740 89
+ 699 724
+ 704 457
+ 5743 137
= 5742 5744
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5741 5757
imp 5733 5758
all 5759
= 123 1057
imp 5761 89
all 5762
imp 5763 89
imp 5764 742
all 5765
all 5766
spec 5767 5 1501
spec 5760 137 5768
spec 5729 17 5769
= 179 1082
imp 5771 89
all 5772
imp 5773 89
= 606 6
imp 5775 89
all 5776
imp 5777 89
imp 5778 131
spec 419 5 1501
spec 5779 268 5780
= 3412 1082
imp 5782 89
all 5783
imp 5784 89
= 606 694
imp 5786 89
all 5787
imp 5788 89
= 4709 5
imp 5790 89
all 5791
imp 5792 89
= 606 5
imp 5794 89
all 5795
imp 5796 89
imp 5793 5797
imp 5789 5798
= 585 17
imp 5800 89
all 5801
imp 5802 89
= 585 5
imp 5804 89
all 5805
imp 5806 89
imp 118 5807
imp 5803 5808
all 5809
spec 135 6 1501
spec 5810 137 5811
spec 5799 586 5812
mp 5668 5813 1501
mp 5785 5814 1501
mp 5774 5781 5815
mp 5698 5770 5816
imp 272 5686
all 5818
imp 5819 89
imp 3607 5820
imp 5821 89
imp 5822 89
imp 3611 5823
imp 5824 89
+ 122 919
= 918 5826
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
+ 137 1517
= 2889 5834
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 1671 5703
all 5842
imp 5843 89
imp 1671 5844
imp 5845 89
imp 5846 89
imp 272 5847
imp 5848 89
imp 5849 5711
imp 5841 5850
imp 1157 255
imp 1142 5852
all 5853
imp 5854 89
imp 1142 5855
imp 5856 89
imp 5857 89
imp 1671 5858
imp 5859 89
imp 280 5852
all 5861
imp 5862 89
imp 1142 5863
imp 5864 89
imp 5865 89
imp 255 5866
imp 5867 89
imp 5860 5868
imp 2915 5869
all 5870
imp 1272 255
imp 276 5872
all 5873
imp 5874 89
imp 1157 5875
imp 5876 89
imp 5877 89
imp 280 5878
imp 5879 89
imp 280 5872
all 5881
imp 5882 89
imp 1157 5883
imp 5884 89
imp 5885 89
imp 255 5886
imp 5887 89
imp 5880 5888
imp 1966 5889
all 5890
all 5891
spec 546 137 1501
spec 5892 122 5893
spec 5871 5 5894
spec 5851 17 5895
= 928 973
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
= 2932 1910
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
= 1526 5834
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5910 5917
= 1535 1729
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 1945 5925
all 5926
spec 510 137 1501
spec 5927 5 5928
spec 5918 122 5929
= 5 122
imp 1166 5931
+ 457 17
= 5933 137
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
imp 5668 5938
imp 5939 89
imp 1684 5940
imp 5941 89
imp 5932 5942
imp 5943 89
imp 3684 957
= 3687 268
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 1688 5950
imp 5951 89
imp 1723 5952
imp 5953 89
imp 5945 5954
imp 5955 89
= 1526 1858
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5956 5963
imp 390 1779
= 401 694
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
imp 400 5970
imp 5971 89
imp 396 5972
imp 5973 89
imp 5965 5974
imp 5975 89
+ 688 372
= 443 5977
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 5976 5984
all 5985
spec 662 122 1501
spec 5986 137 5987
spec 5964 5 5988
mp 5944 5989 1501
mp 5903 5930 5990
mp 5833 5896 5991
imp 3629 5849
imp 3650 5868
all 5994
spec 683 137 1501
spec 5995 122 5996
spec 5993 17 5997
mp 3620 5998 1501
mp 5825 5992 5999
mp 5694 5817 6000
+ 3767 690
+ 1233 692
+ 6003 688
= 6002 6004
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
* 1185 122
+ 6018 3651
+ 1345 1235
+ 6020 685
= 6019 6021
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
* 1299 122
+ 6035 4603
+ 1435 1347
+ 6037 1057
= 6036 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
v n12
* 6052 122
* 1299 17
+ 6053 6054
* 6052 5
+ 6056 1437
+ 6057 1185
= 6055 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
+ 268 4629
* 1299 6072
+ 6073 4603
= 6074 6038
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
spec 6069 499 1501
+ 137 723
* 1185 6086
* 1057 268
+ 6087 6088
= 6089 6021
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
spec 6082 122 1501
+ 122 724
* 1057 6098
* 685 137
+ 6099 6100
+ 5 2617
* 1057 6102
+ 6103 692
+ 6104 688
= 6101 6105
imp 6106 89
all 6107
imp 6108 89
spec 6094 4206 1501
* 685 499
+ 6111 699
* 685 4206
+ 6113 704
+ 6114 694
= 6112 6115
spec 6107 5 1501
+ 6100 268
= 6118 688
+ 6088 694
= 6120 685
+ 1927 3767
+ 797 1235
+ 6123 688
= 6122 6124
+ 1 2617
* 1057 6126
+ 6127 690
+ 6128 688
= 6101 6129
imp 6125 6130
imp 6121 6131
* 1185 694
+ 6133 688
= 6134 1057
+ 2867 3796
+ 704 1347
+ 6137 685
= 6136 6138
* 1185 3288
+ 6140 6088
+ 1 2720
* 1185 6142
+ 6143 1233
+ 6144 685
= 6141 6145
imp 6139 6146
imp 6135 6147
all 6148
* 1299 688
+ 6150 685
= 6151 1185
* 685 694
+ 6153 6054
+ 992 1437
+ 6155 1057
= 6154 6156
* 1299 1526
+ 6158 6133
* 688 694
+ 1 6160
* 1299 6161
+ 6162 1345
+ 6163 1057
= 6159 6164
imp 6157 6165
imp 6152 6166
all 6167
all 6168
* 6052 685
+ 6170 1057
= 6171 1299
* 6052 17
+ 3767 6173
* 6052 1
+ 1233 6175
+ 6176 1185
= 6174 6177
* 6052 1535
+ 6179 6035
+ 1 3999
* 6052 6181
+ 6182 1435
+ 6183 1185
= 6180 6184
imp 6178 6185
imp 6172 6186
all 6187
all 6188
all 6189
v n13
* 6191 1057
+ 6192 137
= 6193 6052
* 6191 17
+ 611 6195
* 6191 1
+ 488 6197
+ 6198 1299
= 6196 6199
* 6191 1559
+ 6201 6053
+ 1 3767
* 6191 6203
+ 6204 6056
+ 6205 1299
= 6202 6206
imp 6200 6207
imp 6194 6208
all 6209
all 6210
all 6211
all 6212
v n14
* 6214 268
+ 6215 137
= 6216 6191
* 6214 17
+ 611 6218
* 6214 1
+ 488 6220
+ 6221 6052
= 6219 6222
* 6214 697
* 6191 122
+ 6224 6225
* 6214 702
* 6191 5
+ 6227 6228
+ 6229 6052
= 6226 6230
imp 6223 6231
imp 6217 6232
all 6233
all 6234
all 6235
all 6236
all 6237
v n15
* 6239 268
+ 6240 137
= 6241 6214
* 6239 17
+ 611 6243
* 6239 1
+ 488 6245
+ 6246 694
= 6244 6247
* 6239 697
* 6214 122
+ 6249 6250
* 6239 702
* 6214 5
+ 6252 6253
+ 6254 694
= 6251 6255
imp 6248 6256
imp 6242 6257
all 6258
all 6259
all 6260
all 6261
all 6262
all 6263
v n16
* 6265 268
+ 6266 137
= 6267 688
* 6265 17
+ 611 6269
* 6265 1
+ 488 6271
+ 6272 694
= 6270 6273
* 6265 697
+ 6275 699
* 6265 702
+ 6277 704
+ 6278 694
= 6276 6279
imp 6274 6280
imp 6268 6281
all 6282
all 6283
all 6284
all 6285
all 6286
all 6287
all 6288
spec 717 685 1501
spec 6289 688 6290
spec 6264 694 6291
spec 6238 137 6292
spec 6213 268 6293
spec 6190 122 6294
spec 6169 17 6295
spec 6149 5 6296
spec 6132 1 6297
mp 6119 6298 1501
mp 5674 6299 1501
mp 6116 6117 6300
intro 6301
mp 6109 6110 6302
intro 6303
mp 6096 6097 6304
intro 6305
mp 6084 6085 6306
intro 6307
mp 6071 1501 6308
intro 6309
gen 6310
mp 5676 1501 6311
intro 6312
dne 6313
mp 6051 1501 6314
intro 6315
gen 6316
mp 5679 1501 6317
intro 6318
dne 6319
mp 6034 1501 6320
intro 6321
gen 6322
mp 5682 1501 6323
intro 6324
dne 6325
mp 6017 1501 6326
intro 6327
gen 6328
mp 5685 6001 6329
intro 6330
dne 6331
intro 6332
mp 5668 1501 1501
mp 5605 6334 1501
intro 6335
mp 5670 6333 6336
mp 5664 1501 6337
intro 6338
gen 6339
mp 5607 1501 6340
intro 6341
dne 6342
intro 6343
mp 5608 1501 1501
intro 6345
intro 6346
mp 5610 1501 6347
intro 6348
dne 6349
mp 5608 6344 6350
intro 6351
mp 552 1501 1501
intro 6353
intro 6354
mp 5610 1501 6355
intro 6356
dne 6357
mp 552 6352 6358
intro 6359
mp 5612 1501 1501
intro 6361
intro 6362
mp 5614 1501 6363
intro 6364
dne 6365
= 0 122
imp 6367 89
= 2 137
imp 6369 89
all 6370
imp 6371 89
= 0 1
imp 6373 89
imp 6374 230
imp 112 6375
spec 220 0 1501
spec 6376 122 6377
spec 112 122 1501
mp 6372 6378 6379
refl 0
law 6381
subst 201 0 122 1501 6382
mp 1111 1501 6383
intro 6384
mp 6368 6380 6385
mp 1646 6366 6386
mp 5611 6360 6387
mp 5648 1501 6388
intro 6389
gen 6390
mp 5617 5634 6391
intro 6392
dne 6393
mp 741 1501 6394
intro 6395
subst 366 17 0 1501 5530
subst 5526 0 17 6397 5532
mp 5464 5513 6398
subst 5455 1 5 6399 5536
subst 5454 5 1 6400 5586
mp 5450 5451 6401
intro 6402
mp 5442 5443 6403
intro 6404
mp 5433 5434 6405
intro 6406
mp 5421 5422 6407
intro 6408
mp 741 1501 6409
intro 6410
mp 5602 6396 6411
intro 6412
dne 6413
intro 6414
intro 6415
gen 6416
gen 6417
gen 6418
intro 6419
gen 6420
mp 5398 5601 6421
mp 747 5388 6422
intro 6423
+ 122 797
* 1057 6425
+ 6426 2026
+ 5 1927
* 1057 6428
+ 6429 2046
+ 6430 688
= 6427 6431
* 1057 694
+ 6433 268
= 1 6434
refl 687
law 6436
subst 6435 687 688 1501 6437
refl 688
law 6439
subst 1273 688 687 6438 6440
* 6434 137
+ 6426 6442
= 6443 1
* 686 145
+ 691 6445
* 687 5
+ 703 6447
+ 6448 694
+ 2617 3767
* 6433 143
+ 6450 6451
= 6452 1
+ 695 6445
+ 724 1233
+ 6455 688
+ 6456 6451
= 6457 1
* 5 5149
* 122 5149
+ 6460 694
+ 6459 6461
+ 2071 6462
+ 4899 6463
* 6434 17
+ 6429 6465
+ 6466 688
= 1 6467
= 6467 1
+ 6459 6460
+ 2071 6470
+ 4899 6471
+ 6472 694
* 694 1057
* 17 6474
* 137 6474
+ 6475 6476
+ 2958 6477
+ 1058 6478
+ 6479 688
= 6480 1
+ 6471 694
+ 4899 6482
+ 6478 688
+ 1058 6484
+ 1058 1
= 6485 6486
= 6484 1
+ 6470 694
+ 2071 6489
+ 6477 688
+ 2958 6491
+ 2958 1
= 6492 6493
+ 6477 1
+ 6476 1
+ 6475 6496
= 6495 6497
* 688 1185
* 122 6499
+ 6500 5
+ 6501 1
+ 6500 8
= 6502 6503
all 6504
spec 23 6459 1501
spec 6505 6460 6506
spec 6498 694 6507
refl 6490
law 6509
subst 6494 6489 6462 6508 6510
+ 6478 1
+ 2958 6495
= 6512 6513
+ 4198 5
+ 6515 1
+ 4198 8
= 6516 6517
all 6518
spec 23 2071 1501
spec 6519 6470 6520
spec 6514 694 6521
subst 6488 6490 6463 6511 6522
refl 6483
law 6524
subst 6487 6482 6463 6523 6525
+ 6479 1
+ 1058 6512
= 6527 6528
* 17 1185
+ 6530 5
+ 6531 1
+ 6530 8
= 6532 6533
all 6534
spec 23 4899 1501
spec 6535 6471 6536
spec 6529 694 6537
subst 6481 6483 6464 6526 6538
+ 1 688
= 6467 6540
= 6466 1
+ 4899 6460
+ 2071 6459
+ 6543 6544
+ 1058 6476
+ 2958 6475
+ 6546 6547
= 6548 1
+ 6460 6544
+ 4899 6550
+ 6476 6547
+ 1058 6552
= 6553 6486
= 6552 1
+ 6460 6459
+ 2071 6556
+ 6476 6475
+ 2958 6558
= 6559 6493
+ 1 6476
= 6496 6561
spec 15 6460 1501
spec 6562 6459 6563
refl 6557
law 6565
subst 6560 6556 6470 6564 6566
+ 6476 6493
+ 2958 6496
= 6568 6569
* 268 6499
+ 6571 8
+ 6571 1
+ 5 6573
= 6572 6574
all 6575
spec 34 6460 1501
spec 6576 2071 6577
spec 6570 6459 6578
subst 6555 6557 6471 6567 6579
refl 6551
law 6581
subst 6554 6550 6471 6580 6582
+ 6546 1
+ 1058 6496
= 6584 6585
spec 6535 6460 6536
spec 6586 6544 6587
subst 6549 6551 6472 6583 6588
+ 6543 6447
+ 6546 6465
= 6591 6584
= 6465 1
+ 137 5149
* 6594 5
+ 268 6474
* 6596 17
= 6597 1
* 5149 5
+ 488 6599
* 6474 17
+ 724 6601
= 6602 1
+ 2071 6599
+ 2958 6601
= 6605 6493
= 6601 1
* 268 5025
* 17 1057
* 694 6609
= 6610 1
* 3390 685
spec 4270 685 4271
* 455 685
* 797 1057
* 1 1057
= 6615 6616
refl 6614
law 6618
subst 6617 455 3390 3430 6619
= 1 6615
spec 4318 685 4319
subst 6621 6614 6608 6622 6619
subst 6611 6614 6612 6620 6623
subst 6611 6612 6459 6613 6624
* 268 992
* 694 3651
= 6627 919
= 1235 6616
spec 66 685 1501
spec 6629 5 6630
refl 6626
law 6632
subst 6628 992 5025 6631 6633
* 6474 1
* 694 1235
= 6635 6636
spec 4164 685 4165
spec 6637 5 6638
subst 6607 6626 6608 6634 6639
subst 6607 6608 6459 6625 6640
refl 6604
law 6642
subst 6606 6599 6459 6641 6643
+ 1 6601
= 6602 6645
spec 4254 5 4255
refl 6600
law 6648
subst 6646 488 2071 6647 6649
subst 6603 6604 6544 6644 6650
* 6596 1
+ 457 6635
= 6652 6653
+ 694 5
* 6655 1
+ 919 59
= 6656 6657
all 6658
spec 80 137 1501
spec 6659 5149 6660
spec 6654 5 6661
subst 6598 6600 6544 6651 6662
= 6465 2046
= 6434 1
+ 5149 137
+ 6474 1
+ 1 6474
= 6667 6668
spec 15 5149 1501
spec 6669 137 6670
= 6434 3413
spec 6629 268 6630
subst 6672 686 5149 6673 6437
subst 6665 6666 6594 6671 6674
refl 6447
law 6676
subst 6664 687 6594 6675 6677
subst 6593 6595 6544 6663 6678
refl 6590
law 6680
subst 6592 6447 6544 6679 6681
+ 1 6465
= 6466 6683
= 6429 1
* 685 4298
+ 5 4375
* 1057 6687
= 6688 1
* 685 4296
+ 692 6690
* 1057 4375
+ 1233 6692
= 6693 1
+ 4899 6690
+ 1058 6692
= 6696 6486
= 6692 1
* 122 686
* 137 6433
= 6700 490
refl 6699
law 6702
subst 6701 686 5149 6673 6703
* 4683 268
* 4810 1
* 137 1235
= 6706 6707
spec 2058 685 2059
spec 6708 268 6709
* 3999 268
* 4008 694
= 6712 3338
spec 6629 122 6630
refl 6711
law 6715
subst 6713 3999 4683 6714 6716
= 1 6712
* 4008 1
* 1057 490
= 6719 6720
* 1345 1
* 1185 59
= 6722 6723
all 6724
spec 86 685 1501
spec 6725 122 6726
spec 6721 268 6727
subst 6718 6711 6690 6728 6716
subst 6698 6711 6705 6717 6729
subst 6698 6705 6699 6710 6730
subst 6698 6699 6460 6704 6731
refl 6695
law 6733
subst 6697 6690 6460 6732 6734
+ 1 6692
= 6693 6736
spec 6629 1 6630
refl 6691
law 6739
subst 6737 692 4899 6738 6740
subst 6694 6695 6543 6735 6741
* 1185 8
+ 1345 1347
= 6743 6744
all 6745
spec 74 685 1501
spec 6746 1 6747
spec 5292 4296 6748
subst 6689 6691 6543 6742 6749
= 6429 1235
= 6428 8
spec 3339 122 3340
refl 702
law 6754
subst 6752 701 4296 6753 6755
refl 703
law 6757
subst 6751 702 4298 6756 6758
subst 6685 6686 6543 6750 6759
refl 6448
law 6761
subst 6684 703 6543 6760 6762
subst 6542 6590 6545 6682 6763
subst 6542 6545 6472 6589 6764
refl 6449
law 6766
subst 6541 6448 6472 6765 6767
subst 6469 6473 6464 6539 6768
subst 6468 6449 6464 6769 6767
+ 2071 694
+ 4899 6771
+ 6772 6470
+ 2958 688
+ 1058 6774
+ 6775 6477
= 6776 1
+ 6771 6470
+ 4899 6778
+ 6774 6477
+ 1058 6780
= 6781 6486
= 6780 1
+ 694 6470
+ 2071 6784
+ 688 6477
+ 2958 6786
= 6787 6493
= 6786 1
+ 694 6460
+ 6459 6790
+ 688 6476
+ 6475 6792
+ 6475 1
= 6793 6794
= 4721 6540
spec 15 694 1501
spec 6796 6460 6797
refl 6791
law 6799
subst 6795 6790 6461 6798 6800
+ 688 6794
+ 6475 4721
= 6802 6803
+ 685 8
+ 685 1
+ 5 6806
= 6805 6807
all 6808
spec 34 694 1501
spec 6809 6459 6810
spec 6804 6460 6811
subst 6789 6791 6462 6801 6812
refl 6785
law 6814
subst 6788 6784 6462 6813 6815
+ 6774 1
+ 2958 4721
= 6817 6818
spec 6519 694 6520
spec 6819 6470 6820
subst 6783 6785 6463 6816 6821
refl 6779
law 6823
subst 6782 6778 6463 6822 6824
+ 6775 1
+ 1058 6817
= 6826 6827
spec 6535 6771 6536
spec 6828 6470 6829
subst 6777 6779 6464 6825 6830
+ 6772 6445
+ 6775 6451
= 6833 6826
= 6451 1
+ 5 122
* 5149 6836
* 6474 3391
= 6838 1
* 5149 122
+ 6599 6840
* 6474 137
+ 6601 6842
= 6843 1
+ 6459 6840
+ 6475 6842
= 6846 6794
= 6842 1
* 268 4683
* 694 4810
= 6850 1
* 4296 685
* 4375 1
* 137 919
= 6853 6854
spec 2058 268 2059
spec 6855 685 6856
* 701 685
* 1927 1057
= 6859 6616
refl 6858
law 6861
subst 6860 701 4296 6753 6862
= 1 6859
* 1927 1
* 694 490
= 6865 6866
spec 4164 122 4165
spec 6867 685 6868
subst 6864 6858 6849 6869 6862
subst 6851 6858 6852 6863 6870
subst 6851 6852 6460 6857 6871
* 268 3999
* 694 4008
= 6874 919
refl 6873
law 6876
subst 6875 3999 4683 6714 6877
spec 6637 122 6638
subst 6848 6873 6849 6878 6879
subst 6848 6849 6460 6872 6880
refl 6845
law 6882
subst 6847 6840 6460 6881 6883
+ 1 6842
= 6843 6885
refl 6841
law 6887
subst 6886 6599 6459 6641 6888
subst 6844 6845 6470 6884 6889
* 6474 25
+ 6601 6635
= 6891 6892
* 6499 8
* 6499 5
* 6499 1
+ 6895 6896
= 6894 6897
all 6898
spec 74 5149 1501
spec 6899 5 6900
spec 6893 122 6901
subst 6839 6841 6470 6890 6902
* 5149 145
* 6474 143
= 6905 6635
spec 3334 5 3335
refl 6904
law 6908
subst 6906 145 6836 6907 6909
* 1 143
= 6451 6911
refl 6445
law 6913
subst 6912 686 5149 6673 6914
subst 6835 6904 6837 6910 6915
subst 6835 6837 6470 6903 6916
refl 6832
law 6918
subst 6834 6445 6470 6917 6919
+ 1 6451
= 6457 6921
= 6456 1
+ 4899 2071
+ 6924 694
+ 1058 2958
+ 6926 1
+ 1058 6493
= 6927 6928
spec 6535 2071 6536
spec 6929 694 6930
= 6456 6540
= 6455 1
+ 2071 4899
+ 1 2958
= 6493 6935
spec 15 2071 1501
spec 6936 4899 6937
+ 2071 692
+ 2958 1233
= 6940 6493
refl 6939
law 6942
subst 6941 692 4899 6738 6943
+ 1 1233
= 6455 6945
refl 693
law 6947
subst 6946 488 2071 6647 6948
subst 6933 6939 6934 6944 6949
subst 6933 6934 6924 6938 6950
refl 695
law 6952
subst 6932 693 6924 6951 6953
subst 6923 6925 6772 6931 6954
refl 6454
law 6956
subst 6922 695 6772 6955 6957
subst 6458 6832 6773 6920 6958
subst 6458 6773 6464 6831 6959
subst 6458 6464 6449 6770 6960
= 6452 6921
refl 6446
law 6963
subst 6962 691 695 1501 6964
subst 6453 6454 6449 6961 6965
* 17 685
+ 3703 6460
+ 6967 6968
+ 6459 6969
= 1 6452
+ 6967 3703
+ 6972 6470
* 122 1057
+ 6974 3769
+ 6975 6477
= 6976 1
+ 6459 6968
+ 6967 6978
+ 6974 6794
+ 6974 1
+ 6475 6981
= 6980 6982
* 137 1185
+ 6984 8
+ 6984 1
+ 5 6986
= 6985 6987
all 6988
spec 34 6967 1501
spec 6989 6459 6990
spec 6983 6968 6991
+ 3703 6470
+ 6967 6993
+ 3769 6477
+ 6974 6995
= 6996 6981
+ 3769 6794
+ 3769 1
+ 6475 6999
= 6998 7000
+ 3922 8
+ 3922 1
+ 5 7003
= 7002 7004
all 7005
spec 34 3703 1501
spec 7006 6459 7007
spec 7001 6460 7008
refl 6994
law 7010
subst 6997 6993 6978 7009 7011
+ 6975 1
+ 6974 6999
= 7013 7014
+ 6984 5
+ 7016 1
= 7017 6985
all 7018
spec 23 6967 1501
spec 7019 3703 7020
spec 7015 6470 7021
subst 6977 6994 6979 7012 7022
subst 6977 6979 6970 6992 7023
+ 6972 6445
+ 6975 6451
= 7026 7013
refl 7025
law 7028
subst 7027 6445 6470 6917 7029
= 6450 1
+ 3703 6967
+ 1 3769
= 6999 7033
spec 15 3703 1501
spec 7034 6967 7035
+ 3703 690
+ 3769 3767
= 7038 6999
spec 6629 17 6630
refl 7037
law 7041
subst 7039 690 6967 7040 7042
= 6450 6203
spec 4254 122 4255
refl 691
law 7046
subst 7044 611 3703 7045 7047
subst 7031 7037 7032 7043 7048
subst 7031 7032 6972 7036 7049
subst 6962 691 6972 7050 6964
subst 6453 7025 6973 7030 7051
subst 6453 6973 6970 7024 7052
subst 6971 6446 6970 7053 6964
+ 6459 6967
+ 7055 6968
+ 6475 6974
+ 7057 1
= 7058 6982
spec 6505 6967 6506
spec 7059 6968 7060
* 687 122
+ 7055 7062
+ 7057 6442
= 7064 7058
= 6442 1
* 6594 122
* 6596 137
= 7068 1
+ 611 6840
+ 2617 6842
= 7071 1
+ 3703 6840
+ 3769 6842
= 7074 6999
refl 7073
law 7076
subst 7075 6840 6460 6881 7077
= 7071 6885
refl 7070
law 7080
subst 7079 611 3703 7045 7081
subst 7072 7073 6968 7078 7082
spec 6654 122 6661
subst 7069 7070 6968 7083 7084
= 6442 2026
refl 7062
law 7087
subst 7086 687 6594 6675 7088
subst 7066 7067 6968 7085 7089
refl 7063
law 7091
subst 7065 7062 6968 7090 7092
+ 1 6442
= 6443 7094
= 6426 1
+ 3390 17
* 685 7097
+ 3396 122
* 1057 7099
= 7100 1
* 685 3390
+ 7102 690
* 1057 3396
+ 7104 3767
= 7105 1
+ 6459 690
+ 6475 3767
= 7108 6794
refl 7107
law 7110
subst 7109 690 6967 7040 7111
= 7105 6203
= 7104 1
* 5 686
* 17 6433
= 7116 70
refl 7115
law 7118
subst 7117 686 5149 6673 7119
* 5025 268
* 6609 1
* 17 1235
= 7122 7123
spec 2040 685 2041
spec 7124 268 7125
* 992 268
* 3651 694
= 7128 3338
refl 7127
law 7130
subst 7129 992 5025 6631 7131
= 1 7128
* 3651 1
* 1057 70
= 7134 7135
spec 6725 5 6726
spec 7136 268 7137
subst 7133 7127 7102 7138 7131
subst 7114 7127 7121 7132 7139
subst 7114 7121 7115 7126 7140
subst 7114 7115 6459 7120 7141
refl 7103
law 7143
subst 7113 7102 6459 7142 7144
subst 7106 7107 7055 7112 7145
* 1057 3401
+ 7104 1235
= 7147 7148
spec 6746 3390 6747
spec 7149 17 7150
subst 7101 7103 7055 7146 7151
= 6426 1235
= 6425 1
+ 17 3390
spec 3215 3390 3216
= 6425 123
refl 697
law 7158
subst 7157 455 3390 3430 7159
subst 7154 7155 7097 7156 7160
refl 698
law 7162
subst 7153 697 7097 7161 7163
subst 7096 7098 7055 7152 7164
+ 698 7062
refl 7166
law 7167
subst 7095 698 7055 7165 7168
subst 6444 7063 7056 7093 7169
subst 6444 7056 6970 7061 7170
subst 6444 6970 6446 7054 7171
subst 6444 6446 6449 6966 7172
subst 6432 687 688 6441 7173
intro 7174
intro 7175
gen 7176
gen 7177
gen 7178
gen 7179
gen 7180
gen 7181
gen 7182
gen 7183
gen 7184
mp 718 6424 7185
intro 7186
mp 669 1501 1501
intro 7188
intro 7189
mp 671 1501 7190
intro 7191
dne 7192
mp 255 1501 1501
intro 7194
intro 7195
mp 668 7193 7196
intro 7197
dne 7198
mp 255 1501 7199
mp 280 1501 1501
intro 7201
intro 7202
mp 671 1501 7203
intro 7204
dne 7205
mp 280 1501 7206
mp 286 1501 1501
intro 7208
intro 7209
mp 288 1501 7210
intro 7211
dne 7212
mp 283 1501 1501
intro 7214
intro 7215
mp 285 7213 7216
intro 7217
dne 7218
spec 282 1 7219
mp 276 7220 1501
mp 280 7221 1501
intro 7222
intro 7223
gen 7224
mp 674 7207 7225
intro 7226
mp 677 7200 7227
intro 7228
intro 7229
gen 7230
gen 7231
gen 7232
mp 684 7187 7233
intro 7234
imp 365 201
+ 158 1
= 7237 137
imp 7238 89
imp 552 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 371 7244
imp 7245 89
imp 7236 7246
imp 7247 89
imp 7248 89
all 7249
= 351 268
imp 7251 89
imp 350 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 396 7257
imp 7258 89
imp 571 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
spec 579 17 1501
spec 7264 5 7265
+ 268 490
= 489 7267
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
spec 7272 1 1501
+ 5 70
+ 122 5444
= 7276 7277
spec 654 0 1501
= 443 1
+ 158 17
= 7281 1
+ 137 5435
= 1 7283
= 7283 1
add0 122
law 7286
= 7283 138
refl 7277
law 7289
subst 7288 5444 0 5561 7290
subst 7285 3223 122 7287 7291
subst 7284 7277 122 7292 7290
imp 365 5931
= 179 122
imp 7295 89
all 7296
imp 7297 89
+ 372 17
= 7299 137
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 7298 7304
imp 7305 89
imp 371 7306
imp 7307 89
imp 7294 7308
imp 7309 89
imp 1111 390
= 157 268
imp 7312 89
imp 620 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 1646 7318
imp 7319 89
imp 7311 7320
imp 7321 89
imp 1111 957
= 5604 268
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 552 7328
imp 7329 89
imp 1646 7330
imp 7331 89
imp 7323 7332
imp 7333 89
imp 7334 7238
imp 7322 7335
imp 1166 390
+ 724 1
= 7338 694
imp 7339 89
imp 1688 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 1684 7345
imp 7346 89
imp 7337 7347
imp 7348 89
imp 1166 1779
+ 457 5
= 7351 694
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 620 7356
imp 7357 89
imp 1684 7358
imp 7359 89
imp 7350 7360
imp 7361 89
imp 7362 622
imp 7349 7363
all 7364
= 554 688
imp 7366 89
imp 552 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 371 7372
imp 7373 89
imp 548 7374
imp 7375 89
imp 365 1143
= 373 688
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
imp 350 7382
imp 7383 89
imp 371 7384
imp 7385 89
imp 7377 7386
imp 7387 89
= 351 694
imp 7388 7389
imp 7376 7390
all 7391
all 7392
spec 650 122 1501
spec 7393 17 7394
spec 7365 1 7395
spec 7336 5 7396
mp 7248 7397 1501
mp 7310 7398 1501
subst 7282 122 7277 7293 7399
+ 2046 5
= 1 7281
= 7281 42
refl 401
law 7404
subst 7403 70 2046 2352 7405
subst 7402 401 7401 7406 7405
+ 5 2046
spec 5099 2046 5100
= 443 25
refl 7276
law 7411
subst 7410 70 2046 2352 7412
subst 7280 7408 7401 7409 7413
subst 7280 7401 401 7407 7414
subst 7280 401 7277 7400 7415
mp 7278 7279 7416
intro 7417
mp 656 7275 7418
intro 7419
mp 7274 1501 7420
intro 7421
gen 7422
mp 7250 7266 7423
intro 7424
dne 7425
intro 7426
gen 7427
gen 7428
gen 7429
mp 663 7235 7430
intro 7431
imp 1111 365
+ 611 1
= 7434 268
imp 7435 89
imp 620 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
imp 1646 7441
imp 7442 89
imp 7433 7443
imp 7444 89
imp 7334 558
imp 7445 7446
imp 1646 7447
imp 7362 625
imp 7349 7449
imp 1684 7450
all 7451
imp 7389 89
imp 350 7453
imp 7454 89
imp 7388 7455
imp 7376 7456
imp 371 7457
all 7458
all 7459
spec 644 122 1501
spec 7460 17 7461
spec 7452 5 7462
spec 7448 1 7463
= 0 17
imp 7465 89
= 2 122
imp 7467 89
all 7468
imp 7469 89
spec 6376 17 6377
spec 112 17 1501
mp 7470 7471 7472
subst 201 0 17 1501 6382
mp 365 1501 7474
intro 7475
mp 7466 7473 7476
mp 371 7464 7477
mp 565 7478 1501
mp 384 7479 1501
mp 352 1501 1501
intro 7481
intro 7482
mp 354 7480 7483
intro 7484
dne 7485
mp 352 1501 7486
intro 7487
+ 553 5
= 7489 1
mp 367 1501 1501
intro 7491
intro 7492
mp 383 1501 7493
intro 7494
dne 7495
mp 365 7496 1501
spec 3 1 1501
= 7489 13
= 553 1
* 0 5
spec 49 5 1501
= 553 2046
refl 69
law 7504
subst 7503 17 0 1501 7505
subst 7500 7501 0 7502 7506
refl 351
law 7508
subst 7499 69 0 7507 7509
subst 7490 2 1 7498 7510
subst 7490 1 122 7497 7511
mp 352 1501 7512
intro 7513
mp 5602 7488 7514
intro 7515
dne 7516
intro 7517
intro 7518
gen 7519
gen 7520
gen 7521
gen 7522
mp 651 7432 7523
intro 7524
mp 562 1501 1501
intro 7526
intro 7527
mp 564 1501 7528
intro 7529
dne 7530
mp 371 7531 1501
= 179 137
imp 7533 89
all 7534
imp 7535 89
= 7489 137
imp 7537 89
imp 7536 7538
imp 7539 89
+ 490 17
= 7541 268
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
imp 7536 7546
imp 7547 89
imp 610 7543
imp 7549 89
+ 2617 1
= 7551 694
imp 7552 89
imp 1688 7553
imp 7554 89
= 122 1
= 5 17
imp 7557 89
imp 7556 7558
+ 611 5
= 7560 268
imp 7561 89
imp 5668 7562
imp 7563 89
+ 2617 17
= 7565 694
imp 7566 89
imp 5789 7567
imp 7568 89
+ 455 1
= 7570 694
imp 7571 89
imp 1688 7572
imp 7573 89
= 137 5
imp 7575 628
imp 7576 89
imp 7574 7577
imp 7569 7578
= 585 688
imp 7580 89
all 7581
imp 7582 89
+ 2720 122
= 7584 688
imp 7585 89
imp 7583 7586
imp 7587 89
+ 726 1
= 7589 688
imp 7590 89
imp 1727 7591
imp 7592 89
= 268 5
imp 7556 89
imp 7594 7595
imp 7596 89
imp 7593 7597
imp 7588 7598
all 7599
= 606 685
imp 7601 89
all 7602
imp 7603 89
+ 6160 17
= 7605 685
imp 7606 89
imp 7604 7607
imp 7608 89
= 7 685
imp 7610 89
all 7611
imp 7612 89
+ 704 1
= 7614 685
imp 7615 89
imp 7613 7616
imp 7617 89
= 694 5
imp 7619 628
imp 7620 89
imp 7618 7621
imp 7609 7622
all 7623
all 7624
= 606 1057
imp 7626 89
all 7627
imp 7628 89
= 4656 1057
imp 7630 89
imp 7629 7631
imp 7632 89
= 7 1057
imp 7634 89
all 7635
imp 7636 89
+ 992 1
= 7638 1057
imp 7639 89
imp 7637 7640
imp 7641 89
imp 7642 630
imp 7633 7643
all 7644
all 7645
all 7646
= 612 1185
imp 7648 89
imp 610 7649
imp 7650 89
= 621 1185
imp 7652 89
imp 620 7653
imp 7654 89
imp 7655 630
imp 7651 7656
all 7657
all 7658
all 7659
all 7660
spec 637 268 1501
spec 7661 137 7662
spec 7647 122 7663
spec 7625 5 7664
spec 7600 1 7665
spec 7579 17 7666
mp 7564 7667 1501
mp 7550 7668 1501
mp 7557 1501 1501
intro 7670
intro 7671
mp 7559 7669 7672
intro 7673
dne 7674
subst 7555 5 17 7675 1501
intro 7676
mp 610 1501 1501
mp 7542 7678 1501
intro 7679
mp 7550 7677 7680
mp 616 1501 7681
intro 7682
gen 7683
mp 7544 1501 7684
intro 7685
dne 7686
intro 7687
mp 7545 1501 1501
intro 7689
intro 7690
mp 7547 1501 7691
intro 7692
dne 7693
mp 7545 7688 7694
intro 7695
mp 7536 1501 1501
intro 7697
intro 7698
mp 7547 1501 7699
intro 7700
dne 7701
mp 7536 7696 7702
intro 7703
= 5 137
imp 1111 7705
imp 1646 7548
imp 7707 89
imp 7706 7708
mp 7707 1501 1501
intro 7710
intro 7711
mp 7709 1501 7712
intro 7713
dne 7714
mp 1646 7715 1501
mp 7548 7704 7716
intro 7717
mp 555 1501 1501
intro 7719
intro 7720
mp 557 1501 7721
intro 7722
dne 7723
mp 555 7718 7724
intro 7725
mp 557 1501 6355
intro 7727
dne 7728
mp 552 7726 7729
intro 7730
mp 558 7731 1501
mp 7540 1501 7732
intro 7733
gen 7734
mp 560 7532 7735
intro 7736
dne 7737
intro 7738
intro 7739
intro 7740
gen 7741
gen 7742
gen 7743
gen 7744
mp 645 7525 7745
intro 7746
= 268 203
imp 7748 89
all 7749
spec 321 137 1501
= 226 328
imp 7752 89
all 7753
imp 7754 89
= 226 584
imp 7756 89
all 7757
imp 7758 89
imp 5807 230
imp 7759 7760
spec 1835 178 1836
spec 7761 137 7762
spec 1843 17 1844
mp 7470 7764 7472
mp 7755 7763 7765
intro 7678
intro 7767
mp 615 1501 7768
intro 7769
dne 7770
mp 610 7766 7771
mp 1684 7751 7772
= 137 17
imp 626 89
imp 7774 7775
imp 7776 89
= 585 6
imp 7778 89
all 7779
imp 7780 89
* 203 137
+ 7782 122
= 7783 694
imp 7784 89
imp 7781 7785
imp 7786 89
* 203 17
+ 7788 5
= 7789 694
imp 7790 89
imp 183 7791
imp 7792 89
= 123 268
imp 7794 89
all 7795
imp 7796 89
= 3412 122
imp 7798 89
all 7799
imp 7800 89
= 8 694
imp 7802 89
all 7803
imp 7804 89
= 268 1
imp 7805 7806
imp 5793 7807
spec 224 137 1501
spec 7808 17 7809
= 606 178
imp 7811 89
all 7812
imp 7813 89
* 6 122
+ 7815 17
= 7816 688
+ 58 137
= 7818 688
= 8 137
imp 7820 89
all 7821
imp 7822 89
imp 7819 7823
imp 7817 7824
imp 7814 7825
= 585 328
imp 7827 89
all 7828
imp 7829 89
* 178 5
+ 7831 122
= 7832 685
* 178 1
+ 7834 268
= 7835 685
imp 7836 214
imp 7833 7837
imp 7830 7838
all 7839
= 1081 584
imp 7841 89
all 7842
imp 7843 89
* 328 5
+ 7845 137
= 7846 1057
+ 333 17
= 7848 1057
imp 7849 214
imp 7847 7850
imp 7844 7851
all 7852
all 7853
= 592 1185
= 595 1185
imp 7856 214
imp 7855 7857
imp 590 7858
all 7859
all 7860
all 7861
= 592 1299
= 595 1299
imp 7864 214
imp 7863 7865
imp 590 7866
all 7867
all 7868
all 7869
all 7870
spec 604 694 1501
spec 7871 1 7872
spec 7862 5 7873
spec 7854 122 7874
spec 7840 17 7875
spec 7826 137 7876
mp 183 7877 1501
mp 7790 7878 1501
mp 7784 7879 1501
mp 7801 7810 7880
= 1081 178
imp 7882 89
all 7883
imp 7884 89
* 6 268
+ 7886 137
= 7887 688
+ 58 17
= 7889 688
imp 7890 7805
imp 7888 7891
imp 7885 7892
+ 1082 1
= 7894 328
imp 7895 89
all 7896
imp 7897 89
+ 7831 268
= 7899 685
+ 7834 122
= 7901 685
imp 7902 214
imp 7900 7903
imp 7898 7904
all 7905
+ 1205 1
= 7907 584
imp 7908 89
all 7909
imp 7910 89
+ 7845 694
= 7912 1057
imp 7913 7850
imp 7911 7914
all 7915
all 7916
spec 7862 122 7873
spec 7917 5 7918
spec 7906 137 7919
spec 7893 17 7920
mp 7781 7921 1501
mp 7784 7922 1501
mp 7790 7923 1501
mp 7797 7881 7924
mp 7774 1501 7925
+ 7782 5
= 7783 7927
= 3333 42
imp 7929 7774
= 3413 13
imp 7931 7594
all 7932
spec 46 122 1501
spec 7933 5 7934
spec 7930 7782 7935
= 7887 1
= 688 1
= 7816 7889
refl 137
law 7940
subst 1779 137 17 7925 7941
refl 7789
law 7943
subst 7939 17 137 7942 7944
= 1 7816
subst 7946 7789 694 1501 7944
subst 7938 7789 7927 7945 7947
subst 7937 694 7927 7948 1501
mp 7928 7936 7949
mp 626 7926 7950
intro 7951
intro 7952
mp 7790 1501 1501
intro 7954
intro 7955
mp 7792 1501 7956
intro 7957
dne 7958
mp 7790 7953 7959
intro 7960
mp 183 1501 1501
intro 7962
intro 7963
mp 7792 1501 7964
intro 7965
dne 7966
mp 183 7961 7967
intro 7968
+ 2069 17
= 7970 688
imp 7971 89
imp 5797 7972
imp 7973 89
subst 7974 268 203 1501 1501
mp 7793 7969 7975
intro 7976
mp 7784 1501 1501
intro 7978
intro 7979
mp 7786 1501 7980
intro 7981
dne 7982
mp 7784 7977 7983
intro 7984
mp 7781 1501 1501
intro 7986
intro 7987
mp 7786 1501 7988
intro 7989
dne 7990
mp 7781 7985 7991
intro 7992
= 1081 5
imp 7994 89
all 7995
imp 7996 89
+ 3310 137
= 7998 688
imp 7999 89
imp 7997 8000
imp 8001 89
subst 8002 268 203 1501 1501
mp 7787 7993 8003
mp 7777 1501 8004
intro 8005
gen 8006
mp 7750 7773 8007
intro 8008
dne 8009
intro 8010
intro 8011
gen 8012
gen 8013
gen 8014
gen 8015
gen 8016
gen 8017
mp 638 7747 8018
intro 8019
* 586 17
+ 8021 137
s 8022
+ 8023 1
= 8024 8022
imp 8025 89
all 8026
imp 8027 89
spec 191 592 1501
* 586 5
+ 8030 122
+ 8031 1
= 8032 8022
imp 8033 89
all 8034
imp 8035 89
= 8024 8031
imp 8037 89
all 8038
imp 8039 89
* 1082 122
+ 8041 268
s 8042
+ 8043 1
* 1082 17
+ 8045 137
= 8044 8046
imp 8047 89
all 8048
imp 8049 89
+ 8046 1
= 8051 5
imp 8052 89
all 8053
imp 8054 89
= 8044 5
imp 8056 89
all 8057
imp 8058 89
imp 8055 8059
imp 8050 8060
* 1205 137
+ 8062 694
s 8063
+ 8064 1
= 8065 17
imp 8066 89
all 8067
imp 8068 89
= 8065 5
imp 8070 89
all 8071
imp 8072 89
imp 118 8073
imp 8069 8074
all 8075
s 592
spec 135 8077 1501
spec 8076 595 8078
spec 8061 592 8079
+ 8021 586
+ 8081 1
= 8082 8031
imp 8083 89
all 8084
imp 8085 89
= 8024 8081
imp 8087 89
all 8088
imp 8089 89
+ 8041 1082
= 8044 8091
imp 8092 89
all 8093
imp 8094 89
+ 8091 1
= 8096 5
imp 8097 89
all 8098
imp 8099 89
imp 8100 8059
imp 8095 8101
+ 591 584
spec 8076 8103 8078
spec 8102 595 8104
+ 8021 584
+ 8106 1
= 8107 8081
imp 8108 89
all 8109
imp 8110 89
= 8024 8106
imp 8112 89
all 8113
imp 8114 89
+ 8041 586
= 8044 8116
imp 8117 89
all 8118
imp 8119 89
+ 8116 1
= 8121 5
imp 8122 89
all 8123
imp 8124 89
imp 8125 8059
imp 8120 8126
+ 591 328
spec 8076 8128 8078
spec 8127 8103 8129
= 8077 8128
= 8023 1
imp 8132 8059
spec 120 8077 1501
spec 8133 8128 8134
= 1 8106
addS 591 122
law 8137
refl 8128
law 8139
subst 8136 8128 8077 8138 8140
mp 8131 8135 8141
mp 8115 8130 8142
+ 8021 1
= 8144 8021
imp 8145 89
all 8146
imp 8147 89
+ 8041 1
= 8149 8041
imp 8150 89
all 8151
imp 8152 89
+ 8041 5
= 8121 8154
imp 8155 89
all 8156
imp 8157 89
imp 7997 8158
imp 8153 8159
+ 8062 1
= 8161 8062
imp 8162 89
all 8163
imp 8164 89
+ 8062 17
+ 8166 1
+ 8062 5
= 8167 8168
imp 8169 89
all 8170
imp 8171 89
imp 118 8172
imp 8165 8173
all 8174
s 685
* 8176 268
+ 8177 1
= 8178 122
imp 8179 89
all 8180
imp 8181 89
+ 8177 17
+ 8183 1
= 8184 145
imp 8185 89
all 8186
imp 8187 89
imp 118 8188
imp 8182 8189
all 8190
all 8191
spec 154 591 1501
spec 8192 591 8193
spec 8175 328 8194
spec 8160 584 8195
spec 107 591 1501
mp 8148 8196 8197
mp 590 8198 1501
mp 8111 8143 8199
mp 8090 8105 8200
+ 8030 1
= 8202 8031
imp 8203 89
all 8204
imp 8205 89
= 8082 8030
imp 8207 89
all 8208
imp 8209 89
= 8096 8045
imp 8211 89
all 8212
imp 8213 89
+ 8045 1
= 8215 5
imp 8216 89
all 8217
imp 8218 89
imp 8219 8100
imp 8214 8220
+ 8062 1205
+ 8222 1
= 8223 17
imp 8224 89
all 8225
imp 8226 89
= 8223 5
imp 8228 89
all 8229
imp 8230 89
imp 118 8231
imp 8227 8232
all 8233
spec 135 8103 1501
spec 8234 594 8235
spec 8221 595 8236
* 586 178
+ 8238 1
= 8239 8030
imp 8240 89
all 8241
imp 8242 89
= 8082 8238
imp 8244 89
all 8245
imp 8246 89
* 1082 328
= 8096 8248
imp 8249 89
all 8250
imp 8251 89
+ 8248 1
= 8253 5
imp 8254 89
all 8255
imp 8256 89
imp 8257 8100
imp 8252 8258
* 584 6
spec 8234 8260 8235
spec 8259 594 8261
= 8103 8260
= 8081 1
imp 8264 8100
spec 120 8103 1501
spec 8265 8260 8266
= 1 8238
mulS 584 5
law 8269
refl 8260
law 8271
subst 8268 8260 8103 8270 8272
mp 8263 8267 8273
mp 8247 8262 8274
= 1081 586
imp 8276 89
all 8277
imp 8278 89
= 7894 1082
imp 8280 89
all 8281
imp 8282 89
= 8253 1083
imp 8284 89
all 8285
imp 8286 89
imp 5797 8287
imp 8283 8288
= 7907 1205
imp 8290 89
all 8291
imp 8292 89
* 1205 17
+ 8294 1
= 8295 1206
imp 8296 89
all 8297
imp 8298 89
imp 118 8299
imp 8293 8300
all 8301
+ 8176 1
= 8303 122
imp 8304 89
all 8305
imp 8306 89
* 8176 17
+ 8308 1
= 8309 158
imp 8310 89
all 8311
imp 8312 89
imp 118 8313
imp 8307 8314
all 8315
all 8316
spec 167 584 1501
spec 8317 584 8318
spec 8302 6 8319
spec 8289 1 8320
spec 107 584 1501
mp 8279 8321 8322
mp 196 8323 1501
mp 8243 8275 8324
mp 8210 8237 8325
= 595 595
spec 8204 17 1501
refl 595
law 8329
mp 8327 8328 8330
intro 8331
mp 8206 8326 8332
mp 8086 8201 8333
mp 8040 8080 8334
= 595 592
= 8031 1
imp 8337 8055
spec 120 595 1501
spec 8338 592 8339
= 1 8022
refl 592
law 8342
subst 8341 592 268 1501 8343
subst 8337 268 592 8344 1501
mp 8336 8340 8345
mp 8036 8335 8346
mp 8028 8029 8347
intro 8348
imp 214 89
spec 582 1 1501
spec 581 5 8351
mp 8350 8352 1501
mp 196 8349 8353
intro 8354
dne 8355
intro 8356
intro 8357
intro 8358
gen 8359
gen 8360
gen 8361
gen 8362
gen 8363
gen 8364
mp 605 8020 8365
intro 8366
imp 5455 89
spec 220 1 1501
spec 219 5 8369
imp 131 89
= 8 122
imp 8372 89
all 8373
imp 8374 89
imp 8371 8375
spec 216 5 1501
spec 8376 1 8377
mp 210 8378 1501
mp 214 8370 8379
imp 627 131
spec 120 5 1501
spec 8381 1 8382
subst 5455 1 5 1501 5536
mp 114 8383 8384
mp 118 1501 8385
intro 8386
mp 8368 8380 8387
intro 8388
gen 8389
gen 8390
mp 583 8367 8391
intro 8392
= 351 137
imp 8394 89
imp 350 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 230 8403
spec 363 5 1501
spec 8404 1 8405
spec 6376 1 6377
spec 112 1 1501
mp 112 8407 8408
subst 201 0 1 1501 6382
mp 201 1501 8410
intro 8411
mp 6374 8409 8412
mp 230 8406 8413
imp 7250 89
imp 1111 201
imp 625 89
all 8417
imp 8418 89
imp 1646 8419
imp 8420 89
imp 8416 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
spec 8424 5 1501
imp 558 7445
imp 625 7349
all 8429
imp 7455 7376
all 8431
all 8432
spec 569 122 1501
spec 8433 17 8434
spec 8430 5 8435
spec 8428 1 8436
mp 355 8437 1501
mp 565 8427 8438
intro 8439
mp 8426 1501 8440
intro 8441
gen 8442
mp 357 1501 8443
intro 8444
dne 8445
mp 8415 1501 8446
intro 8447
gen 8448
mp 360 8414 8449
intro 8450
dne 8451
mp 578 1501 8452
intro 8453
= 0 0
imp 201 8455
+ 5447 1
= 8457 17
imp 8458 89
imp 400 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 230 8464
imp 8465 89
imp 8456 8466
imp 8467 89
spec 576 0 1501
intro 6382
mp 8456 1501 8470
imp 230 6374
spec 199 0 1501
spec 8472 1 8473
mp 230 8474 1501
subst 5455 1 0 1501 5536
mp 6373 8475 8476
intro 8477
dne 8478
intro 8479
mp 8465 8471 8480
intro 8481
mp 8468 8469 8482
intro 8483
mp 578 1501 8484
intro 8485
mp 202 8454 8486
intro 8487
dne 8488
gen 8489
gen 8490
mp 580 8393 8491
intro 8492
spec 8472 17 8473
= 226 178
imp 8495 89
all 8496
imp 8497 89
imp 196 230
imp 8498 8499
spec 1835 203 1836
spec 8500 17 8501
spec 1843 1 1844
mp 112 8503 8408
mp 326 8502 8504
mp 350 1501 1501
intro 8506
intro 8507
mp 354 1501 8508
intro 8509
dne 8510
mp 350 8505 8511
mp 371 8494 8512
mp 7465 8513 6397
intro 8514
dne 8515
intro 8516
mp 548 1501 8517
spec 559 1 1501
mp 355 8519 1501
intro 8520
intro 8521
mp 562 8518 8522
intro 8523
intro 8524
gen 8525
gen 8526
gen 8527
gen 8528
mp 570 8493 8529
intro 8530
+ 122 69
+ 0 70
= 8532 8533
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
spec 453 1 1501
spec 452 5 8541
+ 137 69
= 8543 8533
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
+ 137 70
= 8532 8551
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
+ 137 158
+ 268 372
= 8559 8560
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
+ 268 158
+ 17 372
= 8568 8569
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
= 8559 8569
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 8576 8583
imp 8567 8584
+ 268 488
= 8586 500
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
= 8586 491
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 498 8600
imp 8593 8601
all 8602
spec 486 1 1501
spec 485 5 8604
spec 8603 17 8605
spec 8585 0 8606
+ 122 70
= 8543 8608
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
= 443 8560
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 8576 8622
spec 510 1 1501
spec 509 17 8624
spec 8623 5 8625
= 918 929
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
imp 8633 8576
imp 5468 8634
= 372 694
imp 8636 89
all 8637
imp 8638 89
imp 3089 498
imp 8639 8640
all 8641
spec 520 1 1501
spec 519 122 8643
spec 8642 17 8644
spec 8635 5 8645
mp 530 1501 1501
intro 8647
intro 8648
mp 532 1501 8649
intro 8650
dne 8651
mp 276 1501 1501
intro 8653
intro 8654
mp 529 8652 8655
intro 8656
dne 8657
mp 276 8646 8658
mp 465 8659 1501
mp 8615 8626 8660
mp 8558 8607 8661
spec 523 1 1501
spec 522 17 8663
mp 532 1501 7203
intro 8665
dne 8666
mp 280 8664 8667
mp 8550 8662 8668
mp 8540 8542 8669
mp 255 1501 8670
mp 276 1501 8658
imp 1671 280
imp 272 8673
all 8674
imp 8675 89
imp 5468 8676
imp 8677 89
imp 8678 89
imp 263 8679
mp 8678 1501 1501
intro 8681
intro 8682
mp 8680 1501 8683
intro 8684
dne 8685
mp 8675 1501 1501
intro 8687
intro 8688
mp 8677 8686 8689
intro 8690
dne 8691
spec 8674 1 8692
+ 268 69
= 8694 8533
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
spec 452 122 8541
= 8694 8551
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
+ 694 158
= 8710 8560
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
= 8710 8569
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
all 8722
imp 8723 89
imp 8576 8724
imp 8717 8725
+ 688 488
= 8727 500
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
= 8727 491
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 498 8741
imp 8734 8742
all 8743
spec 485 122 8604
spec 8744 17 8745
spec 8726 0 8746
+ 268 70
= 8543 8748
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
spec 8623 122 8625
= 3288 973
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
+ 268 704
= 8764 1910
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
imp 8771 8576
imp 1710 8772
= 372 688
imp 8774 89
all 8775
imp 8776 89
imp 1945 498
imp 8777 8778
all 8779
spec 519 137 8643
spec 8780 17 8781
spec 8773 122 8782
mp 272 8783 1501
= 2889 1910
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 8791 5963
spec 5927 122 5928
spec 8792 17 8793
mp 927 8794 1501
mp 8763 8784 8795
mp 8755 8756 8796
mp 8709 8747 8797
mp 280 8664 1501
mp 8550 8798 8799
mp 8701 8702 8800
mp 276 8693 8801
mp 272 8802 1501
intro 8803
intro 8804
gen 8805
mp 535 8672 8806
intro 8807
mp 538 8671 8808
intro 8809
intro 8810
intro 8811
gen 8812
gen 8813
gen 8814
gen 8815
mp 547 8531 8816
intro 8817
+ 0 490
= 489 8819
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
+ 17 5435
= 8827 444
imp 8828 89
all 8829
imp 8830 89
spec 8824 0 1501
+ 5 5444
= 8833 8533
spec 8829 1 1501
= 8827 1
= 158 1
+ 0 158
= 1 8838
= 8838 1
+ 0 2046
spec 3 2046 1501
= 8838 2
refl 8533
law 8844
subst 8843 70 2046 2352 8845
subst 8840 8841 2046 8842 8846
subst 8839 8533 2046 8847 8845
subst 8837 2046 8533 8848 2352
= 1 158
refl 70
law 8851
subst 8850 70 5 1501 8852
subst 627 70 8533 8849 8853
add0 5
law 8855
= 8827 25
refl 8833
law 8858
subst 8857 5444 0 5561 8859
subst 8836 4920 5 8856 8860
subst 8836 5 8533 8854 8861
mp 8834 8835 8862
intro 8863
mp 8831 8832 8864
intro 8865
mp 8826 1501 8866
intro 8867
gen 8868
mp 240 1501 8869
intro 8870
dne 8871
intro 8872
gen 8873
gen 8874
mp 524 8818 8875
intro 8876
= 3288 5826
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
= 8764 5834
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
+ 694 992
+ 268 692
= 8892 8893
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
* 688 553
+ 268 8901
= 8902 5834
imp 8903 89
all 8904
imp 8905 89
spec 8898 69 1501
* 694 69
+ 137 8908
+ 122 4317
= 8909 8910
spec 8904 70 1501
= 8902 1
* 797 5
+ 137 8914
* 699 17
+ 268 8916
= 8917 1
+ 122 4316
* 699 5
+ 137 8920
= 8921 1
* 1 3396
+ 8923 122
* 688 158
+ 137 8925
= 1 8926
= 8926 1
+ 122 8923
spec 3334 8923 3335
= 8926 138
= 8925 1
* 694 2046
* 688 1998
= 8934 1
* 1 797
* 5 699
= 8937 59
refl 8936
law 8939
subst 8938 797 3396 3960 8940
* 3338 17
* 1405 1
* 5 1517
= 8943 8944
spec 85 694 2075
spec 8945 17 8946
* 919 17
* 704 122
= 8949 2069
spec 3958 1 3959
refl 8948
law 8952
subst 8950 919 3338 8951 8953
= 1 8949
spec 3983 1 3984
spec 4163 17 8956
subst 8955 8948 8933 8957 8953
subst 8935 8948 8942 8954 8958
subst 8935 8942 8936 8947 8959
subst 8935 8936 8923 8941 8960
= 8925 1517
refl 4317
law 8963
subst 8962 70 2046 2352 8964
subst 8932 8933 8923 8961 8965
refl 8910
law 8967
subst 8931 4317 8923 8966 8968
subst 8928 8929 8924 8930 8969
subst 8927 8910 8924 8970 8968
= 8921 138
= 8920 1
* 4281 5
= 8974 1
* 17 3338
* 122 1405
= 8977 1
* 2046 694
spec 2344 694 2345
* 70 694
* 158 688
= 8982 3957
refl 8981
law 8984
subst 8983 70 2046 2352 8985
= 1 8982
spec 2039 694 2359
subst 8987 8981 8976 8988 8985
subst 8978 8981 8979 8986 8989
subst 8978 8979 8923 8980 8990
* 122 704
= 8992 372
refl 4269
law 8994
subst 8993 919 3338 8951 8995
* 122 1517
= 4284 8997
spec 2357 694 2358
spec 8998 1 8999
subst 8975 4269 8976 8996 9000
subst 8975 8976 8923 8991 9001
= 8920 64
refl 4316
law 9004
subst 9003 797 3396 3960 9005
subst 8973 4268 8923 9002 9006
refl 8919
law 9008
subst 8972 4316 8923 9007 9009
subst 8922 8929 8924 8930 9010
subst 8922 8924 8910 8971 9011
+ 137 64
= 3288 9013
= 1 699
refl 797
law 9016
subst 9015 797 268 1501 9017
subst 9014 268 797 9018 3343
subst 3331 8919 8910 9012 9019
subst 3444 458 8910 9020 1501
+ 268 2046
= 8917 9022
refl 8915
law 9024
subst 9023 797 268 1501 9025
subst 8918 456 8910 9021 9026
+ 3950 137
= 1 8917
+ 137 3950
spec 3414 3950 3415
= 8917 3412
= 8916 1
* 3396 5
* 4281 17
= 9035 1
* 17 3318
* 122 3965
= 9038 1
* 2117 694
spec 4463 694 4464
* 69 694
* 553 688
= 9043 3957
refl 9042
law 9045
subst 9044 69 2117 4326 9046
= 1 9043
spec 4475 694 4476
subst 9048 9042 9037 9049 9046
subst 9039 9042 9040 9047 9050
subst 9039 9040 3950 9041 9051
* 17 726
* 122 2916
= 9054 372
refl 9053
law 9056
subst 9055 726 3318 3972 9057
spec 8998 5 8999
subst 9036 9053 9037 9058 9059
subst 9036 9037 3950 9052 9060
= 8916 2046
refl 8914
law 9063
subst 9062 797 3396 3960 9064
subst 9033 9034 3950 9061 9065
subst 9032 8914 3950 9066 9025
subst 8918 9030 9028 9031 9067
subst 9029 8915 9028 9068 9025
= 8902 3412
= 8901 1
= 8901 1517
refl 8908
law 9073
subst 9072 69 2117 4326 9074
subst 9071 3815 3950 3990 9075
refl 8909
law 9077
subst 9070 8908 3950 9076 9078
subst 8913 9030 9028 9031 9079
subst 8913 9028 8915 9069 9080
subst 8913 8915 8910 9027 9081
mp 8911 8912 9082
intro 9083
mp 8906 8907 9084
intro 9085
mp 8900 1501 9086
intro 9087
gen 9088
mp 461 1501 9089
intro 9090
dne 9091
mp 8891 1501 9092
intro 9093
gen 9094
mp 464 1501 9095
intro 9096
dne 9097
mp 8884 1501 9098
intro 9099
gen 9100
mp 514 1501 9101
intro 9102
dne 9103
intro 9104
intro 9105
gen 9106
gen 9107
gen 9108
gen 9109
mp 521 8877 9110
intro 9111
= 466 4566
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
spec 8761 1 1501
= 491 489
spec 9114 5 1501
+ 137 724
= 1 9123
refl 489
law 9125
subst 9124 489 491 1501 9126
mp 9121 9122 9127
intro 9128
mp 9116 9120 9129
intro 9130
mp 8763 1501 9131
intro 9132
gen 9133
mp 494 1501 9134
intro 9135
dne 9136
mp 9119 1501 9137
intro 9138
gen 9139
mp 497 1501 9140
intro 9141
dne 9142
intro 9143
gen 9144
gen 9145
gen 9146
mp 511 9112 9147
intro 9148
= 2908 8893
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
+ 685 1233
+ 694 1235
= 9157 9158
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
* 685 143
+ 688 9166
= 9167 8893
imp 9168 89
all 9169
imp 9170 89
spec 9163 145 1501
* 688 145
+ 694 9173
* 688 25
+ 137 9175
= 9174 9176
spec 9169 25 1501
= 9167 1
+ 3293 704
+ 688 6100
+ 9181 690
= 9182 1
+ 268 2916
+ 9184 704
+ 694 3999
+ 9186 690
= 9187 1
+ 8764 2916
+ 694 690
+ 9190 3999
= 9191 1
+ 5834 2916
+ 2950 3999
= 9194 1
+ 3965 137
+ 3957 9196
* 685 145
+ 268 9198
= 1 9199
= 9199 1
+ 3957 3965
+ 137 9202
+ 5025 4683
+ 268 9204
= 9205 1
+ 137 3965
+ 3957 9207
+ 268 4683
+ 5025 9209
+ 5025 1
= 9210 9211
spec 3414 3965 3415
refl 9208
law 9214
subst 9212 9207 9196 9213 9215
+ 268 9211
+ 5025 3412
= 9217 9218
+ 694 8
+ 5 4709
= 9220 9221
all 9222
spec 34 137 1501
spec 9223 3957 9224
spec 9219 3965 9225
subst 9206 9208 9197 9216 9226
= 9199 3412
= 9198 1
* 688 42
* 685 6836
= 9231 1
+ 1517 2916
+ 992 3999
= 9234 1
+ 3957 2916
+ 5025 3999
= 9237 9211
refl 9236
law 9239
subst 9238 2916 3965 4902 9240
= 9234 6181
refl 9233
law 9243
subst 9242 1517 3957 5041 9244
subst 9235 9236 9202 9241 9245
* 685 8
+ 992 692
= 9247 9248
spec 5293 1 5294
spec 9249 17 9250
subst 9232 9233 9202 9246 9251
= 9198 692
spec 3215 1 3216
refl 9175
law 9255
subst 9253 25 42 9254 9256
subst 9229 9230 9202 9252 9257
refl 9176
law 9259
subst 9228 9175 9202 9258 9260
subst 9201 9203 9197 9227 9261
subst 9200 9176 9197 9262 9260
+ 3957 137
+ 9264 3965
+ 5025 268
+ 9266 4683
= 9267 1
+ 9266 1
= 9269 9218
+ 6609 5
+ 9271 1
+ 6609 8
= 9272 9273
all 9274
spec 23 3957 1501
spec 9275 137 9276
spec 9270 3965 9277
subst 9268 9208 9197 9216 9278
+ 9264 2916
+ 9266 3999
= 9281 9269
refl 9280
law 9283
subst 9282 2916 3965 4902 9284
= 9194 6181
= 2950 1
+ 137 3957
spec 3414 3957 3415
= 2950 3412
refl 5834
law 9291
subst 9290 1517 3957 5041 9292
subst 9287 9288 9264 9289 9293
refl 9193
law 9295
subst 9286 5834 9264 9294 9296
subst 9195 9280 9265 9285 9297
subst 9195 9265 9197 9279 9298
subst 9195 9197 9176 9263 9299
= 9191 6181
refl 9189
law 9302
subst 9301 8764 5834 1501 9303
subst 9192 9193 9176 9300 9304
+ 1405 4669
= 1 9191
+ 1405 268
+ 9308 3965
+ 6967 694
+ 9310 4683
= 9311 1
+ 1405 4704
+ 6967 4706
+ 6967 1
= 9314 9315
refl 9313
law 9317
subst 9316 4704 4669 4713 9318
+ 9310 1
+ 6967 4709
= 9320 9321
+ 6974 5
+ 9323 1
+ 6974 8
= 9324 9325
all 9326
spec 23 1405 1501
spec 9327 268 9328
spec 9322 3965 9329
subst 9312 9313 9306 9319 9330
+ 9308 2916
+ 9310 3999
= 9333 9320
refl 9332
law 9335
subst 9334 2916 3965 4902 9336
= 9190 1
+ 268 1405
spec 4711 1405 4712
= 9190 4709
spec 4900 5 4901
refl 8764
law 9343
subst 9341 704 1405 9342 9344
subst 9338 9339 9308 9340 9345
subst 9301 8764 9308 9346 9303
subst 9192 9332 9309 9337 9347
subst 9192 9309 9306 9331 9348
subst 9307 9189 9306 9349 9303
+ 4669 1405
+ 4947 6967
= 9352 1
+ 3965 9308
+ 4683 9315
+ 6967 4799
= 9355 9356
spec 4815 1405 4816
spec 9357 268 9358
+ 3965 9339
+ 694 6967
+ 4683 9361
= 9362 4799
refl 9360
law 9364
subst 9363 9339 9308 9340 9365
spec 4985 1405 4991
subst 9353 9360 9354 9366 9367
subst 9353 9354 9306 9359 9368
+ 4669 704
+ 4947 690
= 9371 4983
refl 9370
law 9373
subst 9372 704 1405 9342 9374
+ 1 690
= 9187 9376
= 9186 1
= 9186 4709
refl 9184
law 9380
subst 9379 2916 3965 4902 9381
subst 9378 4704 4669 4713 9382
refl 9185
law 9384
subst 9377 9184 4669 9383 9385
subst 9188 9370 9351 9375 9386
subst 9188 9351 9306 9369 9387
subst 9188 9306 9189 9350 9388
subst 9188 9189 9176 9305 9389
= 9182 9376
refl 9180
law 9392
subst 9391 3293 9184 1501 9393
subst 9183 9185 9176 9390 9394
+ 4281 694
+ 1405 9396
= 1 9182
+ 9396 1405
* 137 685
+ 9400 688
+ 9401 6967
= 9402 1
+ 1405 694
+ 4281 9404
+ 9400 9315
+ 9400 1
+ 6967 9407
= 9406 9408
* 268 1057
+ 9410 8
+ 9410 1
+ 5 9412
= 9411 9413
all 9414
spec 34 4281 1501
spec 9415 1405 9416
spec 9409 694 9417
+ 694 1405
+ 4281 9419
+ 688 6967
+ 9400 9421
= 9422 9407
spec 6796 1405 6797
refl 9420
law 9425
subst 9423 9419 9404 9424 9426
+ 9401 1
+ 9400 4721
= 9428 9429
+ 9410 5
+ 9431 1
= 9432 9411
all 9433
spec 23 4281 1501
spec 9434 694 9435
spec 9430 1405 9436
subst 9403 9420 9405 9427 9437
subst 9403 9405 9397 9418 9438
+ 9396 704
+ 9401 690
= 9441 9428
refl 9440
law 9443
subst 9442 704 1405 9342 9444
= 9181 1
+ 694 4281
spec 6796 4281 6797
= 9181 4721
spec 4900 122 4901
refl 3293
law 9451
subst 9449 699 4281 9450 9452
subst 9446 9447 9396 9448 9453
subst 9391 3293 9396 9454 9393
subst 9183 9440 9399 9445 9455
subst 9183 9399 9397 9439 9456
subst 9398 9180 9397 9457 9393
+ 1405 4281
+ 694 9459
+ 6967 9400
+ 688 9461
= 9462 1
+ 1405 9447
+ 688 9400
+ 6967 9465
= 9466 9315
refl 9464
law 9468
subst 9467 9447 9396 9448 9469
+ 688 9315
+ 6967 4721
= 9471 9472
spec 6809 1405 6810
spec 9473 4281 9474
subst 9463 9464 9397 9470 9475
= 9167 4721
= 9166 1
* 688 6836
* 685 3391
= 9480 1
+ 704 699
+ 690 6100
= 9483 1
+ 1405 699
+ 6967 6100
= 9486 9315
refl 9485
law 9488
subst 9487 699 4281 9450 9489
+ 1 6100
= 9483 9491
refl 9482
law 9493
subst 9492 704 1405 9342 9494
subst 9484 9485 9459 9490 9495
* 685 25
+ 690 692
= 9497 9498
spec 5293 5 5294
spec 9499 122 9500
subst 9481 9482 9459 9496 9501
= 9166 692
refl 9173
law 9504
subst 9503 145 6836 6907 9505
subst 9478 9479 9459 9502 9506
refl 9174
law 9508
subst 9477 9173 9459 9507 9509
subst 9179 9460 9397 9476 9510
subst 9179 9397 9180 9458 9511
subst 9179 9180 9176 9395 9512
mp 9177 9178 9513
intro 9514
mp 9171 9172 9515
intro 9516
mp 9165 1501 9517
intro 9518
gen 9519
mp 8887 1501 9520
intro 9521
dne 9522
mp 9156 1501 9523
intro 9524
gen 9525
mp 8890 1501 9526
intro 9527
dne 9528
mp 5841 1501 9529
intro 9530
gen 9531
mp 461 1501 9532
intro 9533
dne 9534
mp 5833 1501 9535
intro 9536
gen 9537
mp 464 1501 9538
intro 9539
dne 9540
intro 9541
intro 9542
gen 9543
gen 9544
gen 9545
gen 9546
mp 487 9149 9547
intro 9548
+ 122 156
= 490 9550
imp 9551 89
all 9552
imp 9553 89
= 490 156
imp 9555 89
all 9556
imp 9557 89
= 457 3365
imp 9559 89
all 9560
imp 9561 89
= 457 137
imp 9563 89
all 9564
imp 9565 89
imp 9562 9566
imp 1789 9567
= 919 5
imp 9569 89
all 9570
imp 9571 89
= 919 18
imp 9573 89
all 9574
imp 9575 89
= 919 17
imp 9577 89
all 9578
imp 9579 89
imp 9576 9580
imp 9572 9581
all 9582
spec 441 122 1501
spec 9583 17 9584
spec 9568 158 9585
= 158 158
spec 9556 5 1501
refl 158
law 9589
mp 9587 9588 9590
intro 9591
mp 9558 9586 9592
= 372 443
spec 9552 1 1501
= 488 1
= 1 9550
refl 443
law 9598
subst 9597 443 444 1501 9599
+ 0 488
= 1 9601
= 9601 1
+ 0 2069
spec 3 2069 1501
= 9601 2
refl 444
law 9607
subst 9606 372 2069 2082 9608
subst 9603 9604 2069 9605 9609
subst 9602 444 2069 9610 9608
subst 9596 2069 444 9611 2082
subst 9596 444 443 9600 9612
mp 9594 9595 9613
intro 9614
mp 9554 9593 9615
mp 515 1501 9616
intro 9617
gen 9618
mp 447 1501 9619
intro 9620
dne 9621
mp 424 1501 9622
intro 9623
gen 9624
mp 450 1501 9625
intro 9626
dne 9627
intro 9628
gen 9629
gen 9630
mp 454 9549 9631
intro 9632
+ 5 17
= 372 9634
imp 9635 89
all 9636
imp 9637 89
= 490 17
imp 9639 89
all 9640
imp 9641 89
= 490 18
imp 9643 89
all 9644
imp 9645 89
imp 9646 1769
imp 9642 9647
= 457 17
imp 9649 89
all 9650
imp 9651 89
= 457 18
imp 9653 89
all 9654
imp 9655 89
imp 9656 1789
imp 9652 9657
all 9658
spec 436 17 1501
spec 9659 1 9660
spec 9648 5 9661
mp 432 9662 1501
spec 5099 1 5100
subst 1769 8 13 9664 1501
mp 9638 9663 9665
intro 9666
intro 9667
gen 9668
gen 9669
gen 9670
mp 442 9633 9671
intro 9672
= 490 875
imp 9674 89
all 9675
= 457 122
imp 9677 89
all 9678
imp 9679 89
+ 3307 1
= 9681 137
imp 9682 89
all 9683
imp 9684 89
spec 102 137 1501
subst 9572 0 17 6397 9686
intro 9687
+ 0 137
= 3362 9689
imp 9690 89
all 9691
imp 9692 89
= 3366 5543
imp 9694 89
all 9695
imp 9696 89
= 138 0
imp 9698 89
all 9699
imp 9700 89
imp 9697 9701
+ 268 5
+ 9703 1
= 9704 18
imp 9705 89
all 9706
imp 9707 89
= 3412 17
imp 9709 89
all 9710
imp 9711 89
imp 9708 9712
all 9713
spec 176 17 1501
spec 9714 0 9715
spec 9702 122 9716
= 9681 9689
imp 9718 89
all 9719
imp 9720 89
= 3362 3307
imp 9722 89
all 9723
imp 9724 89
+ 137 268
+ 9726 1
+ 268 137
= 9727 9728
imp 9729 89
all 9730
imp 9731 89
+ 9728 1
= 9733 5
imp 9734 89
all 9735
imp 9736 89
= 9727 5
imp 9738 89
all 9739
imp 9740 89
imp 9737 9741
imp 9732 9742
+ 0 122
+ 268 694
+ 9745 1
= 9746 17
imp 9747 89
all 9748
imp 9749 89
= 9746 5
imp 9751 89
all 9752
imp 9753 89
imp 118 9754
imp 9750 9755
all 9756
spec 135 3311 1501
spec 9757 875 9758
spec 9743 9744 9759
= 3311 875
= 3352 1
imp 9762 9741
spec 120 3311 1501
spec 9763 875 9764
= 1 3307
refl 875
law 9767
subst 9766 875 3311 3382 9768
mp 9761 9765 9769
mp 9725 9760 9770
= 138 9689
imp 9772 89
all 9773
imp 9774 89
= 9733 268
imp 9776 89
all 9777
imp 9778 89
= 3412 5
imp 9780 89
all 9781
imp 9782 89
imp 9783 9737
imp 9779 9784
+ 694 268
+ 9786 1
= 9787 17
imp 9788 89
all 9789
imp 9790 89
= 9787 5
imp 9792 89
all 9793
imp 9794 89
imp 118 9795
imp 9791 9796
all 9797
spec 135 875 1501
spec 9798 122 9799
spec 9785 9744 9800
mp 9685 9801 1501
= 122 9744
= 137 1
imp 9804 9783
spec 120 122 1501
spec 9805 9744 9806
= 1 9689
spec 3 122 1501
refl 9744
law 9810
subst 9808 9744 122 9809 9811
mp 9803 9807 9812
mp 9775 9802 9813
mp 9721 9771 9814
mp 9693 9717 9815
mp 5402 5527 9816
mp 365 9688 9817
intro 9818
= 7570 137
imp 9820 89
all 9821
imp 9822 89
= 9681 455
imp 9824 89
all 9825
imp 9826 89
= 9733 797
imp 9828 89
all 9829
imp 9830 89
+ 797 1
= 9832 5
imp 9833 89
all 9834
imp 9835 89
imp 9836 9737
imp 9831 9837
spec 9798 490 9799
spec 9838 122 9839
= 875 490
= 3307 1
imp 9842 9737
spec 120 875 1501
spec 9843 490 9844
= 1 455
refl 490
law 9847
subst 9846 490 875 1501 9848
mp 9841 9845 9849
mp 9827 9840 9850
= 7338 137
imp 9852 89
all 9853
imp 9854 89
= 7570 724
imp 9856 89
all 9857
imp 9858 89
= 9832 723
imp 9860 89
all 9861
imp 9862 89
+ 723 1
= 9864 5
imp 9865 89
all 9866
imp 9867 89
imp 9868 9836
imp 9863 9869
+ 699 1
= 9871 17
imp 9872 89
all 9873
imp 9874 89
= 9871 5
imp 9876 89
all 9877
imp 9878 89
imp 118 9879
imp 9875 9880
all 9881
spec 135 490 1501
spec 9882 488 9883
spec 9870 122 9884
= 4709 694
imp 9886 89
all 9887
imp 9888 89
= 9832 726
imp 9890 89
all 9891
imp 9892 89
imp 118 9893
imp 9889 9894
= 4721 688
imp 9896 89
all 9897
imp 9898 89
+ 2916 1
= 9900 704
imp 9901 89
all 9902
imp 9903 89
imp 118 9904
imp 9899 9905
all 9906
= 6806 122
imp 9908 89
all 9909
imp 9910 89
+ 690 1
= 9912 158
imp 9913 89
all 9914
imp 9915 89
imp 118 9916
imp 9911 9917
all 9918
all 9919
spec 167 137 1501
spec 9920 137 9921
spec 9907 1 9922
spec 9895 5 9923
spec 107 137 1501
mp 5366 9924 9925
mp 214 9926 8379
mp 9859 9885 9927
= 488 122
= 724 1
imp 9930 9868
spec 120 488 1501
spec 9931 122 9932
mp 9929 9933 1501
mp 9855 9928 9934
mp 9823 9851 9935
mp 9685 9819 9936
mp 9680 1501 9937
intro 9938
= 919 137
imp 9940 89
all 9941
imp 9942 89
spec 9941 1 1501
= 4566 3307
= 3380 3333
= 726 137
imp 9946 9947
+ 1 2916
= 9949 13
= 2916 5
imp 9950 9951
all 9952
spec 46 457 1501
spec 9953 122 9954
spec 9948 137 9955
= 918 1
+ 724 457
+ 723 726
= 9959 1
* 268 25
* 694 145
= 9962 1
= 9962 919
refl 9961
law 9965
subst 9964 25 5 1501 9966
subst 9963 455 3307 1501 9967
= 1 9962
* 694 123
+ 723 919
= 9970 9971
* 688 8
+ 704 1517
= 9973 9974
all 9975
spec 74 268 1501
spec 9976 17 9977
spec 9972 1 9978
subst 9969 9961 9958 9979 9966
subst 9960 9961 3307 9968 9980
= 918 3380
= 1 723
refl 724
law 9984
subst 9983 724 137 1501 9985
refl 4566
law 9987
subst 9982 137 724 9986 9988
subst 9957 9958 3307 9981 9989
mp 9945 9956 9990
mp 9677 9944 9991
intro 9992
mp 9943 1501 9993
intro 9994
gen 9995
mp 117 1501 9996
intro 9997
dne 9998
mp 9680 1501 9999
intro 10000
mp 210 9939 10001
intro 10002
dne 10003
mp 9680 1501 10004
intro 10005
gen 10006
mp 9676 1501 10007
intro 10008
dne 10009
mp 9642 1501 10010
intro 10011
gen 10012
mp 423 1501 10013
intro 10014
dne 10015
intro 10016
intro 10017
gen 10018
gen 10019
gen 10020
mp 437 9673 10021
intro 10022
+ 3213 1
= 10024 4915
imp 10025 89
all 10026
imp 10027 89
= 3366 18
imp 10029 89
all 10030
imp 10031 89
= 138 17
imp 10033 89
all 10034
imp 10035 89
imp 10032 10036
all 10037
spec 176 5 1501
spec 10038 1 10039
spec 174 51 10040
= 179 4915
imp 10042 89
all 10043
imp 10044 89
= 10024 178
imp 10046 89
all 10047
imp 10048 89
+ 3218 1
= 10050 328
imp 10051 89
all 10052
imp 10053 89
= 10050 5
imp 10055 89
all 10056
imp 10057 89
imp 5797 10058
imp 10054 10059
+ 137 51
+ 10061 1
= 10062 17
imp 10063 89
all 10064
imp 10065 89
= 10062 5
imp 10067 89
all 10068
imp 10069 89
imp 118 10070
imp 10066 10071
all 10072
spec 135 4915 1501
spec 10073 6 10074
spec 10060 4912 10075
= 4915 6
= 3213 1
imp 10078 10058
spec 120 4915 1501
spec 10079 6 10080
= 1 178
= 178 1
spec 5099 51 5100
= 1 3213
= 3222 203
refl 4921
law 10087
subst 10086 4920 5 8856 10088
addS 5 0
law 10090
subst 10078 4921 6 10089 10091
refl 4915
law 10093
subst 10085 4915 6 10092 10094
subst 10083 4915 3202 10084 10095
refl 6
law 10097
subst 10082 6 3202 10096 10098
subst 10078 3202 6 10099 10084
mp 10077 10081 10100
mp 10049 10076 10101
= 7 4915
imp 10103 89
all 10104
imp 10105 89
imp 196 5797
imp 7814 10107
spec 5810 203 5811
spec 10108 4912 10109
mp 183 10110 1501
= 203 4912
imp 4911 196
spec 120 203 1501
spec 10113 4912 10114
subst 4916 4912 226 4914 4932
subst 4911 226 4912 10116 4934
mp 10112 10115 10117
mp 10106 10111 10118
mp 10045 10102 10119
mp 10028 10041 10120
intro 10121
gen 10122
gen 10123
mp 420 10023 10124
intro 10125
imp 384 89
all 10127
imp 10128 89
imp 7334 89
all 10130
imp 10131 89
spec 10130 1 1501
imp 558 7334
imp 625 7362
all 10135
imp 7455 7388
all 10137
all 10138
spec 388 122 1501
spec 10139 17 10140
spec 10136 5 10141
spec 10134 1 10142
mp 355 10143 1501
mp 384 10133 10144
intro 10145
mp 10132 1501 10146
intro 10147
gen 10148
mp 357 1501 10149
intro 10150
dne 10151
mp 10129 1501 10152
intro 10153
gen 10154
mp 360 8414 10155
intro 10156
dne 10157
mp 415 1501 10158
intro 10159
= 5 5
imp 201 10161
+ 59 17
= 10163 17
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
imp 196 10168
imp 10169 89
imp 230 10170
imp 10171 89
imp 10162 10172
imp 10173 89
spec 413 5 1501
intro 3495
mp 10162 1501 10176
mp 10171 10177 8480
intro 10178
mp 10174 10175 10179
intro 10180
mp 415 1501 10181
intro 10182
mp 202 10160 10183
intro 10184
dne 10185
gen 10186
gen 10187
mp 417 10126 10188
intro 10189
mp 367 1501 8517
mp 350 1501 8511
spec 375 5 1501
mp 354 1501 7483
intro 10194
dne 10195
mp 352 10193 10196
intro 10197
mp 377 10192 10198
intro 10199
intro 10200
mp 381 10191 10201
intro 10202
intro 10203
gen 10204
gen 10205
gen 10206
gen 10207
mp 389 10190 10208
intro 10209
spec 321 1 1501
mp 230 10211 1501
imp 7244 89
all 10213
imp 10214 89
imp 7257 89
all 10216
imp 10217 89
subst 391 5 203 1501 3495
= 7 178
imp 10220 89
all 10221
imp 10222 89
+ 7834 5
= 10224 137
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
imp 10223 10229
imp 10230 89
imp 10231 89
all 10232
spec 345 1 1501
spec 344 17 10234
= 7 584
imp 10236 89
all 10237
imp 10238 89
+ 7845 1
= 10240 268
imp 10241 89
imp 10239 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
all 10248
imp 10249 89
= 7 586
imp 10251 89
all 10252
imp 10253 89
+ 591 1
= 10255 694
imp 10256 89
imp 10254 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
spec 10263 1 1501
= 179 328
imp 10267 89
all 10268
imp 10269 89
imp 10270 10226
imp 10271 89
spec 10245 5 1501
mp 10270 1501 1501
mp 10225 10274 1501
intro 10275
mp 10272 10273 10276
intro 10277
mp 10247 10266 10278
intro 10279
mp 10265 1501 10280
intro 10281
gen 10282
mp 10227 1501 10283
intro 10284
dne 10285
intro 10286
mp 10228 1501 1501
intro 10288
intro 10289
mp 10230 1501 10290
intro 10291
dne 10292
mp 10228 10287 10293
intro 10294
mp 10223 1501 1501
intro 10296
intro 10297
mp 10230 1501 10298
intro 10299
dne 10300
mp 10223 10295 10301
intro 10302
mp 10231 10303 1501
mp 10250 1501 10304
intro 10305
gen 10306
mp 10233 10235 10307
intro 10308
dne 10309
subst 10218 203 5 10219 10310
mp 10215 1501 10311
intro 10312
gen 10313
mp 206 10212 10314
intro 10315
dne 10316
intro 10317
gen 10318
gen 10319
mp 364 10210 10320
intro 10321
= 334 178
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
imp 332 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 344 10332
all 10333
= 10224 0
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
imp 10223 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
ind 344
+ 58 0
= 10346 0
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
imp 326 10351
imp 10352 89
spec 10342 0 1501
spec 326 1 1501
mp 326 1501 10355
* 203 0
+ 10357 0
= 10358 0
spec 10348 0 1501
* 6 0
+ 10361 0
= 10362 1
mul0 203
law 10364
add0 10357
law 10366
subst 10363 10357 0 10365 10367
mp 10359 10360 10368
intro 10369
mp 10350 10356 10370
intro 10371
mp 10353 10354 10372
intro 10373
mp 10344 10345 10374
+ 594 5
= 10376 328
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
imp 10239 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
mp 338 1501 1501
intro 10387
intro 10388
mp 340 1501 10389
intro 10390
dne 10391
* 586 1
+ 10393 5
= 10394 584
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
imp 10254 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
= 6 328
imp 10405 89
+ 1061 1
= 10407 584
imp 10408 89
all 10409
imp 10410 89
+ 594 178
= 10412 328
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 10411 10417
imp 10418 89
spec 10402 6 1501
= 179 584
imp 10421 89
all 10422
imp 10423 89
imp 10083 89
s 328
+ 10426 1
= 10427 5
imp 10428 89
all 10429
imp 10430 89
imp 10425 10431
imp 5797 10432
spec 220 6 1501
spec 10433 328 10434
mp 10424 10435 1501
mp 10406 10436 1501
mp 10411 1501 10437
+ 333 6
= 10439 178
spec 10414 1 1501
+ 591 178
= 10442 1
s 334
+ 591 17
s 10445
= 10446 203
refl 10444
law 10448
subst 10447 334 17 1501 10449
addS 333 5
law 10451
subst 10443 10444 178 10450 10452
mp 10440 10441 10453
intro 10454
mp 10416 10438 10455
intro 10456
mp 10419 10420 10457
intro 10458
mp 10404 1501 10459
intro 10460
+ 594 0
= 10462 328
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
imp 7759 10467
imp 10468 89
spec 10402 0 1501
spec 326 122 1501
mp 7759 1501 10471
* 328 203
+ 10473 0
= 10474 178
spec 10464 203 1501
+ 8260 0
= 10477 1
+ 333 328
= 8103 1
+ 64 1
+ 64 178
= 10481 10482
= 1 584
subst 10082 6 328 1501 10098
refl 328
law 10486
subst 10484 328 6 10485 10487
+ 58 6
refl 10489
law 10490
subst 10483 6 328 10488 10491
subst 10480 10439 178 10453 10492
mulS 328 1
law 10494
add0 10473
law 10496
subst 10478 10473 10479 10495 10497
subst 10478 10479 178 10493 10498
mp 10475 10476 10499
intro 10500
mp 10466 10472 10501
intro 10502
mp 10469 10470 10503
intro 10504
mp 10404 1501 10505
intro 10506
mp 10406 10461 10507
intro 10508
dne 10509
mp 10404 1501 10510
intro 10511
gen 10512
mp 337 10392 10513
intro 10514
dne 10515
intro 10516
mp 332 1501 1501
intro 10518
intro 10519
mp 340 1501 10520
intro 10521
dne 10522
mp 332 10517 10523
mp 10386 1501 10524
intro 10525
gen 10526
mp 343 1501 10527
intro 10528
dne 10529
intro 10530
gen 10531
mp 10334 10375 10532
gen 10533
mp 346 10322 10534
intro 10535
gen 8504
mp 327 10536 10537
intro 10538
spec 208 1 1501
mp 202 10540 8478
intro 10541
gen 10542
mp 322 10539 10543
intro 10544
spec 102 1 1501
mp 102 1501 10546
spec 92 1 1501
mp 92 1501 10548
intro 1501
intro 10550
gen 10551
mp 313 10549 10552
intro 10553
mp 316 10547 10554
intro 10555
gen 10556
mp 320 10545 10557
intro 10558
spec 224 1 1501
spec 223 0 10560
mp 308 10561 1501
mp 112 10562 8408
intro 10563
gen 10564
mp 310 10559 10565
intro 10566
imp 280 627
imp 432 10568
spec 258 5 1501
spec 10569 1 10570
mp 295 1501 1501
intro 10572
intro 10573
mp 297 1501 10574
intro 10575
dne 10576
mp 292 1501 1501
intro 10578
intro 10579
mp 294 10577 10580
intro 10581
dne 10582
spec 291 5 10583
mp 263 1501 1501
intro 10585
intro 10586
mp 288 1501 10587
intro 10588
dne 10589
mp 263 10584 10590
mp 267 1501 1501
intro 10592
intro 10593
mp 285 7213 10594
intro 10595
dne 10596
mp 267 10591 10597
mp 241 10571 10598
mp 297 1501 8655
intro 10600
dne 10601
mp 276 7220 10602
mp 294 10577 7203
intro 10604
dne 10605
mp 280 10603 10606
mp 255 10599 10607
intro 10608
intro 10609
gen 10610
gen 10611
gen 10612
gen 10613
mp 304 10567 10614
intro 10615
imp 390 89
imp 8375 627
imp 131 10618
spec 224 5 1501
spec 10619 1 10620
imp 202 131
imp 432 10622
spec 244 5 1501
spec 10623 1 10624
mp 241 10625 1501
mp 202 10626 1501
mp 118 10621 10627
spec 244 1 1501
spec 243 5 10629
mp 255 10630 1501
mp 10617 10631 1501
mp 214 10628 10632
mp 114 1501 10633
intro 10634
subst 391 5 0 1501 3495
subst 114 0 5 10636 1501
intro 10637
= 48 17
imp 10639 89
all 10640
imp 10641 89
spec 250 5 1501
subst 280 1 0 1501 1501
mp 10642 10643 10644
mp 390 10638 10645
subst 5455 1 5 10646 5536
mp 114 1501 10647
intro 10648
mp 202 10635 10649
intro 10650
dne 10651
mp 114 1501 10652
intro 10653
subst 627 0 1 8476 1501
intro 10655
spec 250 1 1501
subst 255 5 0 1501 1501
mp 249 10657 10658
mp 201 10656 10659
mp 114 1501 10660
intro 10661
mp 10617 10654 10662
intro 10663
dne 10664
intro 10665
intro 10666
gen 10667
gen 10668
mp 259 10616 10669
intro 10670
spec 49 1 1501
= 1 7501
refl 48
law 10674
subst 10673 48 5 1501 10675
subst 627 48 0 10672 10676
mp 390 1501 10677
intro 10678
gen 10679
mp 248 1501 10680
intro 10681
dne 10682
intro 10683
gen 10684
mp 251 10671 10685
intro 10686
= 7237 17
imp 10688 89
all 10689
imp 10690 89
= 123 158
imp 10692 89
all 10693
imp 10694 89
= 138 156
imp 10696 89
all 10697
imp 10698 89
= 157 5
imp 10700 89
all 10701
imp 10702 89
= 138 5
imp 10704 89
all 10705
imp 10706 89
imp 10703 10707
imp 10699 10708
imp 118 9783
imp 9712 10710
all 10711
spec 135 17 1501
spec 10712 70 10713
spec 10709 5 10714
= 138 488
imp 10716 89
all 10717
imp 10718 89
imp 230 10719
spec 236 17 1501
spec 10720 1 10721
mp 230 10722 8413
mp 10695 10715 10723
imp 8837 10703
spec 120 70 1501
spec 10725 5 10726
mp 238 10727 1501
mp 10691 10724 10728
intro 10729
= 158 372
subst 10731 1 0 1501 8852
subst 8837 5444 0 5561 10732
subst 627 70 0 10733 8853
mp 390 1501 10734
intro 10735
mp 202 10730 10736
mp 127 1501 10737
intro 10738
gen 10739
mp 240 1501 10740
intro 10741
dne 10742
intro 10743
intro 10744
gen 10745
gen 10746
mp 245 10687 10747
intro 10748
+ 2607 1
= 10750 69
imp 10751 89
all 10752
imp 10753 89
= 25 2607
imp 10755 89
all 10756
imp 10757 89
= 123 2577
imp 10759 89
all 10760
imp 10761 89
+ 2577 1
= 10763 5
imp 10764 89
all 10765
imp 10766 89
imp 10767 131
imp 10762 10768
imp 118 10707
imp 10036 10770
all 10771
spec 135 5 1501
spec 10772 5445 10773
spec 10769 59 10774
= 5 5445
spec 8381 5445 8382
= 1 2607
refl 5445
law 10779
subst 10778 5445 5 5575 10780
mp 10776 10777 10781
mp 10758 10775 10782
= 25 17
imp 10784 89
all 10785
imp 10786 89
= 10763 158
imp 10788 89
all 10789
imp 10790 89
imp 230 10791
imp 5357 10792
= 157 488
imp 10794 89
all 10795
imp 10796 89
imp 118 10797
imp 5361 10798
all 10799
= 7338 158
imp 10801 89
all 10802
imp 10803 89
imp 118 10804
imp 7801 10805
all 10806
all 10807
spec 167 5 1501
spec 10808 5 10809
spec 10800 51 10810
spec 10793 1 10811
spec 107 5 1501
mp 10787 10812 10813
mp 230 10814 1501
mp 10754 10783 10815
intro 10816
gen 10817
gen 10818
mp 237 10749 10819
intro 10820
= 179 17
imp 10822 89
all 10823
imp 10824 89
spec 191 5 1501
= 606 17
imp 10827 89
all 10828
imp 10829 89
imp 118 5797
imp 10830 10831
spec 5810 1 5811
spec 10832 5 10833
imp 628 5797
imp 131 10835
spec 220 5 1501
spec 10836 1 10837
mp 118 10838 1501
mp 197 10839 1501
mp 196 10834 10840
mp 214 10841 1501
mp 10825 10826 10842
intro 10843
dne 10844
intro 10845
intro 10846
gen 10847
gen 10848
mp 225 10821 10849
intro 10850
mp 202 10540 1501
= 585 122
imp 10853 89
all 10854
imp 10855 89
spec 10854 1 1501
+ 584 5
= 10858 1
= 1 143
refl 145
law 10861
subst 10860 145 17 1501 10862
subst 366 17 145 10863 5530
= 10858 138
+ 51 3214
+ 122 203
+ 137 6
= 1 10868
= 10868 1
+ 122 226
+ 137 3202
= 10872 1
+ 51 123
+ 51 3365
= 10875 226
spec 3334 1 3335
refl 10874
law 10878
subst 10876 123 3214 10877 10879
+ 137 226
+ 51 138
= 10881 10882
+ 268 8
+ 5 3412
= 10884 10885
all 10886
spec 34 122 1501
spec 10887 51 10888
spec 10883 1 10889
subst 10873 10874 10866 10880 10890
= 10868 138
refl 10867
law 10893
subst 10892 203 226 4934 10894
subst 10870 10871 10866 10891 10895
subst 10869 10867 10866 10896 10894
+ 3177 1
+ 51 137
+ 10899 5
= 10900 1
+ 10899 1
= 10902 10882
+ 3202 1
+ 51 8
= 10904 10905
all 10906
spec 23 51 1501
spec 10907 122 10908
spec 10903 1 10909
subst 10901 10874 10866 10880 10910
= 10858 13
= 584 1
spec 3334 51 3335
= 1 10061
= 10061 1
+ 137 0
s 10917
= 10918 203
refl 3224
law 10920
subst 10919 3223 122 7287 10921
addS 122 0
law 10923
subst 10916 3224 328 10922 10924
refl 3218
law 10926
subst 10915 3218 328 10925 10927
subst 10913 3218 3177 10914 10928
refl 606
law 10930
subst 10912 328 3177 10929 10931
subst 10859 10898 10866 10911 10932
subst 10859 10866 10867 10897 10933
subst 10865 203 5 10219 10934
subst 10859 145 17 10864 10935
mp 10827 10857 10936
intro 10937
mp 10856 1501 10938
intro 10939
gen 10940
mp 206 10852 10941
intro 10942
dne 10943
mp 10830 1501 10944
intro 10945
= 122 123
= 1 3223
refl 3221
law 10949
subst 10948 3221 17 3227 10950
subst 10947 0 1 8476 10951
subst 7556 25 5 1501 10952
mp 37 1501 10953
intro 10954
dne 10955
mp 10830 1501 10956
intro 10957
mp 202 10946 10958
intro 10959
dne 10960
mp 10830 1501 10961
intro 10962
gen 10963
mp 117 1501 10964
intro 10965
dne 10966
intro 10967
intro 10968
gen 10969
gen 10970
mp 221 10851 10971
intro 10972
imp 196 89
= 8 178
imp 10975 89
all 10976
imp 10977 89
imp 10974 10978
all 10979
imp 216 10980
all 10981
imp 112 89
imp 10983 308
all 10984
ind 216
mp 112 1501 8408
intro 10987
dne 10988
intro 10989
gen 10990
mp 10985 10986 10991
= 25 328
imp 10993 89
all 10994
imp 10995 89
= 8 584
imp 10997 89
all 10998
imp 10999 89
spec 185 1 1501
spec 184 17 11001
imp 10707 89
imp 11003 7823
spec 11004 1 1501
imp 10707 7781
spec 185 17 1501
spec 11006 1 11007
mp 131 11008 1501
subst 5807 203 5 10219 11009
mp 10830 1501 11010
intro 11011
mp 8371 11005 11012
mp 8375 11002 11013
subst 11000 203 5 10219 11014
mp 10996 1501 11015
intro 11016
gen 11017
mp 206 10852 11018
intro 11019
dne 11020
mp 10978 1501 11021
intro 11022
= 8 328
imp 11024 89
all 11025
imp 11026 89
spec 112 6 1501
subst 11027 0 1 8476 11028
mp 10978 1501 11029
intro 11030
mp 202 11023 11031
intro 11032
dne 11033
intro 11034
gen 11035
intro 11036
gen 11037
mp 10982 10992 11038
mp 217 10973 11039
intro 11040
= 203 0
imp 11042 89
= 6 203
imp 11044 89
all 11045
imp 11046 89
imp 11043 11047
imp 208 11048
all 11049
imp 8455 89
= 0 203
imp 11052 89
all 11053
imp 11054 89
imp 11051 11055
ind 208
mp 8455 1501 6382
intro 11058
dne 11059
intro 11060
mp 11056 11057 11061
= 203 203
spec 11045 1 1501
refl 203
law 11065
mp 11063 11064 11066
intro 11067
intro 11068
intro 11069
gen 11070
mp 11050 11062 11071
mp 209 11041 11072
intro 11073
mp 196 10834 1501
spec 120 1 1501
spec 119 5 11076
subst 391 5 1 1501 3495
mp 5455 11077 11078
mp 214 11075 11079
mp 10825 10826 11080
intro 11081
intro 11082
gen 11083
gen 11084
mp 200 11074 11085
intro 11086
nz 1
law 11088
+ 5 203
= 11090 4920
+ 1 6
= 11092 4918
= 6 0
imp 11093 11094
+ 1 178
= 11096 13
= 178 5
imp 11097 11098
all 11099
spec 46 203 1501
spec 11100 0 11101
spec 11095 5 11102
+ 17 6
= 11104 1
+ 178 5
= 11106 1
= 1 3221
refl 4920
law 11109
subst 11108 4920 5 8856 11110
subst 11107 5 4920 11111 1501
+ 51 13
= 1 11106
+ 3175 5
= 11115 1
+ 51 18
= 11117 226
refl 10905
law 11119
subst 11118 8 13 9664 11120
+ 3175 1
+ 51 25
= 11122 11123
spec 10907 5 10908
spec 11124 1 11125
subst 11116 10905 11113 11121 11126
= 11106 13
refl 7
law 11129
subst 11128 6 3202 10096 11130
subst 11107 10904 11113 11127 11131
subst 11114 7 11113 11132 11130
+ 5 226
+ 17 3202
= 11135 1
+ 17 226
= 11137 11123
spec 4775 51 4776
spec 11138 1 11139
subst 11136 10905 11113 11121 11140
= 11104 25
refl 11090
law 11143
subst 11142 203 226 4934 11144
subst 11105 11134 11113 11141 11145
subst 11105 11113 7 11133 11146
subst 11105 7 4920 11112 11147
mp 11091 11103 11148
mp 11042 11089 11149
mp 89 1501 11150
intro 11151
gen 11152
mp 189 1501 11153
intro 11154
dne 11155
intro 11156
gen 11157
mp 192 11087 11158
intro 11159
spec 7812 1 1501
+ 328 5
= 11162 203
= 1 145
refl 25
law 11165
subst 11164 25 5 1501 11166
subst 391 5 25 11167 3495
= 11162 1
+ 51 42
s 25
s 145
= 1 11172
= 11172 1
+ 42 51
+ 6836 51
= 11176 1
+ 1 3175
= 11134 10905
spec 34 1 1501
spec 33 51 11180
spec 11179 17 11181
+ 1 3213
+ 5 3218
= 11184 8
refl 11183
law 11186
subst 11185 3213 3175 3217 11187
+ 6836 1
= 11189 4773
spec 23 1 1501
spec 22 17 11191
spec 11190 51 11192
subst 11177 11183 11178 11188 11193
subst 11177 11178 11170 11182 11194
s 42
= 1 11176
+ 42 0
s 11198
+ 6836 0
s 11200
= 11201 203
add0 42
law 11203
refl 11199
law 11205
subst 11202 11198 42 11204 11206
addS 42 0
law 11208
subst 11177 11199 11196 11207 11209
refl 11175
law 11211
subst 11197 11175 11196 11210 11212
= 11172 203
refl 11171
law 11215
subst 11214 25 42 9254 11216
subst 11174 11196 11175 11213 11217
subst 11174 11175 11170 11195 11218
subst 11173 11171 11170 11219 11216
+ 3177 5
= 11221 1
+ 51 145
= 11223 226
refl 11123
law 11225
subst 11224 25 42 9254 11226
= 10898 10874
spec 10907 17 10908
spec 11228 1 11229
subst 11222 11123 11170 11227 11230
= 11162 13
refl 179
law 11233
subst 11232 178 3175 3237 11234
subst 11169 11122 11170 11231 11235
subst 11169 11170 11171 11220 11236
subst 11163 25 5 11168 11237
mp 180 11161 11238
intro 11239
mp 7814 1501 11240
intro 11241
gen 11242
mp 117 1501 11243
intro 11244
dne 11245
intro 11246
gen 11247
gen 11248
mp 186 11160 11249
intro 11250
spec 140 1 1501
+ 123 5
= 11253 18
= 3366 123
= 3365 122
imp 11255 11256
+ 268 17
+ 11258 1
= 11259 8
= 11258 5
imp 11260 11261
all 11262
spec 40 123 1501
spec 11263 17 11264
spec 11257 5 11265
+ 3365 17
= 11267 1
+ 1 6836
+ 143 5
= 1 11270
= 11270 1
+ 3391 5
= 11273 1
+ 5 3214
spec 4775 1 4776
spec 32 122 11276
+ 17 3365
= 11278 25
refl 4773
law 11280
subst 11279 123 3214 10877 11281
+ 3391 1
+ 17 138
= 11283 11284
spec 4827 122 4828
spec 11285 1 11286
subst 11274 4773 11275 11282 11287
subst 11274 11275 11269 11277 11288
= 11270 13
refl 169
law 11291
subst 11290 145 6836 6907 11292
subst 11272 11189 11269 11289 11293
subst 11271 169 11269 11294 11292
+ 3214 5
+ 5 137
+ 11297 17
= 11298 1
+ 1 145
+ 5 143
= 11301 8
refl 11300
law 11303
subst 11302 145 6836 6907 11304
+ 11297 1
= 11306 3324
spec 22 122 11191
spec 11307 5 11308
subst 11299 11300 11269 11305 11309
= 11267 42
refl 11253
law 11312
subst 11311 123 3214 10877 11313
subst 11268 11296 11269 11310 11314
subst 11268 11269 169 11295 11315
subst 11268 169 18 1501 11316
mp 11254 11266 11317
mp 124 11252 11318
intro 11319
mp 142 1501 11320
intro 11321
gen 11322
mp 172 1501 11323
intro 11324
dne 11325
intro 11326
gen 11327
gen 11328
gen 11329
mp 177 11251 11330
intro 11331
+ 701 1
= 11333 156
imp 11334 89
all 11335
imp 11336 89
+ 1927 1
= 11338 701
imp 11339 89
all 11340
imp 11341 89
+ 1998 490
+ 701 11343
= 11344 156
spec 11340 11343 1501
+ 767 64
+ 1927 11347
= 11348 2069
+ 694 17
= 1 11350
refl 9703
law 11352
subst 11351 9703 137 1501 11353
subst 1779 137 9703 11354 7941
* 11350 5
+ 767 11356
+ 1927 11357
* 11350 1
= 11358 11359
= 1 3365
refl 123
law 11362
subst 11361 123 17 1501 11363
subst 366 17 123 11364 5530
= 11358 1
+ 1998 4296
+ 3310 11367
+ 64 11368
* 9703 123
* 11350 3365
= 1 11371
= 11371 1
+ 5 268
* 11374 3214
+ 17 694
* 11376 11297
= 11377 1
+ 64 1998
+ 3310 4296
+ 11379 11380
+ 2117 767
+ 3318 4375
+ 11382 11383
= 11384 1
+ 1998 11380
+ 64 11386
+ 767 11383
+ 2117 11388
= 11389 4694
+ 767 3319
+ 767 1
+ 3318 11392
= 11391 11393
+ 4296 8
+ 5 4297
= 11395 11396
all 11397
spec 34 1998 1501
spec 11398 3310 11399
spec 11394 4296 11400
refl 11387
law 11402
subst 11390 11386 11368 11401 11403
+ 11382 1
+ 2117 11392
= 11405 11406
spec 5015 1998 5016
spec 11407 11380 11408
subst 11385 11387 11369 11404 11409
* 5 3214
* 268 3214
+ 11411 11412
* 17 11297
* 694 11297
+ 11414 11415
= 11416 1
+ 11379 11412
+ 11382 11415
= 11419 11405
= 11415 1
+ 457 701
+ 726 1927
= 11423 1
+ 3310 701
+ 3318 1927
= 11426 3319
refl 11425
law 11428
subst 11427 701 4296 6753 11429
+ 1 1927
= 11423 11431
refl 11422
law 11433
subst 11432 457 3310 3341 11434
subst 11424 11425 11380 11430 11435
* 694 8
+ 726 919
= 11437 11438
spec 9976 1 9977
spec 11439 122 11440
subst 11421 11422 11380 11436 11441
refl 11418
law 11443
subst 11420 11412 11380 11442 11444
+ 1 11415
= 11416 11446
= 11414 1
+ 59 1998
+ 69 767
+ 1 767
= 11450 11451
refl 11449
law 11453
subst 11452 59 64 2137 11454
* 122 8
+ 158 372
= 11456 11457
all 11458
spec 74 5 1501
spec 11459 1 11460
spec 72 122 11461
subst 11448 11449 11379 11455 11462
refl 11413
law 11464
subst 11447 11411 11379 11463 11465
subst 11417 11418 11381 11445 11466
* 11376 1
+ 70 919
= 11468 11469
* 145 1
+ 372 59
= 11471 11472
all 11473
spec 80 5 1501
spec 11474 268 11475
spec 11470 3214 11476
subst 11378 11413 11381 11467 11477
subst 11378 11381 11369 11410 11478
* 11374 123
* 11376 3365
= 11481 11468
refl 11480
law 11483
subst 11482 123 3214 10877 11484
* 1 3365
= 11371 11486
spec 4711 5 4712
refl 11370
law 11489
subst 11487 9703 11374 11488 11490
subst 11373 11480 11375 11485 11491
subst 11373 11375 11369 11479 11492
subst 11372 11370 11369 11493 11490
+ 3310 1998
+ 64 11495
+ 4296 11496
+ 3318 767
+ 2117 11498
+ 4375 11499
= 11500 1
+ 4296 11495
+ 64 11502
+ 4375 11498
+ 2117 11504
= 11505 4694
= 11504 1
+ 4296 1998
+ 3310 11508
+ 4375 767
+ 3318 11510
= 11511 3319
+ 4375 1
+ 1 4375
= 11513 11514
spec 15 4296 1501
spec 11515 1998 11516
refl 11509
law 11518
subst 11512 11508 11367 11517 11519
+ 4375 3319
+ 3318 11513
= 11521 11522
* 268 688
+ 11524 8
+ 11524 1
+ 5 11526
= 11525 11527
all 11528
spec 34 4296 1501
spec 11529 3310 11530
spec 11523 1998 11531
subst 11507 11509 11368 11520 11532
refl 11503
law 11534
subst 11506 11502 11368 11533 11535
+ 4375 4694
+ 2117 11513
= 11537 11538
spec 11529 64 11530
spec 11539 11495 11540
subst 11501 11503 11369 11536 11541
* 9703 1
+ 1998 11543
+ 4296 11544
+ 4375 11357
= 11546 11513
= 11357 1
+ 64 3310
+ 1998 11549
+ 2117 3318
+ 767 11551
= 11552 1
+ 1998 3310
+ 64 11554
+ 767 3318
+ 2117 11556
= 11557 4694
= 11392 11451
spec 15 1998 1501
spec 11559 3310 11560
refl 11555
law 11562
subst 11558 11554 11495 11561 11563
+ 767 4694
= 11565 11406
spec 11398 64 11399
spec 11566 3310 11567
subst 11553 11555 11496 11564 11568
= 11357 11392
= 11356 1
* 11374 1
* 11376 5
= 11573 1
+ 59 457
+ 69 726
= 11576 1
+ 64 457
+ 2117 726
= 11579 4694
refl 11578
law 11581
subst 11580 457 3310 3341 11582
= 11576 3380
refl 11575
law 11585
subst 11584 59 64 2137 11586
subst 11577 11578 11549 11583 11587
spec 11470 1 11476
subst 11574 11575 11549 11588 11589
= 11356 64
refl 11543
law 11592
subst 11591 9703 11374 11488 11593
subst 11571 11572 11549 11590 11594
refl 11544
law 11596
subst 11570 11543 11549 11595 11597
subst 11548 11550 11496 11569 11598
refl 11545
law 11600
subst 11547 11544 11496 11599 11601
+ 1 11357
= 11358 11603
+ 701 11544
refl 11605
law 11606
subst 11604 701 4296 6753 11607
subst 11366 11545 11497 11602 11608
subst 11366 11497 11369 11542 11609
subst 11366 11369 11370 11494 11610
subst 11360 123 17 11365 11611
subst 11349 9703 137 11355 11612
mp 11345 11346 11613
intro 11614
mp 11342 1501 11615
intro 11616
gen 11617
mp 126 1501 11618
intro 11619
dne 11620
mp 11337 1501 11621
intro 11622
gen 11623
mp 141 1501 11624
intro 11625
dne 11626
intro 11627
intro 11628
gen 11629
gen 11630
gen 11631
gen 11632
mp 168 11332 11633
intro 11634
+ 3304 1
= 11636 143
imp 11637 89
all 11638
imp 11639 89
+ 694 137
+ 11641 1
= 11642 3304
imp 11643 89
all 11644
imp 11645 89
+ 3304 8
= 11647 143
spec 11644 8 1501
+ 11641 18
= 11650 3214
+ 11350 1
= 11650 11652
= 11650 1
+ 5 3395
+ 1 11655
+ 9703 123
+ 11350 3365
= 1 11658
= 11658 1
+ 11374 3214
+ 11376 11297
= 11662 1
+ 1 3395
+ 5 11664
spec 32 3395 11276
+ 268 3214
+ 5 11667
+ 694 11297
+ 17 11669
= 11670 25
= 11669 1
+ 1 3304
+ 5 11641
= 11674 8
spec 4711 122 4712
refl 11673
law 11677
subst 11675 3304 3395 11676 11678
spec 4724 1 4725
spec 9222 122 11680
subst 11672 11673 11664 11679 11681
refl 11668
law 11683
subst 11671 11667 11664 11682 11684
+ 11376 1
= 11686 4718
spec 4827 268 4828
spec 11687 3214 11688
subst 11663 11668 11665 11685 11689
subst 11663 11665 11656 11666 11690
+ 11374 123
+ 11376 3365
= 11693 11686
refl 11692
law 11695
subst 11694 123 3214 10877 11696
+ 1 3365
= 11658 11698
refl 11657
law 11700
subst 11699 9703 11374 11488 11701
subst 11660 11692 11661 11697 11702
subst 11660 11661 11656 11691 11703
subst 11659 11657 11656 11704 11701
+ 3395 13
+ 137 694
+ 11707 9634
= 11708 1
+ 1 11374
+ 122 11710
+ 5 11376
+ 137 11712
= 11713 1
+ 122 11374
+ 1 11715
+ 137 11376
+ 5 11717
= 11718 8
+ 137 25
= 11720 11284
spec 10887 5 10888
spec 11721 268 11722
refl 11716
law 11724
subst 11719 11715 11655 11723 11725
spec 10887 1 10888
spec 3325 11374 11727
subst 11714 11716 11656 11726 11728
+ 268 13
+ 122 11730
+ 694 9634
+ 137 11732
= 11733 138
= 11732 1
+ 1 9703
+ 5 11350
= 11737 8
refl 11736
law 11739
subst 11738 9703 11374 11488 11740
spec 9222 5 11680
subst 11735 11736 11710 11741 11742
refl 11731
law 11744
subst 11734 11730 11710 11743 11745
+ 11707 1
+ 137 4709
= 11747 11748
= 9704 10884
all 11750
spec 23 122 1501
spec 11751 268 11752
spec 11749 13 11753
subst 11709 11731 11711 11746 11754
subst 11709 11711 11656 11729 11755
+ 3395 8
+ 11707 18
= 11758 11747
refl 11757
law 11760
subst 11759 8 13 9664 11761
+ 1 18
= 11650 11763
refl 11647
law 11765
subst 11764 3304 3395 11676 11766
subst 11654 11757 11706 11762 11767
subst 11654 11706 11656 11756 11768
subst 11654 11656 11657 11705 11769
subst 11653 123 17 11365 11770
subst 11651 9703 137 11355 11771
mp 11648 11649 11772
intro 11773
mp 11646 1501 11774
intro 11775
gen 11776
mp 126 1501 11777
intro 11778
dne 11779
mp 11640 1501 11780
intro 11781
gen 11782
mp 141 1501 11783
intro 11784
dne 11785
intro 11786
intro 11787
gen 11788
gen 11789
gen 11790
gen 11791
mp 155 11635 11792
intro 11793
= 3323 17
spec 7799 8 1501
+ 268 18
= 11797 1
= 11797 13
= 1 11258
refl 3365
law 11801
subst 11800 3365 122 1501 11802
subst 957 122 3365 11803 3249
+ 1 11297
+ 11258 5
= 1 11806
= 11806 1
+ 17 268
+ 11809 5
= 11810 1
+ 5 3333
spec 32 137 11276
+ 17 9703
= 11814 25
spec 3414 1 3415
refl 3324
law 11817
subst 11815 138 3333 11816 11818
+ 11809 1
+ 17 3412
= 11820 11821
spec 4827 137 4828
spec 11822 1 11823
subst 11811 3324 11812 11819 11824
subst 11811 11812 11805 11813 11825
= 11806 13
spec 3414 5 3415
refl 3366
law 11829
subst 11827 3365 11297 11828 11830
subst 11808 11306 11805 11826 11831
subst 11807 3366 11805 11832 11830
+ 137 13
+ 268 9634
= 11835 1
+ 5 11258
= 11837 8
refl 11698
law 11839
subst 11838 3365 11297 11828 11840
spec 9223 1 9224
spec 10886 5 11842
subst 11836 11698 11805 11841 11843
= 11797 3412
refl 3323
law 11846
subst 11845 8 13 9664 11847
subst 11798 11834 11805 11844 11848
subst 11798 11805 3366 11833 11849
subst 11799 3365 122 11804 11850
subst 11798 123 17 11365 11851
mp 11795 11796 11852
intro 11853
mp 7801 1501 11854
intro 11855
gen 11856
mp 126 1501 11857
intro 11858
dne 11859
mp 10036 1501 11860
intro 11861
gen 11862
mp 126 1501 11863
intro 11864
dne 11865
intro 11866
intro 11867
gen 11868
gen 11869
gen 11870
mp 136 11794 11871
intro 11872
= 4920 1
spec 116 0 1501
= 3221 1
subst 11876 5 1 1501 8856
mp 11874 11875 11877
intro 11878
intro 11879
gen 11880
gen 11881
mp 121 11873 11882
intro 11883
spec 110 1 1501
mp 3 11885 7498
intro 11886
gen 11887
mp 113 11884 11888
intro 11889
= 4918 1
spec 105 0 1501
mp 11891 11892 4924
intro 11893
gen 11894
mp 108 11890 11895
intro 11896
* 1 0
= 11898 0
spec 100 0 1501
mul0 1
law 11901
mp 11899 11900 11902
intro 11903
gen 11904
mp 103 11897 11905
intro 11906
spec 95 1 1501
spec 56 1 1501
mp 56 11908 11909
intro 11910
gen 11911
mp 98 11907 11912
intro 11913
spec 90 51 1501
spec 53 1 1501
mp 53 11915 11916
intro 11917
gen 11918
mp 93 11914 11919
intro 11920
* 69 203
* 5 203
* 17 11923
= 11922 11924
imp 84 11925
all 11926
* 59 0
* 5 11898
= 11928 11929
ind 84
* 69 0
= 11932 1
= 5444 70
= 1 5447
refl 11898
law 11936
subst 11935 11898 0 11902 11937
refl 5447
law 11939
subst 11934 0 11898 11938 11940
= 1 5444
subst 11942 5447 0 5554 11940
subst 6373 5447 11929 11941 11943
mul0 59
law 11945
subst 11933 0 11929 11944 11946
mp 11930 11931 11947
* 553 6
= 11949 1
+ 82 69
* 553 5
+ 11952 553
= 11953 1
+ 83 69
* 122 69
+ 11956 553
= 11957 1
+ 59 5
* 17 11959
+ 69 17
* 122 11961
= 11962 372
* 17 6
= 1 11964
mulS 5 1
law 11966
refl 11923
law 11968
subst 11965 11923 11959 11967 11969
refl 11960
law 11971
subst 11963 11959 11923 11970 11972
= 1 11962
* 122 351
+ 11956 372
= 11975 11976
spec 4434 59 4435
spec 11977 5 11978
subst 11974 11960 11955 11979 11972
subst 11958 11960 11924 11973 11980
+ 1 553
= 11953 11982
refl 11951
law 11984
subst 11983 82 83 1501 11985
subst 11954 11955 11924 11981 11986
mulS 69 1
law 11988
subst 11950 11951 11924 11987 11989
intro 11990
gen 11991
mp 11927 11948 11992
gen 11993
gen 11994
mp 87 11921 11995
intro 11996
* 875 5
= 11998 1
* 1 18
* 5 875
= 12001 1
+ 2046 64
+ 1998 2117
= 12004 1
+ 70 64
+ 158 2117
= 12007 7237
spec 66 1 1501
spec 65 5 12009
refl 12006
law 12011
subst 12008 64 59 12010 12012
= 12004 5104
spec 65 17 12009
refl 12003
law 12016
subst 12014 2046 70 12015 12017
subst 12005 12006 77 12013 12018
* 5 123
+ 1998 59
= 12020 12021
spec 73 17 4846
spec 12022 5 12023
subst 12002 12003 77 12019 12024
* 875 1
* 1 875
= 12026 12027
spec 66 18 1501
spec 12028 1 12029
subst 11999 12000 77 12025 12030
gen 12031
gen 12032
gen 12033
mp 81 11997 12034
intro 12035
* 17 11090
* 17 203
+ 69 12038
= 12037 12039
imp 72 12040
all 12041
* 5 4918
+ 59 5447
= 12043 12044
ind 72
* 17 4920
= 12047 1
= 69 1
+ 59 0
+ 69 0
= 12051 351
refl 12050
law 12053
subst 12052 0 5447 11943 12054
= 1 12051
add0 59
law 12057
subst 12056 12050 59 12058 12054
subst 12049 12050 12044 12055 12059
= 12047 70
refl 12043
law 12062
subst 12061 4918 1 4924 12063
subst 12048 59 12044 12060 12064
mp 12045 12046 12065
* 122 11104
= 12067 1
* 17 9
s 18
* 122 12070
= 12071 1
+ 68 17
* 122 18
+ 12074 122
= 12075 1
+ 71 17
+ 553 158
+ 12078 122
= 12079 1
+ 70 17
+ 69 12081
+ 158 122
+ 553 12083
= 12084 554
* 122 6
= 1 12086
mulS 17 1
law 12088
refl 12038
law 12090
subst 12087 12038 12081 12089 12091
refl 12082
law 12093
subst 12085 12081 12038 12092 12094
+ 12078 1
+ 553 7237
= 12096 12097
+ 7560 1
+ 611 8
= 12099 12100
all 12101
spec 23 69 1501
spec 12102 70 12103
spec 12098 17 12104
subst 12080 12082 12039 12095 12105
= 12075 3214
refl 12073
law 12108
subst 12107 68 71 1501 12109
subst 12076 12077 12039 12106 12110
mulS 17 8
law 12112
subst 12072 12073 12039 12111 12113
= 12067 372
addS 5 1
law 12116
refl 12037
law 12118
subst 12115 11090 9 12117 12119
subst 12068 12069 12039 12114 12120
intro 12121
gen 12122
mp 12042 12066 12123
gen 12124
gen 12125
mp 75 12036 12126
intro 12127
= 11923 5051
imp 65 12129
all 12130
= 11898 48
ind 65
= 5447 1
subst 10673 48 0 10672 10675
subst 12134 0 48 12135 11902
mp 12132 12133 12136
= 11964 1
= 11961 1
= 1 4663
spec 62 1 1501
spec 61 5 12141
subst 12140 5051 5077 12142 5114
= 11961 42
refl 11959
law 12145
subst 12144 59 64 1501 12146
subst 12139 5077 5051 12143 12147
subst 12138 11959 5051 12148 11967
intro 12149
gen 12150
mp 12131 12137 12151
gen 12152
mp 67 12128 12153
intro 12154
* 6 203
+ 11923 203
= 12156 12157
imp 61 12158
all 12159
+ 11898 0
= 10357 12161
ind 61
= 10361 1
+ 5447 0
= 1 12165
add0 11898
law 12167
refl 12161
law 12169
subst 12166 12161 11898 12168 12170
subst 6373 11898 12161 12171 11938
subst 12164 0 12161 12172 10365
mp 12162 12163 12173
* 178 6
= 12175 1
+ 7831 178
= 12177 1
+ 60 6
+ 69 5
+ 12180 178
= 12181 1
+ 60 5
s 12183
+ 12180 17
s 12185
= 12186 1
+ 11959 1
s 12188
+ 11961 5
s 12190
= 12191 1
+ 11959 203
+ 11961 6
= 12194 11092
refl 12193
law 12196
subst 12195 11959 11923 11970 12197
= 1 12194
addS 11959 1
law 12200
subst 12199 12193 12189 12201 12197
subst 12192 12193 12157 12198 12202
= 12186 203
+ 12180 1
+ 351 5
= 12205 12206
+ 7489 1
+ 554 5
= 12208 12209
all 12210
spec 29 59 1501
spec 12211 1 12212
spec 12207 5 12213
refl 12184
law 12215
subst 12204 12183 12188 12214 12216
subst 12187 12189 12157 12203 12217
addS 60 5
law 12219
subst 12182 12184 12157 12218 12220
= 12177 11096
subst 12222 58 60 1501 10491
subst 12178 12179 12157 12221 12223
mulS 6 1
law 12225
subst 12176 10489 12157 12224 12226
intro 12227
gen 12228
mp 12160 12174 12229
gen 12230
mp 63 12155 12231
intro 12232
* 51 203
= 12234 203
imp 56 12235
all 12236
* 51 0
= 12238 0
ind 56
mul0 51
law 12241
mp 12239 12240 12242
* 51 6
= 12244 1
+ 55 51
+ 1023 51
= 12247 1
+ 55 0
s 12249
+ 1023 0
s 12251
= 12252 1
s 55
= 1024 203
refl 12254
law 12256
subst 12255 55 1 1501 12257
= 12252 203
add0 55
law 12260
refl 12250
law 12262
subst 12259 12249 55 12261 12263
subst 12253 12254 203 12258 12264
addS 55 0
law 12266
subst 12248 12250 203 12265 12267
mulS 51 1
law 12269
subst 12245 12246 203 12268 12270
intro 12271
gen 12272
mp 12237 12243 12273
mp 57 12233 12274
intro 12275
= 5445 1
+ 11898 1
+ 5447 5
= 12279 1
= 12279 13
refl 12278
law 12282
subst 12281 11898 0 11902 12283
subst 12280 2 1 7498 12284
mulS 1 0
law 12286
subst 12277 12278 1 12285 12287
gen 12288
mp 54 12276 12289
intro 12290
* 0 203
= 12292 0
imp 49 12293
all 12294
* 0 0
= 12296 0
ind 49
mul0 0
law 12299
mp 12297 12298 12300
* 0 6
= 12302 1
+ 48 0
+ 7501 0
= 12305 1
add0 48
law 12307
subst 12306 48 0 1501 12308
mulS 0 1
law 12310
subst 12303 12304 0 12309 12311
intro 12312
gen 12313
mp 12295 12301 12314
mp 50 12291 12315
intro 12316
= 123 25
= 122 17
imp 12318 12319
= 138 8
imp 12321 7575
all 12322
spec 40 17 1501
spec 12323 5 12324
spec 12320 1 12325
= 145 1
= 6836 1
spec 14 5 4913
subst 12328 13 8 12329 1501
subst 12327 42 8 12330 9254
mp 36 12326 12331
intro 12332
gen 12333
gen 12334
gen 12335
mp 47 12317 12336
intro 12337
+ 17 203
= 12339 11090
imp 12340 37
imp 38 12341
all 12342
= 4920 4918
imp 12344 114
ind 38
subst 11876 4918 1 4924 1501
subst 627 4920 1 12347 11111
intro 12348
mp 12345 12346 12349
= 11171 9
inj 25 8
law 12352
+ 122 6
= 12354 1
subst 12355 11090 9 12117 1501
= 1 12354
addS 17 1
law 12358
refl 12339
law 12360
subst 12357 12339 11171 12359 12361
subst 11174 12339 9 12356 12362
mp 12351 12353 12363
mp 36 1501 12364
intro 12365
intro 12366
gen 12367
mp 12343 12350 12368
gen 12369
gen 12370
mp 41 12338 12371
intro 12372
+ 122 18
= 12374 1
+ 875 5
= 12376 1
+ 9634 1
+ 3311 1
+ 17 123
= 12379 12380
spec 4827 17 4828
spec 12381 1 12382
= 12376 13
spec 3215 5 3216
refl 19
law 12386
subst 12384 18 9634 12385 12387
subst 12377 12378 31 12383 12388
= 1 12376
+ 875 1
+ 122 25
= 12391 12392
spec 3368 5 3369
spec 12393 1 12394
subst 12390 19 20 12395 12387
subst 12375 19 31 12389 12396
gen 12397
gen 12398
gen 12399
mp 35 12373 12400
intro 12401
+ 17 13
+ 145 17
= 1 12404
spec 3368 1 3369
spec 4826 5 12406
refl 26
law 12408
subst 12405 26 12403 12407 12409
= 12374 123
refl 20
law 12412
subst 12411 8 13 9664 12413
subst 12375 12403 26 12410 12414
subst 12377 20 26 12415 12395
gen 12416
gen 12417
gen 12418
mp 30 12402 12419
intro 12420
+ 18 203
+ 17 11090
= 12422 12423
imp 21 12424
all 12425
+ 8 0
+ 5 4918
= 12427 12428
ind 21
+ 18 0
= 12431 1
= 18 25
= 1 4920
refl 4918
law 12435
subst 12434 4918 1 4924 12436
refl 8
law 12438
subst 12433 1 4918 12437 12439
add0 8
law 12441
subst 12432 8 12428 12440 12442
mp 12429 12430 12443
+ 875 6
= 12445 1
s 19
s 12376
= 12448 1
s 20
s 12374
= 12451 1
+ 17 9
+ 122 12070
= 12454 123
= 1 11104
subst 12456 11090 9 12117 11144
refl 12453
law 12458
subst 12455 9 11090 12457 12459
= 1 12454
addS 17 8
law 12462
subst 12461 12453 12450 12463 12459
subst 12452 12453 12423 12460 12464
= 12448 203
refl 12447
law 12467
subst 12466 19 20 1501 12468
subst 12449 12450 12423 12465 12469
addS 18 1
law 12471
subst 12446 12447 12423 12470 12472
intro 12473
gen 12474
mp 12426 12444 12475
gen 12476
gen 12477
mp 24 12421 12478
intro 12479
+ 203 5
= 11090 12481
imp 14 12482
all 12483
= 4918 2
ind 14
= 1 5543
refl 2
law 12488
subst 12487 2 1 7498 12489
subst 11874 1 2 12490 4924
mp 12485 12486 12491
= 12070 1
s 13
+ 6 17
= 1 12495
spec 11 1 1501
spec 10 5 12497
refl 12481
law 12499
subst 12496 12481 12494 12498 12500
= 12070 203
refl 9
law 12503
subst 12502 8 13 1501 12504
subst 12493 12494 12481 12501 12505
subst 11105 9 12481 12506 12117
intro 12507
gen 12508
mp 12484 12492 12509
gen 12510
mp 16 12480 12511
intro 12512
+ 6 203
s 11090
= 12514 12515
imp 10 12516
all 12517
+ 203 0
= 12519 4919
ind 10
+ 6 0
= 12522 1
subst 11044 1 4918 12437 11066
add0 203
law 12525
subst 12523 203 4919 12524 12526
mp 12520 12521 12527
+ 178 6
= 12529 1
s 7
s 11106
= 12532 1
s 9
s 12070
= 12535 203
refl 12534
law 12537
subst 12536 9 11090 12457 12538
= 12532 203
refl 12531
law 12541
subst 12540 7 9 1501 12542
subst 12533 12534 12515 12539 12543
addS 6 1
law 12545
subst 12530 12531 12515 12544 12546
intro 12547
gen 12548
mp 12518 12528 12549
gen 12550
mp 12 12513 12551
intro 12552
+ 0 203
= 12554 203
imp 3 12555
all 12556
= 5547 0
ind 3
mp 12558 12559 5549
+ 0 6
= 12561 1
s 2
s 5543
= 12564 203
refl 12563
law 12566
subst 12565 2 1 1501 12567
addS 0 1
law 12569
subst 12562 12563 203 12568 12570
intro 12571
gen 12572
mp 12557 12560 12573
mp 4 12553 12574"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → (((Nat.succ n1) = n0) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))) → False)) → False) → False)) → False) → False)) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))) → False)) → False) → False)) → False) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → (((Nat.succ n1) = n0) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = (0 + (n0 * n7))) → False)) → False) → False)) → False) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n4 * n4) + (n5 * n5)) + (n0 * n6)) = (0 + (n0 * n7))) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n6)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) → False)) → False) → False)) → False) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (((Nat.succ n1) = n0) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))))) → False)) ∧ (((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))))) → False) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6)))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (((Nat.succ n1) = n0) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0)))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n6) = n0))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → (((∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = (0 + (n0 * n7))))) → False) → ((∃ n6 : Nat, (∃ n7 : Nat, ((((n4 * n4) + (n5 * n5)) + (n0 * n6)) = (0 + (n0 * n7))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n6)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))))) → False)))))))))))))) :=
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
