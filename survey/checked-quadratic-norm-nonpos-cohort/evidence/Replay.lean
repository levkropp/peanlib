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
  peanis_table% "v n1
* 0 0
z
* 2 2
+ 1 3
v n2
v n0
* 5 6
+ 7 3
* 8 6
* 2 6
* 5 2
+ 10 11
* 12 2
+ 9 13
+ 4 14
+ 15 2
* 2 0
* 0 2
+ 17 18
* 12 6
* 8 2
+ 20 21
+ 19 22
* 6 6
* 5 24
+ 1 25
+ 23 26
= 16 27
all 28
all 29
all 30
+ 11 10
* 32 2
+ 3 7
* 34 6
+ 33 35
+ 4 36
+ 37 2
* 34 2
* 32 6
+ 39 40
+ 19 41
+ 42 26
= 38 43
all 44
all 45
all 46
+ 3 1
+ 48 14
+ 49 2
+ 18 17
+ 51 22
+ 52 26
= 50 53
all 54
all 55
all 56
+ 48 36
+ 58 2
+ 51 41
+ 60 26
= 59 61
all 62
all 63
all 64
+ 2 6
* 5 5
v n3
* 68 1
+ 67 69
= 66 70
bot
imp 71 72
all 73
imp 74 72
all 75
all 76
all 77
s 2
+ 79 6
= 80 68
imp 81 72
all 82
imp 83 72
= 26 2
= 0 2
imp 85 86
imp 84 87
all 88
all 89
all 90
= 6 2
imp 85 92
imp 84 93
all 94
all 95
all 96
imp 92 85
imp 86 98
all 99
all 100
all 101
imp 102 72
imp 97 103
imp 104 72
imp 105 72
imp 91 106
imp 107 72
imp 108 72
imp 78 109
imp 110 72
imp 111 72
imp 65 112
imp 113 72
imp 114 72
imp 57 115
imp 116 72
imp 117 72
imp 47 118
imp 119 72
imp 120 72
imp 31 121
imp 122 72"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
= 7 5
imp 154 89
all 155
imp 156 89
imp 157 89
all 158
= 1 0
imp 160 89
s 1
= 5 162
imp 163 89
all 164
imp 165 89
imp 161 166
all 167
imp 99 89
s 17
+ 170 1
= 171 5
imp 172 89
all 173
imp 174 89
imp 169 175
imp 103 176
all 177
all 178
= 8 17
imp 180 89
all 181
imp 182 89
imp 183 99
imp 103 184
all 185
all 186
* 5 5
* 0 0
+ 188 189
+ 70 189
* 191 1
* 17 0
+ 48 193
* 194 0
+ 192 195
+ 190 196
+ 197 0
* 0 5
* 5 0
+ 199 200
* 194 1
* 191 0
+ 202 203
+ 201 204
* 1 1
* 17 206
+ 188 207
+ 205 208
= 198 209
all 210
all 211
all 212
+ 193 48
* 214 0
+ 189 70
* 216 1
+ 215 217
+ 190 218
+ 219 0
* 216 0
* 214 1
+ 221 222
+ 201 223
+ 224 208
= 220 225
all 226
all 227
all 228
+ 189 188
+ 230 196
+ 231 0
+ 200 199
+ 233 204
+ 234 208
= 232 235
all 236
all 237
all 238
+ 230 218
+ 240 0
+ 233 223
+ 242 208
= 241 243
all 244
all 245
all 246
* 17 17
* 107 188
+ 248 249
= 2 250
imp 251 89
all 252
imp 253 89
all 254
all 255
all 256
= 8 0
imp 258 89
all 259
imp 260 89
imp 261 160
all 262
= 8 188
imp 264 89
all 265
imp 266 89
all 267
+ 51 1
= 269 107
imp 270 89
all 271
imp 272 89
= 208 0
= 5 0
imp 274 275
imp 273 276
all 277
all 278
all 279
imp 274 160
imp 273 281
all 282
all 283
all 284
imp 160 274
imp 275 286
all 287
all 288
all 289
imp 290 89
imp 285 291
imp 292 89
imp 293 89
imp 280 294
imp 295 89
imp 296 89
imp 257 297
imp 298 89
imp 299 89
imp 247 300
imp 301 89
imp 302 89
imp 239 303
imp 304 89
imp 305 89
imp 229 306
imp 307 89
hyp
mp 213 309 309
mp 229 309 309
mp 239 309 309
mp 247 309 309
mp 257 309 309
mp 280 309 309
mp 285 309 309
mp 290 316 309
intro 317
mp 293 315 318
intro 319
mp 296 314 320
intro 321
mp 299 313 322
intro 323
mp 302 312 324
intro 325
mp 305 311 326
intro 327
mp 308 310 328
intro 329
intro 330
+ 206 249
= 332 0
= 1 17
refl 5
law 335
subst 334 5 0 309 336
* 107 206
+ 189 338
= 339 0
= 1 5
refl 1
law 342
subst 341 1 0 309 343
* 107 189
+ 189 345
= 346 1
+ 0 0
add0 0
law 349
* 17 189
+ 0 351
+ 0 345
= 353 2
= 345 1
mul0 17
law 356
* 107 1
= 345 358
mul0 0
law 360
refl 351
law 362
subst 359 189 0 361 363
subst 355 193 0 357 364
refl 352
law 366
subst 354 351 0 365 367
+ 1 345
= 346 369
+ 189 351
refl 371
law 372
subst 370 189 0 361 373
subst 347 352 348 368 374
subst 347 348 0 350 375
subst 340 0 1 344 376
subst 333 0 5 337 377
intro 378
intro 379
gen 380
gen 381
gen 382
mp 290 331 383
intro 384
spec 262 1 309
+ 188 1
= 387 250
imp 388 89
all 389
imp 390 89
= 25 248
imp 392 89
all 393
imp 394 89
+ 248 1
= 396 5
imp 397 89
all 398
imp 399 89
imp 400 103
imp 395 401
spec 120 1 309
spec 119 206 403
spec 402 208 404
spec 267 1 309
mp 267 405 406
+ 249 1
= 408 250
imp 409 89
all 410
imp 411 89
= 387 249
imp 413 89
all 414
imp 415 89
* 122 248
= 396 417
imp 418 89
all 419
imp 420 89
+ 417 1
= 422 5
imp 423 89
all 424
imp 425 89
imp 426 400
imp 421 427
* 107 107
+ 429 1
= 430 17
imp 431 89
all 432
imp 433 89
= 430 5
imp 435 89
all 436
imp 437 89
imp 103 438
imp 434 439
all 440
spec 120 206 309
spec 441 207 442
spec 428 208 443
* 51 188
+ 445 1
= 446 249
imp 447 89
all 448
imp 449 89
= 387 445
imp 451 89
all 452
imp 453 89
* 51 248
= 396 455
imp 456 89
all 457
imp 458 89
+ 455 1
= 460 5
imp 461 89
all 462
imp 463 89
imp 464 400
imp 459 465
* 51 206
spec 441 467 442
spec 466 207 468
= 206 467
= 188 1
imp 471 400
spec 105 206 309
spec 472 467 473
= 1 445
spec 56 206 309
refl 467
law 477
subst 475 467 206 476 478
mp 470 474 479
mp 454 469 480
= 408 249
imp 482 89
all 483
imp 484 89
= 460 417
imp 486 89
all 487
imp 488 89
imp 426 464
imp 489 490
* 51 429
+ 492 1
= 493 17
imp 494 89
all 495
imp 496 89
= 493 5
imp 498 89
all 499
imp 500 89
imp 103 501
imp 497 502
all 503
spec 120 467 309
spec 504 207 505
spec 491 207 506
= 387 188
imp 508 89
all 509
imp 510 89
= 269 122
imp 512 89
all 513
imp 514 89
* 122 5
= 460 516
imp 517 89
all 518
imp 519 89
imp 400 520
imp 515 521
v n5
= 269 523
imp 524 89
all 525
imp 526 89
* 51 17
+ 528 1
* 523 5
= 529 530
imp 531 89
all 532
imp 533 89
imp 103 534
imp 527 535
all 536
= 529 143
imp 538 89
all 539
imp 540 89
imp 103 541
imp 273 542
all 543
all 544
spec 152 51 309
spec 545 17 546
spec 537 206 547
spec 522 206 548
mp 273 549 309
spec 92 206 309
mp 511 550 551
mp 450 507 552
= 207 207
= 249 1
imp 555 426
spec 105 207 309
spec 556 207 557
refl 207
law 559
mp 554 558 560
mp 485 553 561
mp 450 481 562
mp 416 444 563
+ 0 249
+ 565 1
= 566 250
imp 567 89
all 568
imp 569 89
= 408 565
imp 571 89
all 572
imp 573 89
+ 0 417
= 422 575
imp 576 89
all 577
imp 578 89
+ 575 1
= 580 5
imp 581 89
all 582
imp 583 89
imp 584 426
imp 579 585
* 523 429
+ 587 1
= 588 17
imp 589 89
all 590
imp 591 89
= 588 5
imp 593 89
all 594
imp 595 89
imp 103 596
imp 592 597
all 598
+ 0 207
spec 120 207 309
spec 599 600 601
spec 586 208 602
= 207 600
spec 556 600 557
* 1 17
* 1 606
= 1 565
= 565 1
+ 0 607
spec 3 607 309
= 565 2
* 1 70
* 5 143
= 614 59
* 1 107
= 358 616
spec 66 17 309
spec 617 1 618
refl 613
law 620
subst 615 70 606 619 621
* 606 1
* 5 107
* 624 1
* 5 358
= 625 626
spec 86 1 309
spec 85 17 628
spec 627 1 629
* 70 1
* 143 5
= 632 64
refl 631
law 634
subst 633 70 606 619 635
= 1 632
* 143 1
* 107 59
= 638 639
* 516 1
* 122 59
= 641 642
all 643
spec 86 17 309
spec 644 1 645
spec 640 1 646
subst 637 631 207 647 635
subst 555 631 623 636 648
subst 555 623 613 630 649
subst 555 613 607 622 650
refl 600
law 652
subst 612 207 607 651 653
subst 609 610 607 611 654
subst 608 600 607 655 653
subst 555 607 600 656 651
mp 604 605 657
mp 574 603 658
+ 250 1
= 660 250
imp 661 89
all 662
imp 663 89
+ 429 417
= 580 665
imp 666 89
all 667
imp 668 89
+ 665 1
= 670 5
imp 671 89
all 672
imp 673 89
imp 674 584
imp 669 675
+ 0 587
+ 677 1
= 678 17
imp 679 89
all 680
imp 681 89
= 678 5
imp 683 89
all 684
imp 685 89
imp 103 686
imp 682 687
all 688
spec 120 600 309
spec 689 208 690
spec 676 208 691
= 2 248
imp 693 89
all 694
imp 695 89
= 2 429
imp 697 89
all 698
imp 699 89
+ 429 5
= 580 701
imp 702 89
all 703
imp 704 89
imp 426 705
imp 700 706
* 122 122
= 2 708
imp 709 89
all 710
imp 711 89
+ 0 17
+ 713 1
+ 708 5
= 714 715
imp 716 89
all 717
imp 718 89
imp 103 719
imp 712 720
all 721
= 2 107
imp 723 89
all 724
imp 725 89
= 714 130
imp 727 89
all 728
imp 729 89
imp 103 730
imp 726 731
all 732
all 733
spec 139 0 309
spec 734 188 735
spec 722 207 736
spec 707 207 737
spec 97 188 309
mp 696 738 739
spec 92 207 309
mp 485 740 741
mp 570 692 742
= 208 208
= 250 1
imp 745 674
spec 105 208 309
spec 746 208 747
refl 208
law 749
mp 744 748 750
mp 664 743 751
mp 570 659 752
mp 412 564 753
mp 391 407 754
subst 103 208 0 309 755
mp 261 386 756
intro 757
intro 758
gen 759
gen 760
gen 761
mp 285 385 762
intro 763
= 25 0
imp 765 89
all 766
imp 767 89
spec 262 5 309
= 396 250
imp 770 89
all 771
imp 772 89
= 108 429
imp 774 89
all 775
imp 776 89
imp 438 116
imp 777 778
= 123 17
imp 780 89
all 781
imp 782 89
= 123 5
imp 784 89
all 785
imp 786 89
imp 103 787
imp 783 788
all 789
spec 120 5 309
spec 790 188 791
spec 779 208 792
spec 267 5 309
mp 395 793 794
+ 248 0
+ 796 1
= 797 250
imp 798 89
all 799
imp 800 89
= 396 796
imp 802 89
all 803
imp 804 89
+ 429 0
= 430 806
imp 807 89
all 808
imp 809 89
+ 806 1
= 811 5
imp 812 89
all 813
imp 814 89
imp 815 438
imp 810 816
+ 708 1
= 818 17
imp 819 89
all 820
imp 821 89
= 818 5
imp 823 89
all 824
imp 825 89
imp 103 826
imp 822 827
all 828
+ 188 0
spec 120 188 309
spec 829 830 831
spec 817 208 832
= 188 830
= 248 1
imp 835 438
spec 105 188 309
spec 836 830 837
= 1 796
add0 188
law 840
refl 830
law 842
subst 839 830 188 841 843
mp 834 838 844
mp 805 833 845
= 811 665
imp 847 89
all 848
imp 849 89
imp 674 815
imp 850 851
+ 708 0
+ 853 1
= 854 17
imp 855 89
all 856
imp 857 89
= 854 5
imp 859 89
all 860
imp 861 89
imp 103 862
imp 858 863
all 864
spec 120 830 309
spec 865 208 866
spec 852 208 867
= 2 249
imp 869 89
all 870
imp 871 89
= 396 248
imp 873 89
all 874
imp 875 89
= 430 429
imp 877 89
all 878
imp 879 89
= 811 701
imp 881 89
all 882
imp 883 89
imp 97 884
imp 880 885
= 818 708
imp 887 89
all 888
imp 889 89
+ 708 17
+ 891 1
= 892 715
imp 893 89
all 894
imp 895 89
imp 103 896
imp 890 897
all 898
* 523 523
+ 900 1
= 901 107
imp 902 89
all 903
imp 904 89
+ 900 17
+ 906 1
= 907 130
imp 908 89
all 909
imp 910 89
imp 103 911
imp 905 912
all 913
all 914
spec 139 188 309
spec 915 188 916
spec 899 0 917
spec 886 207 918
spec 92 188 309
mp 876 919 920
spec 97 207 309
mp 872 921 922
mp 801 868 923
mp 664 924 751
mp 801 846 925
mp 773 795 926
subst 116 208 0 309 927
mp 768 769 928
intro 929
intro 930
gen 931
gen 932
gen 933
mp 280 764 934
intro 935
* 5 51
+ 937 1
= 938 188
imp 939 89
all 940
imp 941 89
= 8 937
imp 943 89
all 944
imp 945 89
* 17 51
= 25 947
imp 948 89
all 949
imp 950 89
+ 947 1
= 952 5
imp 953 89
all 954
imp 955 89
imp 956 103
imp 951 957
spec 119 52 403
spec 958 206 959
= 1 52
spec 105 1 309
spec 104 52 962
= 1 937
spec 53 1 309
refl 52
law 966
subst 964 52 1 965 967
mp 961 963 968
mp 946 960 969
= 952 248
imp 971 89
all 972
imp 973 89
imp 400 956
imp 974 975
* 107 51
+ 977 1
= 978 17
imp 979 89
all 980
imp 981 89
= 978 5
imp 983 89
all 984
imp 985 89
imp 103 986
imp 982 987
all 988
spec 120 52 309
spec 989 206 990
spec 976 206 991
= 269 5
imp 993 89
all 994
imp 995 89
= 25 17
imp 997 89
all 998
imp 999 89
= 952 69
imp 1001 89
all 1002
imp 1003 89
imp 996 1004
imp 1000 1005
= 108 107
imp 1007 89
all 1008
imp 1009 89
* 107 17
+ 1011 1
= 1012 143
imp 1013 89
all 1014
imp 1015 89
imp 103 1016
imp 1010 1017
all 1018
spec 152 1 309
spec 151 1 1020
spec 1019 51 1021
spec 1006 1 1022
spec 92 1 309
mp 92 1023 1024
= 0 1
imp 1026 89
imp 1027 996
imp 97 1028
spec 178 0 309
spec 1029 1 1030
spec 97 1 309
mp 97 1031 1032
refl 0
law 1034
subst 160 0 1 309 1035
mp 160 309 1036
intro 1037
mp 1027 1033 1038
mp 996 1025 1039
mp 942 992 1040
= 206 206
spec 472 206 473
refl 206
law 1044
mp 1042 1043 1045
mp 511 1041 1046
mp 942 970 1047
mp 267 309 1048
intro 1049
= 1 206
spec 104 206 962
= 1 189
refl 189
law 1054
subst 1053 189 0 361 1055
subst 1051 0 1 344 1056
mp 1051 1052 1057
mp 267 309 1058
intro 1059
mp 161 1050 1060
intro 1061
dne 1062
gen 1063
mp 268 936 1064
intro 1065
spec 186 1 309
spec 185 0 1067
mp 261 1068 309
mp 97 1069 1032
intro 1070
gen 1071
mp 263 1066 1072
intro 1073
spec 97 208 309
gen 1075
gen 1076
gen 1077
mp 257 1074 1078
intro 1079
+ 189 248
* 107 0
+ 1082 199
* 1083 0
+ 189 143
* 1085 5
+ 1084 1086
+ 1081 1087
+ 1088 0
= 1089 1
+ 607 188
* 0 17
+ 193 1092
* 1085 0
* 1083 5
+ 1094 1095
+ 1093 1096
+ 1097 250
= 1 1098
= 1098 1
+ 0 1091
spec 3 1091 309
+ 0 208
+ 0 250
= 1104 2
+ 188 607
+ 1 248
= 396 1107
spec 15 188 309
spec 1108 607 1109
= 250 396
subst 1111 207 607 651 750
subst 745 1106 1091 1110 1112
refl 1103
law 1114
subst 1105 208 1091 1113 1115
+ 1 250
= 1098 1117
= 1097 1
+ 0 223
+ 0 1096
= 1121 2
= 1096 1
+ 0 222
+ 0 1095
= 1125 2
= 1095 1
spec 49 1 309
= 1095 64
= 1083 1
+ 0 48
+ 0 199
= 1132 2
refl 1131
law 1134
subst 1133 48 0 1128 1135
+ 1 199
= 1083 1137
refl 214
law 1139
subst 1138 193 0 357 1140
subst 1130 1131 348 1136 1141
subst 1130 348 0 350 1142
refl 222
law 1144
subst 1129 214 0 1143 1145
subst 1127 48 0 1128 1146
refl 1124
law 1148
subst 1126 222 0 1147 1149
+ 1 1095
= 1096 1151
= 1094 1
* 606 0
mul0 606
law 1155
* 1 0
= 1094 1157
= 1085 1
+ 0 606
spec 3 606 309
+ 0 70
+ 0 143
= 1163 2
refl 1162
law 1165
subst 1164 70 606 619 1166
+ 1 143
= 1085 1168
refl 216
law 1170
subst 1169 189 0 361 1171
subst 1159 1162 1160 1167 1172
subst 1159 1160 606 1161 1173
refl 221
law 1175
subst 1158 216 606 1174 1176
subst 1153 1154 0 1156 1177
refl 223
law 1179
subst 1152 221 0 1178 1180
subst 1123 1124 348 1150 1181
subst 1123 348 0 350 1182
refl 1120
law 1184
subst 1122 223 0 1183 1185
+ 1 1096
= 1097 1187
= 1093 1
+ 0 1092
= 1190 2
spec 49 5 309
refl 1132
law 1193
subst 1191 199 0 1192 1194
+ 1 1092
= 1093 1196
mul0 5
law 1198
refl 233
law 1200
subst 1197 200 0 1199 1201
subst 1189 1132 348 1195 1202
subst 1189 348 0 350 1203
refl 242
law 1205
subst 1188 233 0 1204 1206
subst 1119 1120 348 1186 1207
subst 1119 348 0 350 1208
refl 243
law 1210
subst 1118 242 0 1209 1211
subst 1100 1103 1101 1116 1212
subst 1100 1101 1091 1102 1213
subst 1099 243 1091 1214 1211
+ 1091 0
add0 1091
law 1217
+ 1 0
= 1089 1219
= 1088 1
+ 188 218
+ 248 1087
= 1223 396
= 1087 1
+ 0 217
+ 0 1086
= 1227 2
= 1086 1
* 624 5
= 1230 1
subst 1231 613 607 622 630
= 1086 64
refl 217
law 1234
subst 1233 216 606 1174 1235
subst 1229 623 607 1232 1236
refl 1226
law 1238
subst 1228 217 607 1237 1239
+ 1 1086
= 1087 1241
= 1084 1
= 1084 1157
refl 215
law 1245
subst 1244 214 0 1143 1246
subst 1243 189 0 361 1247
refl 218
law 1249
subst 1242 215 0 1248 1250
subst 1225 1226 610 1240 1251
subst 1225 610 607 611 1252
refl 1222
law 1254
subst 1224 218 607 1253 1255
+ 1 1087
= 1088 1257
= 1081 1
+ 0 188
spec 3 188 309
= 1081 1107
refl 230
law 1263
subst 1262 189 0 361 1264
subst 1259 1260 188 1261 1265
refl 240
law 1267
subst 1258 230 188 1266 1268
subst 1221 1222 1106 1256 1269
subst 1221 1106 1091 1110 1270
refl 241
law 1272
subst 1220 240 1091 1271 1273
subst 1090 1216 1091 1218 1274
subst 1090 1091 243 1215 1275
gen 1276
gen 1277
gen 1278
mp 247 1080 1279
intro 1280
+ 143 189
* 1282 5
+ 199 1082
* 1284 0
+ 1283 1285
+ 1081 1286
+ 1287 0
= 1288 1
* 1284 5
* 1282 0
+ 1290 1291
+ 1093 1292
+ 1293 250
= 1 1294
= 1294 1
= 1294 1117
= 1293 1
+ 0 204
+ 0 1292
= 1300 2
= 1292 1
+ 0 203
+ 0 1291
= 1304 2
= 1291 1
= 1291 1157
= 1282 1
+ 606 0
add0 606
law 1310
+ 606 189
+ 624 189
+ 624 1
= 1313 1314
refl 1312
law 1316
subst 1315 189 0 361 1317
+ 1 189
= 1282 1319
refl 191
law 1321
subst 1320 70 606 619 1322
subst 1308 1312 1309 1318 1323
subst 1308 1309 606 1311 1324
refl 203
law 1326
subst 1307 191 606 1325 1327
subst 1306 1154 0 1156 1328
refl 1303
law 1330
subst 1305 203 0 1329 1331
+ 1 1291
= 1292 1333
= 1290 1
= 1290 64
= 1284 1
+ 0 193
+ 0 1082
= 1339 2
refl 1338
law 1341
subst 1340 193 0 357 1342
+ 1 1082
= 1284 1344
refl 194
law 1346
subst 1345 48 0 1128 1347
subst 1337 1338 348 1343 1348
subst 1337 348 0 350 1349
refl 202
law 1351
subst 1336 194 0 1350 1352
subst 1335 48 0 1128 1353
refl 204
law 1355
subst 1334 202 0 1354 1356
subst 1302 1303 348 1332 1357
subst 1302 348 0 350 1358
refl 1299
law 1360
subst 1301 204 0 1359 1361
+ 1 1292
= 1293 1363
refl 234
law 1365
subst 1364 233 0 1204 1366
subst 1298 1299 348 1362 1367
subst 1298 348 0 350 1368
refl 235
law 1370
subst 1297 234 0 1369 1371
subst 1296 1103 1101 1116 1372
subst 1296 1101 1091 1102 1373
subst 1295 235 1091 1374 1371
= 1288 1219
= 1287 1
+ 188 196
+ 248 1286
= 1379 396
= 1286 1
+ 607 0
add0 607
law 1383
+ 607 195
* 5 624
+ 1386 1285
+ 1386 1
= 1387 1388
= 1285 1
= 1285 1157
refl 195
law 1392
subst 1391 194 0 1350 1393
subst 1390 189 0 361 1394
refl 1385
law 1396
subst 1389 195 0 1395 1397
+ 1 1285
= 1286 1399
= 1283 1
= 1283 64
refl 192
law 1403
subst 1402 191 606 1325 1404
subst 1401 623 607 1232 1405
refl 196
law 1407
subst 1400 192 607 1406 1408
subst 1381 1385 1382 1398 1409
subst 1381 1382 607 1384 1410
refl 1378
law 1412
subst 1380 196 607 1411 1413
+ 1 1286
= 1287 1415
refl 231
law 1417
subst 1416 230 188 1266 1418
subst 1377 1378 1106 1414 1419
subst 1377 1106 1091 1110 1420
refl 232
law 1422
subst 1376 231 1091 1421 1423
subst 1289 1216 1091 1218 1424
subst 1289 1091 235 1375 1425
gen 1426
gen 1427
gen 1428
mp 239 1281 1429
intro 1430
+ 248 189
+ 1432 1087
+ 1433 0
= 1434 1
+ 1092 193
+ 1436 1096
+ 1437 250
= 1 1438
= 1438 1
= 1438 1117
= 1437 1
= 1437 1187
= 1436 1
+ 0 200
= 1338 2
refl 1445
law 1447
subst 1446 200 0 1199 1448
+ 1 193
= 1436 1450
refl 201
law 1452
subst 1451 199 0 1192 1453
subst 1444 1445 348 1449 1454
subst 1444 348 0 350 1455
refl 224
law 1457
subst 1443 201 0 1456 1458
subst 1442 1120 348 1186 1459
subst 1442 348 0 350 1460
refl 225
law 1462
subst 1441 224 0 1461 1463
subst 1440 1103 1101 1116 1464
subst 1440 1101 1091 1102 1465
subst 1439 225 1091 1466 1463
= 1434 1219
= 1433 1
= 1433 1257
= 1432 1
= 1432 396
refl 190
law 1473
subst 1472 189 0 361 1474
subst 1471 830 188 841 1475
refl 219
law 1477
subst 1470 190 188 1476 1478
subst 1469 1222 1106 1256 1479
subst 1469 1106 1091 1110 1480
refl 220
law 1482
subst 1468 219 1091 1481 1483
subst 1435 1216 1091 1218 1484
subst 1435 1091 225 1467 1485
gen 1486
gen 1487
gen 1488
mp 229 1431 1489
intro 1490
+ 1432 1286
+ 1492 0
= 1493 1
+ 1436 1292
+ 1495 250
= 1 1496
= 1496 1
= 1496 1117
= 1495 1
= 1495 1363
refl 205
law 1502
subst 1501 201 0 1456 1503
subst 1500 1299 348 1362 1504
subst 1500 348 0 350 1505
refl 209
law 1507
subst 1499 205 0 1506 1508
subst 1498 1103 1101 1116 1509
subst 1498 1101 1091 1102 1510
subst 1497 209 1091 1511 1508
= 1493 1219
= 1492 1
= 1492 1415
refl 197
law 1516
subst 1515 190 188 1476 1517
subst 1514 1378 1106 1414 1518
subst 1514 1106 1091 1110 1519
refl 198
law 1521
subst 1513 197 1091 1520 1522
subst 1494 1216 1091 1218 1523
subst 1494 1091 209 1512 1524
gen 1525
gen 1526
gen 1527
mp 213 1491 1528
intro 1529
= 171 17
imp 1531 89
all 1532
imp 1533 89
spec 158 5 309
s 107
+ 1536 1
= 1537 17
imp 1538 89
all 1539
imp 1540 89
= 1537 5
imp 1542 89
all 1543
imp 1544 89
imp 103 1545
imp 1541 1546
s 122
+ 1548 1
= 1549 17
imp 1550 89
all 1551
imp 1552 89
= 1549 5
imp 1554 89
all 1555
imp 1556 89
imp 103 1557
imp 1553 1558
all 1559
spec 120 6 309
spec 1560 1 1561
spec 1547 5 1562
= 17 1
imp 1564 89
imp 1565 1545
imp 116 1566
spec 178 5 309
spec 1567 1 1568
mp 103 1569 309
mp 169 1570 309
mp 175 1563 1571
mp 183 1572 309
mp 1534 1535 1573
intro 1574
dne 1575
intro 1576
intro 1577
gen 1578
gen 1579
mp 187 1530 1580
intro 1581
spec 167 1 309
mp 161 1583 309
= 1549 107
imp 1585 89
all 1586
imp 1587 89
spec 1586 1 309
+ 1548 5
= 1590 1
= 1 107
= 1 128
refl 130
law 1594
subst 1593 130 17 309 1595
refl 17
law 1597
subst 1592 17 130 1596 1598
= 1590 123
subst 334 5 162 309 336
+ 1 107
+ 51 1602
+ 107 162
+ 122 6
= 1 1605
= 1605 1
+ 107 269
+ 51 5
+ 122 1609
= 1610 1
+ 51 108
+ 122 5
+ 51 1613
= 1614 269
+ 1 122
= 123 1616
spec 15 107 309
spec 1617 1 1618
refl 1612
law 1620
subst 1615 108 1602 1619 1621
+ 122 269
+ 51 123
= 1623 1624
+ 523 8
+ 523 1
+ 5 1627
= 1626 1628
all 1629
spec 34 107 309
spec 1630 51 1631
spec 1625 1 1632
subst 1611 1612 1603 1622 1633
= 1605 123
= 6 1
+ 1 51
spec 15 1 309
spec 14 51 1638
+ 5 51
= 1 1640
= 1640 1
s 1219
+ 5 0
s 1644
= 1645 162
add0 1
law 1647
refl 1643
law 1649
subst 1646 1219 1 1648 1650
addS 1 0
law 1652
subst 1642 1643 162 1651 1653
refl 1637
law 1655
subst 1641 1637 162 1654 1656
subst 1636 1637 269 1639 1657
refl 1604
law 1659
subst 1635 162 269 1658 1660
subst 1607 1608 1603 1634 1661
subst 1606 1604 1603 1662 1660
+ 51 107
+ 1664 1
+ 51 122
+ 1666 5
= 1667 1
+ 1666 1
= 1669 1624
+ 1609 1
+ 51 8
= 1671 1672
all 1673
spec 23 51 309
spec 1674 107 1675
spec 1670 1 1676
subst 1668 1612 1603 1622 1677
= 1590 13
= 1548 1
+ 107 51
spec 1617 51 1618
+ 122 51
= 1 1683
= 1683 1
+ 107 0
s 1686
+ 122 0
s 1688
= 1689 162
add0 107
law 1691
refl 1687
law 1693
subst 1690 1686 107 1692 1694
addS 107 0
law 1696
subst 1685 1687 1536 1695 1697
refl 1681
law 1699
subst 1684 1681 1536 1698 1700
subst 1680 1681 1664 1682 1701
refl 1537
law 1703
subst 1679 1536 1664 1702 1704
subst 1591 1665 1603 1678 1705
subst 1591 1603 1604 1663 1706
subst 1600 162 5 1601 1707
subst 1591 130 17 1599 1708
mp 1538 1589 1709
intro 1710
mp 1588 309 1711
intro 1712
gen 1713
mp 165 1584 1714
intro 1715
dne 1716
mp 1541 309 1717
intro 1718
= 107 1
= 107 108
= 1 1686
+ 17 0
add0 17
law 1724
refl 1723
law 1726
subst 1722 1723 17 1725 1727
subst 1721 0 1 344 1728
subst 1720 25 5 309 1729
mp 37 309 1730
intro 1731
dne 1732
mp 1541 309 1733
intro 1734
mp 161 1719 1735
intro 1736
dne 1737
mp 1541 309 1738
intro 1739
gen 1740
mp 102 309 1741
intro 1742
dne 1743
intro 1744
intro 1745
gen 1746
gen 1747
mp 179 1582 1748
intro 1749
= 162 0
imp 1751 89
= 6 162
imp 1753 89
all 1754
imp 1755 89
imp 1752 1756
imp 167 1757
all 1758
= 0 0
imp 1760 89
= 0 162
imp 1762 89
all 1763
imp 1764 89
imp 1761 1765
ind 167
mp 1760 309 1035
intro 1768
dne 1769
intro 1770
mp 1766 1767 1771
= 162 162
spec 1754 1 309
refl 162
law 1775
mp 1773 1774 1776
intro 1777
intro 1778
intro 1779
gen 1780
mp 1759 1772 1781
mp 168 1750 1782
intro 1783
nz 1
law 1785
+ 5 162
= 1787 1644
+ 1 6
= 1789 1219
= 6 0
imp 1790 1791
+ 1 170
= 1793 13
= 170 5
imp 1794 1795
all 1796
spec 46 162 309
spec 1797 0 1798
spec 1792 5 1799
+ 17 6
= 1801 1
+ 170 5
= 1803 1
= 1 1723
add0 5
law 1806
refl 1644
law 1808
subst 1805 1644 5 1807 1809
subst 1804 5 1644 1810 309
+ 51 13
= 1 1803
+ 51 17
+ 1814 5
= 1815 1
+ 51 18
= 1817 269
= 25 42
spec 15 5 309
spec 1819 1 1820
refl 1672
law 1822
subst 1818 8 13 1821 1823
+ 1814 1
+ 51 25
= 1825 1826
spec 1674 5 1675
spec 1827 1 1828
subst 1816 1672 1812 1824 1829
= 1803 13
= 170 1
spec 1819 51 1820
+ 17 51
= 1 1834
= 1834 1
s 1723
= 1837 162
refl 1645
law 1839
subst 1838 1644 5 1807 1840
addS 5 0
law 1842
subst 1836 1645 6 1841 1843
refl 1640
law 1845
subst 1835 1640 6 1844 1846
subst 1832 1640 1609 1833 1847
refl 7
law 1849
subst 1831 6 1609 1848 1850
subst 1804 1671 1812 1830 1851
subst 1813 7 1812 1852 1850
+ 5 269
+ 17 1609
= 1855 1
+ 17 269
= 1857 1826
+ 107 8
+ 5 108
= 1859 1860
all 1861
spec 34 5 309
spec 1862 51 1863
spec 1858 1 1864
subst 1856 1672 1812 1824 1865
= 1801 25
refl 1787
law 1868
subst 1867 162 269 1658 1869
subst 1802 1854 1812 1866 1870
subst 1802 1812 7 1853 1871
subst 1802 7 1644 1811 1872
mp 1788 1800 1873
mp 1751 1786 1874
mp 89 309 1875
intro 1876
gen 1877
mp 156 309 1878
intro 1879
dne 1880
intro 1881
gen 1882
mp 159 1784 1883
intro 1884
* 523 107
+ 1886 1
= 1887 141
imp 1888 89
all 1889
imp 1890 89
v n6
* 1892 122
+ 1893 1
= 1894 1886
imp 1895 89
all 1896
imp 1897 89
* 122 1
+ 624 1899
+ 1886 1900
= 1901 141
spec 1896 1900 309
* 17 122
+ 1904 64
+ 1893 1905
= 1906 616
+ 523 5
= 1 523
+ 1892 17
= 1 1910
refl 1908
law 1912
subst 1911 1908 122 309 1913
refl 122
law 1915
subst 1909 122 1908 1914 1916
* 1910 5
+ 1904 1918
+ 1893 1919
* 1910 1
= 1920 1921
= 1 1613
refl 108
law 1924
subst 1923 108 17 309 1925
subst 1592 17 108 1926 1598
= 1920 1
* 1 523
* 107 523
+ 624 1930
+ 1929 1931
+ 64 1932
* 1908 108
* 1910 1613
= 1 1935
= 1935 1
+ 5 523
* 1938 1602
+ 17 1892
+ 5 122
* 1940 1941
= 1942 1
+ 64 624
+ 1929 1930
+ 1944 1945
* 5 17
+ 1947 1904
* 5 1892
* 122 1892
+ 1949 1950
+ 1948 1951
= 1952 1
+ 624 1945
+ 64 1954
+ 1904 1951
+ 1947 1956
+ 1947 1
= 1957 1958
+ 1949 1
+ 1904 1960
+ 1904 1
+ 1949 1962
= 1961 1963
+ 1930 8
+ 1930 1
+ 5 1966
= 1965 1967
all 1968
spec 34 624 309
spec 1969 1929 1970
spec 1964 1930 1971
refl 1955
law 1973
subst 1959 1954 1932 1972 1974
+ 1948 1
+ 1947 1962
= 1976 1977
* 17 107
+ 1979 5
+ 1980 1
+ 1979 8
= 1981 1982
all 1983
spec 23 64 309
spec 1984 624 1985
spec 1978 1945 1986
subst 1953 1955 1933 1975 1987
* 5 1602
* 523 1602
+ 1989 1990
* 17 1941
* 1892 1941
+ 1992 1993
= 1994 1
+ 1944 1990
+ 1948 1993
= 1997 1976
= 1993 1
* 523 1
+ 2000 1886
* 1892 5
+ 2002 1893
= 2003 1
+ 1929 1886
+ 1949 1893
= 2006 1960
* 1892 1
* 1 1892
= 2008 2009
spec 66 523 309
spec 2010 107 2011
refl 2005
law 2013
subst 2007 1886 1930 2012 2014
+ 1 1893
= 2003 2016
spec 2010 1 2011
refl 2001
law 2019
subst 2017 2000 1929 2018 2020
subst 2004 2005 1945 2015 2021
* 1892 8
+ 2002 2008
= 2023 2024
v n7
* 2026 8
* 2026 5
* 2026 1
+ 2028 2029
= 2027 2030
all 2031
spec 74 523 309
spec 2032 1 2033
spec 2025 107 2034
subst 1999 2001 1945 2022 2035
refl 1996
law 2037
subst 1998 1990 1945 2036 2038
+ 1 1993
= 1994 2040
= 1992 1
+ 59 624
+ 69 1904
+ 1 1904
= 2044 2045
= 70 606
spec 66 5 309
spec 2047 1 2048
refl 2043
law 2050
subst 2046 59 64 2049 2051
* 107 8
+ 143 358
= 2053 2054
all 2055
spec 74 5 309
spec 2056 1 2057
spec 72 107 2058
subst 2042 2043 1944 2052 2059
refl 1991
law 2061
subst 2041 1989 1944 2060 2062
subst 1995 1996 1946 2039 2063
* 1940 1
+ 70 2008
= 2065 2066
* 130 1
+ 358 59
= 2068 2069
all 2070
spec 80 5 309
spec 2071 523 2072
spec 2067 1602 2073
subst 1943 1991 1946 2064 2074
subst 1943 1946 1933 1988 2075
* 1938 108
* 1940 1613
= 2078 2065
refl 2077
law 2080
subst 2079 108 1602 1619 2081
* 1 1613
= 1935 2083
+ 1892 1
+ 1 1892
= 2085 2086
spec 15 523 309
spec 2087 5 2088
refl 1934
law 2090
subst 2084 1908 1938 2089 2091
subst 1937 2077 1939 2082 2092
subst 1937 1939 1933 2076 2093
subst 1936 1934 1933 2094 2091
+ 1929 624
+ 64 2096
+ 1930 2097
+ 1949 1904
+ 1947 2099
+ 1950 2100
= 2101 1
+ 1930 2096
+ 64 2103
+ 1950 2099
+ 1947 2105
= 2106 1958
= 2105 1
+ 1930 624
+ 1929 2109
+ 1950 1904
+ 1949 2111
= 2112 1960
+ 1950 1
+ 1 1950
= 2114 2115
spec 15 1930 309
spec 2116 624 2117
refl 2110
law 2119
subst 2113 2109 1931 2118 2120
+ 1950 1960
+ 1949 2114
= 2122 2123
* 523 2026
+ 2125 8
+ 2125 1
+ 5 2127
= 2126 2128
all 2129
spec 34 1930 309
spec 2130 1929 2131
spec 2124 624 2132
subst 2108 2110 1932 2121 2133
refl 2104
law 2135
subst 2107 2103 1932 2134 2136
+ 1950 1958
+ 1947 2114
= 2138 2139
spec 2130 64 2131
spec 2140 2096 2141
subst 2102 2104 1933 2137 2142
* 1908 1
+ 624 2144
+ 1930 2145
+ 1950 1919
= 2147 2114
= 1919 1
+ 64 1929
+ 624 2150
+ 1947 1949
+ 1904 2152
= 2153 1
+ 624 1929
+ 64 2155
+ 1904 1949
+ 1947 2157
= 2158 1958
= 1962 2045
spec 15 624 309
spec 2160 1929 2161
refl 2156
law 2163
subst 2159 2155 2096 2162 2164
+ 1904 1958
= 2166 1977
spec 1969 64 1970
spec 2167 1929 2168
subst 2154 2156 2097 2165 2169
= 1919 1962
= 1918 1
* 1938 1
* 1940 5
= 2174 1
+ 59 2000
+ 69 2002
= 2177 1
+ 64 2000
+ 1947 2002
= 2180 1958
refl 2179
law 2182
subst 2181 2000 1929 2018 2183
+ 1 2002
= 2177 2185
refl 2176
law 2187
subst 2186 59 64 2049 2188
subst 2178 2179 2150 2184 2189
spec 2067 1 2073
subst 2175 2176 2150 2190 2191
= 1918 64
refl 2144
law 2194
subst 2193 1908 1938 2089 2195
subst 2172 2173 2150 2192 2196
refl 2145
law 2198
subst 2171 2144 2150 2197 2199
subst 2149 2151 2097 2170 2200
refl 2146
law 2202
subst 2148 2145 2097 2201 2203
+ 1 1919
= 1920 2205
+ 1886 2145
refl 2207
law 2208
subst 2206 1886 1930 2012 2209
subst 1928 2146 2098 2204 2210
subst 1928 2098 1933 2143 2211
subst 1928 1933 1934 2095 2212
subst 1922 108 17 1927 2213
subst 1907 1908 122 1917 2214
mp 1902 1903 2215
intro 2216
mp 1898 309 2217
intro 2218
gen 2219
mp 111 309 2220
intro 2221
dne 2222
mp 1891 309 2223
intro 2224
gen 2225
mp 126 309 2226
intro 2227
dne 2228
intro 2229
intro 2230
gen 2231
gen 2232
gen 2233
gen 2234
mp 153 1885 2235
intro 2236
+ 523 107
+ 2238 1
= 2239 128
imp 2240 89
all 2241
imp 2242 89
+ 1892 122
+ 2244 1
= 2245 2238
imp 2246 89
all 2247
imp 2248 89
+ 2238 8
= 2250 128
spec 2247 8 309
+ 2244 18
= 2253 1602
+ 1910 1
= 2253 2255
= 2253 1
+ 107 523
+ 5 2258
+ 1 2259
+ 1908 108
+ 1910 1613
= 1 2262
= 2262 1
+ 1938 1602
+ 1940 1941
= 2266 1
+ 1 2258
+ 5 2268
spec 1862 1 1863
spec 32 2258 2270
+ 523 1602
+ 5 2272
+ 1892 1941
+ 17 2274
= 2275 25
= 2274 1
+ 1 2238
+ 5 2244
= 2279 8
spec 2087 107 2088
refl 2278
law 2282
subst 2280 2238 2258 2281 2283
+ 1892 8
+ 5 2085
= 2285 2286
+ 2026 8
+ 2026 1
+ 5 2289
= 2288 2290
all 2291
spec 34 523 309
spec 2292 1 2293
spec 2287 107 2294
subst 2277 2278 2268 2284 2295
refl 2273
law 2297
subst 2276 2272 2268 2296 2298
+ 1940 1
+ 17 2085
= 2300 2301
+ 130 1
= 2303 1859
all 2304
spec 23 5 309
spec 2305 523 2306
spec 2302 1602 2307
subst 2267 2273 2269 2299 2308
subst 2267 2269 2260 2271 2309
+ 1938 108
+ 1940 1613
= 2312 2300
refl 2311
law 2314
subst 2313 108 1602 1619 2315
+ 1 1613
= 2262 2317
refl 2261
law 2319
subst 2318 1908 1938 2089 2320
subst 2264 2311 2265 2316 2321
subst 2264 2265 2260 2310 2322
subst 2263 2261 2260 2323 2320
+ 2258 13
+ 122 1892
+ 5 17
+ 2326 2327
= 2328 1
+ 1 1938
+ 107 2330
+ 5 1940
+ 122 2332
= 2333 1
+ 107 1938
+ 1 2335
+ 122 1940
+ 5 2337
= 2338 8
+ 122 25
+ 17 123
= 2340 2341
spec 1630 5 1631
spec 2342 523 2343
refl 2336
law 2345
subst 2339 2335 2259 2344 2346
+ 122 8
+ 5 123
= 2348 2349
spec 1630 1 1631
spec 2350 1938 2351
subst 2334 2336 2260 2347 2352
+ 523 13
+ 107 2354
+ 1892 2327
+ 122 2356
= 2357 123
= 2356 1
+ 1 1908
+ 5 1910
= 2361 8
refl 2360
law 2363
subst 2362 1908 1938 2089 2364
spec 2287 5 2294
subst 2359 2360 2330 2365 2366
refl 2355
law 2368
subst 2358 2354 2330 2367 2369
+ 2326 1
+ 122 2085
= 2371 2372
+ 1908 1
= 2374 1626
all 2375
spec 23 107 309
spec 2376 523 2377
spec 2373 13 2378
subst 2329 2355 2331 2370 2379
subst 2329 2331 2260 2353 2380
+ 2258 8
+ 2326 18
= 2383 2371
refl 2382
law 2385
subst 2384 8 13 1821 2386
+ 1 18
= 2253 2388
refl 2250
law 2390
subst 2389 2238 2258 2281 2391
subst 2257 2382 2325 2387 2392
subst 2257 2325 2260 2381 2393
subst 2257 2260 2261 2324 2394
subst 2256 108 17 1927 2395
subst 2254 1908 122 1917 2396
mp 2251 2252 2397
intro 2398
mp 2249 309 2399
intro 2400
gen 2401
mp 111 309 2402
intro 2403
dne 2404
mp 2243 309 2405
intro 2406
gen 2407
mp 126 309 2408
intro 2409
dne 2410
intro 2411
intro 2412
gen 2413
gen 2414
gen 2415
gen 2416
mp 140 2237 2417
intro 2418
= 1627 107
imp 2420 89
all 2421
imp 2422 89
= 2348 17
spec 2421 8 309
+ 523 18
= 2426 1
= 2426 13
= 1 122
+ 523 17
= 1 2430
refl 1613
law 2432
subst 2431 1613 107 309 2433
refl 107
law 2435
subst 2429 107 1613 2434 2436
+ 1 1941
+ 1613 1
+ 2430 5
= 1 2440
= 2440 1
+ 1941 1
+ 17 523
+ 2444 5
= 2445 1
+ 5 1616
spec 32 122 2270
+ 17 1908
= 2449 25
+ 1 523
= 1627 2451
spec 15 122 309
spec 2452 1 2453
refl 2349
law 2455
subst 2450 123 1616 2454 2456
+ 2444 1
+ 17 1627
= 2458 2459
spec 2305 122 2306
spec 2460 1 2461
subst 2446 2349 2447 2457 2462
subst 2446 2447 2438 2448 2463
= 2440 13
spec 2452 5 2453
refl 2439
law 2467
subst 2465 1613 1941 2466 2468
subst 2442 2443 2438 2464 2469
subst 2441 2439 2438 2470 2468
+ 122 13
+ 523 2327
= 2473 1
+ 5 2430
= 2475 8
refl 2317
law 2477
subst 2476 1613 1941 2466 2478
all 2287
spec 34 122 309
spec 2480 1 2481
spec 1629 5 2482
subst 2474 2317 2438 2479 2483
= 2426 1627
refl 2348
law 2486
subst 2485 8 13 1821 2487
subst 2427 2472 2438 2484 2488
subst 2427 2438 2439 2471 2489
subst 2428 1613 107 2437 2490
subst 2427 108 17 1927 2491
mp 2424 2425 2492
intro 2493
mp 2423 309 2494
intro 2495
gen 2496
mp 111 309 2497
intro 2498
dne 2499
mp 783 309 2500
intro 2501
gen 2502
mp 111 309 2503
intro 2504
dne 2505
intro 2506
intro 2507
gen 2508
gen 2509
gen 2510
mp 121 2419 2511
intro 2512
= 1644 1
spec 101 0 309
= 1723 1
subst 2516 5 1 309 1807
mp 2514 2515 2517
intro 2518
intro 2519
gen 2520
gen 2521
mp 106 2513 2522
intro 2523
spec 95 1 309
spec 3 1 309
mp 3 2525 2526
intro 2527
gen 2528
mp 98 2524 2529
intro 2530
= 1219 1
spec 90 0 309
mp 2532 2533 1648
intro 2534
gen 2535
mp 93 2531 2536
intro 2537
* 69 162
* 5 162
* 17 2540
= 2539 2541
imp 84 2542
all 2543
* 59 0
* 5 1157
= 2545 2546
ind 84
* 69 0
= 2549 1
= 193 70
= 1 200
mul0 1
law 2553
refl 1157
law 2555
subst 2552 1157 0 2554 2556
refl 200
law 2558
subst 2551 0 1157 2557 2559
= 1 193
subst 2561 200 0 1199 2559
subst 1026 200 2546 2560 2562
mul0 59
law 2564
subst 2550 0 2546 2563 2565
mp 2547 2548 2566
* 1011 6
= 2568 1
+ 82 69
* 1011 5
+ 2571 1011
= 2572 1
+ 83 69
* 107 69
+ 2575 1011
= 2576 1
+ 59 5
* 17 2578
+ 69 17
* 107 2580
= 2581 358
* 17 6
= 1 2583
mulS 5 1
law 2585
refl 2540
law 2587
subst 2584 2540 2578 2586 2588
refl 2579
law 2590
subst 2582 2578 2540 2589 2591
= 1 2581
+ 69 1
* 107 2594
+ 2575 358
= 2595 2596
* 122 8
+ 516 1899
= 2598 2599
all 2600
spec 74 17 309
spec 2601 59 2602
spec 2597 5 2603
subst 2593 2579 2574 2604 2591
subst 2577 2579 2541 2592 2605
+ 1 1011
= 2572 2607
refl 2570
law 2609
subst 2608 82 83 309 2610
subst 2573 2574 2541 2606 2611
mulS 69 1
law 2613
subst 2569 2570 2541 2612 2614
intro 2615
gen 2616
mp 2544 2567 2617
gen 2618
gen 2619
mp 87 2538 2620
intro 2621
+ 107 17
* 2623 5
= 2624 1
* 1 18
* 5 2623
= 2627 1
+ 606 64
+ 624 1947
= 2630 1
+ 70 64
+ 143 1947
+ 143 1
= 2633 2634
spec 66 1 309
spec 65 5 2636
refl 2632
law 2638
subst 2635 64 59 2637 2639
+ 1 1947
= 2630 2641
spec 65 17 2636
refl 2629
law 2644
subst 2642 606 70 2643 2645
subst 2631 2632 77 2640 2646
* 5 108
+ 624 59
= 2648 2649
spec 74 1 309
spec 73 17 2651
spec 2650 5 2652
subst 2628 2629 77 2647 2653
* 2623 1
* 1 2623
= 2655 2656
spec 66 18 309
spec 2657 1 2658
subst 2625 2626 77 2654 2659
gen 2660
gen 2661
gen 2662
mp 81 2622 2663
intro 2664
* 17 1787
* 17 162
+ 69 2667
= 2666 2668
imp 72 2669
all 2670
* 5 1219
+ 59 200
= 2672 2673
ind 72
* 17 1644
= 2676 1
= 69 1
+ 59 0
+ 69 0
= 2680 2594
refl 2679
law 2682
subst 2681 0 200 2562 2683
= 1 2680
add0 59
law 2686
subst 2685 2679 59 2687 2683
subst 2678 2679 2673 2684 2688
= 2676 70
refl 2672
law 2691
subst 2690 1219 1 1648 2692
subst 2677 59 2673 2689 2693
mp 2674 2675 2694
* 107 1801
= 2696 1
* 17 9
s 18
* 107 2699
= 2700 1
+ 68 17
* 107 18
+ 2703 107
= 2704 1
+ 71 17
+ 1011 143
+ 2707 107
= 2708 1
+ 70 17
+ 69 2710
+ 143 107
+ 1011 2712
= 2713 1012
* 107 6
= 1 2715
mulS 17 1
law 2717
refl 2667
law 2719
subst 2716 2667 2710 2718 2720
refl 2711
law 2722
subst 2714 2710 2667 2721 2723
+ 2707 1
+ 1011 2634
= 2725 2726
* 122 107
+ 2728 5
+ 2729 1
+ 2728 8
= 2730 2731
all 2732
spec 23 69 309
spec 2733 70 2734
spec 2727 17 2735
subst 2709 2711 2668 2724 2736
= 2704 1602
refl 2702
law 2739
subst 2738 68 71 309 2740
subst 2705 2706 2668 2737 2741
mulS 17 8
law 2743
subst 2701 2702 2668 2742 2744
= 2696 358
addS 5 1
law 2747
refl 2666
law 2749
subst 2746 1787 9 2748 2750
subst 2697 2698 2668 2745 2751
intro 2752
gen 2753
mp 2671 2695 2754
gen 2755
gen 2756
mp 75 2665 2757
intro 2758
* 162 5
= 2540 2760
imp 65 2761
all 2762
= 1157 48
ind 65
= 200 1
= 1 199
refl 48
law 2768
subst 2767 48 0 1128 2769
subst 2766 0 48 2770 2554
mp 2764 2765 2771
= 2583 1
= 2580 1
+ 64 5
* 6 17
= 1 2776
spec 62 1 309
spec 61 5 2778
refl 2760
law 2780
subst 2777 2760 2775 2779 2781
= 2580 42
refl 2578
law 2784
subst 2783 59 64 309 2785
subst 2774 2775 2760 2782 2786
subst 2773 2578 2760 2787 2586
intro 2788
gen 2789
mp 2763 2772 2790
gen 2791
mp 67 2759 2792
intro 2793
* 6 162
+ 2540 162
= 2795 2796
imp 61 2797
all 2798
* 162 0
+ 1157 0
= 2800 2801
ind 61
* 6 0
= 2804 1
+ 200 0
= 1 2806
add0 1157
law 2808
refl 2801
law 2810
subst 2807 2801 1157 2809 2811
subst 1026 1157 2801 2812 2557
mul0 162
law 2814
subst 2805 0 2801 2813 2815
mp 2802 2803 2816
* 170 6
= 2818 1
+ 58 6
* 170 5
+ 2821 170
= 2822 1
+ 60 6
+ 69 5
+ 2825 170
= 2826 1
+ 60 5
s 2828
+ 2825 17
s 2830
= 2831 1
+ 2578 1
s 2833
+ 2580 5
s 2835
= 2836 1
+ 2578 162
+ 2580 6
= 2839 1789
refl 2838
law 2841
subst 2840 2578 2540 2589 2842
= 1 2839
addS 2578 1
law 2845
subst 2844 2838 2834 2846 2842
subst 2837 2838 2796 2843 2847
= 2831 162
+ 2825 1
+ 2594 5
= 2850 2851
+ 1011 5
+ 2853 1
+ 1012 5
= 2854 2855
all 2856
spec 29 59 309
spec 2857 1 2858
spec 2852 5 2859
refl 2829
law 2861
subst 2849 2828 2833 2860 2862
subst 2832 2834 2796 2848 2863
addS 60 5
law 2865
subst 2827 2829 2796 2864 2866
= 2822 1793
refl 2820
law 2869
subst 2868 58 60 309 2870
subst 2823 2824 2796 2867 2871
mulS 6 1
law 2873
subst 2819 2820 2796 2872 2874
intro 2875
gen 2876
mp 2799 2817 2877
gen 2878
mp 63 2794 2879
intro 2880
* 51 162
= 2882 162
imp 56 2883
all 2884
* 51 0
= 2886 0
ind 56
mul0 51
law 2889
mp 2887 2888 2890
* 51 6
= 2892 1
+ 55 51
* 51 5
+ 2895 51
= 2896 1
+ 55 0
s 2898
+ 2895 0
s 2900
= 2901 1
s 55
s 2895
= 2904 162
refl 2903
law 2906
subst 2905 55 1 309 2907
= 2901 162
add0 55
law 2910
refl 2899
law 2912
subst 2909 2898 55 2911 2913
subst 2902 2903 162 2908 2914
addS 55 0
law 2916
subst 2897 2899 162 2915 2917
mulS 51 1
law 2919
subst 2893 2894 162 2918 2920
intro 2921
gen 2922
mp 2885 2891 2923
mp 57 2881 2924
intro 2925
= 937 1
+ 1157 1
+ 200 5
= 2929 1
= 2929 13
refl 2928
law 2932
subst 2931 1157 0 2554 2933
subst 2930 2 1 2526 2934
mulS 1 0
law 2936
subst 2927 2928 1 2935 2937
gen 2938
mp 54 2926 2939
intro 2940
* 0 162
= 2942 0
imp 49 2943
all 2944
= 189 0
ind 49
mp 2946 2947 361
* 0 6
= 2949 1
+ 48 0
+ 199 0
= 2952 1
add0 48
law 2954
subst 2953 48 0 309 2955
mulS 0 1
law 2957
subst 2950 2951 0 2956 2958
intro 2959
gen 2960
mp 2945 2948 2961
mp 50 2941 2962
intro 2963
= 108 25
= 107 17
imp 2965 2966
= 123 8
= 122 5
imp 2968 2969
all 2970
spec 40 17 309
spec 2971 5 2972
spec 2967 1 2973
= 130 1
+ 5 107
= 2976 1
spec 14 5 1638
subst 2977 13 8 2978 309
= 108 1602
spec 15 17 309
spec 2980 1 2981
subst 2975 42 8 2979 2982
mp 36 2974 2983
intro 2984
gen 2985
gen 2986
gen 2987
mp 47 2964 2988
intro 2989
+ 17 162
= 2991 1787
imp 2992 37
imp 38 2993
all 2994
= 1644 1219
imp 2996 99
ind 38
subst 2516 1219 1 1648 309
subst 1564 1644 1 2999 1810
intro 3000
mp 2997 2998 3001
s 25
= 3003 9
inj 25 8
law 3005
s 130
= 3007 1
+ 107 6
= 3009 1
subst 3010 1787 9 2748 309
= 1 3009
addS 17 1
law 3013
refl 2991
law 3015
subst 3012 2991 3003 3014 3016
subst 3008 2991 9 3011 3017
mp 3004 3006 3018
mp 36 309 3019
intro 3020
intro 3021
gen 3022
mp 2995 3002 3023
gen 3024
gen 3025
mp 41 2990 3026
intro 3027
+ 107 18
= 3029 1
+ 2623 5
= 3031 1
+ 2327 1
+ 17 107
+ 3034 1
+ 17 108
= 3035 3036
spec 2305 17 2306
spec 3037 1 3038
= 3031 13
spec 2980 5 2981
refl 19
law 3042
subst 3040 18 2327 3041 3043
subst 3032 3033 31 3039 3044
= 1 3031
+ 2623 1
+ 107 25
= 3047 3048
= 2439 2348
all 3050
spec 23 17 309
spec 3051 5 3052
spec 3049 1 3053
subst 3046 19 20 3054 3043
subst 3030 19 31 3045 3055
gen 3056
gen 3057
gen 3058
mp 35 3028 3059
intro 3060
+ 17 13
+ 130 17
= 1 3063
spec 3051 1 3052
spec 2304 5 3065
refl 26
law 3067
subst 3064 26 3062 3066 3068
= 3029 108
refl 20
law 3071
subst 3070 8 13 1821 3072
subst 3030 3062 26 3069 3073
subst 3032 20 26 3074 3054
gen 3075
gen 3076
gen 3077
mp 30 3061 3078
intro 3079
+ 18 162
+ 17 1787
= 3081 3082
imp 21 3083
all 3084
+ 8 0
+ 5 1219
= 3086 3087
ind 21
+ 18 0
= 3090 1
= 18 25
= 1 1644
refl 1219
law 3094
subst 3093 1219 1 1648 3095
refl 8
law 3097
subst 3092 1 1219 3096 3098
add0 8
law 3100
subst 3091 8 3087 3099 3101
mp 3088 3089 3102
+ 2623 6
= 3104 1
s 19
s 3031
= 3107 1
s 20
s 3029
= 3110 1
+ 17 9
+ 107 2699
= 3113 108
= 1 1801
subst 3115 1787 9 2748 1869
refl 3112
law 3117
subst 3114 9 1787 3116 3118
= 1 3113
addS 17 8
law 3121
subst 3120 3112 3109 3122 3118
subst 3111 3112 3082 3119 3123
= 3107 162
refl 3106
law 3126
subst 3125 19 20 309 3127
subst 3108 3109 3082 3124 3128
addS 18 1
law 3130
subst 3105 3106 3082 3129 3131
intro 3132
gen 3133
mp 3085 3103 3134
gen 3135
gen 3136
mp 24 3080 3137
intro 3138
+ 162 5
= 1787 3140
imp 14 3141
all 3142
= 1219 2
ind 14
+ 0 5
= 1 3146
refl 2
law 3148
subst 3147 2 1 2526 3149
subst 2514 1 2 3150 1648
mp 3144 3145 3151
= 2699 1
s 13
+ 6 17
= 1 3155
spec 11 1 309
spec 10 5 3157
refl 3140
law 3159
subst 3156 3140 3154 3158 3160
= 2699 162
refl 9
law 3163
subst 3162 8 13 309 3164
subst 3153 3154 3140 3161 3165
subst 1802 9 3140 3166 2748
intro 3167
gen 3168
mp 3143 3152 3169
gen 3170
mp 16 3139 3171
intro 3172
+ 6 162
s 1787
= 3174 3175
imp 10 3176
all 3177
+ 162 0
= 3179 1643
ind 10
+ 6 0
= 3182 1
subst 1753 1 1219 3096 1776
add0 162
law 3185
subst 3183 162 1643 3184 3186
mp 3180 3181 3187
+ 170 6
= 3189 1
s 7
s 1803
= 3192 1
s 9
s 2699
= 3195 162
refl 3194
law 3197
subst 3196 9 1787 3116 3198
= 3192 162
refl 3191
law 3201
subst 3200 7 9 309 3202
subst 3193 3194 3175 3199 3203
addS 6 1
law 3205
subst 3190 3191 3175 3204 3206
intro 3207
gen 3208
mp 3178 3188 3209
gen 3210
mp 12 3173 3211
intro 3212
+ 0 162
= 3214 162
imp 3 3215
all 3216
= 348 0
ind 3
mp 3218 3219 350
+ 0 6
= 3221 1
s 2
s 3146
= 3224 162
refl 3223
law 3226
subst 3225 2 1 309 3227
addS 0 1
law 3229
subst 3222 3223 162 3228 3230
intro 3231
gen 3232
mp 3217 3220 3233
mp 4 3213 3234"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 * n1) + (0 * 0)) + ((((n0 * n2) + (0 * 0)) * n2) + (((0 * n2) + (n0 * 0)) * 0))) + 0) = ((((0 * n1) + (n1 * 0)) + ((((0 * n2) + (n0 * 0)) * n2) + (((n0 * n2) + (0 * 0)) * 0))) + ((n1 * n1) + (n0 * (n2 * n2)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 * n1) + (0 * 0)) + ((((n0 * 0) + (0 * n2)) * 0) + (((0 * 0) + (n0 * n2)) * n2))) + 0) = ((((0 * n1) + (n1 * 0)) + ((((0 * 0) + (n0 * n2)) * 0) + (((n0 * 0) + (0 * n2)) * n2))) + ((n1 * n1) + (n0 * (n2 * n2)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((0 * 0) + (n1 * n1)) + ((((n0 * n2) + (0 * 0)) * n2) + (((0 * n2) + (n0 * 0)) * 0))) + 0) = ((((n1 * 0) + (0 * n1)) + ((((0 * n2) + (n0 * 0)) * n2) + (((n0 * n2) + (0 * 0)) * 0))) + ((n1 * n1) + (n0 * (n2 * n2)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((0 * 0) + (n1 * n1)) + ((((n0 * 0) + (0 * n2)) * 0) + (((0 * 0) + (n0 * n2)) * n2))) + 0) = ((((n1 * 0) + (0 * n1)) + ((((0 * 0) + (n0 * n2)) * 0) + (((n0 * 0) + (0 * n2)) * n2))) + ((n1 * n1) + (n0 * (n2 * n2)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((0 + n3) = ((n1 * n1) + (n0 * (n2 * n2)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((n1 * n1) + (n0 * (n2 * n2))) = 0) → (n1 = 0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((n1 * n1) + (n0 * (n2 * n2))) = 0) → (n2 = 0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n1 = 0) → ((n2 = 0) → (((n1 * n1) + (n0 * (n2 * n2))) = 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 * n1) + (0 * 0)) + ((((n0 * n2) + (0 * 0)) * n2) + (((0 * n2) + (n0 * 0)) * 0))) + 0) = ((((0 * n1) + (n1 * 0)) + ((((0 * n2) + (n0 * 0)) * n2) + (((n0 * n2) + (0 * 0)) * 0))) + ((n1 * n1) + (n0 * (n2 * n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 * n1) + (0 * 0)) + ((((n0 * 0) + (0 * n2)) * 0) + (((0 * 0) + (n0 * n2)) * n2))) + 0) = ((((0 * n1) + (n1 * 0)) + ((((0 * 0) + (n0 * n2)) * 0) + (((n0 * 0) + (0 * n2)) * n2))) + ((n1 * n1) + (n0 * (n2 * n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((0 * 0) + (n1 * n1)) + ((((n0 * n2) + (0 * 0)) * n2) + (((0 * n2) + (n0 * 0)) * 0))) + 0) = ((((n1 * 0) + (0 * n1)) + ((((0 * n2) + (n0 * 0)) * n2) + (((n0 * n2) + (0 * 0)) * 0))) + ((n1 * n1) + (n0 * (n2 * n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((0 * 0) + (n1 * n1)) + ((((n0 * 0) + (0 * n2)) * 0) + (((0 * 0) + (n0 * n2)) * n2))) + 0) = ((((n1 * 0) + (0 * n1)) + ((((0 * 0) + (n0 * n2)) * 0) + (((n0 * 0) + (0 * n2)) * n2))) + ((n1 * n1) + (n0 * (n2 * n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, ((0 + n3) = ((n1 * n1) + (n0 * (n2 * n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((((n1 * n1) + (n0 * (n2 * n2))) = 0) → (n1 = 0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((((n1 * n1) + (n0 * (n2 * n2))) = 0) → (n2 = 0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n1 = 0) → ((n2 = 0) → (((n1 * n1) + (n0 * (n2 * n2))) = 0))))))))))))) :=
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
