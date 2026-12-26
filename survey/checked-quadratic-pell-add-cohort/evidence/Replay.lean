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
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n4
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
+ 1 3
v n1
* 1 24
s 25
= 23 26
imp 27 9
all 28
imp 29 9
v n2
* 3 26
+ 32 0
= 31 33
imp 34 9
all 35
imp 36 9
imp 37 9
imp 30 38
imp 39 9
s 5
+ 41 3
v n10
= 42 43
imp 44 9
all 45
imp 46 9
s 31
+ 48 3
v n6
* 41 50
s 51
= 49 52
imp 53 9
all 54
imp 55 9
v n7
* 3 52
+ 58 31
= 57 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 56 64
imp 65 9
s 24
+ 67 3
* 41 13
s 69
= 68 70
imp 71 9
all 72
imp 73 9
v n5
* 3 70
+ 76 24
= 75 77
imp 78 9
all 79
imp 80 9
imp 81 9
imp 74 82
imp 83 9
v n12
* 31 85
v n11
* 87 24
+ 86 88
s 89
+ 90 3
s 41
* 92 50
s 93
= 91 94
imp 95 9
all 96
imp 97 9
* 3 94
+ 99 89
= 57 100
imp 101 9
all 102
imp 103 9
imp 104 9
imp 98 105
imp 106 9
* 24 85
+ 31 108
s 109
+ 110 3
* 92 13
s 112
= 111 113
imp 114 9
all 115
imp 116 9
* 3 113
+ 118 109
= 75 119
imp 120 9
all 121
imp 122 9
imp 123 9
imp 117 124
imp 125 9
imp 126 9
imp 107 127
imp 128 9
imp 84 129
imp 66 130
imp 47 131
all 132
all 133
all 134
s 50
+ 136 3
s 57
* 138 5
s 139
= 137 140
imp 141 9
all 142
imp 143 9
* 3 140
+ 145 50
= 13 146
imp 147 9
all 148
imp 149 9
imp 150 9
imp 144 151
imp 152 9
s 75
+ 154 3
* 138 24
s 156
= 155 157
imp 158 9
all 159
imp 160 9
* 3 157
+ 162 75
= 31 163
imp 164 9
all 165
imp 166 9
imp 167 9
imp 161 168
imp 169 9
imp 170 9
imp 153 171
imp 172 9
imp 173 9
imp 135 174
imp 175 9
imp 176 9
imp 40 177
imp 178 9
imp 179 9
imp 22 180
imp 181 9
imp 182 9
all 183
imp 184 9
imp 185 9
all 186
imp 187 9
imp 188 9
all 189
imp 190 9
imp 191 9
all 192
imp 193 9
imp 194 9
all 195
imp 196 9
imp 197 9
all 198
imp 199 9
all 200
all 201
all 202
= 42 85
imp 204 9
all 205
imp 206 9
v n17
* 31 208
v n16
* 210 24
+ 209 211
s 212
+ 213 3
= 214 94
imp 215 9
all 216
imp 217 9
+ 99 212
= 57 219
imp 220 9
all 221
imp 222 9
imp 223 9
imp 218 224
imp 225 9
* 24 208
+ 31 227
s 228
+ 229 3
= 230 113
imp 231 9
all 232
imp 233 9
+ 118 228
= 75 235
imp 236 9
all 237
imp 238 9
imp 239 9
imp 234 240
imp 241 9
imp 242 9
imp 226 243
imp 244 9
imp 84 245
imp 66 246
imp 207 247
all 248
all 249
all 250
v n8
s 252
+ 253 3
v n9
s 255
* 256 5
s 257
= 254 258
imp 259 9
all 260
imp 261 9
* 3 258
+ 263 252
= 13 264
imp 265 9
all 266
imp 267 9
imp 268 9
imp 262 269
imp 270 9
+ 138 3
* 256 24
s 273
= 272 274
imp 275 9
all 276
imp 277 9
* 3 274
+ 279 57
= 31 280
imp 281 9
all 282
imp 283 9
imp 284 9
imp 278 285
imp 286 9
imp 287 9
imp 271 288
imp 289 9
imp 290 9
imp 251 291
imp 292 9
imp 293 9
imp 40 294
imp 295 9
imp 296 9
imp 22 297
imp 298 9
imp 299 9
all 300
imp 301 9
imp 302 9
all 303
imp 304 9
imp 305 9
all 306
imp 307 9
imp 308 9
all 309
imp 310 9
v n15
+ 312 85
= 42 313
imp 314 9
all 315
imp 316 9
imp 317 247
all 318
all 319
all 320
+ 85 255
s 322
* 323 5
s 324
= 137 325
imp 326 9
all 327
imp 328 9
* 3 325
+ 330 50
= 13 331
imp 332 9
all 333
imp 334 9
imp 335 9
imp 329 336
imp 337 9
* 323 24
s 339
= 155 340
imp 341 9
all 342
imp 343 9
* 3 340
+ 345 75
= 31 346
imp 347 9
all 348
imp 349 9
imp 350 9
imp 344 351
imp 352 9
imp 353 9
imp 338 354
imp 355 9
imp 356 9
imp 321 357
imp 358 9
imp 359 9
imp 40 360
imp 361 9
imp 362 9
imp 22 363
imp 364 9
imp 365 9
all 366
imp 367 9
imp 368 9
all 369
imp 370 9
imp 371 9
all 372
imp 373 9
imp 374 9
all 375
imp 376 9
* 50 5
* 252 75
* 379 31
+ 378 380
= 24 381
* 50 31
* 75 5
+ 383 384
= 3 385
imp 386 9
imp 382 387
imp 388 9
imp 377 389
imp 311 390
all 391
all 392
all 393
all 394
all 395
imp 194 396
all 397
all 398
all 399
all 400
all 401
imp 402 9
imp 203 403
imp 404 9"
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
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
s 51
+ 216 1
* 51 112
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 127 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
+ 51 1
* 51 5
s 234
= 233 235
imp 236 89
all 237
imp 238 89
* 1 235
+ 240 0
= 17 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 239 246
imp 247 89
s 112
+ 249 1
= 250 0
imp 251 89
all 252
imp 253 89
v n6
* 249 255
s 256
= 169 257
imp 258 89
all 259
imp 260 89
v n7
* 1 257
+ 263 17
= 262 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 261 269
imp 270 89
* 249 127
s 272
= 7 273
imp 274 89
all 275
imp 276 89
v n5
* 1 273
+ 279 5
= 278 280
imp 281 89
all 282
imp 283 89
imp 284 89
imp 277 285
imp 286 89
v n9
* 17 288
v n8
* 290 5
+ 289 291
s 292
+ 293 1
s 249
* 295 255
s 296
= 294 297
imp 298 89
all 299
imp 300 89
* 1 297
+ 302 292
= 262 303
imp 304 89
all 305
imp 306 89
imp 307 89
imp 301 308
imp 309 89
* 5 288
+ 17 311
s 312
+ 313 1
* 295 127
s 315
= 314 316
imp 317 89
all 318
imp 319 89
* 1 316
+ 321 312
= 278 322
imp 323 89
all 324
imp 325 89
imp 326 89
imp 320 327
imp 328 89
imp 329 89
imp 310 330
imp 331 89
imp 287 332
imp 271 333
imp 254 334
all 335
all 336
all 337
imp 248 89
imp 232 339
imp 340 89
imp 341 89
imp 338 342
imp 343 89
imp 344 89
imp 248 345
imp 346 89
imp 347 89
imp 232 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 353 89
all 354
imp 355 89
imp 356 89
all 357
imp 358 89
imp 359 89
all 360
imp 361 89
all 362
all 363
= 233 6
imp 365 89
all 366
imp 367 89
all 368
= 233 17
imp 370 89
all 371
imp 372 89
= 233 5
imp 374 89
all 375
imp 376 89
= 233 69
imp 378 89
all 379
imp 380 89
imp 377 381
imp 373 382
all 383
all 384
* 112 1
= 386 17
imp 387 89
all 388
imp 389 89
= 386 69
imp 391 89
all 392
imp 393 89
imp 390 394
all 395
all 396
all 397
imp 173 108
all 399
all 400
= 25 69
imp 402 89
all 403
imp 404 89
imp 377 405
all 406
all 407
= 8 112
imp 409 89
all 410
imp 411 89
= 59 17
imp 413 89
all 414
imp 415 89
imp 412 416
imp 377 417
all 418
imp 121 89
imp 419 420
imp 421 89
imp 422 89
imp 377 423
imp 424 89
imp 425 89
all 426
imp 427 89
all 428
all 429
= 7 249
imp 431 89
all 432
imp 433 89
* 249 1
+ 435 5
= 436 17
imp 437 89
all 438
imp 439 89
imp 440 89
imp 434 441
imp 442 89
imp 443 89
all 444
imp 445 89
all 446
all 447
* 168 112
s 449
= 7 450
imp 451 89
all 452
imp 453 89
* 450 1
+ 455 5
= 456 127
imp 457 89
all 458
imp 459 89
imp 460 89
imp 454 461
imp 462 89
* 1 450
+ 464 5
= 127 465
imp 466 89
all 467
imp 468 89
imp 469 89
imp 454 470
imp 471 89
imp 463 472
all 473
all 474
all 475
all 476
imp 472 89
all 478
imp 479 89
all 480
all 481
all 482
imp 377 197
all 484
* 5 5
* 5 486
s 487
= 58 488
imp 489 89
all 490
imp 491 89
imp 377 492
all 493
* 112 17
* 495 59
* 148 70
= 496 497
all 498
all 499
all 500
all 501
= 233 127
imp 503 89
all 504
imp 505 89
= 8 127
imp 507 89
all 508
imp 509 89
= 59 278
imp 511 89
all 512
imp 513 89
imp 510 514
imp 377 515
all 516
= 25 112
imp 518 89
all 519
imp 520 89
= 7 17
imp 522 89
all 523
imp 524 89
* 168 278
s 526
* 527 5
* 249 278
s 529
* 530 1
s 531
= 528 532
imp 533 89
all 534
imp 535 89
imp 536 89
all 537
imp 538 89
imp 525 539
imp 521 540
imp 517 541
imp 506 542
all 543
all 544
all 545
all 546
s 70
* 5 548
+ 549 1
* 17 550
s 551
s 69
* 553 548
= 552 554
all 555
all 556
all 557
= 59 112
imp 559 89
all 560
imp 561 89
imp 204 562
imp 377 563
all 564
= 7 112
imp 566 89
all 567
imp 568 89
* 6 127
s 570
* 571 1
* 273 17
s 573
= 572 574
imp 575 89
all 576
imp 577 89
imp 569 578
all 579
imp 580 89
all 581
imp 582 89
imp 565 583
imp 373 584
all 585
all 586
s 435
+ 495 5
* 588 589
+ 17 590
* 1 589
+ 592 17
* 593 249
+ 594 5
= 591 595
all 596
all 597
all 598
all 599
= 169 273
imp 601 89
all 602
imp 603 89
+ 279 17
= 278 605
imp 606 89
all 607
imp 608 89
imp 609 89
imp 604 610
imp 611 89
* 273 1
= 613 5
imp 614 89
all 615
imp 616 89
+ 278 5
= 618 605
imp 619 89
all 620
imp 621 89
imp 622 89
imp 604 623
imp 624 89
imp 617 625
imp 612 626
all 627
all 628
all 629
all 630
all 631
= 233 112
imp 633 89
all 634
imp 635 89
= 59 127
imp 637 89
all 638
imp 639 89
imp 412 640
imp 377 641
all 642
= 5 605
imp 644 89
all 645
imp 646 89
imp 647 89
imp 604 648
imp 649 89
= 169 278
imp 651 89
all 652
imp 653 89
* 168 255
s 655
= 7 656
imp 657 89
all 658
imp 659 89
* 1 656
+ 661 5
= 262 662
imp 663 89
all 664
imp 665 89
imp 666 89
imp 660 667
imp 668 89
= 112 662
imp 670 89
all 671
imp 672 89
imp 673 89
imp 660 674
imp 675 89
imp 669 676
imp 654 677
all 678
all 679
imp 680 89
imp 650 681
imp 682 89
imp 683 89
all 684
imp 685 89
imp 412 686
imp 643 687
imp 636 688
all 689
all 690
all 691
all 692
imp 472 510
all 694
all 695
all 696
all 697
imp 200 525
all 699
all 700
s 127
+ 702 1
s 278
= 703 704
imp 705 89
all 706
imp 707 89
* 702 5
+ 709 112
= 710 278
* 702 1
+ 712 17
= 713 278
imp 714 204
imp 711 715
imp 708 716
all 717
all 718
all 719
all 720
all 721
all 722
= 169 249
imp 724 89
all 725
imp 726 89
+ 435 17
= 728 127
imp 729 89
all 730
imp 731 89
imp 732 89
imp 727 733
imp 734 89
= 436 127
imp 736 89
all 737
imp 738 89
imp 739 89
imp 434 740
imp 741 89
imp 742 104
imp 735 743
all 744
all 745
all 746
all 747
imp 472 463
all 749
all 750
all 751
all 752
imp 287 104
imp 612 754
all 755
all 756
all 757
all 758
all 759
= 128 5
imp 761 89
all 762
imp 763 89
* 168 127
s 765
= 7 766
imp 767 89
all 768
imp 769 89
* 1 766
+ 771 5
= 112 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 770 777
imp 778 89
imp 669 779
imp 654 780
all 781
all 782
imp 783 89
all 784
imp 785 89
imp 764 786
imp 419 787
imp 377 788
all 789
all 790
all 791
all 792
s 709
= 250 794
imp 795 89
all 796
imp 797 89
* 1 794
+ 799 112
= 17 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 798 805
imp 806 89
= 169 255
imp 808 89
all 809
imp 810 89
* 168 262
s 812
= 7 813
imp 814 89
all 815
imp 816 89
* 1 813
+ 818 5
= 290 819
imp 820 89
all 821
imp 822 89
imp 823 89
imp 817 824
imp 825 89
imp 826 472
imp 811 827
all 828
all 829
imp 830 89
imp 807 831
imp 832 89
imp 833 89
all 834
imp 835 89
imp 836 89
all 837
imp 838 89
all 839
all 840
all 841
all 842
* 168 290
s 844
= 7 845
imp 846 89
all 847
imp 848 89
* 1 845
+ 850 5
= 288 851
imp 852 89
all 853
imp 854 89
imp 855 89
imp 849 856
imp 857 89
imp 858 669
imp 654 859
all 860
all 861
= 169 112
imp 863 89
all 864
imp 865 89
= 278 772
imp 867 89
all 868
imp 869 89
imp 870 89
imp 770 871
imp 872 89
imp 873 669
imp 866 874
imp 862 875
all 876
all 877
all 878
all 879
all 880
all 881
all 882
v n10
= 250 884
imp 885 89
all 886
imp 887 89
v n12
* 17 889
v n11
* 891 5
+ 890 892
s 893
+ 894 1
= 895 297
imp 896 89
all 897
imp 898 89
+ 302 893
= 262 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 899 905
imp 906 89
* 5 889
+ 17 908
s 909
+ 910 1
= 911 316
imp 912 89
all 913
imp 914 89
+ 321 909
= 278 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 923 89
imp 907 924
imp 925 89
imp 287 926
imp 271 927
imp 888 928
all 929
all 930
all 931
s 255
+ 933 1
s 262
* 935 112
s 936
= 934 937
imp 938 89
all 939
imp 940 89
* 1 937
+ 942 255
= 127 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 941 948
imp 949 89
+ 704 1
* 935 5
s 952
= 951 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 278
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 950 967
imp 968 89
imp 969 89
imp 932 970
imp 971 89
imp 972 89
imp 248 973
imp 974 89
imp 975 89
imp 232 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
s 884
= 250 991
imp 992 89
all 993
imp 994 89
imp 995 928
all 996
all 997
all 998
* 255 288
* 290 278
+ 1000 1001
s 1002
+ 1003 1
s 935
* 1005 112
s 1006
= 1004 1007
imp 1008 89
all 1009
imp 1010 89
* 1 1007
+ 1012 1002
= 127 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1011 1018
imp 1019 89
* 278 288
+ 255 1021
s 1022
+ 1023 1
* 1005 5
s 1025
= 1024 1026
imp 1027 89
all 1028
imp 1029 89
* 1 1026
+ 1031 1022
= 17 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 1030 1037
imp 1038 89
imp 1039 89
imp 1020 1040
imp 1041 89
imp 1042 89
imp 999 1043
imp 1044 89
imp 1045 89
imp 248 1046
imp 1047 89
imp 1048 89
imp 232 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 990 1063
all 1064
all 1065
all 1066
all 1067
all 1068
imp 990 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
all 1075
all 1076
all 1077
* 17 891
* 884 5
+ 1079 1080
s 1081
+ 1082 1
= 1083 297
imp 1084 89
all 1085
imp 1086 89
+ 302 1081
= 262 1088
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
imp 1087 1093
imp 1094 89
* 5 891
+ 17 1096
s 1097
+ 1098 1
= 1099 316
imp 1100 89
all 1101
imp 1102 89
+ 321 1097
= 278 1104
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
imp 1103 1109
imp 1110 89
imp 1111 89
imp 1095 1112
imp 1113 89
imp 287 1114
imp 271 1115
imp 254 1116
all 1117
all 1118
all 1119
= 934 219
imp 1121 89
all 1122
imp 1123 89
+ 224 255
= 127 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
= 951 235
imp 1133 89
all 1134
imp 1135 89
+ 240 278
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1136 1142
imp 1143 89
imp 1144 89
imp 1132 1145
imp 1146 89
imp 1147 89
imp 1120 1148
imp 1149 89
imp 1150 89
imp 248 1151
imp 1152 89
imp 1153 89
imp 232 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
= 5 51
imp 1169 192
imp 1170 89
imp 1168 1171
all 1172
all 1173
all 1174
all 1175
= 934 1007
imp 1177 89
all 1178
imp 1179 89
+ 1012 255
= 127 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1180 1186
imp 1187 89
= 951 1026
imp 1189 89
all 1190
imp 1191 89
+ 1031 278
= 17 1193
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
imp 1192 1198
imp 1199 89
imp 1200 89
imp 1188 1201
imp 1202 89
imp 1203 89
imp 999 1204
imp 1205 89
imp 1206 89
imp 248 1207
imp 1208 89
imp 1209 89
imp 232 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
= 250 889
imp 1225 89
all 1226
imp 1227 89
v n14
* 17 1229
v n13
* 1231 5
+ 1230 1232
s 1233
+ 1234 1
= 1235 297
imp 1236 89
all 1237
imp 1238 89
+ 302 1233
= 262 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 1239 1245
imp 1246 89
* 5 1229
+ 17 1248
s 1249
+ 1250 1
= 1251 316
imp 1252 89
all 1253
imp 1254 89
+ 321 1249
= 278 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1255 1261
imp 1262 89
imp 1263 89
imp 1247 1264
imp 1265 89
imp 287 1266
imp 271 1267
imp 1228 1268
all 1269
all 1270
all 1271
s 288
* 1273 112
s 1274
= 934 1275
imp 1276 89
all 1277
imp 1278 89
* 1 1275
+ 1280 255
= 127 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1279 1286
imp 1287 89
* 1273 5
s 1289
= 951 1290
imp 1291 89
all 1292
imp 1293 89
* 1 1290
+ 1295 278
= 17 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1294 1301
imp 1302 89
imp 1303 89
imp 1288 1304
imp 1305 89
imp 1306 89
imp 1272 1307
imp 1308 89
imp 1309 89
imp 248 1310
imp 1311 89
imp 1312 89
imp 232 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
* 5 255
* 278 1
+ 1328 1329
= 112 1330
* 1 255
+ 5 1332
= 17 1333
imp 1334 89
imp 1331 1335
imp 1336 89
imp 1337 89
imp 1327 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1224 1346
all 1347
all 1348
all 1349
all 1350
all 1351
s 290
+ 1353 1
= 1354 1275
imp 1355 89
all 1356
imp 1357 89
+ 1280 290
= 127 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
+ 935 1
= 1367 1290
imp 1368 89
all 1369
imp 1370 89
+ 1295 262
= 17 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1371 1377
imp 1378 89
imp 1379 89
imp 1366 1380
imp 1381 89
imp 1382 89
imp 1272 1383
imp 1384 89
imp 1385 89
imp 248 1386
imp 1387 89
imp 1388 89
imp 232 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
= 112 5
= 17 1
imp 1405 89
imp 1404 1406
imp 1407 89
imp 1327 1408
imp 1403 1409
all 1410
all 1411
all 1412
all 1413
all 1414
all 1415
all 1416
v n17
* 17 1418
v n16
* 1420 5
+ 1419 1421
s 1422
+ 1423 1
= 1424 297
imp 1425 89
all 1426
imp 1427 89
+ 302 1422
= 262 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
imp 1428 1434
imp 1435 89
* 5 1418
+ 17 1437
s 1438
+ 1439 1
= 1440 316
imp 1441 89
all 1442
imp 1443 89
+ 321 1438
= 278 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 1444 1450
imp 1451 89
imp 1452 89
imp 1436 1453
imp 1454 89
imp 287 1455
imp 271 1456
imp 1228 1457
all 1458
all 1459
all 1460
imp 1461 1383
imp 1462 89
imp 1463 89
imp 248 1464
imp 1465 89
imp 1466 89
imp 232 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
v n15
+ 1482 889
= 250 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 1457
all 1488
all 1489
all 1490
+ 889 288
s 1492
* 1493 112
s 1494
= 934 1495
imp 1496 89
all 1497
imp 1498 89
* 1 1495
+ 1500 255
= 127 1501
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1499 1506
imp 1507 89
* 1493 5
s 1509
= 951 1510
imp 1511 89
all 1512
imp 1513 89
* 1 1510
+ 1515 278
= 17 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
imp 1514 1521
imp 1522 89
imp 1523 89
imp 1508 1524
imp 1525 89
imp 1526 89
imp 1491 1527
imp 1528 89
imp 1529 89
imp 248 1530
imp 1531 89
imp 1532 89
imp 232 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
* 255 112
* 1001 17
+ 1548 1549
= 5 1550
* 255 17
* 278 112
+ 1552 1553
= 1 1554
imp 1555 89
imp 1551 1556
imp 1557 89
imp 1547 1558
imp 1481 1559
all 1560
all 1561
all 1562
all 1563
all 1564
imp 990 1565
all 1566
all 1567
all 1568
all 1569
all 1570
hyp
mp 1078 1572 1572
mp 1571 1573 1572
intro 1574
intro 1575
s 889
= 250 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 1457
all 1582
all 1583
all 1584
s 1273
* 1586 112
s 1587
= 1354 1588
imp 1589 89
all 1590
imp 1591 89
* 1 1588
+ 1593 290
= 127 1594
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 1592 1599
imp 1600 89
* 1586 5
s 1602
= 1367 1603
imp 1604 89
all 1605
imp 1606 89
* 1 1603
+ 1608 262
= 17 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
imp 1607 1614
imp 1615 89
imp 1616 89
imp 1601 1617
imp 1618 89
imp 1619 89
imp 1585 1620
imp 1621 89
imp 1622 89
imp 248 1623
imp 1624 89
imp 1625 89
imp 232 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
+ 1482 1577
= 250 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 1457
all 1646
all 1647
all 1648
+ 889 1273
s 1650
* 1651 112
s 1652
= 934 1653
imp 1654 89
all 1655
imp 1656 89
* 1 1653
+ 1658 255
= 127 1659
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
imp 1657 1664
imp 1665 89
* 1651 5
s 1667
= 951 1668
imp 1669 89
all 1670
imp 1671 89
* 1 1668
+ 1673 278
= 17 1674
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
imp 1672 1679
imp 1680 89
imp 1681 89
imp 1666 1682
imp 1683 89
imp 1684 89
imp 1649 1685
imp 1686 89
imp 1687 89
imp 248 1688
imp 1689 89
imp 1690 89
imp 232 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 1558
imp 1640 1706
all 1707
all 1708
all 1709
all 1710
imp 1564 1711
all 1712
* 17 1420
* 1482 5
+ 1714 1715
s 1716
+ 1717 1
= 1718 297
imp 1719 89
all 1720
imp 1721 89
+ 302 1716
= 262 1723
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 1722 1728
imp 1729 89
* 5 1420
+ 17 1731
s 1732
+ 1733 1
= 1734 316
imp 1735 89
all 1736
imp 1737 89
+ 321 1732
= 278 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1738 1744
imp 1745 89
imp 1746 89
imp 1730 1747
imp 1748 89
imp 287 1749
imp 271 1750
imp 254 1751
all 1752
all 1753
all 1754
= 1354 219
imp 1756 89
all 1757
imp 1758 89
+ 224 290
= 127 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 1759 1765
imp 1766 89
= 1367 235
imp 1768 89
all 1769
imp 1770 89
+ 240 262
= 17 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1771 1777
imp 1778 89
imp 1779 89
imp 1767 1780
imp 1781 89
imp 1782 89
imp 1755 1783
imp 1784 89
imp 1785 89
imp 248 1786
imp 1787 89
imp 1788 89
imp 232 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
+ 1229 0
= 250 1804
imp 1805 89
all 1806
imp 1807 89
imp 1808 1751
all 1809
all 1810
all 1811
+ 891 0
s 1813
* 1814 112
s 1815
= 934 1816
imp 1817 89
all 1818
imp 1819 89
* 1 1816
+ 1821 255
= 127 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 1820 1827
imp 1828 89
* 1814 5
s 1830
= 951 1831
imp 1832 89
all 1833
imp 1834 89
* 1 1831
+ 1836 278
= 17 1837
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 1835 1842
imp 1843 89
imp 1844 89
imp 1829 1845
imp 1846 89
imp 1847 89
imp 1812 1848
imp 1849 89
imp 1850 89
imp 248 1851
imp 1852 89
imp 1853 89
imp 232 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
* 262 127
* 1869 17
+ 1553 1870
= 5 1871
* 278 17
* 127 112
+ 1873 1874
= 1 1875
imp 1876 89
imp 1872 1877
imp 1878 89
imp 1868 1879
imp 1803 1880
all 1881
all 1882
all 1883
all 1884
ind 1564
* 255 1
* 1001 112
+ 1887 1888
= 17 1889
= 1 127
= 112 51
= 17 0
imp 1893 89
imp 1892 1894
imp 254 1457
all 1896
all 1897
all 1898
+ 1273 1
= 1900 219
imp 1901 89
all 1902
imp 1903 89
+ 224 288
= 127 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1904 1910
imp 1911 89
imp 1912 1145
imp 1913 89
imp 1914 89
imp 1899 1915
imp 1916 89
imp 1917 89
imp 248 1918
imp 1919 89
imp 1920 89
imp 232 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
= 127 51
imp 1936 192
imp 1937 89
imp 1935 1938
v n18
* 17 1940
* 1418 5
+ 1941 1942
s 1943
+ 1944 1
= 1945 297
imp 1946 89
all 1947
imp 1948 89
+ 302 1943
= 262 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1949 1955
imp 1956 89
* 5 1940
+ 17 1958
s 1959
+ 1960 1
= 1961 316
imp 1962 89
all 1963
imp 1964 89
+ 321 1959
= 278 1966
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 1965 1971
imp 1972 89
imp 1973 89
imp 1957 1974
imp 1975 89
imp 287 1976
imp 271 1977
imp 254 1978
all 1979
all 1980
all 1981
imp 1982 1148
imp 1983 89
imp 1984 89
imp 248 1985
imp 1986 89
imp 1987 89
imp 232 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 1171
all 2003
v n19
* 17 2005
+ 2006 1080
s 2007
+ 2008 1
= 2009 297
imp 2010 89
all 2011
imp 2012 89
+ 302 2007
= 262 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2013 2019
imp 2020 89
* 5 2005
+ 17 2022
s 2023
+ 2024 1
= 2025 316
imp 2026 89
all 2027
imp 2028 89
+ 321 2023
= 278 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2029 2035
imp 2036 89
imp 2037 89
imp 2021 2038
imp 2039 89
imp 287 2040
imp 271 2041
imp 254 2042
all 2043
all 2044
all 2045
imp 2046 1148
imp 2047 89
imp 2048 89
imp 248 2049
imp 2050 89
imp 2051 89
imp 232 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 1171
all 2067
all 2068
spec 1175 290 1572
spec 2069 262 2070
spec 2004 112 2071
spec 1939 17 2072
mp 1803 2073 1572
mp 1892 1572 1572
intro 2075
intro 2076
mp 1895 2074 2077
intro 2078
dne 2079
refl 112
law 2081
subst 1891 112 51 2080 2082
* 255 51
* 1001 1
+ 2084 2085
= 17 2086
= 1 112
mp 1893 1572 1572
intro 2089
intro 2090
mp 1895 2074 2091
intro 2092
dne 2093
refl 17
law 2095
subst 2088 17 0 2094 2096
* 278 51
* 1869 0
+ 2098 2099
* 1001 0
+ 2084 2101
= 1 2102
= 2102 1
+ 278 0
add0 278
law 2106
+ 278 2099
+ 255 2101
+ 255 1
= 2109 2110
= 2101 1
* 127 262
* 2113 0
mul0 2113
law 2115
* 1 0
= 2101 2117
* 290 1
* 1 290
= 2119 2120
spec 66 262 1572
spec 2121 127 2122
refl 2099
law 2124
subst 2118 1869 2113 2123 2125
subst 2112 2114 0 2116 2126
refl 2108
law 2128
subst 2111 2099 0 2127 2129
+ 1 2101
= 2102 2131
spec 53 278 1572
refl 2100
law 2134
subst 2132 2098 278 2133 2135
subst 2104 2108 2105 2130 2136
subst 2104 2105 278 2107 2137
subst 2103 2100 278 2138 2135
= 5 278
imp 1891 89
imp 2140 2141
= 250 1229
imp 2143 89
all 2144
imp 2145 89
imp 2146 1751
all 2147
all 2148
all 2149
+ 991 1
s 891
* 2152 112
s 2153
= 2151 2154
imp 2155 89
all 2156
imp 2157 89
* 1 2154
+ 2159 884
= 127 2160
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
imp 2158 2165
imp 2166 89
* 2152 5
s 2168
= 1900 2169
imp 2170 89
all 2171
imp 2172 89
* 1 2169
+ 2174 288
= 17 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 2173 2180
imp 2181 89
imp 2182 89
imp 2167 2183
imp 2184 89
imp 2185 89
imp 2150 2186
imp 2187 89
imp 2188 89
imp 248 2189
imp 2190 89
imp 2191 89
imp 232 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
= 934 2154
imp 2207 89
all 2208
imp 2209 89
+ 2159 255
= 127 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2210 2216
imp 2217 89
= 951 2169
imp 2219 89
all 2220
imp 2221 89
+ 2174 278
= 17 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2222 2228
imp 2229 89
imp 2230 89
imp 2218 2231
imp 2232 89
imp 2233 89
imp 2150 2234
imp 2235 89
imp 2236 89
imp 248 2237
imp 2238 89
imp 2239 89
imp 232 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
= 250 1482
imp 2255 89
all 2256
imp 2257 89
imp 2258 1457
all 2259
all 2260
all 2261
* 1577 112
s 2263
= 1367 2264
imp 2265 89
all 2266
imp 2267 89
* 1 2264
+ 2269 262
= 127 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2268 2275
imp 2276 89
* 1577 5
s 2278
= 934 2279
imp 2280 89
all 2281
imp 2282 89
* 1 2279
+ 2284 255
= 17 2285
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
imp 2283 2290
imp 2291 89
imp 2292 89
imp 2277 2293
imp 2294 89
imp 2295 89
imp 2262 2296
imp 2297 89
imp 2298 89
imp 248 2299
imp 2300 89
imp 2301 89
imp 232 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
+ 2152 1
= 2317 2264
imp 2318 89
all 2319
imp 2320 89
+ 2269 891
= 127 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2321 2327
imp 2328 89
= 951 2279
imp 2330 89
all 2331
imp 2332 89
+ 2284 278
= 17 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2333 2339
imp 2340 89
imp 2341 89
imp 2329 2342
imp 2343 89
imp 2344 89
imp 2262 2345
imp 2346 89
imp 2347 89
imp 248 2348
imp 2349 89
imp 2350 89
imp 232 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
= 17 255
imp 2366 187
imp 2367 89
imp 2365 2368
imp 2316 2369
= 250 1420
imp 2371 89
all 2372
imp 2373 89
imp 2374 1978
all 2375
all 2376
all 2377
s 1231
* 2379 112
s 2380
= 1354 2381
imp 2382 89
all 2383
imp 2384 89
* 1 2381
+ 2386 290
= 127 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2385 2392
imp 2393 89
* 2379 5
s 2395
= 1367 2396
imp 2397 89
all 2398
imp 2399 89
* 1 2396
+ 2401 262
= 17 2402
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 2400 2407
imp 2408 89
imp 2409 89
imp 2394 2410
imp 2411 89
imp 2412 89
imp 2378 2413
imp 2414 89
imp 2415 89
imp 248 2416
imp 2417 89
imp 2418 89
imp 232 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
= 934 2381
imp 2434 89
all 2435
imp 2436 89
+ 2386 255
= 127 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
imp 2437 2443
imp 2444 89
= 951 2396
imp 2446 89
all 2447
imp 2448 89
+ 2401 278
= 17 2450
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 2449 2455
imp 2456 89
imp 2457 89
imp 2445 2458
imp 2459 89
imp 2460 89
imp 2378 2461
imp 2462 89
imp 2463 89
imp 248 2464
imp 2465 89
imp 2466 89
imp 232 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 1408
imp 2433 2482
all 2483
= 250 1418
imp 2485 89
all 2486
imp 2487 89
* 1940 5
+ 2006 2489
s 2490
+ 2491 1
= 2492 297
imp 2493 89
all 2494
imp 2495 89
+ 302 2490
= 262 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2496 2502
imp 2503 89
imp 2504 2038
imp 2505 89
imp 287 2506
imp 271 2507
imp 2488 2508
all 2509
all 2510
all 2511
s 1229
* 2513 112
s 2514
= 1900 2515
imp 2516 89
all 2517
imp 2518 89
* 1 2515
+ 2520 288
= 127 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
imp 2519 2526
imp 2527 89
* 2513 5
s 2529
= 1367 2530
imp 2531 89
all 2532
imp 2533 89
* 1 2530
+ 2535 262
= 17 2536
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 2534 2541
imp 2542 89
imp 2543 89
imp 2528 2544
imp 2545 89
imp 2546 89
imp 2512 2547
imp 2548 89
imp 2549 89
imp 248 2550
imp 2551 89
imp 2552 89
imp 232 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
= 934 2515
imp 2568 89
all 2569
imp 2570 89
+ 2520 255
= 127 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2571 2577
imp 2578 89
= 951 2530
imp 2580 89
all 2581
imp 2582 89
+ 2535 278
= 17 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2583 2589
imp 2590 89
imp 2591 89
imp 2579 2592
imp 2593 89
imp 2594 89
imp 2512 2595
imp 2596 89
imp 2597 89
imp 248 2598
imp 2599 89
imp 2600 89
imp 232 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
= 127 5
imp 2616 1406
imp 2617 89
imp 2615 2618
imp 2567 2619
all 2620
all 2621
= 250 1940
imp 2623 89
all 2624
imp 2625 89
v n20
* 17 2627
* 2005 5
+ 2628 2629
s 2630
+ 2631 1
= 2632 297
imp 2633 89
all 2634
imp 2635 89
+ 302 2630
= 262 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 2636 2642
imp 2643 89
* 5 2627
+ 17 2645
s 2646
+ 2647 1
= 2648 316
imp 2649 89
all 2650
imp 2651 89
+ 321 2646
= 278 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2652 2658
imp 2659 89
imp 2660 89
imp 2644 2661
imp 2662 89
imp 287 2663
imp 271 2664
imp 2626 2665
all 2666
all 2667
all 2668
s 1482
* 2670 112
s 2671
= 1354 2672
imp 2673 89
all 2674
imp 2675 89
* 1 2672
+ 2677 290
= 127 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 2676 2683
imp 2684 89
* 2670 5
s 2686
= 1367 2687
imp 2688 89
all 2689
imp 2690 89
* 1 2687
+ 2692 262
= 17 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2691 2698
imp 2699 89
imp 2700 89
imp 2685 2701
imp 2702 89
imp 2703 89
imp 2669 2704
imp 2705 89
imp 2706 89
imp 248 2707
imp 2708 89
imp 2709 89
imp 232 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
= 934 2672
imp 2725 89
all 2726
imp 2727 89
+ 2677 255
= 127 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 2728 2734
imp 2735 89
= 951 2687
imp 2737 89
all 2738
imp 2739 89
+ 2692 278
= 17 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 2740 2746
imp 2747 89
imp 2748 89
imp 2736 2749
imp 2750 89
imp 2751 89
imp 2669 2752
imp 2753 89
imp 2754 89
imp 248 2755
imp 2756 89
imp 2757 89
imp 232 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 1408
imp 2724 2773
all 2774
all 2775
all 2776
v n21
* 17 2778
* 2627 5
+ 2779 2780
s 2781
+ 2782 1
= 2783 297
imp 2784 89
all 2785
imp 2786 89
+ 302 2781
= 262 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2787 2793
imp 2794 89
* 5 2778
+ 17 2796
s 2797
+ 2798 1
= 2799 316
imp 2800 89
all 2801
imp 2802 89
+ 321 2797
= 278 2804
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
imp 2803 2809
imp 2810 89
imp 2811 89
imp 2795 2812
imp 2813 89
imp 287 2814
imp 271 2815
imp 1228 2816
all 2817
all 2818
all 2819
imp 2820 1383
imp 2821 89
imp 2822 89
imp 248 2823
imp 2824 89
imp 2825 89
imp 232 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2820 1307
imp 2841 89
imp 2842 89
imp 248 2843
imp 2844 89
imp 2845 89
imp 232 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 1408
imp 2840 2861
all 2862
all 2863
all 2864
all 2865
v n22
* 17 2867
+ 2868 1232
s 2869
+ 2870 1
= 2871 297
imp 2872 89
all 2873
imp 2874 89
+ 302 2869
= 262 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2875 2881
imp 2882 89
* 5 2867
+ 17 2884
s 2885
+ 2886 1
= 2887 316
imp 2888 89
all 2889
imp 2890 89
+ 321 2885
= 278 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 2891 2897
imp 2898 89
imp 2899 89
imp 2883 2900
imp 2901 89
imp 287 2902
imp 271 2903
imp 1228 2904
all 2905
all 2906
all 2907
imp 2908 1383
imp 2909 89
imp 2910 89
imp 248 2911
imp 2912 89
imp 2913 89
imp 232 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2908 1307
imp 2929 89
imp 2930 89
imp 248 2931
imp 2932 89
imp 2933 89
imp 232 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 1408
imp 2928 2949
all 2950
all 2951
all 2952
all 2953
all 2954
spec 1416 290 1572
spec 2955 262 2956
spec 2866 255 2957
spec 2777 5 2958
spec 2622 1 2959
spec 2484 278 2960
spec 2370 127 2961
= 250 290
imp 2963 89
all 2964
imp 2965 89
imp 2966 1457
all 2967
all 2968
all 2969
* 704 112
s 2971
= 1367 2972
imp 2973 89
all 2974
imp 2975 89
* 1 2972
+ 2977 262
= 127 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2976 2983
imp 2984 89
* 704 5
s 2986
= 934 2987
imp 2988 89
all 2989
imp 2990 89
* 1 2987
+ 2992 255
= 17 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2991 2998
imp 2999 89
imp 3000 89
imp 2985 3001
imp 3002 89
imp 3003 89
imp 2970 3004
imp 3005 89
imp 3006 89
imp 248 3007
imp 3008 89
imp 3009 89
imp 232 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
+ 255 0
add0 255
law 3026
subst 3024 3025 255 3027 1572
mp 2254 2962 3028
mp 2206 3029 1572
mp 2140 1572 1572
intro 3031
intro 3032
mp 2142 3030 3033
intro 3034
dne 3035
subst 1405 278 2100 2139 3036
subst 2087 0 17 2097 3037
subst 1890 51 112 2083 3038
mp 1872 1572 3039
+ 1548 1329
= 5 3041
+ 1887 2098
= 5 3043
* 278 0
* 127 51
+ 3045 3046
* 255 0
+ 3048 2098
= 1 3049
= 3049 1
+ 0 127
spec 3 127 1572
+ 0 3046
+ 0 2098
= 3055 2
spec 53 127 1572
refl 3054
law 3058
subst 3056 3046 127 3057 3059
+ 1 2098
= 3049 3061
mul0 278
law 3063
refl 3047
law 3065
subst 3062 3045 0 3064 3066
subst 3051 3054 3052 3060 3067
subst 3051 3052 127 3053 3068
subst 3050 3047 127 3069 3066
mp 1891 1572 1572
intro 3071
intro 3072
mp 2142 3030 3073
intro 3074
dne 3075
subst 104 127 3047 3070 3076
subst 3044 0 17 2097 3077
subst 3042 51 112 2083 3078
mp 1876 3040 3079
intro 3080
intro 3081
intro 3082
gen 3083
gen 3084
gen 3085
gen 3086
mp 1885 1886 3087
imp 2146 2508
all 3089
all 3090
all 3091
imp 3092 2234
imp 3093 89
imp 3094 89
imp 248 3095
imp 3096 89
imp 3097 89
imp 232 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
* 884 1
+ 1096 3113
= 278 3114
* 1 891
+ 5 3116
= 127 3117
imp 3118 89
imp 3115 3119
imp 3120 89
imp 3121 89
imp 3112 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
= 250 2379
imp 3130 89
all 3131
imp 3132 89
imp 3133 1978
all 3134
all 3135
all 3136
s 991
* 3138 112
s 3139
= 1900 3140
imp 3141 89
all 3142
imp 3143 89
* 1 3140
+ 3145 288
= 127 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3144 3151
imp 3152 89
* 3138 5
s 3154
= 951 3155
imp 3156 89
all 3157
imp 3158 89
* 1 3155
+ 3160 278
= 17 3161
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 3159 3166
imp 3167 89
imp 3168 89
imp 3153 3169
imp 3170 89
imp 3171 89
imp 3137 3172
imp 3173 89
imp 3174 89
imp 248 3175
imp 3176 89
imp 3177 89
imp 232 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 2258 2665
all 3193
all 3194
all 3195
= 934 2264
imp 3197 89
all 3198
imp 3199 89
+ 2269 255
= 127 3201
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
imp 3200 3206
imp 3207 89
imp 3208 2342
imp 3209 89
imp 3210 89
imp 3196 3211
imp 3212 89
imp 3213 89
imp 248 3214
imp 3215 89
imp 3216 89
imp 232 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
* 891 1
+ 908 3232
= 255 3233
* 1 889
+ 5 3235
= 17 3236
imp 3237 89
imp 3234 3238
imp 3239 89
imp 3240 89
imp 3231 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3192 3249
= 250 2513
imp 3251 89
all 3252
imp 3253 89
imp 3254 2508
all 3255
all 3256
all 3257
s 2152
* 3259 112
s 3260
= 934 3261
imp 3262 89
all 3263
imp 3264 89
* 1 3261
+ 3266 255
= 127 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3265 3272
imp 3273 89
* 3259 5
s 3275
= 951 3276
imp 3277 89
all 3278
imp 3279 89
* 1 3276
+ 3281 278
= 17 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 3280 3287
imp 3288 89
imp 3289 89
imp 3274 3290
imp 3291 89
imp 3292 89
imp 3258 3293
imp 3294 89
imp 3295 89
imp 248 3296
imp 3297 89
imp 3298 89
imp 232 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 2374 2816
all 3314
all 3315
all 3316
imp 3317 2461
imp 3318 89
imp 3319 89
imp 248 3320
imp 3321 89
imp 3322 89
imp 232 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
* 5 1231
* 889 1
+ 3338 3339
= 112 3340
* 1 1231
+ 5 3342
= 17 3343
imp 3344 89
imp 3341 3345
imp 3346 89
imp 3347 89
imp 3337 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3313 3356
all 3357
imp 995 2665
all 3359
all 3360
all 3361
imp 3362 1204
imp 3363 89
imp 3364 89
imp 248 3365
imp 3366 89
imp 3367 89
imp 232 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
* 2778 5
+ 2868 3383
s 3384
+ 3385 1
= 3386 297
imp 3387 89
all 3388
imp 3389 89
+ 302 3384
= 262 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 3390 3396
imp 3397 89
imp 3398 2900
imp 3399 89
imp 287 3400
imp 271 3401
imp 1228 3402
all 3403
all 3404
all 3405
imp 3406 1307
imp 3407 89
imp 3408 89
imp 248 3409
imp 3410 89
imp 3411 89
imp 232 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
* 1231 1
+ 1248 3427
= 112 3428
* 1 1229
+ 5 3430
= 17 3431
imp 3432 89
imp 3429 3433
imp 3434 89
imp 3435 89
imp 3426 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3382 3444
all 3445
all 3446
+ 2779 892
s 3448
+ 3449 1
= 3450 297
imp 3451 89
all 3452
imp 3453 89
+ 302 3448
= 262 3455
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 3454 3460
imp 3461 89
imp 3462 2812
imp 3463 89
imp 287 3464
imp 271 3465
imp 995 3466
all 3467
all 3468
all 3469
imp 3470 1204
imp 3471 89
imp 3472 89
imp 248 3473
imp 3474 89
imp 3475 89
imp 232 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
v n23
* 17 3491
+ 3492 1232
s 3493
+ 3494 1
= 3495 297
imp 3496 89
all 3497
imp 3498 89
+ 302 3493
= 262 3500
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
imp 3499 3505
imp 3506 89
* 5 3491
+ 17 3508
s 3509
+ 3510 1
= 3511 316
imp 3512 89
all 3513
imp 3514 89
+ 321 3509
= 278 3516
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
imp 3515 3521
imp 3522 89
imp 3523 89
imp 3507 3524
imp 3525 89
imp 287 3526
imp 271 3527
imp 1228 3528
all 3529
all 3530
all 3531
imp 3532 1307
imp 3533 89
imp 3534 89
imp 248 3535
imp 3536 89
imp 3537 89
imp 232 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
* 5 1482
+ 3553 1329
= 112 3554
* 1 1482
+ 5 3556
= 17 3557
imp 3558 89
imp 3555 3559
imp 3560 89
imp 3561 89
imp 3552 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3490 3570
all 3571
all 3572
all 3573
spec 1351 288 1572
spec 3574 290 3575
spec 3447 127 3576
spec 3358 112 3577
spec 3250 17 3578
mp 1640 3579 1572
* 288 255
* 3581 112
+ 1869 3582
= 17 3583
* 262 112
* 255 127
+ 3585 3586
= 5 3587
imp 3588 89
imp 3584 3589
imp 3590 89
* 884 262
* 3592 127
+ 1001 3593
= 112 3594
* 290 127
* 262 278
+ 3596 3597
= 17 3598
imp 3599 89
imp 3595 3600
imp 3601 89
+ 2005 1420
= 250 3603
imp 3604 89
all 3605
imp 3606 89
imp 3607 2816
all 3608
all 3609
all 3610
+ 1420 1231
s 3612
* 3613 112
s 3614
= 934 3615
imp 3616 89
all 3617
imp 3618 89
* 1 3615
+ 3620 255
= 127 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 3619 3626
imp 3627 89
* 3613 5
s 3629
= 951 3630
imp 3631 89
all 3632
imp 3633 89
* 1 3630
+ 3635 278
= 17 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3634 3641
imp 3642 89
imp 3643 89
imp 3628 3644
imp 3645 89
imp 3646 89
imp 3611 3647
imp 3648 89
imp 3649 89
imp 248 3650
imp 3651 89
imp 3652 89
imp 232 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
= 278 3340
= 127 3343
imp 3669 89
imp 3668 3670
imp 3671 89
imp 3672 89
imp 3667 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
+ 1418 1229
s 3681
= 250 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 2508
all 3687
all 3688
all 3689
+ 1229 891
s 3691
s 3692
* 3693 112
s 3694
= 1354 3695
imp 3696 89
all 3697
imp 3698 89
* 1 3695
+ 3700 290
= 127 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3699 3706
imp 3707 89
* 3693 5
s 3709
= 1367 3710
imp 3711 89
all 3712
imp 3713 89
* 1 3710
+ 3715 262
= 17 3716
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
imp 3714 3721
imp 3722 89
imp 3723 89
imp 3708 3724
imp 3725 89
imp 3726 89
imp 3690 3727
imp 3728 89
imp 3729 89
imp 248 3730
imp 3731 89
imp 3732 89
imp 232 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
+ 1940 1482
s 3748
= 250 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 2665
all 3754
all 3755
all 3756
s 1483
s 3758
* 3759 112
s 3760
= 1900 3761
imp 3762 89
all 3763
imp 3764 89
* 1 3761
+ 3766 288
= 127 3767
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 3765 3772
imp 3773 89
* 3759 5
s 3775
= 951 3776
imp 3777 89
all 3778
imp 3779 89
* 1 3776
+ 3781 278
= 17 3782
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
imp 3780 3787
imp 3788 89
imp 3789 89
imp 3774 3790
imp 3791 89
imp 3792 89
imp 3757 3793
imp 3794 89
imp 3795 89
imp 248 3796
imp 3797 89
imp 3798 89
imp 232 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
+ 2627 1418
= 250 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 3402
all 3819
all 3820
all 3821
* 3682 112
s 3823
= 934 3824
imp 3825 89
all 3826
imp 3827 89
* 1 3824
+ 3829 255
= 127 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3828 3835
imp 3836 89
* 3682 5
s 3838
= 951 3839
imp 3840 89
all 3841
imp 3842 89
* 1 3839
+ 3844 278
= 17 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3843 3850
imp 3851 89
imp 3852 89
imp 3837 3853
imp 3854 89
imp 3855 89
imp 3822 3856
imp 3857 89
imp 3858 89
imp 248 3859
imp 3860 89
imp 3861 89
imp 232 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
= 255 3428
imp 3877 3433
imp 3878 89
imp 3879 89
imp 3876 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3813 3888
s 3603
= 250 3890
imp 3891 89
all 3892
imp 3893 89
imp 3894 2816
all 3895
all 3896
all 3897
s 3613
* 3899 112
s 3900
= 934 3901
imp 3902 89
all 3903
imp 3904 89
* 1 3901
+ 3906 255
= 127 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 3905 3912
imp 3913 89
* 3899 5
s 3915
= 951 3916
imp 3917 89
all 3918
imp 3919 89
* 1 3916
+ 3921 278
= 17 3922
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 3920 3927
imp 3928 89
imp 3929 89
imp 3914 3930
imp 3931 89
imp 3932 89
imp 3898 3933
imp 3934 89
imp 3935 89
imp 248 3936
imp 3937 89
imp 3938 89
imp 232 3939
imp 3940 89
imp 3941 89
all 3942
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
+ 2778 1940
= 250 3954
imp 3955 89
all 3956
imp 3957 89
* 2867 5
+ 3492 3959
s 3960
+ 3961 1
= 3962 297
imp 3963 89
all 3964
imp 3965 89
+ 302 3960
= 262 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
imp 3966 3972
imp 3973 89
imp 3974 3524
imp 3975 89
imp 287 3976
imp 271 3977
imp 3958 3978
all 3979
all 3980
all 3981
* 3749 112
s 3983
= 934 3984
imp 3985 89
all 3986
imp 3987 89
* 1 3984
+ 3989 255
= 127 3990
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 3988 3995
imp 3996 89
* 3749 5
s 3998
= 951 3999
imp 4000 89
all 4001
imp 4002 89
* 1 3999
+ 4004 278
= 17 4005
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
imp 4003 4010
imp 4011 89
imp 4012 89
imp 3997 4013
imp 4014 89
imp 4015 89
imp 3982 4016
imp 4017 89
imp 4018 89
imp 248 4019
imp 4020 89
imp 4021 89
imp 232 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
* 1229 1
+ 3553 4037
= 112 4038
imp 4039 3559
imp 4040 89
imp 4041 89
imp 4036 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 3953 4050
all 4051
imp 995 3402
all 4053
all 4054
all 4055
imp 4056 1204
imp 4057 89
imp 4058 89
imp 248 4059
imp 4060 89
imp 4061 89
imp 232 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
v n24
* 17 4077
* 3491 5
+ 4078 4079
s 4080
+ 4081 1
= 4082 297
imp 4083 89
all 4084
imp 4085 89
+ 302 4080
= 262 4087
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
imp 4086 4092
imp 4093 89
* 5 4077
+ 17 4095
s 4096
+ 4097 1
= 4098 316
imp 4099 89
all 4100
imp 4101 89
+ 321 4096
= 278 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4102 4108
imp 4109 89
imp 4110 89
imp 4094 4111
imp 4112 89
imp 287 4113
imp 271 4114
imp 1228 4115
all 4116
all 4117
all 4118
imp 4119 1307
imp 4120 89
imp 4121 89
imp 248 4122
imp 4123 89
imp 4124 89
imp 232 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
* 1482 1
+ 1731 4140
= 112 4141
* 1 1420
+ 5 4143
= 17 4144
imp 4145 89
imp 4142 4146
imp 4147 89
imp 4148 89
imp 4139 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4076 4157
all 4158
all 4159
+ 288 255
+ 3492 892
s 4162
+ 4163 1
= 4164 297
imp 4165 89
all 4166
imp 4167 89
+ 302 4162
= 262 4169
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 4168 4174
imp 4175 89
imp 4176 3524
imp 4177 89
imp 287 4178
imp 271 4179
imp 995 4180
all 4181
all 4182
all 4183
imp 4184 1204
imp 4185 89
imp 4186 89
imp 248 4187
imp 4188 89
imp 4189 89
imp 232 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
v n25
* 17 4205
+ 4206 1232
s 4207
+ 4208 1
= 4209 297
imp 4210 89
all 4211
imp 4212 89
+ 302 4207
= 262 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 4213 4219
imp 4220 89
* 5 4205
+ 17 4222
s 4223
+ 4224 1
= 4225 316
imp 4226 89
all 4227
imp 4228 89
+ 321 4223
= 278 4230
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
imp 4229 4235
imp 4236 89
imp 4237 89
imp 4221 4238
imp 4239 89
imp 287 4240
imp 271 4241
imp 1228 4242
all 4243
all 4244
all 4245
imp 4246 1307
imp 4247 89
imp 4248 89
imp 248 4249
imp 4250 89
imp 4251 89
imp 232 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
+ 1437 1329
= 112 4267
* 1 1418
+ 5 4269
= 17 4270
imp 4271 89
imp 4268 4272
imp 4273 89
imp 4274 89
imp 4266 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4204 4283
all 4284
all 4285
all 4286
spec 1351 891 1572
spec 4287 884 4288
spec 4160 4161 4289
spec 4052 112 4290
spec 3889 17 4291
imp 2966 2665
all 4293
all 4294
all 4295
= 1900 2972
imp 4297 89
all 4298
imp 4299 89
+ 2977 288
= 127 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 4300 4306
imp 4307 89
= 1354 2987
imp 4309 89
all 4310
imp 4311 89
+ 2992 290
= 17 4313
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
imp 4312 4318
imp 4319 89
imp 4320 89
imp 4308 4321
imp 4322 89
imp 4323 89
imp 4296 4324
imp 4325 89
imp 4326 89
imp 248 4327
imp 4328 89
imp 4329 89
imp 232 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
+ 288 933
s 4161
+ 884 935
= 4347 1
+ 255 288
+ 51 4349
+ 884 262
s 4351
= 1 4352
= 4352 1
+ 4349 51
+ 262 884
+ 4356 51
= 4357 1
+ 51 288
+ 255 4359
+ 262 233
+ 262 1
+ 51 4362
= 4361 4363
+ 290 8
+ 290 1
+ 5 4366
= 4365 4367
all 4368
spec 34 255 1572
spec 4369 51 4370
spec 4364 288 4371
+ 288 51
+ 255 4373
+ 884 51
+ 262 4375
= 4376 4362
+ 884 1
+ 1 884
= 4378 4379
spec 15 288 1572
spec 4380 51 4381
refl 4374
law 4383
subst 4377 4373 4359 4382 4384
+ 4356 1
+ 262 4378
= 4386 4387
+ 290 5
+ 4389 1
= 4390 4365
all 4391
spec 23 255 1572
spec 4392 288 4393
spec 4388 51 4394
subst 4358 4374 4360 4385 4395
subst 4358 4360 4350 4372 4396
s 4349
= 1 4357
+ 4349 0
s 4400
+ 4356 0
s 4402
= 4403 193
add0 4349
law 4405
refl 4401
law 4407
subst 4404 4400 4349 4406 4408
addS 4349 0
law 4410
subst 4358 4401 4398 4409 4411
refl 4355
law 4413
subst 4399 4355 4398 4412 4414
= 4352 193
spec 4380 255 4381
refl 4346
law 4418
subst 4416 4161 4349 4417 4419
subst 4354 4398 4355 4415 4420
subst 4354 4355 4350 4397 4421
subst 4353 4346 4350 4422 4419
+ 51 255
+ 288 4424
+ 51 262
+ 884 4426
= 4427 1
+ 51 4161
+ 51 4351
= 4430 233
refl 4429
law 4432
subst 4431 4161 4349 4417 4433
+ 884 233
+ 51 4378
= 4435 4436
+ 891 8
+ 891 1
+ 5 4439
= 4438 4440
all 4441
spec 34 288 1572
spec 4442 51 4443
spec 4437 255 4444
subst 4428 4429 4350 4434 4445
= 4347 4378
= 935 1
+ 255 51
+ 1 262
= 4362 4450
spec 15 255 1572
spec 4451 51 4452
+ 262 51
= 1 4454
= 4454 1
s 3025
+ 262 0
s 4458
= 4459 193
refl 4457
law 4461
subst 4460 3025 255 3027 4462
addS 255 0
law 4464
subst 4456 4457 933 4463 4465
refl 4449
law 4467
subst 4455 4449 933 4466 4468
subst 4448 4449 4424 4453 4469
refl 4345
law 4471
subst 4447 933 4424 4470 4472
subst 4348 4425 4350 4446 4473
subst 4348 4350 4346 4423 4474
subst 4344 4345 4346 4475 1572
mp 3747 4292 4476
* 891 290
* 4478 278
+ 3581 4479
= 127 4480
* 288 278
* 290 255
+ 4482 4483
= 112 4484
imp 4485 89
imp 4481 4486
imp 4487 89
* 889 288
* 4489 255
+ 3592 4490
= 278 4491
* 884 255
* 288 262
+ 4493 4494
= 127 4495
imp 4496 89
imp 4492 4497
imp 4498 89
* 1231 884
* 4500 262
+ 4478 4501
= 1 4502
= 1 255
refl 278
law 4505
subst 4504 278 3340 1572 4506
+ 3430 1232
= 4508 4502
* 884 112
* 4489 17
+ 4510 4511
= 1 17
= 5 4512
* 884 17
* 288 112
+ 4515 4516
= 1 4517
imp 4518 89
imp 4514 4519
imp 3317 2413
imp 4521 89
imp 4522 89
imp 248 4523
imp 4524 89
imp 4525 89
imp 232 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 2488 3402
all 4541
all 4542
all 4543
= 1354 2530
imp 4545 89
all 4546
imp 4547 89
+ 2535 290
= 17 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 4548 4554
imp 4555 89
imp 4556 89
imp 2528 4557
imp 4558 89
imp 4559 89
imp 4544 4560
imp 4561 89
imp 4562 89
imp 248 4563
imp 4564 89
imp 4565 89
imp 232 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
= 1367 3824
imp 4581 89
all 4582
imp 4583 89
+ 3829 262
= 127 4585
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 4584 4590
imp 4591 89
imp 4592 3853
imp 4593 89
imp 4594 89
imp 3822 4595
imp 4596 89
imp 4597 89
imp 248 4598
imp 4599 89
imp 4600 89
imp 232 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
* 891 127
* 4500 112
+ 4616 4617
= 17 4618
* 891 112
* 884 127
+ 4620 4621
= 1 4622
imp 4623 89
imp 4619 4624
imp 4625 89
imp 4615 4626
imp 4580 4627
imp 2626 3978
all 4629
all 4630
all 4631
= 2151 2672
imp 4633 89
all 4634
imp 4635 89
+ 2677 884
= 127 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 4636 4642
imp 4643 89
= 1900 2687
imp 4645 89
all 4646
imp 4647 89
+ 2692 288
= 17 4649
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
imp 4648 4654
imp 4655 89
imp 4656 89
imp 4644 4657
imp 4658 89
imp 4659 89
imp 4632 4660
imp 4661 89
imp 4662 89
imp 248 4663
imp 4664 89
imp 4665 89
imp 232 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
* 889 278
* 1229 891
* 4682 127
+ 4681 4683
= 5 4684
* 889 127
* 891 278
+ 4686 4687
= 1 4688
imp 4689 89
imp 4685 4690
imp 4691 89
imp 4036 4692
imp 4680 4693
all 4694
= 250 2005
imp 4696 89
all 4697
imp 4698 89
imp 4699 4115
all 4700
all 4701
all 4702
s 1420
* 4704 112
s 4705
= 2317 4706
imp 4707 89
all 4708
imp 4709 89
* 1 4706
+ 4711 891
= 127 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4710 4717
imp 4718 89
* 4704 5
s 4720
= 1367 4721
imp 4722 89
all 4723
imp 4724 89
* 1 4721
+ 4726 262
= 17 4727
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
imp 4725 4732
imp 4733 89
imp 4734 89
imp 4719 4735
imp 4736 89
imp 4737 89
imp 4703 4738
imp 4739 89
imp 4740 89
imp 248 4741
imp 4742 89
imp 4743 89
imp 232 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
+ 2867 2005
= 250 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 4115
all 4764
all 4765
all 4766
* 3890 112
s 4768
= 934 4769
imp 4770 89
all 4771
imp 4772 89
* 1 4769
+ 4774 255
= 127 4775
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
imp 4773 4780
imp 4781 89
* 3890 5
s 4783
= 951 4784
imp 4785 89
all 4786
imp 4787 89
* 1 4784
+ 4789 278
= 17 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
imp 4788 4795
imp 4796 89
imp 4797 89
imp 4782 4798
imp 4799 89
imp 4800 89
imp 4767 4801
imp 4802 89
imp 4803 89
imp 248 4804
imp 4805 89
imp 4806 89
imp 232 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
* 1231 255
* 1482 889
* 4823 17
+ 4822 4824
= 5 4825
* 1231 17
* 889 255
+ 4827 4828
= 1 4829
imp 4830 89
imp 4826 4831
imp 4832 89
imp 4821 4833
imp 4758 4834
all 4835
all 4836
= 250 2627
imp 4838 89
all 4839
imp 4840 89
* 4077 5
+ 4206 4842
s 4843
+ 4844 1
= 4845 297
imp 4846 89
all 4847
imp 4848 89
+ 302 4843
= 262 4850
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
imp 4849 4855
imp 4856 89
imp 4857 4238
imp 4858 89
imp 287 4859
imp 271 4860
imp 4841 4861
all 4862
all 4863
all 4864
s 1418
* 4866 112
s 4867
= 1354 4868
imp 4869 89
all 4870
imp 4871 89
* 1 4868
+ 4873 290
= 127 4874
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 4872 4879
imp 4880 89
* 4866 5
s 4882
= 1367 4883
imp 4884 89
all 4885
imp 4886 89
* 1 4883
+ 4888 262
= 17 4889
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 4887 4894
imp 4895 89
imp 4896 89
imp 4881 4897
imp 4898 89
imp 4899 89
imp 4865 4900
imp 4901 89
imp 4902 89
imp 248 4903
imp 4904 89
imp 4905 89
imp 232 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
+ 3491 2627
= 250 4921
imp 4922 89
all 4923
imp 4924 89
imp 4925 4861
all 4926
all 4927
all 4928
s 3814
* 4930 112
s 4931
= 934 4932
imp 4933 89
all 4934
imp 4935 89
* 1 4932
+ 4937 255
= 127 4938
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 4936 4943
imp 4944 89
* 4930 5
s 4946
= 951 4947
imp 4948 89
all 4949
imp 4950 89
* 1 4947
+ 4952 278
= 17 4953
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
imp 4951 4958
imp 4959 89
imp 4960 89
imp 4945 4961
imp 4962 89
imp 4963 89
imp 4929 4964
imp 4965 89
imp 4966 89
imp 248 4967
imp 4968 89
imp 4969 89
imp 232 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
* 1229 112
* 1420 1231
* 4986 17
+ 4985 4987
= 5 4988
* 1229 17
* 1231 112
+ 4990 4991
= 1 4992
imp 4993 89
imp 4989 4994
imp 4995 89
imp 4984 4996
imp 4920 4997
all 4998
all 4999
all 5000
spec 5001 112 1572
spec 4837 17 5002
spec 4695 5 5003
spec 4628 1 5004
mp 4540 5005 1572
mp 3667 5006 1572
mp 4514 1572 1572
intro 5008
intro 5009
mp 4520 5007 5010
intro 5011
dne 5012
refl 5
law 5014
subst 4513 5 4512 5013 5015
* 4618 1229
+ 5017 3427
= 5018 4502
= 1 5
mp 4518 1572 1572
intro 5021
intro 5022
mp 4520 5007 5023
intro 5024
dne 5025
refl 1
law 5027
subst 5020 1 4517 5026 5028
* 1231 4622
+ 5017 5030
+ 3232 4501
= 5031 5032
* 112 1231
* 889 17
+ 5034 5035
= 1 290
refl 262
law 5038
subst 5037 262 5036 1572 5039
* 127 1229
+ 5041 4991
* 891 5042
* 4500 1
+ 5043 5044
= 5031 5045
* 17 1231
+ 112 5047
= 1 262
refl 255
law 5050
subst 5049 255 5048 1572 5051
= 5031 1
* 889 1231
* 288 5054
* 17 5055
* 884 889
* 17 5057
* 288 889
* 112 5059
* 884 1231
* 112 5061
+ 5060 5062
+ 5058 5063
+ 5056 5064
* 884 5036
* 4489 5048
+ 5066 5067
* 112 1229
+ 127 5069
* 4500 5070
+ 5043 5071
= 1 5072
= 5072 1
+ 5058 5062
+ 5056 5060
+ 5075 5076
* 891 1231
* 112 5078
* 891 1229
* 127 5080
+ 5079 5081
* 1231 1229
* 884 5083
* 112 5084
* 127 5061
+ 5085 5086
+ 5082 5087
= 5088 1
+ 5056 5063
+ 5058 5090
+ 5085 1
+ 5079 5092
+ 5079 1
+ 5085 5094
= 5093 5095
* 889 1229
* 127 5097
+ 5098 8
+ 5098 1
+ 5 5100
= 5099 5101
all 5102
spec 34 5058 1572
spec 5103 5056 5104
spec 5096 5063 5105
+ 5062 5076
+ 5058 5107
+ 5081 5087
+ 5079 5109
= 5110 5094
= 5109 1
+ 5062 5060
+ 5056 5113
+ 5081 5086
+ 5085 5115
= 5116 5092
+ 5081 1
+ 1 5081
= 5118 5119
spec 15 5062 1572
spec 5120 5060 5121
refl 5114
law 5123
subst 5117 5113 5063 5122 5124
+ 5081 5092
+ 5085 5118
= 5126 5127
* 889 1482
* 278 5129
+ 5130 8
+ 5130 1
+ 5 5132
= 5131 5133
all 5134
spec 34 5062 1572
spec 5135 5056 5136
spec 5128 5060 5137
subst 5112 5114 5090 5125 5138
refl 5108
law 5140
subst 5111 5107 5090 5139 5141
+ 5082 1
+ 5079 5118
= 5143 5144
+ 5098 5
+ 5146 1
= 5147 5099
all 5148
spec 23 5058 1572
spec 5149 5062 5150
spec 5145 5076 5151
subst 5089 5108 5091 5142 5152
subst 5089 5091 5065 5106 5153
+ 5075 5067
+ 5082 5071
= 5156 5143
= 5071 1
+ 5047 112
* 5059 5159
+ 5069 127
* 5061 5161
= 5162 1
* 5059 5047
* 5059 112
+ 5164 5165
* 5061 5069
* 5061 127
+ 5167 5168
= 5169 1
+ 5056 5165
+ 5085 5168
= 5172 5092
= 5168 1
* 112 889
* 288 5175
* 127 1231
* 884 5177
= 5178 1
* 112 288
* 5180 889
* 127 884
* 5182 1
* 127 3113
= 5183 5184
* 278 5
* 5186 1
* 278 59
= 5187 5188
all 5189
spec 86 112 1572
spec 5190 288 5191
spec 5185 889 5192
* 4516 889
* 4621 1231
= 5195 3342
* 1 884
= 3113 5197
spec 66 288 1572
spec 5198 112 5199
refl 5194
law 5201
subst 5196 4516 5180 5200 5202
= 1 5195
* 4621 1
* 127 1
* 884 5206
= 5205 5207
* 892 1
* 891 59
= 5209 5210
all 5211
spec 86 288 1572
spec 5212 112 5213
spec 5208 889 5214
subst 5204 5194 5176 5215 5202
subst 5179 5194 5181 5203 5216
subst 5179 5181 5060 5193 5217
* 889 112
* 288 5219
* 1231 127
* 884 5221
= 5222 3113
= 3427 3342
spec 66 889 1572
spec 5224 112 5225
refl 5220
law 5227
subst 5223 5219 5175 5226 5228
* 5061 1
* 884 3427
= 5230 5231
spec 5212 889 5213
spec 5232 112 5233
subst 5174 5220 5176 5229 5234
subst 5174 5176 5060 5218 5235
refl 5171
law 5237
subst 5173 5165 5060 5236 5238
+ 1 5168
= 5169 5240
= 5167 1
* 17 5054
* 288 5243
* 112 5083
* 884 5245
= 5246 1
* 289 5054
* 112 884
* 5249 1
* 112 3113
= 5250 5251
* 127 5
* 5253 1
* 127 59
= 5254 5255
all 5256
spec 86 17 1572
spec 5257 288 5258
spec 5252 5054 5259
* 288 17
* 5261 5054
* 4510 5083
* 1 5083
= 5263 5264
spec 5198 17 5199
refl 5262
law 5267
subst 5265 5261 289 5266 5268
= 1 5263
* 4510 1
* 884 386
= 5271 5272
spec 5212 17 5213
spec 5273 5054 5274
subst 5270 5262 5244 5275 5268
subst 5247 5262 5248 5269 5276
subst 5247 5248 5056 5260 5277
* 889 5047
* 288 5279
* 1231 5069
* 884 5281
= 5282 3113
= 5281 1
* 890 1231
* 5034 1
* 112 3427
= 5286 5287
spec 5257 889 5258
spec 5288 1231 5289
* 5035 1231
* 4991 1229
= 5292 3430
spec 5224 17 5225
refl 5291
law 5295
subst 5293 5035 890 5294 5296
= 1 5292
* 4991 1
* 1231 386
= 5299 5300
* 1229 5
* 5302 1
* 1229 59
= 5303 5304
all 5305
spec 86 889 1572
spec 5306 17 5307
spec 5301 1231 5308
subst 5298 5291 5279 5309 5296
subst 5284 5291 5285 5297 5310
subst 5284 5285 5243 5290 5311
refl 5280
law 5313
subst 5283 5279 5243 5312 5314
spec 5232 5047 5233
subst 5242 5280 5244 5315 5316
subst 5242 5244 5056 5278 5317
refl 5166
law 5319
subst 5241 5164 5056 5318 5320
subst 5170 5171 5076 5239 5321
+ 5069 1
* 5061 5323
+ 5167 5230
= 5324 5325
* 5080 8
* 5080 5
* 5080 1
+ 5328 5329
= 5327 5330
all 5331
spec 74 5059 1572
spec 5332 5047 5333
spec 5326 112 5334
subst 5163 5166 5076 5322 5335
* 5059 5048
* 5061 5070
= 5338 5230
+ 1 127
= 128 5340
spec 15 112 1572
spec 5341 5047 5342
refl 5337
law 5344
subst 5339 5048 5159 5343 5345
* 1 5070
= 5071 5347
spec 5224 288 5225
refl 5067
law 5350
subst 5348 4489 5059 5349 5351
subst 5158 5337 5160 5346 5352
subst 5158 5160 5076 5336 5353
refl 5155
law 5355
subst 5157 5067 5076 5354 5356
+ 1 5071
= 5072 5358
= 5043 1
+ 890 5034
* 884 5361
+ 5034 5041
* 891 5363
= 5364 1
* 884 890
* 884 5034
+ 5366 5367
* 891 5034
* 891 5041
+ 5369 5370
= 5371 1
+ 5058 5367
+ 5079 5370
= 5374 5094
= 5370 1
* 5249 1231
* 127 891
* 5378 1
* 127 3232
= 5379 5380
spec 5190 884 5191
spec 5381 1231 5382
* 4510 1231
* 4616 1229
= 5385 3430
= 3232 3116
spec 66 884 1572
spec 5387 112 5388
refl 5384
law 5390
subst 5386 4510 5249 5389 5391
= 1 5385
* 4616 1
* 891 5206
= 5394 5395
* 889 5
* 5397 1
* 889 59
= 5398 5399
all 5400
spec 86 884 1572
spec 5401 112 5402
spec 5396 1231 5403
subst 5393 5384 5367 5404 5391
subst 5376 5384 5377 5392 5405
subst 5376 5377 5062 5383 5406
refl 5373
law 5408
subst 5375 5367 5062 5407 5409
+ 1 5370
= 5371 5411
= 5369 1
* 17 884
* 5414 889
* 112 891
* 5416 1
* 112 3232
= 5417 5418
spec 5257 884 5258
spec 5419 889 5420
* 4515 889
* 4620 1231
= 5423 3342
spec 5387 17 5388
refl 5422
law 5426
subst 5424 4515 5414 5425 5427
= 1 5423
* 4620 1
* 891 386
= 5430 5431
spec 5401 17 5402
spec 5432 889 5433
subst 5429 5422 5366 5434 5427
subst 5413 5422 5415 5428 5435
subst 5413 5415 5058 5421 5436
refl 5368
law 5438
subst 5412 5366 5058 5437 5439
subst 5372 5373 5075 5410 5440
+ 5034 1
* 891 5442
+ 5369 3232
= 5443 5444
* 889 8
+ 5397 3339
= 5446 5447
all 5448
spec 74 884 1572
spec 5449 890 5450
spec 5445 5034 5451
subst 5365 5368 5075 5441 5452
= 5043 3232
= 5042 1
+ 5034 890
+ 5041 1
+ 1 5041
= 5457 5458
spec 15 5034 1572
spec 5459 890 5460
= 5042 5457
refl 5036
law 5463
subst 5462 5035 890 5294 5464
subst 5455 5456 5361 5461 5465
refl 5066
law 5467
subst 5454 5036 5361 5466 5468
subst 5360 5362 5075 5453 5469
refl 5068
law 5471
subst 5359 5066 5075 5470 5472
subst 5074 5155 5077 5357 5473
subst 5074 5077 5065 5154 5474
subst 5073 5068 5065 5475 5472
+ 5056 5062
+ 5058 5060
+ 5477 5478
+ 5085 5081
+ 5079 5086
+ 5480 5481
= 5482 1
+ 5062 5478
+ 5056 5484
+ 5081 5481
+ 5085 5486
= 5487 5092
= 5486 1
+ 5058 5113
+ 5079 5115
= 5491 5094
refl 5490
law 5493
subst 5492 5113 5063 5122 5494
+ 5081 5094
= 5496 5144
spec 5135 5058 5136
spec 5497 5060 5498
subst 5489 5490 5064 5495 5499
refl 5485
law 5501
subst 5488 5484 5064 5500 5502
+ 5480 1
= 5504 5127
* 1229 1482
* 891 5506
* 127 5507
+ 5508 5
+ 5509 1
+ 5508 8
= 5510 5511
all 5512
spec 23 5056 1572
spec 5513 5062 5514
spec 5505 5478 5515
subst 5483 5485 5065 5503 5516
* 889 4517
+ 5477 5518
+ 5480 5030
= 5520 5504
= 5030 1
+ 5414 5180
* 889 5523
+ 5416 5182
* 1231 5525
= 5526 1
* 889 5414
* 889 5180
+ 5528 5529
* 1231 5416
* 1231 5182
+ 5531 5532
= 5533 1
+ 5058 5529
+ 5079 5532
= 5536 5094
= 5532 1
* 112 4489
* 127 4500
= 5540 5206
refl 5539
law 5542
subst 5541 4489 5059 5349 5543
* 5175 288
* 5177 1
* 127 3427
= 5546 5547
spec 5190 889 5191
spec 5548 288 5549
* 5219 288
* 5221 884
= 5552 5197
refl 5551
law 5554
subst 5553 5219 5175 5226 5555
= 1 5552
* 5221 1
* 1231 5206
= 5558 5559
spec 5306 112 5307
spec 5560 288 5561
subst 5557 5551 5529 5562 5555
subst 5538 5551 5545 5556 5563
subst 5538 5545 5539 5550 5564
subst 5538 5539 5060 5544 5565
refl 5535
law 5567
subst 5537 5529 5060 5566 5568
+ 1 5532
= 5533 5570
= 5531 1
* 889 884
* 17 5573
* 1231 891
* 112 5575
= 5576 386
spec 5224 884 5225
refl 5574
law 5579
subst 5577 5573 5057 5578 5580
* 890 884
spec 5288 884 5289
* 5035 884
* 4991 891
= 5585 3116
refl 5584
law 5587
subst 5586 5035 890 5294 5588
= 1 5585
spec 5301 884 5308
subst 5590 5584 5528 5591 5588
subst 5572 5584 5582 5589 5592
subst 5572 5582 5574 5583 5593
subst 5572 5574 5058 5581 5594
refl 5530
law 5596
subst 5571 5528 5058 5595 5597
subst 5534 5535 5478 5569 5598
+ 5416 1
* 1231 5600
+ 5531 3427
= 5601 5602
* 1229 8
+ 5302 4037
= 5604 5605
all 5606
spec 74 889 1572
spec 5607 5414 5608
spec 5603 5180 5609
subst 5527 5530 5478 5599 5610
= 5030 3427
= 4622 1
+ 5414 4516
+ 5416 4621
= 5615 5600
refl 5614
law 5617
subst 5616 4516 5180 5200 5618
+ 1 4621
= 4622 5620
refl 4517
law 5622
subst 5621 4515 5414 5425 5623
subst 5613 5614 5523 5619 5624
refl 5518
law 5626
subst 5612 4517 5523 5625 5627
subst 5522 5524 5478 5611 5628
refl 5519
law 5630
subst 5521 5518 5478 5629 5631
+ 1 5030
= 5031 5633
* 4512 1231
= 5017 1
* 17 5059
+ 5637 5249
* 5638 1231
+ 5062 5378
* 5640 1229
= 5641 1
* 5637 1231
+ 5643 5377
* 5062 1229
* 5378 1229
+ 5645 5646
= 5647 1
+ 5056 5377
+ 5085 5646
= 5650 5092
refl 5649
law 5652
subst 5651 5377 5062 5383 5653
+ 1 5646
= 5647 5655
= 5645 1
* 5059 1231
* 17 5658
* 5061 1229
* 112 5660
= 5661 386
spec 5232 1231 5233
refl 5659
law 5664
subst 5662 5658 5055 5663 5665
* 5062 1
* 112 5230
= 5667 5668
spec 5257 5059 5258
spec 5669 1231 5670
subst 5657 5659 5056 5666 5671
refl 5644
law 5673
subst 5656 5643 5056 5672 5674
subst 5648 5649 5477 5654 5675
* 5640 1
+ 5667 5379
= 5677 5678
+ 5081 5
* 5680 1
* 5081 1
+ 5682 59
= 5681 5683
all 5684
spec 80 5637 1572
spec 5685 5249 5686
spec 5679 1231 5687
subst 5642 5644 5477 5676 5688
= 5017 3430
= 4618 1
+ 5249 5637
+ 5378 1
+ 1 5378
= 5693 5694
spec 15 5249 1572
spec 5695 5637 5696
+ 5249 4511
+ 5378 4617
= 5699 5693
= 4617 1
* 5059 17
* 5061 112
= 5703 1
* 288 890
= 5367 1
* 289 889
spec 5252 889 5259
* 5261 889
= 5384 3342
refl 5709
law 5711
subst 5710 5261 289 5266 5712
= 1 5384
spec 5273 889 5274
subst 5714 5709 5705 5715 5712
subst 5706 5709 5707 5713 5716
subst 5706 5707 5637 5708 5717
* 288 5035
* 884 4991
= 5720 3113
refl 5719
law 5722
subst 5721 5035 890 5294 5723
spec 5232 17 5233
subst 5704 5719 5705 5724 5725
subst 5704 5705 5637 5718 5726
* 1 112
= 4617 5728
refl 4511
law 5730
subst 5729 4489 5059 5349 5731
subst 5701 5702 5637 5727 5732
refl 5698
law 5734
subst 5700 4511 5637 5733 5735
+ 1 4617
= 4618 5737
refl 4512
law 5739
subst 5738 4510 5249 5389 5740
subst 5691 5698 5692 5736 5741
subst 5691 5692 5638 5697 5742
refl 5635
law 5744
subst 5690 4512 5638 5743 5745
subst 5636 5639 5477 5689 5746
+ 5635 5518
refl 5748
law 5749
subst 5634 5635 5477 5747 5750
subst 5053 5519 5479 5632 5751
subst 5053 5479 5065 5517 5752
subst 5053 5065 5068 5476 5753
subst 5046 5048 255 5052 5754
subst 5033 5036 262 5040 5755
subst 5019 4517 1 5029 5756
subst 4509 4512 5 5016 5757
subst 4503 3340 278 4507 5758
mp 4492 1572 5759
* 891 262
* 884 290
+ 5761 5762
= 1 5763
= 1 278
refl 127
law 5766
subst 5765 127 3343 1572 5767
+ 1 1248
= 5769 5763
+ 4618 3430
= 5771 5763
* 4622 1229
+ 4618 5773
+ 5761 3113
= 5774 5775
* 884 5042
+ 3232 5777
= 5774 5778
= 5774 1
* 17 5061
* 288 1231
* 112 5782
+ 5783 5249
+ 5781 5784
+ 5637 5785
* 884 5048
* 288 5036
+ 5787 5788
* 891 5070
+ 5790 5777
= 1 5791
= 5791 1
+ 5781 5249
+ 5637 5783
+ 5794 5795
* 112 5080
+ 5797 5378
* 884 1229
* 127 5799
+ 5062 5800
+ 5798 5801
= 5802 1
+ 5637 5784
+ 5781 5804
+ 5062 1
+ 5797 5806
+ 5797 1
+ 5062 5808
= 5807 5809
* 127 5129
+ 5811 8
+ 5811 1
+ 5 5813
= 5812 5814
all 5815
spec 34 5781 1572
spec 5816 5637 5817
spec 5810 5784 5818
+ 5249 5795
+ 5781 5820
+ 5378 5801
+ 5797 5822
= 5823 5808
= 5822 1
+ 5249 5783
+ 5637 5826
+ 5378 5800
+ 5062 5828
= 5829 5806
spec 5695 5783 5696
refl 5827
law 5832
subst 5830 5826 5784 5831 5833
+ 5378 5806
+ 5062 5693
= 5835 5836
* 278 889
+ 5838 8
+ 5838 1
+ 5 5840
= 5839 5841
all 5842
spec 34 5249 1572
spec 5843 5637 5844
spec 5837 5783 5845
subst 5825 5827 5804 5834 5846
refl 5821
law 5848
subst 5824 5820 5804 5847 5849
+ 5798 1
+ 5797 5693
= 5851 5852
+ 5811 5
+ 5854 1
= 5855 5812
all 5856
spec 23 5781 1572
spec 5857 5249 5858
spec 5853 5795 5859
subst 5803 5821 5805 5850 5860
subst 5803 5805 5786 5819 5861
+ 5794 5788
+ 5798 5777
= 5864 5851
= 5777 1
* 288 5361
* 884 5363
= 5868 1
* 288 5034
+ 5705 5870
* 884 5041
+ 5367 5872
= 5873 1
+ 5637 5870
+ 5062 5872
= 5876 5806
= 5872 1
* 5180 1231
spec 5185 1231 5192
* 4516 1231
* 4621 1229
= 5882 3430
refl 5881
law 5884
subst 5883 4516 5180 5200 5885
= 1 5882
spec 5208 1231 5214
subst 5887 5881 5870 5888 5885
subst 5878 5881 5879 5886 5889
subst 5878 5879 5783 5880 5890
refl 5875
law 5892
subst 5877 5870 5783 5891 5893
+ 1 5872
= 5873 5895
refl 5871
law 5897
subst 5896 5705 5637 5718 5898
subst 5874 5875 5795 5894 5899
* 884 5442
+ 5367 3113
= 5901 5902
* 891 8
+ 892 3232
= 5904 5905
all 5906
spec 74 288 1572
spec 5907 890 5908
spec 5903 5034 5909
subst 5869 5871 5795 5900 5910
= 5777 3113
refl 5788
law 5913
subst 5912 5036 5361 5466 5914
subst 5866 5867 5795 5911 5915
refl 5863
law 5917
subst 5865 5788 5795 5916 5918
+ 1 5777
= 5791 5920
= 5790 1
* 884 5159
* 891 5161
= 5924 1
* 884 5047
+ 5926 4510
* 891 5069
+ 5928 4616
= 5929 1
+ 5781 4510
+ 5797 4616
= 5932 5808
refl 5931
law 5934
subst 5933 4510 5249 5389 5935
+ 1 4616
= 5929 5937
= 5928 1
* 5414 1231
spec 5419 1231 5420
* 4515 1231
* 4620 1229
= 5943 3430
refl 5942
law 5945
subst 5944 4515 5414 5425 5946
= 1 5943
spec 5432 1231 5433
subst 5948 5942 5926 5949 5946
subst 5939 5942 5940 5947 5950
subst 5939 5940 5781 5941 5951
refl 5927
law 5953
subst 5938 5926 5781 5952 5954
subst 5930 5931 5794 5936 5955
* 891 5323
+ 5928 3232
= 5957 5958
spec 5449 5047 5450
spec 5959 112 5960
subst 5925 5927 5794 5956 5961
= 5790 3232
refl 5787
law 5964
subst 5963 5048 5159 5343 5965
subst 5922 5923 5794 5962 5966
refl 5789
law 5968
subst 5921 5787 5794 5967 5969
subst 5793 5863 5796 5919 5970
subst 5793 5796 5786 5862 5971
subst 5792 5789 5786 5972 5969
+ 5781 5783
+ 5638 5974
+ 5797 5800
+ 5640 5976
= 5977 1
+ 5249 5974
+ 5637 5979
+ 5378 5976
+ 5062 5981
= 5982 5806
= 5981 1
+ 5781 5826
+ 5797 5828
= 5986 5808
refl 5985
law 5988
subst 5987 5826 5784 5831 5989
+ 5378 5808
= 5991 5852
spec 5843 5781 5844
spec 5992 5783 5993
subst 5984 5985 5785 5990 5994
refl 5980
law 5996
subst 5983 5979 5785 5995 5997
+ 5640 1
= 5999 5836
+ 5680 1
+ 5081 8
= 6001 6002
all 6003
spec 23 5637 1572
spec 6004 5249 6005
spec 6000 5974 6006
subst 5978 5980 5786 5998 6007
* 4517 1231
+ 5638 6009
+ 5640 5773
= 6011 5999
= 5773 1
* 5523 1231
* 5525 1229
= 6015 1
+ 5940 5879
* 5416 1229
* 5182 1229
+ 6018 6019
= 6020 1
+ 5781 5879
+ 5797 6019
= 6023 5808
refl 6022
law 6025
subst 6024 5879 5783 5880 6026
+ 1 6019
= 6020 6028
refl 6017
law 6030
subst 6029 5940 5781 5941 6031
subst 6021 6022 5974 6027 6032
* 5525 1
+ 5417 5183
= 6034 6035
* 127 889
+ 6037 5
* 6038 1
* 6037 1
+ 6040 59
= 6039 6041
all 6042
spec 80 5414 1572
spec 6043 5180 6044
spec 6036 1231 6045
subst 6016 6017 5974 6033 6046
= 5773 3430
refl 6009
law 6049
subst 6048 4517 5523 5625 6050
subst 6013 6014 5974 6047 6051
refl 6010
law 6053
subst 6012 6009 5974 6052 6054
+ 1 5773
= 5774 6056
+ 4512 6009
refl 6058
law 6059
subst 6057 4512 5638 5743 6060
subst 5780 6010 5975 6055 6061
subst 5780 5975 5786 6008 6062
subst 5780 5786 5789 5973 6063
subst 5779 5048 255 5052 6064
subst 5776 5036 262 5040 6065
subst 5772 4517 1 5029 6066
subst 5770 4512 5 5016 6067
subst 5764 3343 127 5768 6068
mp 4496 5760 6069
intro 6070
intro 6071
mp 3669 1572 1572
intro 6073
intro 6074
mp 3671 1572 6075
intro 6076
dne 6077
mp 3669 6072 6078
intro 6079
mp 3668 1572 1572
intro 6081
intro 6082
mp 3671 1572 6083
intro 6084
dne 6085
mp 3668 6080 6086
intro 6087
mp 3672 1572 1572
intro 6089
intro 6090
mp 3674 1572 6091
intro 6092
dne 6093
mp 3672 6088 6094
intro 6095
mp 3667 1572 1572
intro 6097
intro 6098
mp 3674 1572 6099
intro 6100
dne 6101
mp 3667 6096 6102
intro 6103
mp 3675 6104 1572
mp 4499 1572 6105
intro 6106
gen 6107
mp 3677 1572 6108
intro 6109
dne 6110
mp 4488 1572 6111
intro 6112
gen 6113
mp 3680 4477 6114
intro 6115
dne 6116
intro 6117
mp 3118 1572 1572
intro 6119
intro 6120
mp 3120 1572 6121
intro 6122
dne 6123
mp 3118 6118 6124
intro 6125
mp 3115 1572 1572
intro 6127
intro 6128
mp 3120 1572 6129
intro 6130
dne 6131
mp 3115 6126 6132
intro 6133
mp 3121 1572 1572
intro 6135
intro 6136
mp 3123 1572 6137
intro 6138
dne 6139
mp 3121 6134 6140
intro 6141
mp 3112 1572 1572
intro 6143
intro 6144
mp 3123 1572 6145
intro 6146
dne 6147
mp 3112 6142 6148
intro 6149
mp 3124 6150 1572
mp 3602 1572 6151
intro 6152
gen 6153
mp 3126 1572 6154
intro 6155
dne 6156
mp 3591 1572 6157
intro 6158
gen 6159
mp 3129 3580 6160
intro 6161
dne 6162
intro 6163
intro 6164
gen 6165
gen 6166
gen 6167
gen 6168
intro 6169
gen 6170
mp 1713 3088 6171
intro 6172
gen 6173
gen 6174
gen 6175
gen 6176
gen 6177
mp 1571 1576 6178
intro 6179
imp 1581 1268
all 6181
all 6182
all 6183
imp 6184 1620
imp 6185 89
imp 6186 89
imp 248 6187
imp 6188 89
imp 6189 89
imp 232 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
= 934 1588
imp 6205 89
all 6206
imp 6207 89
+ 1593 255
= 127 6209
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 6208 6214
imp 6215 89
= 951 1603
imp 6217 89
all 6218
imp 6219 89
+ 1608 278
= 17 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 6220 6226
imp 6227 89
imp 6228 89
imp 6216 6229
imp 6230 89
imp 6231 89
imp 6184 6232
imp 6233 89
imp 6234 89
imp 248 6235
imp 6236 89
imp 6237 89
imp 232 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 6252 1408
imp 6204 6253
all 6254
all 6255
all 6256
all 6257
imp 1414 6258
all 6259
+ 5047 5397
s 6261
+ 6262 1
= 6263 297
imp 6264 89
all 6265
imp 6266 89
+ 302 6261
= 262 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 6267 6273
imp 6274 89
+ 17 3338
s 6276
+ 6277 1
= 6278 316
imp 6279 89
all 6280
imp 6281 89
+ 321 6276
= 278 6283
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 6282 6288
imp 6289 89
imp 6290 89
imp 6275 6291
imp 6292 89
imp 287 6293
imp 271 6294
imp 254 6295
all 6296
all 6297
all 6298
imp 6299 1783
imp 6300 89
imp 6301 89
imp 248 6302
imp 6303 89
imp 6304 89
imp 232 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6299 1148
imp 6320 89
imp 6321 89
imp 248 6322
imp 6323 89
imp 6324 89
imp 232 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 1408
imp 6319 6340
all 6341
all 6342
all 6343
all 6344
ind 1414
= 127 1
imp 254 1268
all 6348
all 6349
all 6350
= 1367 219
imp 6352 89
all 6353
imp 6354 89
+ 224 262
= 127 6356
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 6355 6361
imp 6362 89
imp 6363 1145
imp 6364 89
imp 6365 89
imp 6351 6366
imp 6367 89
imp 6368 89
imp 248 6369
imp 6370 89
imp 6371 89
imp 232 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
= 17 51
imp 6387 192
imp 6388 89
imp 6386 6389
* 17 1482
+ 6391 5302
s 6392
+ 6393 1
= 6394 297
imp 6395 89
all 6396
imp 6397 89
+ 302 6392
= 262 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 6398 6404
imp 6405 89
+ 17 3553
s 6407
+ 6408 1
= 6409 316
imp 6410 89
all 6411
imp 6412 89
+ 321 6407
= 278 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6413 6419
imp 6420 89
imp 6421 89
imp 6406 6422
imp 6423 89
imp 287 6424
imp 271 6425
imp 254 6426
all 6427
all 6428
all 6429
imp 6430 1148
imp 6431 89
imp 6432 89
imp 248 6433
imp 6434 89
imp 6435 89
imp 232 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6450 1171
all 6451
+ 1714 1080
s 6453
+ 6454 1
= 6455 297
imp 6456 89
all 6457
imp 6458 89
+ 302 6453
= 262 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 6459 6465
imp 6466 89
imp 6467 1747
imp 6468 89
imp 287 6469
imp 271 6470
imp 254 6471
all 6472
all 6473
all 6474
imp 6475 1148
imp 6476 89
imp 6477 89
imp 248 6478
imp 6479 89
imp 6480 89
imp 232 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 1171
all 6496
all 6497
spec 1175 278 1572
spec 6498 127 6499
spec 6452 5 6500
spec 6390 1 6501
mp 6339 6502 1572
mp 1169 1572 1572
intro 6504
intro 6505
mp 1170 6503 6506
intro 6507
dne 6508
subst 4513 5 51 6509 5015
imp 6351 1915
imp 6511 89
imp 6512 89
imp 248 6513
imp 6514 89
imp 6515 89
imp 232 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 1938
spec 6452 112 6500
spec 6531 17 6532
mp 6319 6533 1572
mp 1895 6534 2077
intro 6535
dne 6536
subst 6347 51 5 6510 6537
mp 1404 1572 6538
= 112 1
mp 191 1572 1572
intro 6541
intro 6542
mp 1170 6503 6543
intro 6544
dne 6545
subst 5020 1 0 6546 5028
mp 1895 6534 2091
intro 6548
dne 6549
subst 6540 0 1 6547 6550
mp 1405 6539 6551
intro 6552
intro 6553
intro 6554
gen 6555
gen 6556
gen 6557
gen 6558
mp 6345 6346 6559
* 5 290
* 262 1
+ 6561 6562
= 278 6563
+ 5 2120
= 127 6565
imp 6566 89
imp 6564 6567
imp 6568 89
imp 6569 89
imp 2254 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
all 6576
imp 3133 6426
all 6578
all 6579
all 6580
imp 6581 3172
imp 6582 89
imp 6583 89
imp 248 6584
imp 6585 89
imp 6586 89
imp 232 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 2262 3211
imp 6602 89
imp 6603 89
imp 248 6604
imp 6605 89
imp 6606 89
imp 232 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
+ 311 2119
= 255 6622
* 1 288
+ 5 6624
= 17 6625
imp 6626 89
imp 6623 6627
imp 6628 89
imp 6629 89
imp 6621 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6601 6638
imp 3254 1751
all 6640
all 6641
all 6642
imp 6643 3293
imp 6644 89
imp 6645 89
imp 248 6646
imp 6647 89
imp 6648 89
imp 232 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
* 5 884
* 288 1
+ 6664 6665
= 112 6666
+ 5 5197
= 17 6668
imp 6669 89
imp 6667 6670
imp 6671 89
imp 6672 89
imp 2481 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6663 6681
all 6682
imp 995 1457
all 6684
all 6685
all 6686
imp 6687 1204
imp 6688 89
imp 6689 89
imp 248 6690
imp 6691 89
imp 6692 89
imp 232 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 1228 2508
all 6708
all 6709
all 6710
imp 6711 1307
imp 6712 89
imp 6713 89
imp 248 6714
imp 6715 89
imp 6716 89
imp 232 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
= 112 3114
= 17 3117
imp 6733 89
imp 6732 6734
imp 6735 89
imp 6736 89
imp 6731 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 6707 6745
all 6746
all 6747
+ 1941 892
s 6749
+ 6750 1
= 6751 297
imp 6752 89
all 6753
imp 6754 89
+ 302 6749
= 262 6756
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
imp 6755 6761
imp 6762 89
imp 6763 1974
imp 6764 89
imp 287 6765
imp 271 6766
imp 995 6767
all 6768
all 6769
all 6770
imp 6771 1204
imp 6772 89
imp 6773 89
imp 248 6774
imp 6775 89
imp 6776 89
imp 232 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
+ 2628 1232
s 6792
+ 6793 1
= 6794 297
imp 6795 89
all 6796
imp 6797 89
+ 302 6792
= 262 6799
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 6798 6804
imp 6805 89
imp 6806 2661
imp 6807 89
imp 287 6808
imp 271 6809
imp 1228 6810
all 6811
all 6812
all 6813
imp 6814 1307
imp 6815 89
imp 6816 89
imp 248 6817
imp 6818 89
imp 6819 89
imp 232 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
+ 908 1329
= 112 6835
imp 6836 3238
imp 6837 89
imp 6838 89
imp 6834 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6791 6847
all 6848
all 6849
all 6850
spec 1351 255 1572
spec 6851 278 6852
spec 6748 127 6853
spec 6683 112 6854
spec 6639 17 6855
mp 6204 6856 1572
= 127 17
imp 1404 89
imp 6858 6859
imp 6860 89
= 278 112
imp 6858 89
imp 6862 6863
imp 6864 89
= 278 6666
= 127 6668
imp 6867 89
imp 6866 6868
imp 6869 89
imp 6870 89
imp 2481 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
= 1354 3261
imp 6879 89
all 6880
imp 6881 89
+ 3266 290
= 127 6883
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
imp 6882 6888
imp 6889 89
= 1367 3276
imp 6891 89
all 6892
imp 6893 89
+ 3281 262
= 17 6895
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 6894 6900
imp 6901 89
imp 6902 89
imp 6890 6903
imp 6904 89
imp 6905 89
imp 6643 6906
imp 6907 89
imp 6908 89
imp 248 6909
imp 6910 89
imp 6911 89
imp 232 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
= 250 2670
imp 6927 89
all 6928
imp 6929 89
imp 6930 1457
all 6931
all 6932
all 6933
s 1577
* 6935 112
s 6936
= 1900 6937
imp 6938 89
all 6939
imp 6940 89
* 1 6937
+ 6942 288
= 127 6943
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 6941 6948
imp 6949 89
* 6935 5
s 6951
= 951 6952
imp 6953 89
all 6954
imp 6955 89
* 1 6952
+ 6957 278
= 17 6958
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
imp 6956 6963
imp 6964 89
imp 6965 89
imp 6950 6966
imp 6967 89
imp 6968 89
imp 6934 6969
imp 6970 89
imp 6971 89
imp 248 6972
imp 6973 89
imp 6974 89
imp 232 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
= 255 3114
imp 6990 6734
imp 6991 89
imp 6992 89
imp 2615 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 6989 7001
= 250 4704
imp 7003 89
all 7004
imp 7005 89
imp 7006 1978
all 7007
all 7008
all 7009
s 2379
* 7011 112
s 7012
= 934 7013
imp 7014 89
all 7015
imp 7016 89
* 1 7013
+ 7018 255
= 127 7019
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 7017 7024
imp 7025 89
* 7011 5
s 7027
= 951 7028
imp 7029 89
all 7030
imp 7031 89
* 1 7028
+ 7033 278
= 17 7034
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
imp 7032 7039
imp 7040 89
imp 7041 89
imp 7026 7042
imp 7043 89
imp 7044 89
imp 7010 7045
imp 7046 89
imp 7047 89
imp 248 7048
imp 7049 89
imp 7050 89
imp 232 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
= 112 3233
imp 7066 3238
imp 7067 89
imp 7068 89
imp 2772 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 7065 7077
all 7078
imp 995 2508
all 7080
all 7081
all 7082
imp 7083 1204
imp 7084 89
imp 7085 89
imp 248 7086
imp 7087 89
imp 7088 89
imp 232 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 2860 3348
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7103 7111
all 7112
all 7113
+ 2628 892
s 7115
+ 7116 1
= 7117 297
imp 7118 89
all 7119
imp 7120 89
+ 302 7115
= 262 7122
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
imp 7121 7127
imp 7128 89
imp 7129 2661
imp 7130 89
imp 287 7131
imp 271 7132
imp 995 7133
all 7134
all 7135
all 7136
imp 7137 1204
imp 7138 89
imp 7139 89
imp 248 7140
imp 7141 89
imp 7142 89
imp 232 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
+ 1248 1329
= 112 7158
imp 7159 3433
imp 7160 89
imp 7161 89
imp 2948 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7157 7170
all 7171
all 7172
all 7173
spec 1351 290 1572
spec 7174 262 7175
spec 7114 255 7176
spec 7079 112 7177
spec 7002 17 7178
mp 6926 7179 1572
= 255 127
imp 6862 89
imp 7181 7182
imp 7183 89
= 262 278
imp 7181 89
imp 7185 7186
imp 7187 89
= 290 1
+ 5249 5261
+ 5378 4510
= 7191 1
subst 4504 278 6666 1572 4506
+ 3116 4510
= 7194 1081
imp 2512 4560
imp 7196 89
imp 7197 89
imp 248 7198
imp 7199 89
imp 7200 89
imp 232 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
= 1367 2515
imp 7216 89
all 7217
imp 7218 89
+ 2520 262
= 127 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7219 7225
imp 7226 89
imp 7227 2592
imp 7228 89
imp 7229 89
imp 2512 7230
imp 7231 89
imp 7232 89
imp 248 7233
imp 7234 89
imp 7235 89
imp 232 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 6540 89
imp 6858 7251
imp 7252 89
imp 7250 7253
imp 7215 7254
imp 2669 4660
imp 7256 89
imp 7257 89
imp 248 7258
imp 7259 89
imp 7260 89
imp 232 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
= 278 5
imp 6347 89
imp 7276 7277
imp 7278 89
imp 2772 7279
imp 7275 7280
all 7281
imp 4699 2816
all 7283
all 7284
all 7285
imp 7286 4738
imp 7287 89
imp 7288 89
imp 248 7289
imp 7290 89
imp 7291 89
imp 232 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
= 934 4706
imp 7307 89
all 7308
imp 7309 89
+ 4711 255
= 127 7311
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
imp 7310 7316
imp 7317 89
= 951 4721
imp 7319 89
all 7320
imp 7321 89
+ 4726 278
= 17 7323
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 7322 7328
imp 7329 89
imp 7330 89
imp 7318 7331
imp 7332 89
imp 7333 89
imp 7286 7334
imp 7335 89
imp 7336 89
imp 248 7337
imp 7338 89
imp 7339 89
imp 232 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
= 255 5
imp 7355 1406
imp 7356 89
imp 7354 7357
imp 7306 7358
all 7359
all 7360
imp 4841 3402
all 7362
all 7363
all 7364
imp 7365 4900
imp 7366 89
imp 7367 89
imp 248 7368
imp 7369 89
imp 7370 89
imp 232 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
= 934 4868
imp 7386 89
all 7387
imp 7388 89
+ 4873 255
= 127 7390
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
imp 7389 7395
imp 7396 89
= 951 4883
imp 7398 89
all 7399
imp 7400 89
+ 4888 278
= 17 7402
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
imp 7401 7407
imp 7408 89
imp 7409 89
imp 7397 7410
imp 7411 89
imp 7412 89
imp 7365 7413
imp 7414 89
imp 7415 89
imp 248 7416
imp 7417 89
imp 7418 89
imp 232 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 7433 1408
imp 7385 7434
all 7435
all 7436
all 7437
spec 7438 112 1572
spec 7361 17 7439
spec 7282 5 7440
spec 7255 1 7441
mp 2433 7442 1572
mp 2481 7443 1572
mp 1404 1572 1572
intro 7445
intro 7446
mp 1407 7444 7447
intro 7448
dne 7449
subst 1891 112 5 7450 2082
+ 1079 3113
= 7452 1081
mp 1405 1572 1572
intro 7454
intro 7455
mp 1407 7444 7456
intro 7457
dne 7458
subst 2088 17 1 7459 2096
refl 6666
law 7461
subst 7453 1 17 7460 7462
subst 7195 5 112 7451 7463
subst 7192 6666 278 7193 7464
subst 7189 7190 278 7465 1572
mp 7185 1572 7466
= 262 1
+ 112 5414
+ 127 5416
= 7470 1
subst 5765 127 6668 1572 5767
+ 1 5416
= 7473 1097
+ 17 3116
= 7475 1097
refl 6668
law 7477
subst 7476 1 17 7460 7478
subst 7474 5 112 7451 7479
subst 7471 6668 127 7472 7480
subst 7468 7469 127 7481 1572
mp 7181 7467 7482
intro 7483
intro 7484
mp 6867 1572 1572
intro 7486
intro 7487
mp 6869 1572 7488
intro 7489
dne 7490
mp 6867 7485 7491
intro 7492
mp 6866 1572 1572
intro 7494
intro 7495
mp 6869 1572 7496
intro 7497
dne 7498
mp 6866 7493 7499
intro 7500
mp 6870 1572 1572
intro 7502
intro 7503
mp 6872 1572 7504
intro 7505
dne 7506
mp 6870 7501 7507
intro 7508
mp 2481 1572 1572
intro 7510
intro 7511
mp 6872 1572 7512
intro 7513
dne 7514
mp 2481 7509 7515
intro 7516
mp 6873 7517 1572
mp 7188 1572 7518
intro 7519
gen 7520
mp 6875 1572 7521
intro 7522
dne 7523
mp 7184 1572 7524
intro 7525
gen 7526
mp 6878 7180 7527
intro 7528
dne 7529
intro 7530
mp 6566 1572 1572
intro 7532
intro 7533
mp 6568 1572 7534
intro 7535
dne 7536
mp 6566 7531 7537
intro 7538
mp 6564 1572 1572
intro 7540
intro 7541
mp 6568 1572 7542
intro 7543
dne 7544
mp 6564 7539 7545
intro 7546
mp 6569 1572 1572
intro 7548
intro 7549
mp 6571 1572 7550
intro 7551
dne 7552
mp 6569 7547 7553
intro 7554
mp 2254 1572 1572
intro 7556
intro 7557
mp 6571 1572 7558
intro 7559
dne 7560
mp 2254 7555 7561
intro 7562
mp 6572 7563 1572
mp 6865 1572 7564
intro 7565
gen 7566
mp 6574 1572 7567
intro 7568
dne 7569
mp 6861 1572 7570
intro 7571
gen 7572
mp 6577 6857 7573
intro 7574
dne 7575
intro 7576
intro 7577
gen 7578
gen 7579
gen 7580
gen 7581
intro 7582
gen 7583
mp 6260 6560 7584
gen 7585
gen 7586
mp 1417 6180 7587
intro 7588
= 250 1231
imp 7590 89
all 7591
imp 7592 89
imp 7593 6426
all 7594
all 7595
all 7596
* 991 112
s 7598
= 934 7599
imp 7600 89
all 7601
imp 7602 89
* 1 7599
+ 7604 255
= 127 7605
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
imp 7603 7610
imp 7611 89
* 991 5
s 7613
= 951 7614
imp 7615 89
all 7616
imp 7617 89
* 1 7614
+ 7619 278
= 17 7620
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
imp 7618 7625
imp 7626 89
imp 7627 89
imp 7612 7628
imp 7629 89
imp 7630 89
imp 7597 7631
imp 7632 89
imp 7633 89
imp 248 7634
imp 7635 89
imp 7636 89
imp 232 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
* 5 262
+ 7652 1887
= 127 7653
* 1 262
+ 5 7655
= 112 7656
imp 7657 89
imp 7654 7658
imp 7659 89
imp 7660 89
imp 7651 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 6577 89
= 278 6625
imp 7671 89
imp 6623 7672
imp 7673 89
imp 7674 89
imp 6621 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
= 262 6666
= 255 6668
imp 7685 89
imp 7684 7686
imp 7687 89
imp 7688 89
imp 2481 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
* 1353 127
s 7698
= 7 7699
imp 7700 89
all 7701
imp 7702 89
* 1 7699
+ 7704 5
= 278 7705
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 7703 7710
imp 7711 89
imp 7712 89
all 7713
= 7 527
imp 7715 89
all 7716
imp 7717 89
* 1 527
+ 7719 5
= 255 7720
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
imp 7718 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
= 262 465
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
imp 454 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
all 7740
spec 482 112 1572
spec 7741 17 7742
spec 7730 255 7743
= 290 3114
= 262 3117
imp 7746 89
imp 7745 7747
imp 7748 89
imp 7749 89
imp 2615 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
= 7 1275
imp 7759 89
all 7760
imp 7761 89
+ 1280 5
= 127 7763
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
imp 7762 7768
imp 7769 89
imp 7770 89
all 7771
imp 873 89
all 7773
imp 7774 89
= 255 465
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
imp 454 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
all 7785
spec 482 17 1572
spec 7786 5 7787
spec 7775 262 7788
= 288 3233
= 290 3236
imp 7791 89
imp 7790 7792
imp 7793 89
imp 7794 89
imp 2772 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
= 290 7452
= 262 7475
imp 7805 89
imp 7804 7806
imp 7807 89
imp 7808 89
imp 7250 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
spec 7801 5 1572
spec 7812 1 1572
= 288 225
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
imp 223 7821
imp 7822 89
= 889 264
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 261 7828
imp 7829 89
= 889 1429
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
imp 1428 7835
imp 7836 89
imp 7837 1453
imp 7838 89
imp 287 7839
imp 7830 7840
imp 2258 7841
all 7842
all 7843
all 7844
= 951 2264
imp 7846 89
all 7847
imp 7848 89
+ 2269 278
= 288 7850
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
imp 7849 7855
imp 7856 89
= 703 2279
imp 7858 89
all 7859
imp 7860 89
+ 2284 127
= 17 7862
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
imp 7861 7867
imp 7868 89
imp 7869 89
imp 7857 7870
imp 7871 89
imp 7872 89
imp 7845 7873
imp 7874 89
imp 7875 89
imp 248 7876
imp 7877 89
imp 7878 89
imp 7823 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
spec 2479 278 1572
* 51 262
s 7892
= 217 7893
imp 7894 89
all 7895
imp 7896 89
* 1 7893
+ 7898 51
= 290 7899
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
imp 7897 7904
imp 7905 89
* 249 884
s 7907
= 169 7908
imp 7909 89
all 7910
imp 7911 89
* 1 7908
+ 7913 17
= 891 7914
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
imp 7912 7919
imp 7920 89
* 295 884
s 7922
= 1718 7923
imp 7924 89
all 7925
imp 7926 89
* 1 7923
+ 7928 1716
= 891 7929
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
imp 7927 7934
imp 7935 89
imp 7936 1747
imp 7937 89
imp 287 7938
imp 7921 7939
imp 2146 7940
all 7941
all 7942
all 7943
* 2152 262
s 7945
= 703 7946
imp 7947 89
all 7948
imp 7949 89
* 1 7946
+ 7951 127
= 290 7952
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
imp 7950 7957
imp 7958 89
= 250 2169
imp 7960 89
all 7961
imp 7962 89
+ 2174 112
= 17 7964
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
imp 7963 7969
imp 7970 89
imp 7971 89
imp 7959 7972
imp 7973 89
imp 7974 89
imp 7944 7975
imp 7976 89
imp 7977 89
imp 248 7978
imp 7979 89
imp 7980 89
imp 7906 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
spec 7888 127 1572
* 51 255
s 7991
= 217 7992
imp 7993 89
all 7994
imp 7995 89
* 1 7992
+ 7997 51
= 262 7998
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
imp 7996 8003
imp 8004 89
= 278 241
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
imp 239 8010
imp 8011 89
* 249 288
s 8013
= 169 8014
imp 8015 89
all 8016
imp 8017 89
* 1 8014
+ 8019 17
= 884 8020
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 8018 8025
imp 8026 89
= 290 280
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
imp 277 8032
imp 8033 89
* 295 288
s 8035
= 6394 8036
imp 8037 89
all 8038
imp 8039 89
* 1 8036
+ 8041 6392
= 884 8042
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 8040 8047
imp 8048 89
= 290 6414
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
imp 6413 8054
imp 8055 89
imp 8056 89
imp 8049 8057
imp 8058 89
imp 8034 8059
imp 8027 8060
imp 7593 8061
all 8062
all 8063
all 8064
* 991 255
s 8066
= 250 8067
imp 8068 89
all 8069
imp 8070 89
* 1 8067
+ 8072 112
= 262 8073
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
imp 8071 8078
imp 8079 89
= 169 7614
imp 8081 89
all 8082
imp 8083 89
+ 7619 17
= 278 8085
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
imp 8084 8090
imp 8091 89
imp 8092 89
imp 8080 8093
imp 8094 89
imp 8095 89
imp 8065 8096
imp 8097 89
imp 8098 89
imp 8012 8099
imp 8100 89
imp 8101 89
imp 8005 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
spec 7987 112 1572
* 51 278
s 8109
= 217 8110
imp 8111 89
all 8112
imp 8113 89
* 1 8110
+ 8115 51
= 255 8116
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
imp 8114 8121
imp 8122 89
= 233 219
imp 8124 89
all 8125
imp 8126 89
+ 224 0
= 127 8128
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 8127 8133
imp 8134 89
* 249 290
s 8136
= 169 8137
imp 8138 89
all 8139
imp 8140 89
* 1 8137
+ 8142 17
= 288 8143
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
imp 8141 8148
imp 8149 89
= 7 257
imp 8151 89
all 8152
imp 8153 89
+ 263 5
= 262 8155
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
imp 8154 8160
imp 8161 89
* 295 290
s 8163
= 1235 8164
imp 8165 89
all 8166
imp 8167 89
* 1 8164
+ 8169 1233
= 288 8170
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 8168 8175
imp 8176 89
= 1251 297
imp 8178 89
all 8179
imp 8180 89
+ 302 1249
= 262 8182
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
imp 8181 8187
imp 8188 89
imp 8189 89
imp 8177 8190
imp 8191 89
imp 8162 8192
imp 8150 8193
imp 1228 8194
all 8195
all 8196
all 8197
* 1273 278
s 8199
= 169 8200
imp 8201 89
all 8202
imp 8203 89
* 1 8200
+ 8205 17
= 255 8206
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
imp 8204 8211
imp 8212 89
imp 8213 7771
imp 8214 89
imp 8215 89
imp 8198 8216
imp 8217 89
imp 8218 89
imp 8135 8219
imp 8220 89
imp 8221 89
imp 8123 8222
imp 8223 89
spec 8105 17 1572
mp 8123 1572 1572
mp 8135 1572 1572
= 703 2379
imp 8228 89
all 8229
imp 8230 89
* 702 288
s 8232
= 250 8233
imp 8234 89
all 8235
imp 8236 89
* 1 8233
+ 8238 112
= 884 8239
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
imp 8237 8244
imp 8245 89
* 702 262
s 8247
= 7 8248
imp 8249 89
all 8250
imp 8251 89
* 1 8248
+ 8253 5
= 290 8254
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
imp 8252 8259
imp 8260 89
* 112 1482
+ 8262 5302
s 8263
+ 8264 1
s 702
* 8266 288
s 8267
= 8265 8268
imp 8269 89
all 8270
imp 8271 89
* 1 8268
+ 8273 8263
= 884 8274
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
imp 8272 8279
imp 8280 89
+ 112 3553
s 8282
+ 8283 1
* 8266 262
s 8285
= 8284 8286
imp 8287 89
all 8288
imp 8289 89
* 1 8286
+ 8291 8282
= 290 8292
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
imp 8290 8297
imp 8298 89
imp 8299 89
imp 8281 8300
imp 8301 89
imp 8261 8302
imp 8246 8303
imp 8231 8304
= 951 2513
imp 8306 89
all 8307
imp 8308 89
* 704 884
s 8310
= 169 8311
imp 8312 89
all 8313
imp 8314 89
* 1 8311
+ 8316 17
= 891 8317
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
imp 8315 8322
imp 8323 89
* 704 290
s 8325
= 7 8326
imp 8327 89
all 8328
imp 8329 89
* 1 8326
+ 8331 5
= 288 8332
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
imp 8330 8337
imp 8338 89
s 704
* 8340 884
s 8341
= 1718 8342
imp 8343 89
all 8344
imp 8345 89
* 1 8342
+ 8347 1716
= 891 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8346 8353
imp 8354 89
* 8340 290
s 8356
= 1734 8357
imp 8358 89
all 8359
imp 8360 89
* 1 8357
+ 8362 1732
= 288 8363
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
imp 8361 8368
imp 8369 89
imp 8370 89
imp 8355 8371
imp 8372 89
imp 8339 8373
imp 8324 8374
imp 8309 8375
all 8376
* 249 891
s 8378
= 169 8379
imp 8380 89
all 8381
imp 8382 89
* 1 8379
+ 8384 17
= 889 8385
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 8383 8390
imp 8391 89
= 7 8014
imp 8393 89
all 8394
imp 8395 89
+ 8019 5
= 884 8397
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
imp 8396 8402
imp 8403 89
* 295 891
s 8405
= 1424 8406
imp 8407 89
all 8408
imp 8409 89
* 1 8406
+ 8411 1422
= 889 8412
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
imp 8410 8417
imp 8418 89
= 1440 8036
imp 8420 89
all 8421
imp 8422 89
+ 8041 1438
= 884 8424
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
imp 8423 8429
imp 8430 89
imp 8431 89
imp 8419 8432
imp 8433 89
imp 8404 8434
imp 8392 8435
imp 6930 8436
all 8437
all 8438
spec 8439 17 1572
spec 8377 5 8440
spec 8305 1 8441
+ 889 1
= 8443 1577
imp 8444 89
all 8445
imp 8446 89
= 703 1231
imp 8448 89
all 8449
imp 8450 89
+ 1231 1
= 8452 5
imp 8453 89
all 8454
imp 8455 89
= 703 5
imp 8457 89
all 8458
imp 8459 89
imp 8456 8460
imp 8451 8461
= 951 17
imp 8463 89
all 8464
imp 8465 89
= 951 5
imp 8467 89
all 8468
imp 8469 89
imp 108 8470
imp 8466 8471
all 8472
spec 125 168 1572
spec 8473 891 8474
spec 8462 2152 8475
mp 1228 8476 1572
spec 102 891 1572
mp 8447 8477 8478
mp 1581 8442 8479
mp 8150 8480 1572
mp 8162 8481 1572
intro 8482
intro 8483
intro 8484
gen 8485
gen 8486
gen 8487
mp 8198 1572 8488
mp 8213 1572 1572
mp 7770 8490 1572
intro 8491
mp 8215 8489 8492
intro 8493
mp 8218 8227 8494
intro 8495
mp 8221 8226 8496
intro 8497
mp 8224 8225 8498
intro 8499
mp 8107 8108 8500
intro 8501
mp 7989 7990 8502
intro 8503
mp 7890 7891 8504
intro 8505
mp 2481 1572 8506
* 1586 278
s 8508
= 1083 8509
imp 8510 89
all 8511
imp 8512 89
* 1 8509
+ 8514 1081
= 255 8515
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
imp 8513 8520
imp 8521 89
= 1354 8509
imp 8523 89
all 8524
imp 8525 89
+ 8514 290
= 255 8527
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
imp 8526 8532
imp 8533 89
* 3138 255
s 8535
= 1900 8536
imp 8537 89
all 8538
imp 8539 89
* 1 8536
+ 8541 288
= 262 8542
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
imp 8540 8547
imp 8548 89
= 7 8536
imp 8550 89
all 8551
imp 8552 89
+ 8541 5
= 262 8554
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
imp 8553 8559
imp 8560 89
imp 8561 7189
imp 8549 8562
* 3259 262
s 8564
= 169 8565
imp 8566 89
all 8567
imp 8568 89
* 1 8565
+ 8570 17
= 290 8571
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
imp 8569 8576
imp 8577 89
= 7 8565
imp 8579 89
all 8580
imp 8581 89
+ 8570 5
= 290 8583
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
imp 8582 8588
imp 8589 89
imp 8590 104
imp 8578 8591
all 8592
= 7 8137
imp 8594 89
all 8595
imp 8596 89
+ 8142 5
= 288 8598
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
imp 8597 8603
imp 8604 89
imp 8605 104
imp 8150 8606
all 8607
all 8608
= 884 605
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
imp 604 8614
imp 8615 89
= 884 280
imp 8617 89
all 8618
imp 8619 89
imp 8620 89
imp 277 8621
imp 8622 89
imp 8623 104
imp 8616 8624
all 8625
all 8626
all 8627
spec 759 278 1572
spec 8628 127 8629
spec 8609 1353 8630
spec 8593 262 8631
spec 8563 6666 8632
mp 8534 8633 1572
= 1099 1588
imp 8635 89
all 8636
imp 8637 89
+ 1593 1097
= 127 8639
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
imp 8638 8644
imp 8645 89
imp 8646 89
imp 8522 8647
= 1900 1273
imp 8649 89
all 8650
imp 8651 89
= 2151 991
imp 8653 89
all 8654
imp 8655 89
* 991 127
s 8657
= 7 8658
imp 8659 89
all 8660
imp 8661 89
* 1 8658
+ 8663 5
= 278 8664
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
imp 8662 8669
imp 8670 89
+ 5175 892
s 8672
+ 8673 1
= 8674 8536
imp 8675 89
all 8676
imp 8677 89
+ 8541 8672
= 262 8679
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
imp 8678 8684
imp 8685 89
+ 112 908
s 8687
+ 8688 1
* 3138 127
s 8690
= 8689 8691
imp 8692 89
all 8693
imp 8694 89
* 1 8691
+ 8696 8687
= 278 8697
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
imp 8695 8702
imp 8703 89
imp 8704 89
imp 8686 8705
imp 8706 89
imp 8671 8707
imp 8080 8708
imp 8656 8709
= 2317 2152
imp 8711 89
all 8712
imp 8713 89
= 169 7946
imp 8715 89
all 8716
imp 8717 89
+ 7951 17
= 290 8719
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 8718 8724
imp 8725 89
* 2152 278
s 8727
= 7 8728
imp 8729 89
all 8730
imp 8731 89
* 1 8728
+ 8733 5
= 255 8734
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
imp 8732 8739
imp 8740 89
= 6263 8565
imp 8742 89
all 8743
imp 8744 89
+ 8570 6261
= 290 8746
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
imp 8745 8751
imp 8752 89
* 3259 278
s 8754
= 6278 8755
imp 8756 89
all 8757
imp 8758 89
* 1 8755
+ 8760 6276
= 255 8761
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
imp 8759 8766
imp 8767 89
imp 8768 89
imp 8753 8769
imp 8770 89
imp 8741 8771
imp 8726 8772
imp 8714 8773
all 8774
imp 1581 8194
all 8776
all 8777
spec 8778 290 1572
spec 8775 5 8779
spec 8710 1 8780
spec 92 1353 1572
mp 8652 8781 8782
mp 8213 8783 1572
mp 7770 8784 1572
mp 8522 1572 1572
intro 8786
intro 8787
mp 8648 8785 8788
intro 8789
dne 8790
mp 8522 8634 8791
mp 7684 1572 8792
= 1367 1588
imp 8794 89
all 8795
imp 8796 89
+ 1593 262
= 127 8798
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
imp 8797 8803
imp 8804 89
= 1354 8691
imp 8806 89
all 8807
imp 8808 89
+ 8696 290
= 278 8810
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 8809 8815
imp 8816 89
= 7 8691
imp 8818 89
all 8819
imp 8820 89
+ 8696 5
= 278 8822
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
imp 8821 8827
imp 8828 89
imp 8829 7468
imp 8817 8830
= 169 8755
imp 8832 89
all 8833
imp 8834 89
+ 8760 17
= 255 8836
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 8835 8841
imp 8842 89
= 7 8755
imp 8844 89
all 8845
imp 8846 89
+ 8760 5
= 255 8848
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
imp 8847 8853
imp 8854 89
imp 8855 104
imp 8843 8856
all 8857
imp 8162 104
imp 271 8859
all 8860
all 8861
= 290 605
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
imp 604 8867
imp 8868 89
imp 8034 104
imp 8869 8870
all 8871
all 8872
all 8873
spec 759 112 1572
spec 8874 17 8875
spec 8862 1353 8876
spec 8858 255 8877
spec 8831 6668 8878
mp 8805 8879 1572
mp 8646 1572 1572
intro 8881
intro 8882
mp 8648 8785 8883
intro 8884
dne 8885
mp 8646 8880 8886
mp 7685 8793 8887
intro 8888
mp 7688 8507 8889
intro 8890
mp 7691 7816 8891
intro 8892
mp 7814 7815 8893
intro 8894
mp 7803 1572 8895
intro 8896
gen 8897
mp 7772 7789 8898
intro 8899
dne 8900
mp 7758 1572 8901
intro 8902
gen 8903
mp 7714 7744 8904
intro 8905
dne 8906
intro 8907
mp 1200 1572 1572
intro 8909
intro 8910
mp 1202 1572 8911
intro 8912
dne 8913
mp 1200 8908 8914
intro 8915
mp 1188 1572 1572
intro 8917
intro 8918
mp 1202 1572 8919
intro 8920
dne 8921
mp 1188 8916 8922
intro 8923
mp 1203 1572 1572
intro 8925
intro 8926
mp 1205 1572 8927
intro 8928
dne 8929
mp 1203 8924 8930
intro 8931
mp 999 1572 1572
intro 8933
intro 8934
mp 1205 1572 8935
intro 8936
dne 8937
mp 999 8932 8938
intro 8939
mp 1206 1572 1572
intro 8941
intro 8942
mp 1208 1572 8943
intro 8944
dne 8945
mp 1206 8940 8946
intro 8947
mp 248 1572 1572
intro 8949
intro 8950
mp 1208 1572 8951
intro 8952
dne 8953
mp 248 8948 8954
intro 8955
mp 1209 1572 1572
intro 8957
intro 8958
mp 1211 1572 8959
intro 8960
dne 8961
mp 1209 8956 8962
intro 8963
mp 232 1572 1572
intro 8965
intro 8966
mp 1211 1572 8967
intro 8968
dne 8969
mp 232 8964 8970
intro 8971
mp 1212 8972 1572
mp 7697 1572 8973
intro 8974
gen 8975
mp 1214 1572 8976
intro 8977
dne 8978
mp 7683 1572 8979
intro 8980
gen 8981
mp 1217 1572 8982
intro 8983
dne 8984
mp 7670 1572 8985
intro 8986
gen 8987
mp 1220 1572 8988
intro 8989
dne 8990
mp 7669 1572 8991
intro 8992
gen 8993
mp 1223 1572 8994
intro 8995
dne 8996
intro 8997
gen 8998
gen 8999
gen 9000
gen 9001
gen 9002
mp 1352 7589 9003
intro 9004
= 5 0
imp 9006 89
imp 6387 9007
imp 9008 89
imp 1895 89
= 112 0
imp 9011 89
imp 1936 9012
imp 9013 89
= 278 51
= 127 0
imp 9016 89
imp 9015 9017
imp 9018 89
* 51 127
s 9020
= 1367 9021
imp 9022 89
all 9023
imp 9024 89
* 1 9021
+ 9026 262
= 278 9027
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 9025 9032
imp 9033 89
= 7 9021
imp 9035 89
all 9036
imp 9037 89
+ 9026 5
= 278 9039
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
imp 9038 9044
imp 9045 89
= 255 1
imp 9046 9047
imp 9034 9048
= 169 8110
imp 9050 89
all 9051
imp 9052 89
+ 8115 17
= 255 9054
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
imp 9053 9059
imp 9060 89
= 7 8110
imp 9062 89
all 9063
imp 9064 89
+ 8115 5
= 255 9066
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
imp 9065 9071
imp 9072 89
imp 9073 104
imp 9061 9074
all 9075
spec 8862 0 8876
spec 9076 278 9077
spec 9049 51 9078
mp 1132 9079 1572
mp 232 9080 1572
mp 9015 1572 9081
* 51 17
s 9083
= 934 9084
imp 9085 89
all 9086
imp 9087 89
* 1 9084
+ 9089 255
= 112 9090
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
imp 9088 9095
imp 9096 89
= 7 9084
imp 9098 89
all 9099
imp 9100 89
+ 9089 5
= 112 9102
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
imp 9101 9107
imp 9108 89
= 278 1
imp 9109 9110
imp 9097 9111
= 169 219
imp 9113 89
all 9114
imp 9115 89
+ 224 17
= 127 9117
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
imp 9116 9122
imp 9123 89
= 7 219
imp 9125 89
all 9126
imp 9127 89
+ 224 5
= 127 9129
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
imp 9128 9134
imp 9135 89
imp 9136 104
imp 9124 9137
all 9138
= 255 605
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
imp 604 9144
imp 9145 89
= 255 280
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
imp 277 9151
imp 9152 89
imp 9153 104
imp 9146 9154
all 9155
all 9156
all 9157
spec 759 5 1572
spec 9158 1 9159
spec 757 0 9160
spec 9139 127 9161
spec 9112 0 9162
mp 1144 9163 1572
mp 248 9164 1572
mp 9016 9082 9165
intro 9166
intro 9167
mp 1144 1572 1572
intro 9169
intro 9170
mp 1146 1572 9171
intro 9172
dne 9173
mp 1144 9168 9174
intro 9175
mp 1132 1572 1572
intro 9177
intro 9178
mp 1146 1572 9179
intro 9180
dne 9181
mp 1132 9176 9182
intro 9183
mp 1147 1572 1572
intro 9185
intro 9186
mp 1149 1572 9187
intro 9188
dne 9189
mp 1147 9184 9190
intro 9191
mp 1120 1572 1572
intro 9193
intro 9194
mp 1149 1572 9195
intro 9196
dne 9197
mp 1120 9192 9198
intro 9199
mp 1150 1572 1572
intro 9201
intro 9202
mp 1152 1572 9203
intro 9204
dne 9205
mp 1150 9200 9206
intro 9207
mp 1152 1572 8951
intro 9209
dne 9210
mp 248 9208 9211
intro 9212
mp 1153 1572 1572
intro 9214
intro 9215
mp 1155 1572 9216
intro 9217
dne 9218
mp 1153 9213 9219
intro 9220
mp 1155 1572 8967
intro 9222
dne 9223
mp 232 9221 9224
intro 9225
mp 1156 9226 1572
mp 9019 1572 9227
intro 9228
gen 9229
mp 1158 1572 9230
intro 9231
dne 9232
mp 9014 1572 9233
intro 9234
gen 9235
mp 1161 1572 9236
intro 9237
dne 9238
mp 9010 1572 9239
intro 9240
gen 9241
mp 1164 1572 9242
intro 9243
dne 9244
mp 9009 1572 9245
intro 9246
gen 9247
mp 1167 1572 9248
intro 9249
dne 9250
intro 9251
gen 9252
gen 9253
gen 9254
gen 9255
mp 1176 9005 9256
intro 9257
imp 1224 89
all 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
imp 1075 9264
all 9265
imp 1168 89
all 9267
imp 9268 89
imp 9269 89
all 9270
imp 9271 89
ind 1075
* 288 5
+ 5414 9274
s 9275
+ 9276 1
= 9277 297
imp 9278 89
all 9279
imp 9280 89
+ 302 9275
= 262 9282
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
imp 9281 9287
imp 9288 89
+ 17 6664
s 9290
+ 9291 1
= 9292 316
imp 9293 89
all 9294
imp 9295 89
+ 321 9290
= 278 9297
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
imp 9296 9302
imp 9303 89
imp 9304 89
imp 9289 9305
imp 9306 89
imp 287 9307
imp 271 9308
imp 254 9309
all 9310
all 9311
all 9312
imp 232 1145
imp 9314 89
imp 9315 89
imp 9313 9316
imp 9317 89
imp 9318 89
imp 248 9319
imp 9320 89
imp 9321 89
imp 232 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
spec 9270 51 1572
spec 9337 0 1572
+ 5414 291
s 9342
+ 9343 1
= 9344 297
imp 9345 89
all 9346
imp 9347 89
+ 302 9342
= 262 9349
imp 9350 89
all 9351
imp 9352 89
imp 9353 89
imp 9348 9354
imp 9355 89
imp 9356 9305
imp 9357 89
imp 287 9358
imp 271 9359
imp 254 9360
all 9361
all 9362
all 9363
imp 9364 342
imp 9365 89
imp 9366 89
imp 248 9367
imp 9368 89
imp 9369 89
imp 232 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
spec 363 5 1572
spec 9384 1 9385
mp 362 9341 9386
intro 9387
mp 9339 9340 9388
intro 9389
mp 9272 9273 9390
= 250 2152
imp 9392 89
all 9393
imp 9394 89
imp 9395 6295
all 9396
all 9397
all 9398
s 1353
* 9400 112
s 9401
= 934 9402
imp 9403 89
all 9404
imp 9405 89
* 1 9402
+ 9407 255
= 127 9408
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
imp 9406 9413
imp 9414 89
* 9400 5
s 9416
= 951 9417
imp 9418 89
all 9419
imp 9420 89
* 1 9417
+ 9422 278
= 17 9423
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
imp 9421 9428
imp 9429 89
imp 9430 89
imp 9415 9431
imp 9432 89
imp 9433 89
imp 9399 9434
imp 9435 89
imp 9436 89
imp 248 9437
imp 9438 89
imp 9439 89
imp 232 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 6252 89
all 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
* 262 884
+ 9467 3581
s 9468
+ 9469 1
= 9470 9402
imp 9471 89
all 9472
imp 9473 89
+ 9407 9468
= 127 9475
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
imp 9474 9480
imp 9481 89
imp 9482 9431
imp 9483 89
imp 9484 89
imp 9399 9485
imp 9486 89
imp 9487 89
imp 248 9488
imp 9489 89
imp 9490 89
imp 232 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
all 9506
imp 9507 89
* 5 127
+ 9509 386
spec 9464 9510 1572
* 1 127
+ 5 9512
spec 9506 9513 1572
= 250 891
imp 9515 89
all 9516
imp 9517 89
imp 9518 6295
all 9519
all 9520
all 9521
* 1353 112
s 9523
= 1367 9524
imp 9525 89
all 9526
imp 9527 89
* 1 9524
+ 9529 262
= 127 9530
imp 9531 89
all 9532
imp 9533 89
imp 9534 89
imp 9528 9535
imp 9536 89
* 1353 5
s 9538
= 951 9539
imp 9540 89
all 9541
imp 9542 89
* 1 9539
+ 9544 278
= 17 9545
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
imp 9543 9550
imp 9551 89
imp 9552 89
imp 9537 9553
imp 9554 89
imp 9555 89
imp 9522 9556
imp 9557 89
imp 9558 89
imp 248 9559
imp 9560 89
imp 9561 89
imp 232 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
all 9574
imp 9575 89
+ 9467 4482
s 9577
+ 9578 1
= 9579 9402
imp 9580 89
all 9581
imp 9582 89
+ 9407 9577
= 127 9584
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
imp 9583 9589
imp 9590 89
* 278 884
+ 262 9592
s 9593
+ 9594 1
= 9595 9417
imp 9596 89
all 9597
imp 9598 89
+ 9422 9593
= 17 9600
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
imp 9599 9605
imp 9606 89
imp 9607 89
imp 9591 9608
imp 9609 89
imp 9610 89
imp 9399 9611
imp 9612 89
imp 9613 89
imp 248 9614
imp 9615 89
imp 9616 89
imp 232 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
imp 9576 9631
* 255 891
* 884 278
+ 9633 9634
s 9635
+ 9636 1
= 9637 1588
imp 9638 89
all 9639
imp 9640 89
+ 1593 9635
= 127 9642
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
imp 9641 9647
imp 9648 89
* 278 891
+ 255 9650
s 9651
+ 9652 1
= 9653 1603
imp 9654 89
all 9655
imp 9656 89
+ 1608 9651
= 17 9658
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
imp 9657 9663
imp 9664 89
imp 9665 89
imp 9649 9666
imp 9667 89
imp 9668 89
imp 6184 9669
imp 9670 89
imp 9671 89
imp 248 9672
imp 9673 89
imp 9674 89
imp 232 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 1327 9689
all 9690
imp 888 6426
all 9692
all 9693
all 9694
imp 9695 970
imp 9696 89
imp 9697 89
imp 248 9698
imp 9699 89
imp 9700 89
imp 232 9701
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
imp 995 6426
all 9716
all 9717
all 9718
* 255 889
+ 9720 4687
s 9721
+ 9722 1
= 9723 1007
imp 9724 89
all 9725
imp 9726 89
+ 1012 9721
= 127 9728
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
imp 9727 9733
imp 9734 89
+ 255 5838
s 9736
+ 9737 1
= 9738 1026
imp 9739 89
all 9740
imp 9741 89
+ 1031 9736
= 17 9743
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
imp 9742 9748
imp 9749 89
imp 9750 89
imp 9735 9751
imp 9752 89
imp 9753 89
imp 9719 9754
imp 9755 89
imp 9756 89
imp 248 9757
imp 9758 89
imp 9759 89
imp 232 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 9715 9774
all 9775
all 9776
+ 1714 892
s 9778
+ 9779 1
= 9780 297
imp 9781 89
all 9782
imp 9783 89
+ 302 9778
= 262 9785
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
imp 9784 9790
imp 9791 89
imp 9792 1747
imp 9793 89
imp 287 9794
imp 271 9795
imp 888 9796
all 9797
all 9798
all 9799
imp 9800 970
imp 9801 89
imp 9802 89
imp 248 9803
imp 9804 89
imp 9805 89
imp 232 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 995 9796
all 9821
all 9822
all 9823
* 255 1231
+ 9825 1001
s 9826
+ 9827 1
= 9828 1007
imp 9829 89
all 9830
imp 9831 89
+ 1012 9826
= 127 9833
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
imp 9832 9838
imp 9839 89
* 278 1231
+ 255 9841
s 9842
+ 9843 1
= 9844 1026
imp 9845 89
all 9846
imp 9847 89
+ 1031 9842
= 17 9849
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
imp 9848 9854
imp 9855 89
imp 9856 89
imp 9840 9857
imp 9858 89
imp 9859 89
imp 9824 9860
imp 9861 89
imp 9862 89
imp 248 9863
imp 9864 89
imp 9865 89
imp 232 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 9820 9880
all 9881
all 9882
all 9883
spec 1068 127 1572
spec 9884 112 9885
spec 9777 17 9886
spec 9691 5 9887
spec 9632 1 9888
mp 990 9889 1572
mp 1063 9514 9890
intro 9891
mp 9508 9511 9892
intro 9893
mp 9466 1572 9894
intro 9895
gen 9896
mp 1071 1572 9897
intro 9898
dne 9899
mp 9460 1572 9900
intro 9901
gen 9902
mp 1074 1572 9903
intro 9904
dne 9905
intro 9906
gen 9907
mp 9266 9391 9908
gen 9909
gen 9910
mp 1078 9258 9911
intro 9912
* 255 884
+ 262 9914
s 9915
+ 9916 1
= 9917 9417
imp 9918 89
all 9919
imp 9920 89
+ 9422 9915
= 17 9922
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
imp 9921 9927
imp 9928 89
imp 9929 89
imp 9482 9930
imp 9931 89
imp 9932 89
imp 9399 9933
imp 9934 89
imp 9935 89
imp 248 9936
imp 9937 89
imp 9938 89
imp 232 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
* 290 891
+ 9954 3592
s 9955
+ 9956 1
= 9957 1588
imp 9958 89
all 9959
imp 9960 89
+ 1593 9955
= 127 9962
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
imp 9961 9967
imp 9968 89
* 262 891
+ 290 9970
s 9971
+ 9972 1
= 9973 1603
imp 9974 89
all 9975
imp 9976 89
+ 1608 9971
= 17 9978
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
imp 9977 9983
imp 9984 89
imp 9985 89
imp 9969 9986
imp 9987 89
imp 9988 89
imp 6184 9989
imp 9990 89
imp 9991 89
imp 248 9992
imp 9993 89
imp 9994 89
imp 232 9995
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
+ 5059 4478
s 10010
+ 10011 1
= 10012 3140
imp 10013 89
all 10014
imp 10015 89
+ 3145 10010
= 127 10017
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
imp 10016 10022
imp 10023 89
* 290 889
+ 288 10025
s 10026
+ 10027 1
= 10028 3155
imp 10029 89
all 10030
imp 10031 89
+ 3160 10026
= 17 10033
imp 10034 89
all 10035
imp 10036 89
imp 10037 89
imp 10032 10038
imp 10039 89
imp 10040 89
imp 10024 10041
imp 10042 89
imp 10043 89
imp 6581 10044
imp 10045 89
imp 10046 89
imp 248 10047
imp 10048 89
imp 10049 89
imp 232 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
+ 5061 4489
s 10065
+ 10066 1
= 10067 3261
imp 10068 89
all 10069
imp 10070 89
+ 3266 10065
= 127 10072
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
imp 10071 10077
imp 10078 89
+ 884 5782
s 10080
+ 10081 1
= 10082 3276
imp 10083 89
all 10084
imp 10085 89
+ 3281 10080
= 17 10087
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
imp 10086 10092
imp 10093 89
imp 10094 89
imp 10079 10095
imp 10096 89
imp 10097 89
imp 6643 10098
imp 10099 89
imp 10100 89
imp 248 10101
imp 10102 89
imp 10103 89
imp 232 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
= 9957 1603
imp 10119 89
all 10120
imp 10121 89
+ 1608 9955
= 17 10123
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
imp 10122 10128
imp 10129 89
= 169 2152
imp 10131 89
all 10132
imp 10133 89
imp 10134 827
all 10135
all 10136
imp 10137 89
imp 10130 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
all 10144
= 250 3155
imp 10146 89
all 10147
imp 10148 89
+ 3160 112
= 17 10150
imp 10151 89
all 10152
imp 10153 89
imp 10154 89
imp 10149 10155
imp 10156 89
= 169 1577
imp 10158 89
all 10159
imp 10160 89
imp 858 472
imp 10161 10162
all 10163
all 10164
imp 10165 89
imp 10157 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
* 278 290
+ 10175 1869
* 168 288
s 10177
= 7 10178
imp 10179 89
all 10180
imp 10181 89
* 1 10178
+ 10183 5
= 884 10184
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
imp 10182 10189
imp 10190 89
imp 10191 472
imp 811 10192
all 10193
all 10194
imp 10195 89
imp 807 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
all 10204
= 891 819
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
imp 817 10210
imp 10211 89
imp 10212 472
imp 811 10213
all 10214
all 10215
imp 10216 89
imp 807 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
all 10225
all 10226
spec 842 112 1572
spec 10227 17 10228
spec 10205 933 10229
spec 10174 10176 10230
+ 5080 4500
s 10232
+ 10233 1
= 10234 6937
imp 10235 89
all 10236
imp 10237 89
+ 6942 10232
= 127 10239
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
imp 10238 10244
imp 10245 89
+ 891 5799
s 10247
+ 10248 1
= 10249 6952
imp 10250 89
all 10251
imp 10252 89
+ 6957 10247
= 17 10254
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
imp 10253 10259
imp 10260 89
imp 10261 89
imp 10246 10262
imp 10263 89
imp 10264 89
imp 6934 10265
imp 10266 89
imp 10267 89
imp 248 10268
imp 10269 89
imp 10270 89
imp 232 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
+ 5129 4682
s 10286
+ 10287 1
= 10288 7013
imp 10289 89
all 10290
imp 10291 89
+ 7018 10286
= 127 10293
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
imp 10292 10298
imp 10299 89
* 891 1482
+ 889 10301
s 10302
+ 10303 1
= 10304 7028
imp 10305 89
all 10306
imp 10307 89
+ 7033 10302
= 17 10309
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
imp 10308 10314
imp 10315 89
imp 10316 89
imp 10300 10317
imp 10318 89
imp 10319 89
imp 7010 10320
imp 10321 89
imp 10322 89
imp 248 10323
imp 10324 89
imp 10325 89
imp 232 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
= 169 2379
imp 10341 89
all 10342
imp 10343 89
imp 10344 827
all 10345
all 10346
imp 10347 89
imp 10094 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
all 10354
= 250 6952
imp 10356 89
all 10357
imp 10358 89
+ 6957 112
= 17 10360
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
imp 10359 10365
imp 10366 89
= 169 2513
imp 10368 89
all 10369
imp 10370 89
imp 10371 10162
all 10372
all 10373
imp 10374 89
imp 10367 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
spec 10205 1353 10229
spec 10383 9915 10384
= 250 4866
imp 10386 89
all 10387
imp 10388 89
imp 10389 2508
all 10390
all 10391
all 10392
* 1231 1420
+ 10394 4823
s 10395
+ 10396 1
s 2513
* 10398 112
s 10399
= 10397 10400
imp 10401 89
all 10402
imp 10403 89
* 1 10400
+ 10405 10395
= 127 10406
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
imp 10404 10411
imp 10412 89
* 889 1420
+ 1231 10414
s 10415
+ 10416 1
* 10398 5
s 10418
= 10417 10419
imp 10420 89
all 10421
imp 10422 89
* 1 10419
+ 10424 10415
= 17 10425
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
imp 10423 10430
imp 10431 89
imp 10432 89
imp 10413 10433
imp 10434 89
imp 10435 89
imp 10393 10436
imp 10437 89
imp 10438 89
imp 248 10439
imp 10440 89
imp 10441 89
imp 232 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
s 1940
= 250 10457
imp 10458 89
all 10459
imp 10460 89
imp 10461 2665
all 10462
all 10463
all 10464
* 1229 1418
+ 10466 4986
s 10467
+ 10468 1
s 2670
* 10470 112
s 10471
= 10469 10472
imp 10473 89
all 10474
imp 10475 89
* 1 10472
+ 10477 10467
= 127 10478
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
imp 10476 10483
imp 10484 89
* 1231 1418
+ 1229 10486
s 10487
+ 10488 1
* 10470 5
s 10490
= 10489 10491
imp 10492 89
all 10493
imp 10494 89
* 1 10491
+ 10496 10487
= 17 10497
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
imp 10495 10502
imp 10503 89
imp 10504 89
imp 10485 10505
imp 10506 89
imp 10507 89
imp 10465 10508
imp 10509 89
imp 10510 89
imp 248 10511
imp 10512 89
imp 10513 89
imp 232 10514
imp 10515 89
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
all 10526
imp 10527 89
= 262 225
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
imp 223 10533
imp 10534 89
= 884 264
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
imp 261 10540
imp 10541 89
= 884 2497
imp 10543 89
all 10544
imp 10545 89
imp 10546 89
imp 2496 10547
imp 10548 89
imp 10549 2038
imp 10550 89
imp 287 10551
imp 10542 10552
imp 10389 10553
all 10554
all 10555
all 10556
= 262 10406
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
imp 10404 10562
imp 10563 89
imp 10564 10433
imp 10565 89
imp 10566 89
imp 10557 10567
imp 10568 89
imp 10569 89
imp 248 10570
imp 10571 89
imp 10572 89
imp 10535 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
spec 10526 112 1572
= 1945 8164
imp 10586 89
all 10587
imp 10588 89
+ 8169 1943
= 288 10590
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
imp 10589 10595
imp 10596 89
imp 10597 1974
imp 10598 89
imp 287 10599
imp 8150 10600
imp 7006 10601
all 10602
all 10603
all 10604
* 7011 278
s 10606
= 10288 10607
imp 10608 89
all 10609
imp 10610 89
* 1 10607
+ 10612 10286
= 255 10613
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
imp 10611 10618
imp 10619 89
imp 10620 10317
imp 10621 89
imp 10622 89
imp 10605 10623
imp 10624 89
imp 10625 89
imp 248 10626
imp 10627 89
imp 10628 89
imp 8123 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
spec 10582 17 1572
= 217 9021
imp 10639 89
all 10640
imp 10641 89
+ 9026 51
= 278 10643
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
imp 10642 10648
imp 10649 89
= 112 241
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 239 10655
imp 10656 89
* 249 262
s 10658
= 169 10659
imp 10660 89
all 10661
imp 10662 89
* 1 10659
+ 10664 17
= 290 10665
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
imp 10663 10670
imp 10671 89
* 295 262
s 10673
= 1424 10674
imp 10675 89
all 10676
imp 10677 89
* 1 10674
+ 10679 1422
= 290 10680
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
imp 10678 10685
imp 10686 89
= 255 1445
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
imp 1444 10692
imp 10693 89
imp 10694 89
imp 10687 10695
imp 10696 89
imp 9153 10697
imp 10672 10698
imp 6930 10699
all 10700
all 10701
all 10702
* 6935 127
s 10704
= 10234 10705
imp 10706 89
all 10707
imp 10708 89
* 1 10705
+ 10710 10232
= 278 10711
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
imp 10709 10716
imp 10717 89
= 112 10254
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
imp 10253 10723
imp 10724 89
imp 10725 89
imp 10718 10726
imp 10727 89
imp 10728 89
imp 10703 10729
imp 10730 89
imp 10731 89
imp 10657 10732
imp 10733 89
imp 10734 89
imp 10650 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
spec 10635 5 1572
spec 10738 1 1572
= 233 2152
imp 10743 89
all 10744
imp 10745 89
= 233 1577
imp 10747 89
all 10748
imp 10749 89
* 51 290
s 10751
= 7 10752
imp 10753 89
all 10754
imp 10755 89
* 1 10752
+ 10757 5
= 288 10758
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
imp 10756 10763
imp 10764 89
imp 10765 9046
imp 10750 10766
imp 10191 7727
imp 10344 10768
all 10769
spec 10770 0 1572
spec 10767 51 10771
spec 368 884 1572
mp 10746 10772 10773
mp 7906 10774 1572
mp 232 1572 10775
= 233 8110
imp 10777 89
all 10778
imp 10779 89
+ 8115 0
= 255 10781
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
imp 10780 10786
imp 10787 89
= 7 7992
imp 10789 89
all 10790
imp 10791 89
+ 7997 5
= 262 10793
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
imp 10792 10798
imp 10799 89
imp 10800 9109
imp 10750 10801
spec 10346 0 1572
spec 10802 0 10803
mp 10746 10804 10773
mp 10788 10805 1572
mp 248 1572 10806
= 17 1231
imp 10808 89
+ 295 1
= 10810 2513
imp 10811 89
all 10812
imp 10813 89
+ 8266 1
= 10815 2670
imp 10816 89
all 10817
imp 10818 89
* 8266 891
s 10820
= 7 10821
imp 10822 89
all 10823
imp 10824 89
* 1 10821
+ 10826 5
= 889 10827
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
imp 10825 10832
imp 10833 89
= 7 8286
imp 10835 89
all 10836
imp 10837 89
+ 8291 5
= 290 10839
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
imp 10838 10844
imp 10845 89
imp 10834 10846
imp 10819 10847
= 169 4704
imp 10849 89
all 10850
imp 10851 89
* 168 889
s 10853
= 7 10854
imp 10855 89
all 10856
imp 10857 89
* 1 10854
+ 10859 5
= 1231 10860
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
imp 10858 10865
imp 10866 89
imp 10867 858
imp 10852 10868
all 10869
spec 10870 168 1572
spec 10848 4038 10871
= 10815 6
imp 10873 89
all 10874
imp 10875 89
imp 8460 10876
spec 175 168 1572
spec 10877 1231 10878
mp 2146 10879 1572
mp 10814 10872 10880
= 1734 8164
imp 10882 89
all 10883
imp 10884 89
+ 8169 1732
= 288 10886
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
imp 10885 10891
imp 10892 89
imp 10893 89
imp 7936 10894
= 703 1482
imp 10896 89
all 10897
imp 10898 89
* 702 891
s 10900
= 250 10901
imp 10902 89
all 10903
imp 10904 89
* 1 10901
+ 10906 112
= 889 10907
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
imp 10905 10912
imp 10913 89
= 7 8233
imp 10915 89
all 10916
imp 10917 89
+ 8238 5
= 884 10919
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
imp 10918 10924
imp 10925 89
* 112 1418
+ 10927 1421
s 10928
+ 10929 1
= 10930 10821
imp 10931 89
all 10932
imp 10933 89
+ 10826 10928
= 889 10935
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
imp 10934 10940
imp 10941 89
+ 112 1437
s 10943
+ 10944 1
= 10945 8268
imp 10946 89
all 10947
imp 10948 89
+ 8273 10943
= 884 10950
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
imp 10949 10955
imp 10956 89
imp 10957 89
imp 10942 10958
imp 10959 89
imp 10926 10960
imp 10914 10961
imp 10899 10962
= 951 1420
imp 10964 89
all 10965
imp 10966 89
* 704 889
s 10968
= 169 10969
imp 10970 89
all 10971
imp 10972 89
* 1 10969
+ 10974 17
= 1231 10975
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
imp 10973 10980
imp 10981 89
= 7 8311
imp 10983 89
all 10984
imp 10985 89
+ 8316 5
= 891 10987
imp 10988 89
all 10989
imp 10990 89
imp 10991 89
imp 10986 10992
imp 10993 89
* 8340 889
s 10995
= 1945 10996
imp 10997 89
all 10998
imp 10999 89
* 1 10996
+ 11001 1943
= 1231 11002
imp 11003 89
all 11004
imp 11005 89
imp 11006 89
imp 11000 11007
imp 11008 89
= 1961 8342
imp 11010 89
all 11011
imp 11012 89
+ 8347 1959
= 891 11014
imp 11015 89
all 11016
imp 11017 89
imp 11018 89
imp 11013 11019
imp 11020 89
imp 11021 89
imp 11009 11022
imp 11023 89
imp 10994 11024
imp 10982 11025
imp 10967 11026
all 11027
* 249 1231
s 11029
= 169 11030
imp 11031 89
all 11032
imp 11033 89
* 1 11030
+ 11035 17
= 1229 11036
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
imp 11034 11041
imp 11042 89
= 7 8379
imp 11044 89
all 11045
imp 11046 89
+ 8384 5
= 889 11048
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
imp 11047 11053
imp 11054 89
* 295 1231
s 11056
= 2492 11057
imp 11058 89
all 11059
imp 11060 89
* 1 11057
+ 11062 2490
= 1229 11063
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
imp 11061 11068
imp 11069 89
= 2025 8406
imp 11071 89
all 11072
imp 11073 89
+ 8411 2023
= 889 11075
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
imp 11074 11080
imp 11081 89
imp 11082 89
imp 11070 11083
imp 11084 89
imp 11055 11085
imp 11043 11086
imp 2488 11087
all 11088
all 11089
spec 11090 17 1572
spec 11028 5 11091
spec 10963 1 11092
mp 2146 11093 1572
all 10870
= 169 4866
imp 11096 89
all 11097
imp 11098 89
* 168 1231
s 11100
= 7 11101
imp 11102 89
all 11103
imp 11104 89
* 1 11101
+ 11106 5
= 1229 11107
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
imp 11105 11112
imp 11113 89
imp 11114 10191
imp 11099 11115
all 11116
all 11117
= 703 2670
imp 11119 89
all 11120
imp 11121 89
= 7 10901
imp 11123 89
all 11124
imp 11125 89
+ 10906 5
= 889 11127
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
imp 11126 11132
imp 11133 89
imp 8261 11134
imp 11122 11135
imp 11118 11136
= 169 10457
imp 11138 89
all 11139
imp 11140 89
* 168 1229
s 11142
= 7 11143
imp 11144 89
all 11145
imp 11146 89
* 1 11143
+ 11148 5
= 1482 11149
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
imp 11147 11154
imp 11155 89
* 168 884
s 11157
= 7 11158
imp 11159 89
all 11160
imp 11161 89
* 1 11158
+ 11163 5
= 891 11164
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
imp 11162 11169
imp 11170 89
imp 11156 11171
imp 11141 11172
all 11173
all 11174
imp 858 10867
imp 10852 11176
imp 11175 11177
all 11178
* 168 1482
s 11180
= 7 11181
imp 11182 89
all 11183
imp 11184 89
* 1 11181
+ 11186 5
= 1420 11187
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
imp 11185 11192
imp 11193 89
* 168 891
s 11195
= 7 11196
imp 11197 89
all 11198
imp 11199 89
* 1 11196
+ 11201 5
= 889 11202
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
imp 11200 11207
imp 11208 89
imp 11194 11209
imp 654 11210
all 11211
all 11212
imp 10191 11114
imp 866 11214
imp 11213 11215
all 11216
all 11217
* 168 1420
s 11219
= 7 11220
imp 11221 89
all 11222
imp 11223 89
* 1 11220
+ 11225 5
= 1418 11226
imp 11227 89
all 11228
imp 11229 89
imp 11230 89
imp 11224 11231
imp 11232 89
= 1231 662
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
imp 660 11238
imp 11239 89
imp 11233 11240
imp 654 11241
all 11242
all 11243
= 891 772
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
imp 770 11249
imp 11250 89
imp 11251 11156
imp 866 11252
imp 11244 11253
all 11254
all 11255
all 11256
* 168 1418
s 11258
= 7 11259
imp 11260 89
all 11261
imp 11262 89
* 1 11259
+ 11264 5
= 1940 11265
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
imp 11263 11270
imp 11271 89
imp 11272 669
imp 654 11273
all 11274
all 11275
imp 873 11194
imp 866 11277
imp 11276 11278
all 11279
all 11280
all 11281
all 11282
= 2005 851
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
imp 849 11288
imp 11289 89
imp 11290 669
imp 654 11291
all 11292
all 11293
= 1418 662
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
imp 660 11299
imp 11300 89
imp 873 11301
imp 866 11302
imp 11294 11303
all 11304
all 11305
all 11306
all 11307
all 11308
spec 882 884 1572
spec 11309 288 11310
spec 11283 255 11311
spec 11257 278 11312
spec 11218 2379 11313
spec 11179 17 11314
spec 11137 5 11315
mp 11095 11316 1572
mp 3254 11317 1572
mp 271 11318 1572
mp 7921 11094 11319
imp 11171 669
imp 10852 11321
all 11322
all 11323
imp 11209 826
imp 11099 11325
all 11326
all 11327
* 702 278
s 11329
= 7 11330
imp 11331 89
all 11332
imp 11333 89
* 1 11330
+ 11335 5
= 255 11336
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
imp 11334 11341
imp 11342 89
imp 11343 10926
imp 11122 11344
imp 11328 11345
imp 11141 10868
all 11347
all 11348
imp 669 11171
imp 10852 11350
imp 11349 11351
all 11352
imp 654 11115
all 11354
all 11355
imp 826 11209
imp 866 11357
imp 11356 11358
all 11359
all 11360
= 891 662
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
imp 660 11366
imp 11367 89
imp 11156 11368
imp 654 11369
all 11370
all 11371
= 288 772
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
imp 770 11377
imp 11378 89
imp 11379 10867
imp 866 11380
imp 11372 11381
all 11382
all 11383
all 11384
imp 11194 669
imp 654 11386
all 11387
all 11388
imp 873 11114
imp 866 11390
imp 11389 11391
all 11392
all 11393
all 11394
all 11395
= 1418 851
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
imp 849 11401
imp 11402 89
imp 11403 669
imp 654 11404
all 11405
all 11406
= 1482 662
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
imp 660 11412
imp 11413 89
imp 873 11414
imp 866 11415
imp 11407 11416
all 11417
all 11418
all 11419
all 11420
all 11421
spec 882 290 1572
spec 11422 262 11423
spec 11396 127 11424
spec 11385 112 11425
spec 11361 2379 11426
spec 11353 17 11427
spec 11346 1 11428
mp 11324 11429 1572
mp 3254 11430 1572
mp 287 11431 1572
mp 8605 11320 11432
mp 7936 1572 1572
intro 11434
intro 11435
mp 10895 11433 11436
intro 11437
dne 11438
mp 7936 10881 11439
mp 1730 1572 11440
= 7 8268
imp 11442 89
all 11443
imp 11444 89
+ 8273 5
= 884 11446
imp 11447 89
all 11448
imp 11449 89
imp 11450 89
imp 11445 11451
imp 11452 89
* 8266 278
s 11454
= 7 11455
imp 11456 89
all 11457
imp 11458 89
* 1 11455
+ 11460 5
= 255 11461
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 11459 11466
imp 11467 89
imp 11453 11468
imp 10819 11469
spec 11323 168 1572
spec 11470 3557 11471
mp 10814 11472 10880
mp 10893 1572 1572
intro 11474
intro 11475
mp 10895 11433 11476
intro 11477
dne 11478
mp 10893 11473 11479
mp 1746 11441 11480
intro 11481
intro 11482
= 113 1229
imp 11484 89
all 11485
imp 11486 89
imp 7251 8460
imp 764 11488
spec 210 17 1572
spec 11489 1231 11490
= 703 6
imp 11492 89
all 11493
imp 11494 89
imp 11495 764
spec 400 17 1572
spec 11496 1231 11497
mp 3254 11498 1572
mp 11487 11491 11499
mp 10809 11500 1572
mp 2146 11483 11501
mp 1749 1572 11502
intro 11503
* 1420 17
+ 10927 11505
s 11506
+ 11507 1
s 6
* 11509 262
s 11510
= 11508 11511
imp 11512 89
all 11513
imp 11514 89
* 1 11511
+ 11516 11506
= 290 11517
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
imp 11515 11522
imp 11523 89
+ 112 1419
s 11525
+ 11526 1
* 11509 278
s 11528
= 11527 11529
imp 11530 89
all 11531
imp 11532 89
* 1 11529
+ 11534 11525
= 255 11535
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
imp 11533 11540
imp 11541 89
imp 11542 89
imp 11524 11543
imp 11544 89
subst 2088 17 1231 1572 2096
+ 1437 11505
s 11547
+ 11548 1
* 10470 262
s 11550
= 11549 11551
imp 11552 89
all 11553
imp 11554 89
* 1 11551
+ 11556 11547
= 290 11557
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
imp 11555 11562
imp 11563 89
+ 5 1419
s 11565
+ 11566 1
* 10470 278
s 11568
= 11567 11569
imp 11570 89
all 11571
imp 11572 89
* 1 11569
+ 11574 11565
= 255 11575
imp 11576 89
all 11577
imp 11578 89
imp 11579 89
imp 11573 11580
imp 11581 89
imp 11582 89
imp 11564 11583
imp 11584 89
* 2513 255
s 11586
= 169 11587
imp 11588 89
all 11589
imp 11590 89
* 1 11587
+ 11592 17
= 262 11593
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
imp 11591 11598
imp 11599 89
+ 2379 1
= 11601 11587
imp 11602 89
all 11603
imp 11604 89
+ 11592 1231
= 262 11606
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
imp 11605 11611
imp 11612 89
+ 2513 1
* 2670 262
s 11615
= 11614 11616
imp 11617 89
all 11618
imp 11619 89
* 1 11616
+ 11621 1229
= 290 11622
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
imp 11620 11627
imp 11628 89
= 7 11616
imp 11630 89
all 11631
imp 11632 89
+ 11621 5
= 290 11634
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
imp 11633 11639
imp 11640 89
= 1231 1
imp 11641 11642
imp 11629 11643
* 4704 290
s 11645
= 169 11646
imp 11647 89
all 11648
imp 11649 89
* 1 11646
+ 11651 17
= 288 11652
imp 11653 89
all 11654
imp 11655 89
imp 11656 89
imp 11650 11657
imp 11658 89
= 7 11646
imp 11660 89
all 11661
imp 11662 89
+ 11651 5
= 288 11664
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
imp 11663 11669
imp 11670 89
imp 11671 104
imp 11659 11672
all 11673
imp 8404 104
imp 8027 11675
all 11676
all 11677
= 891 605
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
imp 604 11683
imp 11684 89
= 891 280
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
imp 277 11690
imp 11691 89
imp 11692 104
imp 11685 11693
all 11694
all 11695
all 11696
spec 759 255 1572
spec 11697 278 11698
spec 11678 1231 11699
spec 11674 889 11700
spec 11644 5 11701
* 2513 884
s 11703
= 11601 11704
imp 11705 89
all 11706
imp 11707 89
* 1 11704
+ 11709 1231
= 891 11710
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
imp 11708 11715
imp 11716 89
= 11614 2513
imp 11718 89
all 11719
imp 11720 89
+ 2670 1
= 11722 2670
imp 11723 89
all 11724
imp 11725 89
* 2670 891
s 11727
= 7 11728
imp 11729 89
all 11730
imp 11731 89
* 1 11728
+ 11733 5
= 889 11734
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
imp 11732 11739
imp 11740 89
imp 11741 11641
imp 11726 11742
spec 10870 1231 1572
spec 11743 889 11744
spec 92 2379 1572
mp 11721 11745 11746
mp 11717 11747 1572
mp 11613 11702 11748
* 6 262
s 11750
= 250 11751
imp 11752 89
all 11753
imp 11754 89
* 1 11751
+ 11756 112
= 290 11757
imp 11758 89
all 11759
imp 11760 89
imp 11761 89
imp 11755 11762
imp 11763 89
subst 11764 17 1231 1572 1572
mp 11600 11749 11765
+ 10466 1421
s 11767
+ 11768 1
= 11769 11551
imp 11770 89
all 11771
imp 11772 89
+ 11556 11767
= 290 11774
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
imp 11773 11779
imp 11780 89
+ 1229 1437
s 11782
+ 11783 1
= 11784 11569
imp 11785 89
all 11786
imp 11787 89
+ 11574 11782
= 255 11789
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
imp 11788 11794
imp 11795 89
imp 11796 89
imp 11781 11797
imp 11798 89
* 2513 127
s 11800
= 7 11801
imp 11802 89
all 11803
imp 11804 89
* 1 11801
+ 11806 5
= 278 11807
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
imp 11805 11812
imp 11813 89
+ 1577 1
= 11815 11801
imp 11816 89
all 11817
imp 11818 89
+ 11806 889
= 278 11820
imp 11821 89
all 11822
imp 11823 89
imp 11824 89
imp 11819 11825
imp 11826 89
* 2670 278
s 11828
= 11601 11829
imp 11830 89
all 11831
imp 11832 89
* 1 11829
+ 11834 1231
= 255 11835
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
imp 11833 11840
imp 11841 89
= 7 11829
imp 11843 89
all 11844
imp 11845 89
+ 11834 5
= 255 11847
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
imp 11846 11852
imp 11853 89
= 889 1
imp 11854 11855
imp 11842 11856
* 4704 255
s 11858
= 169 11859
imp 11860 89
all 11861
imp 11862 89
* 1 11859
+ 11864 17
= 262 11865
imp 11866 89
all 11867
imp 11868 89
imp 11869 89
imp 11863 11870
imp 11871 89
= 7 11859
imp 11873 89
all 11874
imp 11875 89
+ 11864 5
= 262 11877
imp 11878 89
all 11879
imp 11880 89
imp 11881 89
imp 11876 11882
imp 11883 89
imp 11884 104
imp 11872 11885
all 11886
= 7 10659
imp 11888 89
all 11889
imp 11890 89
+ 10664 5
= 290 11892
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
imp 11891 11897
imp 11898 89
imp 11899 104
imp 10672 11900
all 11901
all 11902
= 288 605
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
imp 604 11908
imp 11909 89
= 288 280
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
imp 277 11915
imp 11916 89
imp 11917 104
imp 11910 11918
all 11919
all 11920
all 11921
spec 759 127 1572
spec 11922 112 11923
spec 11903 1231 11924
spec 11887 891 11925
spec 11857 1 11926
* 2513 290
s 11928
= 11815 11929
imp 11930 89
all 11931
imp 11932 89
* 1 11929
+ 11934 889
= 288 11935
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
imp 11933 11940
imp 11941 89
* 2670 288
s 11943
= 7 11944
imp 11945 89
all 11946
imp 11947 89
* 1 11944
+ 11949 5
= 884 11950
imp 11951 89
all 11952
imp 11953 89
imp 11954 89
imp 11948 11955
imp 11956 89
imp 11957 11854
imp 11726 11958
spec 11323 1231 1572
spec 11959 891 11960
mp 11721 11961 11746
mp 11942 11962 1572
mp 11827 11927 11963
* 6 278
s 11965
= 169 11966
imp 11967 89
all 11968
imp 11969 89
* 1 11966
+ 11971 17
= 255 11972
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
imp 11970 11977
imp 11978 89
subst 11979 17 1231 1572 1572
mp 11814 11964 11980
* 10398 127
s 11982
= 10417 11983
imp 11984 89
all 11985
imp 11986 89
* 1 11983
+ 11988 10415
= 278 11989
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
imp 11987 11994
imp 11995 89
* 10398 255
s 11997
= 10397 11998
imp 11999 89
all 12000
imp 12001 89
* 1 11998
+ 12003 10395
= 262 12004
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
imp 12002 12009
imp 12010 89
mp 12011 1572 1572
mp 11996 12012 1572
intro 12013
subst 11799 891 1 11981 12014
subst 11585 889 5 11766 12015
subst 11545 1231 17 11546 12016
mp 1749 1572 12017
intro 12018
mp 10809 11504 12019
intro 12020
dne 12021
intro 12022
intro 12023
intro 12024
gen 12025
gen 12026
gen 12027
mp 6643 1572 12028
mp 10079 1572 1572
mp 10094 12030 1572
intro 12031
mp 10097 12029 12032
intro 12033
mp 10100 10807 12034
intro 12035
mp 10103 10776 12036
intro 12037
mp 10106 10742 12038
intro 12039
mp 10740 10741 12040
intro 12041
mp 10637 10638 12042
intro 12043
mp 10584 10585 12044
intro 12045
intro 12046
mp 10347 1572 1572
intro 12048
intro 12049
mp 10349 1572 12050
intro 12051
dne 12052
mp 10347 12047 12053
intro 12054
mp 10094 1572 1572
intro 12056
intro 12057
mp 10349 1572 12058
intro 12059
dne 12060
mp 10094 12055 12061
intro 12062
mp 10350 12063 1572
mp 10528 1572 12064
intro 12065
gen 12066
mp 10352 1572 12067
intro 12068
dne 12069
mp 10456 1572 12070
intro 12071
gen 12072
mp 10355 10385 12073
intro 12074
dne 12075
intro 12076
mp 10137 1572 1572
intro 12078
intro 12079
mp 10139 1572 12080
intro 12081
dne 12082
mp 10137 12077 12083
intro 12084
mp 10130 1572 1572
intro 12086
intro 12087
mp 10139 1572 12088
intro 12089
dne 12090
mp 10130 12085 12091
intro 12092
mp 10140 12093 1572
mp 10340 1572 12094
intro 12095
gen 12096
mp 10142 1572 12097
intro 12098
dne 12099
mp 10285 1572 12100
intro 12101
gen 12102
mp 10145 10231 12103
intro 12104
dne 12105
intro 12106
mp 966 1572 1572
intro 12108
intro 12109
mp 968 1572 12110
intro 12111
dne 12112
mp 966 12107 12113
intro 12114
mp 950 1572 1572
intro 12116
intro 12117
mp 968 1572 12118
intro 12119
dne 12120
mp 950 12115 12121
intro 12122
mp 969 1572 1572
intro 12124
intro 12125
mp 971 1572 12126
intro 12127
dne 12128
mp 969 12123 12129
intro 12130
mp 932 1572 1572
intro 12132
intro 12133
mp 971 1572 12134
intro 12135
dne 12136
mp 932 12131 12137
intro 12138
mp 972 1572 1572
intro 12140
intro 12141
mp 974 1572 12142
intro 12143
dne 12144
mp 972 12139 12145
intro 12146
mp 974 1572 8951
intro 12148
dne 12149
mp 248 12147 12150
intro 12151
mp 975 1572 1572
intro 12153
intro 12154
mp 977 1572 12155
intro 12156
dne 12157
mp 975 12152 12158
intro 12159
mp 977 1572 8967
intro 12161
dne 12162
mp 232 12160 12163
intro 12164
mp 978 12165 1572
mp 10118 1572 12166
intro 12167
gen 12168
mp 980 1572 12169
intro 12170
dne 12171
mp 10064 1572 12172
intro 12173
gen 12174
mp 983 1572 12175
intro 12176
dne 12177
mp 10009 1572 12178
intro 12179
gen 12180
mp 986 1572 12181
intro 12182
dne 12183
mp 9953 1572 12184
intro 12185
gen 12186
mp 989 1572 12187
intro 12188
dne 12189
intro 12190
gen 12191
gen 12192
gen 12193
gen 12194
gen 12195
mp 1069 9913 12196
intro 12197
imp 11899 89
all 12199
imp 858 89
all 12201
imp 12202 89
= 884 465
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
imp 454 12208
imp 12209 89
imp 12210 89
all 12211
imp 12212 89
all 12213
spec 482 255 1572
spec 12214 278 12215
spec 12203 5 12216
* 702 290
s 12218
= 7 12219
imp 12220 89
all 12221
imp 12222 89
* 1 12219
+ 12224 5
= 288 12225
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
imp 12223 12230
imp 12231 89
= 169 530
imp 12233 89
all 12234
imp 12235 89
* 1 530
+ 12237 17
= 255 12238
imp 12239 89
all 12240
imp 12241 89
imp 12242 89
imp 12236 12243
imp 12244 89
= 7 530
imp 12246 89
all 12247
imp 12248 89
+ 12237 5
= 255 12250
imp 12251 89
all 12252
imp 12253 89
imp 12254 89
imp 12249 12255
imp 12256 89
* 702 255
s 12258
= 169 12259
imp 12260 89
all 12261
imp 12262 89
* 1 12259
+ 12264 17
= 262 12265
imp 12266 89
all 12267
imp 12268 89
imp 12269 89
imp 12263 12270
imp 12271 89
= 7 12259
imp 12273 89
all 12274
imp 12275 89
+ 12264 5
= 262 12277
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
imp 12276 12282
imp 12283 89
imp 12284 104
imp 12272 12285
* 704 262
s 12287
= 169 12288
imp 12289 89
all 12290
imp 12291 89
* 1 12288
+ 12293 17
= 290 12294
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
imp 12292 12299
imp 12300 89
= 7 12288
imp 12302 89
all 12303
imp 12304 89
+ 12293 5
= 290 12306
imp 12307 89
all 12308
imp 12309 89
imp 12310 89
imp 12305 12311
imp 12312 89
imp 12313 104
imp 12301 12314
all 12315
spec 8609 17 8630
spec 12316 1 12317
spec 12286 5 12318
= 250 127
imp 12320 89
all 12321
imp 12322 89
= 703 278
imp 12324 89
all 12325
imp 12326 89
imp 12232 12284
imp 12327 12328
imp 10191 826
imp 811 12330
all 12331
spec 12332 17 1572
spec 12329 1 12333
mp 12323 12334 1572
mp 11899 12335 1572
mp 12257 12319 12336
mp 12245 12337 1572
subst 12232 1 5 12338 1572
mp 10672 1572 12339
intro 12340
gen 12341
mp 12200 12217 12342
intro 12343
dne 12344
intro 12345
intro 12346
intro 12347
gen 12348
gen 12349
gen 12350
gen 12351
gen 12352
gen 12353
gen 12354
mp 883 12198 12355
intro 12356
imp 510 416
imp 377 12358
all 12359
+ 278 17
+ 12361 1
= 12362 5
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 12360 12367
imp 12368 89
imp 12369 89
imp 377 12370
imp 12371 89
imp 12372 89
all 12373
+ 255 112
+ 12375 1
= 12376 5
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
imp 419 12381
imp 12382 89
imp 12383 89
imp 377 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
spec 429 113 1572
spec 12389 5 12390
= 703 2987
imp 12392 89
all 12393
imp 12394 89
+ 2992 127
= 17 12396
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
imp 12395 12401
imp 12402 89
= 169 262
imp 12404 89
all 12405
imp 12406 89
imp 12407 10162
all 12408
all 12409
imp 12410 89
imp 12403 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
all 12417
imp 12418 89
imp 826 779
imp 811 12420
all 12421
all 12422
imp 12423 89
all 12424
+ 278 1
= 12426 5
imp 12427 89
all 12428
imp 12429 89
= 8 278
imp 12431 89
all 12432
imp 12433 89
imp 12434 416
imp 377 12435
all 12436
= 2110 5
imp 12438 89
all 12439
imp 12440 89
imp 858 779
imp 12407 12442
all 12443
all 12444
imp 12445 89
all 12446
imp 12447 89
imp 12441 12448
imp 12437 12449
imp 377 12450
= 4362 5
imp 12452 89
all 12453
imp 12454 89
imp 10191 779
imp 654 12456
all 12457
all 12458
imp 12459 89
all 12460
imp 12461 89
imp 12455 12462
imp 419 12463
imp 377 12464
all 12465
= 4366 5
imp 12467 89
all 12468
imp 12469 89
imp 11368 779
imp 654 12471
all 12472
all 12473
imp 12474 89
all 12475
imp 12476 89
imp 12470 12477
imp 419 12478
imp 377 12479
all 12480
all 12481
spec 792 127 1572
spec 12482 112 12483
spec 12466 17 12484
spec 12451 1 12485
mp 377 12486 1572
mp 12360 12487 1572
= 12426 12361
imp 12489 89
all 12490
imp 12491 89
= 2110 12375
imp 12493 89
all 12494
imp 12495 89
imp 12380 12441
imp 12496 12497
= 4362 17
imp 12499 89
all 12500
imp 12501 89
imp 108 12455
imp 12502 12503
all 12504
+ 127 5
spec 125 127 1572
spec 12505 12506 12507
spec 12498 1 12508
= 12506 12506
spec 12490 5 1572
refl 12506
law 12512
mp 12510 12511 12513
intro 12514
mp 12492 12509 12515
mp 12366 12516 1572
mp 12430 12488 12517
* 933 5
s 12519
= 951 12520
imp 12521 89
all 12522
imp 12523 89
* 1 12520
+ 12525 278
= 17 12526
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
imp 12524 12531
imp 12532 89
= 169 290
imp 12534 89
all 12535
imp 12536 89
imp 12537 10192
all 12538
all 12539
imp 12540 89
imp 12533 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
= 703 2972
imp 12550 89
all 12551
imp 12552 89
+ 2977 127
= 5 12554
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
imp 12553 12559
imp 12560 89
= 127 7720
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
imp 7718 12566
imp 12567 89
= 112 7720
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
imp 7718 12573
imp 12574 89
imp 12568 12575
imp 12407 12576
all 12577
all 12578
imp 12579 89
imp 12561 12580
imp 12581 89
imp 12582 89
all 12583
imp 12434 562
imp 377 12585
all 12586
= 8 255
imp 12588 89
all 12589
imp 12590 89
imp 12591 640
imp 377 12592
all 12593
* 933 127
s 12595
= 169 12596
imp 12597 89
all 12598
imp 12599 89
* 1 12596
+ 12601 17
= 5 12602
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
imp 12600 12607
imp 12608 89
= 278 662
imp 12610 89
all 12611
imp 12612 89
imp 12613 89
imp 660 12614
imp 12615 89
imp 12616 676
imp 12537 12617
all 12618
all 12619
imp 12620 89
imp 12609 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
imp 412 12626
imp 12594 12627
imp 636 12628
imp 412 514
imp 377 12630
all 12631
= 5 12238
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
imp 12236 12637
imp 12638 89
= 255 819
imp 12640 89
all 12641
imp 12642 89
imp 12643 89
imp 817 12644
imp 12645 89
= 112 819
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
imp 817 12651
imp 12652 89
imp 12646 12653
imp 654 12654
all 12655
all 12656
imp 12657 89
imp 12639 12658
imp 12659 89
imp 12660 89
all 12661
imp 12662 89
imp 510 12663
imp 12632 12664
imp 506 12665
all 12666
spec 692 1 1572
spec 691 5 12668
spec 12667 112 12669
spec 12629 17 12670
mp 373 12671 1572
mp 12587 12672 1572
= 12376 17
imp 12674 89
all 12675
imp 12676 89
= 113 12375
imp 12678 89
all 12679
imp 12680 89
+ 262 127
= 128 12682
imp 12683 89
all 12684
imp 12685 89
+ 12682 1
= 12687 5
imp 12688 89
all 12689
imp 12690 89
imp 12691 764
imp 12686 12692
= 12426 17
imp 12694 89
all 12695
imp 12696 89
imp 108 12430
imp 12697 12698
all 12699
spec 125 17 1572
spec 12700 12361 12701
spec 12693 5 12702
+ 17 278
= 12704 12361
spec 12679 278 1572
+ 1 112
= 113 12707
spec 15 17 1572
spec 12708 278 12709
mp 12705 12706 12710
intro 12711
mp 12681 12703 12712
mp 12677 12713 1572
mp 117 12673 12714
= 934 953
imp 12716 89
all 12717
imp 12718 89
+ 958 255
= 17 12720
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
imp 12719 12725
imp 12726 89
= 169 288
imp 12728 89
all 12729
imp 12730 89
imp 11171 472
imp 12731 12732
all 12733
all 12734
imp 12735 89
imp 12727 12736
imp 12737 89
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
all 12742
imp 12743 89
spec 12742 1 1572
imp 858 12575
imp 12407 12746
all 12747
all 12748
imp 12749 89
imp 12561 12750
imp 12751 89
spec 12544 17 1572
mp 12561 1572 1572
= 278 8155
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
imp 8154 12759
imp 12760 89
= 127 8155
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
imp 8154 12766
imp 12767 89
imp 12761 12768
imp 2966 12769
= 278 819
imp 12771 89
all 12772
imp 12773 89
imp 12774 89
imp 817 12775
imp 12776 89
imp 12646 12777
imp 12731 12778
all 12779
spec 12780 5 1572
spec 12770 1 12781
mp 12407 12782 1572
imp 8404 12761
imp 2966 12784
imp 11171 12646
imp 12731 12786
all 12787
spec 12788 5 1572
spec 12785 1 12789
mp 12407 12790 1572
mp 858 12791 1572
mp 12568 12783 12792
intro 12793
intro 12794
gen 12795
gen 12796
mp 12749 12754 12797
intro 12798
mp 12752 12753 12799
intro 12800
mp 12546 12745 12801
intro 12802
intro 12803
mp 12579 1572 1572
intro 12805
intro 12806
mp 12581 1572 12807
intro 12808
dne 12809
mp 12579 12804 12810
intro 12811
intro 12754
intro 12813
mp 12581 1572 12814
intro 12815
dne 12816
mp 12561 12812 12817
intro 12818
mp 12582 12819 1572
mp 12744 1572 12820
intro 12821
gen 12822
mp 12584 12715 12823
intro 12824
dne 12825
mp 12549 1572 12826
intro 12827
gen 12828
mp 12425 12518 12829
intro 12830
dne 12831
intro 12832
mp 12366 1572 1572
intro 12834
intro 12835
mp 12368 1572 12836
intro 12837
dne 12838
mp 12366 12833 12839
intro 12840
mp 12360 1572 1572
intro 12842
intro 12843
mp 12368 1572 12844
intro 12845
dne 12846
mp 12360 12841 12847
intro 12848
mp 12369 1572 1572
intro 12850
intro 12851
mp 12371 1572 12852
intro 12853
dne 12854
mp 12369 12849 12855
intro 12856
mp 377 1572 1572
intro 12858
intro 12859
mp 12371 1572 12860
intro 12861
dne 12862
mp 377 12857 12863
intro 12864
mp 12372 12865 1572
mp 12419 1572 12866
intro 12867
gen 12868
mp 12374 12391 12869
intro 12870
dne 12871
gen 12872
gen 12873
gen 12874
gen 12875
mp 843 12357 12876
intro 12877
= 169 127
imp 12879 89
all 12880
imp 12881 89
imp 826 12575
imp 12882 12883
all 12884
all 12885
imp 12886 89
all 12887
imp 12888 89
imp 412 12889
all 12890
= 25 17
imp 12892 89
all 12893
imp 12894 89
spec 12890 5 1572
spec 92 5 1572
mp 12895 12896 12897
intro 12898
= 169 702
imp 12900 89
all 12901
imp 12902 89
imp 12903 12883
all 12904
all 12905
imp 12906 89
all 12907
imp 12908 89
imp 569 12909
imp 12890 12910
all 12911
= 2 17
imp 12913 89
all 12914
imp 12915 89
= 169 0
imp 12917 89
all 12918
imp 12919 89
imp 12920 780
all 12921
all 12922
imp 12923 89
all 12924
imp 12925 89
imp 12916 12926
ind 12890
= 0 465
imp 12929 89
all 12930
imp 12931 89
imp 12932 89
imp 454 12933
imp 12934 89
imp 7727 12935
imp 12920 12936
all 12937
all 12938
spec 12924 0 1572
= 169 17
imp 12941 89
all 12942
imp 12943 89
spec 181 5 1572
= 250 5
imp 12946 89
all 12947
imp 12948 89
imp 97 12949
imp 254 12950
= 703 17
imp 12952 89
all 12953
imp 12954 89
imp 108 8460
imp 12955 12956
all 12957
spec 125 6 1572
spec 12958 0 12959
spec 12951 5 12960
mp 12920 12961 1572
spec 97 5 1572
mp 12916 12962 12963
mp 12944 12945 12964
intro 12965
dne 12966
intro 12967
intro 12968
gen 12969
gen 12970
mp 12939 12940 12971
intro 12972
intro 12973
mp 12927 12928 12974
mp 412 1572 1572
= 169 704
imp 12977 89
all 12978
imp 12979 89
imp 858 676
imp 12980 12981
all 12982
all 12983
imp 12984 89
all 12985
imp 12986 89
imp 8162 89
all 12988
imp 826 89
all 12990
imp 12991 89
= 288 465
imp 12993 89
all 12994
imp 12995 89
imp 12996 89
imp 454 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
all 13002
spec 482 278 1572
spec 13003 127 13004
spec 12992 5 13005
= 169 933
imp 13007 89
all 13008
imp 13009 89
imp 10191 12653
imp 13010 13011
all 13012
all 13013
imp 13014 89
all 13015
imp 13016 89
= 169 11330
imp 13018 89
all 13019
imp 13020 89
+ 11335 17
= 5 13022
imp 13023 89
all 13024
imp 13025 89
imp 13026 89
imp 13021 13027
imp 13028 89
imp 12777 12653
imp 811 13030
all 13031
all 13032
imp 13033 89
imp 13029 13034
imp 13035 89
imp 13036 89
all 13037
= 233 278
imp 13039 89
all 13040
imp 13041 89
= 59 255
imp 13043 89
all 13044
imp 13045 89
imp 12434 13046
imp 377 13047
all 13048
* 704 255
s 13050
= 169 13051
imp 13052 89
all 13053
imp 13054 89
* 1 13051
+ 13056 17
= 5 13057
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
imp 13055 13062
imp 13063 89
= 255 851
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
imp 849 13069
imp 13070 89
= 112 851
imp 13072 89
all 13073
imp 13074 89
imp 13075 89
imp 849 13076
imp 13077 89
imp 13071 13078
imp 12407 13079
all 13080
all 13081
imp 13082 89
imp 13064 13083
imp 13084 89
imp 13085 89
all 13086
imp 13087 89
imp 12434 13088
imp 13049 13089
imp 13042 13090
= 233 255
imp 13092 89
all 13093
imp 13094 89
= 59 262
imp 13096 89
all 13097
imp 13098 89
imp 412 13099
imp 377 13100
all 13101
= 5 10665
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
imp 10663 13107
imp 13108 89
= 262 10184
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
imp 10182 13114
imp 13115 89
= 112 10184
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
imp 10182 13121
imp 13122 89
imp 13116 13123
imp 654 13124
all 13125
all 13126
imp 13127 89
imp 13109 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
imp 12591 13133
imp 13102 13134
imp 13095 13135
all 13136
= 290 662
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
imp 660 13142
imp 13143 89
imp 13144 676
imp 654 13145
all 13146
all 13147
imp 13148 89
imp 650 13149
imp 13150 89
imp 13151 89
all 13152
imp 13153 89
imp 412 13154
imp 643 13155
imp 636 13156
all 13157
all 13158
spec 692 5 1572
spec 13159 112 13160
spec 13137 17 13161
spec 13091 1 13162
mp 506 13163 1572
= 8 262
imp 13165 89
all 13166
imp 13167 89
imp 13168 13046
imp 377 13169
spec 13170 1 1572
mp 377 13171 1572
= 128 255
imp 13173 89
all 13174
imp 13175 89
= 25 278
imp 13177 89
all 13178
imp 13179 89
imp 12430 108
imp 13180 13181
spec 125 1 1572
spec 124 112 13183
spec 13182 278 13184
mp 510 13185 1572
mp 13176 13186 1572
mp 12591 13172 13187
intro 13188
intro 13189
gen 13190
mp 517 13164 13191
= 4362 127
imp 13193 89
all 13194
imp 13195 89
= 25 290
imp 13197 89
all 13198
imp 13199 89
imp 12470 108
imp 13200 13201
spec 124 255 13183
spec 13202 112 13203
= 8 290
imp 13205 89
all 13206
imp 13207 89
imp 8261 13208
= 8 288
imp 13210 89
all 13211
imp 13212 89
imp 858 13213
all 13214
= 8 884
imp 13216 89
all 13217
imp 13218 89
imp 12210 13219
all 13220
all 13221
spec 697 255 1572
spec 13222 278 13223
spec 13215 17 13224
spec 13209 1 13225
mp 8162 13226 1572
mp 13168 13204 13227
mp 13196 13228 1572
mp 510 13192 13229
= 169 935
imp 13231 89
all 13232
imp 13233 89
imp 11171 13078
imp 13234 13235
all 13236
all 13237
imp 13238 89
all 13239
imp 13240 89
spec 13239 1 1572
imp 2140 89
= 250 262
imp 13244 89
all 13245
imp 13246 89
= 255 8598
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
imp 8597 13252
imp 13253 89
= 127 8598
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
imp 8597 13259
imp 13260 89
imp 13254 13261
imp 13247 13262
= 278 10184
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
imp 10182 13268
imp 13269 89
imp 13116 13270
imp 12537 13271
all 13272
spec 13273 5 1572
spec 13263 1 13274
mp 811 13275 1572
= 7 7908
imp 13277 89
all 13278
imp 13279 89
+ 7913 5
= 891 13281
imp 13282 89
all 13283
imp 13284 89
imp 13285 89
imp 13280 13286
imp 13287 89
imp 13288 13254
imp 13247 13289
imp 11209 13116
imp 12537 13291
all 13292
spec 13293 5 1572
spec 13290 1 13294
mp 811 13295 1572
mp 10191 13296 1572
mp 12777 13276 13297
intro 13298
= 25 255
imp 13300 89
all 13301
imp 13302 89
imp 1406 12949
imp 121 13304
spec 210 5 1572
spec 13305 278 13306
= 250 6
imp 13308 89
all 13309
imp 13310 89
imp 13311 121
spec 400 5 1572
spec 13312 278 13313
mp 13010 13314 1572
mp 13303 13307 13315
mp 13243 13316 1572
mp 811 13299 13317
mp 12653 1572 13318
intro 13319
* 6 290
s 13321
= 169 13322
imp 13323 89
all 13324
imp 13325 89
* 1 13322
+ 13327 17
= 127 13328
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
imp 13326 13333
imp 13334 89
subst 4513 5 278 1572 5015
* 933 288
s 13337
= 7 13338
imp 13339 89
all 13340
imp 13341 89
* 1 13338
+ 13343 5
= 884 13344
imp 13345 89
all 13346
imp 13347 89
imp 13348 89
imp 13342 13349
imp 13350 89
* 935 290
s 13352
= 7 13353
imp 13354 89
all 13355
imp 13356 89
* 1 13353
+ 13358 5
= 127 13359
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
imp 13357 13364
imp 13365 89
= 703 13338
imp 13367 89
all 13368
imp 13369 89
+ 13343 127
= 884 13371
imp 13372 89
all 13373
imp 13374 89
imp 13375 89
imp 13370 13376
imp 13377 89
* 935 884
s 13379
= 951 13380
imp 13381 89
all 13382
imp 13383 89
* 1 13380
+ 13385 278
= 891 13386
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
imp 13384 13391
imp 13392 89
= 7 13380
imp 13394 89
all 13395
imp 13396 89
+ 13385 5
= 891 13398
imp 13399 89
all 13400
imp 13401 89
imp 13402 89
imp 13397 13403
imp 13404 89
imp 13405 6347
imp 13393 13406
* 1353 891
s 13408
= 169 13409
imp 13410 89
all 13411
imp 13412 89
* 1 13409
+ 13414 17
= 889 13415
imp 13416 89
all 13417
imp 13418 89
imp 13419 89
imp 13413 13420
imp 13421 89
= 7 13409
imp 13423 89
all 13424
imp 13425 89
+ 13414 5
= 889 13427
imp 13428 89
all 13429
imp 13430 89
imp 13431 89
imp 13426 13432
imp 13433 89
imp 13434 104
imp 13422 13435
all 13436
* 249 889
s 13438
= 169 13439
imp 13440 89
all 13441
imp 13442 89
* 1 13439
+ 13444 17
= 1231 13445
imp 13446 89
all 13447
imp 13448 89
imp 13449 89
imp 13443 13450
imp 13451 89
= 7 13439
imp 13453 89
all 13454
imp 13455 89
+ 13444 5
= 1231 13457
imp 13458 89
all 13459
imp 13460 89
imp 13461 89
imp 13456 13462
imp 13463 89
imp 13464 104
imp 13452 13465
all 13466
all 13467
= 1229 605
imp 13469 89
all 13470
imp 13471 89
imp 13472 89
imp 604 13473
imp 13474 89
= 1229 280
imp 13476 89
all 13477
imp 13478 89
imp 13479 89
imp 277 13480
imp 13481 89
imp 13482 104
imp 13475 13483
all 13484
all 13485
all 13486
spec 759 288 1572
spec 13487 290 13488
spec 13468 278 13489
spec 13437 112 13490
spec 13407 1 13491
mp 13378 13492 1572
mp 13351 13493 1572
subst 13366 112 1 13494 1572
intro 13495
* 6 884
s 13497
= 169 13498
imp 13499 89
all 13500
imp 13501 89
* 1 13498
+ 13503 17
= 891 13504
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
imp 13502 13509
imp 13510 89
subst 4504 278 5 13336 4506
subst 13511 5 278 13512 1572
mp 13351 13496 13513
subst 13335 278 5 13336 13514
mp 12653 1572 13515
intro 13516
mp 13243 13320 13517
intro 13518
dne 13519
intro 13520
intro 13521
gen 13522
gen 13523
mp 13014 13242 13524
intro 13525
intro 13526
mp 13033 1572 1572
intro 13528
intro 13529
mp 13035 1572 13530
intro 13531
dne 13532
mp 13033 13527 13533
intro 13534
mp 13029 1572 1572
intro 13536
intro 13537
mp 13035 1572 13538
intro 13539
dne 13540
mp 13029 13535 13541
intro 13542
mp 13036 13543 1572
mp 13241 1572 13544
intro 13545
gen 13546
mp 13038 13230 13547
intro 13548
dne 13549
mp 13017 1572 13550
intro 13551
gen 13552
mp 12989 13006 13553
intro 13554
dne 13555
mp 12987 1572 13556
intro 13557
gen 13558
mp 12888 12976 13559
intro 13560
dne 13561
intro 13562
= 25 168
imp 13564 89
all 13565
imp 13566 89
imp 186 108
imp 13567 13568
spec 124 193 13183
spec 13569 17 13570
spec 102 1 1572
mp 102 13571 13572
mp 569 13573 1572
mp 412 13563 13574
intro 13575
intro 13576
gen 13577
mp 12912 12975 13578
mp 12891 12899 13579
intro 13580
intro 13581
intro 13582
gen 13583
gen 13584
gen 13585
gen 13586
mp 793 12878 13587
intro 13588
+ 613 5
= 13590 278
imp 13591 89
all 13592
imp 13593 89
imp 13594 89
imp 277 13595
imp 13596 89
+ 613 17
= 13598 278
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
imp 604 13603
imp 13604 89
= 250 11330
imp 13606 89
all 13607
imp 13608 89
* 11330 1
+ 13610 112
= 13611 255
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
imp 13609 13616
imp 13617 89
+ 13610 5
= 13619 255
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
imp 11334 13624
imp 13625 89
imp 13626 1405
imp 13618 13627
* 13051 1
+ 13629 17
= 13630 262
imp 13631 89
all 13632
imp 13633 89
imp 13634 89
imp 13055 13635
imp 13636 89
= 7 13051
imp 13638 89
all 13639
imp 13640 89
+ 13629 5
= 13642 262
imp 13643 89
all 13644
imp 13645 89
imp 13646 89
imp 13641 13647
imp 13648 89
imp 13649 104
imp 13637 13650
all 13651
= 728 290
imp 13653 89
all 13654
imp 13655 89
imp 13656 89
imp 727 13657
imp 13658 89
= 436 290
imp 13660 89
all 13661
imp 13662 89
imp 13663 89
imp 434 13664
imp 13665 89
imp 13666 104
imp 13659 13667
all 13668
all 13669
spec 747 127 1572
spec 13670 449 13671
spec 13652 5 13672
spec 13628 1 13673
imp 11343 13626
* 656 1
+ 13676 5
= 13677 262
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
imp 660 13682
imp 13683 89
imp 669 13684
all 13685
= 290 465
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
imp 454 13691
imp 13692 89
= 456 290
imp 13694 89
all 13695
imp 13696 89
imp 13697 89
imp 454 13698
imp 13699 89
imp 13693 13700
all 13701
all 13702
spec 752 127 1572
spec 13703 112 13704
spec 13686 17 13705
spec 13675 5 13706
mp 612 13707 1572
mp 13605 13674 13708
spec 13675 1 13706
mp 287 13710 1572
mp 13597 13709 13711
intro 13712
intro 13713
gen 13714
gen 13715
gen 13716
gen 13717
gen 13718
mp 760 13589 13719
intro 13720
mp 454 1572 1572
intro 13722
intro 13723
mp 471 1572 13724
intro 13725
dne 13726
mp 454 1572 13727
mp 469 1572 1572
intro 13729
intro 13730
mp 471 1572 13731
intro 13732
dne 13733
spec 13600 1 1572
* 273 5
+ 13736 17
= 13737 1
subst 5765 127 465 1572 5767
= 13737 42
= 613 279
spec 66 450 1572
spec 13741 1 13742
refl 456
law 13744
subst 13740 455 464 13743 13745
subst 13738 465 127 13739 13746
mp 457 13735 13747
intro 13748
mp 13602 1572 13749
intro 13750
gen 13751
mp 468 13734 13752
intro 13753
dne 13754
mp 460 13728 13755
intro 13756
intro 13757
gen 13758
gen 13759
gen 13760
gen 13761
mp 753 13721 13762
intro 13763
imp 714 89
all 13765
= 112 17
+ 709 17
= 710 13768
= 5340 12707
= 127 112
imp 13770 13771
+ 1 278
= 13773 13
imp 13774 7276
all 13775
spec 46 112 1572
spec 13776 17 13777
spec 13772 709 13778
* 704 17
+ 13780 127
= 13781 1
* 704 1
+ 13783 112
+ 13780 112
= 13784 13785
imp 412 1405
imp 121 13787
spec 214 5 1572
spec 13788 1 13789
= 250 704
imp 13791 89
all 13792
imp 13793 89
= 703 933
imp 13795 89
all 13796
imp 13797 89
+ 2986 112
= 13799 255
+ 13783 127
= 13801 255
imp 13802 204
imp 13800 13803
imp 13798 13804
= 951 935
imp 13806 89
all 13807
imp 13808 89
+ 12519 127
= 13810 262
* 933 1
+ 13812 278
= 13813 262
imp 13814 204
imp 13811 13815
imp 13809 13816
all 13817
= 934 1353
imp 13819 89
all 13820
imp 13821 89
+ 952 278
= 13823 290
* 935 1
+ 13825 17
= 13826 290
imp 13827 204
imp 13824 13828
imp 13822 13829
all 13830
all 13831
= 703 1273
imp 13833 89
all 13834
imp 13835 89
+ 9538 112
= 13837 288
* 1353 1
+ 13839 17
= 13840 288
imp 13841 204
imp 13838 13842
imp 13836 13843
all 13844
all 13845
all 13846
= 710 884
= 713 884
imp 13849 204
imp 13848 13850
imp 708 13851
all 13852
all 13853
all 13854
all 13855
spec 722 278 1572
spec 13856 127 13857
spec 13847 17 13858
spec 13832 112 13859
spec 13818 1 13860
spec 13805 5 13861
mp 13794 13862 1572
mp 714 13863 1572
mp 711 13864 1572
mp 108 13790 13865
= 951 933
imp 13867 89
all 13868
imp 13869 89
= 13781 255
= 13784 255
imp 13872 412
imp 13871 13873
imp 13870 13874
= 934 935
imp 13876 89
all 13877
imp 13878 89
+ 12519 278
= 13880 262
+ 13812 127
= 13882 262
imp 13883 204
imp 13881 13884
imp 13879 13885
all 13886
= 1367 1353
imp 13888 89
all 13889
imp 13890 89
+ 952 255
= 13892 290
imp 13893 13828
imp 13891 13894
all 13895
all 13896
spec 13847 112 13858
spec 13897 17 13898
spec 13887 5 13899
spec 13875 1 13900
mp 708 13901 1572
mp 711 13902 1572
mp 714 13903 1572
mp 204 13866 13904
subst 4513 5 1 13905 5015
subst 5020 1 5 13906 5028
refl 13768
law 13908
subst 13786 5 1 13907 13909
= 1 13799
refl 713
law 13912
subst 13911 713 278 1572 13913
subst 9047 713 13768 13910 13914
subst 13782 278 13768 13915 1572
mp 13769 13779 13916
mp 13767 1572 13917
intro 13918
gen 13919
mp 13766 1572 13920
intro 13921
dne 13922
mp 37 1572 13923
intro 13924
gen 13925
mp 731 1572 13926
intro 13927
dne 13928
intro 13929
mp 739 1572 1572
intro 13931
intro 13932
mp 741 1572 13933
intro 13934
dne 13935
mp 739 13930 13936
intro 13937
mp 434 1572 1572
intro 13939
intro 13940
mp 741 1572 13941
intro 13942
dne 13943
mp 434 13938 13944
intro 13945
mp 742 13946 1572
intro 13947
mp 732 1572 1572
intro 13949
intro 13950
mp 734 1572 13951
intro 13952
dne 13953
mp 732 13948 13954
intro 13955
mp 727 1572 1572
intro 13957
intro 13958
mp 734 1572 13959
intro 13960
dne 13961
mp 727 13956 13962
intro 13963
mp 735 13964 1572
intro 13965
intro 13966
gen 13967
gen 13968
gen 13969
gen 13970
mp 748 13764 13971
intro 13972
s 13781
+ 13974 1
= 13975 13781
imp 13976 89
all 13977
imp 13978 89
spec 181 710 1572
+ 13799 1
= 13981 13781
imp 13982 89
all 13983
imp 13984 89
= 13975 13799
imp 13986 89
all 13987
imp 13988 89
* 933 112
+ 13990 278
s 13991
+ 13992 1
* 933 17
+ 13994 127
= 13993 13995
imp 13996 89
all 13997
imp 13998 89
+ 13995 1
= 14000 5
imp 14001 89
all 14002
imp 14003 89
= 13993 5
imp 14005 89
all 14006
imp 14007 89
imp 14004 14008
imp 13999 14009
* 935 127
+ 14011 255
s 14012
+ 14013 1
= 14014 17
imp 14015 89
all 14016
imp 14017 89
= 14014 5
imp 14019 89
all 14020
imp 14021 89
imp 108 14022
imp 14018 14023
all 14024
s 710
spec 125 14026 1572
spec 14025 713 14027
spec 14010 710 14028
+ 13780 704
+ 14030 1
= 14031 13799
imp 14032 89
all 14033
imp 14034 89
= 13975 14030
imp 14036 89
all 14037
imp 14038 89
+ 13990 933
= 13993 14040
imp 14041 89
all 14042
imp 14043 89
+ 14040 1
= 14045 5
imp 14046 89
all 14047
imp 14048 89
imp 14049 14008
imp 14044 14050
+ 709 702
spec 14025 14052 14027
spec 14051 713 14053
+ 13780 702
+ 14055 1
= 14056 14030
imp 14057 89
all 14058
imp 14059 89
= 13975 14055
imp 14061 89
all 14062
imp 14063 89
+ 13990 704
= 13993 14065
imp 14066 89
all 14067
imp 14068 89
+ 14065 1
= 14070 5
imp 14071 89
all 14072
imp 14073 89
imp 14074 14008
imp 14069 14075
+ 709 249
spec 14025 14077 14027
spec 14076 14052 14078
= 14026 14077
= 13974 1
imp 14081 14008
spec 110 14026 1572
spec 14082 14077 14083
= 1 14055
addS 709 112
law 14086
refl 14077
law 14088
subst 14085 14077 14026 14087 14089
mp 14080 14084 14090
mp 14064 14079 14091
+ 13780 1
= 14093 13780
imp 14094 89
all 14095
imp 14096 89
+ 13990 1
= 14098 13990
imp 14099 89
all 14100
imp 14101 89
+ 13990 5
= 14070 14103
imp 14104 89
all 14105
imp 14106 89
imp 8470 14107
imp 14102 14108
+ 14011 1
= 14110 14011
imp 14111 89
all 14112
imp 14113 89
+ 14011 17
+ 14115 1
+ 14011 5
= 14116 14117
imp 14118 89
all 14119
imp 14120 89
imp 108 14121
imp 14114 14122
all 14123
* 1353 278
+ 14125 1
= 14126 112
imp 14127 89
all 14128
imp 14129 89
+ 14125 17
+ 14131 1
= 14132 135
imp 14133 89
all 14134
imp 14135 89
imp 108 14136
imp 14130 14137
all 14138
all 14139
spec 144 709 1572
spec 14140 709 14141
spec 14124 249 14142
spec 14109 702 14143
spec 92 709 1572
mp 14097 14144 14145
mp 708 14146 1572
mp 14060 14092 14147
mp 14039 14054 14148
+ 2986 1
= 14150 13799
imp 14151 89
all 14152
imp 14153 89
= 14031 2986
imp 14155 89
all 14156
imp 14157 89
= 14045 13994
imp 14159 89
all 14160
imp 14161 89
+ 13994 1
= 14163 5
imp 14164 89
all 14165
imp 14166 89
imp 14167 14049
imp 14162 14168
+ 14011 935
+ 14170 1
= 14171 17
imp 14172 89
all 14173
imp 14174 89
= 14171 5
imp 14176 89
all 14177
imp 14178 89
imp 108 14179
imp 14175 14180
all 14181
spec 125 14052 1572
spec 14182 712 14183
spec 14169 713 14184
* 704 168
+ 14186 1
= 14187 2986
imp 14188 89
all 14189
imp 14190 89
= 14031 14186
imp 14192 89
all 14193
imp 14194 89
* 933 249
= 14045 14196
imp 14197 89
all 14198
imp 14199 89
+ 14196 1
= 14201 5
imp 14202 89
all 14203
imp 14204 89
imp 14205 14049
imp 14200 14206
* 702 6
spec 14182 14208 14183
spec 14207 712 14209
= 14052 14208
= 14030 1
imp 14212 14049
spec 110 14052 1572
spec 14213 14208 14214
= 1 14186
mulS 702 5
law 14217
refl 14208
law 14219
subst 14216 14208 14052 14218 14220
mp 14211 14215 14221
mp 14195 14210 14222
= 951 704
imp 14224 89
all 14225
imp 14226 89
= 934 933
imp 14228 89
all 14229
imp 14230 89
= 14201 12519
imp 14232 89
all 14233
imp 14234 89
imp 12949 14235
imp 14231 14236
= 1367 935
imp 14238 89
all 14239
imp 14240 89
* 935 17
+ 14242 1
= 14243 952
imp 14244 89
all 14245
imp 14246 89
imp 108 14247
imp 14241 14248
all 14249
= 1354 112
imp 14251 89
all 14252
imp 14253 89
* 1353 17
+ 14255 1
= 14256 148
imp 14257 89
all 14258
imp 14259 89
imp 108 14260
imp 14254 14261
all 14262
all 14263
spec 157 702 1572
spec 14264 702 14265
spec 14250 6 14266
spec 14237 1 14267
spec 92 702 1572
mp 14227 14268 14269
mp 186 14270 1572
mp 14191 14223 14271
mp 14158 14185 14272
= 713 713
spec 14152 17 1572
mp 14274 14275 13913
intro 14276
mp 14154 14273 14277
mp 14035 14149 14278
mp 13989 14029 14279
= 713 710
= 13799 1
imp 14282 14004
spec 110 713 1572
spec 14283 710 14284
= 1 13781
refl 710
law 14287
subst 14286 710 278 1572 14288
subst 14282 278 710 14289 1572
mp 14281 14285 14290
mp 13985 14280 14291
mp 13979 13980 14292
intro 14293
imp 204 89
spec 700 1 1572
spec 699 5 14296
mp 14295 14297 1572
mp 186 14294 14298
intro 14299
dne 14300
intro 14301
intro 14302
intro 14303
gen 14304
gen 14305
gen 14306
gen 14307
gen 14308
gen 14309
mp 723 13973 14310
intro 14311
imp 5020 89
spec 210 1 1572
spec 209 5 14314
imp 420 412
spec 206 5 1572
spec 14316 1 14317
mp 200 14318 1572
mp 204 14315 14319
imp 1405 121
spec 110 5 1572
spec 14321 1 14322
subst 5020 1 5 1572 5028
mp 104 14323 14324
mp 108 1572 14325
intro 14326
mp 14313 14320 14327
intro 14328
gen 14329
gen 14330
mp 701 14312 14331
intro 14332
+ 5 464
= 14334 127
spec 13178 464 1572
* 5 273
+ 17 14337
= 14338 1
= 25 42
spec 15 5 1572
spec 14340 464 14341
subst 14339 465 127 13739 14342
mp 14335 14336 14343
intro 14344
mp 13180 1572 14345
intro 14346
gen 14347
mp 468 13734 14348
intro 14349
dne 14350
intro 14351
gen 14352
gen 14353
gen 14354
gen 14355
mp 698 14333 14356
intro 14357
= 7 127
imp 14359 89
all 14360
imp 14361 89
* 11966 1
* 11330 17
s 14364
= 14363 14365
imp 14366 89
all 14367
imp 14368 89
imp 14362 14369
all 14370
imp 14371 89
all 14372
imp 204 514
imp 377 14374
all 14375
* 6 255
s 14377
* 14378 1
* 257 17
s 14380
= 14379 14381
imp 14382 89
all 14383
imp 14384 89
imp 569 14385
all 14386
imp 14387 89
all 14388
imp 14389 89
imp 14376 14390
imp 506 14391
spec 586 17 1572
spec 14392 5 14393
mp 636 14394 1572
mp 643 14395 1572
+ 11335 112
= 5 14397
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
imp 13609 14402
imp 14403 89
imp 826 12653
imp 811 14405
all 14406
all 14407
imp 14408 89
imp 14404 14409
imp 14410 89
imp 14411 89
all 14412
imp 14413 89
s 13736
* 272 278
+ 14416 17
* 14415 14417
+ 278 14418
= 14419 605
imp 14420 89
all 14421
imp 14422 89
imp 14423 89
imp 604 14424
imp 14425 89
* 13051 112
s 14427
* 13050 262
+ 14429 127
* 14428 14430
+ 262 14431
= 14432 662
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
imp 660 14437
imp 14438 89
imp 669 14439
imp 654 14440
all 14441
all 14442
imp 14443 89
imp 14426 14444
imp 14445 89
s 455
* 449 127
+ 14448 5
* 14447 14449
+ 127 14450
spec 14412 14451 1572
= 25 272
imp 14453 89
all 14454
imp 14455 89
imp 121 13311
spec 175 5 1572
spec 14457 449 14458
= 128 272
imp 14460 89
all 14461
imp 14462 89
= 25 127
imp 14464 89
all 14465
imp 14466 89
= 113 278
imp 14468 89
all 14469
imp 14470 89
imp 12430 121
imp 14471 14472
= 128 17
imp 14474 89
all 14475
imp 14476 89
imp 108 764
imp 14477 14478
all 14479
spec 125 5 1572
spec 14480 112 14481
spec 14473 449 14482
mp 14467 14483 1572
+ 9020 1
= 14485 272
imp 14486 89
all 14487
imp 14488 89
= 128 9020
imp 14490 89
all 14491
imp 14492 89
= 12426 8109
imp 14494 89
all 14495
imp 14496 89
+ 8109 1
= 14498 5
imp 14499 89
all 14500
imp 14501 89
imp 14502 12430
imp 14497 14503
= 2110 17
imp 14505 89
all 14506
imp 14507 89
imp 108 12441
imp 14508 14509
all 14510
spec 125 112 1572
spec 14511 218 14512
spec 14504 449 14513
= 112 218
imp 6347 12430
spec 110 112 1572
spec 14516 218 14517
= 1 9020
spec 56 112 1572
refl 218
law 14521
subst 14519 218 112 14520 14522
mp 14515 14518 14523
mp 14493 14514 14524
= 128 127
imp 14526 89
all 14527
imp 14528 89
= 233 249
imp 14530 89
all 14531
imp 14532 89
= 233 702
imp 14534 89
all 14535
imp 14536 89
= 14498 709
imp 14538 89
all 14539
imp 14540 89
imp 12430 14541
imp 14537 14542
= 233 704
imp 14544 89
all 14545
imp 14546 89
+ 9083 1
= 14548 2986
imp 14549 89
all 14550
imp 14551 89
imp 108 14552
imp 14547 14553
all 14554
= 14548 148
imp 14556 89
all 14557
imp 14558 89
imp 108 14559
imp 636 14560
all 14561
all 14562
spec 157 51 1572
spec 14563 168 14564
spec 14555 112 14565
spec 14543 112 14566
spec 368 17 1572
mp 14533 14567 14568
spec 92 112 1572
mp 14529 14569 14570
mp 14489 14525 14571
mp 14463 14484 14572
mp 14456 14459 14573
mp 604 1572 14574
* 1 14449
+ 14576 127
* 14577 450
+ 14578 5
= 14451 14579
spec 14421 14577 1572
s 613
* 14582 14417
+ 278 14583
* 1 14417
+ 14585 278
* 14586 273
+ 14587 17
= 14584 14588
s 13610
* 11329 255
+ 14591 5
* 14590 14592
+ 255 14593
* 1 14592
+ 14595 255
* 14596 11330
+ 14597 5
= 14594 14598
all 14599
s 13629
* 13050 17
+ 14602 5
* 14601 14603
+ 17 14604
* 1 14603
+ 14606 17
* 14607 13051
+ 14608 5
= 14605 14609
all 14610
all 14611
spec 599 449 1572
spec 14612 127 14613
spec 14600 5 14614
spec 14589 1 14615
mp 14580 14581 14616
intro 14617
mp 14423 14575 14618
intro 14619
mp 14426 1572 14620
= 13676 14431
imp 14622 89
all 14623
imp 14624 89
* 10659 1
= 14626 5
imp 14627 89
all 14628
imp 14629 89
= 4389 10665
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
imp 10663 14635
imp 14636 89
imp 14630 14637
imp 10672 14638
+ 14591 112
* 14365 14640
= 169 12219
imp 14642 89
all 14643
imp 14644 89
+ 12224 17
= 288 14646
imp 14647 89
all 14648
imp 14649 89
imp 14650 89
imp 14645 14651
imp 14652 89
* 12219 1
= 14654 5
imp 14655 89
all 14656
imp 14657 89
+ 288 5
= 14659 14646
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
imp 14645 14664
imp 14665 89
imp 14658 14666
imp 14653 14667
all 14668
* 8014 1
= 14670 5
imp 14671 89
all 14672
imp 14673 89
+ 884 5
= 14675 8020
imp 14676 89
all 14677
imp 14678 89
imp 14679 89
imp 8018 14680
imp 14681 89
imp 14674 14682
imp 8027 14683
all 14684
all 14685
+ 891 5
= 14687 605
imp 14688 89
all 14689
imp 14690 89
imp 14691 89
imp 604 14692
imp 14693 89
imp 617 14694
imp 11685 14695
all 14696
all 14697
all 14698
spec 631 255 1572
spec 14699 278 14700
spec 14686 5 14701
spec 14669 1 14702
spec 14639 14641 14703
mp 669 14704 1572
= 13676 14428
imp 14706 89
all 14707
imp 14708 89
* 933 262
s 14710
* 14711 127
s 14712
= 14626 14713
imp 14714 89
all 14715
imp 14716 89
* 14713 5
= 14626 14718
imp 14719 89
all 14720
imp 14721 89
imp 14717 14722
= 14654 17
imp 14724 89
all 14725
imp 14726 89
= 14654 69
imp 14728 89
all 14729
imp 14730 89
imp 14727 14731
all 14732
spec 397 11966 1572
spec 14733 14365 14734
spec 14723 14640 14735
= 7 255
imp 14737 89
all 14738
imp 14739 89
* 11751 1
= 14741 14713
imp 14742 89
all 14743
imp 14744 89
imp 14740 14745
spec 14746 5 1572
mp 654 14747 1572
mp 14709 14736 14748
mp 14625 14705 14749
intro 14750
intro 14751
gen 14752
gen 14753
mp 14443 14621 14754
intro 14755
mp 14446 14452 14756
intro 14757
mp 14414 1572 14758
intro 14759
gen 14760
mp 14373 14396 14761
intro 14762
dne 14763
intro 14764
intro 14765
intro 14766
gen 14767
gen 14768
gen 14769
gen 14770
mp 693 14358 14771
intro 14772
mp 604 1572 1572
intro 14774
intro 14775
mp 611 1572 14776
intro 14777
dne 14778
mp 604 1572 14779
mp 609 1572 1572
intro 14781
intro 14782
mp 611 1572 14783
intro 14784
dne 14785
+ 255 17
= 14787 14397
imp 14788 89
all 14789
imp 14790 89
= 13610 17
imp 14792 89
all 14793
+ 262 112
+ 13056 127
= 14795 14796
imp 14797 89
all 14798
imp 14799 89
* 8 11330
+ 14801 112
= 14787 14802
spec 14798 8 1572
* 18 13051
+ 14805 127
= 12707 14806
* 5 11330
+ 14808 112
subst 5049 255 14809 1572 5051
* 17 13051
+ 14811 127
+ 14812 1
= 14813 14806
* 13051 5
= 1 14815
refl 13610
law 14817
subst 14816 13610 17 1572 14818
subst 2088 17 13610 14819 2096
+ 14812 14815
= 14821 1
* 127 278
* 1 14823
* 1 278
* 5 14823
* 5 278
+ 14827 112
+ 14826 14828
+ 5 14829
+ 14825 14830
+ 14824 14831
+ 1 14832
= 1 14806
= 14806 1
+ 14826 14827
+ 5 14836
+ 14825 14837
+ 14824 14838
+ 1 14839
+ 14840 112
* 278 255
* 5 14842
* 17 14842
* 17 255
+ 14844 14845
+ 17 14846
+ 1328 14847
+ 14843 14848
+ 5 14849
+ 14850 127
= 14851 1
+ 14839 112
+ 1 14853
+ 14849 127
+ 5 14855
= 14856 8
= 14855 1
+ 14838 112
+ 14824 14859
+ 14848 127
+ 14843 14861
+ 14843 1
= 14862 14863
= 14861 1
+ 14837 112
+ 14825 14866
+ 14847 127
+ 1328 14868
+ 1328 1
= 14869 14870
= 14868 1
+ 14836 112
+ 5 14873
+ 14846 127
+ 17 14875
= 14876 25
+ 14846 1
+ 14845 1
+ 14844 14879
= 14878 14880
* 255 262
* 112 14882
+ 14883 5
+ 14884 1
+ 14883 8
= 14885 14886
all 14887
spec 23 14826 1572
spec 14888 14827 14889
spec 14881 112 14890
refl 14874
law 14892
subst 14877 14873 14829 14891 14893
+ 14847 1
+ 17 14878
= 14895 14896
+ 112 8
= 159 14898
all 14899
spec 23 5 1572
spec 14900 14836 14901
spec 14897 112 14902
subst 14872 14874 14830 14894 14903
refl 14867
law 14905
subst 14871 14866 14830 14904 14906
+ 14848 1
+ 1328 14895
= 14908 14909
* 17 262
+ 14911 5
+ 14912 1
+ 14911 8
= 14913 14914
all 14915
spec 23 14825 1572
spec 14916 14837 14917
spec 14910 112 14918
subst 14865 14867 14831 14907 14919
refl 14860
law 14921
subst 14864 14859 14831 14920 14922
+ 14849 1
+ 14843 14908
= 14924 14925
* 17 14882
+ 14927 5
+ 14928 1
+ 14927 8
= 14929 14930
all 14931
spec 23 14824 1572
spec 14932 14838 14933
spec 14926 112 14934
subst 14858 14860 14832 14923 14935
refl 14854
law 14937
subst 14857 14853 14832 14936 14938
+ 14850 1
+ 5 14924
= 14940 14941
spec 23 1 1572
spec 22 14839 14943
spec 14942 112 14944
subst 14852 14854 14833 14939 14945
= 14806 5340
= 14805 1
+ 14823 278
+ 51 14949
* 13 14950
+ 5 17
+ 14842 255
+ 51 14953
* 14952 14954
= 14955 1
+ 14824 14825
+ 1 14957
+ 14958 14837
+ 14843 1328
+ 5 14960
+ 14961 14847
= 14962 1
+ 14957 14837
+ 1 14964
+ 14960 14847
+ 5 14966
= 14967 8
+ 14960 1
+ 14843 14870
= 14969 14970
spec 14932 14825 14933
spec 14971 14837 14972
refl 14965
law 14974
subst 14968 14964 14839 14973 14975
+ 14961 1
+ 5 14969
= 14977 14978
spec 22 14957 14943
spec 14979 14837 14980
subst 14963 14965 14840 14976 14981
* 1 14950
* 5 14950
+ 14983 14984
* 5 14954
* 17 14954
+ 14986 14987
= 14988 1
+ 14958 14984
+ 14961 14987
= 14991 14977
= 14987 1
* 5 51
* 5 14949
+ 14994 14995
* 17 51
* 17 14953
+ 14997 14998
= 14999 1
+ 5 14995
+ 17 14998
= 15002 25
+ 14842 1
* 17 15004
+ 14844 70
= 15005 15006
* 112 8
+ 148 386
= 15008 15009
all 15010
spec 74 5 1572
spec 15011 14823 15012
spec 15007 278 15013
refl 15001
law 15015
subst 15003 14995 14836 15014 15016
+ 1 14998
= 14999 15018
spec 53 5 1572
refl 14996
law 15021
subst 15019 14994 5 15020 15022
subst 15000 15001 14837 15017 15023
* 17 233
+ 14997 70
= 15025 15026
spec 15011 51 15012
spec 15027 14949 15028
subst 14993 14996 14837 15024 15029
refl 14990
law 15031
subst 14992 14984 14837 15030 15032
+ 1 14987
= 14988 15034
= 14986 1
* 1 14949
+ 52 15037
* 5 14953
+ 14994 15039
= 15040 1
+ 1 15037
+ 5 15039
= 15043 8
* 5 15004
+ 14843 59
= 15045 15046
spec 74 1 1572
spec 73 14823 15048
spec 15047 278 15049
refl 15042
law 15051
subst 15044 15037 14957 15050 15052
+ 1 15039
= 15040 15054
spec 53 1 1572
refl 15038
law 15057
subst 15055 52 1 15056 15058
subst 15041 15042 14958 15053 15059
* 5 233
+ 14994 59
= 15061 15062
spec 73 51 15048
spec 15063 14949 15064
subst 15036 15038 14958 15060 15065
refl 14985
law 15067
subst 15035 14983 14958 15066 15068
subst 14989 14990 14959 15033 15069
* 14952 1
+ 59 70
= 15071 15072
spec 80 1 1572
spec 79 5 15074
spec 15073 14950 15075
subst 14956 14985 14959 15070 15076
subst 14956 14959 14840 14982 15077
* 13 11330
* 14952 13051
= 15080 15071
= 13051 1
+ 14949 51
+ 14953 51
= 15084 1
+ 51 278
+ 14823 15086
+ 14842 233
+ 51 15004
= 15088 15089
+ 14882 8
+ 14882 1
+ 5 15092
= 15091 15093
all 15094
spec 34 14823 1572
spec 15095 51 15096
spec 15090 278 15097
+ 278 51
+ 14823 15099
+ 14842 4449
= 15101 15004
+ 1 255
= 2110 15103
spec 15 278 1572
spec 15104 51 15105
refl 15100
law 15107
subst 15102 15099 15086 15106 15108
+ 14953 1
+ 14842 2110
= 15110 15111
+ 14882 5
+ 15113 1
= 15114 15091
all 15115
spec 23 14823 1572
spec 15116 278 15117
spec 15112 51 15118
subst 15085 15100 15087 15109 15119
subst 15085 15087 14950 15098 15120
s 14949
= 1 15084
+ 14949 0
s 15124
+ 14953 0
s 15126
= 15127 193
add0 14949
law 15129
refl 15125
law 15131
subst 15128 15124 14949 15130 15132
addS 14949 0
law 15134
subst 15085 15125 15122 15133 15135
refl 15083
law 15137
subst 15123 15083 15122 15136 15138
= 13051 193
= 13050 1
+ 51 127
* 15142 278
* 15086 255
= 15144 1
+ 278 14823
spec 15104 14823 15105
+ 8109 14823
+ 7991 14842
+ 1 14842
= 15149 15150
spec 56 278 1572
refl 15148
law 15153
subst 15151 8109 278 15152 15154
* 15086 1
+ 55 1329
= 15156 15157
+ 51 5
* 15159 1
+ 55 59
= 15160 15161
all 15162
spec 80 51 1572
spec 15163 127 15164
spec 15158 278 15165
subst 15145 15148 15146 15155 15166
subst 15145 15146 14949 15147 15167
= 13050 1332
= 704 1
+ 127 51
= 12426 13773
spec 15 127 1572
spec 15172 51 15173
= 1 15099
= 15099 1
+ 127 0
s 15177
s 2105
= 15179 193
add0 127
law 15181
refl 15178
law 15183
subst 15180 15177 127 15182 15184
addS 127 0
law 15186
subst 15176 15178 702 15185 15187
refl 15171
law 15189
subst 15175 15171 702 15188 15190
subst 15170 15171 15142 15174 15191
refl 11329
law 15193
subst 15169 702 15142 15192 15194
subst 15141 15143 14949 15168 15195
refl 11330
law 15197
subst 15140 11329 14949 15196 15198
subst 15082 15122 15083 15139 15199
subst 15082 15083 14950 15121 15200
refl 15079
law 15202
subst 15081 11330 14950 15201 15203
= 14805 13056
spec 14340 1 14341
refl 14801
law 15207
subst 15205 8 13 15206 15208
subst 14948 15079 14951 15204 15209
subst 14948 14951 14840 15078 15210
refl 14802
law 15212
subst 14947 14801 14840 15211 15213
subst 14835 14841 14833 14946 15214
subst 14834 14802 14833 15215 15213
+ 14830 14958
+ 14845 127
+ 14844 15218
+ 17 15219
+ 15220 14961
= 15221 1
+ 14825 14829
+ 14824 15223
+ 1 15224
+ 5 15225
+ 1328 15219
+ 14843 15227
+ 5 15228
+ 17 15229
= 15230 1
+ 5 15224
+ 1 15232
+ 17 15228
+ 5 15234
= 15235 8
= 15234 1
+ 5 15223
+ 14824 15238
+ 17 15227
+ 14843 15240
= 15241 14863
+ 17 14870
+ 1328 25
= 15243 15244
+ 5 113
= 14898 15246
all 15247
spec 34 5 1572
spec 15248 14825 15249
spec 15245 14829 15250
refl 15239
law 15252
subst 15242 15238 14831 15251 15253
+ 17 14863
+ 14843 25
= 15255 15256
spec 15248 14824 15249
spec 15257 15223 15258
subst 15237 15239 14832 15254 15259
refl 15233
law 15261
subst 15236 15232 14832 15260 15262
spec 15248 1 15249
spec 32 15224 15264
subst 15231 15233 14833 15263 15265
+ 14829 14958
+ 5 15267
+ 15219 14961
+ 17 15269
= 15270 25
= 15269 1
+ 14825 14828
+ 14824 15273
+ 1 15274
+ 14826 15275
+ 1328 15218
+ 14843 15277
+ 5 15278
+ 14844 15279
= 15280 1
+ 14826 15274
+ 1 15282
+ 14844 15278
+ 5 15284
= 15285 8
= 15284 1
+ 14826 15273
+ 14824 15288
+ 14844 15277
+ 14843 15290
= 15291 14863
+ 14844 14870
+ 14844 1
+ 1328 15294
= 15293 15295
+ 14883 1
+ 5 15297
= 14886 15298
all 15299
spec 34 14826 1572
spec 15300 14825 15301
spec 15296 14828 15302
refl 15289
law 15304
subst 15292 15288 15223 15303 15305
+ 14844 14863
+ 14843 15294
= 15307 15308
spec 15300 14824 15301
spec 15309 15273 15310
subst 15287 15289 15224 15306 15311
refl 15283
law 15313
subst 15286 15282 15224 15312 15314
+ 14844 8
+ 5 15294
= 15316 15317
spec 15300 1 15301
spec 15318 15274 15319
subst 15281 15283 15225 15315 15320
+ 14828 14958
+ 14826 15322
+ 15218 14961
+ 14844 15324
= 15325 15294
= 15324 1
+ 14825 112
+ 14824 15328
+ 1 15329
+ 14827 15330
+ 1328 127
+ 14843 15332
+ 5 15333
+ 14845 15334
= 15335 1
+ 14827 15329
+ 1 15337
+ 14845 15333
+ 5 15339
= 15340 8
= 15339 1
+ 14827 15328
+ 14824 15343
+ 14845 15332
+ 14843 15345
= 15346 14863
+ 14845 14870
+ 1328 14879
= 15348 15349
* 112 262
+ 15351 8
+ 15351 1
+ 5 15353
= 15352 15354
all 15355
spec 34 14827 1572
spec 15356 14825 15357
spec 15350 112 15358
refl 15344
law 15360
subst 15347 15343 15273 15359 15361
+ 14845 14863
+ 14843 14879
= 15363 15364
spec 15356 14824 15357
spec 15365 15328 15366
subst 15342 15344 15274 15362 15367
refl 15338
law 15369
subst 15341 15337 15274 15368 15370
+ 14845 8
+ 5 14879
= 15372 15373
spec 15356 1 15357
spec 15374 15329 15375
subst 15336 15338 15275 15371 15376
+ 112 14958
+ 14827 15378
+ 127 14961
+ 14845 15380
= 15381 14879
= 15380 1
+ 112 14957
+ 1 15384
+ 127 14960
+ 5 15386
= 15387 8
= 15386 1
+ 112 14825
+ 14824 15390
+ 127 1328
+ 14843 15392
= 15393 14863
spec 5341 14825 5342
refl 15391
law 15396
subst 15394 15390 15328 15395 15397
+ 127 14863
+ 14843 128
= 15399 15400
+ 278 8
+ 5 12426
= 15402 15403
all 15404
spec 34 112 1572
spec 15405 14824 15406
spec 15401 14825 15407
subst 15389 15391 15329 15398 15408
refl 15385
law 15410
subst 15388 15384 15329 15409 15411
+ 127 8
+ 5 128
= 15413 15414
spec 15405 1 15406
spec 15415 14957 15416
subst 15383 15385 15330 15412 15417
refl 15379
law 15419
subst 15382 15378 15330 15418 15420
+ 15218 1
+ 14845 128
= 15422 15423
+ 15351 5
+ 15425 1
= 15426 15352
all 15427
spec 23 14827 1572
spec 15428 112 15429
spec 15424 14958 15430
subst 15327 15379 15331 15421 15431
subst 15327 15331 15275 15377 15432
refl 15323
law 15434
subst 15326 15322 15275 15433 15435
+ 15219 1
+ 14844 15422
= 15437 15438
spec 14888 14828 14889
spec 15439 14958 15440
subst 15272 15323 15276 15436 15441
subst 15272 15276 15225 15321 15442
refl 15268
law 15444
subst 15271 15267 15225 15443 15445
+ 15220 1
+ 17 15437
= 15447 15448
spec 14900 14829 14901
spec 15449 14958 15450
subst 15222 15268 15226 15446 15451
subst 15222 15226 14833 15266 15452
+ 14830 13610
+ 15220 14815
= 15455 15447
= 14815 1
* 14950 1
* 14954 5
= 15459 1
* 14949 1
+ 55 15461
* 14953 5
+ 234 15463
= 15464 1
+ 1 15461
+ 5 15463
= 15467 8
= 15463 1
* 14823 1
+ 15470 1329
* 14842 5
* 255 5
+ 15472 15473
= 15474 1
+ 14824 1329
+ 14843 15473
= 15477 14863
= 1887 1332
spec 66 278 1572
spec 15479 1 15480
refl 15476
law 15482
subst 15478 1329 14825 15481 15483
+ 1 15473
= 15474 15485
= 15472 1
* 127 14825
* 278 1328
= 15489 1
* 9512 278
* 14827 1
* 5 1329
= 15492 15493
spec 86 1 1572
spec 85 127 15495
spec 15494 278 15496
* 5206 278
* 5186 255
= 15499 1332
= 1329 14825
spec 66 127 1572
spec 15501 1 15502
refl 15498
law 15504
subst 15500 5206 9512 15503 15505
= 1 15499
* 15473 1
* 255 59
= 15508 15509
all 15510
spec 86 127 1572
spec 15511 1 15512
spec 5189 278 15513
subst 15507 15498 15488 15514 15505
subst 15490 15498 15491 15506 15515
subst 15490 15491 14824 15497 15516
* 127 1329
* 278 15473
= 15519 1329
refl 15518
law 15521
subst 15520 1329 14825 15481 15522
* 14842 1
* 278 1887
= 15524 15525
spec 15511 278 15512
spec 15526 1 15527
subst 15487 15518 15488 15523 15528
subst 15487 15488 14824 15517 15529
refl 15471
law 15531
subst 15486 15470 14824 15530 15532
subst 15475 15476 14957 15484 15533
* 14953 1
+ 15524 1887
= 15535 15536
* 15113 1
* 14882 1
+ 15539 59
= 15538 15540
all 15541
spec 80 14823 1572
spec 15542 278 15543
spec 15537 1 15544
subst 15469 15471 14957 15534 15545
refl 15466
law 15547
subst 15468 15461 14957 15546 15548
+ 1 15463
= 15464 15550
spec 56 1 1572
refl 15462
law 15553
subst 15551 55 1 15552 15554
subst 15465 15466 14958 15549 15555
* 14954 1
+ 55 15535
= 15557 15558
spec 15163 14949 15164
spec 15559 1 15560
subst 15460 15462 14958 15556 15561
= 14815 64
subst 15563 11330 14950 15201 14818
subst 15457 15458 14958 15562 15564
refl 15454
law 15566
subst 15456 13610 14958 15565 15567
+ 1 14815
= 14821 15569
= 14812 1
= 14812 5340
= 14811 1
= 14811 70
refl 14808
law 15575
subst 15574 11330 14950 15201 15576
subst 15573 14984 14837 15030 15577
refl 14809
law 15579
subst 15572 14808 14837 15578 15580
subst 15571 14866 14830 14904 15581
+ 14809 13610
refl 15583
law 15584
subst 15570 14809 14830 15582 15585
subst 14822 15454 15217 15568 15586
subst 14822 15217 14833 15453 15587
subst 14822 14833 14802 15216 15588
subst 14814 13610 17 14820 15589
subst 14807 14809 255 14810 15590
mp 14803 14804 15591
intro 15592
mp 14800 1572 15593
intro 15594
gen 15595
mp 14794 1572 15596
intro 15597
dne 15598
mp 14791 1572 15599
intro 15600
gen 15601
mp 608 14786 15602
intro 15603
dne 15604
mp 622 14780 15605
intro 15606
intro 15607
intro 15608
gen 15609
gen 15610
gen 15611
gen 15612
gen 15613
mp 632 14773 15614
intro 15615
+ 1874 17
* 794 15617
+ 112 15618
= 15619 1
* 5 112
* 1 15621
* 17 112
* 1 15623
* 112 112
* 17 15625
* 1 15626
+ 17 15623
+ 5 15628
+ 15627 15629
+ 15624 15630
+ 15622 15631
+ 64 15632
* 5 15617
+ 15634 112
* 15635 702
+ 15636 17
= 1 15637
= 15637 1
+ 15627 15628
+ 15624 15640
+ 15622 15641
+ 64 15642
+ 15643 5
* 5 17
* 17 127
* 5 15646
* 112 127
* 5 15648
* 127 127
* 112 15650
* 5 15651
+ 112 15648
+ 15652 15653
+ 15649 15654
+ 15647 15655
+ 15645 15656
+ 15657 17
= 15658 1
+ 15642 5
+ 64 15660
+ 15656 17
+ 15645 15662
+ 15645 1
= 15663 15664
= 15662 1
+ 15641 5
+ 15622 15667
+ 15655 17
+ 15647 15669
+ 15647 1
= 15670 15671
= 15669 1
+ 15640 5
+ 15624 15674
+ 15654 17
+ 15649 15676
+ 15649 1
= 15677 15678
= 15676 1
+ 15628 5
+ 15627 15681
+ 15653 17
+ 15652 15683
+ 15652 1
= 15684 15685
= 15683 1
+ 5 15623
+ 17 15688
+ 112 25
+ 17 113
= 15690 15691
all 15415
spec 34 17 1572
spec 15693 5 15694
spec 15692 15623 15695
+ 15623 5
+ 17 15697
+ 15648 17
+ 112 15699
= 15700 113
+ 15648 1
+ 1 15648
= 15702 15703
spec 15 15623 1572
spec 15704 5 15705
refl 15698
law 15707
subst 15701 15697 15688 15706 15708
+ 15653 1
+ 112 15702
= 15710 15711
+ 12506 1
= 15713 15413
all 15714
spec 23 17 1572
spec 15715 15623 15716
spec 15712 5 15717
subst 15687 15698 15689 15709 15718
subst 15687 15689 15629 15696 15719
refl 15682
law 15721
subst 15686 15681 15629 15720 15722
+ 15654 1
+ 15652 15710
= 15724 15725
* 278 278
* 127 15727
* 17 15728
+ 15729 5
+ 15730 1
+ 15729 8
= 15731 15732
all 15733
spec 23 15627 1572
spec 15734 15628 15735
spec 15726 5 15736
subst 15680 15682 15630 15723 15737
refl 15675
law 15739
subst 15679 15674 15630 15738 15740
+ 15655 1
+ 15649 15724
= 15742 15743
* 17 14823
+ 15745 5
+ 15746 1
+ 15745 8
= 15747 15748
all 15749
spec 23 15624 1572
spec 15750 15640 15751
spec 15744 5 15752
subst 15673 15675 15631 15741 15753
refl 15668
law 15755
subst 15672 15667 15631 15754 15756
+ 15656 1
+ 15647 15742
= 15758 15759
* 112 278
* 17 15761
+ 15762 5
+ 15763 1
+ 15762 8
= 15764 15765
all 15766
spec 23 15622 1572
spec 15767 15641 15768
spec 15760 5 15769
subst 15666 15668 15632 15757 15770
refl 15661
law 15772
subst 15665 15660 15632 15771 15773
+ 15657 1
+ 15645 15758
= 15775 15776
+ 15697 1
+ 15623 8
= 15778 15779
all 15780
spec 23 64 1572
spec 15781 15642 15782
spec 15777 5 15783
subst 15659 15661 15633 15774 15784
= 15637 42
= 15636 1
+ 15624 17
+ 64 15788
+ 51 112
* 15789 15790
+ 15649 112
+ 15645 15792
* 15793 15142
= 15794 1
+ 64 15622
+ 15796 15641
+ 15645 15647
+ 15798 1
+ 15645 15671
= 15799 15800
spec 15781 15622 15782
spec 15801 15641 15802
* 64 15790
* 15788 15790
+ 15804 15805
* 15645 15142
* 15792 15142
+ 15807 15808
= 15809 1
+ 15796 15805
+ 15798 15808
= 15812 15799
= 15808 1
+ 15624 15627
+ 15815 15628
+ 15649 15652
+ 15817 1
+ 15649 15685
= 15818 15819
spec 15750 15627 15751
spec 15820 15628 15821
* 15624 15790
* 17 15790
+ 15823 15824
* 15649 15142
* 112 15142
+ 15826 15827
= 15828 1
+ 15815 15824
+ 15817 15827
= 15831 15818
= 15827 1
+ 14997 15623
* 112 51
+ 15835 15648
= 15836 15703
spec 53 17 1572
refl 15834
law 15839
subst 15837 14997 17 15838 15840
* 112 233
+ 15835 386
= 15842 15843
* 127 8
+ 5253 5206
= 15845 15846
all 15847
spec 74 17 1572
spec 15848 51 15849
spec 15844 112 15850
subst 15833 15834 15628 15841 15851
refl 15830
law 15853
subst 15832 15824 15628 15852 15854
+ 1 15827
= 15828 15856
= 15826 1
* 15624 51
* 15624 112
+ 15859 15860
* 15649 51
* 15649 127
+ 15862 15863
= 15864 1
+ 15624 15860
+ 15649 15863
= 15867 15678
= 15863 1
* 15623 112
* 1 15870
* 15648 127
* 5 15872
= 15873 59
* 15648 1
* 112 5206
= 15875 15876
spec 5257 112 5258
spec 15877 112 15878
refl 15871
law 15880
subst 15874 15870 15626 15879 15881
* 15649 1
* 5 15875
= 15883 15884
spec 85 15623 15495
spec 15885 112 15886
subst 15869 15871 15627 15882 15887
refl 15866
law 15889
subst 15868 15860 15627 15888 15890
+ 1 15863
= 15864 15892
spec 53 15624 1572
refl 15861
law 15895
subst 15893 15859 15624 15894 15896
subst 15865 15866 15815 15891 15897
* 15649 233
+ 15862 15883
= 15899 15900
* 15745 8
* 15745 5
* 15745 1
+ 15903 15904
= 15902 15905
all 15906
spec 74 15624 1572
spec 15907 51 15908
spec 15901 112 15909
subst 15858 15861 15815 15898 15910
refl 15825
law 15912
subst 15857 15823 15815 15911 15913
subst 15829 15830 15816 15855 15914
* 15792 1
+ 15883 386
= 15916 15917
* 15746 1
+ 15904 59
= 15919 15920
all 15921
spec 80 15624 1572
spec 15922 17 15923
spec 15918 15790 15924
subst 15814 15825 15816 15915 15925
subst 15814 15816 15641 15822 15926
refl 15811
law 15928
subst 15813 15805 15641 15927 15929
+ 1 15808
= 15809 15931
= 15807 1
* 64 51
* 64 112
+ 15934 15935
* 15645 51
* 15645 127
+ 15937 15938
= 15939 1
+ 64 15935
+ 15645 15938
= 15942 15664
* 15645 1
* 5 70
= 15944 15945
spec 85 5 15495
spec 15946 112 15947
refl 15941
law 15949
subst 15943 15935 15622 15948 15950
+ 1 15938
= 15939 15952
spec 53 64 1572
refl 15936
law 15955
subst 15953 15934 64 15954 15956
subst 15940 15941 15796 15951 15957
* 15645 233
+ 15937 15944
= 15959 15960
* 15623 8
* 15623 5
* 15623 1
+ 15963 15964
= 15962 15965
all 15966
spec 74 64 1572
spec 15967 51 15968
spec 15961 112 15969
subst 15933 15936 15796 15958 15970
refl 15806
law 15972
subst 15932 15804 15796 15971 15973
subst 15810 15811 15797 15930 15974
* 15793 1
+ 15944 15916
= 15976 15977
* 15697 1
+ 15964 59
= 15979 15980
all 15981
spec 80 64 1572
spec 15982 15788 15983
spec 15978 15790 15984
subst 15795 15806 15797 15975 15985
subst 15795 15797 15643 15803 15986
* 15789 249
* 15793 702
= 15989 15976
= 702 1
+ 112 51
spec 5341 51 5342
= 1 15171
= 15171 1
+ 112 0
s 15996
= 15178 193
add0 112
law 15999
refl 15997
law 16001
subst 15998 15996 112 16000 16002
addS 112 0
law 16004
subst 15995 15997 249 16003 16005
refl 15992
law 16007
subst 15994 15992 249 16006 16008
subst 15991 15992 15790 15993 16009
refl 15988
law 16011
subst 15990 249 15790 16010 16012
* 1 702
= 15636 16014
= 15635 1
+ 64 15624
+ 16017 17
+ 15645 15649
+ 16019 1
+ 15645 15678
= 16020 16021
spec 15781 15624 15782
spec 16022 17 16023
= 15635 12707
= 15634 1
* 1 15688
* 5 25
+ 15645 59
= 16028 16029
spec 73 5 15048
spec 16030 15623 16031
= 15634 59
= 15617 1
= 15617 42
= 5206 9512
spec 66 112 1572
spec 16036 17 16037
refl 589
law 16039
subst 16035 495 15623 16038 16040
subst 16034 15697 15688 15706 16041
refl 592
law 16043
subst 16033 589 15688 16042 16044
subst 16026 16027 16017 16032 16045
refl 593
law 16047
subst 16025 592 16017 16046 16048
subst 16016 16018 15789 16024 16049
refl 594
law 16051
subst 16015 593 15789 16050 16052
subst 15787 15988 15791 16013 16053
subst 15787 15791 15643 15987 16054
refl 595
law 16056
subst 15786 594 15643 16055 16057
subst 15639 15644 15633 15785 16058
subst 15638 595 15633 16059 16057
+ 15627 15688
+ 15624 16061
+ 15622 16062
+ 64 16063
+ 17 16064
+ 17 15648
+ 15652 16066
+ 15649 16067
+ 15647 16068
+ 15645 16069
+ 112 16070
= 16071 1
+ 17 16063
+ 64 16073
+ 112 16069
+ 15645 16075
= 16076 15664
= 16075 1
+ 17 16062
+ 15622 16079
+ 112 16068
+ 15647 16081
= 16082 15671
= 16081 1
+ 17 16061
+ 15624 16085
+ 112 16067
+ 15649 16087
= 16088 15678
= 16087 1
+ 15627 15689
+ 112 16066
+ 15652 16092
= 16093 15685
refl 16091
law 16095
subst 16094 15689 15629 15696 16096
+ 112 15685
+ 15652 113
= 16098 16099
spec 15693 15627 15694
spec 16100 15688 16101
subst 16090 16091 15630 16097 16102
refl 16086
law 16104
subst 16089 16085 15630 16103 16105
+ 112 15678
+ 15649 113
= 16107 16108
spec 15693 15624 15694
spec 16109 16061 16110
subst 16084 16086 15631 16106 16111
refl 16080
law 16113
subst 16083 16079 15631 16112 16114
+ 112 15671
+ 15647 113
= 16116 16117
spec 15693 15622 15694
spec 16118 16062 16119
subst 16078 16080 15632 16115 16120
refl 16074
law 16122
subst 16077 16073 15632 16121 16123
+ 112 15664
+ 15645 113
= 16125 16126
spec 15693 64 15694
spec 16127 16063 16128
subst 16072 16074 15633 16124 16129
= 15619 113
= 15618 1
+ 1 5728
+ 51 16133
* 16134 15688
+ 5 9509
+ 51 16136
* 16137 16066
= 16138 1
+ 15622 15815
+ 64 16140
+ 15688 16141
+ 15647 15817
+ 15645 16143
+ 16066 16144
= 16145 1
+ 15627 15623
+ 15624 16147
+ 15622 16148
+ 64 16149
+ 5 16150
+ 15652 15648
+ 15649 16152
+ 15647 16153
+ 15645 16154
+ 17 16155
= 16156 1
+ 5 16149
+ 64 16158
+ 17 16154
+ 15645 16160
= 16161 15664
= 16160 1
+ 5 16148
+ 15622 16164
+ 17 16153
+ 15647 16166
= 16167 15671
= 16166 1
+ 5 16147
+ 15624 16170
+ 17 16152
+ 15649 16172
= 16173 15678
+ 17 15685
+ 15652 25
= 16175 16176
spec 15248 15627 15249
spec 16177 15623 16178
refl 16171
law 16180
subst 16174 16170 16061 16179 16181
+ 17 15678
+ 15649 25
= 16183 16184
spec 15248 15624 15249
spec 16185 16147 16186
subst 16169 16171 16062 16182 16187
refl 16165
law 16189
subst 16168 16164 16062 16188 16190
+ 17 15671
+ 15647 25
= 16192 16193
spec 15248 15622 15249
spec 16194 16148 16195
subst 16163 16165 16063 16191 16196
refl 16159
law 16198
subst 16162 16158 16063 16197 16199
+ 17 15664
+ 15645 25
= 16201 16202
spec 15248 64 15249
spec 16203 16149 16204
subst 16157 16159 16064 16200 16205
+ 15623 16141
+ 5 16207
+ 15648 16144
+ 17 16209
= 16210 25
= 16209 1
+ 15623 16140
+ 64 16213
+ 15648 16143
+ 15645 16215
= 16216 15664
= 16215 1
+ 15623 15815
+ 15622 16219
+ 15648 15817
+ 15647 16221
= 16222 15671
= 16221 1
+ 15623 15627
+ 15624 16225
+ 15648 15652
+ 15649 16227
= 16228 15678
spec 15704 15627 15705
refl 16226
law 16231
subst 16229 16225 16147 16230 16232
+ 15648 15678
+ 15649 15702
= 16234 16235
+ 14823 8
+ 14823 1
+ 5 16238
= 16237 16239
all 16240
spec 34 15623 1572
spec 16241 15624 16242
spec 16236 15627 16243
subst 16224 16226 16148 16233 16244
refl 16220
law 16246
subst 16223 16219 16148 16245 16247
+ 15648 15671
+ 15647 15702
= 16249 16250
spec 16241 15622 16242
spec 16251 15815 16252
subst 16218 16220 16149 16248 16253
refl 16214
law 16255
subst 16217 16213 16149 16254 16256
+ 15648 15664
+ 15645 15702
= 16258 16259
spec 16241 64 16242
spec 16260 16140 16261
subst 16212 16214 16150 16257 16262
refl 16208
law 16264
subst 16211 16207 16150 16263 16265
+ 16066 1
+ 17 15702
= 16267 16268
spec 14900 15623 14901
spec 16269 16141 16270
subst 16146 16208 16151 16266 16271
subst 16146 16151 16064 16206 16272
* 51 15688
* 16133 15688
+ 16274 16275
* 51 16066
* 16136 16066
+ 16277 16278
= 16279 1
+ 15688 16275
+ 16066 16278
= 16282 16267
= 16278 1
+ 15622 15627
+ 16017 16285
+ 15647 15652
+ 16019 16287
= 16288 1
+ 15624 16285
+ 64 16290
+ 15649 16287
+ 15645 16292
= 16293 15664
+ 15649 15671
+ 15647 15678
= 16295 16296
+ 15745 1
+ 5 16298
= 15748 16299
all 16300
spec 34 15624 1572
spec 16301 15622 16302
spec 16297 15627 16303
refl 16291
law 16305
subst 16294 16290 16140 16304 16306
spec 16022 16285 16023
subst 16289 16291 16141 16307 16308
* 5728 15688
+ 16027 16310
* 5 16066
* 9509 16066
+ 16312 16313
= 16314 1
+ 16017 16310
+ 16019 16313
= 16317 16020
= 16313 1
* 5728 5
* 5728 15623
+ 16320 16321
* 9509 17
* 9509 15648
+ 16323 16324
= 16325 1
+ 15622 16321
+ 15647 16324
= 16328 15671
= 16324 1
* 112 15623
* 1 16331
* 127 15648
* 5 16333
= 16334 59
= 16333 1
* 495 112
* 1874 127
= 16338 9512
refl 16337
law 16340
subst 16339 495 15623 16038 16341
= 1 16338
* 1874 1
* 127 386
= 16344 16345
spec 5190 17 5191
spec 16346 112 16347
subst 16343 16337 16331 16348 16341
subst 16336 16337 15870 16342 16349
subst 16336 15870 15626 15879 16350
refl 16332
law 16352
subst 16335 16331 15626 16351 16353
* 9509 1
* 5 5206
= 16355 16356
spec 85 112 15495
spec 16357 15623 16358
subst 16330 16332 15627 16354 16359
refl 16327
law 16361
subst 16329 16321 15627 16360 16362
+ 1 16324
= 16325 16364
= 16323 1
* 1 148
* 5 146
= 16368 59
spec 16036 5 16037
refl 16367
law 16371
subst 16369 148 15621 16370 16372
spec 16357 5 16358
subst 16366 16367 15622 16373 16374
refl 16322
law 16376
subst 16365 16320 15622 16375 16377
subst 16326 16327 16285 16363 16378
* 9509 25
+ 16323 16355
= 16380 16381
* 17 278
* 16383 8
* 16383 5
* 16383 1
+ 16385 16386
= 16384 16387
all 16388
spec 74 5728 1572
spec 16389 5 16390
spec 16382 15623 16391
subst 16319 16322 16285 16379 16392
refl 16316
law 16394
subst 16318 16310 16285 16393 16395
+ 1 16313
= 16314 16397
refl 16311
law 16399
subst 16398 16027 16017 16032 16400
subst 16315 16316 16286 16396 16401
* 16136 1
+ 59 16355
= 16403 16404
spec 79 5728 15074
spec 16405 15688 16406
subst 16284 16311 16286 16402 16407
subst 16284 16286 16141 16309 16408
refl 16281
law 16410
subst 16283 16275 16141 16409 16411
+ 1 16278
= 16279 16413
= 16277 1
* 51 15623
+ 234 16416
* 51 15648
+ 9083 16418
= 16419 1
+ 5 16416
+ 17 16418
= 16422 25
spec 56 15623 1572
refl 16421
law 16425
subst 16423 16416 15623 16424 16426
+ 1 16418
= 16419 16428
spec 56 5 1572
refl 16417
law 16431
subst 16429 234 5 16430 16432
subst 16420 16421 15688 16427 16433
* 51 25
+ 9083 55
= 16435 16436
* 51 8
+ 234 55
= 16438 16439
all 16440
spec 74 51 1572
spec 16441 5 16442
spec 16437 15623 16443
subst 16415 16417 15688 16434 16444
refl 16276
law 16446
subst 16414 16274 15688 16445 16447
subst 16280 16281 16142 16412 16448
* 16137 1
+ 55 16403
= 16450 16451
spec 15163 16133 15164
spec 16452 15688 16453
subst 16139 16276 16142 16449 16454
subst 16139 16142 16064 16273 16455
* 16134 589
* 16137 15617
= 16458 16450
refl 16457
law 16460
subst 16459 589 15688 16042 16461
* 1 15617
= 15618 16463
= 794 1
+ 16133 51
+ 16136 51
= 16467 1
+ 51 5728
+ 1 16469
+ 5 233
+ 51 8
= 16471 16472
spec 34 1 1572
spec 33 51 16474
spec 16473 5728 16475
+ 5728 51
+ 1 16477
+ 9509 51
+ 5 16479
= 16480 8
+ 9509 1
+ 1 9509
= 16482 16483
spec 15 5728 1572
spec 16484 51 16485
refl 16478
law 16487
subst 16481 16477 16469 16486 16488
+ 16136 1
+ 5 16482
= 16490 16491
spec 22 5728 14943
spec 16492 51 16493
subst 16468 16478 16470 16489 16494
subst 16468 16470 16134 16476 16495
s 16133
= 1 16467
+ 16133 0
s 16499
+ 16136 0
s 16501
= 16502 193
add0 16133
law 16504
refl 16500
law 16506
subst 16503 16499 16133 16505 16507
addS 16133 0
law 16509
subst 16468 16500 16497 16508 16510
refl 16466
law 16512
subst 16498 16466 16497 16511 16513
= 794 193
= 709 1
* 15790 1
* 15142 5
= 16518 1
+ 55 386
+ 234 5253
= 16521 1
+ 1 386
+ 5 5253
= 16524 8
spec 16036 1 16037
refl 16523
law 16527
subst 16525 386 5728 16526 16528
+ 1 5253
= 16521 16530
refl 16520
law 16532
subst 16531 55 1 15552 16533
subst 16522 16523 16133 16529 16534
* 15142 1
+ 55 5206
= 16536 16537
spec 15163 112 15164
spec 16538 1 16539
subst 16519 16520 16133 16535 16540
= 709 64
refl 435
law 16543
subst 16542 249 15790 16010 16544
subst 16516 16517 16133 16541 16545
refl 588
law 16547
subst 16515 435 16133 16546 16548
subst 16465 16497 16466 16514 16549
subst 16465 16466 16134 16496 16550
refl 590
law 16552
subst 16464 588 16134 16551 16553
subst 16132 16457 16135 16462 16554
subst 16132 16135 16064 16456 16555
refl 591
law 16557
subst 16131 590 16064 16556 16558
subst 15620 16065 15633 16130 16559
subst 15620 15633 595 16060 16560
gen 16561
gen 16562
gen 16563
gen 16564
mp 600 15616 16565
intro 16566
imp 569 14369
all 16568
imp 16569 89
all 16570
imp 16571 89
imp 204 16572
all 16573
spec 16573 1 1572
spec 92 1 1572
mp 92 16575 16576
intro 16577
imp 434 14369
all 16579
imp 16580 89
all 16581
imp 16582 89
imp 525 16583
imp 16573 16584
all 16585
= 7 0
imp 16587 89
all 16588
imp 16589 89
imp 16590 578
all 16591
imp 16592 89
all 16593
imp 16594 89
imp 97 16595
ind 16573
* 6 112
s 16598
* 16599 1
* 450 0
s 16601
= 16600 16602
imp 16603 89
all 16604
imp 16605 89
imp 16590 16606
all 16607
spec 16593 0 1572
spec 181 1 1572
imp 97 186
imp 12920 16611
= 250 17
imp 16613 89
all 16614
imp 16615 89
imp 108 12949
imp 16616 16617
all 16618
spec 125 193 1572
spec 16619 0 16620
spec 16612 1 16621
mp 16590 16622 1572
spec 97 1 1572
mp 97 16623 16624
mp 180 16610 16625
intro 16626
dne 16627
intro 16628
gen 16629
mp 16608 16609 16630
intro 16631
intro 16632
mp 16596 16597 16633
spec 13569 5 13570
mp 102 16635 13572
mp 525 16636 1572
mp 204 1572 16637
= 7 702
imp 16639 89
all 16640
imp 16641 89
* 13051 17
s 16643
= 14379 16644
imp 16645 89
all 16646
imp 16647 89
imp 16642 16648
all 16649
imp 16650 89
all 16651
imp 16652 89
* 530 5
= 16654 14590
imp 16655 89
all 16656
imp 16657 89
imp 16658 89
all 16659
= 113 112
imp 16661 89
all 16662
imp 16663 89
* 656 5
= 16665 14601
imp 16666 89
all 16667
imp 16668 89
imp 16669 89
all 16670
imp 16671 89
imp 14362 16672
imp 14529 16673
imp 13049 16674
imp 13042 16675
imp 12591 13099
imp 377 16677
all 16678
* 813 5
s 14626
= 16680 16681
imp 16682 89
all 16683
imp 16684 89
imp 16685 89
all 16686
imp 16687 89
imp 525 16688
imp 13180 16689
imp 16679 16690
imp 13095 16691
all 16692
= 233 262
imp 16694 89
all 16695
imp 16696 89
= 59 290
imp 16698 89
all 16699
imp 16700 89
imp 510 16701
imp 377 16702
all 16703
* 845 5
* 8137 1
s 16706
= 16705 16707
imp 16708 89
all 16709
imp 16710 89
imp 16711 89
all 16712
imp 16713 89
imp 525 16714
imp 521 16715
imp 16704 16716
imp 16697 16717
all 16718
all 16719
spec 546 112 1572
spec 16720 17 16721
spec 16693 17 16722
spec 16676 5 16723
mp 506 16724 1572
mp 517 16725 1572
spec 92 17 1572
mp 16664 16726 16727
mp 866 16728 1572
= 7 704
imp 16730 89
all 16731
imp 16732 89
* 14711 17
s 16734
= 14741 16735
imp 16736 89
all 16737
imp 16738 89
imp 16733 16739
all 16740
imp 16741 89
all 16742
imp 16743 89
= 7 933
imp 16745 89
all 16746
imp 16747 89
* 13322 1
* 13353 17
s 16750
= 16749 16751
imp 16752 89
all 16753
imp 16754 89
imp 16748 16755
all 16756
imp 16757 89
all 16758
imp 16759 89
* 127 16735
+ 16761 17
* 14711 16762
s 16763
= 14741 16764
imp 16765 89
all 16766
imp 16767 89
imp 16733 16768
all 16769
* 17 14590
+ 16771 1
spec 16758 16772 1572
* 845 1
= 16774 5
imp 16775 89
all 16776
imp 16777 89
s 14815
* 14428 16779
* 112 16779
+ 16781 5
* 13051 16782
s 16783
= 1 16764
* 14711 1
s 16786
* 127 16787
+ 16788 1
* 14711 16789
s 16790
* 14713 16787
= 16791 16792
* 13353 1
s 16794
* 5 16795
+ 16796 1
* 13353 16797
s 16798
* 13353 5
s 16800
* 16801 16795
= 16799 16802
all 16803
spec 557 13051 1572
spec 16804 112 16805
spec 16793 5 16806
refl 16784
law 16808
subst 16785 16784 16780 16807 16809
* 14713 16735
= 14741 16811
imp 16812 89
all 16813
imp 16814 89
* 13353 278
s 16816
= 16774 16817
imp 16818 89
all 16819
imp 16820 89
* 16817 5
= 16774 16822
imp 16823 89
all 16824
imp 16825 89
imp 16821 16826
= 14670 17
imp 16828 89
all 16829
imp 16830 89
= 14670 69
imp 16832 89
all 16833
imp 16834 89
imp 16831 16835
all 16836
* 193 255
s 16838
spec 397 16839 1572
spec 16837 14428 16840
spec 16827 16779 16841
= 7 278
imp 16843 89
all 16844
imp 16845 89
= 16749 16817
imp 16847 89
all 16848
imp 16849 89
imp 14740 16850
spec 16851 1 1572
spec 209 127 14314
spec 400 1 1572
spec 399 127 16854
mp 16733 16855 1572
mp 12434 16853 16856
mp 2141 16857 1572
mp 16846 16852 16858
mp 14745 16842 16859
mp 16815 1572 16860
intro 16861
* 13353 112
s 16863
* 16817 16864
= 16749 16865
imp 16866 89
all 16867
imp 16868 89
subst 5020 1 127 1572 5028
* 933 290
s 16871
* 16872 1
= 16873 5
imp 16874 89
all 16875
imp 16876 89
* 16779 14428
= 1 16811
* 14713 1
* 1 14713
= 16880 16881
spec 66 14428 1572
spec 16882 16779 16883
refl 16780
law 16885
subst 16879 16780 16878 16884 16886
* 12288 1
= 16888 16735
imp 16889 89
all 16890
imp 16891 89
= 16873 16864
imp 16893 89
all 16894
imp 16895 89
* 16864 5
= 16873 16897
imp 16898 89
all 16899
imp 16900 89
imp 16896 16901
* 935 288
s 16903
* 16904 1
= 16905 17
imp 16906 89
all 16907
imp 16908 89
= 16905 69
imp 16910 89
all 16911
imp 16912 89
imp 16909 16913
all 16914
spec 397 12259 1572
spec 16915 16779 16916
spec 16902 14428 16917
* 12259 17
= 16919 16779
spec 16890 17 1572
mp 16920 16921 1572
intro 16922
mp 16892 16918 16923
subst 16877 16878 16780 16887 16924
subst 16869 127 1 16870 16925
mp 16815 1572 16926
intro 16927
mp 2141 16862 16928
intro 16929
dne 16930
subst 16778 16780 16784 16810 16931
intro 16932
gen 16933
mp 16770 16773 16934
intro 16935
mp 16760 1572 16936
intro 16937
gen 16938
mp 16657 1572 16939
intro 16940
dne 16941
mp 16744 1572 16942
intro 16943
gen 16944
mp 16660 16729 16945
intro 16946
dne 16947
mp 16653 1572 16948
intro 16949
gen 16950
mp 16571 16638 16951
intro 16952
dne 16953
intro 16954
intro 16955
gen 16956
mp 16586 16634 16957
mp 16574 16578 16958
intro 16959
intro 16960
gen 16961
gen 16962
mp 587 16567 16963
intro 16964
s 148
* 17 16966
+ 16967 5
* 112 16968
s 16969
= 16970 1
* 17 17
* 5 16972
* 1 16973
* 1 17
+ 16975 15645
+ 16974 16976
+ 51 16977
s 495
* 16979 16966
= 1 16980
= 16980 1
+ 51 15645
+ 51 16975
* 16983 16984
+ 51 15623
+ 51 15621
* 16986 16987
= 16988 1
+ 16974 15645
+ 16984 16990
* 5 15626
+ 16992 15623
+ 16987 16993
= 16994 1
+ 16975 16990
+ 51 16996
+ 15621 16993
+ 51 16998
= 16999 233
+ 16992 1
+ 15621 17001
+ 15621 1
+ 16992 17003
= 17002 17004
+ 15646 8
+ 15646 1
+ 5 17007
= 17006 17008
all 17009
spec 34 16975 1572
spec 17010 16974 17011
spec 17005 15645 17012
refl 16997
law 17014
subst 17000 16996 16977 17013 17015
+ 16987 1
+ 51 17003
= 17017 17018
+ 15159 1
= 17020 16472
all 17021
spec 23 51 1572
spec 17022 16975 17023
spec 17019 16990 17024
subst 16995 16997 16978 17016 17025
* 51 16984
* 15645 16984
+ 17027 17028
* 51 16987
* 15623 16987
+ 17030 17031
= 17032 1
+ 16984 17028
+ 16987 17031
= 17035 17017
= 17031 1
+ 15645 16974
+ 15623 1
+ 1 15623
= 17039 17040
spec 15 15645 1572
spec 17041 16974 17042
* 15645 16975
+ 15937 17044
* 15623 51
* 15623 15621
+ 17046 17047
= 17048 1
+ 15645 17044
+ 15623 17047
= 17051 17039
= 17047 1
* 1 16972
* 5 17054
* 5 15625
* 17 17056
= 17057 1
* 64 16972
spec 15946 16972 15947
* 59 16972
* 69 15625
* 1 15625
= 17062 17063
= 70 16975
spec 66 5 1572
spec 17065 1 17066
refl 17061
law 17068
subst 17064 59 64 17067 17069
= 1 17062
* 148 1
* 112 59
= 17072 17073
all 17074
spec 86 5 1572
spec 17075 1 17076
spec 84 16972 17077
subst 17071 17061 17055 17078 17069
subst 17058 17061 17059 17070 17079
subst 17058 17059 16974 17060 17080
* 17 16975
* 5 17082
* 112 15621
* 17 17084
= 17085 70
= 17084 1
* 16975 17
* 15621 1
* 5 386
= 17089 17090
spec 85 17 15495
spec 17091 17 17092
* 70 17
* 148 112
= 17095 5728
= 386 5728
spec 66 17 1572
spec 17097 1 17098
refl 17094
law 17100
subst 17096 70 16975 17099 17101
= 1 17095
spec 5257 1 5258
spec 17074 17 17104
subst 17103 17094 17082 17105 17101
subst 17087 17094 17088 17102 17106
subst 17087 17088 17054 17093 17107
refl 17083
law 17109
subst 17086 17082 17054 17108 17110
* 17 386
= 15964 17112
spec 17075 17 17076
spec 17113 16975 17114
subst 17053 17083 17055 17111 17115
subst 17053 17055 16974 17081 17116
refl 17050
law 17118
subst 17052 17044 16974 17117 17119
+ 1 17047
= 17048 17121
spec 53 15645 1572
refl 17045
law 17124
subst 17122 15937 15645 17123 17125
subst 17049 17050 17038 17120 17126
* 15623 233
+ 17046 15964
= 17128 17129
* 15648 8
* 15648 5
+ 17132 15875
= 17131 17133
all 17134
spec 74 15645 1572
spec 17135 51 17136
spec 17130 16975 17137
subst 17037 17045 17038 17127 17138
subst 17037 17038 16990 17043 17139
refl 17034
law 17141
subst 17036 17028 16990 17140 17142
+ 1 17031
= 17032 17144
= 17030 1
* 51 51
* 51 16975
+ 17147 17148
* 51 15621
+ 17147 17150
= 17151 1
+ 51 17148
+ 51 17150
= 17154 233
spec 56 16975 1572
refl 17153
law 17157
subst 17155 17148 16975 17156 17158
+ 1 17150
= 17151 17160
spec 56 51 1572
refl 17149
law 17163
subst 17161 17147 51 17162 17164
subst 17152 17153 16984 17159 17165
* 51 233
+ 17147 55
= 17167 17168
spec 16441 51 16442
spec 17169 16975 17170
subst 17146 17149 16984 17166 17171
refl 17029
law 17173
subst 17145 17027 16984 17172 17174
subst 17033 17034 16991 17143 17175
* 16986 1
+ 55 15964
= 17177 17178
spec 15163 15645 15164
spec 17179 16984 17180
subst 16989 17029 16991 17176 17181
subst 16989 16991 16978 17026 17182
* 16983 548
* 16986 16966
= 17185 17177
= 16966 1
+ 16975 51
+ 1 15621
= 17003 17189
spec 15 16975 1572
spec 17190 51 17191
s 16975
+ 15621 51
= 1 17194
= 17194 1
+ 16975 0
s 17197
+ 15621 0
s 17199
= 17200 193
add0 16975
law 17202
refl 17198
law 17204
subst 17201 17197 16975 17203 17205
addS 16975 0
law 17207
subst 17196 17198 17193 17206 17208
refl 17188
law 17210
subst 17195 17188 17193 17209 17211
= 16966 193
refl 548
law 17214
subst 17213 70 16975 17099 17215
subst 17187 17193 17188 17212 17216
subst 17187 17188 16984 17192 17217
refl 17184
law 17219
subst 17186 548 16984 17218 17220
* 1 16966
= 16980 17222
= 16979 1
+ 15645 51
spec 17041 51 17042
s 15645
+ 15623 51
= 1 17228
= 17228 1
+ 15645 0
s 17231
+ 15623 0
s 17233
= 17234 193
add0 15645
law 17236
refl 17232
law 17238
subst 17235 17231 15645 17237 17239
addS 15645 0
law 17241
subst 17230 17232 17227 17240 17242
refl 17225
law 17244
subst 17229 17225 17227 17243 17245
= 16979 193
spec 17097 5 17098
refl 553
law 17249
subst 17247 69 15645 17248 17250
subst 17224 17227 17225 17246 17251
subst 17224 17225 16983 17226 17252
refl 554
law 17254
subst 17223 553 16983 17253 17255
subst 16982 17184 16985 17221 17256
subst 16982 16985 16978 17183 17257
subst 16981 554 16978 17258 17255
+ 16977 51
+ 15621 15623
+ 16992 17261
+ 17262 51
= 17263 1
+ 51 16976
+ 16974 17265
+ 16992 233
+ 51 17001
= 17267 17268
* 17 15651
+ 17270 8
+ 17270 1
+ 5 17272
= 17271 17273
all 17274
spec 34 16974 1572
spec 17275 51 17276
spec 17269 16976 17277
+ 16976 51
+ 16974 17279
+ 17261 51
+ 16992 17281
= 17282 17001
= 17281 1
+ 16975 16983
+ 15621 233
= 17286 17018
spec 17010 51 17011
spec 17287 15645 17288
+ 16975 17225
+ 15621 17228
= 17291 17003
refl 17290
law 17293
subst 17292 17225 16983 17226 17294
+ 17261 1
+ 15621 17039
= 17296 17297
+ 15646 5
+ 17299 1
= 17300 17006
all 17301
spec 23 16975 1572
spec 17302 15645 17303
spec 17298 51 17304
subst 17284 17290 17285 17295 17305
subst 17284 17285 17265 17289 17306
refl 17280
law 17308
subst 17283 17279 17265 17307 17309
+ 17262 1
+ 16992 17296
= 17311 17312
+ 17270 5
+ 17314 1
= 17315 17271
all 17316
spec 23 16974 1572
spec 17317 16976 17318
spec 17313 51 17319
subst 17264 17280 17266 17310 17320
subst 17264 17266 16978 17278 17321
s 16977
= 1 17263
+ 16977 0
s 17325
+ 17262 0
s 17327
= 17328 193
add0 16977
law 17330
refl 17326
law 17332
subst 17329 17325 16977 17331 17333
addS 16977 0
law 17335
subst 17264 17326 17323 17334 17336
refl 17260
law 17338
subst 17324 17260 17323 17337 17339
= 16970 193
= 16969 1
* 1 15645
+ 17343 5
+ 1 17344
* 17 17345
* 5 15623
+ 17347 17
+ 5 17348
* 112 17349
= 17350 1
* 17 17344
+ 70 17352
* 112 17348
+ 148 17354
= 17355 1
+ 16975 17352
+ 15621 17354
= 17358 17003
= 17354 1
* 17 17343
+ 17361 69
* 112 17347
+ 17363 495
= 17364 1
+ 16974 69
+ 16992 495
= 17367 17001
refl 17366
law 17369
subst 17368 69 15645 17248 17370
+ 1 495
= 17364 17372
= 17363 1
* 17 15645
* 1 17375
* 5 16331
= 17377 59
= 16331 1
* 15645 17
spec 17113 17 17114
* 69 17
= 16337 5728
refl 17382
law 17384
subst 17383 69 15645 17248 17385
= 1 16337
* 495 1
* 112 70
= 17388 17389
spec 5257 5 5258
spec 17390 17 17391
subst 17387 17382 17375 17392 17385
subst 17379 17382 17380 17386 17393
subst 17379 17380 16973 17381 17394
refl 17376
law 17396
subst 17378 17375 16973 17395 17397
* 16975 15645
spec 17091 15645 17092
* 70 15645
* 148 15623
= 17402 15624
refl 17401
law 17404
subst 17403 70 16975 17099 17405
= 1 17402
spec 17074 15645 17104
subst 17407 17401 17361 17408 17405
subst 17374 17401 17399 17406 17409
subst 17374 17399 17376 17400 17410
subst 17374 17376 16974 17398 17411
refl 17362
law 17413
subst 17373 17361 16974 17412 17414
subst 17365 17366 16990 17371 17415
+ 17347 1
* 112 17417
+ 17363 386
= 17418 17419
spec 15848 17343 15849
spec 17420 5 17421
subst 17360 17362 16990 17416 17422
refl 17357
law 17424
subst 17359 17352 16990 17423 17425
+ 1 17354
= 17355 17427
refl 17353
law 17429
subst 17428 70 16975 17099 17430
subst 17356 17357 16996 17426 17431
spec 15848 1 15849
spec 15010 17344 17433
subst 17351 17353 16996 17432 17434
subst 17351 16996 16977 17013 17435
= 16969 386
= 16968 1
+ 17344 1
+ 17348 5
= 17440 1
+ 17343 13
+ 17347 8
+ 5 17417
= 17443 17444
* 17 15648
+ 17446 8
+ 17446 1
+ 5 17448
= 17447 17449
all 17450
spec 34 17343 1572
spec 17451 1 17452
spec 17445 5 17453
+ 17343 8
+ 17347 18
= 17456 17417
refl 17455
law 17458
subst 17457 8 13 15206 17459
+ 17348 1
+ 17347 25
= 17461 17462
+ 17446 5
+ 17464 1
= 17465 17447
all 17466
spec 23 17343 1572
spec 17467 5 17468
spec 17463 1 17469
subst 17441 17455 17442 17460 17470
subst 17441 17442 17345 17454 17471
= 16968 13
= 16967 1
* 5 16984
* 17 16987
= 17476 1
+ 5 17343
spec 14340 17343 14341
* 5 16975
+ 14994 17480
* 17 15621
+ 14997 17482
= 17483 1
+ 5 17480
+ 17 17482
= 17486 25
= 17482 1
* 64 17
spec 15946 17 15947
* 59 17
* 69 112
= 17492 5728
refl 17491
law 17494
subst 17493 59 64 17067 17495
= 1 17492
spec 84 17 17077
subst 17497 17491 17480 17498 17495
subst 17488 17491 17489 17496 17499
subst 17488 17489 17343 17490 17500
refl 17485
law 17502
subst 17487 17480 17343 17501 17503
+ 1 17482
= 17483 17505
refl 17481
law 17507
subst 17506 14994 5 15020 17508
subst 17484 17485 17478 17504 17509
spec 15027 16975 15028
subst 17477 17481 17478 17510 17511
subst 17477 17478 17344 17479 17512
= 16967 70
refl 549
law 17515
subst 17514 548 16984 17218 17516
subst 17474 17475 17344 17513 17517
refl 550
law 17519
subst 17473 549 17344 17518 17520
subst 17438 17439 17345 17472 17521
refl 551
law 17523
subst 17437 550 17345 17522 17524
subst 17342 17346 16977 17436 17525
refl 552
law 17527
subst 17341 551 16977 17526 17528
subst 16971 17323 17260 17340 17529
subst 16971 17260 16978 17322 17530
subst 16971 16978 554 17259 17531
gen 17532
gen 17533
gen 17534
mp 558 16965 17535
intro 17536
* 257 5
* 12259 1
s 17539
= 17538 17540
imp 17541 89
all 17542
imp 17543 89
imp 17544 89
all 17545
imp 17546 89
= 58 278
imp 17548 89
all 17549
spec 13048 193 1572
spec 368 1 1572
mp 368 17551 17552
= 113 127
imp 17554 89
all 17555
imp 17556 89
imp 764 186
imp 12882 17558
spec 16619 17 16620
spec 17559 112 17560
+ 193 5
= 17562 17
spec 567 5 1572
+ 6 17
= 17565 1
+ 51 13
+ 168 5
= 1 17568
= 17568 1
+ 51 17
+ 17571 5
= 17572 1
+ 51 18
= 17574 233
refl 16472
law 17576
subst 17575 8 13 15206 17577
+ 17571 1
+ 51 25
= 17579 17580
spec 17022 5 17023
spec 17581 1 17582
subst 17573 16472 17567 17578 17583
= 17568 13
= 168 1
+ 5 51
spec 14340 51 14341
+ 17 51
= 1 17589
= 17589 1
+ 5 0
s 17592
+ 17 0
s 17594
= 17595 193
add0 5
law 17597
refl 17593
law 17599
subst 17596 17592 5 17598 17600
addS 5 0
law 17602
subst 17591 17593 6 17601 17603
refl 17587
law 17605
subst 17590 17587 6 17604 17606
subst 17586 17587 15159 17588 17607
refl 7
law 17609
subst 17585 6 15159 17608 17610
subst 17570 17020 17567 17584 17611
subst 17569 7 17567 17612 17610
+ 233 5
spec 17022 1 17023
spec 17021 5 17615
= 17565 42
= 6 1
+ 1 51
spec 15 1 1572
spec 14 51 17620
= 1 17587
= 17587 1
+ 1 0
s 17624
= 17593 193
add0 1
law 17627
refl 17625
law 17629
subst 17626 17624 1 17628 17630
addS 1 0
law 17632
subst 17623 17625 193 17631 17633
refl 17619
law 17635
subst 17622 17619 193 17634 17636
subst 17618 17619 233 17621 17637
refl 17562
law 17639
subst 17617 193 233 17638 17640
subst 17566 17614 17567 17616 17641
subst 17566 17567 7 17613 17642
subst 17566 7 17 1572 17643
mp 17563 17564 17644
intro 17645
mp 569 17561 17646
mp 17557 17647 1572
mp 14362 17553 17648
* 8248 5
s 16888
= 17650 17651
imp 17652 89
all 17653
imp 17654 89
imp 17655 89
all 17656
imp 17657 89
* 257 1
* 256 256
* 256 17660
s 17661
= 17659 17662
imp 17663 89
all 17664
= 233 256
imp 17666 89
all 17667
imp 17668 89
spec 493 526 1572
= 233 709
imp 17671 89
all 17672
imp 17673 89
imp 377 17674
imp 14537 17675
spec 384 168 1572
spec 17676 278 17677
mp 14533 17678 14568
mp 13095 17679 1572
mp 17669 17670 17680
* 8326 5
s 16873
= 17682 17683
imp 17684 89
all 17685
imp 17686 89
imp 17687 89
all 17688
imp 17689 89
* 702 17
* 702 8247
* 17691 17692
+ 17693 5
* 8248 17694
= 17695 17651
imp 17696 89
all 17697
imp 17698 89
* 249 5
* 249 256
* 17700 17701
+ 17702 1
spec 17688 17703 1572
* 257 17703
* 12259 17702
s 17706
= 17705 17707
spec 17697 17702 1572
= 17695 1
* 257 17702
+ 17711 17659
* 8248 17693
+ 17713 17650
= 17714 1
+ 17711 17662
* 8247 8247
* 8247 17717
s 17718
+ 17713 17719
= 17720 1
* 655 17702
s 17722
+ 17711 17723
* 10658 17693
s 17725
+ 17713 17726
= 17727 1
+ 257 655
* 17729 17702
s 17730
+ 8248 10658
* 17732 17693
s 17733
* 1 17693
s 17735
= 17734 17736
= 1 12288
= 12288 1
+ 249 168
* 17740 255
s 17741
+ 702 249
* 17743 262
s 17744
= 17745 1
+ 256 655
s 17747
= 1 17732
+ 8248 1
+ 8247 1
s 17751
= 17750 17752
spec 11 256 1572
spec 17753 655 17754
refl 17729
law 17756
subst 17749 17729 17748 17755 17757
= 17745 193
* 17743 1
+ 712 435
= 17760 17761
+ 704 5
* 17763 1
+ 13783 59
= 17764 17765
all 17766
spec 80 249 1572
spec 17767 168 17768
spec 17762 255 17769
refl 17742
law 17771
subst 17759 17741 17747 17770 17772
subst 17746 17748 17729 17758 17773
s 7655
= 12288 17775
+ 249 17
s 17777
= 1 17743
addS 249 17
law 17780
refl 17740
law 17782
subst 17779 17740 17778 17781 17783
= 704 193
+ 702 112
= 1 17786
refl 17777
law 17788
subst 17787 17777 127 1572 17789
refl 702
law 17791
subst 17785 127 17777 17790 17792
subst 15170 17778 17740 17784 17793
refl 12259
law 17795
subst 17776 702 17740 17794 17796
subst 17739 17742 17729 17774 17797
subst 17738 12259 17729 17798 17796
refl 17731
law 17800
subst 17737 17729 12259 17799 17801
+ 17711 17722
s 17803
+ 17713 17725
s 17805
= 17806 193
= 1 17733
* 17732 1
* 8248 1
* 10658 1
+ 17810 17811
= 17809 17812
+ 8326 5
* 17814 1
* 8326 1
+ 17816 59
= 17815 17817
all 17818
spec 80 257 1572
spec 17819 655 17820
spec 17813 17702 17821
refl 17730
law 17823
subst 17808 17730 17803 17822 17824
refl 17804
law 17826
subst 17807 17803 17730 17825 17827
addS 17711 17722
law 17829
subst 17728 17804 17731 17828 17830
subst 17728 17731 17707 17802 17831
+ 17713 193
= 17720 17833
= 1 17725
= 17725 1
* 168 17700
* 255 17701
* 17837 17838
* 262 17692
* 1 17840
= 17841 17718
* 249 17691
= 1 17843
= 17843 1
* 168 5
* 249 17846
* 249 17
* 702 17848
= 17849 712
refl 17847
law 17851
subst 17850 17846 255 1572 17852
+ 17347 15621
+ 15645 17854
+ 5 17855
= 1 17849
= 17849 1
+ 5 15645
* 15790 17859
* 15142 15628
= 17861 1
+ 17859 17854
+ 15628 1
+ 17 17039
= 17864 17865
spec 14900 15645 14901
spec 17866 17854 17867
* 51 17859
* 112 17859
+ 17869 17870
* 51 15628
* 127 15628
+ 17872 17873
= 17874 1
+ 17859 17870
+ 15628 17873
= 17877 17864
= 17873 1
+ 15621 17347
+ 1 15646
= 17007 17881
spec 15 15621 1572
spec 17882 17347 17883
* 112 15645
+ 148 17885
* 127 15623
+ 146 17887
= 17888 1
+ 15621 17885
+ 15646 17887
= 17891 17007
= 17887 1
* 5 495
* 17 1874
= 17895 70
refl 17894
law 17897
subst 17896 495 15623 16038 17898
* 15621 17
* 15646 1
* 17 5206
= 17901 17902
spec 17075 112 17076
spec 17903 17 17904
* 148 17
* 146 112
= 17907 5728
refl 17906
law 17909
subst 17908 148 15621 16370 17910
= 1 17907
* 146 1
* 127 70
= 17913 17914
spec 5190 5 5191
spec 17915 17 17916
subst 17912 17906 17885 17917 17910
subst 17893 17906 17900 17911 17918
subst 17893 17900 17894 17905 17919
subst 17893 17894 17347 17899 17920
refl 17890
law 17922
subst 17892 17885 17347 17921 17923
+ 1 17887
= 17888 17925
refl 17886
law 17927
subst 17926 148 15621 16370 17928
subst 17889 17890 17880 17924 17929
* 127 25
+ 146 5206
= 17931 17932
* 278 8
+ 5186 1329
= 17934 17935
all 17936
spec 74 112 1572
spec 17937 5 17938
spec 17933 15645 17939
subst 17879 17886 17880 17930 17940
subst 17879 17880 17854 17884 17941
refl 17876
law 17943
subst 17878 17870 17854 17942 17944
+ 1 17873
= 17874 17946
= 17872 1
* 51 15645
+ 234 17949
+ 9083 16416
= 17951 1
+ 5 17949
+ 17 16416
= 17954 25
spec 56 15645 1572
refl 17953
law 17957
subst 17955 17949 15645 17956 17958
+ 1 16416
= 17951 17960
refl 17950
law 17962
subst 17961 234 5 16430 17963
subst 17952 17953 17859 17959 17964
spec 16437 15645 16443
subst 17948 17950 17859 17965 17966
refl 17871
law 17968
subst 17947 17869 17859 17967 17969
subst 17875 17876 17863 17945 17970
spec 16538 17859 16539
subst 17862 17871 17863 17971 17972
subst 17862 17863 17856 17868 17973
* 15790 17846
* 15142 17848
= 17976 16536
= 17848 1
* 17571 5
* 15790 17
= 17980 1
+ 234 69
+ 9083 495
= 17983 1
+ 5 69
+ 17 495
= 17986 25
refl 17985
law 17988
subst 17987 69 15645 17248 17989
= 17983 17372
refl 17982
law 17992
subst 17991 234 5 16430 17993
subst 17984 17985 17859 17990 17994
= 16517 16520
spec 15163 17 15164
spec 17996 5 17997
subst 17981 17982 17859 17995 17998
= 17848 16975
= 249 1
spec 12708 51 12709
= 1 15992
= 15992 1
= 15997 193
add0 17
law 18006
refl 17595
law 18008
subst 18005 17594 17 18007 18009
addS 17 0
law 18011
subst 18004 17595 168 18010 18012
refl 17589
law 18014
subst 18003 17589 168 18013 18015
subst 18001 17589 17571 18002 18016
refl 17846
law 18018
subst 18000 168 17571 18017 18019
subst 17978 17979 17859 17999 18020
refl 17975
law 18022
subst 17977 17846 17859 18021 18023
* 1 17848
= 17849 18025
subst 18026 249 15790 16010 17852
subst 17858 17975 17860 18024 18027
subst 17858 17860 17856 17974 18028
subst 17857 17847 17856 18029 17852
+ 5 15621
* 17571 18031
+ 17 15646
* 15790 18033
= 18034 1
+ 15645 17347
+ 18031 18036
+ 15623 17446
+ 18033 18038
= 18039 1
+ 15621 18036
+ 5 18041
+ 15646 18038
+ 17 18043
= 18044 25
= 18043 1
+ 15645 17880
+ 15646 17446
+ 15623 18048
= 18049 17039
refl 18047
law 18051
subst 18050 17880 17854 17884 18052
+ 15646 17039
+ 15623 17007
= 18054 18055
+ 15761 8
+ 15761 1
+ 5 18058
= 18057 18059
all 18060
spec 34 15621 1572
spec 18061 15645 18062
spec 18056 17347 18063
subst 18046 18047 17855 18053 18064
refl 18042
law 18066
subst 18045 18041 17855 18065 18067
+ 18033 1
+ 17 17007
= 18069 18070
spec 14900 15621 14901
spec 18071 18036 18072
subst 18040 18042 17856 18068 18073
* 51 18031
* 17 18031
+ 18075 18076
* 51 18033
* 112 18033
+ 18078 18079
= 18080 1
+ 18031 18076
+ 18033 18079
= 18083 18069
= 18079 1
+ 69 17482
* 112 15646
+ 495 18087
= 18088 1
+ 15645 17482
+ 15623 18087
= 18091 17039
= 18087 1
* 15645 112
spec 17113 112 17114
* 495 127
= 18096 9512
refl 17492
law 18098
subst 18097 69 15645 17248 18099
= 1 18096
spec 17390 112 17391
subst 18101 17492 17482 18102 18099
subst 18093 17492 18094 18100 18103
subst 18093 18094 17347 18095 18104
refl 18090
law 18106
subst 18092 17482 17347 18105 18107
+ 1 18087
= 18088 18109
refl 18086
law 18111
subst 18110 69 15645 17248 18112
subst 18089 18090 18036 18108 18113
* 112 25
+ 495 386
= 18115 18116
spec 15848 5 15849
spec 18117 15621 18118
subst 18085 18086 18036 18114 18119
refl 18082
law 18121
subst 18084 18076 18036 18120 18122
+ 1 18079
= 18080 18124
= 18078 1
+ 234 17150
* 51 15646
+ 9083 18128
= 18129 1
+ 5 17150
+ 17 18128
= 18132 25
spec 56 15621 1572
refl 18131
law 18135
subst 18133 17150 15621 18134 18136
+ 1 18128
= 18129 18138
refl 18127
law 18140
subst 18139 234 5 16430 18141
subst 18130 18131 18031 18137 18142
spec 16437 15621 16443
subst 18126 18127 18031 18143 18144
refl 18077
law 18146
subst 18125 18075 18031 18145 18147
subst 18081 18082 18037 18123 18148
spec 17996 18031 17997
subst 18035 18077 18037 18149 18150
subst 18035 18037 17856 18074 18151
* 17571 17700
* 15790 17691
= 18154 16517
= 17691 1
* 15790 5
* 15142 17
= 18158 1
+ 234 148
+ 9083 146
= 18161 1
+ 5 148
+ 17 146
= 18164 25
refl 18163
law 18166
subst 18165 148 15621 16370 18167
+ 1 146
= 18161 18169
refl 18160
law 18171
subst 18170 234 5 16430 18172
subst 18162 18163 18031 18168 18173
spec 16538 5 16539
subst 18159 18160 18031 18174 18175
= 17691 16975
refl 17700
law 18178
subst 18177 249 15790 16010 18179
subst 18156 18157 18031 18176 18180
refl 18153
law 18182
subst 18155 17700 18031 18181 18183
* 1 17691
= 17843 18185
refl 17837
law 18187
subst 18186 168 17571 18017 18188
subst 17845 18153 18032 18184 18189
subst 17845 18032 17856 18152 18190
subst 17845 17856 17847 18030 18191
subst 17845 17847 256 17853 18192
subst 17844 17837 256 18193 18188
* 8247 1
= 18195 17718
= 1 17840
= 17840 1
* 255 249
* 18199 256
* 262 702
* 18201 8247
* 1 8247
= 18202 18203
= 6562 7655
spec 66 255 1572
spec 18205 249 18206
refl 18200
law 18208
subst 18204 18199 256 18207 18209
= 1 18202
* 18201 1
* 262 712
= 18212 18213
* 291 1
* 290 59
= 18215 18216
all 18217
spec 86 255 1572
spec 18218 249 18219
spec 18214 256 18220
subst 18211 18200 17838 18221 18209
subst 18198 18200 17660 18210 18222
refl 17838
law 18224
subst 18197 17838 17660 18223 18225
refl 17661
law 18227
subst 18196 17660 17838 18226 18228
subst 17842 256 17837 18194 18229
* 17691 1
* 10658 18231
* 17843 6562
= 18232 18233
* 12218 59
* 709 2119
= 18235 18236
all 18237
* 13780 59
* 2986 70
= 18239 18240
all 18241
all 18242
spec 501 168 1572
spec 18243 255 18244
spec 18238 17700 18245
spec 18234 17701 18246
subst 17836 17839 17661 18230 18247
refl 17722
law 18249
subst 17835 17722 17661 18248 18250
refl 17716
law 18252
subst 17834 17661 17722 18251 18253
subst 17721 17724 17707 17832 18254
+ 17713 1
= 17714 18256
refl 17712
law 18258
subst 18257 17659 17662 1572 18259
subst 17715 17716 17707 18255 18260
+ 17693 1
* 8248 18262
+ 17713 17810
= 18263 18264
* 8326 8
+ 17682 17816
= 18266 18267
all 18268
spec 74 257 1572
spec 18269 17702 18270
spec 18265 1 18271
subst 17710 17712 17707 18261 18272
mp 17708 17709 18273
intro 18274
mp 17699 17704 18275
intro 18276
mp 17690 1572 18277
intro 18278
gen 18279
mp 17665 17681 18280
intro 18281
dne 18282
mp 17658 1572 18283
intro 18284
gen 18285
mp 17550 17649 18286
intro 18287
dne 18288
mp 17547 1572 18289
intro 18290
gen 18291
mp 524 1572 18292
intro 18293
dne 18294
intro 18295
intro 18296
intro 18297
intro 18298
gen 18299
gen 18300
gen 18301
gen 18302
mp 547 17537 18303
intro 18304
* 1874 69
= 18306 1
* 112 83
* 112 69
* 127 18309
= 18310 1
* 112 15945
* 146 148
= 1 18313
spec 17915 70 17916
refl 497
law 18316
subst 18314 497 18312 18315 18317
= 18310 5206
= 18309 1
* 17 148
= 1 18321
= 18321 1
= 18321 70
refl 15945
law 18325
subst 18324 70 16975 17099 18326
subst 18323 17480 17343 17501 18327
subst 18322 15945 17343 18328 18326
* 17 64
= 17885 1
* 1 69
= 17894 59
refl 18332
law 18334
subst 18333 69 15645 17248 18335
* 16975 5
spec 17091 5 17092
* 70 5
= 17906 16975
refl 18339
law 18341
subst 18340 70 16975 17099 18342
= 1 17906
spec 17074 5 17104
subst 18344 18339 18330 18345 18342
subst 18331 18339 18337 18343 18346
subst 18331 18337 18332 18338 18347
subst 18331 18332 17343 18336 18348
= 18309 386
refl 83
law 18351
subst 18350 59 64 17067 18352
subst 18320 18330 17343 18349 18353
subst 18320 17343 15945 18329 18354
refl 18308
law 18356
subst 18319 83 15945 18355 18357
subst 18311 18312 497 18318 18358
spec 16346 59 16347
subst 18307 18308 497 18359 18360
gen 18361
gen 18362
gen 18363
gen 18364
mp 502 18305 18365
intro 18366
spec 484 1 1572
mp 377 18368 1572
* 168 1
* 17 16972
s 18371
= 18370 18372
imp 18373 89
all 18374
imp 18375 89
s 59
* 6 18377
= 18378 488
spec 18374 18377 1572
s 64
* 193 18381
* 1 1
* 1 18383
s 18384
= 18382 18385
subst 4513 5 193 1572 5015
* 6 5
s 18388
* 11509 18389
= 18390 1
+ 18383 18384
+ 18383 18392
+ 18383 18393
+ 1 18394
+ 1 18395
+ 1 18396
+ 51 18397
+ 51 18398
* 193 193
* 193 18400
s 18401
* 6 6
* 6 18403
s 18404
= 1 18405
= 18405 1
+ 18398 51
+ 486 487
+ 486 18409
+ 486 18410
+ 5 18411
+ 5 18412
+ 5 18413
+ 51 18414
+ 18415 51
= 18416 1
+ 18397 51
+ 51 18418
+ 18414 51
+ 51 18420
= 18421 233
= 18420 1
+ 51 18396
+ 1 18424
spec 16473 18396 16475
+ 18396 51
+ 1 18427
+ 18413 51
+ 5 18429
= 18430 8
= 18429 1
+ 51 18395
+ 1 18433
spec 16473 18395 16475
+ 18395 51
+ 1 18436
+ 18412 51
+ 5 18438
= 18439 8
= 18438 1
+ 51 18394
+ 1 18442
spec 16473 18394 16475
+ 18394 51
+ 1 18445
+ 18411 51
+ 5 18447
= 18448 8
= 18447 1
+ 51 18393
+ 18383 18451
+ 486 233
+ 486 1
+ 51 18454
= 18453 18455
+ 16972 8
+ 16972 1
+ 5 18458
= 18457 18459
all 18460
spec 34 18383 1572
spec 18461 51 18462
spec 18456 18393 18463
+ 18393 51
+ 18383 18465
+ 18410 51
+ 486 18467
= 18468 18454
= 18467 1
+ 51 18392
+ 18383 18471
spec 18456 18392 18463
+ 18392 51
+ 18383 18474
+ 18409 51
+ 486 18476
= 18477 18454
= 18476 1
+ 51 18384
+ 18383 18480
spec 18456 18384 18463
+ 18384 51
+ 18383 18483
+ 487 51
+ 486 18485
= 18486 18454
+ 487 1
+ 1 487
= 18488 18489
spec 15 18384 1572
spec 18490 51 18491
refl 18484
law 18493
subst 18487 18483 18480 18492 18494
+ 18409 1
+ 486 18488
= 18496 18497
+ 16972 5
+ 18499 1
= 18500 18457
all 18501
spec 23 18383 1572
spec 18502 18384 18503
spec 18498 51 18504
subst 18479 18484 18481 18495 18505
subst 18479 18481 18471 18482 18506
refl 18475
law 18508
subst 18478 18474 18471 18507 18509
+ 18410 1
+ 486 18496
= 18511 18512
spec 18502 18392 18503
spec 18513 51 18514
subst 18470 18475 18472 18510 18515
subst 18470 18472 18451 18473 18516
refl 18466
law 18518
subst 18469 18465 18451 18517 18519
+ 18411 1
+ 486 18511
= 18521 18522
spec 18502 18393 18503
spec 18523 51 18524
subst 18450 18466 18452 18520 18525
subst 18450 18452 18442 18464 18526
refl 18446
law 18528
subst 18449 18445 18442 18527 18529
+ 18412 1
+ 5 18521
= 18531 18532
spec 22 18394 14943
spec 18533 51 18534
subst 18441 18446 18443 18530 18535
subst 18441 18443 18433 18444 18536
refl 18437
law 18538
subst 18440 18436 18433 18537 18539
+ 18413 1
+ 5 18531
= 18541 18542
spec 22 18395 14943
spec 18543 51 18544
subst 18432 18437 18434 18540 18545
subst 18432 18434 18424 18435 18546
refl 18428
law 18548
subst 18431 18427 18424 18547 18549
+ 18414 1
+ 5 18541
= 18551 18552
spec 22 18396 14943
spec 18553 51 18554
subst 18423 18428 18425 18550 18555
subst 18423 18425 18398 18426 18556
refl 18419
law 18558
subst 18422 18418 18398 18557 18559
+ 18415 1
+ 51 18551
= 18561 18562
spec 17022 18397 17023
spec 18563 51 18564
subst 18417 18419 18399 18560 18565
s 18398
= 1 18416
+ 18398 0
s 18569
+ 18415 0
s 18571
= 18572 193
add0 18398
law 18574
refl 18570
law 18576
subst 18573 18569 18398 18575 18577
addS 18398 0
law 18579
subst 18417 18570 18567 18578 18580
refl 18408
law 18582
subst 18568 18408 18567 18581 18583
= 18405 193
= 18404 1
+ 1 18383
+ 1 18587
+ 51 18588
* 233 18589
+ 5 486
+ 5 18591
+ 51 18592
* 15159 18593
= 18594 1
+ 1 18393
+ 18589 18596
+ 5 18410
+ 18593 18598
= 18599 1
+ 18588 18596
+ 51 18601
+ 18592 18598
+ 51 18603
= 18604 233
= 18603 1
+ 18587 18596
+ 1 18607
+ 18591 18598
+ 5 18609
= 18610 8
= 18609 1
+ 18383 18596
+ 1 18613
+ 486 18598
+ 5 18615
= 18616 8
+ 486 8
+ 5 18454
= 18618 18619
spec 18461 1 18462
spec 18620 18393 18621
refl 18614
law 18623
subst 18617 18613 18395 18622 18624
+ 18591 1
= 18626 18619
spec 22 18383 14943
spec 18627 18596 18628
subst 18612 18614 18396 18625 18629
refl 18608
law 18631
subst 18611 18607 18396 18630 18632
+ 18592 1
+ 5 18626
= 18634 18635
spec 22 18587 14943
spec 18636 18596 18637
subst 18606 18608 18397 18633 18638
refl 18602
law 18640
subst 18605 18601 18397 18639 18641
+ 18593 1
+ 51 18634
= 18643 18644
spec 17022 18588 17023
spec 18645 18596 18646
subst 18600 18602 18398 18642 18647
* 51 18589
* 1 18589
+ 18649 18650
* 51 18593
* 5 18593
+ 18652 18653
= 18654 1
+ 18589 18650
+ 18593 18653
= 18657 18643
= 18653 1
* 1 18588
+ 52 18660
* 5 18592
+ 14994 18662
= 18663 1
+ 1 18660
+ 5 18662
= 18666 8
= 18662 1
* 1 18587
+ 18383 18669
* 5 18591
+ 486 18671
= 18672 18454
* 5 8
+ 486 59
= 18674 18675
spec 73 1 15048
spec 18676 18383 18677
refl 18670
law 18679
subst 18673 18669 18392 18678 18680
spec 18676 18587 18677
subst 18668 18670 18393 18681 18682
refl 18665
law 18684
subst 18667 18660 18393 18683 18685
+ 1 18662
= 18663 18687
refl 18661
law 18689
subst 18688 52 1 15056 18690
subst 18664 18665 18596 18686 18691
spec 15063 18588 15064
subst 18659 18661 18596 18692 18693
refl 18656
law 18695
subst 18658 18650 18596 18694 18696
+ 1 18653
= 18654 18698
= 18652 1
* 51 18588
+ 17147 18701
* 51 18592
+ 17147 18703
= 18704 1
+ 51 18701
+ 51 18703
= 18707 233
= 18703 1
* 51 18587
+ 55 18710
* 51 18591
+ 234 18712
= 18713 1
+ 1 18710
+ 5 18712
= 18716 8
= 18712 1
* 51 18383
+ 55 18719
* 51 486
+ 234 18721
= 18722 1
+ 1 18719
+ 5 18721
= 18725 8
spec 56 18383 1572
refl 18724
law 18728
subst 18726 18719 18383 18727 18729
+ 1 18721
= 18722 18731
refl 18720
law 18733
subst 18732 55 1 15552 18734
subst 18723 18724 18587 18730 18735
spec 16441 1 16442
spec 16440 18383 18737
subst 18718 18720 18587 18736 18738
refl 18715
law 18740
subst 18717 18710 18587 18739 18741
+ 1 18712
= 18713 18743
refl 18711
law 18745
subst 18744 55 1 15552 18746
subst 18714 18715 18588 18742 18747
spec 16440 18587 18737
subst 18709 18711 18588 18748 18749
refl 18706
law 18751
subst 18708 18701 18588 18750 18752
+ 1 18703
= 18704 18754
refl 18702
law 18756
subst 18755 17147 51 17162 18757
subst 18705 18706 18589 18753 18758
spec 17169 18588 17170
subst 18700 18702 18589 18759 18760
refl 18651
law 18762
subst 18699 18649 18589 18761 18763
subst 18655 18656 18597 18697 18764
spec 15163 1 15164
spec 15162 18589 18766
subst 18595 18651 18597 18765 18767
subst 18595 18597 18398 18648 18768
* 233 18400
* 15159 18403
= 18771 15160
= 18403 1
* 233 233
* 15159 15159
= 18775 1
+ 233 18587
spec 17021 18587 17615
* 1 233
+ 17167 18779
* 51 15159
* 5 15159
+ 18781 18782
= 18783 1
+ 233 18779
+ 15159 18782
= 18786 17020
= 18782 1
+ 52 18383
+ 14994 486
+ 1 486
= 18790 18791
refl 18789
law 18793
subst 18792 52 1 15056 18794
spec 15063 1 15064
subst 18788 18789 18587 18795 18796
refl 18785
law 18798
subst 18787 18779 18587 18797 18799
+ 1 18782
= 18783 18801
= 18781 1
+ 17147 234
= 18804 1
+ 51 55
+ 51 234
= 18807 233
refl 18806
law 18809
subst 18808 55 1 15552 18810
+ 1 234
= 18804 18812
refl 17168
law 18814
subst 18813 17147 51 17162 18815
subst 18805 18806 233 18811 18816
spec 17169 1 17170
subst 18803 17168 233 18817 18818
refl 18780
law 18820
subst 18802 17167 233 18819 18821
subst 18784 18785 18777 18800 18822
spec 15162 233 18766
subst 18776 18780 18777 18823 18824
subst 18776 18777 18589 18778 18825
* 233 193
* 15159 6
= 18828 15160
refl 18827
law 18830
subst 18829 193 233 17638 18831
* 1 6
= 18403 18833
refl 18400
law 18835
subst 18834 193 233 17638 18836
subst 18773 18827 18774 18832 18837
subst 18773 18774 18589 18826 18838
refl 18770
law 18840
subst 18772 18400 18589 18839 18841
* 1 18403
= 18404 18843
refl 18401
law 18845
subst 18844 193 233 17638 18846
subst 18586 18770 18590 18842 18847
subst 18586 18590 18398 18769 18848
refl 18402
law 18850
subst 18585 18401 18398 18849 18851
subst 18407 18567 18408 18584 18852
subst 18407 18408 18399 18566 18853
subst 18406 18402 18399 18854 18851
+ 51 233
+ 51 18587
* 18856 18857
+ 51 15159
+ 51 18591
* 18859 18860
= 18861 1
+ 1 18596
+ 51 18863
+ 18857 18864
+ 5 18598
+ 51 18866
+ 18860 18867
= 18868 1
+ 18587 18864
+ 51 18870
+ 18591 18867
+ 51 18872
= 18873 233
= 18872 1
+ 18383 18864
+ 1 18876
+ 486 18867
+ 5 18878
= 18879 8
= 18878 1
+ 18383 18863
+ 51 18882
+ 486 18866
+ 51 18884
= 18885 233
= 18884 1
spec 18620 18596 18621
subst 18887 18614 18396 18625 18888
refl 18883
law 18890
subst 18886 18882 18396 18889 18891
spec 18456 18863 18463
subst 18881 18883 18424 18892 18893
refl 18877
law 18895
subst 18880 18876 18424 18894 18896
spec 18627 18864 18628
subst 18875 18877 18425 18897 18898
subst 18875 18425 18398 18426 18899
refl 18871
law 18901
subst 18874 18870 18398 18900 18902
+ 18860 1
+ 51 18626
= 18904 18905
spec 17022 18587 17023
spec 18906 18864 18907
subst 18869 18871 18399 18903 18908
* 51 18857
* 233 18857
+ 18910 18911
* 51 18860
* 15159 18860
+ 18913 18914
= 18915 1
+ 18857 18911
+ 18860 18914
= 18918 18904
= 18914 1
+ 1 18392
+ 18857 18921
+ 5 18409
+ 18860 18923
= 18924 1
+ 18587 18921
+ 51 18926
+ 18591 18923
+ 51 18928
= 18929 233
= 18928 1
+ 18383 18921
+ 1 18932
+ 486 18923
+ 5 18934
= 18935 8
spec 18620 18392 18621
refl 18933
law 18938
subst 18936 18932 18596 18937 18939
spec 18627 18921 18628
subst 18931 18933 18863 18940 18941
refl 18927
law 18943
subst 18930 18926 18863 18942 18944
spec 18906 18921 18907
subst 18925 18927 18864 18945 18946
* 1 18857
+ 18910 18948
* 5 18860
+ 18913 18950
= 18951 1
+ 18857 18948
+ 18860 18950
= 18954 18904
= 18950 1
+ 52 18669
+ 14994 18671
= 18958 1
+ 1 18669
+ 5 18671
= 18961 8
refl 18960
law 18963
subst 18962 18669 18392 18678 18964
+ 1 18671
= 18958 18966
refl 18957
law 18968
subst 18967 52 1 15056 18969
subst 18959 18960 18921 18965 18970
spec 15063 18587 15064
subst 18956 18957 18921 18971 18972
refl 18953
law 18974
subst 18955 18948 18921 18973 18975
+ 1 18950
= 18951 18977
= 18913 1
+ 17147 18710
+ 17147 18712
= 18981 1
+ 51 18710
+ 51 18712
= 18984 233
refl 18983
law 18986
subst 18985 18710 18587 18739 18987
= 18981 18743
refl 18980
law 18990
subst 18989 17147 51 17162 18991
subst 18982 18983 18857 18988 18992
spec 17169 18587 17170
subst 18979 18980 18857 18993 18994
refl 18949
law 18996
subst 18978 18910 18857 18995 18997
subst 18952 18953 18922 18976 18998
spec 15162 18857 18766
subst 18920 18949 18922 18999 19000
subst 18920 18922 18864 18947 19001
refl 18917
law 19003
subst 18919 18911 18864 19002 19004
+ 1 18914
= 18915 19006
refl 18912
law 19008
subst 19007 18910 18857 18995 19009
subst 18916 18917 18865 19005 19010
* 18859 1
+ 55 15160
= 19012 19013
spec 15163 233 15164
spec 19014 18857 19015
subst 18862 18912 18865 19011 19016
subst 18862 18865 18399 18909 19017
* 193 1
s 19019
* 18856 19020
* 18859 18389
= 19022 19012
= 18389 1
+ 18587 51
+ 18591 51
= 19026 1
+ 51 18383
+ 1 19028
spec 16473 18383 16475
+ 18383 51
+ 1 19031
+ 486 51
+ 5 19033
= 19034 8
= 18454 18791
spec 15 18383 1572
spec 19036 51 19037
refl 19032
law 19039
subst 19035 19031 19028 19038 19040
spec 18627 51 18628
subst 19027 19032 19029 19041 19042
subst 19027 19029 18857 19030 19043
s 18587
= 1 19026
+ 18587 0
s 19047
+ 18591 0
s 19049
= 19050 193
add0 18587
law 19052
refl 19048
law 19054
subst 19051 19047 18587 19053 19055
addS 18587 0
law 19057
subst 19027 19048 19045 19056 19058
refl 19025
law 19060
subst 19046 19025 19045 19059 19061
= 18389 193
= 18388 1
* 233 1
* 15159 5
= 19066 1
+ 55 18383
+ 234 486
= 19069 18791
refl 19068
law 19071
subst 19070 55 1 15552 19072
spec 15162 1 18766
subst 19067 19068 18587 19073 19074
= 18388 64
refl 19019
law 19077
subst 19076 193 233 17638 19078
subst 19064 19065 18587 19075 19079
refl 19020
law 19081
subst 19063 19019 18587 19080 19082
subst 19024 19045 19025 19062 19083
subst 19024 19025 18857 19044 19084
refl 19021
law 19086
subst 19023 19020 18857 19085 19087
* 1 18389
= 18390 19089
s 193
= 11509 1
+ 233 51
+ 15159 51
= 19094 1
+ 51 17619
+ 51 17587
= 19097 233
refl 19096
law 19099
subst 19098 17619 233 17621 19100
spec 17021 51 17615
subst 19095 19096 18856 19101 19102
s 233
= 1 19094
+ 233 0
s 19106
+ 15159 0
s 19108
= 19109 193
add0 233
law 19111
refl 19107
law 19113
subst 19110 19106 233 19112 19114
addS 233 0
law 19116
subst 19095 19107 19104 19115 19117
refl 19093
law 19119
subst 19105 19093 19104 19118 19120
= 11509 193
refl 19091
law 19123
subst 19122 193 233 17638 19124
subst 19092 19104 19093 19121 19125
subst 19092 19093 18856 19103 19126
* 19091 19020
refl 19128
law 19129
subst 19090 19091 18856 19127 19130
subst 18391 19021 18858 19088 19131
subst 18391 18858 18399 19018 19132
subst 18391 18399 18402 18855 19133
subst 18386 193 5 18387 19134
mp 18379 18380 19135
intro 19136
mp 18376 1572 19137
intro 19138
gen 19139
mp 196 18369 19140
intro 19141
dne 19142
intro 19143
gen 19144
mp 494 18367 19145
intro 19146
spec 198 1 1572
= 0 1
imp 19149 89
imp 377 19150
spec 189 0 1572
spec 19151 1 19152
mp 377 19153 1572
subst 5020 1 0 1572 5028
mp 19149 19154 19155
intro 19156
mp 192 19148 19157
intro 19158
gen 19159
mp 485 19147 19160
intro 19161
imp 463 89
all 19163
= 13590 17
imp 19165 89
all 19166
imp 19167 89
imp 19168 89
imp 277 19169
imp 19170 89
imp 19171 89
all 19172
imp 19173 89
* 193 5
spec 447 19175 1572
spec 19174 17 19176
imp 287 89
all 19178
imp 19179 89
spec 19178 1 1572
imp 13597 287
* 527 1
+ 19183 5
= 19184 255
imp 19185 89
all 19186
imp 19187 89
imp 19188 89
imp 7718 19189
imp 19190 89
imp 19191 7727
all 19192
= 456 262
imp 19194 89
all 19195
imp 19196 89
imp 19197 89
imp 454 19198
imp 19199 89
imp 19200 7737
all 19201
all 19202
spec 476 112 1572
spec 19203 17 19204
spec 19193 5 19205
spec 19182 1 19206
mp 463 19207 1572
mp 472 19181 19208
intro 19209
mp 19180 1572 19210
intro 19211
gen 19212
mp 19164 19177 19213
intro 19214
dne 19215
gen 19216
gen 19217
gen 19218
mp 483 19162 19219
intro 19220
mp 462 1572 13724
intro 19222
dne 19223
mp 454 1572 19224
mp 460 1572 1572
intro 19226
intro 19227
mp 462 1572 19228
intro 19229
dne 19230
spec 607 1 1572
= 1 13737
subst 19233 456 127 1572 13745
subst 9110 456 465 13746 19234
mp 466 19232 19235
intro 19236
mp 609 1572 19237
intro 19238
gen 19239
mp 459 19231 19240
intro 19241
dne 19242
mp 469 19225 19243
intro 19244
intro 19245
gen 19246
gen 19247
gen 19248
gen 19249
mp 477 19221 19250
intro 19251
= 436 168
imp 19253 89
all 19254
imp 19255 89
imp 19256 89
imp 434 19257
imp 19258 89
imp 19259 89
all 19260
imp 19261 89
imp 446 19262
all 19263
= 7 168
imp 19265 89
all 19266
imp 19267 89
+ 18370 5
= 19269 0
imp 19270 89
all 19271
imp 19272 89
imp 19273 89
imp 19268 19274
imp 19275 89
imp 19276 89
all 19277
imp 19278 89
ind 446
+ 58 0
= 19281 0
imp 19282 89
all 19283
imp 19284 89
imp 19285 89
imp 368 19286
imp 19287 89
spec 19277 0 1572
mp 368 1572 17552
* 193 0
+ 19291 0
= 19292 0
spec 19283 0 1572
* 6 0
+ 19295 0
= 19296 1
mul0 193
law 19298
add0 19291
law 19300
subst 19297 19291 0 19299 19301
mp 19293 19294 19302
intro 19303
mp 19285 19290 19304
intro 19305
mp 19288 19289 19306
intro 19307
mp 19279 19280 19308
+ 712 5
= 19310 249
imp 19311 89
all 19312
imp 19313 89
imp 19314 89
imp 16642 19315
imp 19316 89
imp 19317 89
all 19318
imp 19319 89
mp 440 1572 1572
intro 19321
intro 19322
mp 442 1572 19323
intro 19324
dne 19325
+ 13783 5
= 19327 702
imp 19328 89
all 19329
imp 19330 89
imp 19331 89
imp 16733 19332
imp 19333 89
imp 19334 89
all 19335
imp 19336 89
= 6 249
imp 19338 89
s 168
+ 19340 1
= 19341 702
imp 19342 89
all 19343
imp 19344 89
+ 712 168
= 19346 249
imp 19347 89
all 19348
imp 19349 89
imp 19350 89
imp 19345 19351
imp 19352 89
spec 19335 6 1572
imp 17586 89
= 10810 5
imp 19356 89
all 19357
imp 19358 89
imp 19355 19359
imp 12949 19360
spec 210 6 1572
spec 19361 249 19362
mp 12903 19363 1572
mp 19339 19364 1572
mp 19345 1572 19365
+ 435 6
= 19367 168
spec 19348 1 1572
+ 709 168
= 19370 1
s 436
s 13768
= 19373 193
refl 19372
law 19375
subst 19374 436 17 1572 19376
addS 435 5
law 19378
subst 19371 19372 168 19377 19379
mp 19368 19369 19380
intro 19381
mp 19350 19366 19382
intro 19383
mp 19353 19354 19384
intro 19385
mp 19337 1572 19386
intro 19387
+ 712 0
= 19389 249
imp 19390 89
all 19391
imp 19392 89
imp 19393 89
imp 14537 19394
imp 19395 89
spec 19335 0 1572
spec 368 112 1572
mp 14537 1572 19398
* 249 193
+ 19400 0
= 19401 168
spec 19391 193 1572
+ 14208 0
= 19404 1
+ 435 249
= 14052 1
+ 64 1
+ 64 168
= 19408 19409
= 1 702
= 1 168
refl 6
law 19413
subst 19412 6 249 1572 19414
refl 249
law 19416
subst 19411 249 6 19415 19417
+ 58 6
refl 19419
law 19420
subst 19410 6 249 19418 19421
subst 19407 19367 168 19380 19422
mulS 249 1
law 19424
add0 19400
law 19426
subst 19405 19400 19406 19425 19427
subst 19405 19406 168 19423 19428
mp 19402 19403 19429
intro 19430
mp 19393 19399 19431
intro 19432
mp 19396 19397 19433
intro 19434
mp 19337 1572 19435
intro 19436
mp 19339 19388 19437
intro 19438
dne 19439
mp 19337 1572 19440
intro 19441
gen 19442
mp 439 19326 19443
intro 19444
dne 19445
intro 19446
mp 442 1572 13941
intro 19448
dne 19449
mp 434 19447 19450
mp 19320 1572 19451
intro 19452
gen 19453
mp 445 1572 19454
intro 19455
dne 19456
intro 19457
gen 19458
mp 19264 19309 19459
gen 19460
mp 448 19252 19461
intro 19462
= 8 249
imp 19464 89
all 19465
imp 19466 89
imp 19467 416
imp 377 19468
all 19469
imp 19470 420
imp 19471 89
imp 19472 89
imp 377 19473
imp 19474 89
imp 19475 89
all 19476
imp 19477 89
imp 428 19478
all 19479
= 8 0
imp 19481 89
all 19482
imp 19483 89
imp 19484 416
imp 377 19485
all 19486
imp 19487 200
imp 19488 89
imp 19489 89
imp 377 19490
imp 19491 89
imp 19492 89
all 19493
imp 19494 89
ind 428
= 59 168
imp 19497 89
all 19498
imp 19499 89
imp 19484 19500
imp 377 19501
all 19502
imp 102 89
imp 19503 19504
imp 19505 89
imp 19506 89
imp 368 19507
imp 19508 89
spec 19493 193 1572
= 233 0
imp 19511 89
all 19512
imp 19513 89
spec 181 0 1572
imp 108 377
imp 373 19516
all 19517
spec 125 51 1572
spec 19518 1 19519
spec 19517 0 19520
mp 377 19521 1572
mp 19484 19522 1572
mp 19514 19515 19523
intro 19524
dne 19525
intro 19526
intro 19527
gen 19528
mp 19503 1572 19529
mp 102 19530 13572
intro 19531
mp 19506 19290 19532
intro 19533
mp 19509 19510 19534
intro 19535
mp 19495 19496 19536
= 8 702
imp 19538 89
all 19539
imp 19540 89
imp 19541 416
imp 377 19542
all 19543
imp 764 89
imp 19544 19545
imp 19546 89
imp 19547 89
imp 377 19548
imp 19549 89
imp 19550 89
all 19551
imp 19552 89
* 5 168
= 233 19554
imp 19555 89
all 19556
imp 19557 89
* 17 249
= 59 19559
imp 19560 89
all 19561
imp 19562 89
imp 19467 19563
imp 377 19564
all 19565
= 113 19554
imp 19567 89
all 19568
imp 19569 89
imp 19570 89
imp 19566 19571
imp 19572 89
imp 19573 89
imp 19558 19574
imp 19575 89
spec 19551 18833 1572
= 233 168
imp 19578 89
all 19579
imp 19580 89
spec 384 1 1572
spec 383 6 19582
mp 377 19583 1572
spec 368 5 1572
mp 19581 19584 19585
mp 19558 1572 19586
imp 19412 89
= 70 112
imp 19589 89
all 19590
imp 19591 89
= 70 148
imp 19593 89
all 19594
imp 19595 89
imp 19592 19596
spec 397 1 1572
spec 396 5 19598
spec 19597 168 19599
imp 510 562
imp 377 19601
spec 19602 1 1572
mp 377 19603 1572
spec 399 17 16854
spec 209 168 14314
mp 19467 19606 1572
mp 19588 19607 1572
mp 434 19605 19608
mp 412 19604 19609
mp 416 19600 19610
mp 19563 1572 19611
intro 19612
= 64 19554
spec 19561 5 1572
= 16975 19559
subst 5020 1 168 1572 5028
* 1 249
= 435 19618
spec 66 168 1572
spec 19619 5 19620
subst 19616 168 1 19617 19621
mp 19614 19615 19622
intro 19623
mp 19563 1572 19624
intro 19625
mp 19588 19613 19626
intro 19627
dne 19628
intro 19629
intro 19630
gen 19631
mp 19566 1572 19632
= 8 19554
imp 19634 89
all 19635
imp 19636 89
spec 12700 1 12701
spec 14479 18833 19638
mp 121 19639 1572
spec 407 1 1572
spec 406 6 19641
mp 19581 19642 19585
mp 19637 19640 19643
mp 19570 19633 19644
intro 19645
mp 19573 19587 19646
intro 19647
mp 19576 19577 19648
intro 19649
intro 19650
mp 121 1572 1572
intro 19652
intro 19653
mp 421 1572 19654
intro 19655
dne 19656
mp 121 19651 19657
intro 19658
mp 419 1572 1572
intro 19660
intro 19661
mp 421 1572 19662
intro 19663
dne 19664
mp 419 19659 19665
intro 19666
mp 422 1572 1572
intro 19668
intro 19669
mp 424 1572 19670
intro 19671
dne 19672
mp 422 19667 19673
intro 19674
mp 424 1572 12860
intro 19676
dne 19677
mp 377 19675 19678
intro 19679
mp 425 19680 1572
mp 19553 1572 19681
intro 19682
gen 19683
mp 427 1572 19684
intro 19685
dne 19686
intro 19687
gen 19688
mp 19480 19537 19689
gen 19690
mp 430 19463 19691
intro 19692
+ 14997 1
= 19694 69
imp 19695 89
all 19696
imp 19697 89
= 25 14997
imp 19699 89
all 19700
imp 19701 89
= 113 15835
imp 19703 89
all 19704
imp 19705 89
+ 15835 1
= 19707 5
imp 19708 89
all 19709
imp 19710 89
imp 19711 121
imp 19706 19712
spec 14480 14994 14481
spec 19713 59 19714
= 5 14994
spec 14321 14994 14322
= 1 14997
refl 14994
law 19719
subst 19718 14994 5 15020 19720
mp 19716 19717 19721
mp 19702 19715 19722
= 19707 148
imp 19724 89
all 19725
imp 19726 89
imp 377 19727
imp 16664 19728
= 147 5253
imp 19730 89
all 19731
imp 19732 89
imp 108 19733
imp 14529 19734
all 19735
= 12426 112
imp 19737 89
all 19738
imp 19739 89
+ 1873 1
= 19741 148
imp 19742 89
all 19743
imp 19744 89
imp 108 19745
imp 19740 19746
all 19747
all 19748
spec 157 5 1572
spec 19749 5 19750
spec 19736 51 19751
spec 19729 1 19752
mp 12895 19753 12897
mp 377 19754 1572
mp 19698 19723 19755
intro 19756
gen 19757
gen 19758
mp 408 19693 19759
intro 19760
+ 17589 1
= 19762 17587
imp 19763 89
all 19764
imp 19765 89
= 15713 18
imp 19767 89
all 19768
imp 19769 89
imp 19770 14477
all 19771
spec 166 5 1572
spec 19772 1 19773
spec 164 51 19774
= 169 17587
imp 19776 89
all 19777
imp 19778 89
= 19762 168
imp 19780 89
all 19781
imp 19782 89
+ 15992 1
= 19784 249
imp 19785 89
all 19786
imp 19787 89
= 19784 5
imp 19789 89
all 19790
imp 19791 89
imp 12949 19792
imp 19788 19793
+ 15171 1
= 19795 17
imp 19796 89
all 19797
imp 19798 89
= 19795 5
imp 19800 89
all 19801
imp 19802 89
imp 108 19803
imp 19799 19804
all 19805
spec 125 17587 1572
spec 19806 6 19807
spec 19794 17619 19808
= 17587 6
imp 17591 19792
spec 110 17587 1572
spec 19811 6 19812
subst 19412 6 15159 17608 19414
subst 17591 15159 6 19814 17588
mp 19810 19813 19815
mp 19783 19809 19816
= 7 17587
imp 19818 89
all 19819
imp 19820 89
= 250 168
imp 19822 89
all 19823
imp 19824 89
imp 186 12949
imp 19825 19826
spec 12958 193 12959
spec 19827 17619 19828
mp 173 19829 1572
= 193 17619
imp 17618 186
spec 110 193 1572
spec 19832 17619 19833
subst 17622 17619 233 17621 17636
subst 17618 233 17619 19835 17638
mp 19831 19834 19836
mp 19821 19830 19837
mp 19779 19817 19838
mp 19766 19775 19839
intro 19840
gen 19841
gen 19842
mp 401 19761 19843
intro 19844
= 5206 495
imp 19846 89
all 19847
imp 19848 89
* 112 64
= 19850 69
spec 19847 64 1572
* 127 15645
= 19853 1
* 386 5
* 5253 17
= 19856 16975
refl 19855
law 19858
subst 19857 386 17 1572 19859
= 1 19856
spec 5190 1 5191
spec 5256 5 19862
subst 19861 19855 19850 19863 19859
subst 19854 19855 69 19860 19864
mp 19851 19852 19865
intro 19866
mp 19849 1572 19867
intro 19868
gen 19869
mp 389 1572 19870
intro 19871
dne 19872
intro 19873
gen 19874
gen 19875
gen 19876
mp 398 19845 19877
intro 19878
+ 17147 1
= 19880 69
imp 19881 89
all 19882
imp 19883 89
= 233 17147
imp 19885 89
all 19886
imp 19887 89
= 19880 5
imp 19889 89
all 19890
imp 19891 89
imp 19892 377
imp 19888 19893
spec 19518 17147 19519
spec 19894 59 19895
= 51 17147
= 51 1
imp 19898 377
spec 110 51 1572
spec 19899 17147 19900
= 1 17147
refl 17147
law 19903
subst 19902 17147 51 17162 19904
mp 19897 19901 19905
mp 19888 19896 19906
= 19880 148
imp 19908 89
all 19909
imp 19910 89
imp 377 19911
imp 636 19912
= 14548 5253
imp 19914 89
all 19915
imp 19916 89
imp 108 19917
imp 506 19918
all 19919
spec 14563 5 14564
spec 19920 51 19921
spec 19913 1 19922
mp 373 19923 1572
mp 377 19924 1572
mp 19884 19907 19925
intro 19926
intro 19927
gen 19928
gen 19929
mp 385 19879 19930
intro 19931
imp 97 368
spec 175 0 1572
spec 19933 1 19934
mp 97 19935 16624
gen 19936
mp 369 19932 19937
intro 19938
= 51 225
imp 19940 89
all 19941
imp 19942 89
imp 19943 89
imp 223 19944
imp 19945 89
= 51 264
imp 19947 89
all 19948
imp 19949 89
imp 19950 89
imp 261 19951
imp 19952 89
* 17 290
* 262 5
+ 19954 19955
s 19956
+ 19957 1
= 19958 297
imp 19959 89
all 19960
imp 19961 89
+ 302 19956
= 51 19963
imp 19964 89
all 19965
imp 19966 89
imp 19967 89
imp 19962 19968
imp 19969 89
+ 17 6561
s 19971
+ 19972 1
= 19973 316
imp 19974 89
all 19975
imp 19976 89
+ 321 19971
= 278 19978
imp 19979 89
all 19980
imp 19981 89
imp 19982 89
imp 19977 19983
imp 19984 89
imp 19985 89
imp 19970 19986
imp 19987 89
imp 287 19988
imp 19953 19989
imp 254 19990
all 19991
all 19992
all 19993
imp 19946 339
imp 19995 89
imp 19996 89
imp 19994 19997
imp 19998 89
imp 19999 89
imp 248 20000
imp 20001 89
imp 20002 89
imp 19946 20003
imp 20004 89
imp 20005 89
all 20006
imp 20007 89
imp 20008 89
all 20009
imp 20010 89
imp 20011 89
all 20012
imp 20013 89
spec 360 51 1572
s 17147
= 217 20016
imp 20017 89
all 20018
imp 20019 89
* 1 20016
+ 20021 51
= 51 20022
imp 20023 89
all 20024
imp 20025 89
imp 20026 89
imp 20020 20027
imp 20028 89
* 249 51
s 20030
= 169 20031
imp 20032 89
all 20033
imp 20034 89
* 1 20031
+ 20036 17
= 51 20037
imp 20038 89
all 20039
imp 20040 89
imp 20041 89
imp 20035 20042
imp 20043 89
+ 14911 15473
s 20045
+ 20046 1
* 295 51
s 20048
= 20047 20049
imp 20050 89
all 20051
imp 20052 89
* 1 20049
+ 20054 20045
= 51 20055
imp 20056 89
all 20057
imp 20058 89
imp 20059 89
imp 20053 20060
imp 20061 89
+ 17 7652
s 20063
+ 20064 1
= 20065 316
imp 20066 89
all 20067
imp 20068 89
+ 321 20063
= 278 20070
imp 20071 89
all 20072
imp 20073 89
imp 20074 89
imp 20069 20075
imp 20076 89
imp 20077 89
imp 20062 20078
imp 20079 89
imp 287 20080
imp 20044 20081
imp 254 20082
all 20083
all 20084
all 20085
imp 20029 339
imp 20087 89
imp 20088 89
imp 20086 20089
imp 20090 89
imp 20091 89
imp 248 20092
imp 20093 89
imp 20094 89
imp 20029 20095
imp 20096 89
imp 20097 89
all 20098
imp 20099 89
imp 20100 89
all 20101
imp 20102 89
spec 20012 51 1572
= 0 241
imp 20105 89
all 20106
imp 20107 89
imp 20108 89
imp 239 20109
imp 20110 89
= 0 280
imp 20112 89
all 20113
imp 20114 89
imp 20115 89
imp 277 20116
imp 20117 89
+ 14845 5186
s 20119
+ 20120 1
= 20121 20049
imp 20122 89
all 20123
imp 20124 89
+ 20054 20119
= 51 20126
imp 20127 89
all 20128
imp 20129 89
imp 20130 89
imp 20125 20131
imp 20132 89
+ 17 1328
s 20134
+ 20135 1
= 20136 316
imp 20137 89
all 20138
imp 20139 89
+ 321 20134
= 0 20141
imp 20142 89
all 20143
imp 20144 89
imp 20145 89
imp 20140 20146
imp 20147 89
imp 20148 89
imp 20133 20149
imp 20150 89
imp 20118 20151
imp 20044 20152
imp 254 20153
all 20154
all 20155
all 20156
imp 20111 89
imp 20029 20158
imp 20159 89
imp 20160 89
imp 20157 20161
imp 20162 89
imp 20163 89
imp 20111 20164
imp 20165 89
imp 20166 89
imp 20029 20167
imp 20168 89
imp 20169 89
all 20170
imp 20171 89
spec 20101 0 1572
= 233 20016
imp 20174 89
all 20175
imp 20176 89
+ 20021 0
= 0 20178
imp 20179 89
all 20180
imp 20181 89
imp 20182 89
imp 20177 20183
imp 20184 89
= 7 20031
imp 20186 89
all 20187
imp 20188 89
+ 20036 5
= 0 20190
imp 20191 89
all 20192
imp 20193 89
imp 20194 89
imp 20189 20195
imp 20196 89
+ 16383 5253
s 20198
+ 20199 1
= 20200 20049
imp 20201 89
all 20202
imp 20203 89
+ 20054 20198
= 51 20205
imp 20206 89
all 20207
imp 20208 89
imp 20209 89
imp 20204 20210
imp 20211 89
+ 17 14827
s 20213
+ 20214 1
= 20215 20049
imp 20216 89
all 20217
imp 20218 89
+ 20054 20213
= 0 20220
imp 20221 89
all 20222
imp 20223 89
imp 20224 89
imp 20219 20225
imp 20226 89
imp 20227 89
imp 20212 20228
imp 20229 89
imp 20197 20230
imp 20044 20231
imp 254 20232
all 20233
all 20234
all 20235
imp 20185 89
imp 20029 20237
imp 20238 89
imp 20239 89
imp 20236 20240
imp 20241 89
imp 20242 89
imp 20185 20243
imp 20244 89
imp 20245 89
imp 20029 20246
imp 20247 89
spec 20170 51 1572
+ 216 0
= 20250 20016
spec 20018 0 1572
= 20250 1
+ 51 51
= 1 20016
= 20016 1
= 1 20254
= 20254 1
+ 51 0
s 20259
= 20260 193
add0 51
law 20262
refl 20260
law 20264
subst 20261 20259 51 20263 20265
addS 51 0
law 20267
subst 20258 20260 216 20266 20268
refl 20254
law 20270
subst 20257 20254 216 20269 20271
= 20016 193
refl 20016
law 20274
subst 20273 17147 51 17162 20275
subst 20256 216 20254 20272 20276
subst 20255 20016 20254 20277 20275
+ 20254 0
add0 20254
law 20280
= 20250 17624
refl 20250
law 20283
subst 20282 216 20254 20272 20284
subst 20253 20279 20254 20281 20285
subst 20253 20254 20016 20278 20286
mp 20251 20252 20287
intro 20288
mp 20020 1572 20289
* 0 20016
+ 20291 51
= 51 20292
spec 20024 0 1572
= 1 20292
= 20292 1
+ 0 51
spec 3 51 1572
= 20292 17619
= 20291 1
* 0 20254
spec 49 20254 1572
= 20291 48
refl 20291
law 20304
subst 20303 20016 20254 20277 20305
subst 20300 20301 0 20302 20306
refl 20292
law 20308
subst 20299 20291 0 20307 20309
subst 20296 20297 51 20298 20310
subst 20295 20292 51 20311 20309
mp 20293 20294 20312
intro 20313
mp 20026 20290 20314
intro 20315
mp 20029 1572 20316
= 20254 20016
spec 20175 51 1572
mp 20318 20319 20278
intro 20320
mp 20177 1572 20321
+ 20291 0
= 0 20323
spec 20180 0 1572
= 1 20323
= 20323 1
+ 0 0
add0 0
law 20329
= 20323 17624
refl 20323
law 20332
subst 20331 20291 0 20307 20333
subst 20327 20328 0 20330 20334
subst 20326 20323 0 20335 20333
mp 20324 20325 20336
intro 20337
mp 20182 20322 20338
intro 20339
mp 20185 1572 20340
= 250 112
imp 20342 89
all 20343
imp 20344 89
spec 181 17 1572
= 2 112
imp 20347 89
all 20348
imp 20349 89
= 703 0
imp 20351 89
all 20352
imp 20353 89
imp 97 8460
imp 20354 20355
spec 8473 0 8474
spec 20356 17 20357
mp 254 20358 1572
spec 97 17 1572
mp 20350 20359 20360
mp 20345 20346 20361
intro 20362
dne 20363
intro 20364
intro 20365
intro 20366
gen 20367
gen 20368
gen 20369
mp 20236 1572 20370
mp 20185 20317 20340
intro 20372
mp 20239 20371 20373
intro 20374
mp 20242 20341 20375
intro 20376
mp 20245 20317 20377
intro 20378
mp 20248 20249 20379
intro 20380
mp 20172 20173 20381
intro 20382
mp 20103 20104 20383
intro 20384
mp 20014 20015 20385
intro 20386
gen 20387
gen 20388
mp 364 19939 20389
intro 20390
spec 12958 1 12959
spec 16618 5 20392
spec 13305 1 13306
mp 108 20394 1572
mp 187 20395 1572
mp 186 20393 20396
mp 204 20397 1572
mp 12944 12945 20398
intro 20399
dne 20400
intro 20401
intro 20402
gen 20403
gen 20404
mp 215 20391 20405
intro 20406
mp 192 19148 1572
= 703 112
imp 20409 89
all 20410
imp 20411 89
spec 20410 1 1572
+ 702 5
= 20414 1
= 1 133
refl 135
law 20417
subst 20416 135 17 1572 20418
subst 2088 17 135 20419 2096
= 20414 128
+ 51 12707
+ 112 193
+ 127 6
= 1 20424
= 20424 1
+ 112 233
+ 127 15159
= 20428 1
+ 51 113
+ 51 12506
= 20431 233
spec 5341 1 5342
refl 20430
law 20434
subst 20432 113 12707 20433 20435
+ 127 233
+ 51 128
= 20437 20438
spec 15405 51 15406
spec 20439 1 20440
subst 20429 20430 20422 20436 20441
= 20424 128
refl 20423
law 20444
subst 20443 193 233 17638 20445
subst 20426 20427 20422 20442 20446
subst 20425 20423 20422 20447 20445
+ 15790 1
+ 15142 5
= 20450 1
+ 15142 1
= 20452 20438
spec 17022 112 17023
spec 20453 1 20454
subst 20451 20430 20422 20436 20455
= 20414 13
refl 250
law 20458
subst 20457 249 15790 16010 20459
subst 20415 20449 20422 20456 20460
subst 20415 20422 20423 20448 20461
subst 20421 193 5 18387 20462
subst 20415 135 17 20420 20463
mp 16613 20413 20464
intro 20465
mp 20412 1572 20466
intro 20467
gen 20468
mp 196 20408 20469
intro 20470
dne 20471
mp 16616 1572 20472
intro 20473
= 112 113
= 1 15996
refl 17594
law 20477
subst 20476 17594 17 18007 20478
subst 20475 0 1 19155 20479
subst 6540 25 5 1572 20480
mp 37 1572 20481
intro 20482
dne 20483
mp 16616 1572 20484
intro 20485
mp 192 20474 20486
intro 20487
dne 20488
mp 16616 1572 20489
intro 20490
gen 20491
mp 107 1572 20492
intro 20493
dne 20494
intro 20495
intro 20496
gen 20497
gen 20498
mp 211 20407 20499
intro 20500
imp 186 89
= 8 168
imp 20503 89
all 20504
imp 20505 89
imp 20502 20506
all 20507
imp 206 20508
all 20509
imp 97 89
imp 20511 19484
all 20512
ind 206
mp 97 1572 16624
intro 20515
dne 20516
intro 20517
gen 20518
mp 20513 20514 20519
= 25 249
imp 20521 89
all 20522
imp 20523 89
spec 175 1 1572
spec 174 17 20525
imp 19545 510
spec 20527 1 1572
imp 764 11495
spec 175 17 1572
spec 20529 1 20530
mp 121 20531 1572
subst 8460 193 5 18387 20532
mp 16616 1572 20533
intro 20534
mp 420 20528 20535
mp 412 20526 20536
subst 19541 193 5 18387 20537
mp 20524 1572 20538
intro 20539
gen 20540
mp 196 20408 20541
intro 20542
dne 20543
mp 20506 1572 20544
intro 20545
spec 97 6 1572
subst 19467 0 1 19155 20547
mp 20506 1572 20548
intro 20549
mp 192 20546 20550
intro 20551
dne 20552
intro 20553
gen 20554
intro 20555
gen 20556
mp 20510 20520 20557
mp 207 20501 20558
intro 20559
= 193 0
imp 20561 89
= 6 193
imp 20563 89
all 20564
imp 20565 89
imp 20562 20566
imp 198 20567
all 20568
= 0 0
imp 20570 89
= 0 193
imp 20572 89
all 20573
imp 20574 89
imp 20571 20575
ind 198
refl 0
law 20578
mp 20570 1572 20579
intro 20580
dne 20581
intro 20582
mp 20576 20577 20583
= 193 193
spec 20564 1 1572
refl 193
law 20587
mp 20585 20586 20588
intro 20589
intro 20590
intro 20591
gen 20592
mp 20569 20584 20593
mp 199 20560 20594
intro 20595
mp 186 20393 1572
spec 110 1 1572
spec 109 5 20598
subst 4513 5 1 1572 5015
mp 5020 20599 20600
mp 204 20597 20601
mp 12944 12945 20602
intro 20603
intro 20604
gen 20605
gen 20606
mp 190 20596 20607
intro 20608
nz 1
law 20610
+ 5 193
= 20612 17592
+ 1 6
= 20614 17624
= 6 0
imp 20615 20616
+ 1 168
= 20618 13
= 168 5
imp 20619 20620
all 20621
spec 46 193 1572
spec 20622 0 20623
spec 20617 5 20624
+ 17 6
= 20626 1
= 1 17594
refl 17592
law 20629
subst 20628 17592 5 17598 20630
subst 17570 5 17592 20631 1572
+ 17 15159
= 20633 1
+ 17 233
= 20635 17580
spec 15248 51 15249
spec 20636 1 20637
subst 20634 16472 17567 17578 20638
= 20626 25
refl 20612
law 20641
subst 20640 193 233 17638 20642
subst 20627 16471 17567 20639 20643
subst 20627 17567 7 17613 20644
subst 20627 7 17592 20632 20645
mp 20613 20625 20646
mp 20561 20611 20647
mp 89 1572 20648
intro 20649
gen 20650
mp 179 1572 20651
intro 20652
dne 20653
intro 20654
gen 20655
mp 182 20609 20656
intro 20657
spec 19823 1 1572
+ 249 5
= 20660 193
= 1 135
refl 25
law 20663
subst 20662 25 5 1572 20664
subst 4513 5 25 20665 5015
= 20660 1
+ 51 42
s 25
s 135
= 1 20670
= 20670 1
+ 42 51
+ 5 112
+ 20674 51
= 20675 1
+ 1 17571
spec 16473 17 16475
+ 1 17589
+ 5 15992
= 20680 8
refl 20679
law 20682
subst 20681 17589 17571 18002 20683
+ 20674 1
= 20685 15246
spec 22 17 14943
spec 20686 51 20687
subst 20676 20679 20677 20684 20688
subst 20676 20677 20668 20678 20689
s 42
= 1 20675
+ 42 0
s 20693
+ 20674 0
s 20695
= 20696 193
add0 42
law 20698
refl 20694
law 20700
subst 20697 20693 42 20699 20701
addS 42 0
law 20703
subst 20676 20694 20691 20702 20704
refl 20673
law 20706
subst 20692 20673 20691 20705 20707
= 20670 193
spec 12708 1 12709
refl 20669
law 20711
subst 20709 25 42 20710 20712
subst 20672 20691 20673 20708 20713
subst 20672 20673 20668 20690 20714
subst 20671 20669 20668 20715 20712
+ 15790 5
= 20717 1
+ 51 135
= 20719 233
refl 17580
law 20721
subst 20720 25 42 20710 20722
= 20449 20430
spec 17022 17 17023
spec 20724 1 20725
subst 20718 17580 20668 20723 20726
= 20660 13
refl 169
law 20729
subst 20728 168 17571 18017 20730
subst 20667 17579 20668 20727 20731
subst 20667 20668 20669 20716 20732
subst 20661 25 5 20666 20733
mp 170 20659 20734
intro 20735
mp 19825 1572 20736
intro 20737
gen 20738
mp 107 1572 20739
intro 20740
dne 20741
intro 20742
gen 20743
gen 20744
mp 176 20658 20745
intro 20746
spec 130 1 1572
+ 113 5
= 20749 18
= 15713 113
= 12506 112
imp 20751 20752
= 12362 8
= 12361 5
imp 20754 20755
all 20756
spec 40 113 1572
spec 20757 17 20758
spec 20753 5 20759
+ 12506 17
= 20761 1
+ 1 20674
+ 133 5
= 1 20764
= 20764 1
+ 17 127
+ 20767 5
= 20768 1
+ 5 12707
spec 32 112 15264
+ 17 12506
= 20772 25
refl 15246
law 20774
subst 20773 113 12707 20433 20775
+ 20767 1
+ 17 128
= 20777 20778
spec 14900 112 14901
spec 20779 1 20780
subst 20769 15246 20770 20776 20781
subst 20769 20770 20763 20771 20782
= 20764 13
spec 5341 5 5342
refl 159
law 20786
subst 20784 135 20674 20785 20787
subst 20766 20685 20763 20783 20788
subst 20765 159 20763 20789 20787
+ 12707 5
+ 5 127
+ 20792 17
= 20793 1
+ 1 135
+ 5 133
= 20796 8
refl 20795
law 20798
subst 20797 135 20674 20785 20799
+ 20792 1
= 20801 15414
spec 22 112 14943
spec 20802 5 20803
subst 20794 20795 20763 20800 20804
= 20761 42
refl 20749
law 20807
subst 20806 113 12707 20433 20808
subst 20762 20791 20763 20805 20809
subst 20762 20763 159 20790 20810
subst 20762 159 18 1572 20811
mp 20750 20760 20812
mp 114 20748 20813
intro 20814
mp 132 1572 20815
intro 20816
gen 20817
mp 162 1572 20818
intro 20819
dne 20820
intro 20821
gen 20822
gen 20823
gen 20824
mp 167 20747 20825
intro 20826
+ 1553 1
= 20828 146
imp 20829 89
all 20830
imp 20831 89
+ 3586 1
= 20833 1553
imp 20834 89
all 20835
imp 20836 89
+ 15621 5206
+ 1553 20838
= 20839 146
spec 20835 20838 1572
+ 15646 64
+ 3586 20842
= 20843 5728
= 1 14787
refl 618
law 20846
subst 20845 618 127 1572 20847
subst 5765 127 618 20848 5767
* 14787 5
+ 15646 20850
+ 3586 20851
* 14787 1
= 20852 20853
= 1 12506
refl 113
law 20856
subst 20855 113 17 1572 20857
subst 2088 17 113 20858 2096
= 20852 1
+ 15621 15761
+ 14825 20861
+ 64 20862
* 618 113
* 14787 12506
= 1 20865
= 20865 1
+ 5 278
* 20868 12707
+ 17 255
* 20870 20792
= 20871 1
+ 64 15621
+ 14825 15761
+ 20873 20874
+ 15645 15646
* 127 255
+ 1328 20877
+ 20876 20878
= 20879 1
+ 15621 20874
+ 64 20881
+ 15646 20878
+ 15645 20883
= 20884 15664
+ 15646 14870
+ 1328 17007
= 20886 20887
spec 18061 14825 18062
spec 20888 15761 20889
refl 20882
law 20891
subst 20885 20881 20862 20890 20892
+ 20876 1
+ 15645 17007
= 20894 20895
spec 15781 15621 15782
spec 20896 20874 20897
subst 20880 20882 20863 20893 20898
* 5 12707
* 278 12707
+ 20900 20901
* 17 20792
* 255 20792
+ 20903 20904
= 20905 1
+ 20873 20901
+ 20876 20904
= 20908 20894
= 20904 1
+ 1329 1553
+ 15473 3586
= 20912 1
+ 14825 1553
+ 1328 3586
= 20915 14870
spec 15479 112 15480
refl 20914
law 20918
subst 20916 1553 15761 20917 20919
+ 1 3586
= 20912 20921
refl 20911
law 20923
subst 20922 1329 14825 15481 20924
subst 20913 20914 20874 20920 20925
* 255 8
+ 15473 1887
= 20927 20928
* 262 8
+ 19955 6562
= 20930 20931
all 20932
spec 74 278 1572
spec 20933 1 20934
spec 20929 112 20935
subst 20910 20911 20874 20926 20936
refl 20907
law 20938
subst 20909 20901 20874 20937 20939
+ 1 20904
= 20905 20941
= 20903 1
+ 59 15621
+ 69 15646
= 20945 17881
refl 20944
law 20947
subst 20946 59 64 17067 20948
spec 15011 1 15012
spec 72 112 20950
subst 20943 20944 20873 20949 20951
refl 20902
law 20953
subst 20942 20900 20873 20952 20954
subst 20906 20907 20875 20940 20955
* 20870 1
+ 70 1887
= 20957 20958
* 135 1
+ 386 59
= 20960 20961
all 20962
spec 80 5 1572
spec 20963 278 20964
spec 20959 12707 20965
subst 20872 20902 20875 20956 20966
subst 20872 20875 20863 20899 20967
* 20868 113
* 20870 12506
= 20970 20957
refl 20969
law 20972
subst 20971 113 12707 20433 20973
* 1 12506
= 20865 20975
spec 15104 5 15105
refl 20864
law 20978
subst 20976 618 20868 20977 20979
subst 20867 20969 20869 20974 20980
subst 20867 20869 20863 20968 20981
subst 20866 20864 20863 20982 20979
+ 14825 15621
+ 64 20984
+ 15761 20985
+ 1328 15646
+ 15645 20987
+ 20877 20988
= 20989 1
+ 15761 20984
+ 64 20991
+ 20877 20987
+ 15645 20993
= 20994 15664
= 20993 1
+ 15761 15621
+ 14825 20997
+ 20877 15646
+ 1328 20999
= 21000 14870
+ 20877 1
+ 1 20877
= 21002 21003
spec 15 15761 1572
spec 21004 15621 21005
refl 20998
law 21007
subst 21001 20997 20861 21006 21008
+ 20877 14870
+ 1328 21002
= 21010 21011
* 278 262
+ 21013 8
+ 21013 1
+ 5 21015
= 21014 21016
all 21017
spec 34 15761 1572
spec 21018 14825 21019
spec 21012 15621 21020
subst 20996 20998 20862 21009 21021
refl 20992
law 21023
subst 20995 20991 20862 21022 21024
+ 20877 15664
+ 15645 21002
= 21026 21027
spec 21018 64 21019
spec 21028 20984 21029
subst 20990 20992 20863 21025 21030
* 618 1
+ 15621 21032
+ 15761 21033
+ 20877 20851
= 21035 21002
= 20851 1
+ 64 14825
+ 15621 21038
+ 15645 1328
+ 15646 21040
= 21041 1
+ 15621 14825
+ 64 21043
+ 15646 1328
+ 15645 21045
= 21046 15664
spec 17882 14825 17883
refl 21044
law 21049
subst 21047 21043 20984 21048 21050
+ 15646 15664
= 21052 20895
spec 18061 64 18062
spec 21053 14825 21054
subst 21042 21044 20985 21051 21055
= 20851 17007
= 20850 1
* 20868 1
* 20870 5
= 21060 1
+ 59 1329
+ 69 15473
= 21063 1
+ 64 1329
+ 15645 15473
= 21066 15664
refl 21065
law 21068
subst 21067 1329 14825 15481 21069
= 21063 15485
refl 21062
law 21072
subst 21071 59 64 17067 21073
subst 21064 21065 21038 21070 21074
spec 20959 1 20965
subst 21061 21062 21038 21075 21076
= 20850 64
refl 21032
law 21079
subst 21078 618 20868 20977 21080
subst 21058 21059 21038 21077 21081
refl 21033
law 21083
subst 21057 21032 21038 21082 21084
subst 21037 21039 20985 21056 21085
refl 21034
law 21087
subst 21036 21033 20985 21086 21088
+ 1 20851
= 20852 21090
+ 1553 21033
refl 21092
law 21093
subst 21091 1553 15761 20917 21094
subst 20860 21034 20986 21089 21095
subst 20860 20986 20863 21031 21096
subst 20860 20863 20864 20983 21097
subst 20854 113 17 20859 21098
subst 20844 618 127 20849 21099
mp 20840 20841 21100
intro 21101
mp 20837 1572 21102
intro 21103
gen 21104
mp 116 1572 21105
intro 21106
dne 21107
mp 20832 1572 21108
intro 21109
gen 21110
mp 131 1572 21111
intro 21112
dne 21113
intro 21114
intro 21115
gen 21116
gen 21117
gen 21118
gen 21119
mp 158 20827 21120
intro 21121
+ 278 112
+ 21123 1
= 21124 133
imp 21125 89
all 21126
imp 21127 89
+ 255 127
+ 21129 1
= 21130 21123
imp 21131 89
all 21132
imp 21133 89
+ 21123 8
= 21135 133
spec 21132 8 1572
+ 21129 18
= 21138 12707
+ 14787 1
= 21138 21140
= 21138 1
+ 112 278
+ 5 21143
+ 1 21144
+ 618 113
+ 14787 12506
= 1 21147
= 21147 1
+ 20868 12707
+ 20870 20792
= 21151 1
+ 1 21143
+ 5 21153
spec 32 21143 15264
+ 278 12707
+ 5 21156
+ 255 20792
+ 17 21158
= 21159 25
= 21158 1
+ 1 21123
+ 5 21129
= 21163 8
spec 15104 112 15105
refl 21162
law 21166
subst 21164 21123 21143 21165 21167
+ 255 8
+ 5 2110
= 21169 21170
+ 262 8
+ 5 4362
= 21172 21173
all 21174
spec 34 278 1572
spec 21175 1 21176
spec 21171 112 21177
subst 21161 21162 21153 21168 21178
refl 21157
law 21180
subst 21160 21156 21153 21179 21181
+ 20870 1
+ 17 2110
= 21183 21184
spec 14900 278 14901
spec 21185 12707 21186
subst 21152 21157 21154 21182 21187
subst 21152 21154 21145 21155 21188
+ 20868 113
+ 20870 12506
= 21191 21183
refl 21190
law 21193
subst 21192 113 12707 20433 21194
+ 1 12506
= 21147 21196
refl 21146
law 21198
subst 21197 618 20868 20977 21199
subst 21149 21190 21150 21195 21200
subst 21149 21150 21145 21189 21201
subst 21148 21146 21145 21202 21199
+ 21143 13
+ 127 255
+ 21205 14952
= 21206 1
+ 1 20868
+ 112 21208
+ 5 20870
+ 127 21210
= 21211 1
+ 112 20868
+ 1 21213
+ 127 20870
+ 5 21215
= 21216 8
+ 127 25
= 21218 20778
spec 15405 5 15406
spec 21219 278 21220
refl 21214
law 21222
subst 21217 21213 21144 21221 21223
spec 15415 20868 15416
subst 21212 21214 21145 21224 21225
+ 278 13
+ 112 21227
+ 255 14952
+ 127 21229
= 21230 128
= 21229 1
+ 1 618
+ 5 14787
= 21234 8
refl 21233
law 21236
subst 21235 618 20868 20977 21237
spec 21171 5 21177
subst 21232 21233 21208 21238 21239
refl 21228
law 21241
subst 21231 21227 21208 21240 21242
+ 21205 1
+ 127 2110
= 21244 21245
+ 618 1
= 21247 15402
all 21248
spec 23 112 1572
spec 21249 278 21250
spec 21246 13 21251
subst 21207 21228 21209 21243 21252
subst 21207 21209 21145 21226 21253
+ 21143 8
+ 21205 18
= 21256 21244
refl 21255
law 21258
subst 21257 8 13 15206 21259
+ 1 18
= 21138 21261
refl 21135
law 21263
subst 21262 21123 21143 21165 21264
subst 21142 21255 21204 21260 21265
subst 21142 21204 21145 21254 21266
subst 21142 21145 21146 21203 21267
subst 21141 113 17 20859 21268
subst 21139 618 127 20849 21269
mp 21136 21137 21270
intro 21271
mp 21134 1572 21272
intro 21273
gen 21274
mp 116 1572 21275
intro 21276
dne 21277
mp 21128 1572 21278
intro 21279
gen 21280
mp 131 1572 21281
intro 21282
dne 21283
intro 21284
intro 21285
gen 21286
gen 21287
gen 21288
gen 21289
mp 145 21122 21290
intro 21291
= 15413 17
spec 19738 8 1572
+ 278 18
= 21295 1
= 21295 13
= 1 12361
subst 21298 12506 112 1572 12513
subst 1891 112 12506 21299 2082
+ 1 20792
+ 12361 5
= 1 21302
= 21302 1
+ 12704 5
= 21305 1
+ 5 5340
spec 32 127 15264
+ 17 618
= 21309 25
spec 15172 1 15173
refl 15414
law 21312
subst 21310 128 5340 21311 21313
+ 12704 1
+ 17 12426
= 21315 21316
spec 14900 127 14901
spec 21317 1 21318
subst 21306 15414 21307 21314 21319
subst 21306 21307 21301 21308 21320
= 21302 13
spec 15172 5 15173
refl 15713
law 21324
subst 21322 12506 20792 21323 21325
subst 21304 20801 21301 21321 21326
subst 21303 15713 21301 21327 21325
+ 127 13
+ 278 14952
= 21330 1
+ 5 12361
= 21332 8
refl 21196
law 21334
subst 21333 12506 20792 21323 21335
all 21171
spec 34 127 1572
spec 21337 1 21338
spec 15404 5 21339
subst 21331 21196 21301 21336 21340
= 21295 12426
refl 15413
law 21343
subst 21342 8 13 15206 21344
subst 21296 21329 21301 21341 21345
subst 21296 21301 15713 21328 21346
subst 21297 12506 112 21300 21347
subst 21296 113 17 20859 21348
mp 21293 21294 21349
intro 21350
mp 19740 1572 21351
intro 21352
gen 21353
mp 116 1572 21354
intro 21355
dne 21356
mp 14477 1572 21357
intro 21358
gen 21359
mp 116 1572 21360
intro 21361
dne 21362
intro 21363
intro 21364
gen 21365
gen 21366
gen 21367
mp 126 21292 21368
intro 21369
= 17592 1
spec 106 0 1572
= 17594 1
subst 21373 5 1 1572 17598
mp 21371 21372 21374
intro 21375
intro 21376
gen 21377
gen 21378
mp 111 21370 21379
intro 21380
= 17619 193
spec 100 51 1572
= 1 6
subst 21384 193 233 17638 20588
subst 17623 233 193 21385 17621
mp 21382 21383 21386
intro 21387
gen 21388
mp 103 21381 21389
intro 21390
spec 95 1 1572
spec 3 1 1572
mp 3 21392 21393
intro 21394
gen 21395
mp 98 21391 21396
intro 21397
= 17624 1
spec 90 0 1572
mp 21399 21400 17628
intro 21401
gen 21402
mp 93 21398 21403
intro 21404
* 69 193
* 5 193
* 17 21407
= 21406 21408
imp 84 21409
all 21410
* 59 0
* 5 2117
= 21412 21413
ind 84
* 69 0
= 21416 1
* 5 0
* 17 0
= 21419 70
= 1 21418
mul0 1
law 21422
refl 2117
law 21424
subst 21421 2117 0 21423 21425
refl 21418
law 21427
subst 21420 0 2117 21426 21428
= 1 21419
mul0 5
law 21431
subst 21430 21418 0 21432 21428
subst 19149 21418 21413 21429 21433
mul0 59
law 21435
subst 21417 0 21413 21434 21436
mp 21414 21415 21437
* 495 6
= 21439 1
+ 82 69
* 495 5
+ 21442 495
= 21443 1
+ 83 69
+ 18309 495
= 21446 1
+ 59 5
* 17 21448
+ 69 17
* 112 21450
= 21451 386
* 17 6
= 1 21453
mulS 5 1
law 21455
refl 21407
law 21457
subst 21454 21407 21448 21456 21458
refl 21449
law 21460
subst 21452 21448 21407 21459 21461
= 1 21451
+ 69 1
* 112 21464
+ 18309 386
= 21465 21466
spec 15848 59 15849
spec 21467 5 21468
subst 21463 21449 21445 21469 21461
subst 21447 21449 21408 21462 21470
= 21443 17372
refl 21441
law 21473
subst 21472 82 83 1572 21474
subst 21444 21445 21408 21471 21475
mulS 69 1
law 21477
subst 21440 21441 21408 21476 21478
intro 21479
gen 21480
mp 21411 21438 21481
gen 21482
gen 21483
mp 87 21405 21484
intro 21485
+ 112 17
* 21487 5
= 21488 1
* 1 18
* 5 21487
= 21491 1
+ 16975 64
+ 15621 15645
= 21494 1
+ 70 64
+ 148 15645
+ 148 1
= 21497 21498
spec 66 1 1572
spec 65 5 21500
refl 21496
law 21502
subst 21499 64 59 21501 21503
+ 1 15645
= 21494 21505
spec 65 17 21500
refl 21493
law 21508
subst 21506 16975 70 21507 21509
subst 21495 21496 77 21504 21510
* 5 113
+ 15621 59
= 21512 21513
spec 73 17 15048
spec 21514 5 21515
subst 21492 21493 77 21511 21516
* 21487 1
* 1 21487
= 21518 21519
spec 66 18 1572
spec 21520 1 21521
subst 21489 21490 77 21517 21522
gen 21523
gen 21524
gen 21525
mp 81 21486 21526
intro 21527
* 17 20612
* 17 193
+ 69 21530
= 21529 21531
imp 72 21532
all 21533
* 5 17624
+ 59 21418
= 21535 21536
ind 72
* 17 17592
= 21539 1
= 69 1
+ 59 0
+ 69 0
= 21543 21464
refl 21542
law 21545
subst 21544 0 21418 21433 21546
= 1 21543
add0 59
law 21549
subst 21548 21542 59 21550 21546
subst 21541 21542 21536 21547 21551
= 21539 70
refl 21535
law 21554
subst 21553 17624 1 17628 21555
subst 21540 59 21536 21552 21556
mp 21537 21538 21557
* 112 20626
= 21559 1
* 17 9
s 18
* 112 21562
= 21563 1
+ 68 17
* 112 18
+ 21566 112
= 21567 1
+ 71 17
+ 495 148
+ 21570 112
= 21571 1
+ 70 17
+ 69 21573
+ 148 112
+ 495 21575
+ 495 1
= 21576 21577
* 112 6
= 1 21579
mulS 17 1
law 21581
refl 21530
law 21583
subst 21580 21530 21573 21582 21584
refl 21574
law 21586
subst 21578 21573 21530 21585 21587
+ 21570 1
+ 495 21498
= 21589 21590
+ 1874 5
+ 21592 1
+ 1874 8
= 21593 21594
all 21595
spec 23 69 1572
spec 21596 70 21597
spec 21591 17 21598
subst 21572 21574 21531 21588 21599
= 21567 12707
refl 21565
law 21602
subst 21601 68 71 1572 21603
subst 21568 21569 21531 21600 21604
mulS 17 8
law 21606
subst 21564 21565 21531 21605 21607
= 21559 386
addS 5 1
law 21610
refl 21529
law 21612
subst 21609 20612 9 21611 21613
subst 21560 21561 21531 21608 21614
intro 21615
gen 21616
mp 21534 21558 21617
gen 21618
gen 21619
mp 75 21528 21620
intro 21621
= 21407 19175
imp 65 21623
all 21624
= 2117 48
ind 65
= 21418 1
* 0 5
= 1 21629
spec 49 1 1572
refl 48
law 21632
subst 21630 48 0 21631 21633
subst 21628 0 48 21634 21423
mp 21626 21627 21635
= 21453 1
= 21450 1
+ 64 5
* 6 17
= 1 21640
spec 62 1 1572
spec 61 5 21642
refl 19175
law 21644
subst 21641 19175 21639 21643 21645
= 21450 42
refl 21448
law 21648
subst 21647 59 64 1572 21649
subst 21638 21639 19175 21646 21650
subst 21637 21448 19175 21651 21456
intro 21652
gen 21653
mp 21625 21636 21654
gen 21655
mp 67 21622 21656
intro 21657
* 6 193
+ 21407 193
= 21659 21660
imp 61 21661
all 21662
+ 2117 0
= 19291 21664
ind 61
= 19295 1
+ 21418 0
= 1 21668
add0 2117
law 21670
refl 21664
law 21672
subst 21669 21664 2117 21671 21673
subst 19149 2117 21664 21674 21426
subst 21667 0 21664 21675 19299
mp 21665 21666 21676
* 168 6
= 21678 1
+ 17846 168
= 21680 1
+ 60 6
+ 69 5
+ 21683 168
= 21684 1
+ 60 5
s 21686
+ 21683 17
s 21688
= 21689 1
+ 21448 1
s 21691
+ 21450 5
s 21693
= 21694 1
+ 21448 193
+ 21450 6
= 21697 20614
refl 21696
law 21699
subst 21698 21448 21407 21459 21700
= 1 21697
addS 21448 1
law 21703
subst 21702 21696 21692 21704 21700
subst 21695 21696 21660 21701 21705
= 21689 193
+ 21683 1
+ 21464 5
= 21708 21709
+ 589 1
+ 21577 5
= 21711 21712
all 21713
spec 29 59 1572
spec 21714 1 21715
spec 21710 5 21716
refl 21687
law 21718
subst 21707 21686 21691 21717 21719
subst 21690 21692 21660 21706 21720
addS 60 5
law 21722
subst 21685 21687 21660 21721 21723
= 21680 20618
subst 21725 58 60 1572 19421
subst 21681 21682 21660 21724 21726
mulS 6 1
law 21728
subst 21679 19419 21660 21727 21729
intro 21730
gen 21731
mp 21663 21677 21732
gen 21733
mp 63 21658 21734
intro 21735
* 51 193
= 21737 193
imp 56 21738
all 21739
* 51 0
= 21741 0
ind 56
mul0 51
law 21744
mp 21742 21743 21745
* 51 6
= 21747 1
+ 55 51
+ 234 51
= 21750 1
+ 55 0
s 21752
+ 234 0
s 21754
= 21755 1
s 55
= 235 193
refl 21757
law 21759
subst 21758 55 1 1572 21760
= 21755 193
add0 55
law 21763
refl 21753
law 21765
subst 21762 21752 55 21764 21766
subst 21756 21757 193 21761 21767
addS 55 0
law 21769
subst 21751 21753 193 21768 21770
mulS 51 1
law 21772
subst 21748 21749 193 21771 21773
intro 21774
gen 21775
mp 21740 21746 21776
mp 57 21736 21777
intro 21778
= 14994 1
+ 2117 1
+ 21418 5
= 21782 1
= 21782 13
refl 21781
law 21785
subst 21784 2117 0 21423 21786
subst 21783 2 1 21393 21787
mulS 1 0
law 21789
subst 21780 21781 1 21788 21790
gen 21791
mp 54 21779 21792
intro 21793
* 0 193
= 21795 0
imp 49 21796
all 21797
* 0 0
= 21799 0
ind 49
mul0 0
law 21802
mp 21800 21801 21803
* 0 6
= 21805 1
+ 48 0
+ 21629 0
= 21808 1
add0 48
law 21810
subst 21809 48 0 1572 21811
mulS 0 1
law 21813
subst 21806 21807 0 21812 21814
intro 21815
gen 21816
mp 21798 21804 21817
mp 50 21794 21818
intro 21819
= 113 25
imp 21821 13767
= 128 8
imp 21823 2616
all 21824
spec 40 17 1572
spec 21825 5 21826
spec 21822 1 21827
= 135 1
= 20674 1
spec 14 5 17620
subst 21830 13 8 21831 1572
subst 21829 42 8 21832 20710
mp 36 21828 21833
intro 21834
gen 21835
gen 21836
gen 21837
mp 47 21820 21838
intro 21839
+ 17 193
= 21841 20612
imp 21842 37
imp 38 21843
all 21844
= 17592 17624
imp 21846 104
ind 38
subst 21373 17624 1 17628 1572
subst 1405 17592 1 21849 20631
intro 21850
mp 21847 21848 21851
= 20669 9
inj 25 8
law 21854
+ 112 6
= 21856 1
subst 21857 20612 9 21611 1572
= 1 21856
addS 17 1
law 21860
refl 21841
law 21862
subst 21859 21841 20669 21861 21863
subst 20672 21841 9 21858 21864
mp 21853 21855 21865
mp 36 1572 21866
intro 21867
intro 21868
gen 21869
mp 21845 21852 21870
gen 21871
gen 21872
mp 41 21840 21873
intro 21874
+ 112 18
= 21876 1
+ 21487 5
= 21878 1
+ 14952 1
+ 17 112
+ 21881 1
= 21882 15691
spec 14900 17 14901
spec 21883 1 21884
= 21878 13
spec 12708 5 12709
refl 19
law 21888
subst 21886 18 14952 21887 21889
subst 21879 21880 31 21885 21890
= 1 21878
+ 21487 1
= 21893 15690
spec 15715 5 15716
spec 21894 1 21895
subst 21892 19 20 21896 21889
subst 21877 19 31 21891 21897
gen 21898
gen 21899
gen 21900
mp 35 21875 21901
intro 21902
+ 17 13
+ 135 17
= 1 21905
spec 15715 1 15716
spec 14899 5 21907
refl 26
law 21909
subst 21906 26 21904 21908 21910
= 21876 113
refl 20
law 21913
subst 21912 8 13 15206 21914
subst 21877 21904 26 21911 21915
subst 21879 20 26 21916 21896
gen 21917
gen 21918
gen 21919
mp 30 21903 21920
intro 21921
+ 18 193
+ 17 20612
= 21923 21924
imp 21 21925
all 21926
+ 8 0
+ 5 17624
= 21928 21929
ind 21
+ 18 0
= 21932 1
= 18 25
= 1 17592
refl 17624
law 21936
subst 21935 17624 1 17628 21937
refl 8
law 21939
subst 21934 1 17624 21938 21940
add0 8
law 21942
subst 21933 8 21929 21941 21943
mp 21930 21931 21944
+ 21487 6
= 21946 1
s 19
s 21878
= 21949 1
s 20
s 21876
= 21952 1
+ 17 9
+ 112 21562
= 21955 113
= 1 20626
subst 21957 20612 9 21611 20642
refl 21954
law 21959
subst 21956 9 20612 21958 21960
= 1 21955
addS 17 8
law 21963
subst 21962 21954 21951 21964 21960
subst 21953 21954 21924 21961 21965
= 21949 193
refl 21948
law 21968
subst 21967 19 20 1572 21969
subst 21950 21951 21924 21966 21970
addS 18 1
law 21972
subst 21947 21948 21924 21971 21973
intro 21974
gen 21975
mp 21927 21945 21976
gen 21977
gen 21978
mp 24 21922 21979
intro 21980
= 20612 17562
imp 14 21982
all 21983
= 17624 2
ind 14
+ 0 5
= 1 21987
refl 2
law 21989
subst 21988 2 1 21393 21990
subst 21371 1 2 21991 17628
mp 21985 21986 21992
= 21562 1
s 13
= 1 17565
spec 11 1 1572
spec 10 5 21997
subst 21996 17562 21995 21998 17640
= 21562 193
refl 9
law 22001
subst 22000 8 13 1572 22002
subst 21994 21995 17562 21999 22003
subst 20627 9 17562 22004 21611
intro 22005
gen 22006
mp 21984 21993 22007
gen 22008
mp 16 21981 22009
intro 22010
+ 6 193
s 20612
= 22012 22013
imp 10 22014
all 22015
+ 193 0
= 22017 17625
ind 10
+ 6 0
= 22020 1
subst 20563 1 17624 21938 20588
add0 193
law 22023
subst 22021 193 17625 22022 22024
mp 22018 22019 22025
+ 168 6
= 22027 1
s 7
s 17568
= 22030 1
s 9
s 21562
= 22033 193
refl 22032
law 22035
subst 22034 9 20612 21958 22036
= 22030 193
refl 22029
law 22039
subst 22038 7 9 1572 22040
subst 22031 22032 22013 22037 22041
addS 6 1
law 22043
subst 22028 22029 22013 22042 22044
intro 22045
gen 22046
mp 22016 22026 22047
gen 22048
mp 12 22011 22049
intro 22050
+ 0 193
= 22052 193
imp 3 22053
all 22054
= 20328 0
ind 3
mp 22056 22057 20330
+ 0 6
= 22059 1
s 2
s 21987
= 22062 193
refl 22061
law 22064
subst 22063 2 1 1572 22065
addS 0 1
law 22067
subst 22060 22061 193 22066 22068
intro 22069
gen 22070
mp 22055 22058 22071
mp 4 22051 22072"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n5) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((((Nat.succ ((n15 * n0) + (n1 * n16))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + ((n15 * n0) + (n1 * n16)))) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + (n16 * n0))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + (n16 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n14 : Nat, ((((Nat.succ n6) + n14) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n5) * n11))) + n6)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ n5) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n5) * n13))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (n2 + n5)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((((Nat.succ ((n15 * n0) + (n1 * n16))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + ((n15 * n0) + (n1 * n16)))) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + (n16 * n0))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + (n16 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ (n2 + n5)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (n2 + n5)) * n11))) + n8)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (n2 + n5)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (n2 + n5)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 = ((n3 * n6) + ((n1 * n4) * n7))) → ((n9 = ((n3 * n7) + (n4 * n6))) → False)) → False)))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))))))) → (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n5)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)))) → (((∃ n17 : Nat, (((Nat.succ ((n15 * n0) + (n1 * n16))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + ((n15 * n0) + (n1 * n16)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + (n16 * n0))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + (n16 * n0))))))))))))) ∧ (((∃ n14 : Nat, (((Nat.succ n6) + n14) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n5) * n11))) + n6)))) ∧ ((∃ n14 : Nat, (((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ n5) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n5) * n13))) + n7)))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (n2 + n5))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)))) → (((∃ n17 : Nat, (((Nat.succ ((n15 * n0) + (n1 * n16))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + ((n15 * n0) + (n1 * n16)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + (n16 * n0))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + (n16 * n0))))))))))))) ∧ (((∃ n14 : Nat, (((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ (n2 + n5)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (n2 + n5)) * n11))) + n8)))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (n2 + n5)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (n2 + n5)) * n13))) + n9)))))))))))) → ((n8 = ((n3 * n6) + ((n1 * n4) * n7))) ∧ (n9 = ((n3 * n7) + (n4 * n6)))))))))))))))))) :=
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
