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
v n13
* 204 43
= 42 205
imp 206 9
all 207
imp 208 9
v n15
* 31 210
v n14
* 212 24
+ 211 213
s 214
+ 215 3
= 216 94
imp 217 9
all 218
imp 219 9
+ 99 214
= 57 221
imp 222 9
all 223
imp 224 9
imp 225 9
imp 220 226
imp 227 9
* 24 210
+ 31 229
s 230
+ 231 3
= 232 113
imp 233 9
all 234
imp 235 9
+ 118 230
= 75 237
imp 238 9
all 239
imp 240 9
imp 241 9
imp 236 242
imp 243 9
imp 244 9
imp 228 245
imp 246 9
imp 84 247
imp 66 248
imp 209 249
all 250
all 251
all 252
* 43 57
s 254
* 255 5
s 256
= 137 257
imp 258 9
all 259
imp 260 9
* 3 257
+ 262 50
= 13 263
imp 264 9
all 265
imp 266 9
imp 267 9
imp 261 268
imp 269 9
* 255 24
s 271
= 155 272
imp 273 9
all 274
imp 275 9
* 3 272
+ 277 75
= 31 278
imp 279 9
all 280
imp 281 9
imp 282 9
imp 276 283
imp 284 9
imp 285 9
imp 270 286
imp 287 9
imp 288 9
imp 253 289
imp 290 9
imp 291 9
imp 40 292
imp 293 9
imp 294 9
imp 22 295
imp 296 9
imp 297 9
all 298
imp 299 9
imp 300 9
all 301
imp 302 9
imp 303 9
all 304
imp 305 9
imp 306 9
all 307
imp 308 9
* 13 3
= 310 24
imp 311 9
all 312
imp 313 9
imp 309 314
all 315
all 316
all 317
imp 194 318
all 319
all 320
all 321
all 322
all 323
v n8
= 4 325
imp 326 9
all 327
imp 328 9
* 57 57
+ 50 1
= 330 331
= 42 204
imp 333 9
all 334
imp 335 9
imp 336 249
all 337
all 338
all 339
s 325
+ 341 3
s 43
* 343 5
s 344
= 342 345
imp 346 9
all 347
imp 348 9
* 3 345
+ 350 325
= 13 351
imp 352 9
all 353
imp 354 9
imp 355 9
imp 349 356
imp 357 9
+ 138 3
* 343 24
s 360
= 359 361
imp 362 9
all 363
imp 364 9
* 3 361
+ 366 57
= 31 367
imp 368 9
all 369
imp 370 9
imp 371 9
imp 365 372
imp 373 9
imp 374 9
imp 358 375
imp 376 9
imp 377 9
imp 340 378
imp 379 9
imp 380 9
imp 40 381
imp 382 9
imp 383 9
imp 22 384
imp 385 9
imp 386 9
all 387
imp 388 9
imp 389 9
all 390
imp 391 9
imp 392 9
all 393
imp 394 9
imp 395 9
all 396
imp 397 9
= 42 85
imp 399 9
all 400
imp 401 9
imp 402 249
all 403
all 404
all 405
v n9
s 407
* 408 5
s 409
= 137 410
imp 411 9
all 412
imp 413 9
* 3 410
+ 415 50
= 13 416
imp 417 9
all 418
imp 419 9
imp 420 9
imp 414 421
imp 422 9
* 408 24
s 424
= 155 425
imp 426 9
all 427
imp 428 9
* 3 425
+ 430 75
= 31 431
imp 432 9
all 433
imp 434 9
imp 435 9
imp 429 436
imp 437 9
imp 438 9
imp 423 439
imp 440 9
imp 441 9
imp 406 442
imp 443 9
imp 444 9
imp 40 445
imp 446 9
imp 447 9
imp 22 448
imp 449 9
imp 450 9
all 451
imp 452 9
imp 453 9
all 454
imp 455 9
imp 456 9
all 457
imp 458 9
imp 459 9
all 460
imp 461 9
* 5 3
= 463 24
imp 464 9
all 465
imp 466 9
* 50 3
= 468 75
imp 469 9
all 470
imp 471 9
imp 467 472
imp 472 467
imp 474 9
imp 473 475
imp 476 9
imp 462 477
imp 398 478
imp 332 479
imp 329 480
all 481
all 482
all 483
all 484
all 485
all 486
all 487
all 488
imp 489 9
imp 324 490
imp 491 9
imp 492 9
imp 203 493
imp 494 9"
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
* 51 127
s 248
= 247 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 142 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
+ 51 1
* 51 5
s 264
= 263 265
imp 266 89
all 267
imp 268 89
* 1 265
+ 270 0
= 17 271
imp 272 89
all 273
imp 274 89
imp 275 89
imp 269 276
imp 277 89
s 127
+ 279 1
= 280 0
imp 281 89
all 282
imp 283 89
v n6
* 279 285
s 286
= 184 287
imp 288 89
all 289
imp 290 89
v n7
* 1 287
+ 293 17
= 292 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 291 299
imp 300 89
* 279 142
s 302
= 7 303
imp 304 89
all 305
imp 306 89
v n5
* 1 303
+ 309 5
= 308 310
imp 311 89
all 312
imp 313 89
imp 314 89
imp 307 315
imp 316 89
v n9
* 17 318
v n8
* 320 5
+ 319 321
s 322
+ 323 1
s 279
* 325 285
s 326
= 324 327
imp 328 89
all 329
imp 330 89
* 1 327
+ 332 322
= 292 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 331 338
imp 339 89
* 5 318
+ 17 341
s 342
+ 343 1
* 325 142
s 345
= 344 346
imp 347 89
all 348
imp 349 89
* 1 346
+ 351 342
= 308 352
imp 353 89
all 354
imp 355 89
imp 356 89
imp 350 357
imp 358 89
imp 359 89
imp 340 360
imp 361 89
imp 317 362
imp 301 363
imp 284 364
all 365
all 366
all 367
imp 278 89
imp 262 369
imp 370 89
imp 371 89
imp 368 372
imp 373 89
imp 374 89
imp 278 375
imp 376 89
imp 377 89
imp 262 378
imp 379 89
imp 380 89
all 381
imp 382 89
imp 383 89
all 384
imp 385 89
imp 386 89
all 387
imp 388 89
imp 389 89
all 390
imp 391 89
all 392
all 393
= 263 6
imp 395 89
all 396
imp 397 89
all 398
= 263 17
imp 400 89
all 401
imp 402 89
= 263 5
imp 404 89
all 405
imp 406 89
= 263 69
imp 408 89
all 409
imp 410 89
imp 407 411
imp 403 412
all 413
all 414
* 127 1
= 416 17
imp 417 89
all 418
imp 419 89
= 416 69
imp 421 89
all 422
imp 423 89
imp 420 424
all 425
all 426
all 427
imp 188 123
all 429
all 430
= 25 69
imp 432 89
all 433
imp 434 89
imp 407 435
all 436
all 437
= 8 127
imp 439 89
all 440
imp 441 89
= 59 17
imp 443 89
all 444
imp 445 89
imp 442 446
imp 407 447
all 448
imp 136 89
imp 449 450
imp 451 89
imp 452 89
imp 407 453
imp 454 89
imp 455 89
all 456
imp 457 89
all 458
all 459
= 7 279
imp 461 89
all 462
imp 463 89
* 279 1
+ 465 5
= 466 17
imp 467 89
all 468
imp 469 89
imp 470 89
imp 464 471
imp 472 89
imp 473 89
all 474
imp 475 89
all 476
all 477
* 183 127
s 479
= 7 480
imp 481 89
all 482
imp 483 89
* 480 1
+ 485 5
= 486 142
imp 487 89
all 488
imp 489 89
imp 490 89
imp 484 491
imp 492 89
* 1 480
+ 494 5
= 142 495
imp 496 89
all 497
imp 498 89
imp 499 89
imp 484 500
imp 501 89
imp 493 502
all 503
all 504
all 505
all 506
imp 502 89
all 508
imp 509 89
all 510
all 511
all 512
imp 407 212
all 514
* 5 5
* 5 516
s 517
= 58 518
imp 519 89
all 520
imp 521 89
imp 407 522
all 523
* 127 17
* 525 59
* 163 70
= 526 527
all 528
all 529
all 530
all 531
= 263 142
imp 533 89
all 534
imp 535 89
= 8 142
imp 537 89
all 538
imp 539 89
= 59 308
imp 541 89
all 542
imp 543 89
imp 540 544
imp 407 545
all 546
= 25 127
imp 548 89
all 549
imp 550 89
= 7 17
imp 552 89
all 553
imp 554 89
* 183 308
s 556
* 557 5
* 279 308
s 559
* 560 1
s 561
= 558 562
imp 563 89
all 564
imp 565 89
imp 566 89
all 567
imp 568 89
imp 555 569
imp 551 570
imp 547 571
imp 536 572
all 573
all 574
all 575
all 576
s 70
* 5 578
+ 579 1
* 17 580
s 581
s 69
* 583 578
= 582 584
all 585
all 586
all 587
= 59 127
imp 589 89
all 590
imp 591 89
imp 219 592
imp 407 593
all 594
= 7 127
imp 596 89
all 597
imp 598 89
* 6 142
s 600
* 601 1
* 303 17
s 603
= 602 604
imp 605 89
all 606
imp 607 89
imp 599 608
all 609
imp 610 89
all 611
imp 612 89
imp 595 613
imp 403 614
all 615
all 616
s 465
+ 525 5
* 618 619
+ 17 620
* 1 619
+ 622 17
* 623 279
+ 624 5
= 621 625
all 626
all 627
all 628
all 629
= 184 303
imp 631 89
all 632
imp 633 89
+ 309 17
= 308 635
imp 636 89
all 637
imp 638 89
imp 639 89
imp 634 640
imp 641 89
* 303 1
= 643 5
imp 644 89
all 645
imp 646 89
+ 308 5
= 648 635
imp 649 89
all 650
imp 651 89
imp 652 89
imp 634 653
imp 654 89
imp 647 655
imp 642 656
all 657
all 658
all 659
all 660
all 661
= 263 127
imp 663 89
all 664
imp 665 89
= 59 142
imp 667 89
all 668
imp 669 89
imp 442 670
imp 407 671
all 672
= 5 635
imp 674 89
all 675
imp 676 89
imp 677 89
imp 634 678
imp 679 89
= 184 308
imp 681 89
all 682
imp 683 89
* 183 285
s 685
= 7 686
imp 687 89
all 688
imp 689 89
* 1 686
+ 691 5
= 292 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 690 697
imp 698 89
= 127 692
imp 700 89
all 701
imp 702 89
imp 703 89
imp 690 704
imp 705 89
imp 699 706
imp 684 707
all 708
all 709
imp 710 89
imp 680 711
imp 712 89
imp 713 89
all 714
imp 715 89
imp 442 716
imp 673 717
imp 666 718
all 719
all 720
all 721
all 722
imp 502 540
all 724
all 725
all 726
all 727
imp 215 555
all 729
all 730
s 142
+ 732 1
s 308
= 733 734
imp 735 89
all 736
imp 737 89
* 732 5
+ 739 127
= 740 308
* 732 1
+ 742 17
= 743 308
imp 744 219
imp 741 745
imp 738 746
all 747
all 748
all 749
all 750
all 751
all 752
= 184 279
imp 754 89
all 755
imp 756 89
+ 465 17
= 758 142
imp 759 89
all 760
imp 761 89
imp 762 89
imp 757 763
imp 764 89
= 466 142
imp 766 89
all 767
imp 768 89
imp 769 89
imp 464 770
imp 771 89
imp 772 119
imp 765 773
all 774
all 775
all 776
all 777
imp 502 493
all 779
all 780
all 781
all 782
imp 317 119
imp 642 784
all 785
all 786
all 787
all 788
all 789
= 143 5
imp 791 89
all 792
imp 793 89
* 183 142
s 795
= 7 796
imp 797 89
all 798
imp 799 89
* 1 796
+ 801 5
= 127 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 800 807
imp 808 89
imp 699 809
imp 684 810
all 811
all 812
imp 813 89
all 814
imp 815 89
imp 794 816
imp 449 817
imp 407 818
all 819
all 820
all 821
all 822
s 739
= 280 824
imp 825 89
all 826
imp 827 89
* 1 824
+ 829 127
= 17 830
imp 831 89
all 832
imp 833 89
imp 834 89
imp 828 835
imp 836 89
= 184 285
imp 838 89
all 839
imp 840 89
* 183 292
s 842
= 7 843
imp 844 89
all 845
imp 846 89
* 1 843
+ 848 5
= 320 849
imp 850 89
all 851
imp 852 89
imp 853 89
imp 847 854
imp 855 89
imp 856 502
imp 841 857
all 858
all 859
imp 860 89
imp 837 861
imp 862 89
imp 863 89
all 864
imp 865 89
imp 866 89
all 867
imp 868 89
all 869
all 870
all 871
all 872
* 183 320
s 874
= 7 875
imp 876 89
all 877
imp 878 89
* 1 875
+ 880 5
= 318 881
imp 882 89
all 883
imp 884 89
imp 885 89
imp 879 886
imp 887 89
imp 888 699
imp 684 889
all 890
all 891
= 184 127
imp 893 89
all 894
imp 895 89
= 308 802
imp 897 89
all 898
imp 899 89
imp 900 89
imp 800 901
imp 902 89
imp 903 699
imp 896 904
imp 892 905
all 906
all 907
all 908
all 909
all 910
all 911
all 912
v n10
= 280 914
imp 915 89
all 916
imp 917 89
v n12
* 17 919
v n11
* 921 5
+ 920 922
s 923
+ 924 1
= 925 327
imp 926 89
all 927
imp 928 89
+ 332 923
= 292 930
imp 931 89
all 932
imp 933 89
imp 934 89
imp 929 935
imp 936 89
* 5 919
+ 17 938
s 939
+ 940 1
= 941 346
imp 942 89
all 943
imp 944 89
+ 351 939
= 308 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 945 951
imp 952 89
imp 953 89
imp 937 954
imp 955 89
imp 317 956
imp 301 957
imp 918 958
all 959
all 960
all 961
s 285
+ 963 1
s 292
* 965 127
s 966
= 964 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 285
= 142 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
+ 734 1
* 965 5
s 982
= 981 983
imp 984 89
all 985
imp 986 89
* 1 983
+ 988 308
= 17 989
imp 990 89
all 991
imp 992 89
imp 993 89
imp 987 994
imp 995 89
imp 996 89
imp 980 997
imp 998 89
imp 999 89
imp 962 1000
imp 1001 89
imp 1002 89
imp 278 1003
imp 1004 89
imp 1005 89
imp 262 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
s 914
= 280 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 958
all 1026
all 1027
all 1028
* 285 318
* 320 308
+ 1030 1031
s 1032
+ 1033 1
s 965
* 1035 127
s 1036
= 1034 1037
imp 1038 89
all 1039
imp 1040 89
* 1 1037
+ 1042 1032
= 142 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1041 1048
imp 1049 89
* 308 318
+ 285 1051
s 1052
+ 1053 1
* 1035 5
s 1055
= 1054 1056
imp 1057 89
all 1058
imp 1059 89
* 1 1056
+ 1061 1052
= 17 1062
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
imp 1060 1067
imp 1068 89
imp 1069 89
imp 1050 1070
imp 1071 89
imp 1072 89
imp 1029 1073
imp 1074 89
imp 1075 89
imp 278 1076
imp 1077 89
imp 1078 89
imp 262 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1020 1093
all 1094
all 1095
all 1096
all 1097
all 1098
imp 1020 89
all 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
all 1105
all 1106
all 1107
* 17 921
* 914 5
+ 1109 1110
s 1111
+ 1112 1
= 1113 327
imp 1114 89
all 1115
imp 1116 89
+ 332 1111
= 292 1118
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 1117 1123
imp 1124 89
* 5 921
+ 17 1126
s 1127
+ 1128 1
= 1129 346
imp 1130 89
all 1131
imp 1132 89
+ 351 1127
= 308 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 1133 1139
imp 1140 89
imp 1141 89
imp 1125 1142
imp 1143 89
imp 317 1144
imp 301 1145
imp 284 1146
all 1147
all 1148
all 1149
= 964 249
imp 1151 89
all 1152
imp 1153 89
+ 254 285
= 142 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 1154 1160
imp 1161 89
= 981 265
imp 1163 89
all 1164
imp 1165 89
+ 270 308
= 17 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1166 1172
imp 1173 89
imp 1174 89
imp 1162 1175
imp 1176 89
imp 1177 89
imp 1150 1178
imp 1179 89
imp 1180 89
imp 278 1181
imp 1182 89
imp 1183 89
imp 262 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
= 5 51
imp 1199 207
imp 1200 89
imp 1198 1201
all 1202
all 1203
all 1204
all 1205
= 964 1037
imp 1207 89
all 1208
imp 1209 89
+ 1042 285
= 142 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 1210 1216
imp 1217 89
= 981 1056
imp 1219 89
all 1220
imp 1221 89
+ 1061 308
= 17 1223
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 1222 1228
imp 1229 89
imp 1230 89
imp 1218 1231
imp 1232 89
imp 1233 89
imp 1029 1234
imp 1235 89
imp 1236 89
imp 278 1237
imp 1238 89
imp 1239 89
imp 262 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
= 280 919
imp 1255 89
all 1256
imp 1257 89
v n14
* 17 1259
v n13
* 1261 5
+ 1260 1262
s 1263
+ 1264 1
= 1265 327
imp 1266 89
all 1267
imp 1268 89
+ 332 1263
= 292 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
imp 1269 1275
imp 1276 89
* 5 1259
+ 17 1278
s 1279
+ 1280 1
= 1281 346
imp 1282 89
all 1283
imp 1284 89
+ 351 1279
= 308 1286
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
imp 1285 1291
imp 1292 89
imp 1293 89
imp 1277 1294
imp 1295 89
imp 317 1296
imp 301 1297
imp 1258 1298
all 1299
all 1300
all 1301
s 318
* 1303 127
s 1304
= 964 1305
imp 1306 89
all 1307
imp 1308 89
* 1 1305
+ 1310 285
= 142 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1309 1316
imp 1317 89
* 1303 5
s 1319
= 981 1320
imp 1321 89
all 1322
imp 1323 89
* 1 1320
+ 1325 308
= 17 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1324 1331
imp 1332 89
imp 1333 89
imp 1318 1334
imp 1335 89
imp 1336 89
imp 1302 1337
imp 1338 89
imp 1339 89
imp 278 1340
imp 1341 89
imp 1342 89
imp 262 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
* 5 285
* 308 1
+ 1358 1359
= 127 1360
* 1 285
+ 5 1362
= 17 1363
imp 1364 89
imp 1361 1365
imp 1366 89
imp 1367 89
imp 1357 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1254 1376
all 1377
all 1378
all 1379
all 1380
all 1381
s 320
+ 1383 1
= 1384 1305
imp 1385 89
all 1386
imp 1387 89
+ 1310 320
= 142 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1388 1394
imp 1395 89
+ 965 1
= 1397 1320
imp 1398 89
all 1399
imp 1400 89
+ 1325 292
= 17 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 1409 89
imp 1396 1410
imp 1411 89
imp 1412 89
imp 1302 1413
imp 1414 89
imp 1415 89
imp 278 1416
imp 1417 89
imp 1418 89
imp 262 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
= 127 5
= 17 1
imp 1435 89
imp 1434 1436
imp 1437 89
imp 1357 1438
imp 1433 1439
all 1440
all 1441
all 1442
all 1443
all 1444
all 1445
all 1446
v n17
* 17 1448
v n16
* 1450 5
+ 1449 1451
s 1452
+ 1453 1
= 1454 327
imp 1455 89
all 1456
imp 1457 89
+ 332 1452
= 292 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1458 1464
imp 1465 89
* 5 1448
+ 17 1467
s 1468
+ 1469 1
= 1470 346
imp 1471 89
all 1472
imp 1473 89
+ 351 1468
= 308 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1474 1480
imp 1481 89
imp 1482 89
imp 1466 1483
imp 1484 89
imp 317 1485
imp 301 1486
imp 1258 1487
all 1488
all 1489
all 1490
imp 1491 1413
imp 1492 89
imp 1493 89
imp 278 1494
imp 1495 89
imp 1496 89
imp 262 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
v n15
+ 1512 919
= 280 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 1487
all 1518
all 1519
all 1520
+ 919 318
s 1522
* 1523 127
s 1524
= 964 1525
imp 1526 89
all 1527
imp 1528 89
* 1 1525
+ 1530 285
= 142 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1529 1536
imp 1537 89
* 1523 5
s 1539
= 981 1540
imp 1541 89
all 1542
imp 1543 89
* 1 1540
+ 1545 308
= 17 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1544 1551
imp 1552 89
imp 1553 89
imp 1538 1554
imp 1555 89
imp 1556 89
imp 1521 1557
imp 1558 89
imp 1559 89
imp 278 1560
imp 1561 89
imp 1562 89
imp 262 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
* 285 127
* 1031 17
+ 1578 1579
= 5 1580
* 285 17
* 308 127
+ 1582 1583
= 1 1584
imp 1585 89
imp 1581 1586
imp 1587 89
imp 1577 1588
imp 1511 1589
all 1590
all 1591
all 1592
all 1593
all 1594
imp 1020 1595
all 1596
all 1597
all 1598
all 1599
all 1600
= 416 5
imp 1602 89
all 1603
imp 1604 89
= 416 18
imp 1606 89
all 1607
imp 1608 89
imp 1605 1609
imp 420 1610
all 1611
all 1612
all 1613
* 1261 914
= 280 1615
imp 1616 89
all 1617
imp 1618 89
* 17 1512
* 1259 5
+ 1620 1621
s 1622
+ 1623 1
= 1624 327
imp 1625 89
all 1626
imp 1627 89
+ 332 1622
= 292 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1628 1634
imp 1635 89
* 5 1512
+ 17 1637
s 1638
+ 1639 1
= 1640 346
imp 1641 89
all 1642
imp 1643 89
+ 351 1638
= 308 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1644 1650
imp 1651 89
imp 1652 89
imp 1636 1653
imp 1654 89
imp 317 1655
imp 301 1656
imp 1619 1657
all 1658
all 1659
all 1660
* 914 292
s 1662
* 1663 127
s 1664
= 964 1665
imp 1666 89
all 1667
imp 1668 89
* 1 1665
+ 1670 285
= 142 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1669 1676
imp 1677 89
* 1663 5
s 1679
= 981 1680
imp 1681 89
all 1682
imp 1683 89
* 1 1680
+ 1685 308
= 17 1686
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
imp 1684 1691
imp 1692 89
imp 1693 89
imp 1678 1694
imp 1695 89
imp 1696 89
imp 1661 1697
imp 1698 89
imp 1699 89
imp 278 1700
imp 1701 89
imp 1702 89
imp 262 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
* 142 1
= 1718 5
imp 1719 89
all 1720
imp 1721 89
imp 1717 1722
all 1723
all 1724
all 1725
imp 1020 1726
all 1727
all 1728
all 1729
all 1730
all 1731
+ 69 1
= 1733 127
imp 1734 89
imp 599 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 407 1743
all 1744
all 1745
= 247 17
imp 1747 89
all 1748
imp 1749 89
imp 1020 403
all 1751
all 1752
all 1753
imp 1750 1754
all 1755
all 1756
= 247 308
imp 1758 89
all 1759
imp 1760 89
* 17 308
* 142 5
+ 1762 1763
= 184 1764
imp 1765 89
all 1766
imp 1767 89
* 5 308
+ 17 1769
= 7 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1768 1775
imp 1776 89
imp 1020 1777
imp 1761 1778
all 1779
all 1780
all 1781
all 1782
all 1783
= 981 285
imp 1785 89
all 1786
imp 1787 89
imp 1258 1657
all 1789
all 1790
all 1791
imp 1792 1413
imp 1793 89
imp 1794 89
imp 278 1795
imp 1796 89
imp 1797 89
imp 262 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
= 280 1261
imp 1813 89
all 1814
imp 1815 89
imp 1816 1657
all 1817
all 1818
all 1819
* 1021 127
s 1821
= 964 1822
imp 1823 89
all 1824
imp 1825 89
* 1 1822
+ 1827 285
= 142 1828
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 1826 1833
imp 1834 89
* 1021 5
s 1836
= 981 1837
imp 1838 89
all 1839
imp 1840 89
* 1 1837
+ 1842 308
= 17 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1841 1848
imp 1849 89
imp 1850 89
imp 1835 1851
imp 1852 89
imp 1853 89
imp 1820 1854
imp 1855 89
imp 1856 89
imp 278 1857
imp 1858 89
imp 1859 89
imp 262 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
= 733 17
imp 1875 89
all 1876
imp 1877 89
= 280 5
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 1878 1883
imp 1884 89
imp 1874 1885
imp 1812 1886
imp 1788 1887
all 1888
all 1889
all 1890
all 1891
all 1892
all 1893
imp 1750 1894
all 1895
all 1896
= 70 5
imp 1898 89
all 1899
imp 1900 89
imp 207 123
imp 1901 1902
all 1903
all 1904
imp 231 89
all 1906
imp 1907 89
imp 1908 206
all 1909
imp 446 446
imp 102 1911
all 1912
imp 1913 89
imp 92 1914
imp 1915 89
imp 1916 89
imp 102 1917
imp 1918 89
all 1919
= 17 0
= 1 127
imp 1921 1922
+ 416 5
= 1924 142
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 599 1929
imp 1930 89
imp 666 1931
imp 1932 89
imp 1923 1933
imp 1934 89
imp 1737 1935
all 1936
all 1937
all 1938
all 1939
= 5 0
= 1 17
imp 1941 1942
+ 70 5
= 1944 127
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 555 1949
imp 1950 89
imp 403 1951
imp 1952 89
imp 1943 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
all 1958
all 1959
imp 592 446
imp 670 1961
all 1962
imp 1963 89
imp 446 1964
imp 1965 89
imp 1966 89
imp 592 1967
imp 1968 89
imp 670 446
imp 592 1970
all 1971
imp 1972 89
imp 592 1973
imp 1974 89
imp 1975 89
imp 446 1976
imp 1977 89
imp 1969 1978
all 1979
all 1980
all 1981
imp 1609 1605
imp 420 1983
all 1984
all 1985
all 1986
imp 1609 420
imp 1605 1988
all 1989
all 1990
all 1991
+ 17 163
+ 0 416
= 1993 1994
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 1901
all 2002
all 2003
* 308 5
+ 142 2005
+ 127 1359
= 2006 2007
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
+ 127 2005
+ 17 1359
= 2015 2016
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
= 2006 2016
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2023 2030
imp 2014 2031
all 2032
all 2033
all 2034
all 2035
+ 127 1763
+ 17 1718
= 2037 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
+ 17 1763
+ 127 1718
= 2046 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2045 2054
all 2055
all 2056
all 2057
= 1718 127
imp 2059 89
all 2060
imp 2061 89
imp 2045 2023
imp 2062 2063
all 2064
all 2065
all 2066
all 2067
imp 1901 2001
all 2069
all 2070
imp 544 446
imp 670 2072
all 2073
imp 2074 89
imp 670 2075
imp 2076 89
imp 2077 89
imp 592 2078
imp 2079 89
imp 592 2072
all 2081
imp 2082 89
imp 670 2083
imp 2084 89
imp 2085 89
imp 446 2086
imp 2087 89
imp 2080 2088
imp 2014 2089
all 2090
all 2091
all 2092
all 2093
imp 1921 1941
= 7 142
imp 2096 89
all 2097
imp 2098 89
+ 525 1
= 2100 142
imp 2101 89
imp 2099 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 666 2107
imp 2108 89
imp 2095 2109
imp 2110 89
imp 1737 2111
all 2112
all 2113
all 2114
all 2115
imp 1941 206
imp 403 1740
imp 2118 89
imp 2117 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
all 2124
all 2125
= 280 308
imp 2127 89
all 2128
imp 2129 89
* 142 127
+ 2131 17
= 2132 308
imp 2133 89
imp 2130 2134
imp 2135 89
= 7 308
imp 2137 89
all 2138
imp 2139 89
+ 1763 1
= 2141 308
imp 2142 89
imp 2140 2143
imp 2144 89
imp 2145 1438
imp 2136 2146
all 2147
all 2148
all 2149
all 2150
all 2151
all 2152
imp 1935 1737
imp 2111 2154
imp 666 2155
all 2156
all 2157
all 2158
all 2159
imp 1935 1734
imp 2111 2161
all 2162
all 2163
all 2164
all 2165
+ 142 416
= 1993 2167
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 1955 2174
all 2175
all 2176
all 2177
= 127 0
= 5 17
imp 2179 2180
= 184 142
imp 2182 89
all 2183
imp 2184 89
+ 1718 17
= 2186 127
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 2185 2191
imp 2192 89
imp 536 2193
imp 2194 89
imp 2181 2195
imp 2196 89
imp 544 1970
all 2198
imp 2199 89
imp 592 2200
imp 2201 89
imp 2202 89
imp 670 2203
imp 2204 89
imp 2088 2205
imp 2197 2206
all 2207
all 2208
all 2209
all 2210
imp 1969 89
all 2212
imp 2213 89
imp 551 2214
all 2215
all 2216
all 2217
all 2214
all 2219
imp 1901 1605
imp 420 2221
all 2222
all 2223
all 2224
* 525 1
= 2226 163
imp 2227 89
all 2228
imp 2229 89
imp 1901 2230
all 2231
all 2232
all 2233
imp 1921 89
imp 2230 1901
imp 2235 2236
all 2237
all 2238
all 2239
= 416 308
imp 2241 89
all 2242
imp 2243 89
= 416 142
imp 2245 89
all 2246
imp 2247 89
= 59 285
imp 2249 89
all 2250
imp 2251 89
imp 544 670
imp 2252 2253
all 2254
imp 2255 89
imp 2248 2256
imp 2257 89
imp 2258 89
imp 2244 2259
imp 2260 89
= 59 1762
imp 2262 89
all 2263
imp 2264 89
* 17 142
= 59 2266
imp 2267 89
all 2268
imp 2269 89
* 17 127
= 59 2271
imp 2272 89
all 2273
imp 2274 89
imp 2270 2275
imp 2265 2276
imp 2261 2277
all 2278
all 2279
all 2280
all 2281
all 2282
imp 119 1901
all 2284
all 2285
= 1 51
imp 446 2287
imp 592 2288
all 2289
= 55 17
imp 2291 89
all 2292
imp 2293 89
= 59 51
imp 2295 89
all 2296
imp 2297 89
imp 446 2298
imp 592 2299
all 2300
imp 2301 89
imp 97 2302
imp 2303 89
imp 2304 89
imp 2294 2305
imp 2306 89
imp 2290 2307
all 2308
all 2309
imp 592 2287
imp 446 2311
all 2312
= 59 525
imp 2314 89
all 2315
imp 2316 89
imp 2317 592
imp 592 2317
imp 2319 89
imp 2318 2320
imp 2321 89
imp 2313 2322
all 2323
all 2324
all 2325
imp 670 2287
imp 446 2327
all 2328
imp 2317 446
imp 446 2317
imp 2331 89
imp 2330 2332
imp 2333 89
imp 2329 2334
all 2335
all 2336
all 2337
imp 670 2288
all 2339
imp 2290 2340
imp 420 2341
all 2342
all 2343
all 2344
imp 2290 2313
all 2346
all 2347
= 48 5
imp 2349 89
all 2350
imp 2351 89
imp 2352 206
all 2353
imp 446 119
imp 1901 2355
all 2356
all 2357
imp 2298 2287
all 2359
* 1 1
* 17 2361
+ 2362 51
= 516 2363
imp 2364 2290
all 2365
all 2366
all 2367
* 127 127
+ 17 51
= 2369 2370
* 5 127
+ 2372 70
* 2373 2373
* 1 127
+ 5 2375
* 2376 2376
* 17 2377
+ 2378 51
= 2374 2379
imp 2364 2380
imp 2371 2381
all 2382
all 2383
all 2384
all 2385
+ 1 51
= 516 2387
* 127 2361
+ 2389 51
= 516 2390
imp 1020 2391
all 2392
all 2393
all 2394
imp 2388 2395
all 2396
all 2397
imp 1020 2290
all 2399
all 2400
all 2401
imp 2388 2402
all 2403
all 2404
imp 1020 136
all 2406
all 2407
all 2408
imp 1750 2409
all 2410
all 2411
= 247 320
imp 2413 89
all 2414
imp 2415 89
* 292 292
+ 285 51
= 2417 2418
= 1384 1822
imp 2420 89
all 2421
imp 2422 89
+ 1827 320
= 142 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2423 2429
imp 2430 89
= 1397 1837
imp 2432 89
all 2433
imp 2434 89
+ 1842 292
= 17 2436
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2435 2441
imp 2442 89
imp 2443 89
imp 2431 2444
imp 2445 89
imp 2446 89
imp 1820 2447
imp 2448 89
imp 2449 89
imp 278 2450
imp 2451 89
imp 2452 89
imp 262 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 1792 1337
imp 2468 89
imp 2469 89
imp 278 2470
imp 2471 89
imp 2472 89
imp 262 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
* 285 1
= 2488 308
imp 2489 89
all 2490
imp 2491 89
imp 1605 2492
imp 2492 1605
imp 2494 89
imp 2493 2495
imp 2496 89
imp 2487 2497
imp 2467 2498
imp 2419 2499
imp 2416 2500
all 2501
all 2502
all 2503
all 2504
all 2505
all 2506
all 2507
all 2508
imp 2509 89
imp 1732 2510
imp 2511 89
hyp
mp 1108 2513 2513
mp 1732 2513 2513
mp 2509 2515 2513
intro 2516
mp 2512 2514 2517
intro 2518
intro 2519
= 308 0
imp 2521 89
= 7 320
imp 2523 89
all 2524
imp 2525 89
* 292 5
+ 2527 1
= 2528 285
imp 2529 89
imp 2526 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
= 263 285
imp 2538 89
all 2539
imp 2540 89
= 1733 292
imp 2542 89
imp 599 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 407 2551
spec 1745 142 2513
spec 2552 308 2553
= 0 308
imp 2555 89
= 2 285
imp 2557 89
all 2558
imp 2559 89
= 0 1
imp 2561 89
imp 2562 407
imp 112 2563
spec 225 0 2513
spec 2564 308 2565
spec 112 308 2513
mp 2560 2566 2567
refl 0
law 2569
subst 206 0 308 2513 2570
mp 2521 2513 2571
intro 2572
mp 2556 2568 2573
mp 2541 2554 2574
* 292 1
= 2576 285
imp 2577 89
all 2578
imp 2579 89
* 320 1
= 2581 292
imp 2582 89
all 2583
imp 2584 89
* 1448 921
= 280 2586
imp 2587 89
all 2588
imp 2589 89
v n19
* 17 2591
v n18
* 2593 5
+ 2592 2594
s 2595
+ 2596 1
= 2597 327
imp 2598 89
all 2599
imp 2600 89
+ 332 2595
= 292 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2601 2607
imp 2608 89
* 5 2591
+ 17 2610
s 2611
+ 2612 1
= 2613 346
imp 2614 89
all 2615
imp 2616 89
+ 351 2611
= 308 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2617 2623
imp 2624 89
imp 2625 89
imp 2609 2626
imp 2627 89
imp 317 2628
imp 301 2629
imp 2590 2630
all 2631
all 2632
all 2633
* 1259 320
s 2635
* 2636 127
s 2637
= 964 2638
imp 2639 89
all 2640
imp 2641 89
* 1 2638
+ 2643 285
= 142 2644
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 2642 2649
imp 2650 89
* 2636 5
s 2652
= 981 2653
imp 2654 89
all 2655
imp 2656 89
* 1 2653
+ 2658 308
= 17 2659
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
imp 2657 2664
imp 2665 89
imp 2666 89
imp 2651 2667
imp 2668 89
imp 2669 89
imp 2634 2670
imp 2671 89
imp 2672 89
imp 278 2673
imp 2674 89
imp 2675 89
imp 262 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
v n20
* 17 2696
* 2591 5
+ 2697 2698
s 2699
+ 2700 1
= 2701 327
imp 2702 89
all 2703
imp 2704 89
+ 332 2699
= 292 2706
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2705 2711
imp 2712 89
* 5 2696
+ 17 2714
s 2715
+ 2716 1
= 2717 346
imp 2718 89
all 2719
imp 2720 89
+ 351 2715
= 308 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2721 2727
imp 2728 89
imp 2729 89
imp 2713 2730
imp 2731 89
imp 317 2732
imp 301 2733
imp 918 2734
all 2735
all 2736
all 2737
imp 2738 1000
imp 2739 89
imp 2740 89
imp 278 2741
imp 2742 89
imp 2743 89
imp 262 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
v n21
* 17 2765
+ 2766 922
s 2767
+ 2768 1
= 2769 327
imp 2770 89
all 2771
imp 2772 89
+ 332 2767
= 292 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2773 2779
imp 2780 89
* 5 2765
+ 17 2782
s 2783
+ 2784 1
= 2785 346
imp 2786 89
all 2787
imp 2788 89
+ 351 2783
= 308 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 2789 2795
imp 2796 89
imp 2797 89
imp 2781 2798
imp 2799 89
imp 317 2800
imp 301 2801
imp 918 2802
all 2803
all 2804
all 2805
imp 2806 1000
imp 2807 89
imp 2808 89
imp 278 2809
imp 2810 89
imp 2811 89
imp 262 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
all 2832
spec 1107 318 2513
spec 2833 320 2834
spec 2764 2527 2835
* 318 1
= 2837 320
imp 2838 89
all 2839
imp 2840 89
* 914 1
= 2842 318
imp 2843 89
all 2844
imp 2845 89
* 2696 5
+ 2766 2847
s 2848
+ 2849 1
= 2850 327
imp 2851 89
all 2852
imp 2853 89
+ 332 2848
= 292 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 2854 2860
imp 2861 89
imp 2862 2798
imp 2863 89
imp 317 2864
imp 301 2865
imp 1258 2866
all 2867
all 2868
all 2869
imp 2870 1337
imp 2871 89
imp 2872 89
imp 278 2873
imp 2874 89
imp 2875 89
imp 262 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
v n22
* 17 2896
* 2765 5
+ 2897 2898
s 2899
+ 2900 1
= 2901 327
imp 2902 89
all 2903
imp 2904 89
+ 332 2899
= 292 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2905 2911
imp 2912 89
* 5 2896
+ 17 2914
s 2915
+ 2916 1
= 2917 346
imp 2918 89
all 2919
imp 2920 89
+ 351 2915
= 308 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2921 2927
imp 2928 89
imp 2929 89
imp 2913 2930
imp 2931 89
imp 317 2932
imp 301 2933
imp 918 2934
all 2935
all 2936
all 2937
imp 2938 1000
imp 2939 89
imp 2940 89
imp 278 2941
imp 2942 89
imp 2943 89
imp 262 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
v n23
* 17 2965
+ 2966 922
s 2967
+ 2968 1
= 2969 327
imp 2970 89
all 2971
imp 2972 89
+ 332 2967
= 292 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 2973 2979
imp 2980 89
* 5 2965
+ 17 2982
s 2983
+ 2984 1
= 2985 346
imp 2986 89
all 2987
imp 2988 89
+ 351 2983
= 308 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2989 2995
imp 2996 89
imp 2997 89
imp 2981 2998
imp 2999 89
imp 317 3000
imp 301 3001
imp 918 3002
all 3003
all 3004
all 3005
imp 3006 1000
imp 3007 89
imp 3008 89
imp 278 3009
imp 3010 89
imp 3011 89
imp 262 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
all 3032
spec 1107 921 2513
spec 3033 914 3034
spec 2964 17 3035
* 921 1
= 3037 914
imp 3038 89
all 3039
imp 3040 89
* 919 1
= 3042 921
imp 3043 89
all 3044
imp 3045 89
spec 196 1 2513
+ 318 1
= 3048 5
imp 3049 89
all 3050
imp 3051 89
= 7 318
imp 3053 89
all 3054
imp 3055 89
= 184 914
imp 3057 89
all 3058
imp 3059 89
+ 914 1
= 3061 5
imp 3062 89
all 3063
imp 3064 89
imp 3065 201
imp 3060 3066
= 280 17
imp 3068 89
all 3069
imp 3070 89
imp 123 1882
imp 3071 3072
all 3073
spec 140 208 2513
spec 3074 320 3075
spec 3067 1 3076
imp 3056 89
imp 3060 3078
= 280 2591
imp 3080 89
all 3081
imp 3082 89
imp 3083 2866
all 3084
all 3085
all 3086
s 1259
+ 3088 1
s 1450
* 3090 127
s 3091
= 3089 3092
imp 3093 89
all 3094
imp 3095 89
* 1 3092
+ 3097 1259
= 142 3098
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 3096 3103
imp 3104 89
s 1261
+ 3106 1
* 3090 5
s 3108
= 3107 3109
imp 3110 89
all 3111
imp 3112 89
* 1 3109
+ 3114 1261
= 17 3115
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 3113 3120
imp 3121 89
imp 3122 89
imp 3105 3123
imp 3124 89
imp 3125 89
imp 3087 3126
imp 3127 89
imp 3128 89
imp 278 3129
imp 3130 89
imp 3131 89
imp 262 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
= 981 919
imp 3147 89
all 3148
imp 3149 89
= 964 1261
imp 3151 89
all 3152
imp 3153 89
imp 1816 2934
all 3155
all 3156
all 3157
= 1397 1822
imp 3159 89
all 3160
imp 3161 89
+ 1827 292
= 142 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3162 3168
imp 3169 89
= 964 1837
imp 3171 89
all 3172
imp 3173 89
+ 1842 285
= 17 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 3174 3180
imp 3181 89
imp 3182 89
imp 3170 3183
imp 3184 89
imp 3185 89
imp 3158 3186
imp 3187 89
imp 3188 89
imp 278 3189
imp 3190 89
imp 3191 89
imp 262 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
= 280 2696
imp 3207 89
all 3208
imp 3209 89
imp 3210 2934
all 3211
all 3212
all 3213
s 1512
+ 3215 1
s 1448
* 3217 127
s 3218
= 3216 3219
imp 3220 89
all 3221
imp 3222 89
* 1 3219
+ 3224 1512
= 142 3225
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
imp 3223 3230
imp 3231 89
* 3217 5
s 3233
= 981 3234
imp 3235 89
all 3236
imp 3237 89
* 1 3234
+ 3239 308
= 17 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3238 3245
imp 3246 89
imp 3247 89
imp 3232 3248
imp 3249 89
imp 3250 89
imp 3214 3251
imp 3252 89
imp 3253 89
imp 278 3254
imp 3255 89
imp 3256 89
imp 262 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
= 280 921
imp 3272 89
all 3273
imp 3274 89
imp 201 89
imp 3275 3276
imp 3277 89
imp 3271 3278
imp 3206 3279
imp 3154 3280
= 1397 1259
imp 3282 89
all 3283
imp 3284 89
= 280 1259
imp 3286 89
all 3287
imp 3288 89
* 2896 5
+ 2966 3290
s 3291
+ 3292 1
= 3293 327
imp 3294 89
all 3295
imp 3296 89
+ 332 3291
= 292 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 3297 3303
imp 3304 89
imp 3305 2998
imp 3306 89
imp 317 3307
imp 301 3308
imp 3289 3309
all 3310
all 3311
all 3312
s 921
* 3314 127
s 3315
= 1384 3316
imp 3317 89
all 3318
imp 3319 89
* 1 3316
+ 3321 320
= 142 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 3320 3327
imp 3328 89
* 3314 5
s 3330
= 1397 3331
imp 3332 89
all 3333
imp 3334 89
* 1 3331
+ 3336 292
= 17 3337
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
imp 3335 3342
imp 3343 89
imp 3344 89
imp 3329 3345
imp 3346 89
imp 3347 89
imp 3313 3348
imp 3349 89
imp 3350 89
imp 278 3351
imp 3352 89
imp 3353 89
imp 262 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
= 280 2765
imp 3369 89
all 3370
imp 3371 89
imp 3372 3309
all 3373
all 3374
all 3375
s 2593
* 3377 127
s 3378
= 964 3379
imp 3380 89
all 3381
imp 3382 89
* 1 3379
+ 3384 285
= 142 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 3383 3390
imp 3391 89
* 3377 5
s 3393
= 981 3394
imp 3395 89
all 3396
imp 3397 89
* 1 3394
+ 3399 308
= 17 3400
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 3398 3405
imp 3406 89
imp 3407 89
imp 3392 3408
imp 3409 89
imp 3410 89
imp 3376 3411
imp 3412 89
imp 3413 89
imp 278 3414
imp 3415 89
imp 3416 89
imp 262 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 1885
imp 3368 3432
imp 3285 3433
all 3434
= 1384 1512
imp 3436 89
all 3437
imp 3438 89
= 280 1512
imp 3440 89
all 3441
imp 3442 89
v n24
* 17 3444
* 2965 5
+ 3445 3446
s 3447
+ 3448 1
= 3449 327
imp 3450 89
all 3451
imp 3452 89
+ 332 3447
= 292 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 3453 3459
imp 3460 89
* 5 3444
+ 17 3462
s 3463
+ 3464 1
= 3465 346
imp 3466 89
all 3467
imp 3468 89
+ 351 3463
= 308 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3469 3475
imp 3476 89
imp 3477 89
imp 3461 3478
imp 3479 89
imp 317 3480
imp 301 3481
imp 3443 3482
all 3483
all 3484
all 3485
+ 1303 1
s 919
* 3488 127
s 3489
= 3487 3490
imp 3491 89
all 3492
imp 3493 89
* 1 3490
+ 3495 318
= 142 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
imp 3494 3501
imp 3502 89
* 3488 5
s 3504
= 1397 3505
imp 3506 89
all 3507
imp 3508 89
* 1 3505
+ 3510 292
= 17 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 3509 3516
imp 3517 89
imp 3518 89
imp 3503 3519
imp 3520 89
imp 3521 89
imp 3486 3522
imp 3523 89
imp 3524 89
imp 278 3525
imp 3526 89
imp 3527 89
imp 262 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
= 280 2896
imp 3543 89
all 3544
imp 3545 89
imp 3546 3482
all 3547
all 3548
all 3549
s 2591
* 3551 127
s 3552
= 964 3553
imp 3554 89
all 3555
imp 3556 89
* 1 3553
+ 3558 285
= 142 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 3557 3564
imp 3565 89
* 3551 5
s 3567
= 981 3568
imp 3569 89
all 3570
imp 3571 89
* 1 3568
+ 3573 308
= 17 3574
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 3572 3579
imp 3580 89
imp 3581 89
imp 3566 3582
imp 3583 89
imp 3584 89
imp 3550 3585
imp 3586 89
imp 3587 89
imp 278 3588
imp 3589 89
imp 3590 89
imp 262 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
= 981 17
imp 3606 89
all 3607
imp 3608 89
imp 3609 1883
imp 3610 89
imp 3605 3611
imp 3542 3612
imp 3439 3613
all 3614
all 3615
= 3487 1450
imp 3617 89
all 3618
imp 3619 89
= 280 1450
imp 3621 89
all 3622
imp 3623 89
v n25
* 17 3625
* 3444 5
+ 3626 3627
s 3628
+ 3629 1
= 3630 327
imp 3631 89
all 3632
imp 3633 89
+ 332 3628
= 292 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 3634 3640
imp 3641 89
* 5 3625
+ 17 3643
s 3644
+ 3645 1
= 3646 346
imp 3647 89
all 3648
imp 3649 89
+ 351 3644
= 308 3651
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 3650 3656
imp 3657 89
imp 3658 89
imp 3642 3659
imp 3660 89
imp 317 3661
imp 301 3662
imp 3624 3663
all 3664
all 3665
all 3666
* 3106 127
s 3668
= 1384 3669
imp 3670 89
all 3671
imp 3672 89
* 1 3669
+ 3674 320
= 142 3675
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
imp 3673 3680
imp 3681 89
* 3106 5
s 3683
= 1397 3684
imp 3685 89
all 3686
imp 3687 89
* 1 3684
+ 3689 292
= 17 3690
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 3688 3695
imp 3696 89
imp 3697 89
imp 3682 3698
imp 3699 89
imp 3700 89
imp 3667 3701
imp 3702 89
imp 3703 89
imp 278 3704
imp 3705 89
imp 3706 89
imp 262 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
= 280 2965
imp 3722 89
all 3723
imp 3724 89
imp 3725 3663
all 3726
all 3727
all 3728
s 2696
* 3730 127
s 3731
= 964 3732
imp 3733 89
all 3734
imp 3735 89
* 1 3732
+ 3737 285
= 142 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3736 3743
imp 3744 89
* 3730 5
s 3746
= 981 3747
imp 3748 89
all 3749
imp 3750 89
* 1 3747
+ 3752 308
= 17 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
imp 3751 3758
imp 3759 89
imp 3760 89
imp 3745 3761
imp 3762 89
imp 3763 89
imp 3729 3764
imp 3765 89
imp 3766 89
imp 278 3767
imp 3768 89
imp 3769 89
imp 262 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 1885
imp 3721 3785
imp 3620 3786
all 3787
all 3788
all 3789
= 981 1448
imp 3791 89
all 3792
imp 3793 89
v n26
* 17 3795
* 3625 5
+ 3796 3797
s 3798
+ 3799 1
= 3800 327
imp 3801 89
all 3802
imp 3803 89
+ 332 3798
= 292 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3804 3810
imp 3811 89
* 5 3795
+ 17 3813
s 3814
+ 3815 1
= 3816 346
imp 3817 89
all 3818
imp 3819 89
+ 351 3814
= 308 3821
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
imp 3820 3826
imp 3827 89
imp 3828 89
imp 3812 3829
imp 3830 89
imp 317 3831
imp 301 3832
imp 1258 3833
all 3834
all 3835
all 3836
imp 3837 1413
imp 3838 89
imp 3839 89
imp 278 3840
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
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
= 280 3444
imp 3858 89
all 3859
imp 3860 89
imp 3861 3833
all 3862
all 3863
all 3864
s 2765
* 3866 127
s 3867
= 964 3868
imp 3869 89
all 3870
imp 3871 89
* 1 3868
+ 3873 285
= 142 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 3872 3879
imp 3880 89
* 3866 5
s 3882
= 981 3883
imp 3884 89
all 3885
imp 3886 89
* 1 3883
+ 3888 308
= 17 3889
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 3887 3894
imp 3895 89
imp 3896 89
imp 3881 3897
imp 3898 89
imp 3899 89
imp 3865 3900
imp 3901 89
imp 3902 89
imp 278 3903
imp 3904 89
imp 3905 89
imp 262 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 1885
imp 3857 3921
imp 3794 3922
all 3923
all 3924
all 3925
all 3926
v n27
* 17 3928
* 3795 5
+ 3929 3930
s 3931
+ 3932 1
= 3933 327
imp 3934 89
all 3935
imp 3936 89
+ 332 3931
= 292 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 3937 3943
imp 3944 89
* 5 3928
+ 17 3946
s 3947
+ 3948 1
= 3949 346
imp 3950 89
all 3951
imp 3952 89
+ 351 3947
= 308 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 3953 3959
imp 3960 89
imp 3961 89
imp 3945 3962
imp 3963 89
imp 317 3964
imp 301 3965
imp 1258 3966
all 3967
all 3968
all 3969
imp 3970 1413
imp 3971 89
imp 3972 89
imp 278 3973
imp 3974 89
imp 3975 89
imp 262 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 1816 3966
all 3991
all 3992
all 3993
imp 3994 1854
imp 3995 89
imp 3996 89
imp 278 3997
imp 3998 89
imp 3999 89
imp 262 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 1885
imp 3990 4015
imp 1788 4016
all 4017
all 4018
all 4019
all 4020
all 4021
= 247 1259
imp 4023 89
all 4024
imp 4025 89
= 247 1512
imp 4027 89
all 4028
imp 4029 89
v n28
* 17 4031
+ 4032 1621
s 4033
+ 4034 1
= 4035 327
imp 4036 89
all 4037
imp 4038 89
+ 332 4033
= 292 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 4039 4045
imp 4046 89
* 5 4031
+ 17 4048
s 4049
+ 4050 1
= 4051 346
imp 4052 89
all 4053
imp 4054 89
+ 351 4049
= 308 4056
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 4055 4061
imp 4062 89
imp 4063 89
imp 4047 4064
imp 4065 89
imp 317 4066
imp 301 4067
imp 1258 4068
all 4069
all 4070
all 4071
imp 4072 1413
imp 4073 89
imp 4074 89
imp 278 4075
imp 4076 89
imp 4077 89
imp 262 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 1816 4068
all 4093
all 4094
all 4095
imp 4096 1854
imp 4097 89
imp 4098 89
imp 278 4099
imp 4100 89
imp 4101 89
imp 262 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 1885
imp 4092 4117
imp 1788 4118
all 4119
all 4120
all 4121
all 4122
all 4123
all 4124
imp 4030 4125
spec 1896 1261 2513
spec 4126 919 4127
mp 4026 4128 2513
spec 4022 921 4129
spec 3927 142 4130
spec 3790 5 4131
spec 3616 1 4132
spec 3435 318 4133
spec 3281 320 4134
mp 3150 4135 2513
mp 2890 4136 2513
mp 3146 4137 2513
mp 3056 2513 2513
intro 4139
intro 4140
mp 3079 4138 4141
intro 4142
dne 4143
mp 3056 3077 4144
= 2837 5
imp 4146 89
all 4147
imp 4148 89
= 2842 5
imp 4150 89
all 4151
imp 4152 89
imp 207 3065
imp 4153 4154
spec 1904 320 2513
spec 4155 1 4156
= 2837 1763
imp 4158 89
all 4159
imp 4160 89
imp 4161 4149
imp 4149 4161
imp 4163 89
imp 4162 4164
= 59 914
imp 4166 89
all 4167
imp 4168 89
imp 544 2287
imp 4169 4170
all 4171
imp 2252 2287
imp 446 4173
all 4174
* 308 17
= 59 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 446
imp 446 4180
imp 4182 89
imp 4181 4183
imp 4184 89
imp 4175 4185
= 59 292
imp 4187 89
all 4188
imp 4189 89
imp 4190 2287
imp 446 4191
all 4192
= 59 1582
imp 4194 89
all 4195
imp 4196 89
imp 4197 446
imp 446 4197
imp 4199 89
imp 4198 4200
imp 4201 89
imp 4193 4202
all 4203
spec 2337 127 2513
spec 4204 1 4205
spec 4186 320 4206
imp 670 4170
all 4208
= 2837 127
imp 4210 89
all 4211
imp 4212 89
= 2842 142
imp 4214 89
all 4215
imp 4216 89
imp 544 2288
all 4218
= 59 921
imp 4220 89
all 4221
imp 4222 89
imp 4223 2288
all 4224
imp 4219 4225
imp 4217 4226
= 3037 17
imp 4228 89
all 4229
imp 4230 89
= 59 919
imp 4232 89
all 4233
imp 4234 89
imp 4235 2288
all 4236
imp 2290 4237
imp 4231 4238
all 4239
spec 2344 320 2513
spec 4240 17 4241
spec 4227 127 4242
* 2591 1261
= 280 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 2866
all 4249
all 4250
all 4251
* 1450 914
s 4253
* 4254 127
s 4255
= 1384 4256
imp 4257 89
all 4258
imp 4259 89
* 1 4256
+ 4261 320
= 142 4262
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 4260 4267
imp 4268 89
* 4254 5
s 4270
= 1397 4271
imp 4272 89
all 4273
imp 4274 89
* 1 4271
+ 4276 292
= 17 4277
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
imp 4275 4282
imp 4283 89
imp 4284 89
imp 4269 4285
imp 4286 89
imp 4287 89
imp 4252 4288
imp 4289 89
imp 4290 89
imp 278 4291
imp 4292 89
imp 4293 89
imp 262 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
* 2696 1259
= 280 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 2934
all 4314
all 4315
all 4316
s 2586
* 4318 127
s 4319
= 3487 4320
imp 4321 89
all 4322
imp 4323 89
* 1 4320
+ 4325 318
= 142 4326
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
imp 4324 4331
imp 4332 89
* 4318 5
s 4334
= 981 4335
imp 4336 89
all 4337
imp 4338 89
* 1 4335
+ 4340 308
= 17 4341
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
imp 4339 4346
imp 4347 89
imp 4348 89
imp 4333 4349
imp 4350 89
imp 4351 89
imp 4317 4352
imp 4353 89
imp 4354 89
imp 278 4355
imp 4356 89
imp 4357 89
imp 262 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 4153
* 2765 1512
= 280 4374
imp 4375 89
all 4376
imp 4377 89
imp 4378 3309
all 4379
all 4380
all 4381
* 2593 919
s 4383
* 4384 127
s 4385
= 964 4386
imp 4387 89
all 4388
imp 4389 89
* 1 4386
+ 4391 285
= 142 4392
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
imp 4390 4397
imp 4398 89
* 4384 5
s 4400
= 981 4401
imp 4402 89
all 4403
imp 4404 89
* 1 4401
+ 4406 308
= 17 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 4405 4412
imp 4413 89
imp 4414 89
imp 4399 4415
imp 4416 89
imp 4417 89
imp 4382 4418
imp 4419 89
imp 4420 89
imp 278 4421
imp 4422 89
imp 4423 89
imp 262 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
= 3037 5
imp 4439 89
all 4440
imp 4441 89
imp 4438 4442
all 4443
* 2896 914
= 280 4445
imp 4446 89
all 4447
imp 4448 89
imp 4449 3482
all 4450
all 4451
all 4452
* 2591 292
s 4454
* 4455 127
s 4456
= 964 4457
imp 4458 89
all 4459
imp 4460 89
* 1 4457
+ 4462 285
= 142 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 4461 4468
imp 4469 89
* 4455 5
s 4471
= 981 4472
imp 4473 89
all 4474
imp 4475 89
* 1 4472
+ 4477 308
= 17 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 4476 4483
imp 4484 89
imp 4485 89
imp 4470 4486
imp 4487 89
imp 4488 89
imp 4453 4489
imp 4490 89
imp 4491 89
imp 278 4492
imp 4493 89
imp 4494 89
imp 262 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
= 3042 5
imp 4510 89
all 4511
imp 4512 89
imp 4509 4513
all 4514
all 4515
* 2965 914
= 280 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 3663
all 4522
all 4523
all 4524
* 2696 292
s 4526
* 4527 127
s 4528
= 964 4529
imp 4530 89
all 4531
imp 4532 89
* 1 4529
+ 4534 285
= 142 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4533 4540
imp 4541 89
* 4527 5
s 4543
= 981 4544
imp 4545 89
all 4546
imp 4547 89
* 1 4544
+ 4549 308
= 17 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4548 4555
imp 4556 89
imp 4557 89
imp 4542 4558
imp 4559 89
imp 4560 89
imp 4525 4561
imp 4562 89
imp 4563 89
imp 278 4564
imp 4565 89
imp 4566 89
imp 262 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 1722
all 4582
all 4583
all 4584
imp 3271 4585
* 3444 914
= 280 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 3833
all 4592
all 4593
all 4594
* 2765 292
s 4596
* 4597 127
s 4598
= 964 4599
imp 4600 89
all 4601
imp 4602 89
* 1 4599
+ 4604 285
= 142 4605
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 4603 4610
imp 4611 89
* 4597 5
s 4613
= 981 4614
imp 4615 89
all 4616
imp 4617 89
* 1 4614
+ 4619 308
= 17 4620
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 4618 4625
imp 4626 89
imp 4627 89
imp 4612 4628
imp 4629 89
imp 4630 89
imp 4595 4631
imp 4632 89
imp 4633 89
imp 278 4634
imp 4635 89
imp 4636 89
imp 262 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 1722
all 4652
all 4653
all 4654
imp 3431 4655
all 4656
imp 918 3482
all 4658
all 4659
all 4660
imp 4661 1000
imp 4662 89
imp 4663 89
imp 278 4664
imp 4665 89
imp 4666 89
imp 262 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 1619 3966
all 4682
all 4683
all 4684
imp 4685 1697
imp 4686 89
imp 4687 89
imp 278 4688
imp 4689 89
imp 4690 89
imp 262 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 1722
all 4706
all 4707
all 4708
imp 4681 4709
all 4710
all 4711
+ 3626 922
s 4713
+ 4714 1
= 4715 327
imp 4716 89
all 4717
imp 4718 89
+ 332 4713
= 292 4720
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
imp 4719 4725
imp 4726 89
imp 4727 3659
imp 4728 89
imp 317 4729
imp 301 4730
imp 918 4731
all 4732
all 4733
all 4734
imp 4735 1000
imp 4736 89
imp 4737 89
imp 278 4738
imp 4739 89
imp 4740 89
imp 262 4741
imp 4742 89
imp 4743 89
all 4744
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
imp 1619 4068
all 4756
all 4757
all 4758
imp 4759 1697
imp 4760 89
imp 4761 89
imp 278 4762
imp 4763 89
imp 4764 89
imp 262 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 1722
all 4780
all 4781
all 4782
imp 4755 4783
all 4784
all 4785
all 4786
spec 1731 1261 2513
spec 4787 919 4788
spec 4712 921 4789
spec 4657 318 4790
spec 4586 320 4791
mp 3146 4792 2513
spec 4516 308 4793
spec 4444 127 4794
spec 4373 17 4795
mp 4308 4796 2513
mp 4213 4243 4797
imp 544 2327
all 4799
imp 2252 2288
all 4801
imp 4802 4175
spec 2347 127 2513
spec 4803 17 4804
imp 4372 4802
imp 4438 2290
all 4807
imp 4681 2290
all 4809
all 4810
* 921 308
* 1261 1261
+ 919 51
= 4813 4814
* 1259 1259
= 4816 2387
imp 4755 2290
all 4818
all 4819
all 4820
imp 4817 4821
spec 2404 1261 2513
spec 4822 919 4823
mp 4815 4824 2513
spec 4811 4812 4825
spec 4808 127 4826
spec 4806 17 4827
mp 4308 4828 2513
mp 4800 4805 4829
mp 4209 4798 4830
mp 4172 4207 4831
mp 4162 2513 2513
intro 4833
intro 4834
mp 4165 4832 4835
intro 4836
dne 4837
+ 525 1763
= 2837 4839
imp 4840 89
all 4841
imp 4842 89
= 2837 525
imp 4844 89
all 4845
imp 4846 89
= 2842 2131
imp 4848 89
all 4849
imp 4850 89
+ 2131 5
= 2842 4852
imp 4853 89
all 4854
imp 4855 89
imp 4856 4153
imp 4851 4857
= 3037 18
imp 4859 89
all 4860
imp 4861 89
imp 4862 4442
imp 4231 4863
all 4864
spec 1986 320 2513
spec 4865 69 4866
spec 4858 416 4867
= 2842 1763
imp 4869 89
all 4870
imp 4871 89
imp 4217 4872
= 3037 69
imp 4874 89
all 4875
imp 4876 89
imp 4231 4877
all 4878
spec 427 320 2513
spec 4879 17 4880
spec 4873 5 4881
mp 4213 4882 4797
mp 4847 4868 4883
+ 416 69
+ 69 416
+ 1763 525
= 4887 1
* 5 17
+ 2375 4889
= 1 4839
= 4839 1
+ 4889 2375
+ 2271 1
+ 1 2271
= 4894 4895
spec 15 4889 2513
spec 4896 2375 4897
+ 4889 416
+ 2271 1763
= 4900 4894
* 1 142
= 1718 4902
spec 66 127 2513
spec 4903 1 4904
refl 4899
law 4906
subst 4901 416 2375 4905 4907
+ 1 1763
= 4839 4909
= 416 2375
spec 66 17 2513
spec 4911 5 4912
refl 4886
law 4914
subst 4910 69 4889 4913 4915
subst 4892 4899 4893 4908 4916
subst 4892 4893 4890 4898 4917
subst 4891 4886 4890 4918 4915
+ 2375 69
* 5 142
+ 4921 525
+ 4921 1
= 4922 4923
refl 4920
law 4925
subst 4924 69 4889 4913 4926
+ 1 525
= 4887 4928
refl 4885
law 4930
subst 4929 416 2375 4905 4931
subst 4888 4920 4890 4927 4932
subst 4888 4890 4886 4919 4933
* 919 17
* 4935 1
+ 163 4936
= 292 4937
= 285 4885
imp 4939 89
imp 4938 4940
+ 4244 919
= 280 4942
imp 4943 89
all 4944
imp 4945 89
imp 4946 2866
all 4947
all 4948
all 4949
+ 3488 1
+ 4253 318
s 4952
* 4953 127
s 4954
= 4951 4955
imp 4956 89
all 4957
imp 4958 89
* 1 4955
+ 4960 919
= 142 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4959 4966
imp 4967 89
+ 3314 1
* 4953 5
s 4970
= 4969 4971
imp 4972 89
all 4973
imp 4974 89
* 1 4971
+ 4976 921
= 17 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 4975 4982
imp 4983 89
imp 4984 89
imp 4968 4985
imp 4986 89
imp 4987 89
imp 4950 4988
imp 4989 89
imp 4990 89
imp 278 4991
imp 4992 89
imp 4993 89
imp 262 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
+ 4309 1261
= 280 5009
imp 5010 89
all 5011
imp 5012 89
imp 5013 2934
all 5014
all 5015
all 5016
+ 2586 914
s 5018
* 5019 127
s 5020
= 3107 5021
imp 5022 89
all 5023
imp 5024 89
* 1 5021
+ 5026 1261
= 142 5027
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
imp 5025 5032
imp 5033 89
* 5019 5
s 5035
= 981 5036
imp 5037 89
all 5038
imp 5039 89
* 1 5036
+ 5041 308
= 17 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5040 5047
imp 5048 89
imp 5049 89
imp 5034 5050
imp 5051 89
imp 5052 89
imp 5017 5053
imp 5054 89
imp 5055 89
imp 278 5056
imp 5057 89
imp 5058 89
imp 262 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
* 1261 127
* 5074 5
+ 161 5075
= 320 5076
= 1 4887
imp 5078 89
imp 5077 5079
imp 5080 89
imp 5073 5081
imp 3206 5082
+ 4374 1259
= 280 5084
imp 5085 89
all 5086
imp 5087 89
imp 5088 3309
all 5089
all 5090
all 5091
+ 4383 921
s 5093
* 5094 127
s 5095
= 964 5096
imp 5097 89
all 5098
imp 5099 89
* 1 5096
+ 5101 285
= 142 5102
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
imp 5100 5107
imp 5108 89
* 5094 5
s 5110
= 981 5111
imp 5112 89
all 5113
imp 5114 89
* 1 5111
+ 5116 308
= 17 5117
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
imp 5115 5122
imp 5123 89
imp 5124 89
imp 5109 5125
imp 5126 89
imp 5127 89
imp 5092 5128
imp 5129 89
imp 5130 89
imp 278 5131
imp 5132 89
imp 5133 89
imp 262 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
* 1259 142
* 5149 17
+ 1583 5150
= 5 5151
+ 4176 2131
= 1 5153
imp 5154 89
imp 5152 5155
imp 5156 89
imp 5148 5157
imp 3368 5158
all 5159
* 2896 1450
+ 5161 1512
= 280 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 3482
all 5167
all 5168
all 5169
s 4942
* 5171 127
s 5172
= 964 5173
imp 5174 89
all 5175
imp 5176 89
* 1 5173
+ 5178 285
= 142 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5177 5184
imp 5185 89
* 5171 5
s 5187
= 981 5188
imp 5189 89
all 5190
imp 5191 89
* 1 5188
+ 5193 308
= 17 5194
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 5192 5199
imp 5200 89
imp 5201 89
imp 5186 5202
imp 5203 89
imp 5204 89
imp 5170 5205
imp 5206 89
imp 5207 89
imp 278 5208
imp 5209 89
imp 5210 89
imp 262 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
* 285 142
* 1512 308
* 5227 17
+ 5226 5228
= 5 5229
* 308 142
+ 1582 5231
= 1 5232
imp 5233 89
imp 5230 5234
imp 5235 89
imp 5225 5236
imp 3542 5237
all 5238
all 5239
* 2965 1448
+ 5241 1450
= 280 5242
imp 5243 89
all 5244
imp 5245 89
imp 5246 3663
all 5247
all 5248
all 5249
s 5009
* 5251 127
s 5252
= 964 5253
imp 5254 89
all 5255
imp 5256 89
* 1 5253
+ 5258 285
= 142 5259
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
imp 5257 5264
imp 5265 89
* 5251 5
s 5267
= 981 5268
imp 5269 89
all 5270
imp 5271 89
* 1 5268
+ 5273 308
= 17 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5272 5279
imp 5280 89
imp 5281 89
imp 5266 5282
imp 5283 89
imp 5284 89
imp 5250 5285
imp 5286 89
imp 5287 89
imp 278 5288
imp 5289 89
imp 5290 89
imp 262 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
* 292 127
* 1450 285
* 5307 17
+ 5306 5308
= 5 5309
* 292 17
+ 5311 1578
= 1 5312
imp 5313 89
imp 5310 5314
imp 5315 89
imp 5305 5316
imp 3721 5317
all 5318
all 5319
all 5320
* 3444 2593
+ 5322 919
= 280 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 3833
all 5328
all 5329
all 5330
+ 4374 318
s 5332
* 5333 127
s 5334
= 964 5335
imp 5336 89
all 5337
imp 5338 89
* 1 5335
+ 5340 285
= 142 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5339 5346
imp 5347 89
* 5333 5
s 5349
= 981 5350
imp 5351 89
all 5352
imp 5353 89
* 1 5350
+ 5355 308
= 17 5356
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
imp 5354 5361
imp 5362 89
imp 5363 89
imp 5348 5364
imp 5365 89
imp 5366 89
imp 5331 5367
imp 5368 89
imp 5369 89
imp 278 5370
imp 5371 89
imp 5372 89
imp 262 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
* 320 127
* 1448 292
* 5389 17
+ 5388 5390
= 5 5391
* 320 17
+ 5393 5306
= 1 5394
imp 5395 89
imp 5392 5396
imp 5397 89
imp 5387 5398
imp 3857 5399
all 5400
all 5401
all 5402
all 5403
* 3625 2591
+ 5405 919
= 280 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 3966
all 5411
all 5412
all 5413
+ 5161 318
s 5415
* 5416 127
s 5417
= 964 5418
imp 5419 89
all 5420
imp 5421 89
* 1 5418
+ 5423 285
= 142 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5422 5429
imp 5430 89
* 5416 5
s 5432
= 981 5433
imp 5434 89
all 5435
imp 5436 89
* 1 5433
+ 5438 308
= 17 5439
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
imp 5437 5444
imp 5445 89
imp 5446 89
imp 5431 5447
imp 5448 89
imp 5449 89
imp 5414 5450
imp 5451 89
imp 5452 89
imp 278 5453
imp 5454 89
imp 5455 89
imp 262 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
* 318 127
* 2593 308
* 5472 17
+ 5471 5473
= 5 5474
* 318 17
+ 5476 1583
= 1 5477
imp 5478 89
imp 5475 5479
imp 5480 89
imp 5470 5481
imp 3990 5482
all 5483
all 5484
all 5485
all 5486
all 5487
imp 4372 5488
* 3928 5
+ 4032 5490
s 5491
+ 5492 1
= 5493 327
imp 5494 89
all 5495
imp 5496 89
+ 332 5491
= 292 5498
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 5497 5503
imp 5504 89
imp 5505 4064
imp 5506 89
imp 317 5507
imp 301 5508
imp 1258 5509
all 5510
all 5511
all 5512
imp 5513 1413
imp 5514 89
imp 5515 89
imp 278 5516
imp 5517 89
imp 5518 89
imp 262 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
* 3795 2696
+ 5534 919
= 280 5535
imp 5536 89
all 5537
imp 5538 89
imp 5539 5509
all 5540
all 5541
all 5542
+ 5241 318
s 5544
* 5545 127
s 5546
= 964 5547
imp 5548 89
all 5549
imp 5550 89
* 1 5547
+ 5552 285
= 142 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5551 5558
imp 5559 89
* 5545 5
s 5561
= 981 5562
imp 5563 89
all 5564
imp 5565 89
* 1 5562
+ 5567 308
= 17 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5566 5573
imp 5574 89
imp 5575 89
imp 5560 5576
imp 5577 89
imp 5578 89
imp 5543 5579
imp 5580 89
imp 5581 89
imp 278 5582
imp 5583 89
imp 5584 89
imp 262 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
* 2591 308
* 5600 17
+ 1578 5601
= 5 5602
imp 5603 1586
imp 5604 89
imp 5599 5605
imp 5533 5606
all 5607
all 5608
all 5609
all 5610
all 5611
imp 4438 5612
all 5613
v n29
* 17 5615
* 4031 5
+ 5616 5617
s 5618
+ 5619 1
= 5620 327
imp 5621 89
all 5622
imp 5623 89
+ 332 5618
= 292 5625
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 5624 5630
imp 5631 89
* 5 5615
+ 17 5633
s 5634
+ 5635 1
= 5636 346
imp 5637 89
all 5638
imp 5639 89
+ 351 5634
= 308 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5640 5646
imp 5647 89
imp 5648 89
imp 5632 5649
imp 5650 89
imp 317 5651
imp 301 5652
imp 1258 5653
all 5654
all 5655
all 5656
imp 5657 1413
imp 5658 89
imp 5659 89
imp 278 5660
imp 5661 89
imp 5662 89
imp 262 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 1517 5653
all 5678
all 5679
all 5680
imp 5681 1557
imp 5682 89
imp 5683 89
imp 278 5684
imp 5685 89
imp 5686 89
imp 262 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
* 2696 308
* 5702 17
+ 1578 5703
= 5 5704
imp 5705 1586
imp 5706 89
imp 5701 5707
imp 5677 5708
all 5709
all 5710
all 5711
all 5712
all 5713
imp 4681 5714
all 5715
all 5716
v n30
* 17 5718
+ 5719 1451
s 5720
+ 5721 1
= 5722 327
imp 5723 89
all 5724
imp 5725 89
+ 332 5720
= 292 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 5726 5732
imp 5733 89
* 5 5718
+ 17 5735
s 5736
+ 5737 1
= 5738 346
imp 5739 89
all 5740
imp 5741 89
+ 351 5736
= 308 5743
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
imp 5742 5748
imp 5749 89
imp 5750 89
imp 5734 5751
imp 5752 89
imp 317 5753
imp 301 5754
imp 1258 5755
all 5756
all 5757
all 5758
imp 5759 1413
imp 5760 89
imp 5761 89
imp 278 5762
imp 5763 89
imp 5764 89
imp 262 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 1517 5755
all 5780
all 5781
all 5782
imp 5783 1557
imp 5784 89
imp 5785 89
imp 278 5786
imp 5787 89
imp 5788 89
imp 262 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 1588
imp 5779 5804
all 5805
all 5806
all 5807
all 5808
all 5809
imp 4755 5810
all 5811
all 5812
all 5813
spec 1600 1261 2513
spec 5814 919 5815
spec 5717 4812 5816
spec 5614 127 5817
spec 5489 17 5818
mp 4308 5819 2513
spec 5404 142 5820
spec 5321 5 5821
spec 5240 1 5822
spec 5160 292 5823
spec 5083 285 5824
mp 2890 5825 2513
= 280 320
imp 5827 89
all 5828
imp 5829 89
imp 5830 2934
all 5831
all 5832
all 5833
* 734 127
s 5835
= 3107 5836
imp 5837 89
all 5838
imp 5839 89
* 1 5836
+ 5841 1261
= 142 5842
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
imp 5840 5847
imp 5848 89
* 734 5
s 5850
= 4951 5851
imp 5852 89
all 5853
imp 5854 89
* 1 5851
+ 5856 919
= 17 5857
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
imp 5855 5862
imp 5863 89
imp 5864 89
imp 5849 5865
imp 5866 89
imp 5867 89
imp 5834 5868
imp 5869 89
imp 5870 89
imp 278 5871
imp 5872 89
imp 5873 89
imp 262 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
+ 4812 142
* 919 285
+ 5890 308
= 1 5891
refl 5889
law 5893
subst 5892 5889 914 2513 5894
subst 5888 914 5889 5895 2513
mp 5008 5826 5896
mp 4939 2513 2513
intro 5898
intro 5899
mp 4941 5897 5900
intro 5901
dne 5902
subst 4153 285 4885 5903 2513
subst 4153 4885 4886 4934 5904
mp 4843 4884 5905
mp 4161 4838 5906
mp 4149 4157 5907
imp 407 2562
spec 204 0 2513
spec 5909 1 5910
+ 308 1
= 5912 5
imp 5913 89
all 5914
imp 5915 89
= 263 308
imp 5917 89
all 5918
imp 5919 89
+ 285 1
= 5921 5
imp 5922 89
all 5923
imp 5924 89
imp 5925 407
imp 2541 5926
imp 123 407
imp 403 5928
all 5929
spec 140 51 2513
spec 5930 142 5931
spec 5927 1 5932
= 0 142
imp 5934 89
= 2 308
imp 5936 89
all 5937
imp 5938 89
spec 2564 142 2565
spec 112 142 2513
mp 5939 5940 5941
= 142 0
subst 206 0 142 2513 2570
mp 5943 2513 5944
intro 5945
mp 5935 5942 5946
mp 5920 5933 5947
imp 3170 1851
imp 5949 89
imp 5950 89
imp 3158 5951
imp 5952 89
imp 5953 89
imp 278 5954
imp 5955 89
imp 5956 89
imp 262 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 5925
= 964 3316
imp 5973 89
all 5974
imp 5975 89
+ 3321 285
= 142 5977
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
imp 5976 5982
imp 5983 89
= 981 3331
imp 5985 89
all 5986
imp 5987 89
+ 3336 308
= 17 5989
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
imp 5988 5994
imp 5995 89
imp 5996 89
imp 5984 5997
imp 5998 89
imp 5999 89
imp 3313 6000
imp 6001 89
imp 6002 89
imp 278 6003
imp 6004 89
imp 6005 89
imp 262 6006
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
imp 6017 89
all 6018
imp 6019 89
+ 292 1
= 6021 5
imp 6022 89
all 6023
imp 6024 89
imp 6020 6025
all 6026
imp 4681 136
all 6028
all 6029
imp 4755 136
all 6031
all 6032
all 6033
imp 4030 6034
spec 2411 1261 2513
spec 6035 919 6036
mp 4026 6037 2513
spec 6030 142 6038
spec 6027 5 6039
spec 5972 1 6040
mp 2890 6041 2513
mp 5916 5948 6042
mp 407 5911 6043
= 1 5
refl 1
law 6046
subst 6045 1 0 2513 6047
mp 2561 6044 6048
intro 6049
mp 207 5908 6050
mp 3052 4145 6051
mp 195 3047 6052
intro 6053
dne 6054
mp 3046 2513 6055
intro 6056
gen 6057
mp 2892 2513 6058
intro 6059
dne 6060
mp 3041 2513 6061
intro 6062
gen 6063
mp 2895 3036 6064
intro 6065
dne 6066
mp 2846 2513 6067
intro 6068
gen 6069
mp 2692 2513 6070
intro 6071
dne 6072
mp 2841 2513 6073
intro 6074
gen 6075
mp 2695 2836 6076
intro 6077
dne 6078
mp 2585 2513 6079
intro 6080
= 2527 285
spec 2583 5 2513
= 5393 1
+ 5393 1
= 5393 6085
* 5 292
+ 2527 0
+ 5393 0
= 1 6089
= 6089 1
+ 6087 0
add0 6087
law 6093
+ 1 0
= 6089 6095
* 1 320
= 2581 6097
spec 66 292 2513
spec 6098 5 6099
refl 6088
law 6101
subst 6096 2527 6087 6100 6102
subst 6091 6092 6087 6094 6103
subst 6090 6088 6087 6104 6102
subst 6084 6087 6088 6105 6100
subst 6086 0 1 6048 6106
subst 6084 2528 285 2513 6107
mp 6082 6083 6108
intro 6109
mp 2585 2513 6110
intro 6111
mp 207 6081 6112
intro 6113
dne 6114
intro 6115
mp 2529 2513 2513
intro 6117
intro 6118
mp 2531 2513 6119
intro 6120
dne 6121
mp 2529 6116 6122
intro 6123
mp 2526 2513 2513
intro 6125
intro 6126
mp 2531 2513 6127
intro 6128
dne 6129
mp 2526 6124 6130
intro 6131
mp 2532 6132 2513
mp 2585 2513 6133
intro 6134
gen 6135
mp 2534 2513 6136
intro 6137
dne 6138
mp 2580 2513 6139
intro 6140
gen 6141
mp 2537 2575 6142
intro 6143
dne 6144
mp 2492 2513 6145
intro 6146
= 2576 5
imp 6148 89
all 6149
imp 6150 89
= 1 308
= 5912 0
imp 6153 89
all 6154
imp 6155 89
spec 1909 142 2513
spec 2353 1 2513
= 127 51
imp 6159 2235
imp 284 1657
all 6161
all 6162
all 6163
= 1384 249
imp 6165 89
all 6166
imp 6167 89
+ 254 320
= 142 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
imp 6168 6174
imp 6175 89
= 1397 265
imp 6177 89
all 6178
imp 6179 89
+ 270 292
= 17 6181
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
imp 6180 6186
imp 6187 89
imp 6188 89
imp 6176 6189
imp 6190 89
imp 6191 89
imp 6164 6192
imp 6193 89
imp 6194 89
imp 278 6195
imp 6196 89
imp 6197 89
imp 262 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
* 17 1450
* 1512 5
+ 6213 6214
s 6215
+ 6216 1
= 6217 327
imp 6218 89
all 6219
imp 6220 89
+ 332 6215
= 292 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6221 6227
imp 6228 89
* 5 1450
+ 17 6230
s 6231
+ 6232 1
= 6233 346
imp 6234 89
all 6235
imp 6236 89
+ 351 6231
= 308 6238
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 6237 6243
imp 6244 89
imp 6245 89
imp 6229 6246
imp 6247 89
imp 317 6248
imp 301 6249
imp 284 6250
all 6251
all 6252
all 6253
= 3487 249
imp 6255 89
all 6256
imp 6257 89
+ 254 318
= 142 6259
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 6258 6264
imp 6265 89
imp 6266 1175
imp 6267 89
imp 6268 89
imp 6254 6269
imp 6270 89
imp 6271 89
imp 278 6272
imp 6273 89
imp 6274 89
imp 262 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
= 142 51
imp 6290 207
imp 6291 89
imp 6289 6292
imp 284 1487
all 6294
all 6295
all 6296
imp 6297 1178
imp 6298 89
imp 6299 89
imp 278 6300
imp 6301 89
imp 6302 89
imp 262 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6317 1201
all 6318
* 17 2593
+ 6320 1110
s 6321
+ 6322 1
= 6323 327
imp 6324 89
all 6325
imp 6326 89
+ 332 6321
= 292 6328
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 6327 6333
imp 6334 89
* 5 2593
+ 17 6336
s 6337
+ 6338 1
= 6339 346
imp 6340 89
all 6341
imp 6342 89
+ 351 6337
= 308 6344
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 6343 6349
imp 6350 89
imp 6351 89
imp 6335 6352
imp 6353 89
imp 317 6354
imp 301 6355
imp 284 6356
all 6357
all 6358
all 6359
imp 6360 1178
imp 6361 89
imp 6362 89
imp 278 6363
imp 6364 89
imp 6365 89
imp 262 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 1201
all 6381
all 6382
spec 1205 292 2513
spec 6383 285 6384
spec 6319 127 6385
spec 6293 17 6386
imp 5830 6250
all 6388
all 6389
all 6390
= 3487 5836
imp 6392 89
all 6393
imp 6394 89
+ 5841 318
= 142 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6395 6401
imp 6402 89
= 1384 5851
imp 6404 89
all 6405
imp 6406 89
+ 5856 320
= 17 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
imp 6407 6413
imp 6414 89
imp 6415 89
imp 6403 6416
imp 6417 89
imp 6418 89
imp 6391 6419
imp 6420 89
imp 6421 89
imp 278 6422
imp 6423 89
imp 6424 89
imp 262 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
subst 6439 308 0 2513 2513
mp 6212 6387 6440
mp 1921 2513 2513
intro 6442
intro 6443
mp 6160 6441 6444
intro 6445
dne 6446
subst 446 17 0 6447 2513
mp 2352 6158 6448
imp 1816 6250
all 6450
all 6451
all 6452
imp 6453 5951
imp 6454 89
imp 6455 89
imp 278 6456
imp 6457 89
imp 6458 89
imp 262 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6473 5925
imp 3289 1487
all 6475
all 6476
all 6477
imp 6478 6000
imp 6479 89
imp 6480 89
imp 278 6481
imp 6482 89
imp 6483 89
imp 262 6484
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
imp 6495 89
all 6496
imp 6497 89
imp 6498 6025
all 6499
* 1448 5
+ 6320 6501
s 6502
+ 6503 1
= 6504 327
imp 6505 89
all 6506
imp 6507 89
+ 332 6502
= 292 6509
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 6508 6514
imp 6515 89
imp 6516 6352
imp 6517 89
imp 317 6518
imp 301 6519
imp 918 6520
all 6521
all 6522
all 6523
imp 6524 1000
imp 6525 89
imp 6526 89
imp 278 6527
imp 6528 89
imp 6529 89
imp 262 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 136
all 6545
all 6546
= 247 318
imp 6548 89
all 6549
imp 6550 89
+ 2592 922
s 6552
+ 6553 1
= 6554 327
imp 6555 89
all 6556
imp 6557 89
+ 332 6552
= 292 6559
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
imp 6558 6564
imp 6565 89
imp 6566 2626
imp 6567 89
imp 317 6568
imp 301 6569
imp 918 6570
all 6571
all 6572
all 6573
imp 6574 1000
imp 6575 89
imp 6576 89
imp 278 6577
imp 6578 89
imp 6579 89
imp 262 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 136
all 6595
all 6596
all 6597
imp 6551 6598
spec 2411 292 2513
spec 6599 285 6600
mp 2416 6601 2513
spec 6547 142 6602
spec 6500 5 6603
spec 6474 1 6604
mp 2487 6605 2513
subst 5925 1 0 6449 6606
mp 6156 6157 6607
refl 142
law 6609
subst 6152 142 0 6608 6610
spec 102 308 2513
subst 6151 0 142 6611 6612
mp 2492 2513 6613
intro 6614
mp 2522 6147 6615
intro 6616
dne 6617
intro 6618
mp 2493 2513 6619
= 1718 17
imp 6621 89
all 6622
imp 6623 89
= 280 2635
imp 6625 89
all 6626
imp 6627 89
imp 6628 6250
all 6629
all 6630
all 6631
s 4812
* 6633 127
s 6634
= 1397 6635
imp 6636 89
all 6637
imp 6638 89
* 1 6635
+ 6640 292
= 142 6641
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 6639 6646
imp 6647 89
* 6633 5
s 6649
= 964 6650
imp 6651 89
all 6652
imp 6653 89
* 1 6650
+ 6655 285
= 17 6656
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 6654 6661
imp 6662 89
imp 6663 89
imp 6648 6664
imp 6665 89
imp 6666 89
imp 6632 6667
imp 6668 89
imp 6669 89
imp 278 6670
imp 6671 89
imp 6672 89
imp 262 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
* 1512 318
= 280 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 1487
all 6693
all 6694
all 6695
s 5890
* 6697 127
s 6698
= 1384 6699
imp 6700 89
all 6701
imp 6702 89
* 1 6699
+ 6704 320
= 142 6705
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
imp 6703 6710
imp 6711 89
* 6697 5
s 6713
= 981 6714
imp 6715 89
all 6716
imp 6717 89
* 1 6714
+ 6719 308
= 17 6720
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 6718 6725
imp 6726 89
imp 6727 89
imp 6712 6728
imp 6729 89
imp 6730 89
imp 6696 6731
imp 6732 89
imp 6733 89
imp 278 6734
imp 6735 89
imp 6736 89
imp 262 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
= 1359 5
imp 6752 89
all 6753
imp 6754 89
imp 6751 6755
= 280 4253
imp 6757 89
all 6758
imp 6759 89
imp 6760 6520
all 6761
all 6762
all 6763
* 1261 292
s 6765
* 6766 127
s 6767
= 964 6768
imp 6769 89
all 6770
imp 6771 89
* 1 6768
+ 6773 285
= 142 6774
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 6772 6779
imp 6780 89
* 6766 5
s 6782
= 981 6783
imp 6784 89
all 6785
imp 6786 89
* 1 6783
+ 6788 308
= 17 6789
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
imp 6787 6794
imp 6795 89
imp 6796 89
imp 6781 6797
imp 6798 89
imp 6799 89
imp 6764 6800
imp 6801 89
imp 6802 89
imp 278 6803
imp 6804 89
imp 6805 89
imp 262 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
= 2488 5
imp 6821 89
all 6822
imp 6823 89
imp 6820 6824
all 6825
* 1448 914
= 280 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 2630
all 6832
all 6833
all 6834
* 1259 292
s 6836
* 6837 127
s 6838
= 964 6839
imp 6840 89
all 6841
imp 6842 89
* 1 6839
+ 6844 285
= 142 6845
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 6843 6850
imp 6851 89
* 6837 5
s 6853
= 981 6854
imp 6855 89
all 6856
imp 6857 89
* 1 6854
+ 6859 308
= 17 6860
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
imp 6858 6865
imp 6866 89
imp 6867 89
imp 6852 6868
imp 6869 89
imp 6870 89
imp 6835 6871
imp 6872 89
imp 6873 89
imp 278 6874
imp 6875 89
imp 6876 89
imp 262 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 6891 6151
all 6892
all 6893
imp 3289 6250
all 6895
all 6896
all 6897
= 3487 3316
imp 6899 89
all 6900
imp 6901 89
+ 3321 318
= 142 6903
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
imp 6902 6908
imp 6909 89
= 1384 3331
imp 6911 89
all 6912
imp 6913 89
+ 3336 320
= 17 6915
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 6914 6920
imp 6921 89
imp 6922 89
imp 6910 6923
imp 6924 89
imp 6925 89
imp 6898 6926
imp 6927 89
imp 6928 89
imp 278 6929
imp 6930 89
imp 6931 89
imp 262 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 3443 1487
all 6947
all 6948
all 6949
+ 1021 1
= 6951 3490
imp 6952 89
all 6953
imp 6954 89
+ 3495 914
= 142 6956
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
imp 6955 6961
imp 6962 89
= 981 3505
imp 6964 89
all 6965
imp 6966 89
+ 3510 308
= 17 6968
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 6967 6973
imp 6974 89
imp 6975 89
imp 6963 6976
imp 6977 89
imp 6978 89
imp 6950 6979
imp 6980 89
imp 6981 89
imp 278 6982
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
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
* 2593 914
= 280 7000
imp 7001 89
all 7002
imp 7003 89
imp 7004 2734
all 7005
all 7006
all 7007
* 1512 292
s 7009
* 7010 127
s 7011
= 964 7012
imp 7013 89
all 7014
imp 7015 89
* 1 7012
+ 7017 285
= 142 7018
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
imp 7016 7023
imp 7024 89
* 7010 5
s 7026
= 981 7027
imp 7028 89
all 7029
imp 7030 89
* 1 7027
+ 7032 308
= 17 7033
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 7031 7038
imp 7039 89
imp 7040 89
imp 7025 7041
imp 7042 89
imp 7043 89
imp 7008 7044
imp 7045 89
imp 7046 89
imp 278 7047
imp 7048 89
imp 7049 89
imp 262 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7064 1722
all 7065
all 7066
all 7067
imp 6999 7068
imp 3624 6520
all 7070
all 7071
all 7072
= 964 3669
imp 7074 89
all 7075
imp 7076 89
+ 3674 285
= 142 7078
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 7077 7083
imp 7084 89
= 981 3684
imp 7086 89
all 7087
imp 7088 89
+ 3689 308
= 17 7090
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 7089 7095
imp 7096 89
imp 7097 89
imp 7085 7098
imp 7099 89
imp 7100 89
imp 7073 7101
imp 7102 89
imp 7103 89
imp 278 7104
imp 7105 89
imp 7106 89
imp 262 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
* 2591 914
= 280 7122
imp 7123 89
all 7124
imp 7125 89
imp 7126 2866
all 7127
all 7128
all 7129
* 1450 292
s 7131
* 7132 127
s 7133
= 964 7134
imp 7135 89
all 7136
imp 7137 89
* 1 7134
+ 7139 285
= 142 7140
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
imp 7138 7145
imp 7146 89
* 7132 5
s 7148
= 981 7149
imp 7150 89
all 7151
imp 7152 89
* 1 7149
+ 7154 308
= 17 7155
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 7153 7160
imp 7161 89
imp 7162 89
imp 7147 7163
imp 7164 89
imp 7165 89
imp 7130 7166
imp 7167 89
imp 7168 89
imp 278 7169
imp 7170 89
imp 7171 89
imp 262 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
imp 7186 1722
all 7187
all 7188
all 7189
imp 7121 7190
all 7191
imp 918 2630
all 7193
all 7194
all 7195
imp 7196 1000
imp 7197 89
imp 7198 89
imp 278 7199
imp 7200 89
imp 7201 89
imp 262 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 1619 2934
all 7217
all 7218
all 7219
imp 7220 1697
imp 7221 89
imp 7222 89
imp 278 7223
imp 7224 89
imp 7225 89
imp 262 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 7240 1722
all 7241
all 7242
all 7243
imp 7216 7244
all 7245
all 7246
+ 2697 922
s 7248
+ 7249 1
= 7250 327
imp 7251 89
all 7252
imp 7253 89
+ 332 7248
= 292 7255
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
imp 7254 7260
imp 7261 89
imp 7262 2730
imp 7263 89
imp 317 7264
imp 301 7265
imp 918 7266
all 7267
all 7268
all 7269
imp 7270 1000
imp 7271 89
imp 7272 89
imp 278 7273
imp 7274 89
imp 7275 89
imp 262 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
+ 2966 1621
s 7291
+ 7292 1
= 7293 327
imp 7294 89
all 7295
imp 7296 89
+ 332 7291
= 292 7298
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 7297 7303
imp 7304 89
imp 7305 2998
imp 7306 89
imp 317 7307
imp 301 7308
imp 1619 7309
all 7310
all 7311
all 7312
imp 7313 1697
imp 7314 89
imp 7315 89
imp 278 7316
imp 7317 89
imp 7318 89
imp 262 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7333 1722
all 7334
all 7335
all 7336
imp 7290 7337
all 7338
all 7339
all 7340
spec 1731 320 2513
spec 7341 292 7342
spec 7247 285 7343
spec 7192 142 7344
spec 7069 127 7345
mp 6946 7346 2513
spec 6894 1 7347
spec 6826 17 7348
spec 6756 5 7349
imp 5830 1487
all 7351
all 7352
all 7353
= 1384 5836
imp 7355 89
all 7356
imp 7357 89
+ 5841 320
= 142 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
imp 7358 7364
imp 7365 89
= 1397 5851
imp 7367 89
all 7368
imp 7369 89
+ 5856 292
= 17 7371
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 7370 7376
imp 7377 89
imp 7378 89
imp 7366 7379
imp 7380 89
imp 7381 89
imp 7354 7382
imp 7383 89
imp 7384 89
imp 278 7385
imp 7386 89
imp 7387 89
imp 262 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
= 1 2527
refl 2488
law 7404
subst 7403 2488 308 2513 7405
subst 7402 308 2488 7406 2513
mp 6687 7350 7407
mp 6624 2513 7408
intro 7409
gen 7410
mp 2491 2513 7411
intro 7412
dne 7413
intro 7414
mp 2494 6620 7415
intro 7416
intro 7417
intro 7418
intro 7419
intro 7420
gen 7421
gen 7422
gen 7423
gen 7424
gen 7425
gen 7426
gen 7427
gen 7428
mp 2509 2520 7429
intro 7430
imp 1254 1882
all 7432
all 7433
imp 2408 7434
all 7435
imp 1198 112
all 7437
all 7438
ind 2408
spec 112 1 2513
intro 7441
gen 7442
gen 7443
mp 7439 7440 7444
= 280 3314
imp 7446 89
all 7447
imp 7448 89
* 17 1261
* 919 5
+ 7450 7451
s 7452
+ 7453 1
= 7454 327
imp 7455 89
all 7456
imp 7457 89
+ 332 7452
= 292 7459
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 7458 7464
imp 7465 89
* 5 1261
+ 17 7467
s 7468
+ 7469 1
= 7470 346
imp 7471 89
all 7472
imp 7473 89
+ 351 7468
= 308 7475
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 7474 7480
imp 7481 89
imp 7482 89
imp 7466 7483
imp 7484 89
imp 317 7485
imp 301 7486
imp 7449 7487
all 7488
all 7489
all 7490
s 1383
* 7492 127
s 7493
= 1397 7494
imp 7495 89
all 7496
imp 7497 89
* 1 7494
+ 7499 292
= 142 7500
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 7498 7505
imp 7506 89
* 7492 5
s 7508
= 981 7509
imp 7510 89
all 7511
imp 7512 89
* 1 7509
+ 7514 308
= 17 7515
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 7513 7520
imp 7521 89
imp 7522 89
imp 7507 7523
imp 7524 89
imp 7525 89
imp 7491 7526
imp 7527 89
imp 7528 89
imp 278 7529
imp 7530 89
imp 7531 89
imp 262 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
+ 6087 2488
= 142 7547
* 1 292
+ 5 7549
= 17 7550
imp 7551 89
imp 7548 7552
imp 7553 89
imp 7554 89
imp 1874 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7546 7563
= 280 3488
imp 7565 89
all 7566
imp 7567 89
imp 7568 1298
all 7569
all 7570
all 7571
s 1303
* 7573 127
s 7574
= 964 7575
imp 7576 89
all 7577
imp 7578 89
* 1 7575
+ 7580 285
= 142 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7579 7586
imp 7587 89
* 7573 5
s 7589
= 981 7590
imp 7591 89
all 7592
imp 7593 89
* 1 7590
+ 7595 308
= 17 7596
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
imp 7594 7601
imp 7602 89
imp 7603 89
imp 7588 7604
imp 7605 89
imp 7606 89
imp 7572 7607
imp 7608 89
imp 7609 89
imp 278 7610
imp 7611 89
imp 7612 89
imp 262 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 6898 6000
imp 7628 89
imp 7629 89
imp 278 7630
imp 7631 89
imp 7632 89
imp 262 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
* 5 320
+ 7648 2576
= 127 7649
+ 5 6097
= 17 7651
imp 7652 89
imp 7650 7653
imp 7654 89
imp 7655 89
imp 7647 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 7627 7664
all 7665
imp 1025 1657
all 7667
all 7668
all 7669
imp 7670 1234
imp 7671 89
imp 7672 89
imp 278 7673
imp 7674 89
imp 7675 89
imp 262 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 1491 1337
imp 7691 89
imp 7692 89
imp 278 7693
imp 7694 89
imp 7695 89
imp 262 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
+ 341 2581
= 127 7711
* 1 318
+ 5 7713
= 17 7714
imp 7715 89
imp 7712 7716
imp 7717 89
imp 7718 89
imp 7710 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 7690 7727
all 7728
all 7729
+ 6213 922
s 7731
+ 7732 1
= 7733 327
imp 7734 89
all 7735
imp 7736 89
+ 332 7731
= 292 7738
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 7737 7743
imp 7744 89
imp 7745 6246
imp 7746 89
imp 317 7747
imp 301 7748
imp 1025 7749
all 7750
all 7751
all 7752
imp 7753 1234
imp 7754 89
imp 7755 89
imp 278 7756
imp 7757 89
imp 7758 89
imp 262 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
+ 6320 1262
s 7774
+ 7775 1
= 7776 327
imp 7777 89
all 7778
imp 7779 89
+ 332 7774
= 292 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7780 7786
imp 7787 89
imp 7788 6352
imp 7789 89
imp 317 7790
imp 301 7791
imp 1258 7792
all 7793
all 7794
all 7795
imp 7796 1337
imp 7797 89
imp 7798 89
imp 278 7799
imp 7800 89
imp 7801 89
imp 262 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
* 5 914
+ 7817 1359
= 127 7818
* 1 914
+ 5 7820
= 17 7821
imp 7822 89
imp 7819 7823
imp 7824 89
imp 7825 89
imp 7816 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7773 7834
all 7835
all 7836
all 7837
spec 1381 142 2513
spec 7838 127 7839
spec 7730 17 7840
spec 7666 5 7841
spec 7564 1 7842
mp 1254 7843 2513
= 981 127
imp 7845 89
all 7846
imp 7847 89
= 964 5
imp 7849 89
all 7850
imp 7851 89
refl 17
law 7853
subst 1922 17 1363 2513 7854
+ 17 6087
= 7 7856
imp 7857 89
all 7858
imp 7859 89
= 981 6
imp 7861 89
all 7862
imp 7863 89
= 964 183
imp 7865 89
all 7866
imp 7867 89
imp 201 7852
imp 7868 7869
= 1397 17
imp 7871 89
all 7872
imp 7873 89
= 1397 5
imp 7875 89
all 7876
imp 7877 89
imp 123 7878
imp 7874 7879
all 7880
spec 140 732 2513
spec 7881 208 7882
spec 7870 1363 7883
= 964 6
imp 7885 89
all 7886
imp 7887 89
imp 5925 7888
spec 190 142 2513
spec 7889 1 7890
imp 1820 5951
imp 7892 89
imp 7893 89
imp 278 7894
imp 7895 89
imp 7896 89
imp 262 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 7911 5925
imp 7647 6025
all 7913
spec 7914 5 2513
spec 7912 1 7915
mp 1357 7916 2513
mp 5916 7891 7917
mp 7864 7884 7918
* 17 292
* 285 5
+ 7920 7921
= 184 7922
imp 7923 89
all 7924
imp 7925 89
imp 7860 89
imp 7926 7927
= 247 292
imp 7929 89
all 7930
imp 7931 89
* 127 320
+ 7933 2527
= 280 7934
imp 7935 89
all 7936
imp 7937 89
+ 127 7648
= 7 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 7938 7944
imp 7945 89
imp 7911 7946
imp 2416 7947
= 184 322
imp 7949 89
all 7950
imp 7951 89
= 7 342
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
imp 7952 7957
imp 7958 89
imp 7647 7959
imp 6551 7960
all 7961
= 247 914
imp 7963 89
all 7964
imp 7965 89
imp 918 1487
all 7967
all 7968
all 7969
imp 7970 1000
imp 7971 89
imp 7972 89
imp 278 7973
imp 7974 89
imp 7975 89
imp 262 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
* 17 914
* 318 5
+ 7991 7992
= 184 7993
imp 7994 89
all 7995
imp 7996 89
+ 17 7817
= 7 7998
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
imp 7997 8003
imp 8004 89
imp 7990 8005
imp 7966 8006
all 8007
all 8008
= 247 921
imp 8010 89
all 8011
imp 8012 89
+ 6320 922
s 8014
+ 8015 1
= 8016 327
imp 8017 89
all 8018
imp 8019 89
+ 332 8014
= 292 8021
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
imp 8020 8026
imp 8027 89
imp 8028 6352
imp 8029 89
imp 317 8030
imp 301 8031
imp 918 8032
all 8033
all 8034
all 8035
imp 8036 1000
imp 8037 89
imp 8038 89
imp 278 8039
imp 8040 89
imp 8041 89
imp 262 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
+ 1109 1763
= 184 8057
imp 8058 89
all 8059
imp 8060 89
= 7 1127
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
imp 8061 8066
imp 8067 89
imp 8056 8068
imp 8013 8069
all 8070
all 8071
all 8072
spec 1783 285 2513
spec 8073 308 8074
spec 8009 142 8075
spec 7962 5 8076
spec 7948 1 8077
mp 7932 8078 2513
mp 1357 8079 2513
mp 7860 2513 2513
intro 8081
intro 8082
mp 7928 8080 8083
intro 8084
dne 8085
mp 7860 7919 8086
subst 7852 1363 17 7855 8087
intro 8088
mp 1364 2513 2513
intro 8090
intro 8091
mp 1366 2513 8092
intro 8093
dne 8094
mp 1364 8089 8095
intro 8096
mp 1361 2513 2513
intro 8098
intro 8099
mp 1366 2513 8100
intro 8101
dne 8102
mp 1361 8097 8103
intro 8104
mp 1367 2513 2513
intro 8106
intro 8107
mp 1369 2513 8108
intro 8109
dne 8110
mp 1367 8105 8111
intro 8112
mp 1357 2513 2513
intro 8114
intro 8115
mp 1369 2513 8116
intro 8117
dne 8118
mp 1357 8113 8119
intro 8120
mp 1370 8121 2513
mp 7848 2513 8122
intro 8123
gen 8124
mp 1372 2513 8125
intro 8126
dne 8127
mp 1878 2513 8128
intro 8129
gen 8130
mp 1375 7844 8131
intro 8132
dne 8133
intro 8134
gen 8135
gen 8136
intro 8137
gen 8138
mp 7436 7445 8139
intro 8140
gen 8141
gen 8142
mp 2412 7431 8143
intro 8144
* 17 17
* 142 2361
+ 8147 51
= 8146 8148
imp 8149 2340
* 308 2361
+ 8151 51
= 516 8152
imp 8153 2290
all 8154
spec 2367 127 2513
spec 8155 5 8156
spec 8150 1 8157
imp 3275 7487
all 8159
all 8160
all 8161
* 1383 127
s 8163
= 1397 8164
imp 8165 89
all 8166
imp 8167 89
* 1 8164
+ 8169 292
= 142 8170
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 8168 8175
imp 8176 89
* 1383 5
s 8178
= 981 8179
imp 8180 89
all 8181
imp 8182 89
* 1 8179
+ 8184 308
= 17 8185
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
imp 8183 8190
imp 8191 89
imp 8192 89
imp 8177 8193
imp 8194 89
imp 8195 89
imp 8162 8196
imp 8197 89
imp 8198 89
imp 278 8199
imp 8200 89
imp 8201 89
imp 262 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 8216 8149
imp 1357 8153
all 8218
imp 918 1657
all 8220
all 8221
all 8222
imp 8223 1000
imp 8224 89
imp 8225 89
imp 278 8226
imp 8227 89
imp 8228 89
imp 262 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
* 285 2361
+ 8244 51
= 516 8245
imp 8243 8246
all 8247
all 8248
* 142 142
+ 127 51
= 8250 8251
* 308 308
= 8253 2387
imp 918 7749
all 8255
all 8256
all 8257
imp 8258 1000
imp 8259 89
imp 8260 89
imp 278 8261
imp 8262 89
imp 8263 89
imp 262 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8278 2391
all 8279
all 8280
all 8281
imp 8254 8282
spec 2397 142 2513
spec 8283 127 8284
mp 8252 8285 2513
spec 8249 17 8286
spec 8219 5 8287
spec 8217 1 8288
mp 1020 8289 2513
mp 2391 8158 8290
intro 8291
gen 8292
gen 8293
gen 8294
intro 8295
gen 8296
gen 8297
mp 2405 8145 8298
intro 8299
imp 1254 2391
all 8301
all 8302
imp 2394 8303
all 8304
imp 1198 2364
all 8306
all 8307
ind 2394
* 127 516
+ 8310 51
= 2361 8311
imp 284 958
all 8313
all 8314
all 8315
= 1397 249
imp 8317 89
all 8318
imp 8319 89
+ 254 292
= 142 8321
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
imp 8320 8326
imp 8327 89
imp 8328 1175
imp 8329 89
imp 8330 89
imp 8316 8331
imp 8332 89
imp 8333 89
imp 278 8334
imp 8335 89
imp 8336 89
imp 262 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
= 17 51
imp 8352 207
imp 8353 89
imp 8351 8354
imp 284 7487
all 8356
all 8357
all 8358
imp 8359 1178
imp 8360 89
imp 8361 89
imp 278 8362
imp 8363 89
imp 8364 89
imp 262 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
imp 8379 1201
all 8380
+ 1260 1110
s 8382
+ 8383 1
= 8384 327
imp 8385 89
all 8386
imp 8387 89
+ 332 8382
= 292 8389
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
imp 8388 8394
imp 8395 89
imp 8396 1294
imp 8397 89
imp 317 8398
imp 301 8399
imp 284 8400
all 8401
all 8402
all 8403
imp 8404 1178
imp 8405 89
imp 8406 89
imp 278 8407
imp 8408 89
imp 8409 89
imp 262 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
imp 8424 1201
all 8425
all 8426
spec 1205 127 2513
spec 8427 17 8428
spec 8381 5 8429
spec 8355 1 8430
mp 1198 8431 2513
mp 1199 2513 2513
intro 8433
intro 8434
mp 1200 8432 8435
intro 8436
dne 8437
refl 5
law 8439
subst 1942 5 51 8438 8440
* 51 51
= 8442 2390
mp 206 2513 2513
intro 8444
intro 8445
mp 1200 8432 8446
intro 8447
dne 8448
subst 6045 1 0 8449 6047
= 8442 1
* 0 0
* 17 8452
+ 8453 51
* 127 8452
+ 8455 51
= 1 8456
= 8456 1
+ 0 51
spec 3 51 2513
= 8456 2387
= 8455 1
* 17 0
mul0 17
law 8464
= 8455 416
mul0 0
law 8467
refl 8453
law 8469
subst 8466 8452 0 8468 8470
subst 8462 8463 0 8465 8471
refl 8454
law 8473
subst 8461 8453 0 8472 8474
subst 8458 8459 51 8460 8475
subst 8457 8454 51 8476 8474
spec 56 51 2513
subst 8451 51 8454 8477 8478
subst 8443 0 1 8450 8479
subst 8312 51 5 8441 8480
intro 8481
gen 8482
gen 8483
mp 8308 8309 8484
* 142 516
+ 8486 51
= 8146 8487
* 308 8146
+ 8489 51
= 2369 8490
* 285 2369
+ 8492 51
= 2361 8493
= 1 142
refl 127
law 8496
subst 8495 127 1360 2513 8497
* 7922 7922
= 8499 8245
* 285 285
+ 308 51
= 8501 8502
= 8146 8245
+ 7920 2488
* 8505 8505
+ 17 7549
* 8507 8507
* 285 8508
+ 8509 51
= 8506 8510
imp 8504 8511
imp 2419 8512
* 320 320
+ 292 51
= 8514 8515
* 292 2361
+ 8517 51
= 516 8518
* 7649 7649
* 7651 7651
* 292 8521
+ 8522 51
= 8520 8523
imp 8519 8524
imp 8516 8525
all 8526
* 318 318
= 8528 2370
+ 341 70
* 8530 8530
* 7714 7714
* 17 8532
+ 8533 51
= 8531 8534
imp 2364 8535
imp 8529 8536
all 8537
all 8538
spec 2385 285 2513
spec 8539 308 8540
spec 8527 5 8541
spec 8513 1 8542
mp 8503 8543 2513
imp 7911 8504
imp 7647 8519
all 8546
spec 8547 5 2513
spec 8545 1 8548
mp 1357 8549 2513
mp 8153 8544 8550
subst 8500 1363 17 7855 8551
subst 8494 1360 127 8498 8552
intro 8553
mp 1364 8554 8095
intro 8555
mp 1361 8556 8103
intro 8557
mp 1367 8558 8111
intro 8559
mp 1357 8560 8119
intro 8561
mp 1370 8562 2513
mp 8491 2513 8563
intro 8564
gen 8565
mp 1372 2513 8566
intro 8567
dne 8568
mp 8488 2513 8569
intro 8570
gen 8571
mp 1375 7844 8572
intro 8573
dne 8574
intro 8575
gen 8576
gen 8577
intro 8578
gen 8579
mp 8305 8485 8580
intro 8581
gen 8582
gen 8583
mp 2398 8300 8584
intro 8585
+ 2266 163
* 8587 8587
= 8588 1
* 2369 516
* 525 5
* 8591 1
* 246 8592
+ 8590 8593
* 8146 2361
+ 8594 8595
* 8250 8146
* 2131 17
* 8598 5
* 246 8599
+ 8597 8600
+ 8601 8590
= 8602 1
* 17 516
+ 8604 8593
* 17 2369
* 8606 2361
+ 8605 8607
+ 8608 51
* 127 8146
+ 8610 8600
* 127 8250
* 8612 516
+ 8611 8613
+ 8614 51
= 8615 1
* 1 8606
* 1 8617
* 5 2271
* 1 8619
* 5 4889
+ 8620 8621
+ 8620 8622
+ 8618 8623
+ 51 8624
+ 17 4921
* 8626 8626
* 127 8627
+ 8628 51
= 1 8629
= 8629 1
+ 8624 51
* 5 8612
* 5 8633
* 127 142
* 17 8635
* 5 8636
* 17 2271
+ 8637 8638
+ 8637 8639
+ 8634 8640
+ 8641 51
= 8642 1
+ 51 8623
+ 8618 8644
+ 8634 263
+ 8634 1
+ 51 8647
= 8646 8648
* 142 8253
* 17 8650
* 17 8651
+ 8652 8
+ 8652 1
+ 5 8654
= 8653 8655
all 8656
spec 34 8618 2513
spec 8657 51 8658
spec 8649 8623 8659
+ 8623 51
+ 8618 8661
+ 8640 51
+ 8634 8663
= 8664 8647
= 8663 1
+ 51 8622
+ 8620 8667
+ 8637 263
+ 8637 1
+ 51 8670
= 8669 8671
* 142 308
* 127 8673
* 17 8674
+ 8675 8
+ 8675 1
+ 5 8677
= 8676 8678
all 8679
spec 34 8620 2513
spec 8680 51 8681
spec 8672 8622 8682
+ 8622 51
+ 8620 8684
+ 8639 51
+ 8637 8686
= 8687 8670
= 8686 1
+ 51 8621
+ 8620 8690
spec 8672 8621 8682
+ 8621 51
+ 8620 8693
+ 8638 51
+ 8637 8695
= 8696 8670
+ 8638 1
+ 1 8638
= 8698 8699
spec 15 8621 2513
spec 8700 51 8701
refl 8694
law 8703
subst 8697 8693 8690 8702 8704
+ 8639 1
+ 8637 8698
= 8706 8707
+ 8675 5
+ 8709 1
= 8710 8676
all 8711
spec 23 8620 2513
spec 8712 8621 8713
spec 8708 51 8714
subst 8689 8694 8691 8705 8715
subst 8689 8691 8667 8692 8716
refl 8685
law 8718
subst 8688 8684 8667 8717 8719
+ 8640 1
+ 8637 8706
= 8721 8722
spec 8712 8622 8713
spec 8723 51 8724
subst 8666 8685 8668 8720 8725
subst 8666 8668 8644 8683 8726
refl 8662
law 8728
subst 8665 8661 8644 8727 8729
+ 8641 1
+ 8634 8721
= 8731 8732
+ 8652 5
+ 8734 1
= 8735 8653
all 8736
spec 23 8618 2513
spec 8737 8623 8738
spec 8733 51 8739
subst 8643 8662 8645 8730 8740
subst 8643 8645 8625 8660 8741
= 8629 2387
= 8628 1
* 1 2369
* 1 8745
* 1 2372
+ 8747 516
+ 8747 8748
+ 8746 8749
* 17 8750
* 5 8250
* 5 8752
* 5 2266
+ 8754 8146
+ 8754 8755
+ 8753 8756
* 127 8757
= 8758 1
* 17 8746
* 17 8749
+ 8760 8761
* 127 8753
* 127 8756
+ 8763 8764
= 8765 1
+ 8618 8761
+ 8634 8764
= 8768 8647
= 8764 1
* 17 8747
* 17 8748
+ 8771 8772
* 127 8754
* 127 8755
+ 8774 8775
= 8776 1
+ 8620 8772
+ 8637 8775
= 8779 8670
= 8775 1
+ 8771 8604
+ 8774 8610
= 8783 1
+ 8620 8604
+ 8637 8610
= 8786 8670
= 8610 1
* 5 69
* 17 525
= 8790 70
refl 8789
law 8792
subst 8791 69 4889 4913 8793
* 4889 5
* 2271 1
* 17 416
= 8796 8797
* 163 1
* 127 59
= 8799 8800
all 8801
spec 86 5 2513
spec 8802 17 8803
spec 8798 5 8804
* 69 5
* 525 17
* 1 17
= 8807 8808
refl 8806
law 8810
subst 8809 69 4889 4913 8811
= 1 8807
* 127 70
= 2226 8814
* 1763 1
* 142 59
= 8816 8817
all 8818
spec 86 17 2513
spec 8819 5 8820
spec 8815 5 8821
subst 8813 8806 8604 8822 8811
subst 8788 8806 8795 8812 8823
subst 8788 8795 8789 8805 8824
subst 8788 8789 8621 8794 8825
refl 8785
law 8827
subst 8787 8604 8621 8826 8828
+ 1 8610
= 8783 8830
= 8774 1
* 17 2372
* 1 8833
* 127 2266
* 5 8835
= 8836 59
= 8835 1
* 4889 127
spec 8798 127 8804
* 69 127
* 525 142
= 8842 4902
refl 8841
law 8844
subst 8843 69 4889 4913 8845
= 1 8842
spec 8815 127 8821
subst 8847 8841 8833 8848 8845
subst 8838 8841 8839 8846 8849
subst 8838 8839 8619 8840 8850
refl 8834
law 8852
subst 8837 8833 8619 8851 8853
* 8808 2372
* 2372 1
* 5 416
= 8856 8857
spec 86 1 2513
spec 85 17 8859
spec 8858 2372 8860
* 70 2372
* 163 2266
* 1 2266
= 8863 8864
spec 4911 1 4912
refl 8862
law 8867
subst 8865 70 8808 8866 8868
= 1 8863
spec 8819 1 8820
spec 8801 2372 8871
subst 8870 8862 8771 8872 8868
subst 8832 8862 8855 8869 8873
subst 8832 8855 8834 8861 8874
subst 8832 8834 8620 8854 8875
refl 8782
law 8877
subst 8831 8771 8620 8876 8878
subst 8784 8785 8622 8829 8879
+ 8754 1
* 127 8881
+ 8774 416
= 8882 8883
* 142 8
+ 1763 1718
= 8885 8886
all 8887
spec 74 17 2513
spec 8888 8747 8889
spec 8884 516 8890
subst 8781 8782 8622 8880 8891
refl 8778
law 8893
subst 8780 8772 8622 8892 8894
+ 1 8775
= 8776 8896
refl 8773
law 8898
subst 8897 8771 8620 8876 8899
subst 8777 8778 8623 8895 8900
spec 8884 8748 8890
subst 8770 8773 8623 8901 8902
refl 8767
law 8904
subst 8769 8761 8623 8903 8905
+ 1 8764
= 8765 8907
= 8763 1
* 17 8745
* 1 8910
* 127 8752
* 5 8912
= 8913 59
= 8912 1
* 8808 2369
spec 8858 2369 8860
* 70 2369
* 163 8250
* 1 8250
= 8919 8920
refl 8918
law 8922
subst 8921 70 8808 8866 8923
= 1 8919
spec 8801 2369 8871
subst 8925 8918 8910 8926 8923
subst 8915 8918 8916 8924 8927
subst 8915 8916 8617 8917 8928
refl 8911
law 8930
subst 8914 8910 8617 8929 8931
* 8808 8745
spec 8858 8745 8860
* 70 8745
* 163 8752
* 1 8752
= 8936 8937
refl 8935
law 8939
subst 8938 70 8808 8866 8940
= 1 8936
spec 8801 8745 8871
subst 8942 8935 8760 8943 8940
subst 8909 8935 8933 8941 8944
subst 8909 8933 8911 8934 8945
subst 8909 8911 8618 8932 8946
refl 8762
law 8948
subst 8908 8760 8618 8947 8949
subst 8766 8767 8624 8906 8950
+ 8753 1
* 127 8952
+ 8763 416
= 8953 8954
spec 8888 8746 8889
spec 8955 8749 8956
subst 8759 8762 8624 8951 8957
= 8628 416
= 8627 1
+ 2375 5
* 8961 8961
+ 4921 17
* 8963 8963
= 8964 1
+ 8746 8747
+ 8966 8748
+ 8753 8754
+ 8968 1
+ 8753 8881
= 8969 8970
* 17 8253
* 17 8972
+ 8973 5
+ 8974 1
+ 8973 8
= 8975 8976
all 8977
spec 23 8746 2513
spec 8978 8747 8979
spec 8971 8748 8980
* 2375 8961
* 5 8961
+ 8982 8983
* 4921 8963
* 17 8963
+ 8985 8986
= 8987 1
+ 8966 8983
+ 8968 8986
= 8990 8969
= 8986 1
* 5 2375
+ 8993 516
* 17 4921
+ 8995 8146
+ 1 8146
= 8996 8997
= 8995 1
* 64 127
* 4889 1
* 5 70
= 9001 9002
spec 85 5 8859
spec 9003 127 9004
* 59 127
* 69 142
= 9007 4902
= 70 8808
spec 66 5 2513
spec 9009 1 9010
refl 9006
law 9012
subst 9008 59 64 9011 9013
= 1 9007
spec 8802 1 8803
spec 84 127 9016
subst 9015 9006 8993 9017 9013
subst 8999 9006 9000 9014 9018
subst 8999 9000 8747 9005 9019
refl 8994
law 9021
subst 8998 8993 8747 9020 9022
* 17 4923
+ 8995 70
= 9024 9025
* 127 8
+ 163 416
= 9027 9028
all 9029
spec 74 5 2513
spec 9030 2375 9031
spec 9026 5 9032
subst 8992 8994 8748 9023 9033
refl 8989
law 9035
subst 8991 8983 8748 9034 9036
+ 1 8986
= 8987 9038
= 8985 1
* 2375 2375
* 2375 5
+ 9041 9042
* 4921 4921
* 4921 17
+ 9044 9045
= 9046 1
+ 8746 9042
+ 8753 9045
= 9049 8952
= 9045 1
* 1 163
* 5 161
= 9053 59
spec 4903 5 4904
refl 9052
law 9056
subst 9054 163 2372 9055 9057
* 4921 1
* 5 1718
= 9059 9060
spec 85 127 8859
spec 9061 5 9062
subst 9051 9052 8747 9058 9063
refl 9048
law 9065
subst 9050 9042 8747 9064 9066
+ 1 9045
= 9046 9068
= 9044 1
* 127 2375
* 1 9071
* 142 4921
* 5 9073
= 9074 59
= 9073 1
* 2375 127
spec 9061 127 9062
* 416 127
* 1763 142
= 9080 4902
refl 9079
law 9082
subst 9081 416 2375 4905 9083
= 1 9080
* 2005 1
* 308 59
= 9086 9087
all 9088
spec 86 127 2513
spec 9089 1 9090
spec 8818 127 9091
subst 9085 9079 9071 9092 9083
subst 9076 9079 9077 9084 9093
subst 9076 9077 8745 9078 9094
refl 9072
law 9096
subst 9075 9071 8745 9095 9097
spec 9061 2375 9062
subst 9070 9072 8746 9098 9099
refl 9043
law 9101
subst 9069 9041 8746 9100 9102
subst 9047 9048 8966 9067 9103
* 4921 4923
+ 9044 9059
= 9105 9106
* 1762 8
* 1762 5
* 1762 1
+ 9109 9110
= 9108 9111
all 9112
spec 74 2375 2513
spec 9113 2375 9114
spec 9107 5 9115
subst 9040 9043 8966 9104 9116
refl 8984
law 9118
subst 9039 8982 8966 9117 9119
subst 8988 8989 8967 9037 9120
* 8963 1
+ 9059 70
= 9122 9123
+ 1762 5
* 9125 1
+ 9110 59
= 9126 9127
all 9128
spec 80 2375 2513
spec 9129 5 9130
spec 9124 8961 9131
subst 8965 8984 8967 9121 9132
subst 8965 8967 8750 8981 9133
* 8961 2376
* 8963 8626
= 9136 9122
= 25 42
spec 15 5 2513
spec 9138 2375 9139
refl 9135
law 9141
subst 9137 2376 8961 9140 9142
* 1 8626
= 8627 9144
refl 2377
law 9146
subst 9145 2376 8961 9140 9147
subst 8960 9135 8962 9143 9148
subst 8960 8962 8750 9134 9149
refl 2378
law 9151
subst 8959 2377 8750 9150 9152
subst 8744 8751 8624 8958 9153
refl 2379
law 9155
subst 8743 2378 8624 9154 9156
subst 8631 8632 8625 8742 9157
subst 8630 2379 8625 9158 9156
= 8615 2387
= 8614 1
+ 8623 8618
+ 8640 8634
= 9163 1
+ 8618 8622
+ 8620 9165
+ 8637 8647
+ 8634 8670
= 9167 9168
spec 8680 8618 8681
spec 9169 8622 9170
+ 8622 8618
+ 8620 9172
+ 8639 8634
+ 8637 9174
= 9175 8670
= 9174 1
+ 8618 8621
+ 8620 9178
spec 9169 8621 9170
+ 8621 8618
+ 8620 9181
+ 8638 8634
+ 8637 9183
= 9184 8670
spec 8700 8618 8701
refl 9182
law 9187
subst 9185 9181 9178 9186 9188
spec 8708 8618 8714
subst 9177 9182 9179 9189 9190
subst 9177 9179 9165 9180 9191
refl 9173
law 9193
subst 9176 9172 9165 9192 9194
spec 8723 8618 8724
subst 9164 9173 9166 9195 9196
subst 9164 9166 8624 9171 9197
+ 8623 8607
+ 8640 8613
= 9200 8721
= 8613 1
* 2369 2361
* 17 9203
* 8250 516
* 127 9205
= 9206 416
= 9205 1
* 1 2375
* 127 9209
* 5 4921
* 142 9211
= 9212 1
* 416 2375
* 1763 4921
* 1 4921
= 9215 9216
refl 9214
law 9218
subst 9217 416 2375 4905 9219
= 1 9215
spec 8818 2375 9091
subst 9221 9214 9210 9222 9219
subst 9213 9214 9041 9220 9223
subst 9213 9041 9072 9099 9224
subst 9213 9072 8746 9098 9225
* 127 2389
* 142 8486
= 9228 1718
= 8486 1
* 1 416
* 5 1763
= 9232 59
refl 9231
law 9234
subst 9233 416 2375 4905 9235
* 2375 1
spec 9061 1 9062
* 416 1
* 1763 5
= 9240 64
refl 9239
law 9242
subst 9241 416 2375 4905 9243
= 1 9240
spec 8818 1 9091
subst 9245 9239 2389 9246 9243
subst 9230 9239 9237 9244 9247
subst 9230 9237 9231 9238 9248
subst 9230 9231 9209 9236 9249
refl 9227
law 9251
subst 9229 2389 9209 9250 9252
* 8250 1
* 142 1718
= 9254 9255
spec 9089 127 9090
spec 9256 2361 9257
subst 9208 9227 9210 9253 9258
subst 9208 9210 8746 9226 9259
refl 9204
law 9261
subst 9207 9203 8746 9260 9262
* 8612 1
* 127 9254
= 9264 9265
spec 8819 2369 8820
spec 9266 2361 9267
subst 9202 9204 8760 9263 9268
subst 9202 8760 8618 8947 9269
refl 9199
law 9271
subst 9201 8607 8618 9270 9272
+ 1 8613
= 8614 9274
= 8611 1
+ 8620 8620
+ 8621 9277
+ 8637 8637
+ 8638 9279
= 9280 1
+ 8621 8620
+ 8620 9282
+ 8638 8637
+ 8637 9284
= 9285 8670
spec 8700 8620 8701
refl 9283
law 9288
subst 9286 9282 8622 9287 9289
+ 8638 8670
= 9291 8707
* 127 8635
+ 9293 8
+ 9293 1
+ 5 9295
= 9294 9296
all 9297
spec 34 8621 2513
spec 9298 8620 9299
spec 9292 8620 9300
subst 9281 9283 8623 9290 9301
+ 8621 8593
+ 8638 8600
= 9304 8698
= 8600 1
+ 51 51
* 9307 8620
* 9307 8637
= 9309 1
* 51 8620
+ 9311 9311
* 51 8637
+ 9313 9313
= 9314 1
+ 8620 9311
+ 8637 9313
= 9317 8670
spec 56 8620 2513
refl 9316
law 9320
subst 9318 9311 8620 9319 9321
+ 1 9313
= 9314 9323
refl 9312
law 9325
subst 9324 9311 8620 9319 9326
subst 9315 9316 9277 9322 9327
* 9307 1
+ 55 55
= 9329 9330
+ 51 5
* 9332 1
+ 55 59
= 9333 9334
all 9335
spec 80 51 2513
spec 9336 51 9337
spec 9331 8620 9338
subst 9310 9312 9277 9328 9339
* 9307 8592
* 9307 8599
= 9342 9329
= 8599 1
* 8619 1
* 8636 5
= 9346 1
* 1 2271
* 5 9348
* 5 8635
* 17 9350
= 9351 1
* 64 2271
spec 9003 2271 9004
* 59 2271
* 69 8635
* 1 8635
= 9356 9357
refl 9355
law 9359
subst 9358 59 64 9011 9360
= 1 9356
spec 84 2271 9016
subst 9362 9355 9349 9363 9360
subst 9352 9355 9353 9361 9364
subst 9352 9353 8620 9354 9365
* 5 8796
* 8635 5
* 17 9368
= 9369 70
= 9368 1
* 17 2375
* 127 4921
= 9373 1
* 8808 127
spec 8858 127 8860
* 70 127
* 163 142
= 9378 4902
refl 9377
law 9380
subst 9379 70 8808 8866 9381
= 1 9378
spec 8801 127 8871
subst 9383 9377 9372 9384 9381
subst 9374 9377 9375 9382 9385
subst 9374 9375 9348 9376 9386
* 127 1763
= 9388 416
refl 8797
law 9390
subst 9389 416 2375 4905 9391
* 8635 1
* 127 1718
= 9393 9394
spec 8819 127 8820
spec 9395 1 9396
subst 9371 8797 9372 9392 9397
subst 9371 9372 9348 9387 9398
refl 9367
law 9400
subst 9370 8796 9348 9399 9401
* 8636 1
* 17 9393
= 9403 9404
spec 8802 2271 8803
spec 9405 1 9406
subst 9347 9367 9349 9402 9407
subst 9347 9349 8620 9366 9408
= 8599 64
= 8598 1
* 2271 5
* 8635 17
= 9413 1
* 17 163
* 127 161
= 9416 416
refl 9415
law 9418
subst 9417 163 2372 9055 9419
spec 9395 5 9396
subst 9414 9415 8833 9420 9421
subst 9414 8833 8619 8851 9422
= 8598 8808
spec 4903 17 4904
refl 8591
law 9426
subst 9424 525 2271 9425 9427
subst 9411 9412 8619 9423 9428
refl 8592
law 9430
subst 9410 8591 8619 9429 9431
subst 9344 9345 8620 9409 9432
refl 9341
law 9434
subst 9343 8592 8620 9433 9435
* 1 8599
= 8600 9437
= 1 9307
= 9307 1
+ 51 0
s 9441
= 9442 208
add0 51
law 9444
refl 9442
law 9446
subst 9443 9441 51 9445 9447
addS 51 0
law 9449
subst 9440 9442 246 9448 9450
refl 9307
law 9452
subst 9439 9307 246 9451 9453
refl 8593
law 9455
subst 9438 246 9307 9454 9456
subst 9306 9341 9308 9436 9457
subst 9306 9308 9277 9340 9458
refl 9303
law 9460
subst 9305 8593 9277 9459 9461
+ 1 8600
= 8611 9463
refl 8605
law 9465
subst 9464 8604 8621 8826 9466
subst 9276 9303 9278 9462 9467
subst 9276 9278 8623 9302 9468
refl 8608
law 9470
subst 9275 8605 8623 9469 9471
subst 9161 9199 9162 9273 9472
subst 9161 9162 8624 9198 9473
refl 8609
law 9475
subst 9160 8608 8624 9474 9476
subst 8616 8632 8625 8742 9477
subst 8616 8625 2379 9159 9478
* 1 8146
+ 9480 8600
+ 9481 8590
* 416 516
+ 8611 9483
+ 9484 51
= 9482 9485
= 1 8250
refl 2369
law 9488
subst 9487 2369 2370 2513 9489
* 8251 1
+ 9491 8600
+ 9492 8590
+ 416 8600
* 127 8251
* 9495 516
+ 9494 9496
+ 9497 51
= 9493 9498
= 1 8146
refl 516
law 9501
subst 9500 516 2363 2513 9502
* 8251 8311
+ 9504 8600
+ 9505 8590
= 9506 1
* 1 8808
* 1 9480
+ 8620 17
+ 8620 9510
+ 9509 9511
+ 9509 9512
+ 9508 9513
+ 51 9514
* 17 2363
+ 9516 8593
* 17 2370
* 9518 2361
+ 9517 9519
+ 9520 51
* 127 8311
+ 9522 8600
+ 9523 9496
+ 9524 51
= 1 9525
= 9525 1
+ 9514 51
* 5 2372
* 5 2369
* 5 9530
+ 8637 127
+ 8637 9532
+ 9531 9533
+ 9531 9534
+ 9529 9535
+ 9536 51
= 9537 1
+ 51 9513
+ 9508 9539
+ 9529 263
+ 9529 1
+ 51 9542
= 9541 9543
* 17 2266
+ 9545 8
+ 9545 1
+ 5 9547
= 9546 9548
all 9549
spec 34 9508 2513
spec 9550 51 9551
spec 9544 9513 9552
+ 9513 51
+ 9508 9554
+ 9535 51
+ 9529 9556
= 9557 9542
= 9556 1
+ 51 9512
+ 9509 9560
+ 9531 263
+ 9531 1
+ 51 9563
= 9562 9564
* 17 8250
* 17 9566
+ 9567 8
+ 9567 1
+ 5 9569
= 9568 9570
all 9571
spec 34 9509 2513
spec 9572 51 9573
spec 9565 9512 9574
+ 9512 51
+ 9509 9576
+ 9534 51
+ 9531 9578
= 9579 9563
= 9578 1
+ 51 9511
+ 9509 9582
spec 9565 9511 9574
+ 9511 51
+ 9509 9585
+ 9533 51
+ 9531 9587
= 9588 9563
= 9587 1
+ 51 9510
+ 8620 9591
spec 8672 9510 8682
+ 9510 51
+ 8620 9594
+ 9532 51
+ 8637 9596
= 9597 8670
= 9596 1
+ 51 17
+ 8620 9600
spec 8672 17 8682
+ 8620 2370
+ 8637 8251
= 9604 8670
+ 1 127
= 128 9606
spec 15 17 2513
spec 9607 51 9608
refl 9603
law 9610
subst 9605 2370 9600 9609 9611
+ 9532 1
+ 8637 128
= 9613 9614
spec 8712 17 8713
spec 9615 51 9616
subst 9599 9603 9601 9612 9617
subst 9599 9601 9591 9602 9618
refl 9595
law 9620
subst 9598 9594 9591 9619 9621
+ 9533 1
+ 8637 9613
= 9623 9624
spec 8712 9510 8713
spec 9625 51 9626
subst 9590 9595 9592 9622 9627
subst 9590 9592 9582 9593 9628
refl 9586
law 9630
subst 9589 9585 9582 9629 9631
+ 9534 1
+ 9531 9623
= 9633 9634
+ 9567 5
+ 9636 1
= 9637 9568
all 9638
spec 23 9509 2513
spec 9639 9511 9640
spec 9635 51 9641
subst 9581 9586 9583 9632 9642
subst 9581 9583 9560 9584 9643
refl 9577
law 9645
subst 9580 9576 9560 9644 9646
+ 9535 1
+ 9531 9633
= 9648 9649
spec 9639 9512 9640
spec 9650 51 9651
subst 9559 9577 9561 9647 9652
subst 9559 9561 9539 9575 9653
refl 9555
law 9655
subst 9558 9554 9539 9654 9656
+ 9536 1
+ 9529 9648
= 9658 9659
+ 9545 5
+ 9661 1
= 9662 9546
all 9663
spec 23 9508 2513
spec 9664 9513 9665
spec 9660 51 9666
subst 9538 9555 9540 9657 9667
subst 9538 9540 9515 9553 9668
= 9525 2387
= 9524 1
+ 9508 9509
+ 9512 9672
+ 9529 9531
+ 9534 9674
= 9675 1
+ 9508 9512
+ 9509 9677
+ 9531 9542
+ 9529 9563
= 9679 9680
spec 9572 9508 9573
spec 9681 9512 9682
+ 9511 9672
+ 9509 9684
+ 9533 9674
+ 9531 9686
= 9687 9563
= 9686 1
+ 9509 9510
+ 9508 9690
+ 8620 9691
+ 9531 9532
+ 9529 9693
+ 8637 9694
= 9695 1
+ 8620 9690
+ 9508 9697
+ 8637 9693
+ 9529 9699
= 9700 9542
+ 8637 9563
+ 9531 8670
= 9702 9703
spec 8680 9509 8681
spec 9704 9510 9705
refl 9698
law 9707
subst 9701 9697 9512 9706 9708
+ 8637 9542
+ 9529 8670
= 9710 9711
spec 8680 9508 8681
spec 9712 9690 9713
subst 9696 9698 9677 9709 9714
+ 9510 9672
+ 8620 9716
+ 9532 9674
+ 8637 9718
= 9719 8670
= 9718 1
+ 9509 17
+ 9508 9722
+ 8620 9723
+ 9531 127
+ 9529 9725
+ 8637 9726
= 9727 1
+ 8620 9722
+ 9508 9729
+ 8637 9725
+ 9529 9731
= 9732 9542
spec 9704 17 9705
refl 9730
law 9735
subst 9733 9729 9690 9734 9736
spec 9712 9722 9713
subst 9728 9730 9691 9737 9738
+ 17 9672
+ 8620 9740
+ 127 9674
+ 8637 9742
= 9743 8670
= 9742 1
+ 17 9509
+ 9508 9746
+ 127 9531
+ 9529 9748
= 9749 9542
spec 9607 9509 9608
refl 9747
law 9752
subst 9750 9746 9722 9751 9753
+ 127 9542
+ 9529 128
= 9755 9756
+ 142 8
+ 5 143
= 9758 9759
all 9760
spec 34 17 2513
spec 9761 9508 9762
spec 9757 9509 9763
subst 9745 9747 9723 9754 9764
refl 9741
law 9766
subst 9744 9740 9723 9765 9767
spec 9615 9672 9616
subst 9721 9741 9724 9768 9769
subst 9721 9724 9691 9739 9770
refl 9717
law 9772
subst 9720 9716 9691 9771 9773
spec 9625 9672 9626
subst 9689 9717 9692 9774 9775
subst 9689 9692 9677 9715 9776
refl 9685
law 9778
subst 9688 9684 9677 9777 9779
spec 9635 9672 9641
subst 9676 9685 9678 9780 9781
subst 9676 9678 9514 9683 9782
+ 9512 9519
+ 9534 9496
= 9785 9633
= 9496 1
+ 17 8146
* 9788 2361
+ 127 2369
* 9790 516
= 9791 1
+ 2362 8595
+ 8310 8590
= 9794 1
+ 9508 8595
+ 9529 8590
= 9797 9542
= 8590 1
* 17 9508
* 127 9529
= 9801 1
* 17 8808
* 1 9803
* 127 2372
* 5 9805
= 9806 59
= 9805 1
* 8808 17
spec 8858 17 8860
* 70 17
* 163 127
= 9812 2375
refl 9811
law 9814
subst 9813 70 8808 8866 9815
= 1 9812
spec 8801 17 8871
subst 9817 9811 9803 9818 9815
subst 9808 9811 9809 9816 9819
subst 9808 9809 9480 9810 9820
refl 9804
law 9822
subst 9807 9803 9480 9821 9823
* 8808 8808
spec 8858 8808 8860
* 70 8808
* 163 2372
= 9828 8747
refl 9827
law 9830
subst 9829 70 8808 8866 9831
= 1 9828
spec 8801 8808 8871
subst 9833 9827 9800 9834 9831
subst 9802 9827 9825 9832 9835
subst 9802 9825 9804 9826 9836
subst 9802 9804 9509 9824 9837
* 17 2362
* 127 8310
= 9840 416
= 8310 1
* 1 70
* 5 163
= 9844 59
refl 9843
law 9846
subst 9845 70 8808 8866 9847
* 8808 1
spec 8858 1 8860
* 70 1
* 163 5
= 9852 64
refl 9851
law 9854
subst 9853 70 8808 8866 9855
= 1 9852
spec 8801 1 8871
subst 9857 9851 2362 9858 9855
subst 9842 9851 9849 9856 9859
subst 9842 9849 9843 9850 9860
subst 9842 9843 9508 9848 9861
refl 9839
law 9863
subst 9841 2362 9508 9862 9864
* 2369 1
* 127 416
= 9866 9867
spec 8819 17 8820
spec 9868 2361 9869
subst 9799 9839 9800 9865 9870
subst 9799 9800 9509 9838 9871
refl 9796
law 9873
subst 9798 8595 9509 9872 9874
+ 1 8590
= 9794 9876
refl 9793
law 9878
subst 9877 2362 9508 9862 9879
subst 9795 9796 9672 9875 9880
* 9790 1
+ 416 9866
= 9882 9883
+ 142 5
* 9885 1
+ 1718 59
= 9886 9887
all 9888
spec 80 17 2513
spec 9889 8146 9890
spec 9884 2361 9891
subst 9792 9793 9672 9881 9892
* 1 516
= 9496 9894
= 9495 1
* 17 9600
+ 51 127
* 127 9898
= 9899 1
* 17 51
+ 9901 8146
* 127 51
+ 9903 2369
+ 1 2369
= 9904 9905
spec 53 17 2513
refl 9902
law 9908
subst 9906 9901 17 9907 9909
* 127 263
+ 9903 416
= 9911 9912
spec 8888 51 8889
spec 9913 17 9914
subst 9900 9902 9788 9910 9915
= 9495 416
refl 9518
law 9918
subst 9917 2370 9600 9609 9919
subst 9896 9897 9788 9916 9920
refl 9519
law 9922
subst 9895 9518 9788 9921 9923
subst 9787 9789 9672 9893 9924
refl 9784
law 9926
subst 9786 9519 9672 9925 9927
+ 1 9496
= 9524 9929
= 9523 1
+ 9722 9277
+ 9725 9279
= 9933 1
+ 17 9277
+ 9509 9935
+ 127 9279
+ 9531 9937
= 9938 9563
= 9937 1
+ 17 8620
+ 8620 9941
+ 127 8637
+ 8637 9943
= 9944 8670
spec 9607 8620 9608
refl 9942
law 9947
subst 9945 9941 9510 9946 9948
+ 127 8670
= 9950 9614
spec 9761 8620 9762
spec 9951 8620 9952
subst 9940 9942 9511 9949 9953
refl 9936
law 9955
subst 9939 9935 9511 9954 9956
+ 9725 1
+ 9531 128
= 9958 9959
spec 9639 17 9640
spec 9960 9277 9961
subst 9934 9936 9512 9957 9962
+ 9722 8593
+ 9725 8600
= 9965 9958
refl 9964
law 9967
subst 9966 8593 9277 9459 9968
= 9523 9463
= 9522 1
+ 51 9508
* 17 9972
+ 51 9529
* 127 9974
= 9975 1
+ 9901 9800
+ 9903 9801
= 9978 1
+ 17 9800
+ 127 9801
= 9981 128
refl 9980
law 9983
subst 9982 9800 9509 9838 9984
+ 1 9801
= 9978 9986
refl 9977
law 9988
subst 9987 9901 17 9907 9989
subst 9979 9980 9746 9985 9990
spec 9913 9508 9914
subst 9976 9977 9746 9991 9992
subst 9976 9746 9722 9751 9993
= 9522 416
= 8311 1
+ 9508 51
+ 1 9529
= 9542 9998
spec 15 9508 2513
spec 9999 51 10000
= 8311 2387
refl 2363
law 10003
subst 10002 2362 9508 9862 10004
subst 9996 9997 9972 10001 10005
refl 9516
law 10007
subst 9995 2363 9972 10006 10008
subst 9971 9973 9722 9994 10009
refl 9517
law 10011
subst 9970 9516 9722 10010 10012
subst 9931 9964 9932 9969 10013
subst 9931 9932 9512 9963 10014
refl 9520
law 10016
subst 9930 9517 9512 10015 10017
subst 9671 9784 9673 9928 10018
subst 9671 9673 9514 9783 10019
refl 9521
law 10021
subst 9670 9520 9514 10020 10022
subst 9527 9528 9515 9669 10023
subst 9526 9521 9515 10024 10022
+ 51 9677
+ 10026 9509
+ 9529 9534
+ 51 10028
+ 10029 9531
= 10030 1
+ 9677 9509
+ 51 10032
+ 10028 9531
+ 51 10034
= 10035 263
= 10034 1
+ 9512 9509
+ 9508 10038
+ 9534 9531
+ 9529 10040
= 10041 9542
= 10040 1
+ 9511 9509
+ 9509 10044
+ 9533 9531
+ 9531 10046
= 10047 9563
= 10046 1
+ 9510 9509
+ 8620 10050
+ 9532 9531
+ 8637 10052
= 10053 8670
= 10052 1
+ 8620 9746
+ 8637 9748
= 10057 8670
refl 10056
law 10059
subst 10058 9746 9722 9751 10060
spec 9615 9509 9616
subst 10055 10056 9729 10061 10062
subst 10055 9729 9690 9734 10063
refl 10051
law 10065
subst 10054 10050 9690 10064 10066
spec 9625 9509 9626
subst 10049 10051 9697 10067 10068
subst 10049 9697 9512 9706 10069
refl 10045
law 10071
subst 10048 10044 9512 10070 10072
spec 9635 9509 9641
subst 10043 10045 9513 10073 10074
refl 10039
law 10076
subst 10042 10038 9513 10075 10077
+ 10028 1
+ 9529 9633
= 10079 10080
spec 9664 9512 9665
spec 10081 9509 10082
subst 10037 10039 9514 10078 10083
refl 10033
law 10085
subst 10036 10032 9514 10084 10086
+ 10029 1
+ 51 10079
= 10088 10089
+ 9332 1
+ 51 8
= 10091 10092
all 10093
spec 23 51 2513
spec 10094 9677 10095
spec 10090 9509 10096
subst 10031 10033 9515 10087 10097
+ 10026 8595
+ 10029 8590
= 10100 10088
refl 10099
law 10102
subst 10101 8595 9509 9872 10103
= 9506 9876
* 2370 2363
+ 10106 8593
= 9505 1
+ 51 9723
+ 10109 9277
+ 51 9726
+ 10111 9279
= 10112 1
+ 9723 9277
+ 51 10114
+ 9726 9279
+ 51 10116
= 10117 263
= 10116 1
+ 9508 9932
+ 9529 9933
= 10121 9542
refl 10120
law 10123
subst 10122 9932 9512 9963 10124
+ 9726 1
+ 9529 9958
= 10126 10127
spec 9664 9722 9665
spec 10128 9277 10129
subst 10119 10120 9677 10125 10130
refl 10115
law 10132
subst 10118 10114 9677 10131 10133
+ 10111 1
+ 51 10126
= 10135 10136
spec 10094 9723 10095
spec 10137 9277 10138
subst 10113 10115 10026 10134 10139
+ 10109 8593
+ 10111 8600
= 10142 10135
refl 10141
law 10144
subst 10143 8593 9277 9459 10145
= 9505 9463
= 9504 1
* 9600 9972
* 9898 9974
= 10150 1
+ 9972 9722
+ 9974 1
= 10153 9543
spec 10094 9508 10095
spec 10154 9722 10155
* 51 9972
+ 10157 9973
* 51 9974
+ 10159 9975
= 10160 1
+ 9972 9973
+ 9974 9975
= 10163 10153
refl 10162
law 10165
subst 10164 9973 9722 9994 10166
+ 1 9975
= 10160 10168
= 10159 1
* 51 9508
+ 8442 10171
* 51 9529
+ 8442 10173
= 10174 1
+ 51 10171
+ 51 10173
= 10177 263
spec 56 9508 2513
refl 10176
law 10180
subst 10178 10171 9508 10179 10181
+ 1 10173
= 10174 10183
refl 10172
law 10185
subst 10184 8442 51 8478 10186
subst 10175 10176 9972 10182 10187
* 51 263
+ 8442 55
= 10189 10190
* 51 8
+ 264 55
= 10192 10193
all 10194
spec 74 51 2513
spec 10195 51 10196
spec 10191 9508 10197
subst 10170 10172 9972 10188 10198
refl 10158
law 10200
subst 10169 10157 9972 10199 10201
subst 10161 10162 10152 10167 10202
* 9898 1
+ 55 416
= 10204 10205
spec 9336 17 9337
spec 10206 9972 10207
subst 10151 10158 10152 10203 10208
subst 10151 10152 10109 10156 10209
* 9600 2363
* 9898 8311
= 10212 10204
refl 10211
law 10214
subst 10213 2363 9972 10006 10215
* 1 8311
= 9504 10217
refl 10106
law 10219
subst 10218 2370 9600 9609 10220
subst 10148 10211 10149 10216 10221
subst 10148 10149 10109 10210 10222
refl 10107
law 10224
subst 10147 10106 10109 10223 10225
subst 10108 10141 10110 10146 10226
subst 10108 10110 10026 10140 10227
+ 10107 8595
refl 10229
law 10230
subst 10105 10107 10026 10228 10231
subst 9507 10099 10027 10104 10232
subst 9507 10027 9515 10098 10233
subst 9507 9515 9521 10025 10234
subst 9499 2363 516 9503 10235
subst 9486 2370 2369 9490 10236
subst 8603 8609 2379 9479 10237
+ 8620 9531
+ 8620 10239
+ 9509 10240
= 1 8602
+ 10240 9509
+ 8637 9567
+ 8637 10244
+ 10245 9531
= 10246 1
+ 9509 10239
+ 8620 10248
spec 9704 10239 9705
+ 10239 9509
+ 8620 10251
+ 10244 9531
+ 8637 10253
= 10254 8670
= 10253 1
+ 9509 9531
+ 8620 10257
spec 9704 9531 9705
+ 9531 9509
+ 8620 10260
+ 9567 9531
+ 8637 10262
= 10263 8670
+ 1 9567
= 9569 10265
spec 15 9531 2513
spec 10266 9509 10267
refl 10261
law 10269
subst 10264 10260 10257 10268 10270
+ 10244 1
+ 8637 9569
= 10272 10273
spec 8712 9531 8713
spec 10274 9509 10275
subst 10256 10261 10258 10271 10276
subst 10256 10258 10248 10259 10277
refl 10252
law 10279
subst 10255 10251 10248 10278 10280
+ 10245 1
+ 8637 10272
= 10282 10283
spec 8712 10239 8713
spec 10284 9509 10285
subst 10247 10252 10249 10281 10286
subst 10247 10249 10241 10250 10287
+ 10240 8595
+ 10245 8590
= 10290 10282
refl 10289
law 10292
subst 10291 8595 9509 9872 10293
= 8602 9876
= 8601 1
+ 9531 9277
+ 9567 9279
= 10298 1
+ 9531 8620
+ 8620 10300
+ 9567 8637
+ 8637 10302
= 10303 8670
spec 10266 8620 10267
refl 10301
law 10306
subst 10304 10300 10239 10305 10307
+ 9567 8670
= 10309 10273
* 127 8253
* 127 10311
+ 10312 8
+ 10312 1
+ 5 10314
= 10313 10315
all 10316
spec 34 9531 2513
spec 10317 8620 10318
spec 10310 8620 10319
subst 10299 10301 10240 10308 10320
+ 9531 8593
+ 9567 8600
= 10323 9569
refl 10322
law 10325
subst 10324 8593 9277 9459 10326
= 8601 9463
= 8597 1
* 142 9545
= 10330 1
* 142 2266
* 17 10332
= 10333 70
= 10332 1
* 2372 127
* 2266 1
* 17 1718
= 10337 10338
spec 8802 127 8803
spec 10339 127 10340
* 161 142
= 10342 4902
refl 9812
law 10344
subst 10343 163 2372 9055 10345
= 1 10342
* 161 1
* 142 70
= 10348 10349
spec 9089 5 9090
spec 10350 127 10351
subst 10347 9812 9805 10352 10345
subst 10335 9812 10336 10346 10353
subst 10335 10336 9530 10341 10354
refl 9806
law 10356
subst 10334 9805 9530 10355 10357
* 2372 2372
spec 10339 2372 10340
* 161 2266
= 10361 8864
refl 9828
law 10363
subst 10362 163 2372 9055 10364
= 1 10361
spec 10350 2372 10351
subst 10366 9828 9801 10367 10364
subst 10331 9828 10359 10365 10368
subst 10331 10359 9806 10360 10369
subst 10331 9806 9531 10358 10370
* 142 8146
* 142 10372
= 10373 1718
= 10372 1
* 17 161
= 10376 70
refl 9844
law 10378
subst 10377 163 2372 9055 10379
* 2372 5
spec 10339 5 10340
* 161 17
= 10383 8808
refl 9852
law 10385
subst 10384 163 2372 9055 10386
= 1 10383
spec 10350 5 10351
subst 10388 9852 8310 10389 10386
subst 10375 9852 10381 10387 10390
subst 10375 10381 9844 10382 10391
subst 10375 9844 9529 10380 10392
refl 9840
law 10394
subst 10374 8310 9529 10393 10395
spec 9256 516 9257
subst 10329 9840 9801 10396 10397
subst 10329 9801 9531 10371 10398
refl 8594
law 10400
subst 10328 8590 9531 10399 10401
subst 10296 10322 10297 10327 10402
subst 10296 10297 10240 10321 10403
refl 8596
law 10405
subst 10295 8594 10240 10404 10406
subst 8603 10289 10243 10294 10407
subst 8603 10243 10241 10288 10408
subst 10242 8596 10241 10409 10406
+ 8808 2372
* 10411 10411
+ 2372 2266
* 10413 10413
= 10414 1
+ 9509 8620
+ 10416 10239
+ 9531 8637
+ 10418 1
= 10419 9703
spec 9639 8620 9640
spec 10420 10239 10421
* 8808 10411
* 2372 10411
+ 10423 10424
* 2372 10413
* 2266 10413
+ 10426 10427
= 10428 1
+ 10416 10424
+ 10418 10427
= 10431 10419
= 10427 1
* 2372 8808
+ 10434 10359
* 2266 2372
* 2266 2266
+ 10436 10437
= 10438 1
+ 8620 10359
+ 8637 10437
= 10441 8670
= 10437 1
subst 10443 9806 9531 10358 10360
refl 10440
law 10445
subst 10442 10359 9531 10444 10446
+ 1 10437
= 10438 10448
= 10436 1
* 127 8808
* 5 10451
* 142 2372
* 17 10453
= 10454 70
= 10453 1
* 1 525
* 5 2131
= 10458 59
refl 10457
law 10460
subst 10459 525 2271 9425 10461
* 2375 17
spec 9061 17 9062
* 416 17
* 1763 127
= 10466 2375
refl 10465
law 10468
subst 10467 416 2375 4905 10469
= 1 10466
spec 8818 17 9091
subst 10471 10465 10451 10472 10469
subst 10456 10465 10463 10470 10473
subst 10456 10463 10457 10464 10474
subst 10456 10457 9348 10462 10475
refl 10452
law 10477
subst 10455 10451 9348 10476 10478
spec 10339 8808 10340
subst 10450 10452 9349 10479 10480
subst 10450 9349 8620 9366 10481
refl 10435
law 10483
subst 10449 10434 8620 10482 10484
subst 10439 10440 10239 10447 10485
+ 2372 1
* 2266 10487
+ 10436 10337
= 10488 10489
* 127 308
* 10491 8
* 10491 5
* 10491 1
+ 10493 10494
= 10492 10495
all 10496
spec 74 2372 2513
spec 10497 8808 10498
spec 10490 2372 10499
subst 10433 10435 10239 10486 10500
refl 10430
law 10502
subst 10432 10424 10239 10501 10503
+ 1 10427
= 10428 10505
= 10426 1
+ 9825 8855
* 2372 2266
+ 10359 10509
= 10510 1
+ 9509 8855
+ 9531 10509
= 10513 9563
= 10509 1
subst 10515 8834 8620 8854 8861
refl 10512
law 10517
subst 10514 8855 8620 10516 10518
+ 1 10509
= 10510 10520
= 10359 1
subst 10522 9804 9509 9824 9826
refl 10508
law 10524
subst 10521 9825 9509 10523 10525
subst 10511 10512 10416 10519 10526
* 2372 10487
+ 10359 8856
= 10528 10529
* 2266 8
* 2266 5
+ 10532 10337
= 10531 10533
all 10534
spec 74 8808 2513
spec 10535 8808 10536
spec 10530 2372 10537
subst 10507 10508 10416 10527 10538
refl 10425
law 10540
subst 10506 10423 10416 10539 10541
subst 10429 10430 10417 10504 10542
* 10413 1
+ 8856 10337
= 10544 10545
+ 2266 5
* 10547 1
+ 10337 59
= 10548 10549
all 10550
spec 80 8808 2513
spec 10551 2372 10552
spec 10546 10411 10553
subst 10415 10425 10417 10543 10554
subst 10415 10417 10241 10422 10555
* 10411 2373
* 10413 8587
= 10558 10544
= 8587 1
+ 2372 8808
+ 2266 1
+ 1 2266
= 10562 10563
spec 15 2372 2513
spec 10564 8808 10565
= 8587 10562
refl 2373
law 10568
subst 10567 70 8808 8866 10569
subst 10560 10561 10411 10566 10570
refl 10557
law 10572
subst 10559 2373 10411 10571 10573
* 1 8587
= 8588 10575
refl 2374
law 10577
subst 10576 2373 10411 10571 10578
subst 8589 10557 10412 10574 10579
subst 8589 10412 10241 10556 10580
subst 8589 10241 8596 10410 10581
subst 8589 8596 2379 10238 10582
intro 10583
intro 10584
gen 10585
gen 10586
gen 10587
gen 10588
mp 2386 8586 10589
intro 10590
spec 2359 1 2513
+ 10372 51
= 59 10593
imp 10594 89
all 10595
imp 10596 89
= 59 10372
imp 10598 89
all 10599
imp 10600 89
* 308 2369
= 70 10602
imp 10603 89
all 10604
imp 10605 89
+ 10602 5
= 70 10607
imp 10608 89
all 10609
imp 10610 89
imp 10611 1901
imp 10606 10612
spec 1986 1 2513
spec 1985 8310 10614
spec 10613 51 10615
* 516 127
* 8146 142
= 10618 1
= 1 10372
refl 8310
law 10621
subst 10620 8310 9529 10393 10622
* 8146 1
* 17 70
= 10624 10625
spec 8802 5 8803
spec 10626 127 10627
subst 10619 9529 8310 10623 10628
= 59 8146
imp 10630 89
all 10631
imp 10632 89
= 70 2369
imp 10634 89
all 10635
imp 10636 89
* 2369 5
= 70 10638
imp 10639 89
all 10640
imp 10641 89
imp 10637 10642
spec 427 1 2513
spec 426 516 10644
spec 10643 127 10645
= 70 127
imp 10647 89
all 10648
imp 10649 89
= 70 163
imp 10651 89
all 10652
imp 10653 89
imp 10650 10654
spec 426 5 10644
spec 10655 5 10656
mp 446 10657 2513
mp 10633 10646 10658
subst 1901 10617 8310 10629 10659
mp 10601 10616 10660
= 70 142
imp 10662 89
all 10663
imp 10664 89
= 70 1763
imp 10666 89
all 10667
imp 10668 89
imp 10665 10669
spec 426 17 10644
spec 10670 17 10671
mp 592 10672 2513
subst 1901 8146 8311 2513 10673
mp 10597 10661 10674
mp 2298 10592 10675
intro 10676
intro 10677
gen 10678
intro 10679
gen 10680
gen 10681
gen 10682
mp 2368 10591 10683
intro 10684
spec 2357 1 2513
spec 2356 51 10686
mp 2298 10687 2513
spec 97 1 2513
mp 97 10688 10689
intro 10690
gen 10691
mp 2360 10685 10692
intro 10693
imp 1941 89
imp 442 1435
imp 136 10696
spec 229 5 2513
spec 10697 1 10698
imp 207 136
imp 1605 10700
spec 1904 5 2513
spec 10701 1 10702
mp 1901 10703 2513
mp 207 10704 2513
mp 123 10699 10705
spec 1904 1 2513
spec 1903 5 10707
mp 446 10708 2513
mp 10695 10709 2513
mp 219 10706 10710
mp 119 2513 10711
intro 10712
subst 1942 5 0 2513 8440
subst 119 0 5 10714 2513
intro 10715
= 48 17
imp 10717 89
all 10718
imp 10719 89
spec 2353 5 2513
subst 592 1 0 2513 2513
mp 10720 10721 10722
mp 1941 10716 10723
subst 6045 1 5 10724 6047
mp 119 2513 10725
intro 10726
mp 207 10713 10727
intro 10728
dne 10729
mp 119 2513 10730
intro 10731
subst 1435 0 1 6048 2513
intro 10733
subst 446 5 0 2513 2513
mp 2352 6158 10735
mp 206 10734 10736
mp 119 2513 10737
intro 10738
mp 10695 10732 10739
intro 10740
dne 10741
intro 10742
intro 10743
gen 10744
gen 10745
mp 2358 10694 10746
intro 10747
spec 49 1 2513
* 0 5
= 1 10750
refl 48
law 10752
subst 10751 48 5 2513 10753
subst 1435 48 0 10749 10754
mp 1941 2513 10755
intro 10756
gen 10757
mp 2351 2513 10758
intro 10759
dne 10760
intro 10761
gen 10762
mp 2354 10748 10763
intro 10764
imp 670 2311
spec 10766 1 2513
mp 592 10767 2513
mp 446 10768 2513
intro 10769
intro 10770
gen 10771
intro 10772
gen 10773
gen 10774
mp 2348 10765 10775
intro 10776
= 70 308
imp 10778 89
all 10779
imp 10780 89
imp 6755 1901
imp 10781 10782
spec 2224 1 2513
spec 2223 127 10784
spec 10783 17 10785
mp 670 10786 2513
mp 2062 10787 2513
mp 592 10767 10788
mp 446 10789 2513
intro 10790
intro 10791
gen 10792
intro 10793
intro 10794
gen 10795
gen 10796
gen 10797
mp 2345 10777 10798
intro 10799
imp 2275 446
imp 446 2275
imp 10802 89
imp 10801 10803
imp 446 4170
all 10805
= 59 8635
imp 10807 89
all 10808
imp 10809 89
imp 10810 592
imp 592 10810
imp 10812 89
imp 10811 10813
imp 10814 89
imp 10806 10815
= 59 161
imp 10817 89
all 10818
imp 10819 89
imp 10820 670
imp 670 10820
imp 10822 89
imp 10821 10823
imp 10824 89
imp 2313 10825
all 10826
spec 2325 5 2513
spec 10827 17 10828
spec 10816 1 10829
mp 2329 10830 2513
mp 10801 2513 2513
intro 10832
intro 10833
mp 10804 10831 10834
intro 10835
dne 10836
subst 1901 69 4889 4913 2513
mp 2275 10837 10838
intro 10839
mp 2330 2513 10840
= 1 525
refl 69
law 10843
subst 10842 69 4889 4913 10844
spec 10655 17 10656
mp 446 10846 2513
subst 1901 4889 69 10845 10847
intro 10848
mp 2331 10841 10849
intro 10850
intro 10851
gen 10852
gen 10853
gen 10854
mp 2338 10800 10855
intro 10856
= 59 163
imp 10858 89
all 10859
imp 10860 89
imp 592 2298
imp 446 10862
all 10863
imp 10864 89
imp 2294 10865
imp 10866 89
imp 10867 89
imp 97 10868
imp 10869 89
= 55 127
imp 10871 89
all 10872
imp 10873 89
imp 670 2298
imp 592 10875
all 10876
imp 10877 89
imp 10874 10878
imp 10879 89
imp 10880 89
imp 2294 10881
imp 10882 89
= 59 2131
imp 10884 89
all 10885
imp 10886 89
* 142 51
= 59 10888
imp 10889 89
all 10890
imp 10891 89
imp 10887 10892
imp 10820 10893
imp 10883 10894
= 55 142
imp 10896 89
all 10897
imp 10898 89
imp 544 2298
imp 670 10900
all 10901
imp 10902 89
imp 10899 10903
imp 10904 89
imp 10905 89
imp 10874 10906
imp 10907 89
= 59 9901
imp 10909 89
all 10910
imp 10911 89
imp 2270 10912
imp 2275 10913
imp 10908 10914
all 10915
imp 2252 670
imp 544 10917
all 10918
imp 10919 89
imp 2244 10920
imp 10921 89
imp 10922 89
imp 2248 10923
imp 10924 89
imp 2265 2275
imp 2270 10926
imp 10925 10927
all 10928
all 10929
spec 2282 1 2513
spec 2281 5 10931
spec 10930 51 10932
spec 10916 17 10933
spec 10895 1 10934
spec 2309 1 2513
spec 2308 5 10936
mp 2313 10937 2513
mp 10870 10935 10938
= 8808 70
spec 10859 17 2513
= 1 163
refl 70
law 10943
subst 10942 70 8808 8866 10944
mp 10940 10941 10945
intro 10946
mp 10861 10939 10947
mp 2317 10948 2513
subst 1901 9901 17 9907 10949
intro 10950
mp 2318 2513 10951
spec 10670 5 10671
mp 592 10953 2513
intro 10954
mp 2319 10952 10955
intro 10956
intro 10957
gen 10958
gen 10959
gen 10960
mp 2326 10857 10961
intro 10962
spec 97 5 2513
mp 2294 2513 10964
mp 97 2513 10689
spec 2285 1 2513
spec 2284 51 10967
mp 2287 10968 10769
intro 10969
intro 10970
gen 10971
mp 2301 10966 10972
intro 10973
mp 2304 10965 10974
intro 10975
intro 10976
gen 10977
gen 10978
mp 2310 10963 10979
intro 10980
spec 92 5 2513
subst 1605 5 1 2513 10982
intro 10983
gen 10984
gen 10985
mp 2286 10981 10986
intro 10987
* 127 285
= 59 10989
imp 10990 89
all 10991
imp 10992 89
= 59 10491
imp 10994 89
all 10995
imp 10996 89
* 142 292
= 59 10998
imp 10999 89
all 11000
imp 11001 89
* 142 285
= 59 11003
imp 11004 89
all 11005
imp 11006 89
imp 11007 446
imp 11002 11008
all 11009
imp 11010 89
imp 10997 11011
imp 11012 89
imp 11013 89
imp 10993 11014
imp 11015 89
imp 11016 89
all 11017
* 308 320
= 59 11019
imp 11020 89
all 11021
imp 11022 89
imp 11023 1961
all 11024
imp 11025 89
imp 446 11026
imp 11027 89
imp 11028 89
imp 11002 11029
imp 11030 89
imp 11031 89
all 11032
imp 11033 89
spec 2219 4921 2513
spec 11034 2372 11035
= 70 8635
imp 11037 89
all 11038
imp 11039 89
= 416 10491
imp 11041 89
all 11042
imp 11043 89
= 416 10989
imp 11045 89
all 11046
imp 11047 89
mp 11013 2513 2513
intro 11049
intro 11050
mp 11015 2513 11051
intro 11052
dne 11053
mp 11010 2513 2513
intro 11055
intro 11056
mp 11012 11054 11057
intro 11058
dne 11059
spec 11009 17 11060
= 1762 1762
spec 11046 308 2513
refl 1762
law 11064
mp 11062 11063 11065
intro 11066
mp 11048 11061 11067
= 2266 2266
spec 11042 142 2513
refl 2266
law 11071
mp 11069 11070 11072
intro 11073
mp 11044 11068 11074
= 416 8673
imp 11076 89
all 11077
imp 11078 89
= 70 8673
imp 11080 89
all 11081
imp 11082 89
imp 1605 1722
imp 2062 11084
= 1359 17
imp 11086 89
all 11087
imp 11088 89
imp 1901 6755
imp 11089 11090
all 11091
spec 2224 17 2513
spec 11092 5 11093
spec 11085 8635 11094
= 416 11003
imp 11096 89
all 11097
imp 11098 89
= 416 10998
imp 11100 89
all 11101
imp 11102 89
* 308 292
= 59 11104
imp 11105 89
all 11106
imp 11107 89
imp 11108 592
imp 11023 11109
= 70 11003
imp 11111 89
all 11112
imp 11113 89
all 11110
imp 11115 89
imp 11114 11116
= 70 10998
imp 11118 89
all 11119
imp 11120 89
imp 11117 89
imp 11122 89
imp 11121 11123
mp 11122 2513 2513
intro 11125
intro 11126
mp 11124 2513 11127
intro 11128
dne 11129
mp 11115 2513 2513
intro 11131
intro 11132
mp 11117 11130 11133
intro 11134
dne 11135
spec 11110 17 11136
mp 11103 11137 2513
mp 11099 11138 2513
mp 420 11095 11139
* 308 285
= 59 11141
imp 11142 89
all 11143
imp 11144 89
* 4176 1
= 11146 2005
imp 11147 89
all 11148
imp 11149 89
imp 1901 11150
* 1582 1
= 11152 7921
imp 11153 89
all 11154
imp 11155 89
imp 1901 11156
all 11157
spec 2233 127 2513
spec 11158 1 11159
spec 11151 142 11160
= 59 320
imp 11162 89
all 11163
imp 11164 89
imp 4190 2252
imp 11165 11166
= 1359 285
imp 11168 89
all 11169
imp 11170 89
all 11167
imp 11172 89
imp 11171 11173
= 1359 292
imp 11175 89
all 11176
imp 11177 89
imp 11174 89
imp 11179 89
imp 11178 11180
mp 11179 2513 2513
intro 11182
intro 11183
mp 11181 2513 11184
intro 11185
dne 11186
mp 11172 2513 2513
intro 11188
intro 11189
mp 11174 11187 11190
intro 11191
dne 11192
spec 11167 1 11193
= 8816 10998
imp 11195 89
all 11196
imp 11197 89
imp 2179 89
imp 5943 89
imp 11150 1901
imp 11200 11201
imp 11156 1901
imp 2522 11203
all 11204
spec 2239 127 2513
spec 11205 1 11206
spec 11202 285 11207
mp 11199 11208 2513
= 1 1763
refl 416
law 11211
subst 11210 416 5 2513 11212
mp 11121 2513 2513
intro 11214
intro 11215
mp 11124 2513 11216
intro 11217
dne 11218
subst 11023 5 416 11213 11219
mp 11198 11209 11220
mp 4190 11194 11221
= 8816 11003
imp 11223 89
all 11224
imp 11225 89
spec 11202 308 11207
mp 11199 11227 2513
mp 11114 2513 2513
intro 11229
intro 11230
mp 11117 11130 11231
intro 11232
dne 11233
subst 11108 5 416 11213 11234
mp 11226 11228 11235
mp 2252 11222 11236
mp 544 11161 11237
subst 11145 416 5 2513 11238
mp 11083 11140 11239
mp 11079 2513 11240
intro 11241
gen 11242
mp 1604 11075 11243
intro 11244
dne 11245
mp 11040 2513 11246
intro 11247
gen 11248
mp 11018 11036 11249
intro 11250
dne 11251
mp 2275 2513 11252
intro 11253
= 1 2271
= 2375 0
spec 49 17 2513
subst 11256 0 5 10714 11257
refl 4889
law 11259
subst 11255 4889 0 11258 11260
spec 102 1 2513
subst 1901 0 4889 11261 11262
mp 2275 2513 11263
intro 11264
mp 10695 11254 11265
intro 11266
dne 11267
intro 11268
intro 11269
intro 11270
gen 11271
gen 11272
gen 11273
gen 11274
gen 11275
mp 2283 10988 11276
intro 11277
spec 418 1 2513
= 142 208
imp 11280 89
all 11281
spec 213 127 2513
mp 11199 11283 2513
= 163 17
* 163 208
= 11286 235
* 161 208
* 127 208
= 11288 11289
= 161 127
imp 11290 11291
* 1583 208
= 11293 236
= 1583 5
imp 11294 11295
all 11296
spec 244 163 2513
spec 11297 17 11298
spec 11292 1 11299
= 10348 416
* 161 308
= 11302 1
* 2131 5
* 5231 17
= 11305 1
* 1 308
= 1359 11307
spec 66 142 2513
spec 11308 17 11309
subst 11306 161 2266 11310 2513
= 1 11305
* 8673 17
= 11313 1
* 142 1762
= 11315 1
* 2372 142
spec 10339 142 10340
= 11302 11307
refl 9378
law 11320
subst 11319 163 2372 9055 11321
= 1 11302
spec 10350 142 10351
subst 11323 9378 9373 11324 11321
subst 11316 9378 11317 11322 11325
subst 11316 11317 9350 11318 11326
* 142 4176
= 11328 1718
spec 11308 5 11309
refl 9388
law 11331
subst 11329 1763 4921 11330 11332
* 8673 1
* 142 1359
= 11334 11335
spec 9089 142 9090
spec 11336 5 11337
subst 11314 9388 9373 11333 11338
subst 11314 9373 9350 11327 11339
= 11305 8808
spec 11308 127 11309
refl 11304
law 11343
subst 11341 2131 8635 11342 11344
subst 11306 9368 9350 11340 11345
subst 11312 11304 9350 11346 11344
subst 11303 11317 9350 11318 11322
subst 11303 9350 11304 11347 11348
subst 11303 11304 2266 11311 11349
subst 11301 142 208 2513 11350
mp 11287 11300 11351
mp 11285 2513 11352
intro 11353
gen 11354
mp 11282 11284 11355
intro 11356
dne 11357
mp 1898 11279 11358
intro 11359
mp 420 2513 11360
intro 11361
gen 11362
mp 2229 2513 11363
intro 11364
dne 11365
intro 11366
intro 11367
gen 11368
gen 11369
gen 11370
mp 2240 11278 11371
intro 11372
* 2131 1
= 11374 161
imp 11375 89
all 11376
imp 11377 89
spec 11376 1 2513
= 11304 1
* 142 163
= 11381 1718
refl 8814
law 11383
subst 11382 70 5 2513 11384
= 1 11381
= 11381 1
subst 11382 70 8808 8866 11384
subst 11387 10451 9348 10476 11388
subst 11386 8814 9348 11389 11384
= 11304 64
refl 2226
law 11392
subst 11391 525 2271 9425 11393
subst 11380 8796 9348 9399 11394
subst 11380 9348 8814 11390 11395
subst 11380 8814 163 11385 11396
mp 2227 11379 11397
intro 11398
mp 11378 2513 11399
intro 11400
gen 11401
mp 1900 2513 11402
intro 11403
dne 11404
intro 11405
gen 11406
gen 11407
gen 11408
mp 2234 11373 11409
intro 11410
= 1359 127
imp 11412 89
all 11413
imp 11414 89
= 8817 17
spec 11413 59 2513
* 308 69
= 11418 1
* 4176 5
= 11420 1
= 11420 64
refl 8816
law 11423
subst 11422 1763 127 2513 11424
subst 11421 416 17 2513 11425
= 1 11420
* 308 70
= 11146 11428
* 7921 1
* 285 59
= 11430 11431
all 11432
spec 86 142 2513
spec 11433 5 11434
spec 11429 1 11435
subst 11427 8816 8817 11436 11424
subst 11419 8816 17 11426 11437
mp 11416 11417 11438
intro 11439
mp 11415 2513 11440
intro 11441
gen 11442
mp 419 2513 11443
intro 11444
dne 11445
mp 6624 2513 11446
intro 11447
gen 11448
mp 419 2513 11449
intro 11450
dne 11451
intro 11452
intro 11453
gen 11454
gen 11455
gen 11456
mp 2225 11411 11457
intro 11458
= 25 17
imp 11460 89
all 11461
imp 11462 89
= 128 127
imp 11464 89
all 11465
imp 11466 89
imp 544 1961
all 11468
imp 11469 89
imp 446 11470
imp 11471 89
imp 11472 89
imp 670 11473
imp 11474 89
imp 11475 89
all 11476
imp 11477 89
imp 11467 11478
= 25 142
imp 11480 89
all 11481
imp 11482 89
imp 11483 2214
all 11484
spec 2217 5 2513
spec 11485 5 11486
spec 11479 1 11487
spec 107 5 2513
mp 11463 11488 11489
gen 11490
gen 11491
mp 2220 11459 11492
intro 11493
= 25 279
imp 11495 89
all 11496
imp 11497 89
imp 11498 2214
all 11499
all 11500
imp 2217 11501
all 11502
= 25 0
imp 11504 89
all 11505
imp 11506 89
imp 11507 2214
all 11508
all 11509
ind 2217
imp 592 1911
all 11512
imp 11513 89
imp 92 11514
imp 11515 89
imp 11516 89
imp 446 11517
imp 11518 89
spec 2212 1 2513
= 70 17
imp 11521 89
all 11522
imp 11523 89
imp 592 592
imp 446 11525
all 11526
imp 11527 89
imp 11524 11528
imp 11529 89
imp 11530 89
imp 1901 11531
imp 11532 89
spec 1909 5 2513
mp 11507 11534 2513
subst 1942 5 0 11535 8440
spec 1919 1 2513
subst 11533 0 5 11536 11537
mp 11519 11520 11538
intro 11539
intro 11540
gen 11541
gen 11542
mp 11510 11511 11543
imp 1921 6045
= 1924 17
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
imp 599 11550
imp 11551 89
imp 666 11552
imp 11553 89
imp 11545 11554
imp 11555 89
imp 11556 89
all 11557
spec 1959 1 2513
spec 1958 5 11559
imp 2205 89
all 11561
imp 11562 89
imp 2088 89
all 11564
= 25 308
imp 11566 89
all 11567
imp 11568 89
imp 11569 2214
= 25 285
imp 11571 89
all 11572
imp 11573 89
imp 11574 2214
all 11575
spec 11576 1 2513
spec 11570 17 11577
= 7 732
imp 11579 89
all 11580
imp 11581 89
spec 430 1 2513
spec 429 127 11583
= 128 732
imp 11585 89
all 11586
imp 11587 89
imp 794 201
imp 2185 11589
spec 3074 17 3075
spec 11590 279 11591
mp 11553 2513 2513
intro 11593
intro 11594
mp 11555 2513 11595
intro 11596
dne 11597
= 0 17
imp 11599 89
= 2 127
imp 11601 89
all 11602
imp 11603 89
spec 2564 17 2565
spec 112 17 2513
mp 11604 11605 11606
subst 206 0 17 2513 2570
mp 1921 2513 11608
intro 11609
mp 11600 11607 11610
mp 666 11598 11611
mp 599 2513 2513
intro 11613
intro 11614
mp 11551 11612 11615
intro 11616
dne 11617
mp 599 11592 11618
mp 11588 11619 2513
mp 11582 11584 11620
mp 540 11578 11621
imp 2252 2072
all 11623
imp 11624 89
imp 670 11625
imp 11626 89
imp 11627 89
imp 544 11628
imp 11629 89
imp 11630 89
all 11631
imp 11632 89
spec 11631 1 2513
= 17 127
imp 5943 11635
+ 1359 127
= 11637 142
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
imp 2130 11642
imp 11643 89
imp 5920 11644
imp 11645 89
imp 11636 11646
imp 11647 89
imp 2252 446
imp 670 11649
all 11650
imp 11651 89
imp 544 11652
imp 11653 89
imp 11654 89
imp 592 11655
imp 11656 89
imp 11657 11630
imp 11648 11658
= 5 142
imp 2521 11660
+ 2488 17
= 11662 308
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
imp 841 11667
imp 11668 89
imp 2541 11669
imp 11670 89
imp 11661 11671
imp 11672 89
imp 4190 446
imp 592 11674
all 11675
imp 11676 89
imp 2252 11677
imp 11678 89
imp 11679 89
imp 446 11680
imp 11681 89
imp 4190 11649
all 11683
imp 11684 89
imp 544 11685
imp 11686 89
imp 11687 89
imp 2252 11688
imp 11689 89
imp 11682 11690
imp 11673 11691
all 11692
= 285 0
imp 11694 2180
= 263 292
imp 11696 89
all 11697
imp 11698 89
= 184 292
imp 11700 89
all 11701
imp 11702 89
+ 2576 17
= 11704 127
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
imp 11703 11709
imp 11710 89
imp 11699 11711
imp 11712 89
imp 11695 11713
imp 11714 89
imp 11165 446
imp 592 11716
all 11717
imp 11718 89
imp 4190 11719
imp 11720 89
imp 11721 89
imp 446 11722
imp 11723 89
imp 11165 1970
all 11725
imp 11726 89
imp 592 11727
imp 11728 89
imp 11729 89
imp 4190 11730
imp 11731 89
imp 11724 11732
imp 11715 11733
all 11734
all 11735
spec 2210 127 2513
spec 11736 17 11737
spec 11693 5 11738
spec 11659 1 11739
mp 2197 11740 2513
mp 2088 11741 2513
mp 2205 11634 11742
intro 11743
mp 11633 2513 11744
intro 11745
gen 11746
mp 11565 11622 11747
intro 11748
dne 11749
mp 11563 2513 11750
intro 11751
gen 11752
mp 11558 11560 11753
intro 11754
dne 11755
mp 2214 2513 11756
intro 11757
subst 11533 0 5 10714 11537
mp 11519 11520 11759
intro 11760
mp 2214 2513 11761
intro 11762
mp 10695 11758 11763
intro 11764
dne 11765
intro 11766
gen 11767
gen 11768
intro 11769
gen 11770
mp 11503 11544 11771
mp 2218 11494 11772
intro 11773
imp 544 11649
all 11775
imp 11776 89
imp 544 11777
imp 11778 89
imp 11779 89
imp 670 11780
imp 11781 89
imp 11782 11630
imp 2252 1961
all 11784
imp 11785 89
imp 446 11786
imp 11787 89
imp 11788 89
imp 544 11789
imp 11790 89
imp 592 11649
all 11792
imp 11793 89
imp 544 11794
imp 11795 89
imp 11796 89
imp 446 11797
imp 11798 89
imp 11791 11799
all 11800
spec 1981 17 2513
spec 11801 127 11802
spec 11783 1 11803
+ 142 1359
= 2015 11805
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
all 11810
imp 11811 89
+ 142 7921
+ 308 2488
= 11813 11814
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
all 11819
imp 11820 89
imp 11657 11782
imp 11821 11822
+ 308 2527
+ 127 2576
= 11824 11825
imp 11826 89
all 11827
imp 11828 89
imp 11829 89
all 11830
imp 11831 89
imp 544 11674
all 11833
imp 11834 89
imp 2252 11835
imp 11836 89
imp 11837 89
imp 670 11838
imp 11839 89
imp 11840 11682
imp 11832 11841
all 11842
+ 142 321
+ 127 2581
= 11844 11845
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
all 11850
imp 11851 89
imp 670 11716
all 11853
imp 11854 89
imp 4190 11855
imp 11856 89
imp 11857 89
imp 592 11858
imp 11859 89
imp 11860 11724
imp 11852 11861
all 11862
all 11863
spec 2093 127 2513
spec 11864 5 11865
spec 11843 17 11866
spec 11823 1 11867
imp 5943 1922
+ 1359 5
= 11870 142
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
imp 2140 11875
imp 11876 89
imp 5920 11877
imp 11878 89
imp 11869 11879
imp 11880 89
+ 17 7921
= 11882 11814
imp 11883 89
all 11884
imp 11885 89
imp 11886 89
all 11887
imp 11888 89
imp 11881 11889
imp 1941 8495
= 1944 308
imp 11892 89
all 11893
imp 11894 89
imp 11895 89
imp 555 11896
imp 11897 89
imp 403 11898
imp 11899 89
imp 11891 11900
imp 11901 89
+ 285 416
= 1993 11903
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
all 11908
imp 11909 89
imp 11902 11910
all 11911
spec 2177 17 2513
spec 11912 127 11913
spec 11890 5 11914
mp 2197 11915 2513
mp 11812 11868 11916
mp 2088 11917 2513
mp 2080 11804 11918
intro 11919
intro 11920
gen 11921
gen 11922
gen 11923
gen 11924
mp 2211 11774 11925
intro 11926
imp 1921 206
+ 163 1
= 11929 142
imp 11930 89
imp 2099 11931
imp 11932 89
imp 11933 89
all 11934
imp 11935 89
imp 666 11936
imp 11937 89
imp 11928 11938
imp 11939 89
imp 11940 89
all 11941
= 1733 308
imp 11943 89
imp 599 11944
imp 11945 89
imp 11946 89
all 11947
imp 11948 89
imp 403 11949
imp 11950 89
imp 2117 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
spec 2125 17 2513
spec 11956 5 11957
+ 308 1718
= 2037 11959
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
spec 11964 1 2513
+ 5 70
+ 127 8463
= 11968 11969
spec 2169 0 2513
= 1993 1
+ 163 17
= 11973 1
* 127 0
+ 142 11975
= 1 11976
= 11976 1
+ 127 0
add0 127
law 11980
= 11976 143
refl 11969
law 11983
subst 11982 8463 0 8465 11984
subst 11978 11979 127 11981 11985
subst 11977 11969 127 11986 11984
= 5 127
imp 1921 11988
+ 416 17
= 11990 142
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
imp 896 11995
imp 11996 89
imp 666 11997
imp 11998 89
imp 11989 11999
imp 12000 89
imp 2179 1941
= 162 308
imp 12003 89
imp 2140 12004
imp 12005 89
imp 12006 89
all 12007
imp 12008 89
imp 536 12009
imp 12010 89
imp 12002 12011
imp 12012 89
imp 2179 8495
+ 1718 5
= 12015 308
imp 12016 89
all 12017
imp 12018 89
imp 12019 89
imp 2099 12020
imp 12021 89
imp 536 12022
imp 12023 89
imp 12014 12024
imp 12025 89
imp 12026 11930
imp 12013 12027
imp 5943 1941
= 7 285
imp 12030 89
all 12031
imp 12032 89
+ 4176 1
= 12034 285
imp 12035 89
imp 12033 12036
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 5920 12041
imp 12042 89
imp 12029 12043
imp 12044 89
imp 5943 6152
= 11870 285
imp 12047 89
all 12048
imp 12049 89
imp 12050 89
imp 2140 12051
imp 12052 89
imp 5920 12053
imp 12054 89
imp 12046 12055
imp 12056 89
imp 12057 2142
imp 12045 12058
all 12059
= 2100 292
imp 12061 89
imp 2099 12062
imp 12063 89
imp 12064 89
all 12065
imp 12066 89
imp 666 12067
imp 12068 89
imp 2095 12069
imp 12070 89
= 1 285
imp 1921 12072
= 1924 292
imp 12074 89
all 12075
imp 12076 89
imp 12077 89
imp 599 12078
imp 12079 89
imp 666 12080
imp 12081 89
imp 12073 12082
imp 12083 89
= 1733 285
imp 12084 12085
imp 12071 12086
all 12087
all 12088
spec 2165 127 2513
spec 12089 17 12090
spec 12060 1 12091
spec 12028 5 12092
mp 11940 12093 2513
mp 12001 12094 2513
subst 11974 127 11969 11987 12095
+ 8808 5
= 1 11973
= 11973 42
refl 1944
law 12100
subst 12099 70 8808 8866 12101
subst 12098 1944 12097 12102 12101
+ 5 8808
spec 9138 8808 9139
= 1993 25
refl 11968
law 12107
subst 12106 70 8808 8866 12108
subst 11972 12104 12097 12105 12109
subst 11972 12097 1944 12103 12110
subst 11972 1944 11969 12096 12111
mp 11970 11971 12112
intro 12113
mp 2171 11967 12114
intro 12115
mp 11966 2513 12116
intro 12117
gen 12118
mp 11942 11958 12119
intro 12120
dne 12121
intro 12122
gen 12123
gen 12124
gen 12125
mp 2178 11927 12126
intro 12127
imp 2179 1921
+ 2131 1
= 12130 308
imp 12131 89
imp 2140 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
imp 536 12137
imp 12138 89
imp 12129 12139
imp 12140 89
imp 12026 2104
imp 12141 12142
imp 536 12143
imp 12057 2145
imp 12045 12145
imp 5920 12146
all 12147
imp 12085 89
imp 599 12149
imp 12150 89
imp 12084 12151
imp 12071 12152
imp 666 12153
all 12154
all 12155
spec 2159 127 2513
spec 12156 17 12157
spec 12148 5 12158
spec 12144 1 12159
mp 666 12160 11611
mp 2111 12161 2513
mp 1935 12162 2513
mp 1734 2513 2513
intro 12164
intro 12165
mp 1736 12163 12166
intro 12167
dne 12168
mp 1734 2513 12169
intro 12170
= 619 1
mp 1923 2513 2513
intro 12173
intro 12174
mp 1934 2513 12175
intro 12176
dne 12177
mp 1921 12178 2513
spec 3 1 2513
= 619 13
= 525 1
spec 49 5 2513
= 525 8808
subst 12184 17 0 2513 10844
subst 12182 10750 0 12183 12185
refl 1733
law 12187
subst 12181 69 0 12186 12188
subst 12172 2 1 12180 12189
subst 12172 1 127 12179 12190
mp 1734 2513 12191
intro 12192
mp 2235 12171 12193
intro 12194
dne 12195
intro 12196
intro 12197
gen 12198
gen 12199
gen 12200
gen 12201
mp 2166 12128 12202
intro 12203
mp 2108 2513 2513
intro 12205
intro 12206
mp 2110 2513 12207
intro 12208
dne 12209
mp 666 12210 2513
= 619 142
imp 12212 89
imp 2185 12213
imp 12214 89
= 2186 308
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
imp 2185 12220
imp 12221 89
imp 2130 12217
imp 12223 89
+ 5231 1
= 12225 285
imp 12226 89
imp 12033 12227
imp 12228 89
= 127 1
imp 2180 89
imp 12230 12231
= 4852 308
imp 12233 89
imp 684 12234
imp 12235 89
= 280 285
imp 12237 89
all 12238
imp 12239 89
+ 5231 17
= 12241 285
imp 12242 89
imp 12240 12243
imp 12244 89
+ 2005 1
= 12246 285
imp 12247 89
imp 12033 12248
imp 12249 89
= 142 5
imp 12251 1436
imp 12252 89
imp 12250 12253
imp 12245 12254
= 733 292
imp 12256 89
all 12257
imp 12258 89
* 285 308
+ 12260 127
= 12261 292
imp 12262 89
imp 12259 12263
imp 12264 89
= 7 292
imp 12266 89
all 12267
imp 12268 89
+ 7921 1
= 12270 292
imp 12271 89
imp 12269 12272
imp 12273 89
= 308 5
imp 12230 89
imp 12275 12276
imp 12277 89
imp 12274 12278
imp 12265 12279
all 12280
* 292 285
+ 12282 17
= 12283 320
imp 12284 89
imp 5830 12285
imp 12286 89
= 2528 320
imp 12288 89
imp 2526 12289
imp 12290 89
= 285 5
imp 12292 1436
imp 12293 89
imp 12291 12294
imp 12287 12295
all 12296
all 12297
= 280 318
imp 12299 89
all 12300
imp 12301 89
+ 5388 17
= 12303 318
imp 12304 89
imp 12302 12305
imp 12306 89
+ 321 1
= 12308 318
imp 12309 89
imp 3056 12310
imp 12311 89
imp 12312 1438
imp 12307 12313
all 12314
all 12315
all 12316
= 2132 914
imp 12318 89
imp 2130 12319
imp 12320 89
= 2141 914
imp 12322 89
imp 2140 12323
imp 12324 89
imp 12325 1438
imp 12321 12326
all 12327
all 12328
all 12329
all 12330
spec 2152 308 2513
spec 12331 142 12332
spec 12317 127 12333
spec 12298 5 12334
spec 12281 1 12335
spec 12255 17 12336
mp 12236 12337 2513
mp 12224 12338 2513
mp 2180 2513 2513
intro 12340
intro 12341
mp 12232 12339 12342
intro 12343
dne 12344
subst 12229 5 17 12345 2513
intro 12346
mp 2130 2513 2513
mp 12216 12348 2513
intro 12349
mp 12224 12347 12350
mp 2136 2513 12351
intro 12352
gen 12353
mp 12218 2513 12354
intro 12355
dne 12356
intro 12357
mp 12219 2513 2513
intro 12359
intro 12360
mp 12221 2513 12361
intro 12362
dne 12363
mp 12219 12358 12364
intro 12365
mp 2185 2513 2513
intro 12367
intro 12368
mp 12221 2513 12369
intro 12370
dne 12371
mp 2185 12366 12372
intro 12373
imp 2179 11660
imp 536 12222
imp 12376 89
imp 12375 12377
mp 12376 2513 2513
intro 12379
intro 12380
mp 12378 2513 12381
intro 12382
dne 12383
mp 536 12384 2513
mp 12222 12374 12385
intro 12386
mp 2101 2513 2513
intro 12388
intro 12389
mp 2103 2513 12390
intro 12391
dne 12392
mp 2101 12387 12393
intro 12394
mp 2099 2513 2513
intro 12396
intro 12397
mp 2103 2513 12398
intro 12399
dne 12400
mp 2099 12395 12401
intro 12402
mp 2104 12403 2513
mp 12215 2513 12404
intro 12405
gen 12406
mp 2106 12211 12407
intro 12408
dne 12409
intro 12410
intro 12411
intro 12412
gen 12413
gen 12414
gen 12415
gen 12416
mp 2160 12204 12417
intro 12418
= 308 208
imp 12420 89
all 12421
spec 514 142 2513
= 263 279
imp 12424 89
all 12425
imp 12426 89
= 263 732
imp 12428 89
all 12429
imp 12430 89
= 733 5
imp 12432 89
all 12433
imp 12434 89
imp 12435 407
imp 12431 12436
spec 5930 183 5931
spec 12437 142 12438
imp 112 398
spec 190 0 2513
spec 12440 17 12441
mp 11604 12442 11606
mp 12427 12439 12443
intro 12348
intro 12445
mp 2135 2513 12446
intro 12447
dne 12448
mp 2130 12444 12449
mp 5920 12423 12450
= 142 17
imp 1434 89
imp 12452 12453
imp 12454 89
= 733 6
imp 12456 89
all 12457
imp 12458 89
* 208 142
+ 12460 127
= 12461 285
imp 12462 89
imp 12459 12463
imp 12464 89
* 208 17
+ 12466 5
= 12467 285
imp 12468 89
imp 188 12469
imp 12470 89
= 128 308
imp 12472 89
all 12473
imp 12474 89
= 5912 127
imp 12476 89
all 12477
imp 12478 89
= 8 285
imp 12480 89
all 12481
imp 12482 89
= 308 1
imp 12483 12484
imp 5925 12485
spec 229 142 2513
spec 12486 17 12487
= 280 183
imp 12489 89
all 12490
imp 12491 89
* 6 127
+ 12493 17
= 12494 292
+ 58 142
= 12496 292
imp 12497 540
imp 12495 12498
imp 12492 12499
= 733 279
imp 12501 89
all 12502
imp 12503 89
* 183 5
+ 12505 127
= 12506 320
* 183 1
+ 12508 308
= 12509 320
imp 12510 219
imp 12507 12511
imp 12504 12512
all 12513
= 981 732
imp 12515 89
all 12516
imp 12517 89
* 279 5
+ 12519 142
= 12520 318
= 758 318
imp 12522 219
imp 12521 12523
imp 12518 12524
all 12525
all 12526
= 740 914
= 743 914
imp 12529 219
imp 12528 12530
imp 738 12531
all 12532
all 12533
all 12534
= 740 921
= 743 921
imp 12537 219
imp 12536 12538
imp 738 12539
all 12540
all 12541
all 12542
all 12543
spec 752 285 2513
spec 12544 1 12545
spec 12535 5 12546
spec 12527 127 12547
spec 12514 17 12548
spec 12500 142 12549
mp 188 12550 2513
mp 12468 12551 2513
mp 12462 12552 2513
mp 12479 12488 12553
= 981 183
imp 12555 89
all 12556
imp 12557 89
* 6 308
+ 12559 142
= 12560 292
+ 58 17
= 12562 292
imp 12563 12483
imp 12561 12564
imp 12558 12565
= 964 279
imp 12567 89
all 12568
imp 12569 89
+ 12505 308
= 12571 320
+ 12508 127
= 12573 320
imp 12574 219
imp 12572 12575
imp 12570 12576
all 12577
= 1397 732
imp 12579 89
all 12580
imp 12581 89
+ 12519 285
= 12583 318
imp 12584 12523
imp 12582 12585
all 12586
all 12587
spec 12535 127 12546
spec 12588 5 12589
spec 12578 142 12590
spec 12566 17 12591
mp 12459 12592 2513
mp 12462 12593 2513
mp 12468 12594 2513
mp 12475 12554 12595
mp 12452 2513 12596
+ 12460 5
= 12461 12598
+ 1 142
= 12600 42
imp 12601 12452
+ 1 308
= 12603 13
imp 12604 12275
all 12605
spec 46 127 2513
spec 12606 5 12607
spec 12602 12460 12608
= 12560 1
= 292 1
= 12494 12562
subst 6152 142 17 12596 6610
refl 12467
law 12614
subst 12612 17 142 12613 12615
= 1 12494
subst 12617 12467 285 2513 12615
subst 12611 12467 12598 12616 12618
subst 12610 285 12598 12619 2513
mp 12599 12609 12620
mp 1434 12597 12621
intro 12622
intro 12623
mp 12468 2513 2513
intro 12625
intro 12626
mp 12470 2513 12627
intro 12628
dne 12629
mp 12468 12624 12630
intro 12631
mp 188 2513 2513
intro 12633
intro 12634
mp 12470 2513 12635
intro 12636
dne 12637
mp 188 12632 12638
intro 12639
+ 2375 17
= 12641 292
imp 12642 89
imp 1882 12643
imp 12644 89
subst 12645 308 208 2513 2513
mp 12471 12640 12646
intro 12647
mp 12462 2513 2513
intro 12649
intro 12650
mp 12464 2513 12651
intro 12652
dne 12653
mp 12462 12648 12654
intro 12655
mp 12459 2513 2513
intro 12657
intro 12658
mp 12464 2513 12659
intro 12660
dne 12661
mp 12459 12656 12662
intro 12663
= 981 5
imp 12665 89
all 12666
imp 12667 89
+ 11307 142
= 12669 292
imp 12670 89
imp 12668 12671
imp 12672 89
subst 12673 308 208 2513 2513
mp 12465 12664 12674
mp 12455 2513 12675
intro 12676
gen 12677
mp 12422 12451 12678
intro 12679
dne 12680
intro 12681
intro 12682
gen 12683
gen 12684
gen 12685
gen 12686
gen 12687
gen 12688
mp 2153 12419 12689
intro 12690
= 1733 142
imp 12692 89
imp 599 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 407 12701
spec 1745 5 2513
spec 12702 1 12703
spec 2564 1 2565
mp 112 12705 7441
subst 206 0 1 2513 2570
mp 206 2513 12707
intro 12708
mp 2562 12706 12709
mp 407 12704 12710
imp 11942 89
imp 2179 206
imp 2145 89
all 12714
imp 12715 89
imp 536 12716
imp 12717 89
imp 12713 12718
imp 12719 89
imp 12720 89
all 12721
imp 12722 89
spec 12721 5 2513
imp 2104 12141
imp 2145 12045
all 12726
imp 12151 12071
all 12728
all 12729
spec 2115 127 2513
spec 12730 17 12731
spec 12727 5 12732
spec 12725 1 12733
mp 1737 12734 2513
mp 2111 12724 12735
intro 12736
mp 12723 2513 12737
intro 12738
gen 12739
mp 1739 2513 12740
intro 12741
dne 12742
mp 12712 2513 12743
intro 12744
gen 12745
mp 1742 12711 12746
intro 12747
dne 12748
mp 2124 2513 12749
intro 12750
= 0 0
imp 206 12752
* 5 0
+ 12754 1
= 12755 17
imp 12756 89
imp 555 12757
imp 12758 89
imp 12759 89
all 12760
imp 12761 89
imp 407 12762
imp 12763 89
imp 12753 12764
imp 12765 89
spec 2122 0 2513
intro 2570
mp 12753 2513 12768
mp 407 5911 2513
mp 2561 12770 6048
intro 12771
dne 12772
intro 12773
mp 12763 12769 12774
intro 12775
mp 12766 12767 12776
intro 12777
mp 2124 2513 12778
intro 12779
mp 207 12751 12780
intro 12781
dne 12782
gen 12783
gen 12784
mp 2126 12691 12785
intro 12786
spec 5909 17 5910
= 263 183
imp 12789 89
all 12790
imp 12791 89
imp 201 407
imp 12792 12793
spec 5930 208 5931
spec 12794 17 12795
spec 12440 1 12441
mp 112 12797 7441
mp 398 12796 12798
mp 1736 2513 11615
intro 12800
dne 12801
mp 599 12799 12802
mp 666 12788 12803
subst 1922 17 0 2513 7854
mp 11599 12804 12805
intro 12806
dne 12807
intro 12808
mp 2095 2513 12809
spec 2105 1 2513
mp 1737 12811 2513
intro 12812
intro 12813
mp 2108 12810 12814
intro 12815
intro 12816
gen 12817
gen 12818
gen 12819
gen 12820
mp 2116 12787 12821
intro 12822
+ 127 69
+ 0 70
= 12824 12825
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
spec 2003 1 2513
spec 2002 5 12833
+ 142 69
= 12835 12825
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
+ 142 70
= 12824 12843
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
all 12848
imp 12849 89
+ 142 163
+ 308 416
= 12851 12852
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
+ 308 163
+ 17 416
= 12860 12861
imp 12862 89
all 12863
imp 12864 89
imp 12865 89
all 12866
imp 12867 89
= 12851 12861
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
imp 12868 12875
imp 12859 12876
+ 308 1763
= 12878 2047
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
= 12878 2038
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
all 12890
imp 12891 89
imp 2045 12892
imp 12885 12893
all 12894
spec 2035 1 2513
spec 2034 5 12896
spec 12895 17 12897
spec 12877 0 12898
+ 127 70
= 12835 12900
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
= 1993 12852
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
imp 12868 12914
spec 2057 1 2513
spec 2056 17 12916
spec 12915 5 12917
+ 308 7921
+ 17 2488
= 12919 12920
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
all 12925
imp 12926 89
imp 12927 12868
imp 10781 12928
= 416 285
imp 12930 89
all 12931
imp 12932 89
+ 127 2527
+ 17 2576
= 12934 12935
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 12942 2045
imp 12933 12943
all 12944
spec 2067 1 2513
spec 2066 127 12946
spec 12945 17 12947
spec 12929 5 12948
mp 2077 2513 2513
intro 12950
intro 12951
mp 2079 2513 12952
intro 12953
dne 12954
mp 670 2513 2513
intro 12956
intro 12957
mp 2076 12955 12958
intro 12959
dne 12960
mp 670 12949 12961
mp 2014 12962 2513
mp 12907 12918 12963
mp 12850 12899 12964
spec 2070 1 2513
spec 2069 17 12966
mp 592 2513 2513
intro 12968
intro 12969
mp 2079 2513 12970
intro 12971
dne 12972
mp 592 12967 12973
mp 12842 12965 12974
mp 12832 12834 12975
mp 446 2513 12976
mp 670 2513 12961
imp 2252 592
imp 544 12979
all 12980
imp 12981 89
imp 10781 12982
imp 12983 89
imp 12984 89
imp 10665 12985
mp 12984 2513 2513
intro 12987
intro 12988
mp 12986 2513 12989
intro 12990
dne 12991
mp 12981 2513 2513
intro 12993
intro 12994
mp 12983 12992 12995
intro 12996
dne 12997
spec 12980 1 12998
+ 308 69
= 13000 12825
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
spec 2002 127 12833
= 13000 12843
imp 13009 89
all 13010
imp 13011 89
imp 13012 89
all 13013
imp 13014 89
+ 285 163
= 13016 12852
imp 13017 89
all 13018
imp 13019 89
imp 13020 89
all 13021
imp 13022 89
= 13016 12861
imp 13024 89
all 13025
imp 13026 89
imp 13027 89
all 13028
imp 13029 89
imp 12868 13030
imp 13023 13031
+ 292 1763
= 13033 2047
imp 13034 89
all 13035
imp 13036 89
imp 13037 89
all 13038
imp 13039 89
= 13033 2038
imp 13041 89
all 13042
imp 13043 89
imp 13044 89
all 13045
imp 13046 89
imp 2045 13047
imp 13040 13048
all 13049
spec 2034 127 12896
spec 13050 17 13051
spec 13032 0 13052
+ 308 70
= 12835 13054
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
spec 12915 127 12917
= 70 285
imp 13063 89
all 13064
imp 13065 89
= 11824 12935
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
imp 13073 12868
imp 13066 13074
= 416 292
imp 13076 89
all 13077
imp 13078 89
+ 127 321
+ 17 2581
= 13080 13081
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
all 13086
imp 13087 89
imp 13088 2045
imp 13079 13089
all 13090
spec 2066 142 12946
spec 13091 17 13092
spec 13075 127 13093
mp 544 13094 2513
+ 142 2488
= 12919 13096
imp 13097 89
all 13098
imp 13099 89
imp 13100 89
all 13101
imp 13102 89
+ 285 2527
= 13104 12935
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
+ 17 2527
+ 285 2576
= 13112 13113
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
all 13118
imp 13119 89
imp 13111 13120
+ 17 321
= 13122 11845
imp 13123 89
all 13124
imp 13125 89
imp 13126 89
all 13127
imp 13128 89
imp 13088 13129
all 13130
spec 2057 142 2513
spec 13131 127 13132
spec 13121 17 13133
mp 13103 13134 2513
mp 11821 13095 13135
mp 13061 13062 13136
mp 13015 13053 13137
mp 592 12967 2513
mp 12842 13138 13139
mp 13007 13008 13140
mp 670 12999 13141
mp 544 13142 2513
intro 13143
intro 13144
gen 13145
mp 2082 12978 13146
intro 13147
mp 2085 12977 13148
intro 13149
intro 13150
intro 13151
gen 13152
gen 13153
gen 13154
gen 13155
mp 2094 12823 13156
intro 13157
+ 0 1718
= 2037 13159
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
all 13164
imp 13165 89
+ 17 11975
= 13167 1994
imp 13168 89
all 13169
imp 13170 89
spec 13164 0 2513
+ 5 8463
= 13173 12825
spec 13169 1 2513
= 13167 1
= 163 1
+ 0 163
= 1 13178
= 13178 1
+ 0 8808
spec 3 8808 2513
= 13178 2
refl 12825
law 13184
subst 13183 70 8808 8866 13185
subst 13180 13181 8808 13182 13186
subst 13179 12825 8808 13187 13185
subst 13177 8808 12825 13188 8866
subst 10942 70 5 2513 10944
subst 1435 70 12825 13189 13190
+ 5 0
add0 5
law 13193
= 13167 25
refl 13173
law 13196
subst 13195 8463 0 8465 13197
subst 13176 13192 5 13194 13198
subst 13176 5 12825 13191 13199
mp 13174 13175 13200
intro 13201
mp 13171 13172 13202
intro 13203
mp 13166 2513 13204
intro 13205
gen 13206
mp 1900 2513 13207
intro 13208
dne 13209
intro 13210
gen 13211
gen 13212
mp 2071 13158 13213
intro 13214
+ 127 2488
= 11813 13216
imp 13217 89
all 13218
imp 13219 89
imp 13220 89
all 13221
imp 13222 89
+ 142 2576
= 11824 13224
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
all 13229
imp 13230 89
+ 285 321
+ 308 2581
= 13232 13233
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
* 292 525
+ 308 13241
= 13242 13224
imp 13243 89
all 13244
imp 13245 89
spec 13238 69 2513
* 285 69
+ 142 13248
* 285 70
+ 127 13250
= 13249 13251
spec 13244 70 2513
= 13242 1
* 1582 5
+ 142 13255
* 5306 17
+ 308 13257
= 13258 1
+ 308 1582
= 13260 1
= 11813 1
+ 127 11152
* 5306 5
+ 142 13264
= 13265 1
* 17 285
* 1 13267
+ 13268 127
* 292 163
+ 142 13270
= 1 13271
= 13271 1
+ 127 13268
= 143 12600
spec 15 127 2513
spec 13275 13268 13276
= 13271 143
= 13270 1
* 285 8808
* 292 2372
= 13281 1
* 1 1582
* 5 5306
= 13284 59
= 2576 7549
spec 66 285 2513
spec 13286 17 13287
refl 13283
law 13289
subst 13285 1582 13267 13288 13290
* 1362 17
* 6087 1
* 5 2576
= 13293 13294
spec 85 285 8859
spec 13295 17 13296
* 2488 17
* 2527 127
= 13299 2375
spec 13286 1 13287
refl 13298
law 13302
subst 13300 2488 1362 13301 13303
= 1 13299
* 2527 1
* 292 59
= 13306 13307
* 321 1
* 320 59
= 13309 13310
all 13311
spec 86 285 2513
spec 13312 1 13313
spec 13308 17 13314
subst 13305 13298 13280 13315 13303
subst 13282 13298 13292 13304 13316
subst 13282 13292 13283 13297 13317
subst 13282 13283 13268 13291 13318
= 13270 2576
refl 13250
law 13321
subst 13320 70 8808 8866 13322
subst 13279 13280 13268 13319 13323
refl 13251
law 13325
subst 13278 13250 13268 13324 13326
subst 13273 13274 13269 13277 13327
subst 13272 13251 13269 13328 13326
= 13265 143
= 13264 1
* 13267 1
* 127 292
* 13333 5
= 13334 1
* 17 1362
* 127 6087
= 13337 1
* 8808 285
spec 8858 285 8860
* 70 285
* 163 292
= 13342 7549
refl 13341
law 13344
subst 13343 70 8808 8866 13345
= 1 13342
spec 8801 285 8871
subst 13347 13341 13336 13348 13345
subst 13338 13341 13339 13346 13349
subst 13338 13339 13268 13340 13350
* 17 2488
* 127 2527
= 13353 416
refl 13352
law 13355
subst 13354 2488 1362 13301 13356
* 13333 1
* 127 2576
= 13358 13359
spec 8819 285 8820
spec 13360 1 13361
subst 13335 13352 13336 13357 13362
subst 13335 13336 13268 13351 13363
= 13264 64
refl 11152
law 13366
subst 13365 1582 13267 13288 13367
subst 13331 13332 13268 13364 13368
refl 13263
law 13370
subst 13330 11152 13268 13369 13371
subst 13266 13274 13269 13277 13372
subst 13266 13269 13251 13329 13373
+ 142 64
= 11813 13375
= 1 5306
refl 1582
law 13378
subst 13377 1582 308 2513 13379
refl 2007
law 13381
subst 13376 308 1582 13380 13382
subst 13262 13263 13251 13374 13383
subst 13261 2007 13251 13384 2513
+ 308 8808
= 13258 13386
refl 13256
law 13388
subst 13387 1582 308 2513 13389
subst 13259 2006 13251 13385 13390
* 5 13267
+ 13392 142
= 1 13258
+ 142 13392
= 5912 12603
spec 15 142 2513
spec 13396 13392 13397
= 13258 5912
= 13257 1
* 13267 5
* 13333 17
= 13402 1
* 17 1358
* 127 7920
= 13405 1
* 4889 285
spec 8798 285 8804
* 69 285
* 525 292
= 13410 7549
refl 13409
law 13412
subst 13411 69 4889 4913 13413
= 1 13410
spec 8815 285 8821
subst 13415 13409 13404 13416 13413
subst 13406 13409 13407 13414 13417
subst 13406 13407 13392 13408 13418
* 17 7921
* 127 5311
= 13421 416
spec 13286 5 13287
refl 13420
law 13424
subst 13422 7921 1358 13423 13425
spec 13360 5 13361
subst 13403 13420 13404 13426 13427
subst 13403 13404 13392 13419 13428
= 13257 8808
refl 13255
law 13431
subst 13430 1582 13267 13288 13432
subst 13400 13401 13392 13429 13433
subst 13399 13255 13392 13434 13389
subst 13259 13395 13393 13398 13435
subst 13394 13256 13393 13436 13389
= 13242 5912
= 13241 1
* 285 4889
* 292 2271
= 13441 1
* 5 1582
* 17 5306
= 13444 70
refl 13443
law 13446
subst 13445 1582 13267 13288 13447
* 1358 17
* 7920 1
* 17 2576
= 13450 13451
spec 8802 285 8803
spec 13452 17 13453
* 7921 17
* 5311 127
= 13456 2375
refl 13455
law 13458
subst 13457 7921 1358 13423 13459
= 1 13456
* 5311 1
* 292 70
= 13462 13463
spec 13312 5 13313
spec 13464 17 13465
subst 13461 13455 13440 13466 13459
subst 13442 13455 13449 13460 13467
subst 13442 13449 13443 13454 13468
subst 13442 13443 13392 13448 13469
= 13241 2576
refl 13248
law 13472
subst 13471 69 4889 4913 13473
subst 13439 13440 13392 13470 13474
refl 13249
law 13476
subst 13438 13248 13392 13475 13477
subst 13254 13395 13393 13398 13478
subst 13254 13393 13256 13437 13479
subst 13254 13256 13251 13391 13480
mp 13252 13253 13481
intro 13482
mp 13246 13247 13483
intro 13484
mp 13240 2513 13485
intro 13486
gen 13487
mp 2010 2513 13488
intro 13489
dne 13490
mp 13231 2513 13491
intro 13492
gen 13493
mp 2013 2513 13494
intro 13495
dne 13496
mp 13223 2513 13497
intro 13498
gen 13499
mp 2061 2513 13500
intro 13501
dne 13502
intro 13503
intro 13504
gen 13505
gen 13506
gen 13507
gen 13508
mp 2068 13215 13509
intro 13510
spec 11819 1 2513
= 2038 2037
spec 11807 5 2513
+ 142 4176
= 1 13515
refl 2037
law 13517
subst 13516 2037 2038 2513 13518
mp 13513 13514 13519
intro 13520
mp 11809 13512 13521
intro 13522
mp 11821 2513 13523
intro 13524
gen 13525
mp 2041 2513 13526
intro 13527
dne 13528
mp 11812 2513 13529
intro 13530
gen 13531
mp 2044 2513 13532
intro 13533
dne 13534
intro 13535
gen 13536
gen 13537
gen 13538
mp 2058 13511 13539
intro 13540
= 12919 13216
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
= 13104 13224
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
all 13553
imp 13554 89
+ 292 321
= 13556 13233
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
+ 320 7992
+ 285 2837
= 13564 13565
imp 13566 89
all 13567
imp 13568 89
imp 13569 89
all 13570
imp 13571 89
* 320 148
+ 292 13573
= 13574 13233
imp 13575 89
all 13576
imp 13577 89
spec 13570 150 2513
* 292 150
+ 285 13580
* 292 25
+ 142 13582
= 13581 13583
spec 13576 25 2513
= 13574 1
+ 285 5306
+ 13587 2527
* 320 142
+ 292 13589
+ 13590 5393
= 13591 1
+ 308 5311
+ 13593 2527
+ 285 5388
+ 13595 5393
= 13596 1
+ 11824 5311
+ 285 5393
+ 13599 5388
= 13600 1
+ 13224 5311
+ 308 321
+ 13603 5388
= 13604 1
+ 7920 142
+ 7549 13606
* 320 150
+ 308 13608
= 1 13609
= 13609 1
+ 7549 7920
+ 142 13612
+ 7648 7933
+ 308 13614
= 13615 1
+ 142 7920
+ 7549 13617
+ 308 7933
+ 7648 13619
+ 7648 1
= 13620 13621
spec 13396 7920 13397
refl 13618
law 13624
subst 13622 13617 13606 13623 13625
+ 308 13621
+ 7648 5912
= 13627 13628
+ 285 8
+ 5 5921
= 13630 13631
all 13632
spec 34 142 2513
spec 13633 7549 13634
spec 13629 7920 13635
subst 13616 13618 13607 13626 13636
= 13609 5912
= 13608 1
* 292 42
+ 5 127
* 320 13641
= 13642 1
+ 2576 5311
+ 321 5388
= 13645 1
+ 7549 5311
+ 7648 5388
= 13648 13621
spec 6098 17 6099
refl 13647
law 13651
subst 13649 5311 7920 13650 13652
+ 1 5388
= 13645 13654
spec 6098 1 6099
refl 13644
law 13657
subst 13655 2576 7549 13656 13658
subst 13646 13647 13612 13653 13659
* 320 8
+ 321 2581
= 13661 13662
* 318 8
+ 7992 2837
= 13664 13665
all 13666
spec 74 292 2513
spec 13667 1 13668
spec 13663 17 13669
subst 13643 13644 13612 13660 13670
= 13608 2581
spec 9607 1 9608
refl 13582
law 13674
subst 13672 25 42 13673 13675
subst 13639 13640 13612 13671 13676
refl 13583
law 13678
subst 13638 13582 13612 13677 13679
subst 13611 13613 13607 13637 13680
subst 13610 13583 13607 13681 13679
+ 7549 142
+ 13683 7920
+ 7648 308
+ 13685 7933
= 13686 1
+ 13685 1
= 13688 13628
+ 319 5
+ 13690 1
+ 319 8
= 13691 13692
all 13693
spec 23 7549 2513
spec 13694 142 13695
spec 13689 7920 13696
subst 13687 13618 13607 13626 13697
+ 13683 5311
+ 13685 5388
= 13700 13688
refl 13699
law 13702
subst 13701 5311 7920 13650 13703
= 13604 13654
= 13603 1
+ 142 7549
spec 13396 7549 13397
= 13603 5912
refl 13224
law 13710
subst 13709 2576 7549 13656 13711
subst 13706 13707 13683 13708 13712
refl 13602
law 13714
subst 13705 13224 13683 13713 13715
subst 13605 13699 13684 13704 13716
subst 13605 13684 13607 13698 13717
subst 13605 13607 13583 13682 13718
= 13600 13654
refl 13598
law 13721
subst 13720 11824 13224 2513 13722
subst 13601 13602 13583 13719 13723
+ 7920 308
+ 6087 13725
= 1 13600
+ 6087 308
+ 13728 7920
* 17 320
+ 13730 285
+ 13731 7933
= 13732 1
+ 308 7920
+ 6087 13734
+ 285 7933
+ 13730 13736
+ 13730 1
= 13737 13738
+ 1 285
= 5921 13740
spec 15 308 2513
spec 13741 7920 13742
refl 13735
law 13744
subst 13739 13734 13725 13743 13745
+ 13731 1
+ 13730 5921
= 13747 13748
* 127 318
+ 13750 5
+ 13751 1
+ 13750 8
= 13752 13753
all 13754
spec 23 6087 2513
spec 13755 308 13756
spec 13749 7920 13757
subst 13733 13735 13726 13746 13758
+ 13728 5311
+ 13731 5388
= 13761 13747
refl 13760
law 13763
subst 13762 5311 7920 13650 13764
= 13599 1
+ 308 6087
spec 13741 6087 13742
= 13599 5921
refl 11824
law 13770
subst 13769 2527 6087 6100 13771
subst 13766 13767 13728 13768 13772
subst 13720 11824 13728 13773 13722
subst 13601 13760 13729 13765 13774
subst 13601 13729 13726 13759 13775
subst 13727 13598 13726 13776 13722
+ 13725 6087
+ 7933 285
+ 13779 13730
= 13780 1
+ 7920 13728
+ 7933 13738
+ 7933 1
+ 13730 13784
= 13783 13785
* 142 318
+ 13787 8
+ 13787 1
+ 5 13789
= 13788 13790
all 13791
spec 34 7920 2513
spec 13792 6087 13793
spec 13786 308 13794
+ 7920 13767
+ 285 13730
+ 7933 13797
= 13798 13784
refl 13796
law 13800
subst 13799 13767 13728 13768 13801
+ 13779 1
+ 7933 5921
= 13803 13804
+ 13787 5
+ 13806 1
= 13807 13788
all 13808
spec 23 7920 2513
spec 13809 308 13810
spec 13805 6087 13811
subst 13781 13796 13782 13802 13812
subst 13781 13782 13726 13795 13813
+ 13725 2527
+ 13779 5393
= 13816 13803
refl 13815
law 13818
subst 13817 2527 6087 6100 13819
+ 1 5393
= 13596 13821
= 13595 1
= 13595 5921
refl 13593
law 13825
subst 13824 5311 7920 13650 13826
subst 13823 13734 13725 13743 13827
refl 13594
law 13829
subst 13822 13593 13725 13828 13830
subst 13597 13815 13778 13820 13831
subst 13597 13778 13726 13814 13832
subst 13597 13726 13598 13777 13833
subst 13597 13598 13583 13724 13834
= 13591 13821
refl 13588
law 13837
subst 13836 13587 13593 2513 13838
subst 13592 13594 13583 13835 13839
+ 13333 285
+ 6087 13841
= 1 13591
+ 13841 6087
* 142 320
+ 13845 292
+ 13846 13730
= 13847 1
+ 6087 285
+ 13333 13849
+ 13845 13738
+ 13845 1
+ 13730 13852
= 13851 13853
+ 1051 8
+ 1051 1
+ 5 13856
= 13855 13857
all 13858
spec 34 13333 2513
spec 13859 6087 13860
spec 13854 285 13861
+ 285 6087
+ 13333 13863
+ 292 13730
+ 13845 13865
= 13866 13852
+ 1 292
= 6021 13868
spec 15 285 2513
spec 13869 6087 13870
refl 13864
law 13872
subst 13867 13863 13849 13871 13873
+ 13846 1
+ 13845 6021
= 13875 13876
+ 1051 5
+ 13878 1
= 13879 13855
all 13880
spec 23 13333 2513
spec 13881 285 13882
spec 13877 6087 13883
subst 13848 13864 13850 13874 13884
subst 13848 13850 13842 13862 13885
+ 13841 2527
+ 13846 5393
= 13888 13875
refl 13887
law 13890
subst 13889 2527 6087 6100 13891
= 13590 1
+ 285 13333
spec 13869 13333 13870
= 13590 6021
spec 6098 127 6099
refl 13587
law 13898
subst 13896 5306 13333 13897 13899
subst 13893 13894 13841 13895 13900
subst 13836 13587 13841 13901 13838
subst 13592 13887 13844 13892 13902
subst 13592 13844 13842 13886 13903
subst 13843 13588 13842 13904 13838
+ 6087 13333
+ 285 13906
+ 13730 13845
+ 292 13908
= 13909 1
+ 6087 13894
+ 292 13845
+ 13730 13912
= 13913 13738
refl 13911
law 13915
subst 13914 13894 13841 13895 13916
+ 292 13738
+ 13730 6021
= 13918 13919
+ 320 8
+ 320 1
+ 5 13922
= 13921 13923
all 13924
spec 34 285 2513
spec 13925 6087 13926
spec 13920 13333 13927
subst 13910 13911 13842 13917 13928
= 13574 6021
= 13573 1
* 292 13641
+ 17 142
* 320 13933
= 13934 1
+ 2527 5306
+ 5393 13589
= 13937 1
+ 6087 5306
+ 13730 13589
= 13940 13738
refl 13939
law 13942
subst 13941 5306 13333 13897 13943
+ 1 13589
= 13937 13945
refl 13936
law 13947
subst 13946 2527 6087 6100 13948
subst 13938 13939 13906 13944 13949
* 320 25
+ 5393 2581
= 13951 13952
spec 13667 5 13668
spec 13953 127 13954
subst 13935 13936 13906 13950 13955
= 13573 2581
spec 13275 5 13276
refl 13580
law 13959
subst 13957 150 13641 13958 13960
subst 13931 13932 13906 13956 13961
refl 13581
law 13963
subst 13930 13580 13906 13962 13964
subst 13586 13907 13842 13929 13965
subst 13586 13842 13588 13905 13966
subst 13586 13588 13583 13840 13967
mp 13584 13585 13968
intro 13969
mp 13578 13579 13970
intro 13971
mp 13572 2513 13972
intro 13973
gen 13974
mp 13227 2513 13975
intro 13976
dne 13977
mp 13563 2513 13978
intro 13979
gen 13980
mp 13230 2513 13981
intro 13982
dne 13983
mp 13555 2513 13984
intro 13985
gen 13986
mp 2010 2513 13987
intro 13988
dne 13989
mp 13548 2513 13990
intro 13991
gen 13992
mp 2013 2513 13993
intro 13994
dne 13995
intro 13996
intro 13997
gen 13998
gen 13999
gen 14000
gen 14001
mp 2036 13541 14002
intro 14003
+ 127 161
= 1718 14005
imp 14006 89
all 14007
imp 14008 89
= 1718 161
imp 14010 89
all 14011
imp 14012 89
= 1359 9885
imp 14014 89
all 14015
imp 14016 89
= 1359 142
imp 14018 89
all 14019
imp 14020 89
imp 14017 14021
imp 6755 14022
= 2488 18
imp 14024 89
all 14025
imp 14026 89
= 2488 17
imp 14028 89
all 14029
imp 14030 89
imp 14027 14031
imp 6824 14032
all 14033
spec 1991 127 2513
spec 14034 17 14035
spec 14023 163 14036
= 163 163
spec 14011 5 2513
refl 163
law 14040
mp 14038 14039 14041
intro 14042
mp 14013 14037 14043
= 416 1993
spec 14007 1 2513
= 1763 1
= 1 14005
refl 1993
law 14049
subst 14048 1993 1994 2513 14050
+ 0 1763
= 1 14052
= 14052 1
+ 0 2375
spec 3 2375 2513
= 14052 2
refl 1994
law 14058
subst 14057 416 2375 4905 14059
subst 14054 14055 2375 14056 14060
subst 14053 1994 2375 14061 14059
subst 14047 2375 1994 14062 4905
subst 14047 1994 1993 14051 14063
mp 14045 14046 14064
intro 14065
mp 14009 14044 14066
mp 2062 2513 14067
intro 14068
gen 14069
mp 1997 2513 14070
intro 14071
dne 14072
mp 420 2513 14073
intro 14074
gen 14075
mp 2000 2513 14076
intro 14077
dne 14078
intro 14079
gen 14080
gen 14081
mp 2004 14004 14082
intro 14083
+ 5 17
= 416 14085
imp 14086 89
all 14087
imp 14088 89
= 1718 18
imp 14090 89
all 14091
imp 14092 89
imp 14093 1722
imp 6624 14094
= 1359 18
imp 14096 89
all 14097
imp 14098 89
imp 14099 6755
imp 11089 14100
all 14101
spec 1986 17 2513
spec 14102 1 14103
spec 14095 5 14104
mp 1605 14105 2513
spec 9138 1 9139
subst 1722 8 13 14107 2513
mp 14089 14106 14108
intro 14109
intro 14110
gen 14111
gen 14112
gen 14113
mp 1992 14084 14114
intro 14115
+ 127 17
= 1718 14117
imp 14118 89
all 14119
+ 142 127
+ 14121 1
= 14122 142
imp 14123 89
all 14124
imp 14125 89
spec 102 142 2513
subst 6824 0 17 12805 14127
intro 14128
= 128 0
imp 14130 89
all 14131
imp 14132 89
spec 1909 17 2513
+ 127 142
+ 14135 1
+ 0 142
= 14136 14137
imp 14138 89
all 14139
imp 14140 89
+ 9885 1
+ 0 5
= 14142 14143
imp 14144 89
all 14145
imp 14146 89
= 143 0
imp 14148 89
all 14149
imp 14150 89
imp 14147 14151
+ 648 1
= 14153 18
imp 14154 89
all 14155
imp 14156 89
= 5912 17
imp 14158 89
all 14159
imp 14160 89
imp 14157 14161
all 14162
spec 181 17 2513
spec 14163 0 14164
spec 14152 127 14165
= 14122 14137
imp 14167 89
all 14168
imp 14169 89
= 14136 14121
imp 14171 89
all 14172
imp 14173 89
+ 142 308
+ 14175 1
+ 308 142
= 14176 14177
imp 14178 89
all 14179
imp 14180 89
+ 14177 1
= 14182 5
imp 14183 89
all 14184
imp 14185 89
= 14176 5
imp 14187 89
all 14188
imp 14189 89
imp 14186 14190
imp 14181 14191
+ 0 127
+ 308 285
+ 14194 1
= 14195 17
imp 14196 89
all 14197
imp 14198 89
= 14195 5
imp 14200 89
all 14201
imp 14202 89
imp 123 14203
imp 14199 14204
all 14205
+ 17 127
spec 140 14207 2513
spec 14206 14117 14208
spec 14192 14193 14209
= 14207 14117
= 14135 1
imp 14212 14190
spec 125 14207 2513
spec 14213 14117 14214
= 1 14121
spec 13275 17 13276
refl 14117
law 14218
subst 14216 14117 14207 14217 14219
mp 14211 14215 14220
mp 14174 14210 14221
= 143 14137
imp 14223 89
all 14224
imp 14225 89
= 14182 308
imp 14227 89
all 14228
imp 14229 89
imp 5916 14186
imp 14230 14231
+ 285 308
+ 14233 1
= 14234 17
imp 14235 89
all 14236
imp 14237 89
= 14234 5
imp 14239 89
all 14240
imp 14241 89
imp 123 14242
imp 14238 14243
all 14244
spec 140 14117 2513
spec 14245 127 14246
spec 14232 14193 14247
mp 14126 14248 2513
= 127 14193
= 142 1
imp 14251 5916
spec 125 127 2513
spec 14252 14193 14253
= 1 14137
spec 3 127 2513
refl 14193
law 14257
subst 14255 14193 127 14256 14258
mp 14250 14254 14259
mp 14226 14249 14260
mp 14170 14222 14261
mp 14141 14166 14262
mp 14133 14134 14263
mp 1921 14129 14264
intro 14265
= 12246 142
imp 14267 89
all 14268
imp 14269 89
= 14122 2005
imp 14271 89
all 14272
imp 14273 89
= 14182 1582
imp 14275 89
all 14276
imp 14277 89
+ 1582 1
= 14279 5
imp 14280 89
all 14281
imp 14282 89
imp 14283 14186
imp 14278 14284
spec 14245 1718 14246
spec 14285 127 14286
= 14117 1718
= 14121 1
imp 14289 14186
spec 125 14117 2513
spec 14290 1718 14291
= 1 2005
refl 1718
law 14294
subst 14293 1718 14117 2513 14295
mp 14288 14292 14296
mp 14274 14287 14297
= 12034 142
imp 14299 89
all 14300
imp 14301 89
= 12246 4176
imp 14303 89
all 14304
imp 14305 89
= 14279 1578
imp 14307 89
all 14308
imp 14309 89
+ 1578 1
= 14311 5
imp 14312 89
all 14313
imp 14314 89
imp 14315 14283
imp 14310 14316
+ 5306 1
= 14318 17
imp 14319 89
all 14320
imp 14321 89
= 14318 5
imp 14323 89
all 14324
imp 14325 89
imp 123 14326
imp 14322 14327
all 14328
spec 140 1718 2513
spec 14329 1763 14330
spec 14317 127 14331
= 5912 308
imp 14333 89
all 14334
imp 14335 89
= 5921 285
imp 14337 89
all 14338
imp 14339 89
= 14279 7921
imp 14341 89
all 14342
imp 14343 89
imp 123 14344
imp 14340 14345
= 6021 292
imp 14347 89
all 14348
imp 14349 89
+ 5311 1
= 14351 2527
imp 14352 89
all 14353
imp 14354 89
imp 123 14355
imp 14350 14356
all 14357
= 13922 127
imp 14359 89
all 14360
imp 14361 89
= 6085 163
imp 14363 89
all 14364
imp 14365 89
imp 123 14366
imp 14362 14367
all 14368
all 14369
spec 172 142 2513
spec 14370 142 14371
spec 14358 1 14372
spec 14346 5 14373
spec 107 142 2513
mp 14336 14374 14375
imp 450 442
spec 221 5 2513
spec 14377 1 14378
mp 215 14379 2513
mp 219 14376 14380
mp 14306 14332 14381
= 1763 127
= 4176 1
imp 14384 14315
spec 125 1763 2513
spec 14385 127 14386
mp 14383 14387 2513
mp 14302 14382 14388
mp 14270 14298 14389
mp 14126 14266 14390
mp 11415 2513 14391
intro 14392
= 2488 142
imp 14394 89
all 14395
imp 14396 89
spec 14395 1 2513
= 11805 14121
+ 1 7921
= 14400 12600
= 7921 142
imp 14401 14402
+ 1 5311
= 14404 13
= 5311 5
imp 14405 14406
all 14407
spec 46 1359 2513
spec 14408 127 14409
spec 14403 142 14410
= 12919 1
+ 4176 1359
+ 1578 7921
= 14414 1
* 308 25
* 285 150
= 14417 1
= 14417 2488
refl 14416
law 14420
subst 14419 25 5 2513 14421
subst 14418 2005 14121 2513 14422
= 1 14417
* 285 128
+ 1578 2488
= 14425 14426
* 292 8
+ 2527 2576
= 14428 14429
all 14430
spec 74 308 2513
spec 14431 17 14432
spec 14427 1 14433
subst 14424 14416 14413 14434 14421
subst 14415 14416 14121 14423 14435
= 12919 14400
= 1 1578
refl 4176
law 14439
subst 14438 4176 142 2513 14440
refl 11805
law 14442
subst 14437 142 4176 14441 14443
subst 14412 14413 14121 14436 14444
mp 14399 14411 14445
mp 11412 14398 14446
intro 14447
mp 14397 2513 14448
intro 14449
gen 14450
mp 122 2513 14451
intro 14452
dne 14453
mp 11415 2513 14454
intro 14455
mp 215 14393 14456
intro 14457
dne 14458
mp 11415 2513 14459
intro 14460
gen 14461
mp 14120 2513 14462
intro 14463
dne 14464
mp 6624 2513 14465
intro 14466
gen 14467
mp 419 2513 14468
intro 14469
dne 14470
intro 14471
intro 14472
gen 14473
gen 14474
gen 14475
mp 1987 14116 14476
intro 14477
mp 1966 2513 2513
intro 14479
intro 14480
mp 1968 2513 14481
intro 14482
dne 14483
mp 446 2513 2513
intro 14485
intro 14486
mp 1965 14484 14487
intro 14488
dne 14489
mp 446 2513 14490
mp 1968 2513 12970
intro 14492
dne 14493
mp 592 2513 14494
imp 670 592
imp 544 14496
all 14497
imp 14498 89
imp 10650 14499
imp 14500 89
imp 14501 89
imp 10665 14502
mp 14501 2513 2513
intro 14504
intro 14505
mp 14503 2513 14506
intro 14507
dne 14508
mp 14498 2513 2513
intro 14510
intro 14511
mp 14500 14509 14512
intro 14513
dne 14514
spec 14497 1 14515
mp 670 14516 2513
mp 592 14517 2513
intro 14518
intro 14519
gen 14520
mp 1972 14495 14521
intro 14522
mp 1975 14491 14523
intro 14524
intro 14525
gen 14526
gen 14527
gen 14528
mp 1982 14478 14529
intro 14530
imp 1935 89
all 14532
imp 14533 89
imp 12026 89
all 14535
imp 14536 89
spec 14535 1 2513
imp 2104 12026
imp 2145 12057
all 14540
imp 12151 12084
all 14542
all 14543
spec 1939 127 2513
spec 14544 17 14545
spec 14541 5 14546
spec 14539 1 14547
mp 1737 14548 2513
mp 1935 14538 14549
intro 14550
mp 14537 2513 14551
intro 14552
gen 14553
mp 1739 2513 14554
intro 14555
dne 14556
mp 14534 2513 14557
intro 14558
gen 14559
mp 1742 12711 14560
intro 14561
dne 14562
mp 1958 2513 14563
intro 14564
= 5 5
imp 206 14566
+ 59 17
= 14568 17
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
imp 201 14573
imp 14574 89
imp 407 14575
imp 14576 89
imp 14567 14577
imp 14578 89
spec 1956 5 2513
intro 8440
mp 14567 2513 14581
mp 14576 14582 12774
intro 14583
mp 14579 14580 14584
intro 14585
mp 1958 2513 14586
intro 14587
mp 207 14565 14588
intro 14589
dne 14590
gen 14591
gen 14592
mp 1960 14531 14593
intro 14594
mp 1923 2513 12809
mp 599 2513 12802
spec 1926 5 2513
mp 1736 2513 12166
intro 14599
dne 14600
mp 1734 14598 14601
intro 14602
mp 1928 14597 14603
intro 14604
intro 14605
mp 1932 14596 14606
intro 14607
intro 14608
gen 14609
gen 14610
gen 14611
gen 14612
mp 1940 14595 14613
intro 14614
mp 102 2513 11262
spec 92 1 2513
mp 92 2513 14617
intro 2513
intro 14619
gen 14620
mp 1913 14618 14621
intro 14622
mp 1916 14616 14623
intro 14624
gen 14625
mp 1920 14615 14626
intro 14627
spec 229 1 2513
spec 228 0 14629
mp 1908 14630 2513
mp 112 14631 7441
intro 14632
gen 14633
mp 1910 14628 14634
intro 14635
= 11929 17
imp 14637 89
all 14638
imp 14639 89
= 128 163
imp 14641 89
all 14642
imp 14643 89
= 143 161
imp 14645 89
all 14646
imp 14647 89
= 162 5
imp 14649 89
all 14650
imp 14651 89
imp 14652 794
imp 14648 14653
imp 123 5916
imp 14161 14655
all 14656
spec 140 17 2513
spec 14657 70 14658
spec 14654 5 14659
= 143 1763
imp 14661 89
all 14662
imp 14663 89
imp 407 14664
spec 437 17 2513
spec 14665 1 14666
mp 407 14667 12710
mp 14644 14660 14668
imp 13177 14652
spec 125 70 2513
spec 14670 5 14671
mp 1898 14672 2513
mp 14640 14669 14673
intro 14674
= 163 416
subst 14676 1 0 2513 10944
subst 13177 8463 0 8465 14677
subst 1435 70 0 14678 13190
mp 1941 2513 14679
intro 14680
mp 207 14675 14681
mp 132 2513 14682
intro 14683
gen 14684
mp 1900 2513 14685
intro 14686
dne 14687
intro 14688
intro 14689
gen 14690
gen 14691
mp 1905 14636 14692
intro 14693
= 981 963
imp 14695 89
all 14696
imp 14697 89
= 280 3106
imp 14699 89
all 14700
imp 14701 89
imp 14702 1657
all 14703
all 14704
all 14705
s 1021
* 14707 127
s 14708
= 964 14709
imp 14710 89
all 14711
imp 14712 89
* 1 14709
+ 14714 285
= 142 14715
imp 14716 89
all 14717
imp 14718 89
imp 14719 89
imp 14713 14720
imp 14721 89
* 14707 5
s 14723
= 981 14724
imp 14725 89
all 14726
imp 14727 89
* 1 14724
+ 14729 308
= 17 14730
imp 14731 89
all 14732
imp 14733 89
imp 14734 89
imp 14728 14735
imp 14736 89
imp 14737 89
imp 14722 14738
imp 14739 89
imp 14740 89
imp 14706 14741
imp 14742 89
imp 14743 89
imp 278 14744
imp 14745 89
imp 14746 89
imp 262 14747
imp 14748 89
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
all 14753
imp 14754 89
imp 14755 89
all 14756
imp 14757 89
imp 14758 89
all 14759
imp 14760 89
imp 14761 1885
imp 1812 14762
imp 14698 14763
all 14764
all 14765
all 14766
all 14767
all 14768
imp 1893 14769
all 14770
= 981 0
imp 14772 89
all 14773
imp 14774 89
imp 284 1298
all 14776
all 14777
all 14778
imp 14779 1178
imp 14780 89
imp 14781 89
imp 278 14782
imp 14783 89
imp 14784 89
imp 262 14785
imp 14786 89
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
imp 14799 1885
imp 1433 14800
imp 14775 14801
all 14802
all 14803
all 14804
all 14805
all 14806
ind 1893
= 981 308
imp 14809 89
all 14810
imp 14811 89
spec 196 142 2513
= 964 0
imp 14814 89
all 14815
imp 14816 89
imp 112 7852
imp 14817 14818
spec 7881 0 7882
spec 14819 142 14820
mp 14775 14821 2513
mp 5939 14822 5941
mp 14812 14813 14823
intro 14824
dne 14825
intro 14826
intro 14827
intro 14828
gen 14829
gen 14830
gen 14831
gen 14832
gen 14833
mp 14807 14808 14834
= 964 3490
imp 14836 89
all 14837
imp 14838 89
+ 3495 285
= 142 14840
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
imp 14839 14845
imp 14846 89
imp 14847 6976
imp 14848 89
imp 14849 89
imp 6950 14850
imp 14851 89
imp 14852 89
imp 278 14853
imp 14854 89
imp 14855 89
imp 262 14856
imp 14857 89
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
all 14865
imp 14866 89
imp 14867 89
all 14868
imp 14869 89
imp 14870 7719
imp 14871 89
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
all 14876
= 280 3088
imp 14878 89
all 14879
imp 14880 89
imp 14881 6250
all 14882
all 14883
all 14884
s 3314
* 14886 127
s 14887
= 1397 14888
imp 14889 89
all 14890
imp 14891 89
* 1 14888
+ 14893 292
= 142 14894
imp 14895 89
all 14896
imp 14897 89
imp 14898 89
imp 14892 14899
imp 14900 89
* 14886 5
s 14902
= 981 14903
imp 14904 89
all 14905
imp 14906 89
* 1 14903
+ 14908 308
= 17 14909
imp 14910 89
all 14911
imp 14912 89
imp 14913 89
imp 14907 14914
imp 14915 89
imp 14916 89
imp 14901 14917
imp 14918 89
imp 14919 89
imp 14885 14920
imp 14921 89
imp 14922 89
imp 278 14923
imp 14924 89
imp 14925 89
imp 262 14926
imp 14927 89
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
all 14938
imp 14939 89
+ 7817 2837
= 142 14941
imp 14942 7823
imp 14943 89
imp 14944 89
imp 7121 14945
imp 14946 89
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
all 14951
imp 14952 89
imp 14940 14953
= 280 3215
imp 14955 89
all 14956
imp 14957 89
imp 14958 1487
all 14959
all 14960
all 14961
s 3488
* 14963 127
s 14964
= 964 14965
imp 14966 89
all 14967
imp 14968 89
* 1 14965
+ 14970 285
= 142 14971
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
imp 14969 14976
imp 14977 89
* 14963 5
s 14979
= 981 14980
imp 14981 89
all 14982
imp 14983 89
* 1 14980
+ 14985 308
= 17 14986
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
imp 14984 14991
imp 14992 89
imp 14993 89
imp 14978 14994
imp 14995 89
imp 14996 89
imp 14962 14997
imp 14998 89
imp 14999 89
imp 278 15000
imp 15001 89
imp 15002 89
imp 262 15003
imp 15004 89
imp 15005 89
all 15006
imp 15007 89
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
all 15015
imp 15016 89
= 280 1448
imp 15018 89
all 15019
imp 15020 89
imp 15021 2630
all 15022
all 15023
all 15024
* 3088 127
s 15026
= 964 15027
imp 15028 89
all 15029
imp 15030 89
* 1 15027
+ 15032 285
= 142 15033
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
imp 15031 15038
imp 15039 89
* 3088 5
s 15041
= 981 15042
imp 15043 89
all 15044
imp 15045 89
* 1 15042
+ 15047 308
= 17 15048
imp 15049 89
all 15050
imp 15051 89
imp 15052 89
imp 15046 15053
imp 15054 89
imp 15055 89
imp 15040 15056
imp 15057 89
imp 15058 89
imp 15025 15059
imp 15060 89
imp 15061 89
imp 278 15062
imp 15063 89
imp 15064 89
imp 262 15065
imp 15066 89
imp 15067 89
all 15068
imp 15069 89
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
+ 1126 2842
= 127 15080
* 1 921
+ 5 15082
= 17 15083
imp 15084 89
imp 15081 15085
imp 15086 89
imp 15087 89
imp 15079 15088
imp 15089 89
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
all 15094
imp 15095 89
imp 15017 15096
all 15097
imp 1025 6520
all 15099
all 15100
all 15101
imp 15102 1234
imp 15103 89
imp 15104 89
imp 278 15105
imp 15106 89
imp 15107 89
imp 262 15108
imp 15109 89
imp 15110 89
all 15111
imp 15112 89
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
all 15120
imp 15121 89
imp 1258 2734
all 15123
all 15124
all 15125
imp 15126 1337
imp 15127 89
imp 15128 89
imp 278 15129
imp 15130 89
imp 15131 89
imp 262 15132
imp 15133 89
imp 15134 89
all 15135
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
all 15144
imp 15145 89
+ 938 3037
= 127 15147
* 1 919
+ 5 15149
= 17 15150
imp 15151 89
imp 15148 15152
imp 15153 89
imp 15154 89
imp 15146 15155
imp 15156 89
imp 15157 89
all 15158
imp 15159 89
imp 15160 89
all 15161
imp 15162 89
imp 15122 15163
all 15164
all 15165
imp 1025 6570
all 15167
all 15168
all 15169
imp 15170 1234
imp 15171 89
imp 15172 89
imp 278 15173
imp 15174 89
imp 15175 89
imp 262 15176
imp 15177 89
imp 15178 89
all 15179
imp 15180 89
imp 15181 89
all 15182
imp 15183 89
imp 15184 89
all 15185
imp 15186 89
imp 15187 89
all 15188
imp 15189 89
+ 2766 1262
s 15191
+ 15192 1
= 15193 327
imp 15194 89
all 15195
imp 15196 89
+ 332 15191
= 292 15198
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
imp 15197 15203
imp 15204 89
imp 15205 2798
imp 15206 89
imp 317 15207
imp 301 15208
imp 1258 15209
all 15210
all 15211
all 15212
imp 15213 1337
imp 15214 89
imp 15215 89
imp 278 15216
imp 15217 89
imp 15218 89
imp 262 15219
imp 15220 89
imp 15221 89
all 15222
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
all 15231
imp 15232 89
+ 7467 1359
= 127 15234
* 1 1261
+ 5 15236
= 17 15237
imp 15238 89
imp 15235 15239
imp 15240 89
imp 15241 89
imp 15233 15242
imp 15243 89
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
all 15248
imp 15249 89
imp 15190 15250
all 15251
all 15252
all 15253
spec 1381 292 2513
spec 15254 285 15255
spec 15166 308 15256
spec 15098 5 15257
spec 14954 1 15258
mp 14761 15259 2513
imp 1878 89
imp 7848 15261
imp 15262 89
= 964 142
imp 15264 89
all 15265
imp 15266 89
imp 7848 89
imp 15267 15268
imp 15269 89
= 285 292
imp 15271 89
subst 8495 127 7711 2513 8497
= 25 7993
imp 15274 89
all 15275
imp 15276 89
= 964 17
imp 15278 89
all 15279
imp 15280 89
= 1397 127
imp 15282 89
all 15283
imp 15284 89
imp 136 7878
imp 15285 15286
= 1384 17
imp 15288 89
all 15289
imp 15290 89
= 1384 5
imp 15292 89
all 15293
imp 15294 89
imp 123 15295
imp 15291 15296
all 15297
spec 140 734 2513
spec 15298 5 15299
spec 15287 7711 15300
imp 12668 89
imp 15281 15302
= 6951 3316
imp 15304 89
all 15305
imp 15306 89
+ 3321 914
= 142 15308
imp 15309 89
all 15310
imp 15311 89
imp 15312 89
imp 15307 15313
imp 15314 89
= 3487 3331
imp 15316 89
all 15317
imp 15318 89
+ 3336 318
= 17 15320
imp 15321 89
all 15322
imp 15323 89
imp 15324 89
imp 15319 15325
imp 15326 89
imp 15327 89
imp 15315 15328
imp 15329 89
imp 15330 89
imp 6478 15331
imp 15332 89
imp 15333 89
imp 278 15334
imp 15335 89
imp 15336 89
imp 262 15337
imp 15338 89
imp 15339 89
all 15340
imp 15341 89
imp 15342 89
all 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
all 15349
imp 15350 89
= 1397 320
imp 15352 89
all 15353
imp 15354 89
= 1384 318
imp 15356 89
all 15357
imp 15358 89
imp 3443 6520
all 15360
all 15361
all 15362
= 4969 3490
imp 15364 89
all 15365
imp 15366 89
+ 3495 921
= 142 15368
imp 15369 89
all 15370
imp 15371 89
imp 15372 89
imp 15367 15373
imp 15374 89
= 6951 3505
imp 15376 89
all 15377
imp 15378 89
+ 3510 914
= 17 15380
imp 15381 89
all 15382
imp 15383 89
imp 15384 89
imp 15379 15385
imp 15386 89
imp 15387 89
imp 15375 15388
imp 15389 89
imp 15390 89
imp 15363 15391
imp 15392 89
imp 15393 89
imp 278 15394
imp 15395 89
imp 15396 89
imp 262 15397
imp 15398 89
imp 15399 89
all 15400
imp 15401 89
imp 15402 89
all 15403
imp 15404 89
imp 15405 89
all 15406
imp 15407 89
imp 15408 89
all 15409
imp 15410 89
= 1397 3669
imp 15412 89
all 15413
imp 15414 89
+ 3674 292
= 142 15416
imp 15417 89
all 15418
imp 15419 89
imp 15420 89
imp 15415 15421
imp 15422 89
imp 15423 7098
imp 15424 89
imp 15425 89
imp 7073 15426
imp 15427 89
imp 15428 89
imp 278 15429
imp 15430 89
imp 15431 89
imp 262 15432
imp 15433 89
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
all 15441
imp 15442 89
imp 15443 89
all 15444
imp 15445 89
imp 7852 89
imp 15285 15447
imp 15448 89
imp 15446 15449
imp 15411 15450
imp 15359 15451
= 3487 914
imp 15453 89
all 15454
imp 15455 89
imp 3624 2630
all 15457
all 15458
all 15459
= 4951 3669
imp 15461 89
all 15462
imp 15463 89
+ 3674 919
= 142 15465
imp 15466 89
all 15467
imp 15468 89
imp 15469 89
imp 15464 15470
imp 15471 89
= 4969 3684
imp 15473 89
all 15474
imp 15475 89
+ 3689 921
= 17 15477
imp 15478 89
all 15479
imp 15480 89
imp 15481 89
imp 15476 15482
imp 15483 89
imp 15484 89
imp 15472 15485
imp 15486 89
imp 15487 89
imp 15460 15488
imp 15489 89
imp 15490 89
imp 278 15491
imp 15492 89
imp 15493 89
imp 262 15494
imp 15495 89
imp 15496 89
all 15497
imp 15498 89
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
all 15503
imp 15504 89
imp 15505 89
all 15506
imp 15507 89
imp 7878 89
imp 15291 15509
imp 15510 89
imp 15079 15511
imp 15508 15512
imp 15456 15513
all 15514
= 6951 921
imp 15516 89
all 15517
imp 15518 89
imp 15021 2734
all 15520
all 15521
all 15522
= 3107 15027
imp 15524 89
all 15525
imp 15526 89
+ 15032 1261
= 142 15528
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
imp 15527 15533
imp 15534 89
= 1397 15042
imp 15536 89
all 15537
imp 15538 89
+ 15047 292
= 17 15540
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
imp 15539 15545
imp 15546 89
imp 15547 89
imp 15535 15548
imp 15549 89
imp 15550 89
imp 15523 15551
imp 15552 89
imp 15553 89
imp 278 15554
imp 15555 89
imp 15556 89
imp 262 15557
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
imp 15565 89
all 15566
imp 15567 89
imp 15568 89
all 15569
imp 15570 89
= 280 2593
imp 15572 89
all 15573
imp 15574 89
imp 15575 2734
all 15576
all 15577
all 15578
* 3215 127
s 15580
= 964 15581
imp 15582 89
all 15583
imp 15584 89
* 1 15581
+ 15586 285
= 142 15587
imp 15588 89
all 15589
imp 15590 89
imp 15591 89
imp 15585 15592
imp 15593 89
* 3215 5
s 15595
= 981 15596
imp 15597 89
all 15598
imp 15599 89
* 1 15596
+ 15601 308
= 17 15602
imp 15603 89
all 15604
imp 15605 89
imp 15606 89
imp 15600 15607
imp 15608 89
imp 15609 89
imp 15594 15610
imp 15611 89
imp 15612 89
imp 15579 15613
imp 15614 89
imp 15615 89
imp 278 15616
imp 15617 89
imp 15618 89
imp 262 15619
imp 15620 89
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
all 15625
imp 15626 89
imp 15627 89
all 15628
imp 15629 89
imp 15630 89
all 15631
imp 15632 89
= 3487 17
imp 15634 89
all 15635
imp 15636 89
imp 15637 1883
imp 15638 89
imp 15633 15639
imp 15571 15640
imp 15519 15641
all 15642
all 15643
= 4969 919
imp 15645 89
all 15646
imp 15647 89
imp 15575 2866
all 15649
all 15650
all 15651
= 1384 15581
imp 15653 89
all 15654
imp 15655 89
+ 15586 320
= 142 15657
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
imp 15656 15662
imp 15663 89
= 1397 15596
imp 15665 89
all 15666
imp 15667 89
+ 15601 292
= 17 15669
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
imp 15668 15674
imp 15675 89
imp 15676 89
imp 15664 15677
imp 15678 89
imp 15679 89
imp 15652 15680
imp 15681 89
imp 15682 89
imp 278 15683
imp 15684 89
imp 15685 89
imp 262 15686
imp 15687 89
imp 15688 89
all 15689
imp 15690 89
imp 15691 89
all 15692
imp 15693 89
imp 15694 89
all 15695
imp 15696 89
imp 15697 89
all 15698
imp 15699 89
= 964 3092
imp 15701 89
all 15702
imp 15703 89
+ 3097 285
= 142 15705
imp 15706 89
all 15707
imp 15708 89
imp 15709 89
imp 15704 15710
imp 15711 89
= 981 3109
imp 15713 89
all 15714
imp 15715 89
+ 3114 308
= 17 15717
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
imp 15716 15722
imp 15723 89
imp 15724 89
imp 15712 15725
imp 15726 89
imp 15727 89
imp 3087 15728
imp 15729 89
imp 15730 89
imp 278 15731
imp 15732 89
imp 15733 89
imp 262 15734
imp 15735 89
imp 15736 89
all 15737
imp 15738 89
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
all 15743
imp 15744 89
imp 15745 89
all 15746
imp 15747 89
imp 15748 1885
imp 15700 15749
imp 15648 15750
all 15751
all 15752
all 15753
= 981 1261
imp 15755 89
all 15756
imp 15757 89
imp 1258 2934
all 15759
all 15760
all 15761
imp 15762 1413
imp 15763 89
imp 15764 89
imp 278 15765
imp 15766 89
imp 15767 89
imp 262 15768
imp 15769 89
imp 15770 89
all 15771
imp 15772 89
imp 15773 89
all 15774
imp 15775 89
imp 15776 89
all 15777
imp 15778 89
imp 15779 89
all 15780
imp 15781 89
= 964 3219
imp 15783 89
all 15784
imp 15785 89
+ 3224 285
= 142 15787
imp 15788 89
all 15789
imp 15790 89
imp 15791 89
imp 15786 15792
imp 15793 89
imp 15794 3248
imp 15795 89
imp 15796 89
imp 3214 15797
imp 15798 89
imp 15799 89
imp 278 15800
imp 15801 89
imp 15802 89
imp 262 15803
imp 15804 89
imp 15805 89
all 15806
imp 15807 89
imp 15808 89
all 15809
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
imp 15814 89
all 15815
imp 15816 89
imp 15817 1885
imp 15782 15818
imp 15758 15819
all 15820
all 15821
all 15822
all 15823
spec 15824 285 2513
spec 15754 308 15825
spec 15644 142 15826
spec 15515 5 15827
spec 15452 1 15828
= 6021 320
imp 15830 89
all 15831
imp 15832 89
= 13922 5
imp 15834 89
all 15835
imp 15836 89
imp 12611 89
imp 15838 15295
imp 15837 15839
spec 225 285 2513
spec 15840 292 15841
= 1397 1383
imp 15843 89
all 15844
imp 15845 89
= 1384 6
imp 15847 89
all 15848
imp 15849 89
imp 15850 15837
spec 430 285 2513
spec 15851 292 15852
mp 15846 15853 2513
mp 15833 15842 15854
mp 15272 15855 2513
mp 15355 15829 15856
mp 15351 15857 2513
mp 14870 15858 2513
mp 15281 2513 2513
intro 15860
intro 15861
mp 15303 15859 15862
intro 15863
dne 15864
mp 15281 15301 15865
= 25 183
imp 15867 89
all 15868
imp 15869 89
= 128 279
imp 15871 89
all 15872
imp 15873 89
imp 1882 136
imp 15874 15875
= 143 17
imp 15877 89
all 15878
imp 15879 89
imp 123 794
imp 15880 15881
all 15882
spec 140 5 2513
spec 15883 6 15884
spec 15876 7711 15885
spec 117 5 2513
mp 15870 15886 15887
* 127 921
+ 15889 1110
= 280 15890
imp 15891 89
all 15892
imp 15893 89
+ 127 1126
= 7 15895
imp 15896 89
all 15897
imp 15898 89
imp 15899 89
imp 15894 15900
imp 15901 89
imp 15446 15902
imp 8013 15903
= 247 919
imp 15905 89
all 15906
imp 15907 89
= 184 923
imp 15909 89
all 15910
imp 15911 89
= 7 939
imp 15913 89
all 15914
imp 15915 89
imp 15916 89
imp 15912 15917
imp 15918 89
imp 15079 15919
imp 15908 15920
all 15921
= 247 1261
imp 15923 89
all 15924
imp 15925 89
= 184 7452
imp 15927 89
all 15928
imp 15929 89
= 7 7468
imp 15931 89
all 15932
imp 15933 89
imp 15934 89
imp 15930 15935
imp 15936 89
imp 2758 15937
imp 15926 15938
all 15939
all 15940
+ 1260 1763
= 184 15942
imp 15943 89
all 15944
imp 15945 89
= 7 1279
imp 15947 89
all 15948
imp 15949 89
imp 15950 89
imp 15946 15951
imp 15952 89
imp 2826 15953
imp 4026 15954
all 15955
all 15956
all 15957
spec 1783 318 2513
spec 15958 320 15959
spec 15941 292 15960
spec 15922 5 15961
spec 15904 1 15962
mp 7966 15963 2513
mp 14870 15964 2513
mp 7997 2513 2513
intro 15966
intro 15967
mp 8004 15965 15968
intro 15969
dne 15970
mp 7997 15888 15971
mp 15277 15866 15972
subst 7878 7711 127 15273 15973
mp 15267 2513 15974
subst 1922 17 7714 2513 7854
= 8 7998
imp 15977 89
all 15978
imp 15979 89
imp 123 7852
imp 15281 15981
spec 7881 1 7882
spec 15982 7714 15983
mp 12668 2513 2513
intro 15985
intro 15986
mp 15303 15859 15987
intro 15988
dne 15989
mp 12668 15984 15990
imp 201 123
imp 15870 15992
spec 140 1 2513
spec 139 208 15994
spec 15993 7714 15995
spec 117 1 2513
mp 117 15996 15997
mp 8002 2513 2513
intro 15999
intro 16000
mp 8004 15965 16001
intro 16002
dne 16003
mp 8002 15998 16004
mp 15980 15991 16005
subst 7852 7714 17 15976 16006
mp 7848 15975 16007
intro 16008
mp 15270 2513 16009
intro 16010
imp 14251 89
imp 12275 16012
= 3487 3505
imp 16014 89
all 16015
imp 16016 89
+ 3510 318
= 17 16018
imp 16019 89
all 16020
imp 16021 89
imp 16022 89
imp 16017 16023
imp 16024 89
imp 16025 89
imp 6963 16026
imp 16027 89
imp 16028 89
imp 6950 16029
imp 16030 89
imp 16031 89
imp 278 16032
imp 16033 89
imp 16034 89
imp 262 16035
imp 16036 89
imp 16037 89
all 16038
imp 16039 89
imp 16040 89
all 16041
imp 16042 89
imp 16043 89
all 16044
imp 16045 89
imp 16046 89
all 16047
imp 16048 89
= 4969 3669
imp 16050 89
all 16051
imp 16052 89
+ 3674 921
= 142 16054
imp 16055 89
all 16056
imp 16057 89
imp 16058 89
imp 16053 16059
imp 16060 89
= 6951 3684
imp 16062 89
all 16063
imp 16064 89
+ 3689 914
= 17 16066
imp 16067 89
all 16068
imp 16069 89
imp 16070 89
imp 16065 16071
imp 16072 89
imp 16073 89
imp 16061 16074
imp 16075 89
imp 16076 89
imp 7073 16077
imp 16078 89
imp 16079 89
imp 278 16080
imp 16081 89
imp 16082 89
imp 262 16083
imp 16084 89
imp 16085 89
all 16086
imp 16087 89
imp 16088 89
all 16089
imp 16090 89
imp 16091 89
all 16092
imp 16093 89
imp 16094 89
all 16095
imp 16096 89
= 285 17
imp 12484 89
imp 16098 16099
imp 16100 89
imp 15446 16101
imp 16097 16102
= 4951 15027
imp 16104 89
all 16105
imp 16106 89
+ 15032 919
= 142 16108
imp 16109 89
all 16110
imp 16111 89
imp 16112 89
imp 16107 16113
imp 16114 89
= 4969 15042
imp 16116 89
all 16117
imp 16118 89
+ 15047 921
= 17 16120
imp 16121 89
all 16122
imp 16123 89
imp 16124 89
imp 16119 16125
imp 16126 89
imp 16127 89
imp 16115 16128
imp 16129 89
imp 16130 89
imp 15025 16131
imp 16132 89
imp 16133 89
imp 278 16134
imp 16135 89
imp 16136 89
imp 262 16137
imp 16138 89
imp 16139 89
all 16140
imp 16141 89
imp 16142 89
all 16143
imp 16144 89
imp 16145 89
all 16146
imp 16147 89
imp 16148 89
all 16149
imp 16150 89
= 292 5
= 285 1
imp 16153 89
imp 16152 16154
imp 16155 89
imp 15079 16156
imp 16151 16157
all 16158
= 3107 15581
imp 16160 89
all 16161
imp 16162 89
+ 15586 1261
= 142 16164
imp 16165 89
all 16166
imp 16167 89
imp 16168 89
imp 16163 16169
imp 16170 89
imp 16171 15677
imp 16172 89
imp 16173 89
imp 15579 16174
imp 16175 89
imp 16176 89
imp 278 16177
imp 16178 89
imp 16179 89
imp 262 16180
imp 16181 89
imp 16182 89
all 16183
imp 16184 89
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
all 16189
imp 16190 89
imp 16191 89
all 16192
imp 16193 89
= 320 5
imp 16195 1436
imp 16196 89
imp 15633 16197
imp 16194 16198
all 16199
all 16200
= 1384 3092
imp 16202 89
all 16203
imp 16204 89
+ 3097 320
= 142 16206
imp 16207 89
all 16208
imp 16209 89
imp 16210 89
imp 16205 16211
imp 16212 89
= 1397 3109
imp 16214 89
all 16215
imp 16216 89
+ 3114 292
= 17 16218
imp 16219 89
all 16220
imp 16221 89
imp 16222 89
imp 16217 16223
imp 16224 89
imp 16225 89
imp 16213 16226
imp 16227 89
imp 16228 89
imp 3087 16229
imp 16230 89
imp 16231 89
imp 278 16232
imp 16233 89
imp 16234 89
imp 262 16235
imp 16236 89
imp 16237 89
all 16238
imp 16239 89
imp 16240 89
all 16241
imp 16242 89
imp 16243 89
all 16244
imp 16245 89
imp 16246 89
all 16247
imp 16248 89
imp 15748 1438
imp 16249 16250
all 16251
all 16252
all 16253
imp 15762 1337
imp 16255 89
imp 16256 89
imp 278 16257
imp 16258 89
imp 16259 89
imp 262 16260
imp 16261 89
imp 16262 89
all 16263
imp 16264 89
imp 16265 89
all 16266
imp 16267 89
imp 16268 89
all 16269
imp 16270 89
imp 16271 89
all 16272
imp 16273 89
imp 16274 1438
imp 15782 16275
all 16276
all 16277
all 16278
all 16279
+ 2966 1262
s 16281
+ 16282 1
= 16283 327
imp 16284 89
all 16285
imp 16286 89
+ 332 16281
= 292 16288
imp 16289 89
all 16290
imp 16291 89
imp 16292 89
imp 16287 16293
imp 16294 89
imp 16295 2998
imp 16296 89
imp 317 16297
imp 301 16298
imp 1258 16299
all 16300
all 16301
all 16302
imp 16303 1413
imp 16304 89
imp 16305 89
imp 278 16306
imp 16307 89
imp 16308 89
imp 262 16309
imp 16310 89
imp 16311 89
all 16312
imp 16313 89
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
all 16318
imp 16319 89
imp 16320 89
all 16321
imp 16322 89
imp 16303 1337
imp 16324 89
imp 16325 89
imp 278 16326
imp 16327 89
imp 16328 89
imp 262 16329
imp 16330 89
imp 16331 89
all 16332
imp 16333 89
imp 16334 89
all 16335
imp 16336 89
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
all 16341
imp 16342 89
imp 16343 1438
imp 16323 16344
all 16345
all 16346
all 16347
all 16348
all 16349
spec 1446 318 2513
spec 16350 320 16351
spec 16280 292 16352
spec 16254 308 16353
spec 16201 142 16354
spec 16159 5 16355
spec 16103 1 16356
imp 5830 6520
all 16358
all 16359
all 16360
= 4969 5836
imp 16362 89
all 16363
imp 16364 89
+ 5841 921
= 142 16366
imp 16367 89
all 16368
imp 16369 89
imp 16370 89
imp 16365 16371
imp 16372 89
= 6951 5851
imp 16374 89
all 16375
imp 16376 89
+ 5856 914
= 17 16378
imp 16379 89
all 16380
imp 16381 89
imp 16382 89
imp 16377 16383
imp 16384 89
imp 16385 89
imp 16373 16386
imp 16387 89
imp 16388 89
imp 16361 16389
imp 16390 89
imp 16391 89
imp 278 16392
imp 16393 89
imp 16394 89
imp 262 16395
imp 16396 89
imp 16397 89
all 16398
imp 16399 89
imp 16400 89
all 16401
imp 16402 89
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
all 16407
imp 16408 89
subst 16409 285 292 2513 2513
mp 16049 16357 16410
mp 14870 16411 2513
mp 12275 2513 2513
intro 16413
intro 16414
mp 16013 16412 16415
intro 16416
dne 16417
refl 308
law 16419
subst 12072 308 5 16418 16420
subst 1882 7711 127 15273 15971
subst 2140 5 308 16421 16422
mp 15267 2513 16423
mp 14251 2513 2513
intro 16425
intro 16426
mp 16013 16412 16427
intro 16428
dne 16429
subst 6152 142 1 16430 6610
subst 201 7714 17 15976 16004
subst 2099 1 142 16431 16432
mp 7848 16424 16433
intro 16434
mp 15270 2513 16435
intro 16436
mp 15272 16011 16437
intro 16438
dne 16439
intro 16440
mp 7715 2513 2513
intro 16442
intro 16443
mp 7717 2513 16444
intro 16445
dne 16446
mp 7715 16441 16447
intro 16448
mp 7712 2513 2513
intro 16450
intro 16451
mp 7717 2513 16452
intro 16453
dne 16454
mp 7712 16449 16455
intro 16456
mp 7718 2513 2513
intro 16458
intro 16459
mp 14871 2513 16460
intro 16461
dne 16462
mp 7718 16457 16463
intro 16464
mp 14870 2513 2513
intro 16466
intro 16467
mp 14871 2513 16468
intro 16469
dne 16470
mp 14870 16465 16471
intro 16472
mp 14872 16473 2513
mp 15270 2513 16474
intro 16475
gen 16476
mp 14874 2513 16477
intro 16478
dne 16479
mp 15263 2513 16480
intro 16481
gen 16482
mp 14877 15260 16483
intro 16484
dne 16485
intro 16486
intro 16487
intro 16488
gen 16489
gen 16490
gen 16491
gen 16492
gen 16493
intro 16494
gen 16495
mp 14771 14835 16496
intro 16497
gen 16498
gen 16499
mp 1897 14694 16500
intro 16501
+ 17 17
+ 16503 1
= 16504 1764
imp 16505 89
all 16506
imp 16507 89
= 184 16503
imp 16509 89
all 16510
imp 16511 89
+ 127 127
= 280 16513
imp 16514 89
all 16515
imp 16516 89
+ 16513 1
= 16518 5
imp 16519 89
all 16520
imp 16521 89
imp 16522 1882
imp 16517 16523
+ 4921 416
imp 123 12435
imp 1878 16526
all 16527
+ 5 5
spec 140 6 2513
spec 16528 16529 16530
spec 16524 16525 16531
+ 2370 1
= 16533 16503
imp 16534 89
all 16535
imp 16536 89
= 184 2370
imp 16538 89
all 16539
imp 16540 89
= 280 8251
imp 16542 89
all 16543
imp 16544 89
+ 8251 1
= 16546 5
imp 16547 89
all 16548
imp 16549 89
imp 16550 1882
imp 16545 16551
+ 5 51
spec 16528 16553 16530
spec 16552 16529 16554
= 6 16553
= 183 1
imp 16557 1882
spec 125 6 2513
spec 16558 16553 16559
= 1 2370
spec 9138 51 9139
refl 16553
law 16563
subst 16561 16553 9332 16562 16564
= 2370 1
s 13192
+ 17 0
s 16568
= 16569 208
refl 16567
law 16571
subst 16570 13192 5 13194 16572
addS 5 0
law 16574
subst 16566 16567 6 16573 16575
subst 16561 16553 6 16576 16564
subst 16557 16553 9332 16562 16577
subst 16557 9332 16553 16565 16578
mp 16556 16560 16579
mp 16541 16555 16580
= 16504 16503
imp 16582 89
all 16583
imp 16584 89
= 16546 16513
imp 16586 89
all 16587
imp 16588 89
imp 16522 16550
imp 16589 16590
+ 142 51
+ 16592 1
= 16593 17
imp 16594 89
all 16595
imp 16596 89
= 16593 5
imp 16598 89
all 16599
imp 16600 89
imp 123 16601
imp 16597 16602
all 16603
spec 140 16553 2513
spec 16604 16529 16605
spec 16591 16529 16606
= 16546 150
imp 16608 89
all 16609
imp 16610 89
imp 407 16611
imp 11467 16612
= 143 142
imp 16614 89
all 16615
imp 16616 89
= 149 9885
imp 16618 89
all 16619
imp 16620 89
imp 123 16621
imp 16617 16622
all 16623
+ 308 17
+ 16625 1
= 16626 150
imp 16627 89
all 16628
imp 16629 89
imp 123 16630
imp 12479 16631
all 16632
all 16633
spec 159 5 2513
spec 16634 5 16635
spec 16624 51 16636
spec 16613 5 16637
mp 11463 16638 11489
imp 8216 666
imp 1357 403
all 16641
imp 8243 403
all 16643
all 16644
= 247 285
imp 16646 89
all 16647
imp 16648 89
imp 8278 403
all 16650
all 16651
all 16652
imp 16649 16653
spec 1756 142 2513
spec 16654 127 16655
mp 1761 16656 2513
spec 16645 17 16657
spec 16642 5 16658
spec 16640 1 16659
mp 1020 16660 2513
mp 403 16639 16661
mp 16537 16607 16662
= 16529 16529
= 16503 1
imp 16665 16522
spec 125 16529 2513
spec 16666 16529 16667
refl 16529
law 16669
mp 16664 16668 16670
mp 16585 16663 16671
mp 16537 16581 16672
mp 16512 16532 16673
+ 1762 1
= 16675 1764
imp 16676 89
all 16677
imp 16678 89
= 16504 1762
imp 16680 89
all 16681
imp 16682 89
= 16518 10989
imp 16684 89
all 16685
imp 16686 89
+ 10989 1
= 16688 5
imp 16689 89
all 16690
imp 16691 89
imp 16692 16522
imp 16687 16693
+ 142 142
+ 16695 1
= 16696 17
imp 16697 89
all 16698
imp 16699 89
= 16696 5
imp 16701 89
all 16702
imp 16703 89
imp 123 16704
imp 16700 16705
all 16706
spec 140 16529 2513
spec 16707 4921 16708
spec 16694 16525 16709
* 17 246
+ 16711 1
= 16712 1762
imp 16713 89
all 16714
imp 16715 89
= 16504 16711
imp 16717 89
all 16718
imp 16719 89
* 127 246
= 16518 16721
imp 16722 89
all 16723
imp 16724 89
+ 16721 1
= 16726 5
imp 16727 89
all 16728
imp 16729 89
imp 16730 16522
imp 16725 16731
* 5 246
spec 16707 16733 16708
spec 16732 4921 16734
= 16529 16733
spec 16666 16733 16667
= 1 16711
= 16711 1
* 5 9307
* 17 9307
= 16741 1
* 5 51
+ 16743 16743
+ 9901 9901
= 16745 1
+ 5 16743
+ 17 9901
= 16748 25
spec 53 5 2513
refl 16747
law 16751
subst 16749 16743 5 16750 16752
+ 1 9901
= 16745 16754
refl 16744
law 16756
subst 16755 16743 5 16750 16757
subst 16746 16747 16529 16753 16758
* 17 263
+ 9901 70
= 16760 16761
spec 9030 51 9031
spec 16762 51 16763
subst 16742 16744 16529 16759 16764
= 16711 70
refl 16733
law 16767
subst 16766 246 9307 9454 16768
subst 16739 16740 16529 16765 16769
subst 16738 16733 16529 16770 16768
mp 16736 16737 16771
mp 16720 16735 16772
= 16675 1762
imp 16774 89
all 16775
imp 16776 89
= 16726 10989
imp 16778 89
all 16779
imp 16780 89
imp 16692 16730
imp 16781 16782
* 142 246
+ 16784 1
= 16785 17
imp 16786 89
all 16787
imp 16788 89
= 16785 5
imp 16790 89
all 16791
imp 16792 89
imp 123 16793
imp 16789 16794
all 16795
spec 140 16733 2513
spec 16796 4921 16797
spec 16783 4921 16798
= 247 5
imp 16800 89
all 16801
imp 16802 89
= 16726 163
imp 16804 89
all 16805
imp 16806 89
imp 16803 16807
imp 11467 16808
= 162 1763
imp 16810 89
all 16811
imp 16812 89
imp 123 16813
imp 16617 16814
all 16815
= 12034 163
imp 16817 89
all 16818
imp 16819 89
imp 123 16820
imp 12479 16821
all 16822
all 16823
spec 172 5 2513
spec 16824 5 16825
spec 16816 246 16826
spec 16809 142 16827
mp 11463 16828 11489
mp 1761 16829 2513
mp 16716 16799 16830
= 4921 4921
= 1762 1
imp 16833 16692
spec 125 4921 2513
spec 16834 4921 16835
refl 4921
law 16837
mp 16832 16836 16838
mp 16777 16831 16839
mp 16716 16773 16840
mp 16683 16710 16841
+ 1762 0
+ 16843 1
= 16844 1764
imp 16845 89
all 16846
imp 16847 89
= 16675 16843
imp 16849 89
all 16850
imp 16851 89
+ 10989 0
= 16688 16853
imp 16854 89
all 16855
imp 16856 89
+ 16853 1
= 16858 5
imp 16859 89
all 16860
imp 16861 89
imp 16862 16692
imp 16857 16863
+ 10998 1
= 16865 17
imp 16866 89
all 16867
imp 16868 89
= 16865 5
imp 16870 89
all 16871
imp 16872 89
imp 123 16873
imp 16869 16874
all 16875
+ 4921 0
spec 140 4921 2513
spec 16876 16877 16878
spec 16864 16525 16879
= 4921 16877
spec 16834 16877 16835
= 1 16843
add0 4921
law 16884
refl 16877
law 16886
subst 16883 16877 4921 16885 16887
mp 16881 16882 16888
mp 16852 16880 16889
+ 1764 1
= 16891 1764
imp 16892 89
all 16893
imp 16894 89
+ 10989 4176
= 16858 16896
imp 16897 89
all 16898
imp 16899 89
+ 16896 1
= 16901 5
imp 16902 89
all 16903
imp 16904 89
imp 16905 16862
imp 16900 16906
+ 10998 0
+ 16908 1
= 16909 17
imp 16910 89
all 16911
imp 16912 89
= 16909 5
imp 16914 89
all 16915
imp 16916 89
imp 123 16917
imp 16913 16918
all 16919
spec 140 16877 2513
spec 16920 16525 16921
spec 16907 16525 16922
= 2 1763
imp 16924 89
all 16925
imp 16926 89
= 16688 10989
imp 16928 89
all 16929
imp 16930 89
+ 10989 5
= 16858 16932
imp 16933 89
all 16934
imp 16935 89
imp 112 16936
imp 16931 16937
= 16865 10998
imp 16939 89
all 16940
imp 16941 89
+ 10998 17
+ 16943 1
+ 10998 5
= 16944 16945
imp 16946 89
all 16947
imp 16948 89
imp 123 16949
imp 16942 16950
all 16951
+ 11019 1
= 16953 127
imp 16954 89
all 16955
imp 16956 89
+ 11019 17
+ 16958 1
= 16959 150
imp 16960 89
all 16961
imp 16962 89
imp 123 16963
imp 16957 16964
all 16965
all 16966
spec 159 4921 2513
spec 16967 4921 16968
spec 16952 0 16969
spec 16938 416 16970
spec 107 4921 2513
mp 16777 16971 16972
spec 112 416 2513
mp 16927 16973 16974
mp 16848 16923 16975
= 16525 16525
= 1764 1
imp 16978 16905
spec 125 16525 2513
spec 16979 16525 16980
refl 16525
law 16982
mp 16977 16981 16983
mp 16895 16976 16984
mp 16848 16890 16985
mp 16679 16842 16986
mp 16508 16674 16987
mp 1768 2513 16988
= 10091 1770
imp 16990 89
all 16991
imp 16992 89
= 7 9332
imp 16994 89
all 16995
imp 16996 89
= 184 9600
imp 16998 89
all 16999
imp 17000 89
+ 9600 1
= 17002 5
imp 17003 89
all 17004
imp 17005 89
imp 17006 201
imp 17001 17007
+ 5 4902
spec 3074 263 3075
spec 17008 17009 17010
= 208 263
= 6 1
imp 17013 201
spec 125 208 2513
spec 17014 263 17015
spec 15 1 2513
spec 14 51 17017
= 1 16553
= 16553 1
s 6095
= 16567 208
add0 1
law 17023
refl 17021
law 17025
subst 17022 6095 1 17024 17026
addS 1 0
law 17028
subst 17020 17021 208 17027 17029
refl 2387
law 17031
subst 17019 2387 208 17030 17032
subst 17013 2387 263 17018 17033
mp 17012 17016 17034
mp 16997 17011 17035
+ 1770 1
= 17037 1770
imp 17038 89
all 17039
imp 17040 89
+ 127 13267
= 17002 17042
imp 17043 89
all 17044
imp 17045 89
+ 17042 1
= 17047 5
imp 17048 89
all 17049
imp 17050 89
imp 17051 17006
imp 17046 17052
+ 9898 1
= 17054 17
imp 17055 89
all 17056
imp 17057 89
= 17054 5
imp 17059 89
all 17060
imp 17061 89
imp 123 17062
imp 17058 17063
all 17064
spec 140 263 2513
spec 17065 17009 17066
spec 17053 17009 17067
= 8 1769
imp 17069 89
all 17070
imp 17071 89
= 17002 150
imp 17073 89
all 17074
imp 17075 89
imp 123 17076
imp 666 17077
= 17002 9885
imp 17079 89
all 17080
imp 17081 89
imp 123 17082
imp 536 17083
all 17084
all 17078
all 17086
spec 159 51 2513
spec 17087 5 17088
spec 17085 1 17089
spec 17078 4902 17090
mp 403 17091 16661
+ 16743 1
= 17093 1769
imp 17094 89
all 17095
imp 17096 89
= 8 16743
imp 17098 89
all 17099
imp 17100 89
= 25 9901
imp 17102 89
all 17103
imp 17104 89
+ 9901 1
= 17106 5
imp 17107 89
all 17108
imp 17109 89
imp 17110 123
imp 17105 17111
spec 139 52 15994
spec 17112 4902 17113
= 1 52
spec 125 1 2513
spec 124 52 17116
= 1 16743
spec 53 1 2513
refl 52
law 17120
subst 17118 52 1 17119 17121
mp 17115 17117 17122
mp 17101 17114 17123
+ 1769 1
= 17125 1769
imp 17126 89
all 17127
imp 17128 89
= 17106 13267
imp 17130 89
all 17131
imp 17132 89
+ 13267 1
= 17134 5
imp 17135 89
all 17136
imp 17137 89
imp 17138 17110
imp 17133 17139
+ 9903 1
= 17141 17
imp 17142 89
all 17143
imp 17144 89
= 17141 5
imp 17146 89
all 17147
imp 17148 89
imp 123 17149
imp 17145 17150
all 17151
spec 140 52 2513
spec 17152 4902 17153
spec 17140 4902 17154
= 17106 69
imp 17156 89
all 17157
imp 17158 89
imp 407 17159
imp 11463 17160
= 2100 163
imp 17162 89
all 17163
imp 17164 89
imp 123 17165
imp 11467 17166
all 17167
spec 172 1 2513
spec 171 1 17169
spec 17168 51 17170
spec 17161 142 17171
spec 107 1 2513
mp 107 17172 17173
= 263 246
imp 17175 89
all 17176
imp 17177 89
imp 16803 407
imp 17178 17179
spec 5930 246 5931
spec 17180 142 17181
spec 117 51 2513
mp 17178 17182 17183
mp 1761 17184 2513
mp 5920 17174 17185
mp 17097 17155 17186
= 4902 4902
= 1769 1
imp 17189 17138
spec 125 4902 2513
spec 17190 4902 17191
refl 4902
law 17193
mp 17188 17192 17194
mp 17129 17187 17195
mp 17097 17124 17196
mp 17072 17092 17197
mp 16993 17068 17198
= 17009 17009
= 1770 1
imp 17201 17051
spec 125 17009 2513
spec 17202 17009 17203
refl 17009
law 17205
mp 17200 17204 17206
mp 17041 17199 17207
mp 16993 17036 17208
mp 1774 16989 17209
intro 17210
intro 17211
intro 17212
gen 17213
gen 17214
gen 17215
gen 17216
gen 17217
mp 1784 16502 17218
intro 17219
imp 1254 403
all 17221
all 17222
imp 1753 17223
all 17224
imp 1198 403
all 17226
all 17227
ind 1753
spec 398 0 2513
subst 407 51 5 8441 17230
intro 17231
gen 17232
gen 17233
mp 17228 17229 17234
+ 7920 1
= 17236 7922
imp 17237 89
all 17238
imp 17239 89
= 263 7920
imp 17241 89
all 17242
imp 17243 89
= 263 7933
imp 17245 89
all 17246
imp 17247 89
= 13784 5
imp 17249 89
all 17250
imp 17251 89
imp 17252 407
imp 17248 17253
spec 5930 1358 5931
spec 17254 1360 17255
= 263 163
imp 17257 89
all 17258
imp 17259 89
imp 407 17260
imp 666 17261
spec 414 5 2513
spec 17262 285 17263
imp 7911 666
imp 7647 403
all 17266
spec 17267 5 2513
spec 17265 1 17268
mp 1357 17269 2513
mp 403 17264 17270
= 263 51
imp 17272 89
all 17273
imp 17274 89
imp 407 407
imp 17275 17276
spec 5930 51 5931
spec 17277 285 17278
mp 17275 17279 17230
spec 17180 285 17181
mp 17178 17281 17183
mp 7932 17282 2513
mp 11699 17280 17283
mp 11699 17271 17284
mp 17244 17256 17285
+ 7920 0
+ 17287 1
= 17288 7922
imp 17289 89
all 17290
imp 17291 89
= 17236 17287
imp 17293 89
all 17294
imp 17295 89
+ 7933 0
= 13784 17297
imp 17298 89
all 17299
imp 17300 89
+ 17297 1
= 17302 5
imp 17303 89
all 17304
imp 17305 89
imp 17306 17252
imp 17301 17307
= 13789 17
imp 17309 89
all 17310
imp 17311 89
= 13789 5
imp 17313 89
all 17314
imp 17315 89
imp 123 17316
imp 17312 17317
all 17318
+ 1358 0
spec 140 1358 2513
spec 17319 17320 17321
spec 17308 1360 17322
= 1358 17320
= 7920 1
imp 17325 17252
spec 125 1358 2513
spec 17326 17320 17327
= 1 17287
add0 1358
law 17330
refl 17320
law 17332
subst 17329 17320 1358 17331 17333
mp 17324 17328 17334
mp 17296 17323 17335
+ 7922 1
= 17337 7922
imp 17338 89
all 17339
imp 17340 89
+ 7933 5311
= 17302 17342
imp 17343 89
all 17344
imp 17345 89
+ 17342 1
= 17347 5
imp 17348 89
all 17349
imp 17350 89
imp 17351 17306
imp 17346 17352
+ 13787 0
+ 17354 1
= 17355 17
imp 17356 89
all 17357
imp 17358 89
= 17355 5
imp 17360 89
all 17361
imp 17362 89
imp 123 17363
imp 17359 17364
all 17365
spec 140 17320 2513
spec 17366 1360 17367
spec 17353 1360 17368
= 2 7921
imp 17370 89
all 17371
imp 17372 89
= 17236 7920
imp 17374 89
all 17375
imp 17376 89
= 13784 7933
imp 17378 89
all 17379
imp 17380 89
+ 7933 5
= 17302 17382
imp 17383 89
all 17384
imp 17385 89
imp 112 17386
imp 17381 17387
= 13789 13787
imp 17389 89
all 17390
imp 17391 89
+ 13787 17
+ 17393 1
= 17394 13806
imp 17395 89
all 17396
imp 17397 89
imp 123 17398
imp 17392 17399
all 17400
* 308 914
+ 17402 1
= 17403 127
imp 17404 89
all 17405
imp 17406 89
+ 17402 17
+ 17408 1
= 17409 150
imp 17410 89
all 17411
imp 17412 89
imp 123 17413
imp 17407 17414
all 17415
all 17416
spec 159 1358 2513
spec 17417 1358 17418
spec 17401 0 17419
spec 17388 1359 17420
spec 107 1358 2513
mp 17377 17421 17422
spec 112 1359 2513
mp 17373 17423 17424
mp 17292 17369 17425
= 1360 1360
= 7922 1
imp 17428 17351
spec 125 1360 2513
spec 17429 1360 17430
refl 1360
law 17432
mp 17427 17431 17433
mp 17341 17426 17434
mp 17292 17336 17435
mp 17240 17286 17436
subst 407 1360 127 8498 17437
intro 17438
mp 1364 17439 8095
intro 17440
mp 1361 17441 8103
intro 17442
mp 1367 17443 8111
intro 17444
mp 1357 17445 8119
intro 17446
mp 1370 17447 2513
mp 536 2513 17448
intro 17449
gen 17450
mp 1372 2513 17451
intro 17452
dne 17453
mp 666 2513 17454
intro 17455
gen 17456
mp 1375 7844 17457
intro 17458
dne 17459
intro 17460
gen 17461
gen 17462
intro 17463
gen 17464
mp 17225 17235 17465
intro 17466
gen 17467
gen 17468
mp 1757 17220 17469
intro 17470
spec 514 1 2513
mp 407 17472 2513
imp 11936 89
all 17474
imp 17475 89
imp 11949 89
all 17477
imp 17478 89
subst 1942 5 208 2513 8440
= 7 183
imp 17481 89
all 17482
imp 17483 89
+ 12508 5
= 17485 142
imp 17486 89
all 17487
imp 17488 89
imp 17489 89
imp 17484 17490
imp 17491 89
imp 17492 89
all 17493
spec 477 1 2513
spec 476 17 17495
+ 12519 1
= 17497 308
imp 17498 89
imp 11582 17499
imp 17500 89
imp 17501 89
all 17502
imp 17503 89
imp 17504 89
all 17505
imp 17506 89
= 7 734
imp 17508 89
all 17509
imp 17510 89
+ 739 1
= 17512 285
imp 17513 89
imp 17511 17514
imp 17515 89
imp 17516 89
all 17517
imp 17518 89
imp 17519 89
all 17520
imp 17521 89
spec 17520 1 2513
imp 757 17487
imp 17524 89
spec 17502 5 2513
mp 757 2513 2513
mp 17486 17527 2513
intro 17528
mp 17525 17526 17529
intro 17530
mp 17504 17523 17531
intro 17532
mp 17522 2513 17533
intro 17534
gen 17535
mp 17488 2513 17536
intro 17537
dne 17538
intro 17539
mp 17489 2513 2513
intro 17541
intro 17542
mp 17491 2513 17543
intro 17544
dne 17545
mp 17489 17540 17546
intro 17547
mp 17484 2513 2513
intro 17549
intro 17550
mp 17491 2513 17551
intro 17552
dne 17553
mp 17484 17548 17554
intro 17555
mp 17492 17556 2513
mp 17507 2513 17557
intro 17558
gen 17559
mp 17494 17496 17560
intro 17561
dne 17562
subst 17479 208 5 17480 17563
mp 17476 2513 17564
intro 17565
gen 17566
mp 211 17473 17567
intro 17568
dne 17569
intro 17570
gen 17571
gen 17572
mp 1746 17471 17573
intro 17574
* 1261 1021
= 280 17576
imp 17577 89
all 17578
imp 17579 89
imp 17580 1657
all 17581
all 17582
all 17583
* 914 965
s 17585
* 17586 127
s 17587
= 964 17588
imp 17589 89
all 17590
imp 17591 89
* 1 17588
+ 17593 285
= 142 17594
imp 17595 89
all 17596
imp 17597 89
imp 17598 89
imp 17592 17599
imp 17600 89
* 17586 5
s 17602
= 981 17603
imp 17604 89
all 17605
imp 17606 89
* 1 17603
+ 17608 308
= 17 17609
imp 17610 89
all 17611
imp 17612 89
imp 17613 89
imp 17607 17614
imp 17615 89
imp 17616 89
imp 17601 17617
imp 17618 89
imp 17619 89
imp 17584 17620
imp 17621 89
imp 17622 89
imp 278 17623
imp 17624 89
imp 17625 89
imp 262 17626
imp 17627 89
imp 17628 89
all 17629
imp 17630 89
imp 17631 89
all 17632
imp 17633 89
imp 17634 89
all 17635
imp 17636 89
imp 17637 89
all 17638
imp 17639 89
imp 17640 1722
all 17641
all 17642
imp 1725 17643
all 17644
* 919 0
= 280 17646
imp 17647 89
all 17648
imp 17649 89
imp 17650 1298
all 17651
all 17652
all 17653
* 318 0
s 17655
* 17656 127
s 17657
= 964 17658
imp 17659 89
all 17660
imp 17661 89
* 1 17658
+ 17663 285
= 142 17664
imp 17665 89
all 17666
imp 17667 89
imp 17668 89
imp 17662 17669
imp 17670 89
* 17656 5
s 17672
= 981 17673
imp 17674 89
all 17675
imp 17676 89
* 1 17673
+ 17678 308
= 17 17679
imp 17680 89
all 17681
imp 17682 89
imp 17683 89
imp 17677 17684
imp 17685 89
imp 17686 89
imp 17671 17687
imp 17688 89
imp 17689 89
imp 17654 17690
imp 17691 89
imp 17692 89
imp 278 17693
imp 17694 89
imp 17695 89
imp 262 17696
imp 17697 89
imp 17698 89
all 17699
imp 17700 89
imp 17701 89
all 17702
imp 17703 89
imp 17704 89
all 17705
imp 17706 89
imp 17707 89
all 17708
imp 17709 89
imp 17710 1605
all 17711
all 17712
ind 1725
imp 6164 8331
imp 17715 89
imp 17716 89
imp 278 17717
imp 17718 89
imp 17719 89
imp 262 17720
imp 17721 89
imp 17722 89
all 17723
imp 17724 89
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
all 17732
imp 17733 89
imp 17734 8354
imp 6254 1178
imp 17736 89
imp 17737 89
imp 278 17738
imp 17739 89
imp 17740 89
imp 262 17741
imp 17742 89
imp 17743 89
all 17744
imp 17745 89
imp 17746 89
all 17747
imp 17748 89
imp 17749 89
all 17750
imp 17751 89
imp 17752 89
all 17753
imp 17754 89
imp 17755 1201
all 17756
+ 1449 1110
s 17758
+ 17759 1
= 17760 327
imp 17761 89
all 17762
imp 17763 89
+ 332 17758
= 292 17765
imp 17766 89
all 17767
imp 17768 89
imp 17769 89
imp 17764 17770
imp 17771 89
imp 17772 1483
imp 17773 89
imp 317 17774
imp 301 17775
imp 284 17776
all 17777
all 17778
all 17779
imp 17780 1178
imp 17781 89
imp 17782 89
imp 278 17783
imp 17784 89
imp 17785 89
imp 262 17786
imp 17787 89
imp 17788 89
all 17789
imp 17790 89
imp 17791 89
all 17792
imp 17793 89
imp 17794 89
all 17795
imp 17796 89
imp 17797 89
all 17798
imp 17799 89
imp 17800 1201
all 17801
all 17802
spec 1205 285 2513
spec 17803 308 17804
spec 17757 5 17805
spec 17735 1 17806
imp 5830 1657
all 17808
all 17809
all 17810
= 1397 5836
imp 17812 89
all 17813
imp 17814 89
+ 5841 292
= 142 17816
imp 17817 89
all 17818
imp 17819 89
imp 17820 89
imp 17815 17821
imp 17822 89
= 964 5851
imp 17824 89
all 17825
imp 17826 89
+ 5856 285
= 17 17828
imp 17829 89
all 17830
imp 17831 89
imp 17832 89
imp 17827 17833
imp 17834 89
imp 17835 89
imp 17823 17836
imp 17837 89
imp 17838 89
imp 17811 17839
imp 17840 89
imp 17841 89
imp 278 17842
imp 17843 89
imp 17844 89
imp 262 17845
imp 17846 89
imp 17847 89
all 17848
imp 17849 89
imp 17850 89
all 17851
imp 17852 89
imp 17853 89
all 17854
imp 17855 89
imp 17856 89
all 17857
imp 17858 89
* 142 0
mul0 142
law 17861
subst 17859 17860 0 17862 2513
mp 14799 17807 17863
mp 1200 17864 8446
intro 17865
dne 17866
subst 6045 1 0 17867 6047
spec 102 17 2513
subst 1722 0 1 17868 17869
intro 17870
gen 17871
gen 17872
mp 17713 17714 17873
* 1512 919
= 280 17875
imp 17876 89
all 17877
imp 17878 89
imp 17879 1487
all 17880
all 17881
all 17882
* 919 318
s 17884
* 17885 127
s 17886
= 964 17887
imp 17888 89
all 17889
imp 17890 89
* 1 17887
+ 17892 285
= 142 17893
imp 17894 89
all 17895
imp 17896 89
imp 17897 89
imp 17891 17898
imp 17899 89
* 17885 5
s 17901
= 981 17902
imp 17903 89
all 17904
imp 17905 89
* 1 17902
+ 17907 308
= 17 17908
imp 17909 89
all 17910
imp 17911 89
imp 17912 89
imp 17906 17913
imp 17914 89
imp 17915 89
imp 17900 17916
imp 17917 89
imp 17918 89
imp 17883 17919
imp 17920 89
imp 17921 89
imp 278 17922
imp 17923 89
imp 17924 89
imp 262 17925
imp 17926 89
imp 17927 89
all 17928
imp 17929 89
imp 17930 89
all 17931
imp 17932 89
imp 17933 89
all 17934
imp 17935 89
imp 17936 89
all 17937
imp 17938 89
imp 17939 89
all 17940
imp 17941 89
imp 17942 89
all 17943
imp 6544 89
all 17945
imp 17946 89
imp 17947 89
all 17948
imp 17949 89
imp 6594 89
all 17951
imp 17952 89
imp 17953 89
all 17954
imp 17955 89
all 17956
spec 1107 292 2513
spec 17957 285 17958
spec 17950 4176 17959
= 2488 127
imp 17961 89
all 17962
imp 17963 89
+ 1769 1362
* 2581 308
+ 1358 17966
= 127 17967
= 17 17965
imp 17969 89
imp 17968 17970
+ 17875 1512
= 280 17972
imp 17973 89
all 17974
imp 17975 89
imp 17976 1487
all 17977
all 17978
all 17979
+ 17884 919
s 17981
* 17982 127
s 17983
= 1384 17984
imp 17985 89
all 17986
imp 17987 89
* 1 17984
+ 17989 320
= 142 17990
imp 17991 89
all 17992
imp 17993 89
imp 17994 89
imp 17988 17995
imp 17996 89
* 17982 5
s 17998
= 1397 17999
imp 18000 89
all 18001
imp 18002 89
* 1 17999
+ 18004 292
= 17 18005
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
imp 18003 18010
imp 18011 89
imp 18012 89
imp 17997 18013
imp 18014 89
imp 18015 89
imp 17980 18016
imp 18017 89
imp 18018 89
imp 278 18019
imp 18020 89
imp 18021 89
imp 262 18022
imp 18023 89
imp 18024 89
all 18025
imp 18026 89
imp 18027 89
all 18028
imp 18029 89
imp 18030 89
all 18031
imp 18032 89
imp 18033 89
all 18034
imp 18035 89
imp 6950 15391
imp 18037 89
imp 18038 89
imp 278 18039
imp 18040 89
imp 18041 89
imp 262 18042
imp 18043 89
imp 18044 89
all 18045
imp 18046 89
imp 18047 89
all 18048
imp 18049 89
imp 18050 89
all 18051
imp 18052 89
imp 18053 89
all 18054
imp 18055 89
imp 7073 15488
imp 18057 89
imp 18058 89
imp 278 18059
imp 18060 89
imp 18061 89
imp 262 18062
imp 18063 89
imp 18064 89
all 18065
imp 18066 89
imp 18067 89
all 18068
imp 18069 89
imp 18070 89
all 18071
imp 18072 89
imp 18073 89
all 18074
imp 18075 89
* 1450 1261
+ 18077 1450
= 280 18078
imp 18079 89
all 18080
imp 18081 89
imp 18082 6520
all 18083
all 18084
all 18085
+ 1615 1261
s 18087
* 18088 127
s 18089
= 3487 18090
imp 18091 89
all 18092
imp 18093 89
* 1 18090
+ 18095 318
= 142 18096
imp 18097 89
all 18098
imp 18099 89
imp 18100 89
imp 18094 18101
imp 18102 89
* 18088 5
s 18104
= 981 18105
imp 18106 89
all 18107
imp 18108 89
* 1 18105
+ 18110 308
= 17 18111
imp 18112 89
all 18113
imp 18114 89
imp 18115 89
imp 18109 18116
imp 18117 89
imp 18118 89
imp 18103 18119
imp 18120 89
imp 18121 89
imp 18086 18122
imp 18123 89
imp 18124 89
imp 278 18125
imp 18126 89
imp 18127 89
imp 262 18128
imp 18129 89
imp 18130 89
all 18131
imp 18132 89
imp 18133 89
all 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 18139 89
all 18140
imp 18141 89
* 7992 285
+ 7920 18143
= 142 18144
+ 13267 6087
= 1 18146
imp 18147 89
imp 18145 18148
imp 18149 89
imp 18142 18150
imp 18076 18151
= 4951 15042
imp 18153 89
all 18154
imp 18155 89
+ 15047 919
= 17 18157
imp 18158 89
all 18159
imp 18160 89
imp 18161 89
imp 18156 18162
imp 18163 89
imp 18164 89
imp 15535 18165
imp 18166 89
imp 18167 89
imp 15025 18168
imp 18169 89
imp 18170 89
imp 278 18171
imp 18172 89
imp 18173 89
imp 262 18174
imp 18175 89
imp 18176 89
all 18177
imp 18178 89
imp 18179 89
all 18180
imp 18181 89
imp 18182 89
all 18183
imp 18184 89
imp 18185 89
all 18186
imp 18187 89
* 1448 1259
+ 18189 1448
= 280 18190
imp 18191 89
all 18192
imp 18193 89
imp 18194 2630
all 18195
all 18196
all 18197
* 1259 921
+ 18199 1259
s 18200
* 18201 127
s 18202
= 964 18203
imp 18204 89
all 18205
imp 18206 89
* 1 18203
+ 18208 285
= 142 18209
imp 18210 89
all 18211
imp 18212 89
imp 18213 89
imp 18207 18214
imp 18215 89
* 18201 5
s 18217
= 981 18218
imp 18219 89
all 18220
imp 18221 89
* 1 18218
+ 18223 308
= 17 18224
imp 18225 89
all 18226
imp 18227 89
imp 18228 89
imp 18222 18229
imp 18230 89
imp 18231 89
imp 18216 18232
imp 18233 89
imp 18234 89
imp 18198 18235
imp 18236 89
imp 18237 89
imp 278 18238
imp 18239 89
imp 18240 89
imp 262 18241
imp 18242 89
imp 18243 89
all 18244
imp 18245 89
imp 18246 89
all 18247
imp 18248 89
imp 18249 89
all 18250
imp 18251 89
imp 18252 89
all 18253
imp 18254 89
* 914 17
* 18256 292
+ 7933 18257
= 5 18258
+ 13333 13730
= 1 18260
imp 18261 89
imp 18259 18262
imp 18263 89
imp 18255 18264
imp 18188 18265
all 18266
= 3089 15581
imp 18268 89
all 18269
imp 18270 89
+ 15586 1259
= 142 18272
imp 18273 89
all 18274
imp 18275 89
imp 18276 89
imp 18271 18277
imp 18278 89
imp 18279 15677
imp 18280 89
imp 18281 89
imp 15579 18282
imp 18283 89
imp 18284 89
imp 278 18285
imp 18286 89
imp 18287 89
imp 262 18288
imp 18289 89
imp 18290 89
all 18291
imp 18292 89
imp 18293 89
all 18294
imp 18295 89
imp 18296 89
all 18297
imp 18298 89
imp 18299 89
all 18300
imp 18301 89
* 2593 1512
+ 18303 2593
= 280 18304
imp 18305 89
all 18306
imp 18307 89
imp 18308 2734
all 18309
all 18310
all 18311
s 17972
* 18313 127
s 18314
= 964 18315
imp 18316 89
all 18317
imp 18318 89
* 1 18315
+ 18320 285
= 142 18321
imp 18322 89
all 18323
imp 18324 89
imp 18325 89
imp 18319 18326
imp 18327 89
* 18313 5
s 18329
= 981 18330
imp 18331 89
all 18332
imp 18333 89
* 1 18330
+ 18335 308
= 17 18336
imp 18337 89
all 18338
imp 18339 89
imp 18340 89
imp 18334 18341
imp 18342 89
imp 18343 89
imp 18328 18344
imp 18345 89
imp 18346 89
imp 18312 18347
imp 18348 89
imp 18349 89
imp 278 18350
imp 18351 89
imp 18352 89
imp 262 18353
imp 18354 89
imp 18355 89
all 18356
imp 18357 89
imp 18358 89
all 18359
imp 18360 89
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
all 18365
imp 18366 89
* 921 127
* 18368 17
+ 13787 18369
= 5 18370
+ 161 13750
= 1 18372
imp 18373 89
imp 18371 18374
imp 18375 89
imp 18367 18376
imp 18302 18377
all 18378
all 18379
* 2591 1450
+ 18381 2591
= 280 18382
imp 18383 89
all 18384
imp 18385 89
imp 18386 2866
all 18387
all 18388
all 18389
s 18078
* 18391 127
s 18392
= 964 18393
imp 18394 89
all 18395
imp 18396 89
* 1 18393
+ 18398 285
= 142 18399
imp 18400 89
all 18401
imp 18402 89
imp 18403 89
imp 18397 18404
imp 18405 89
* 18391 5
s 18407
= 981 18408
imp 18409 89
all 18410
imp 18411 89
* 1 18408
+ 18413 308
= 17 18414
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
imp 18412 18419
imp 18420 89
imp 18421 89
imp 18406 18422
imp 18423 89
imp 18424 89
imp 18390 18425
imp 18426 89
imp 18427 89
imp 278 18428
imp 18429 89
imp 18430 89
imp 262 18431
imp 18432 89
imp 18433 89
all 18434
imp 18435 89
imp 18436 89
all 18437
imp 18438 89
imp 18439 89
all 18440
imp 18441 89
imp 18442 89
all 18443
imp 18444 89
* 919 142
* 18446 17
+ 1583 18447
= 5 18448
imp 18449 5155
imp 18450 89
imp 18445 18451
imp 16249 18452
all 18453
all 18454
all 18455
* 2696 1448
+ 18457 919
= 280 18458
imp 18459 89
all 18460
imp 18461 89
imp 18462 2934
all 18463
all 18464
all 18465
+ 18189 318
s 18467
* 18468 127
s 18469
= 964 18470
imp 18471 89
all 18472
imp 18473 89
* 1 18470
+ 18475 285
= 142 18476
imp 18477 89
all 18478
imp 18479 89
imp 18480 89
imp 18474 18481
imp 18482 89
* 18468 5
s 18484
= 981 18485
imp 18486 89
all 18487
imp 18488 89
* 1 18485
+ 18490 308
= 17 18491
imp 18492 89
all 18493
imp 18494 89
imp 18495 89
imp 18489 18496
imp 18497 89
imp 18498 89
imp 18483 18499
imp 18500 89
imp 18501 89
imp 18466 18502
imp 18503 89
imp 18504 89
imp 278 18505
imp 18506 89
imp 18507 89
imp 262 18508
imp 18509 89
imp 18510 89
all 18511
imp 18512 89
imp 18513 89
all 18514
imp 18515 89
imp 18516 89
all 18517
imp 18518 89
imp 18519 89
all 18520
imp 18521 89
* 1261 308
* 18523 17
+ 1578 18524
= 5 18525
imp 18526 1586
imp 18527 89
imp 18522 18528
imp 15782 18529
all 18530
all 18531
all 18532
all 18533
= 280 18077
imp 18535 89
all 18536
imp 18537 89
imp 18538 6520
all 18539
all 18540
all 18541
s 1615
* 18543 127
s 18544
= 1397 18545
imp 18546 89
all 18547
imp 18548 89
* 1 18545
+ 18550 292
= 142 18551
imp 18552 89
all 18553
imp 18554 89
imp 18555 89
imp 18549 18556
imp 18557 89
* 18543 5
s 18559
= 981 18560
imp 18561 89
all 18562
imp 18563 89
* 1 18560
+ 18565 308
= 17 18566
imp 18567 89
all 18568
imp 18569 89
imp 18570 89
imp 18564 18571
imp 18572 89
imp 18573 89
imp 18558 18574
imp 18575 89
imp 18576 89
imp 18542 18577
imp 18578 89
imp 18579 89
imp 278 18580
imp 18581 89
imp 18582 89
imp 262 18583
imp 18584 89
imp 18585 89
all 18586
imp 18587 89
imp 18588 89
all 18589
imp 18590 89
imp 18591 89
all 18592
imp 18593 89
imp 18594 89
all 18595
imp 18596 89
imp 1258 3309
all 18598
all 18599
all 18600
imp 18601 1413
imp 18602 89
imp 18603 89
imp 278 18604
imp 18605 89
imp 18606 89
imp 262 18607
imp 18608 89
imp 18609 89
all 18610
imp 18611 89
imp 18612 89
all 18613
imp 18614 89
imp 18615 89
all 18616
imp 18617 89
imp 18618 89
all 18619
imp 18620 89
* 2765 2593
+ 18622 919
= 280 18623
imp 18624 89
all 18625
imp 18626 89
imp 18627 3309
all 18628
all 18629
all 18630
+ 18303 318
s 18632
* 18633 127
s 18634
= 964 18635
imp 18636 89
all 18637
imp 18638 89
* 1 18635
+ 18640 285
= 142 18641
imp 18642 89
all 18643
imp 18644 89
imp 18645 89
imp 18639 18646
imp 18647 89
* 18633 5
s 18649
= 981 18650
imp 18651 89
all 18652
imp 18653 89
* 1 18650
+ 18655 308
= 17 18656
imp 18657 89
all 18658
imp 18659 89
imp 18660 89
imp 18654 18661
imp 18662 89
imp 18663 89
imp 18648 18664
imp 18665 89
imp 18666 89
imp 18631 18667
imp 18668 89
imp 18669 89
imp 278 18670
imp 18671 89
imp 18672 89
imp 262 18673
imp 18674 89
imp 18675 89
all 18676
imp 18677 89
imp 18678 89
all 18679
imp 18680 89
imp 18681 89
all 18682
imp 18683 89
imp 18684 89
all 18685
imp 18686 89
* 1259 308
* 18688 17
+ 5306 18689
= 5 18690
+ 5311 1583
= 1 18692
imp 18693 89
imp 18691 18694
imp 18695 89
imp 18687 18696
imp 18621 18697
all 18698
all 18699
all 18700
all 18701
all 18702
imp 18597 18703
= 280 18189
imp 18705 89
all 18706
imp 18707 89
imp 18708 2630
all 18709
all 18710
all 18711
s 18199
* 18713 127
s 18714
= 964 18715
imp 18716 89
all 18717
imp 18718 89
* 1 18715
+ 18720 285
= 142 18721
imp 18722 89
all 18723
imp 18724 89
imp 18725 89
imp 18719 18726
imp 18727 89
* 18713 5
s 18729
= 981 18730
imp 18731 89
all 18732
imp 18733 89
* 1 18730
+ 18735 308
= 17 18736
imp 18737 89
all 18738
imp 18739 89
imp 18740 89
imp 18734 18741
imp 18742 89
imp 18743 89
imp 18728 18744
imp 18745 89
imp 18746 89
imp 18712 18747
imp 18748 89
imp 18749 89
imp 278 18750
imp 18751 89
imp 18752 89
imp 262 18753
imp 18754 89
imp 18755 89
all 18756
imp 18757 89
imp 18758 89
all 18759
imp 18760 89
imp 18761 89
all 18762
imp 18763 89
imp 18764 89
all 18765
imp 18766 89
imp 1258 3482
all 18768
all 18769
all 18770
imp 18771 1413
imp 18772 89
imp 18773 89
imp 278 18774
imp 18775 89
imp 18776 89
imp 262 18777
imp 18778 89
imp 18779 89
all 18780
imp 18781 89
imp 18782 89
all 18783
imp 18784 89
imp 18785 89
all 18786
imp 18787 89
imp 18788 89
all 18789
imp 18790 89
* 2896 2591
+ 18792 919
= 280 18793
imp 18794 89
all 18795
imp 18796 89
imp 18797 3482
all 18798
all 18799
all 18800
+ 18381 318
s 18802
* 18803 127
s 18804
= 964 18805
imp 18806 89
all 18807
imp 18808 89
* 1 18805
+ 18810 285
= 142 18811
imp 18812 89
all 18813
imp 18814 89
imp 18815 89
imp 18809 18816
imp 18817 89
* 18803 5
s 18819
= 981 18820
imp 18821 89
all 18822
imp 18823 89
* 1 18820
+ 18825 308
= 17 18826
imp 18827 89
all 18828
imp 18829 89
imp 18830 89
imp 18824 18831
imp 18832 89
imp 18833 89
imp 18818 18834
imp 18835 89
imp 18836 89
imp 18801 18837
imp 18838 89
imp 18839 89
imp 278 18840
imp 18841 89
imp 18842 89
imp 262 18843
imp 18844 89
imp 18845 89
all 18846
imp 18847 89
imp 18848 89
all 18849
imp 18850 89
imp 18851 89
all 18852
imp 18853 89
imp 18854 89
all 18855
imp 18856 89
+ 1578 5228
= 5 18858
imp 18859 1586
imp 18860 89
imp 18857 18861
imp 18791 18862
all 18863
all 18864
all 18865
all 18866
all 18867
imp 18767 18868
all 18869
imp 1258 3663
all 18871
all 18872
all 18873
imp 18874 1413
imp 18875 89
imp 18876 89
imp 278 18877
imp 18878 89
imp 18879 89
imp 262 18880
imp 18881 89
imp 18882 89
all 18883
imp 18884 89
imp 18885 89
all 18886
imp 18887 89
imp 18888 89
all 18889
imp 18890 89
imp 18891 89
all 18892
imp 18893 89
imp 1517 3663
all 18895
all 18896
all 18897
imp 18898 1557
imp 18899 89
imp 18900 89
imp 278 18901
imp 18902 89
imp 18903 89
imp 262 18904
imp 18905 89
imp 18906 89
all 18907
imp 18908 89
imp 18909 89
all 18910
imp 18911 89
imp 18912 89
all 18913
imp 18914 89
imp 18915 89
all 18916
imp 18917 89
* 1450 308
* 18919 17
+ 1578 18920
= 5 18921
imp 18922 1586
imp 18923 89
imp 18918 18924
imp 18894 18925
all 18926
all 18927
all 18928
all 18929
all 18930
imp 2758 18931
all 18932
all 18933
* 292 142
+ 3796 1451
s 18936
+ 18937 1
= 18938 327
imp 18939 89
all 18940
imp 18941 89
+ 332 18936
= 292 18943
imp 18944 89
all 18945
imp 18946 89
imp 18947 89
imp 18942 18948
imp 18949 89
imp 18950 3829
imp 18951 89
imp 317 18952
imp 301 18953
imp 1258 18954
all 18955
all 18956
all 18957
imp 18958 1413
imp 18959 89
imp 18960 89
imp 278 18961
imp 18962 89
imp 18963 89
imp 262 18964
imp 18965 89
imp 18966 89
all 18967
imp 18968 89
imp 18969 89
all 18970
imp 18971 89
imp 18972 89
all 18973
imp 18974 89
imp 18975 89
all 18976
imp 18977 89
imp 1517 18954
all 18979
all 18980
all 18981
imp 18982 1557
imp 18983 89
imp 18984 89
imp 278 18985
imp 18986 89
imp 18987 89
imp 262 18988
imp 18989 89
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
imp 18996 89
all 18997
imp 18998 89
imp 18999 89
all 19000
imp 19001 89
imp 19002 1588
imp 18978 19003
all 19004
all 19005
all 19006
all 19007
all 19008
imp 2826 19009
all 19010
all 19011
all 19012
spec 1600 318 2513
spec 19013 320 19014
spec 18934 18935 19015
spec 18870 5 19016
spec 18704 1 19017
mp 17939 19018 2513
spec 18534 292 19019
spec 18456 285 19020
spec 18380 308 19021
spec 18267 127 19022
spec 18152 17 19023
mp 18056 19024 2513
imp 16361 6419
imp 19026 89
imp 19027 89
imp 278 19028
imp 19029 89
imp 19030 89
imp 262 19031
imp 19032 89
imp 19033 89
all 19034
imp 19035 89
imp 19036 89
all 19037
imp 19038 89
imp 19039 89
all 19040
imp 19041 89
imp 19042 89
all 19043
imp 19044 89
* 292 732
+ 18935 292
* 320 734
= 19048 1
+ 10998 292
+ 1031 320
= 1 19051
+ 1 320
= 19051 19053
spec 6098 142 6099
refl 19047
law 19056
subst 19054 18935 10998 19055 19057
subst 19052 19047 19050 19058 19057
+ 51 142
* 292 19060
+ 51 308
* 320 19062
= 19063 1
+ 292 10998
= 13922 19053
spec 15 292 2513
spec 19066 10998 19067
* 292 51
+ 19069 18935
* 320 51
+ 19071 1031
= 19072 1
+ 292 18935
+ 320 1031
= 19075 13922
refl 19074
law 19077
subst 19076 18935 10998 19055 19078
+ 1 1031
= 19072 19080
spec 53 292 2513
refl 19070
law 19083
subst 19081 19069 292 19082 19084
subst 19073 19074 19065 19079 19085
* 320 263
+ 19071 2581
= 19087 19088
spec 13667 51 13668
spec 19089 142 19090
subst 19064 19070 19065 19086 19091
subst 19064 19065 19050 19068 19092
= 19048 2581
= 734 1
spec 13396 51 13397
= 1 8502
= 8502 1
+ 142 0
s 19099
+ 308 0
s 19101
= 19102 208
add0 142
law 19104
refl 19100
law 19106
subst 19103 19099 142 19105 19107
addS 142 0
law 19109
subst 19098 19100 732 19108 19110
refl 16592
law 19112
subst 19097 16592 732 19111 19113
subst 19095 16592 19060 19096 19114
refl 19046
law 19116
subst 19094 732 19060 19115 19117
subst 19049 19061 19050 19093 19118
subst 19049 19050 19047 19059 19119
subst 19045 19046 19047 19120 2513
mp 18036 19025 19121
mp 17969 2513 2513
intro 19123
intro 19124
mp 17971 19122 19125
intro 19126
dne 19127
subst 1922 17 17965 19128 7854
= 2488 6087
imp 19130 89
all 19131
imp 19132 89
= 2488 13267
imp 19134 89
all 19135
imp 19136 89
= 2576 13333
imp 19138 89
all 19139
imp 19140 89
+ 13333 5
= 2576 19142
imp 19143 89
all 19144
imp 19145 89
imp 6151 19146
imp 19141 19147
= 2581 17
imp 19149 89
all 19150
imp 19151 89
= 2581 5
imp 19153 89
all 19154
imp 19155 89
= 2581 18
imp 19157 89
all 19158
imp 19159 89
imp 19156 19160
imp 19152 19161
all 19162
spec 1613 308 2513
spec 19163 1769 19164
spec 19148 1362 19165
= 2488 1362
spec 66 308 2513
spec 19167 5 19168
= 2488 285
imp 19170 89
all 19171
imp 19172 89
= 2576 292
imp 19174 89
all 19175
imp 19176 89
= 2576 2527
imp 19178 89
all 19179
imp 19180 89
imp 19177 19181
= 2581 69
imp 19183 89
all 19184
imp 19185 89
imp 19152 19186
all 19187
spec 427 308 2513
spec 19188 308 19189
spec 19182 5 19190
spec 92 308 2513
mp 19173 19191 19192
subst 6151 2005 1769 19169 19193
mp 19137 19166 19194
= 2576 17
imp 19196 89
all 19197
imp 19198 89
= 2576 69
imp 19200 89
all 19201
imp 19202 89
imp 19199 19203
spec 19188 1 19189
spec 19204 285 19205
imp 18597 6151
imp 18767 19156
all 19208
spec 19209 5 2513
spec 19207 1 19210
mp 17939 19211 2513
mp 6824 19206 19212
mp 19133 19195 19213
subst 6151 17965 17 19129 19214
mp 17964 2513 19215
intro 19216
gen 19217
mp 17941 2513 19218
intro 19219
dne 19220
mp 11089 2513 19221
intro 19222
gen 19223
mp 17944 17960 19224
intro 19225
dne 19226
intro 19227
gen 19228
gen 19229
intro 19230
gen 19231
mp 17645 17874 19232
intro 19233
gen 19234
gen 19235
gen 19236
gen 19237
gen 19238
mp 1732 17575 19239
intro 19240
imp 14120 89
= 1359 14121
imp 19243 89
all 19244
imp 19245 89
= 8885 14117
spec 19244 8 2513
* 308 18
= 19249 1
+ 4176 2005
= 19251 1
= 2006 143
refl 2047
law 19254
subst 19253 1718 17 2513 19255
+ 1 2005
= 19251 19257
refl 8886
law 19259
subst 19258 1763 127 2513 19260
subst 19252 2047 14117 19256 19261
= 14416 14413
* 285 8
+ 7921 2488
= 19264 19265
all 19266
spec 74 142 2513
spec 19267 5 19268
spec 19263 1 19269
subst 19250 8886 14117 19262 19270
mp 19247 19248 19271
intro 19272
mp 19246 2513 19273
intro 19274
gen 19275
mp 6623 2513 19276
intro 19277
dne 19278
mp 19242 2513 19279
intro 19280
gen 19281
mp 419 2513 19282
intro 19283
dne 19284
intro 19285
intro 19286
gen 19287
gen 19288
gen 19289
mp 1614 19241 19290
intro 19291
imp 7568 1487
all 19293
all 19294
all 19295
= 1384 7575
imp 19297 89
all 19298
imp 19299 89
+ 7580 320
= 142 19301
imp 19302 89
all 19303
imp 19304 89
imp 19305 89
imp 19300 19306
imp 19307 89
= 1397 7590
imp 19309 89
all 19310
imp 19311 89
+ 7595 292
= 17 19313
imp 19314 89
all 19315
imp 19316 89
imp 19317 89
imp 19312 19318
imp 19319 89
imp 19320 89
imp 19308 19321
imp 19322 89
imp 19323 89
imp 19296 19324
imp 19325 89
imp 19326 89
imp 278 19327
imp 19328 89
imp 19329 89
imp 262 19330
imp 19331 89
imp 19332 89
all 19333
imp 19334 89
imp 19335 89
all 19336
imp 19337 89
imp 19338 89
all 19339
imp 19340 89
imp 19341 89
all 19342
imp 19343 89
+ 1512 3488
= 280 19345
imp 19346 89
all 19347
imp 19348 89
imp 19349 1487
all 19350
all 19351
all 19352
+ 919 1303
s 19354
* 19355 127
s 19356
= 964 19357
imp 19358 89
all 19359
imp 19360 89
* 1 19357
+ 19362 285
= 142 19363
imp 19364 89
all 19365
imp 19366 89
imp 19367 89
imp 19361 19368
imp 19369 89
* 19355 5
s 19371
= 981 19372
imp 19373 89
all 19374
imp 19375 89
* 1 19372
+ 19377 308
= 17 19378
imp 19379 89
all 19380
imp 19381 89
imp 19382 89
imp 19376 19383
imp 19384 89
imp 19385 89
imp 19370 19386
imp 19387 89
imp 19388 89
imp 19353 19389
imp 19390 89
imp 19391 89
imp 278 19392
imp 19393 89
imp 19394 89
imp 262 19395
imp 19396 89
imp 19397 89
all 19398
imp 19399 89
imp 19400 89
all 19401
imp 19402 89
imp 19403 89
all 19404
imp 19405 89
imp 19406 89
all 19407
imp 19408 89
imp 19409 1588
imp 19344 19410
all 19411
all 19412
all 19413
all 19414
imp 1594 19415
all 19416
imp 6254 6192
imp 19418 89
imp 19419 89
imp 278 19420
imp 19421 89
imp 19422 89
imp 262 19423
imp 19424 89
imp 19425 89
all 19426
imp 19427 89
imp 19428 89
all 19429
imp 19430 89
imp 19431 89
all 19432
imp 19433 89
imp 19434 89
all 19435
imp 19436 89
+ 1259 0
= 280 19438
imp 19439 89
all 19440
imp 19441 89
imp 19442 6250
all 19443
all 19444
all 19445
+ 921 0
s 19447
* 19448 127
s 19449
= 964 19450
imp 19451 89
all 19452
imp 19453 89
* 1 19450
+ 19455 285
= 142 19456
imp 19457 89
all 19458
imp 19459 89
imp 19460 89
imp 19454 19461
imp 19462 89
* 19448 5
s 19464
= 981 19465
imp 19466 89
all 19467
imp 19468 89
* 1 19465
+ 19470 308
= 17 19471
imp 19472 89
all 19473
imp 19474 89
imp 19475 89
imp 19469 19476
imp 19477 89
imp 19478 89
imp 19463 19479
imp 19480 89
imp 19481 89
imp 19446 19482
imp 19483 89
imp 19484 89
imp 278 19485
imp 19486 89
imp 19487 89
imp 262 19488
imp 19489 89
imp 19490 89
all 19491
imp 19492 89
imp 19493 89
all 19494
imp 19495 89
imp 19496 89
all 19497
imp 19498 89
imp 19499 89
all 19500
imp 19501 89
* 18935 17
+ 1583 19503
= 5 19504
imp 19505 5155
imp 19506 89
imp 19502 19507
imp 19437 19508
all 19509
all 19510
all 19511
all 19512
ind 1594
* 1031 127
+ 2488 19515
= 17 19516
imp 6297 6269
imp 19518 89
imp 19519 89
imp 278 19520
imp 19521 89
imp 19522 89
imp 262 19523
imp 19524 89
imp 19525 89
all 19526
imp 19527 89
imp 19528 89
all 19529
imp 19530 89
imp 19531 89
all 19532
imp 19533 89
imp 19534 89
all 19535
imp 19536 89
imp 19537 6292
imp 284 6520
all 19539
all 19540
all 19541
imp 19542 1178
imp 19543 89
imp 19544 89
imp 278 19545
imp 19546 89
imp 19547 89
imp 262 19548
imp 19549 89
imp 19550 89
all 19551
imp 19552 89
imp 19553 89
all 19554
imp 19555 89
imp 19556 89
all 19557
imp 19558 89
imp 19559 89
all 19560
imp 19561 89
imp 19562 1201
all 19563
+ 2592 1110
s 19565
+ 19566 1
= 19567 327
imp 19568 89
all 19569
imp 19570 89
+ 332 19565
= 292 19572
imp 19573 89
all 19574
imp 19575 89
imp 19576 89
imp 19571 19577
imp 19578 89
imp 19579 2626
imp 19580 89
imp 317 19581
imp 301 19582
imp 284 19583
all 19584
all 19585
all 19586
imp 19587 1178
imp 19588 89
imp 19589 89
imp 278 19590
imp 19591 89
imp 19592 89
imp 262 19593
imp 19594 89
imp 19595 89
all 19596
imp 19597 89
imp 19598 89
all 19599
imp 19600 89
imp 19601 89
all 19602
imp 19603 89
imp 19604 89
all 19605
imp 19606 89
imp 19607 1201
all 19608
all 19609
spec 1205 320 2513
spec 19610 292 19611
spec 19564 127 19612
spec 19538 17 19613
mp 19437 19614 2513
mp 6159 2513 2513
intro 19616
intro 19617
mp 6160 19615 19618
intro 19619
dne 19620
subst 8495 127 51 19621 8497
* 285 51
* 1031 1
+ 19623 19624
= 17 19625
mp 6160 19615 6444
intro 19627
dne 19628
subst 1922 17 0 19629 7854
* 308 51
* 18935 0
+ 19631 19632
* 1031 0
+ 19623 19634
= 1 19635
= 19635 1
add0 308
law 19638
+ 308 19632
+ 285 19634
= 19641 5921
= 19634 1
* 10998 0
mul0 10998
law 19645
* 1 0
= 19634 19647
refl 19632
law 19649
subst 19648 18935 10998 19055 19650
subst 19643 19644 0 19646 19651
refl 19640
law 19653
subst 19642 19632 0 19652 19654
+ 1 19634
= 19635 19656
spec 53 308 2513
refl 19633
law 19659
subst 19657 19631 308 19658 19660
subst 19637 19640 19101 19655 19661
subst 19637 19101 308 19639 19662
subst 19636 19633 308 19663 19660
= 5 308
imp 8495 89
imp 19665 19666
imp 6898 15331
imp 19668 89
imp 19669 89
imp 278 19670
imp 19671 89
imp 19672 89
imp 262 19673
imp 19674 89
imp 19675 89
all 19676
imp 19677 89
imp 19678 89
all 19679
imp 19680 89
imp 19681 89
all 19682
imp 19683 89
imp 19684 89
all 19685
imp 19686 89
= 1397 3490
imp 19688 89
all 19689
imp 19690 89
+ 3495 292
= 142 19692
imp 19693 89
all 19694
imp 19695 89
imp 19696 89
imp 19691 19697
imp 19698 89
= 964 3505
imp 19700 89
all 19701
imp 19702 89
+ 3510 285
= 17 19704
imp 19705 89
all 19706
imp 19707 89
imp 19708 89
imp 19703 19709
imp 19710 89
imp 19711 89
imp 19699 19712
imp 19713 89
imp 19714 89
imp 6950 19715
imp 19716 89
imp 19717 89
imp 278 19718
imp 19719 89
imp 19720 89
imp 262 19721
imp 19722 89
imp 19723 89
all 19724
imp 19725 89
imp 19726 89
all 19727
imp 19728 89
imp 19729 89
all 19730
imp 19731 89
imp 19732 89
all 19733
imp 19734 89
imp 15375 6976
imp 19736 89
imp 19737 89
imp 6950 19738
imp 19739 89
imp 19740 89
imp 278 19741
imp 19742 89
imp 19743 89
imp 262 19744
imp 19745 89
imp 19746 89
all 19747
imp 19748 89
imp 19749 89
all 19750
imp 19751 89
imp 19752 89
all 19753
imp 19754 89
imp 19755 89
all 19756
imp 19757 89
= 17 285
imp 19759 202
imp 19760 89
imp 19758 19761
imp 19735 19762
imp 7073 3701
imp 19764 89
imp 19765 89
imp 278 19766
imp 19767 89
imp 19768 89
imp 262 19769
imp 19770 89
imp 19771 89
all 19772
imp 19773 89
imp 19774 89
all 19775
imp 19776 89
imp 19777 89
all 19778
imp 19779 89
imp 19780 89
all 19781
imp 19782 89
imp 7121 1438
imp 19783 19784
all 19785
= 3487 15027
imp 19787 89
all 19788
imp 19789 89
+ 15032 318
= 142 19791
imp 19792 89
all 19793
imp 19794 89
imp 19795 89
imp 19790 19796
imp 19797 89
imp 19798 15548
imp 19799 89
imp 19800 89
imp 15025 19801
imp 19802 89
imp 19803 89
imp 278 19804
imp 19805 89
imp 19806 89
imp 262 19807
imp 19808 89
imp 19809 89
all 19810
imp 19811 89
imp 19812 89
all 19813
imp 19814 89
imp 19815 89
all 19816
imp 19817 89
imp 19818 89
all 19819
imp 19820 89
imp 15079 12253
imp 19821 19822
all 19823
all 19824
imp 15579 15680
imp 19826 89
imp 19827 89
imp 278 19828
imp 19829 89
imp 19830 89
imp 262 19831
imp 19832 89
imp 19833 89
all 19834
imp 19835 89
imp 19836 89
all 19837
imp 19838 89
imp 19839 89
all 19840
imp 19841 89
imp 19842 89
all 19843
imp 19844 89
imp 15633 1438
imp 19845 19846
all 19847
all 19848
all 19849
imp 2870 1413
imp 19851 89
imp 19852 89
imp 278 19853
imp 19854 89
imp 19855 89
imp 262 19856
imp 19857 89
imp 19858 89
all 19859
imp 19860 89
imp 19861 89
all 19862
imp 19863 89
imp 19864 89
all 19865
imp 19866 89
imp 19867 89
all 19868
imp 19869 89
imp 2890 1438
imp 19870 19871
all 19872
all 19873
all 19874
all 19875
+ 2897 1262
s 19877
+ 19878 1
= 19879 327
imp 19880 89
all 19881
imp 19882 89
+ 332 19877
= 292 19884
imp 19885 89
all 19886
imp 19887 89
imp 19888 89
imp 19883 19889
imp 19890 89
imp 19891 2930
imp 19892 89
imp 317 19893
imp 301 19894
imp 1258 19895
all 19896
all 19897
all 19898
imp 19899 1413
imp 19900 89
imp 19901 89
imp 278 19902
imp 19903 89
imp 19904 89
imp 262 19905
imp 19906 89
imp 19907 89
all 19908
imp 19909 89
imp 19910 89
all 19911
imp 19912 89
imp 19913 89
all 19914
imp 19915 89
imp 19916 89
all 19917
imp 19918 89
imp 19899 1337
imp 19920 89
imp 19921 89
imp 278 19922
imp 19923 89
imp 19924 89
imp 262 19925
imp 19926 89
imp 19927 89
all 19928
imp 19929 89
imp 19930 89
all 19931
imp 19932 89
imp 19933 89
all 19934
imp 19935 89
imp 19936 89
all 19937
imp 19938 89
imp 19939 1438
imp 19919 19940
all 19941
all 19942
all 19943
all 19944
all 19945
spec 1446 320 2513
spec 19946 292 19947
spec 19876 285 19948
spec 19850 5 19949
spec 19825 1 19950
spec 19786 308 19951
spec 19763 142 19952
imp 7354 17839
imp 19954 89
imp 19955 89
imp 278 19956
imp 19957 89
imp 19958 89
imp 262 19959
imp 19960 89
imp 19961 89
all 19962
imp 19963 89
imp 19964 89
all 19965
imp 19966 89
imp 19967 89
all 19968
imp 19969 89
imp 19970 89
all 19971
imp 19972 89
+ 285 0
add0 285
law 19975
subst 19973 19974 285 19976 2513
mp 7647 19953 19977
mp 19687 19978 2513
mp 19665 2513 2513
intro 19980
intro 19981
mp 19667 19979 19982
intro 19983
dne 19984
subst 1435 308 19633 19664 19985
subst 19626 0 17 19630 19986
subst 19517 51 127 19622 19987
mp 19505 2513 19988
+ 1578 1359
= 5 19990
+ 2488 19631
= 5 19992
* 308 0
+ 19994 10888
* 285 0
+ 19996 19631
= 1 19997
= 19997 1
spec 3 142 2513
+ 0 10888
+ 0 19631
= 20002 2
spec 53 142 2513
refl 20001
law 20005
subst 20003 10888 142 20004 20006
+ 1 19631
= 19997 20008
mul0 308
law 20010
refl 19995
law 20012
subst 20009 19994 0 20011 20013
subst 19999 20001 14137 20007 20014
subst 19999 14137 142 20000 20015
subst 19998 19995 142 20016 20013
mp 8495 2513 2513
intro 20018
intro 20019
mp 19667 19979 20020
intro 20021
dne 20022
subst 119 142 19995 20017 20023
subst 19993 0 17 19630 20024
subst 19991 51 127 19622 20025
mp 5154 19989 20026
intro 20027
intro 20028
intro 20029
gen 20030
gen 20031
gen 20032
gen 20033
mp 19513 19514 20034
imp 3289 2630
all 20036
all 20037
all 20038
imp 20039 6000
imp 20040 89
imp 20041 89
imp 278 20042
imp 20043 89
imp 20044 89
imp 262 20045
imp 20046 89
imp 20047 89
all 20048
imp 20049 89
imp 20050 89
all 20051
imp 20052 89
imp 20053 89
all 20054
imp 20055 89
imp 20056 89
all 20057
imp 20058 89
= 308 15080
= 142 15083
imp 20061 89
imp 20060 20062
imp 20063 89
imp 20064 89
imp 20059 20065
imp 20066 89
imp 20067 89
all 20068
imp 20069 89
imp 20070 89
all 20071
imp 14702 6520
all 20073
all 20074
all 20075
= 3487 14709
imp 20077 89
all 20078
imp 20079 89
+ 14714 318
= 142 20081
imp 20082 89
all 20083
imp 20084 89
imp 20085 89
imp 20080 20086
imp 20087 89
imp 20088 14738
imp 20089 89
imp 20090 89
imp 20076 20091
imp 20092 89
imp 20093 89
imp 278 20094
imp 20095 89
imp 20096 89
imp 262 20097
imp 20098 89
imp 20099 89
all 20100
imp 20101 89
imp 20102 89
all 20103
imp 20104 89
imp 20105 89
all 20106
imp 20107 89
imp 20108 89
all 20109
imp 20110 89
imp 3443 2734
all 20112
all 20113
all 20114
imp 20115 14850
imp 20116 89
imp 20117 89
imp 278 20118
imp 20119 89
imp 20120 89
imp 262 20121
imp 20122 89
imp 20123 89
all 20124
imp 20125 89
imp 20126 89
all 20127
imp 20128 89
imp 20129 89
all 20130
imp 20131 89
imp 20132 89
all 20133
imp 20134 89
= 285 15147
imp 20136 15152
imp 20137 89
imp 20138 89
imp 20135 20139
imp 20140 89
imp 20141 89
all 20142
imp 20143 89
imp 20144 89
all 20145
imp 20146 89
imp 20111 20147
imp 14881 2630
all 20149
all 20150
all 20151
= 964 14888
imp 20153 89
all 20154
imp 20155 89
+ 14893 285
= 142 20157
imp 20158 89
all 20159
imp 20160 89
imp 20161 89
imp 20156 20162
imp 20163 89
imp 20164 14917
imp 20165 89
imp 20166 89
imp 20152 20167
imp 20168 89
imp 20169 89
imp 278 20170
imp 20171 89
imp 20172 89
imp 262 20173
imp 20174 89
imp 20175 89
all 20176
imp 20177 89
imp 20178 89
all 20179
imp 20180 89
imp 20181 89
all 20182
imp 20183 89
imp 20184 89
all 20185
imp 20186 89
imp 3624 2866
all 20188
all 20189
all 20190
imp 20191 7101
imp 20192 89
imp 20193 89
imp 278 20194
imp 20195 89
imp 20196 89
imp 262 20197
imp 20198 89
imp 20199 89
all 20200
imp 20201 89
imp 20202 89
all 20203
imp 20204 89
imp 20205 89
all 20206
imp 20207 89
imp 20208 89
all 20209
imp 20210 89
+ 7467 3042
= 127 20212
imp 20213 15239
imp 20214 89
imp 20215 89
imp 20211 20216
imp 20217 89
imp 20218 89
all 20219
imp 20220 89
imp 20221 89
all 20222
imp 20223 89
imp 20187 20224
all 20225
imp 1025 2734
all 20227
all 20228
all 20229
imp 20230 1234
imp 20231 89
imp 20232 89
imp 278 20233
imp 20234 89
imp 20235 89
imp 262 20236
imp 20237 89
imp 20238 89
all 20239
imp 20240 89
imp 20241 89
all 20242
imp 20243 89
imp 20244 89
all 20245
imp 20246 89
imp 20247 89
all 20248
imp 20249 89
* 1261 1
+ 1278 20251
= 127 20252
* 1 1259
+ 5 20254
= 17 20255
imp 20256 89
imp 20253 20257
imp 20258 89
imp 20259 89
imp 16274 20260
imp 20261 89
imp 20262 89
all 20263
imp 20264 89
imp 20265 89
all 20266
imp 20267 89
imp 20250 20268
all 20269
all 20270
imp 1025 2802
all 20272
all 20273
all 20274
imp 20275 1234
imp 20276 89
imp 20277 89
imp 278 20278
imp 20279 89
imp 20280 89
imp 262 20281
imp 20282 89
imp 20283 89
all 20284
imp 20285 89
imp 20286 89
all 20287
imp 20288 89
imp 20289 89
all 20290
imp 20291 89
imp 20292 89
all 20293
imp 20294 89
+ 1637 1359
= 127 20296
* 1 1512
+ 5 20298
= 17 20299
imp 20300 89
imp 20297 20301
imp 20302 89
imp 20303 89
imp 16343 20304
imp 20305 89
imp 20306 89
all 20307
imp 20308 89
imp 20309 89
all 20310
imp 20311 89
imp 20295 20312
all 20313
all 20314
all 20315
spec 1381 318 2513
spec 20316 320 20317
spec 20271 142 20318
spec 20226 127 20319
spec 20148 17 20320
mp 19344 20321 2513
* 318 285
* 20323 127
+ 18935 20324
= 17 20325
+ 5306 5226
= 5 20327
imp 20328 89
imp 20326 20329
imp 20330 89
* 1662 142
+ 1031 20332
= 127 20333
* 292 308
+ 13589 20335
= 17 20336
imp 20337 89
imp 20334 20338
imp 20339 89
+ 2591 1450
= 280 20341
imp 20342 89
all 20343
imp 20344 89
imp 20345 2866
all 20346
all 20347
all 20348
+ 1450 1261
s 20350
* 20351 127
s 20352
= 964 20353
imp 20354 89
all 20355
imp 20356 89
* 1 20353
+ 20358 285
= 142 20359
imp 20360 89
all 20361
imp 20362 89
imp 20363 89
imp 20357 20364
imp 20365 89
* 20351 5
s 20367
= 981 20368
imp 20369 89
all 20370
imp 20371 89
* 1 20368
+ 20373 308
= 17 20374
imp 20375 89
all 20376
imp 20377 89
imp 20378 89
imp 20372 20379
imp 20380 89
imp 20381 89
imp 20366 20382
imp 20383 89
imp 20384 89
imp 20349 20385
imp 20386 89
imp 20387 89
imp 278 20388
imp 20389 89
imp 20390 89
imp 262 20391
imp 20392 89
imp 20393 89
all 20394
imp 20395 89
imp 20396 89
all 20397
imp 20398 89
imp 20399 89
all 20400
imp 20401 89
imp 20402 89
all 20403
imp 20404 89
= 308 20212
= 142 15237
imp 20407 89
imp 20406 20408
imp 20409 89
imp 20410 89
imp 20405 20411
imp 20412 89
imp 20413 89
all 20414
imp 20415 89
imp 20416 89
all 20417
+ 1448 1259
s 20419
= 280 20420
imp 20421 89
all 20422
imp 20423 89
imp 20424 2630
all 20425
all 20426
all 20427
+ 1259 921
s 20429
s 20430
* 20431 127
s 20432
= 1384 20433
imp 20434 89
all 20435
imp 20436 89
* 1 20433
+ 20438 320
= 142 20439
imp 20440 89
all 20441
imp 20442 89
imp 20443 89
imp 20437 20444
imp 20445 89
* 20431 5
s 20447
= 1397 20448
imp 20449 89
all 20450
imp 20451 89
* 1 20448
+ 20453 292
= 17 20454
imp 20455 89
all 20456
imp 20457 89
imp 20458 89
imp 20452 20459
imp 20460 89
imp 20461 89
imp 20446 20462
imp 20463 89
imp 20464 89
imp 20428 20465
imp 20466 89
imp 20467 89
imp 278 20468
imp 20469 89
imp 20470 89
imp 262 20471
imp 20472 89
imp 20473 89
all 20474
imp 20475 89
imp 20476 89
all 20477
imp 20478 89
imp 20479 89
all 20480
imp 20481 89
imp 20482 89
all 20483
imp 20484 89
+ 2593 1512
s 20486
= 280 20487
imp 20488 89
all 20489
imp 20490 89
imp 20491 2734
all 20492
all 20493
all 20494
s 1513
s 20496
* 20497 127
s 20498
= 3487 20499
imp 20500 89
all 20501
imp 20502 89
* 1 20499
+ 20504 318
= 142 20505
imp 20506 89
all 20507
imp 20508 89
imp 20509 89
imp 20503 20510
imp 20511 89
* 20497 5
s 20513
= 981 20514
imp 20515 89
all 20516
imp 20517 89
* 1 20514
+ 20519 308
= 17 20520
imp 20521 89
all 20522
imp 20523 89
imp 20524 89
imp 20518 20525
imp 20526 89
imp 20527 89
imp 20512 20528
imp 20529 89
imp 20530 89
imp 20495 20531
imp 20532 89
imp 20533 89
imp 278 20534
imp 20535 89
imp 20536 89
imp 262 20537
imp 20538 89
imp 20539 89
all 20540
imp 20541 89
imp 20542 89
all 20543
imp 20544 89
imp 20545 89
all 20546
imp 20547 89
imp 20548 89
all 20549
imp 20550 89
+ 2696 1448
= 280 20552
imp 20553 89
all 20554
imp 20555 89
imp 20556 2934
all 20557
all 20558
all 20559
* 20420 127
s 20561
= 964 20562
imp 20563 89
all 20564
imp 20565 89
* 1 20562
+ 20567 285
= 142 20568
imp 20569 89
all 20570
imp 20571 89
imp 20572 89
imp 20566 20573
imp 20574 89
* 20420 5
s 20576
= 981 20577
imp 20578 89
all 20579
imp 20580 89
* 1 20577
+ 20582 308
= 17 20583
imp 20584 89
all 20585
imp 20586 89
imp 20587 89
imp 20581 20588
imp 20589 89
imp 20590 89
imp 20575 20591
imp 20592 89
imp 20593 89
imp 20560 20594
imp 20595 89
imp 20596 89
imp 278 20597
imp 20598 89
imp 20599 89
imp 262 20600
imp 20601 89
imp 20602 89
all 20603
imp 20604 89
imp 20605 89
all 20606
imp 20607 89
imp 20608 89
all 20609
imp 20610 89
imp 20611 89
all 20612
imp 20613 89
= 285 20252
imp 20615 20257
imp 20616 89
imp 20617 89
imp 20614 20618
imp 20619 89
imp 20620 89
all 20621
imp 20622 89
imp 20623 89
all 20624
imp 20625 89
imp 20551 20626
s 20341
= 280 20628
imp 20629 89
all 20630
imp 20631 89
imp 20632 2866
all 20633
all 20634
all 20635
s 20351
* 20637 127
s 20638
= 964 20639
imp 20640 89
all 20641
imp 20642 89
* 1 20639
+ 20644 285
= 142 20645
imp 20646 89
all 20647
imp 20648 89
imp 20649 89
imp 20643 20650
imp 20651 89
* 20637 5
s 20653
= 981 20654
imp 20655 89
all 20656
imp 20657 89
* 1 20654
+ 20659 308
= 17 20660
imp 20661 89
all 20662
imp 20663 89
imp 20664 89
imp 20658 20665
imp 20666 89
imp 20667 89
imp 20652 20668
imp 20669 89
imp 20670 89
imp 20636 20671
imp 20672 89
imp 20673 89
imp 278 20674
imp 20675 89
imp 20676 89
imp 262 20677
imp 20678 89
imp 20679 89
all 20680
imp 20681 89
imp 20682 89
all 20683
imp 20684 89
imp 20685 89
all 20686
imp 20687 89
imp 20688 89
all 20689
imp 20690 89
+ 2765 2593
= 280 20692
imp 20693 89
all 20694
imp 20695 89
imp 20696 3309
all 20697
all 20698
all 20699
* 20487 127
s 20701
= 964 20702
imp 20703 89
all 20704
imp 20705 89
* 1 20702
+ 20707 285
= 142 20708
imp 20709 89
all 20710
imp 20711 89
imp 20712 89
imp 20706 20713
imp 20714 89
* 20487 5
s 20716
= 981 20717
imp 20718 89
all 20719
imp 20720 89
* 1 20717
+ 20722 308
= 17 20723
imp 20724 89
all 20725
imp 20726 89
imp 20727 89
imp 20721 20728
imp 20729 89
imp 20730 89
imp 20715 20731
imp 20732 89
imp 20733 89
imp 20700 20734
imp 20735 89
imp 20736 89
imp 278 20737
imp 20738 89
imp 20739 89
imp 262 20740
imp 20741 89
imp 20742 89
all 20743
imp 20744 89
imp 20745 89
all 20746
imp 20747 89
imp 20748 89
all 20749
imp 20750 89
imp 20751 89
all 20752
imp 20753 89
* 1259 1
+ 1637 20755
= 127 20756
imp 20757 20301
imp 20758 89
imp 20759 89
imp 20754 20760
imp 20761 89
imp 20762 89
all 20763
imp 20764 89
imp 20765 89
all 20766
imp 20767 89
imp 20691 20768
all 20769
imp 1025 2934
all 20771
all 20772
all 20773
imp 20774 1234
imp 20775 89
imp 20776 89
imp 278 20777
imp 20778 89
imp 20779 89
imp 262 20780
imp 20781 89
imp 20782 89
all 20783
imp 20784 89
imp 20785 89
all 20786
imp 20787 89
imp 20788 89
all 20789
imp 20790 89
imp 20791 89
all 20792
imp 20793 89
imp 18771 1337
imp 20795 89
imp 20796 89
imp 278 20797
imp 20798 89
imp 20799 89
imp 262 20800
imp 20801 89
imp 20802 89
all 20803
imp 20804 89
imp 20805 89
all 20806
imp 20807 89
imp 20808 89
all 20809
imp 20810 89
imp 20811 89
all 20812
imp 20813 89
* 1512 1
+ 6230 20815
= 127 20816
* 1 1450
+ 5 20818
= 17 20819
imp 20820 89
imp 20817 20821
imp 20822 89
imp 20823 89
imp 20814 20824
imp 20825 89
imp 20826 89
all 20827
imp 20828 89
imp 20829 89
all 20830
imp 20831 89
imp 20794 20832
all 20833
all 20834
+ 318 285
imp 1025 3002
all 20837
all 20838
all 20839
imp 20840 1234
imp 20841 89
imp 20842 89
imp 278 20843
imp 20844 89
imp 20845 89
imp 262 20846
imp 20847 89
imp 20848 89
all 20849
imp 20850 89
imp 20851 89
all 20852
imp 20853 89
imp 20854 89
all 20855
imp 20856 89
imp 20857 89
all 20858
imp 20859 89
+ 3626 1262
s 20861
+ 20862 1
= 20863 327
imp 20864 89
all 20865
imp 20866 89
+ 332 20861
= 292 20868
imp 20869 89
all 20870
imp 20871 89
imp 20872 89
imp 20867 20873
imp 20874 89
imp 20875 3659
imp 20876 89
imp 317 20877
imp 301 20878
imp 1258 20879
all 20880
all 20881
all 20882
imp 20883 1337
imp 20884 89
imp 20885 89
imp 278 20886
imp 20887 89
imp 20888 89
imp 262 20889
imp 20890 89
imp 20891 89
all 20892
imp 20893 89
imp 20894 89
all 20895
imp 20896 89
imp 20897 89
all 20898
imp 20899 89
imp 20900 89
all 20901
imp 20902 89
+ 1467 1359
= 127 20904
* 1 1448
+ 5 20906
= 17 20907
imp 20908 89
imp 20905 20909
imp 20910 89
imp 20911 89
imp 20903 20912
imp 20913 89
imp 20914 89
all 20915
imp 20916 89
imp 20917 89
all 20918
imp 20919 89
imp 20860 20920
all 20921
all 20922
all 20923
spec 1381 921 2513
spec 20924 914 20925
spec 20835 20836 20926
spec 20770 127 20927
spec 20627 17 20928
imp 5830 2734
all 20930
all 20931
all 20932
imp 20933 6419
imp 20934 89
imp 20935 89
imp 278 20936
imp 20937 89
imp 20938 89
imp 262 20939
imp 20940 89
imp 20941 89
all 20942
imp 20943 89
imp 20944 89
all 20945
imp 20946 89
imp 20947 89
all 20948
imp 20949 89
imp 20950 89
all 20951
imp 20952 89
+ 318 963
s 20836
+ 914 965
= 20956 1
+ 285 318
+ 51 20958
+ 914 292
s 20960
= 1 20961
= 20961 1
+ 20958 51
+ 292 914
+ 20965 51
= 20966 1
+ 51 318
+ 285 20968
+ 292 263
+ 51 6021
= 20970 20971
spec 13925 51 13926
spec 20972 318 20973
+ 318 51
+ 285 20975
+ 914 51
+ 292 20977
= 20978 6021
+ 1 914
= 3061 20980
spec 15 318 2513
spec 20981 51 20982
refl 20976
law 20984
subst 20979 20975 20968 20983 20985
+ 20965 1
+ 292 3061
= 20987 20988
+ 320 5
+ 20990 1
= 20991 13921
all 20992
spec 23 285 2513
spec 20993 318 20994
spec 20989 51 20995
subst 20967 20976 20969 20986 20996
subst 20967 20969 20959 20974 20997
s 20958
= 1 20966
+ 20958 0
s 21001
+ 20965 0
s 21003
= 21004 208
add0 20958
law 21006
refl 21002
law 21008
subst 21005 21001 20958 21007 21009
addS 20958 0
law 21011
subst 20967 21002 20999 21010 21012
refl 20964
law 21014
subst 21000 20964 20999 21013 21015
= 20961 208
spec 20981 285 20982
refl 20955
law 21019
subst 21017 20836 20958 21018 21020
subst 20963 20999 20964 21016 21021
subst 20963 20964 20959 20998 21022
subst 20962 20955 20959 21023 21020
+ 51 285
+ 318 21025
+ 51 292
+ 914 21027
= 21028 1
+ 51 20836
+ 51 20960
= 21031 263
refl 21030
law 21033
subst 21032 20836 20958 21018 21034
+ 914 263
+ 51 3061
= 21036 21037
+ 921 8
+ 921 1
+ 5 21040
= 21039 21041
all 21042
spec 34 318 2513
spec 21043 51 21044
spec 21038 285 21045
subst 21029 21030 20959 21035 21046
= 20956 3061
= 965 1
spec 13869 51 13870
= 1 8515
= 8515 1
s 19974
+ 292 0
s 21054
= 21055 208
refl 21053
law 21057
subst 21056 19974 285 19976 21058
addS 285 0
law 21060
subst 21052 21053 963 21059 21061
refl 2418
law 21063
subst 21051 2418 963 21062 21064
subst 21049 2418 21025 21050 21065
refl 20954
law 21067
subst 21048 963 21025 21066 21068
subst 20957 21026 20959 21047 21069
subst 20957 20959 20955 21024 21070
subst 20953 20954 20955 21071 2513
mp 20485 20929 21072
* 921 320
* 21074 308
+ 20323 21075
= 142 21076
* 318 308
* 320 285
+ 21078 21079
= 127 21080
imp 21081 89
imp 21077 21082
imp 21083 89
* 17884 285
+ 1662 21085
= 308 21086
* 914 285
* 318 292
+ 21088 21089
= 142 21090
imp 21091 89
imp 21087 21092
imp 21093 89
* 1615 292
+ 21074 21095
= 1 21096
subst 12072 308 20212 2513 16420
+ 20254 1262
= 21099 21096
* 914 127
* 17884 17
+ 21101 21102
= 5 21103
+ 18256 5471
= 1 21105
imp 21106 89
imp 21104 21107
imp 20191 3701
imp 21109 89
imp 21110 89
imp 278 21111
imp 21112 89
imp 21113 89
imp 262 21114
imp 21115 89
imp 21116 89
all 21117
imp 21118 89
imp 21119 89
all 21120
imp 21121 89
imp 21122 89
all 21123
imp 21124 89
imp 21125 89
all 21126
imp 21127 89
imp 15021 2934
all 21129
all 21130
all 21131
= 1384 15042
imp 21133 89
all 21134
imp 21135 89
+ 15047 320
= 17 21137
imp 21138 89
all 21139
imp 21140 89
imp 21141 89
imp 21136 21142
imp 21143 89
imp 21144 89
imp 19798 21145
imp 21146 89
imp 21147 89
imp 21132 21148
imp 21149 89
imp 21150 89
imp 278 21151
imp 21152 89
imp 21153 89
imp 262 21154
imp 21155 89
imp 21156 89
all 21157
imp 21158 89
imp 21159 89
all 21160
imp 21161 89
imp 21162 89
all 21163
imp 21164 89
imp 21165 89
all 21166
imp 21167 89
= 1397 20562
imp 21169 89
all 21170
imp 21171 89
+ 20567 292
= 142 21173
imp 21174 89
all 21175
imp 21176 89
imp 21177 89
imp 21172 21178
imp 21179 89
imp 21180 20591
imp 21181 89
imp 21182 89
imp 20560 21183
imp 21184 89
imp 21185 89
imp 278 21186
imp 21187 89
imp 21188 89
imp 262 21189
imp 21190 89
imp 21191 89
all 21192
imp 21193 89
imp 21194 89
all 21195
imp 21196 89
imp 21197 89
all 21198
imp 21199 89
imp 21200 89
all 21201
imp 21202 89
* 921 142
* 1615 127
+ 21204 21205
= 17 21206
* 914 142
+ 18368 21208
= 1 21209
imp 21210 89
imp 21207 21211
imp 21212 89
imp 21203 21213
imp 21168 21214
imp 15575 3309
all 21216
all 21217
all 21218
= 6951 15581
imp 21220 89
all 21221
imp 21222 89
+ 15586 914
= 142 21224
imp 21225 89
all 21226
imp 21227 89
imp 21228 89
imp 21223 21229
imp 21230 89
= 3487 15596
imp 21232 89
all 21233
imp 21234 89
+ 15601 318
= 17 21236
imp 21237 89
all 21238
imp 21239 89
imp 21240 89
imp 21235 21241
imp 21242 89
imp 21243 89
imp 21231 21244
imp 21245 89
imp 21246 89
imp 21219 21247
imp 21248 89
imp 21249 89
imp 278 21250
imp 21251 89
imp 21252 89
imp 262 21253
imp 21254 89
imp 21255 89
all 21256
imp 21257 89
imp 21258 89
all 21259
imp 21260 89
imp 21261 89
all 21262
imp 21263 89
imp 21264 89
all 21265
imp 21266 89
* 919 308
* 18199 142
+ 21268 21269
= 5 21270
+ 18446 4812
= 1 21272
imp 21273 89
imp 21271 21274
imp 21275 89
imp 20754 21276
imp 21267 21277
all 21278
imp 3083 3482
all 21280
all 21281
all 21282
= 4969 3092
imp 21284 89
all 21285
imp 21286 89
+ 3097 921
= 142 21288
imp 21289 89
all 21290
imp 21291 89
imp 21292 89
imp 21287 21293
imp 21294 89
imp 21295 16226
imp 21296 89
imp 21297 89
imp 21283 21298
imp 21299 89
imp 21300 89
imp 278 21301
imp 21302 89
imp 21303 89
imp 262 21304
imp 21305 89
imp 21306 89
all 21307
imp 21308 89
imp 21309 89
all 21310
imp 21311 89
imp 21312 89
all 21313
imp 21314 89
imp 21315 89
all 21316
imp 21317 89
+ 2896 2591
= 280 21319
imp 21320 89
all 21321
imp 21322 89
imp 21323 3482
all 21324
all 21325
all 21326
* 20628 127
s 21328
= 964 21329
imp 21330 89
all 21331
imp 21332 89
* 1 21329
+ 21334 285
= 142 21335
imp 21336 89
all 21337
imp 21338 89
imp 21339 89
imp 21333 21340
imp 21341 89
* 20628 5
s 21343
= 981 21344
imp 21345 89
all 21346
imp 21347 89
* 1 21344
+ 21349 308
= 17 21350
imp 21351 89
all 21352
imp 21353 89
imp 21354 89
imp 21348 21355
imp 21356 89
imp 21357 89
imp 21342 21358
imp 21359 89
imp 21360 89
imp 21327 21361
imp 21362 89
imp 21363 89
imp 278 21364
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
imp 21375 89
all 21376
imp 21377 89
imp 21378 89
all 21379
imp 21380 89
* 1261 285
* 17875 17
+ 21382 21383
= 5 21384
* 1261 17
+ 21386 5890
= 1 21387
imp 21388 89
imp 21385 21389
imp 21390 89
imp 21381 21391
imp 21318 21392
all 21393
all 21394
imp 3210 3663
all 21396
all 21397
all 21398
= 1384 3219
imp 21400 89
all 21401
imp 21402 89
+ 3224 320
= 142 21404
imp 21405 89
all 21406
imp 21407 89
imp 21408 89
imp 21403 21409
imp 21410 89
= 1397 3234
imp 21412 89
all 21413
imp 21414 89
+ 3239 292
= 17 21416
imp 21417 89
all 21418
imp 21419 89
imp 21420 89
imp 21415 21421
imp 21422 89
imp 21423 89
imp 21411 21424
imp 21425 89
imp 21426 89
imp 21399 21427
imp 21428 89
imp 21429 89
imp 278 21430
imp 21431 89
imp 21432 89
imp 262 21433
imp 21434 89
imp 21435 89
all 21436
imp 21437 89
imp 21438 89
all 21439
imp 21440 89
imp 21441 89
all 21442
imp 21443 89
imp 21444 89
all 21445
imp 21446 89
+ 2965 2696
= 280 21448
imp 21449 89
all 21450
imp 21451 89
imp 21452 3663
all 21453
all 21454
all 21455
s 20552
* 21457 127
s 21458
= 964 21459
imp 21460 89
all 21461
imp 21462 89
* 1 21459
+ 21464 285
= 142 21465
imp 21466 89
all 21467
imp 21468 89
imp 21469 89
imp 21463 21470
imp 21471 89
* 21457 5
s 21473
= 981 21474
imp 21475 89
all 21476
imp 21477 89
* 1 21474
+ 21479 308
= 17 21480
imp 21481 89
all 21482
imp 21483 89
imp 21484 89
imp 21478 21485
imp 21486 89
imp 21487 89
imp 21472 21488
imp 21489 89
imp 21490 89
imp 21456 21491
imp 21492 89
imp 21493 89
imp 278 21494
imp 21495 89
imp 21496 89
imp 262 21497
imp 21498 89
imp 21499 89
all 21500
imp 21501 89
imp 21502 89
all 21503
imp 21504 89
imp 21505 89
all 21506
imp 21507 89
imp 21508 89
all 21509
imp 21510 89
* 1259 127
* 18077 17
+ 21512 21513
= 5 21514
* 1259 17
+ 21516 5074
= 1 21517
imp 21518 89
imp 21515 21519
imp 21520 89
imp 21511 21521
imp 21447 21522
all 21523
all 21524
all 21525
spec 21526 127 2513
spec 21395 17 21527
spec 21279 5 21528
spec 21215 1 21529
mp 21128 21530 2513
mp 20405 21531 2513
mp 21104 2513 2513
intro 21533
intro 21534
mp 21108 21532 21535
intro 21536
dne 21537
subst 1942 5 21103 21538 8440
* 21206 1259
+ 21540 20251
= 21541 21096
mp 21106 2513 2513
intro 21543
intro 21544
mp 21108 21532 21545
intro 21546
dne 21547
subst 6045 1 21105 21548 6047
* 1261 21209
+ 21540 21550
+ 3037 21095
= 21551 21552
* 127 1261
+ 21554 4935
= 1 320
refl 292
law 21557
subst 21556 292 21555 2513 21558
* 142 1259
+ 21560 5074
* 921 21561
* 1615 1
+ 21562 21563
= 21551 21564
+ 127 7450
= 1 292
refl 285
law 21568
subst 21567 285 21566 2513 21569
= 21551 1
* 919 1261
* 318 21572
* 17 21573
* 914 919
* 17 21575
* 318 919
* 127 21577
* 914 1261
* 127 21579
+ 21578 21580
+ 21576 21581
+ 21574 21582
* 914 21555
* 17884 21566
+ 21584 21585
* 127 1259
+ 142 21587
* 1615 21588
+ 21562 21589
= 1 21590
= 21590 1
+ 21576 21580
+ 21574 21578
+ 21593 21594
* 921 1261
* 127 21596
* 921 1259
* 142 21598
+ 21597 21599
* 1261 1259
* 914 21601
* 127 21602
* 142 21579
+ 21603 21604
+ 21600 21605
= 21606 1
+ 21574 21581
+ 21576 21608
+ 21603 1
+ 21597 21610
+ 21597 1
+ 21603 21612
= 21611 21613
* 919 1259
* 142 21615
+ 21616 8
+ 21616 1
+ 5 21618
= 21617 21619
all 21620
spec 34 21576 2513
spec 21621 21574 21622
spec 21614 21581 21623
+ 21580 21594
+ 21576 21625
+ 21599 21605
+ 21597 21627
= 21628 21612
= 21627 1
+ 21580 21578
+ 21574 21631
+ 21599 21604
+ 21603 21633
= 21634 21610
+ 21599 1
+ 1 21599
= 21636 21637
spec 15 21580 2513
spec 21638 21578 21639
refl 21632
law 21641
subst 21635 21631 21581 21640 21642
+ 21599 21610
+ 21603 21636
= 21644 21645
* 919 1512
* 308 21647
+ 21648 8
+ 21648 1
+ 5 21650
= 21649 21651
all 21652
spec 34 21580 2513
spec 21653 21574 21654
spec 21646 21578 21655
subst 21630 21632 21608 21643 21656
refl 21626
law 21658
subst 21629 21625 21608 21657 21659
+ 21600 1
+ 21597 21636
= 21661 21662
+ 21616 5
+ 21664 1
= 21665 21617
all 21666
spec 23 21576 2513
spec 21667 21580 21668
spec 21663 21594 21669
subst 21607 21626 21609 21660 21670
subst 21607 21609 21583 21624 21671
+ 21593 21585
+ 21600 21589
= 21674 21661
= 21589 1
+ 7450 127
* 21577 21677
+ 21587 142
* 21579 21679
= 21680 1
* 21577 7450
* 21577 127
+ 21682 21683
* 21579 21587
* 21579 142
+ 21685 21686
= 21687 1
+ 21574 21683
+ 21603 21686
= 21690 21610
= 21686 1
* 127 919
* 318 21693
* 142 1261
* 914 21695
= 21696 1
* 13750 919
* 142 914
* 21699 1
* 142 2842
= 21700 21701
spec 9089 318 9090
spec 21702 919 21703
* 5471 919
* 21208 1261
= 21706 15236
= 2842 7820
spec 66 318 2513
spec 21708 127 21709
refl 21705
law 21711
subst 21707 5471 13750 21710 21712
= 1 21706
* 21208 1
* 914 1718
= 21715 21716
* 922 1
* 921 59
= 21718 21719
all 21720
spec 86 318 2513
spec 21721 127 21722
spec 21717 919 21723
subst 21714 21705 21694 21724 21712
subst 21697 21705 21698 21713 21725
subst 21697 21698 21578 21704 21726
* 919 127
* 318 21728
* 1261 142
* 914 21730
= 21731 2842
= 20251 15236
spec 66 919 2513
spec 21733 127 21734
refl 21729
law 21736
subst 21732 21728 21693 21735 21737
* 21579 1
* 914 20251
= 21739 21740
spec 21721 919 21722
spec 21741 127 21742
subst 21692 21729 21694 21738 21743
subst 21692 21694 21578 21727 21744
refl 21689
law 21746
subst 21691 21683 21578 21745 21747
+ 1 21686
= 21687 21749
= 21685 1
* 17 21572
* 318 21752
* 127 21601
* 914 21754
= 21755 1
* 319 21572
* 127 914
* 21758 1
* 127 2842
= 21759 21760
spec 8819 318 8820
spec 21761 21572 21762
* 5476 21572
* 21101 21601
* 1 21601
= 21765 21766
spec 21708 17 21709
refl 21764
law 21769
subst 21767 5476 319 21768 21770
= 1 21765
* 21101 1
* 914 416
= 21773 21774
spec 21721 17 21722
spec 21775 21572 21776
subst 21772 21764 21753 21777 21770
subst 21756 21764 21757 21771 21778
subst 21756 21757 21574 21763 21779
* 919 7450
* 318 21781
* 1261 21587
* 914 21783
= 21784 2842
= 21783 1
* 920 1261
* 21554 1
* 127 20251
= 21788 21789
spec 8819 919 8820
spec 21790 1261 21791
* 4935 1261
* 5074 1259
= 21794 20254
spec 21733 17 21734
refl 21793
law 21797
subst 21795 4935 920 21796 21798
= 1 21794
* 5074 1
* 1261 416
= 21801 21802
* 1621 1
* 1259 59
= 21804 21805
all 21806
spec 86 919 2513
spec 21807 17 21808
spec 21803 1261 21809
subst 21800 21793 21781 21810 21798
subst 21786 21793 21787 21799 21811
subst 21786 21787 21752 21792 21812
refl 21782
law 21814
subst 21785 21781 21752 21813 21815
spec 21741 7450 21742
subst 21751 21782 21753 21816 21817
subst 21751 21753 21574 21780 21818
refl 21684
law 21820
subst 21750 21682 21574 21819 21821
subst 21688 21689 21594 21748 21822
+ 21587 1
* 21579 21824
+ 21685 21739
= 21825 21826
* 21598 8
* 21598 5
* 21598 1
+ 21829 21830
= 21828 21831
all 21832
spec 74 21577 2513
spec 21833 7450 21834
spec 21827 127 21835
subst 21681 21684 21594 21823 21836
* 21577 21566
* 21579 21588
= 21839 21739
spec 13275 7450 13276
refl 21838
law 21842
subst 21840 21566 21677 21841 21843
* 1 21588
= 21589 21845
spec 21733 318 21734
refl 21585
law 21848
subst 21846 17884 21577 21847 21849
subst 21676 21838 21678 21844 21850
subst 21676 21678 21594 21837 21851
refl 21673
law 21853
subst 21675 21585 21594 21852 21854
+ 1 21589
= 21590 21856
= 21562 1
+ 920 21554
* 914 21859
+ 21554 21560
* 921 21861
= 21862 1
* 914 920
* 914 21554
+ 21864 21865
* 921 21554
* 921 21560
+ 21867 21868
= 21869 1
+ 21576 21865
+ 21597 21868
= 21872 21612
= 21868 1
* 21758 1261
* 142 921
* 21876 1
* 142 3037
= 21877 21878
spec 9089 914 9090
spec 21879 1261 21880
* 21101 1261
* 21204 1259
= 21883 20254
= 3037 15082
spec 66 914 2513
spec 21885 127 21886
refl 21882
law 21888
subst 21884 21101 21758 21887 21889
= 1 21883
* 21204 1
* 921 1718
= 21892 21893
* 7451 1
* 919 59
= 21895 21896
all 21897
spec 86 914 2513
spec 21898 127 21899
spec 21894 1261 21900
subst 21891 21882 21865 21901 21889
subst 21874 21882 21875 21890 21902
subst 21874 21875 21580 21881 21903
refl 21871
law 21905
subst 21873 21865 21580 21904 21906
+ 1 21868
= 21869 21908
= 21867 1
* 7991 919
* 15889 1
* 127 3037
= 21912 21913
spec 8819 914 8820
spec 21914 919 21915
* 18256 919
* 18368 1261
= 21918 15236
spec 21885 17 21886
refl 21917
law 21921
subst 21919 18256 7991 21920 21922
= 1 21918
* 18368 1
* 921 416
= 21925 21926
spec 21898 17 21899
spec 21927 919 21928
subst 21924 21917 21864 21929 21922
subst 21910 21917 21911 21923 21930
subst 21910 21911 21576 21916 21931
refl 21866
law 21933
subst 21909 21864 21576 21932 21934
subst 21870 21871 21593 21907 21935
+ 21554 1
* 921 21937
+ 21867 3037
= 21938 21939
* 919 8
+ 7451 3042
= 21941 21942
all 21943
spec 74 914 2513
spec 21944 920 21945
spec 21940 21554 21946
subst 21863 21866 21593 21936 21947
= 21562 3037
= 21561 1
+ 21554 920
+ 21560 1
+ 1 21560
= 21952 21953
spec 15 21554 2513
spec 21954 920 21955
= 21561 21952
refl 21555
law 21958
subst 21957 4935 920 21796 21959
subst 21950 21951 21859 21956 21960
refl 21584
law 21962
subst 21949 21555 21859 21961 21963
subst 21858 21860 21593 21948 21964
refl 21586
law 21966
subst 21857 21584 21593 21965 21967
subst 21592 21673 21595 21855 21968
subst 21592 21595 21583 21672 21969
subst 21591 21586 21583 21970 21967
+ 21574 21580
+ 21576 21578
+ 21972 21973
+ 21603 21599
+ 21597 21604
+ 21975 21976
= 21977 1
+ 21580 21973
+ 21574 21979
+ 21599 21976
+ 21603 21981
= 21982 21610
= 21981 1
+ 21576 21631
+ 21597 21633
= 21986 21612
refl 21985
law 21988
subst 21987 21631 21581 21640 21989
+ 21599 21612
= 21991 21662
spec 21653 21576 21654
spec 21992 21578 21993
subst 21984 21985 21582 21990 21994
refl 21980
law 21996
subst 21983 21979 21582 21995 21997
+ 21975 1
= 21999 21645
* 1259 1512
* 921 22001
* 142 22002
+ 22003 5
+ 22004 1
+ 22003 8
= 22005 22006
all 22007
spec 23 21574 2513
spec 22008 21580 22009
spec 22000 21973 22010
subst 21978 21980 21583 21998 22011
* 919 21105
+ 21972 22013
+ 21975 21550
= 22015 21999
= 21550 1
+ 7991 13750
* 919 22018
+ 15889 21699
* 1261 22020
= 22021 1
* 919 7991
* 919 13750
+ 22023 22024
* 1261 15889
* 1261 21699
+ 22026 22027
= 22028 1
+ 21576 22024
+ 21597 22027
= 22031 21612
= 22027 1
* 127 17884
* 142 1615
= 22035 1718
refl 22034
law 22037
subst 22036 17884 21577 21847 22038
* 21693 318
* 21695 1
* 142 20251
= 22041 22042
spec 9089 919 9090
spec 22043 318 22044
* 21728 318
* 21730 914
= 22047 7820
refl 22046
law 22049
subst 22048 21728 21693 21735 22050
= 1 22047
* 21730 1
* 1261 1718
= 22053 22054
spec 21807 127 21808
spec 22055 318 22056
subst 22052 22046 22024 22057 22050
subst 22033 22046 22040 22051 22058
subst 22033 22040 22034 22045 22059
subst 22033 22034 21578 22039 22060
refl 22030
law 22062
subst 22032 22024 21578 22061 22063
+ 1 22027
= 22028 22065
= 22026 1
* 919 914
* 17 22068
* 1261 921
* 127 22070
= 22071 416
spec 21733 914 21734
refl 22069
law 22074
subst 22072 22068 21575 22073 22075
* 920 914
spec 21790 914 21791
* 4935 914
* 5074 921
= 22080 15082
refl 22079
law 22082
subst 22081 4935 920 21796 22083
= 1 22080
spec 21803 914 21809
subst 22085 22079 22023 22086 22083
subst 22067 22079 22077 22084 22087
subst 22067 22077 22069 22078 22088
subst 22067 22069 21576 22076 22089
refl 22025
law 22091
subst 22066 22023 21576 22090 22092
subst 22029 22030 21973 22064 22093
+ 15889 1
* 1261 22095
+ 22026 20251
= 22096 22097
* 1259 8
+ 1621 20755
= 22099 22100
all 22101
spec 74 919 2513
spec 22102 7991 22103
spec 22098 13750 22104
subst 22022 22025 21973 22094 22105
= 21550 20251
= 21209 1
+ 7991 5471
+ 15889 21208
= 22110 22095
refl 22109
law 22112
subst 22111 5471 13750 21710 22113
+ 1 21208
= 21209 22115
refl 21105
law 22117
subst 22116 18256 7991 21920 22118
subst 22108 22109 22018 22114 22119
refl 22013
law 22121
subst 22107 21105 22018 22120 22122
subst 22017 22019 21973 22106 22123
refl 22014
law 22125
subst 22016 22013 21973 22124 22126
+ 1 21550
= 21551 22128
* 21103 1261
= 21540 1
* 17 21577
+ 22132 21758
* 22133 1261
+ 21580 21876
* 22135 1259
= 22136 1
* 22132 1261
+ 22138 21875
* 21580 1259
* 21876 1259
+ 22140 22141
= 22142 1
+ 21574 21875
+ 21603 22141
= 22145 21610
refl 22144
law 22147
subst 22146 21875 21580 21881 22148
+ 1 22141
= 22142 22150
= 22140 1
* 21577 1261
* 17 22153
* 21579 1259
* 127 22155
= 22156 416
spec 21741 1261 21742
refl 22154
law 22159
subst 22157 22153 21573 22158 22160
* 21580 1
* 127 21739
= 22162 22163
spec 8819 21577 8820
spec 22164 1261 22165
subst 22152 22154 21574 22161 22166
refl 22139
law 22168
subst 22151 22138 21574 22167 22169
subst 22143 22144 21972 22149 22170
* 22135 1
+ 22162 21877
= 22172 22173
+ 21599 5
* 22175 1
* 21599 1
+ 22177 59
= 22176 22178
all 22179
spec 80 22132 2513
spec 22180 21758 22181
spec 22174 1261 22182
subst 22137 22139 21972 22171 22183
= 21540 20254
= 21206 1
+ 21758 22132
+ 21876 1
+ 1 21876
= 22188 22189
spec 15 21758 2513
spec 22190 22132 22191
+ 21758 21102
+ 21876 21205
= 22194 22188
= 21205 1
* 21577 17
* 21579 127
= 22198 1
* 318 920
= 21865 1
* 319 919
spec 21761 919 21762
* 5476 919
= 21882 15236
refl 22204
law 22206
subst 22205 5476 319 21768 22207
= 1 21882
spec 21775 919 21776
subst 22209 22204 22200 22210 22207
subst 22201 22204 22202 22208 22211
subst 22201 22202 22132 22203 22212
* 318 4935
* 914 5074
= 22215 2842
refl 22214
law 22217
subst 22216 4935 920 21796 22218
spec 21741 17 21742
subst 22199 22214 22200 22219 22220
subst 22199 22200 22132 22213 22221
= 21205 2375
refl 21102
law 22224
subst 22223 17884 21577 21847 22225
subst 22196 22197 22132 22222 22226
refl 22193
law 22228
subst 22195 21102 22132 22227 22229
+ 1 21205
= 21206 22231
refl 21103
law 22233
subst 22232 21101 21758 21887 22234
subst 22186 22193 22187 22230 22235
subst 22186 22187 22133 22192 22236
refl 22130
law 22238
subst 22185 21103 22133 22237 22239
subst 22131 22134 21972 22184 22240
+ 22130 22013
refl 22242
law 22243
subst 22129 22130 21972 22241 22244
subst 21571 22014 21974 22127 22245
subst 21571 21974 21583 22012 22246
subst 21571 21583 21586 21971 22247
subst 21565 21566 285 21570 22248
subst 21553 21555 292 21559 22249
subst 21542 21105 1 21549 22250
subst 21100 21103 5 21539 22251
subst 21097 20212 308 21098 22252
mp 21087 2513 22253
* 921 292
* 914 320
+ 22255 22256
= 1 22257
subst 6152 142 15237 2513 6610
+ 1 1278
= 22260 22257
+ 21206 20254
= 22262 22257
* 21209 1259
+ 21206 22264
+ 22255 2842
= 22265 22266
* 914 21561
+ 3037 22268
= 22265 22269
= 22265 1
* 17 21579
* 318 1261
* 127 22273
+ 22274 21758
+ 22272 22275
+ 22132 22276
* 914 21566
* 318 21555
+ 22278 22279
* 921 21588
+ 22281 22268
= 1 22282
= 22282 1
+ 22272 21758
+ 22132 22274
+ 22285 22286
* 127 21598
+ 22288 21876
* 914 1259
* 142 22290
+ 21580 22291
+ 22289 22292
= 22293 1
+ 22132 22275
+ 22272 22295
+ 21580 1
+ 22288 22297
+ 22288 1
+ 21580 22299
= 22298 22300
* 142 21647
+ 22302 8
+ 22302 1
+ 5 22304
= 22303 22305
all 22306
spec 34 22272 2513
spec 22307 22132 22308
spec 22301 22275 22309
+ 21758 22286
+ 22272 22311
+ 21876 22292
+ 22288 22313
= 22314 22299
= 22313 1
+ 21758 22274
+ 22132 22317
+ 21876 22291
+ 21580 22319
= 22320 22297
spec 22190 22274 22191
refl 22318
law 22323
subst 22321 22317 22275 22322 22324
+ 21876 22297
+ 21580 22188
= 22326 22327
* 308 919
+ 22329 8
+ 22329 1
+ 5 22331
= 22330 22332
all 22333
spec 34 21758 2513
spec 22334 22132 22335
spec 22328 22274 22336
subst 22316 22318 22295 22325 22337
refl 22312
law 22339
subst 22315 22311 22295 22338 22340
+ 22289 1
+ 22288 22188
= 22342 22343
+ 22302 5
+ 22345 1
= 22346 22303
all 22347
spec 23 22272 2513
spec 22348 21758 22349
spec 22344 22286 22350
subst 22294 22312 22296 22341 22351
subst 22294 22296 22277 22310 22352
+ 22285 22279
+ 22289 22268
= 22355 22342
= 22268 1
* 318 21859
* 914 21861
= 22359 1
* 318 21554
+ 22200 22361
* 914 21560
+ 21865 22363
= 22364 1
+ 22132 22361
+ 21580 22363
= 22367 22297
= 22363 1
* 13750 1261
spec 21702 1261 21703
* 5471 1261
* 21208 1259
= 22373 20254
refl 22372
law 22375
subst 22374 5471 13750 21710 22376
= 1 22373
spec 21717 1261 21723
subst 22378 22372 22361 22379 22376
subst 22369 22372 22370 22377 22380
subst 22369 22370 22274 22371 22381
refl 22366
law 22383
subst 22368 22361 22274 22382 22384
+ 1 22363
= 22364 22386
refl 22362
law 22388
subst 22387 22200 22132 22213 22389
subst 22365 22366 22286 22385 22390
* 914 21937
+ 21865 2842
= 22392 22393
* 921 8
+ 922 3037
= 22395 22396
all 22397
spec 74 318 2513
spec 22398 920 22399
spec 22394 21554 22400
subst 22360 22362 22286 22391 22401
= 22268 2842
refl 22279
law 22404
subst 22403 21555 21859 21961 22405
subst 22357 22358 22286 22402 22406
refl 22354
law 22408
subst 22356 22279 22286 22407 22409
+ 1 22268
= 22282 22411
= 22281 1
* 914 21677
* 921 21679
= 22415 1
* 914 7450
+ 22417 21101
* 921 21587
+ 22419 21204
= 22420 1
+ 22272 21101
+ 22288 21204
= 22423 22299
refl 22422
law 22425
subst 22424 21101 21758 21887 22426
+ 1 21204
= 22420 22428
= 22419 1
* 7991 1261
spec 21914 1261 21915
* 18256 1261
* 18368 1259
= 22434 20254
refl 22433
law 22436
subst 22435 18256 7991 21920 22437
= 1 22434
spec 21927 1261 21928
subst 22439 22433 22417 22440 22437
subst 22430 22433 22431 22438 22441
subst 22430 22431 22272 22432 22442
refl 22418
law 22444
subst 22429 22417 22272 22443 22445
subst 22421 22422 22285 22427 22446
* 921 21824
+ 22419 3037
= 22448 22449
spec 21944 7450 21945
spec 22450 127 22451
subst 22416 22418 22285 22447 22452
= 22281 3037
refl 22278
law 22455
subst 22454 21566 21677 21841 22456
subst 22413 22414 22285 22453 22457
refl 22280
law 22459
subst 22412 22278 22285 22458 22460
subst 22284 22354 22287 22410 22461
subst 22284 22287 22277 22353 22462
subst 22283 22280 22277 22463 22460
+ 22272 22274
+ 22133 22465
+ 22288 22291
+ 22135 22467
= 22468 1
+ 21758 22465
+ 22132 22470
+ 21876 22467
+ 21580 22472
= 22473 22297
= 22472 1
+ 22272 22317
+ 22288 22319
= 22477 22299
refl 22476
law 22479
subst 22478 22317 22275 22322 22480
+ 21876 22299
= 22482 22343
spec 22334 22272 22335
spec 22483 22274 22484
subst 22475 22476 22276 22481 22485
refl 22471
law 22487
subst 22474 22470 22276 22486 22488
+ 22135 1
= 22490 22327
+ 22175 1
+ 21599 8
= 22492 22493
all 22494
spec 23 22132 2513
spec 22495 21758 22496
spec 22491 22465 22497
subst 22469 22471 22277 22489 22498
* 21105 1261
+ 22133 22500
+ 22135 22264
= 22502 22490
= 22264 1
* 22018 1261
* 22020 1259
= 22506 1
+ 22431 22370
* 15889 1259
* 21699 1259
+ 22509 22510
= 22511 1
+ 22272 22370
+ 22288 22510
= 22514 22299
refl 22513
law 22516
subst 22515 22370 22274 22371 22517
+ 1 22510
= 22511 22519
refl 22508
law 22521
subst 22520 22431 22272 22432 22522
subst 22512 22513 22465 22518 22523
* 22020 1
+ 21912 21700
= 22525 22526
* 142 919
+ 22528 5
* 22529 1
* 22528 1
+ 22531 59
= 22530 22532
all 22533
spec 80 7991 2513
spec 22534 13750 22535
spec 22527 1261 22536
subst 22507 22508 22465 22524 22537
= 22264 20254
refl 22500
law 22540
subst 22539 21105 22018 22120 22541
subst 22504 22505 22465 22538 22542
refl 22501
law 22544
subst 22503 22500 22465 22543 22545
+ 1 22264
= 22265 22547
+ 21103 22500
refl 22549
law 22550
subst 22548 21103 22133 22237 22551
subst 22271 22501 22466 22546 22552
subst 22271 22466 22277 22499 22553
subst 22271 22277 22280 22464 22554
subst 22270 21566 285 21570 22555
subst 22267 21555 292 21559 22556
subst 22263 21105 1 21549 22557
subst 22261 21103 5 21539 22558
subst 22258 15237 142 22259 22559
mp 21091 22254 22560
intro 22561
intro 22562
mp 20407 2513 2513
intro 22564
intro 22565
mp 20409 2513 22566
intro 22567
dne 22568
mp 20407 22563 22569
intro 22570
mp 20406 2513 2513
intro 22572
intro 22573
mp 20409 2513 22574
intro 22575
dne 22576
mp 20406 22571 22577
intro 22578
mp 20410 2513 2513
intro 22580
intro 22581
mp 20412 2513 22582
intro 22583
dne 22584
mp 20410 22579 22585
intro 22586
mp 20405 2513 2513
intro 22588
intro 22589
mp 20412 2513 22590
intro 22591
dne 22592
mp 20405 22587 22593
intro 22594
mp 20413 22595 2513
mp 21094 2513 22596
intro 22597
gen 22598
mp 20415 2513 22599
intro 22600
dne 22601
mp 21084 2513 22602
intro 22603
gen 22604
mp 20418 21073 22605
intro 22606
dne 22607
intro 22608
mp 20061 2513 2513
intro 22610
intro 22611
mp 20063 2513 22612
intro 22613
dne 22614
mp 20061 22609 22615
intro 22616
mp 20060 2513 2513
intro 22618
intro 22619
mp 20063 2513 22620
intro 22621
dne 22622
mp 20060 22617 22623
intro 22624
mp 20064 2513 2513
intro 22626
intro 22627
mp 20066 2513 22628
intro 22629
dne 22630
mp 20064 22625 22631
intro 22632
mp 20059 2513 2513
intro 22634
intro 22635
mp 20066 2513 22636
intro 22637
dne 22638
mp 20059 22633 22639
intro 22640
mp 20067 22641 2513
mp 20340 2513 22642
intro 22643
gen 22644
mp 20069 2513 22645
intro 22646
dne 22647
mp 20331 2513 22648
intro 22649
gen 22650
mp 20072 20322 22651
intro 22652
dne 22653
intro 22654
intro 22655
gen 22656
gen 22657
gen 22658
gen 22659
intro 22660
gen 22661
mp 19417 20035 22662
intro 22663
gen 22664
gen 22665
gen 22666
gen 22667
gen 22668
mp 1601 19292 22669
intro 22670
imp 7572 19324
imp 22672 89
imp 22673 89
imp 278 22674
imp 22675 89
imp 22676 89
imp 262 22677
imp 22678 89
imp 22679 89
all 22680
imp 22681 89
imp 22682 89
all 22683
imp 22684 89
imp 22685 89
all 22686
imp 22687 89
imp 22688 89
all 22689
imp 22690 89
imp 7627 1438
imp 22691 22692
all 22693
all 22694
all 22695
all 22696
imp 1444 22697
all 22698
imp 8359 6192
imp 22700 89
imp 22701 89
imp 278 22702
imp 22703 89
imp 22704 89
imp 262 22705
imp 22706 89
imp 22707 89
all 22708
imp 22709 89
imp 22710 89
all 22711
imp 22712 89
imp 22713 89
all 22714
imp 22715 89
imp 22716 89
all 22717
imp 22718 89
imp 8379 1438
imp 22719 22720
all 22721
all 22722
all 22723
all 22724
ind 1444
imp 14779 8331
imp 22727 89
imp 22728 89
imp 278 22729
imp 22730 89
imp 22731 89
imp 262 22732
imp 22733 89
imp 22734 89
all 22735
imp 22736 89
imp 22737 89
all 22738
imp 22739 89
imp 22740 89
all 22741
imp 22742 89
imp 22743 89
all 22744
imp 22745 89
imp 22746 8354
imp 6164 1178
imp 22748 89
imp 22749 89
imp 278 22750
imp 22751 89
imp 22752 89
imp 262 22753
imp 22754 89
imp 22755 89
all 22756
imp 22757 89
imp 22758 89
all 22759
imp 22760 89
imp 22761 89
all 22762
imp 22763 89
imp 22764 89
all 22765
imp 22766 89
imp 22767 1201
all 22768
+ 6213 1110
s 22770
+ 22771 1
= 22772 327
imp 22773 89
all 22774
imp 22775 89
+ 332 22770
= 292 22777
imp 22778 89
all 22779
imp 22780 89
imp 22781 89
imp 22776 22782
imp 22783 89
imp 22784 6246
imp 22785 89
imp 317 22786
imp 301 22787
imp 284 22788
all 22789
all 22790
all 22791
imp 22792 1178
imp 22793 89
imp 22794 89
imp 278 22795
imp 22796 89
imp 22797 89
imp 262 22798
imp 22799 89
imp 22800 89
all 22801
imp 22802 89
imp 22803 89
all 22804
imp 22805 89
imp 22806 89
all 22807
imp 22808 89
imp 22809 89
all 22810
imp 22811 89
imp 22812 1201
all 22813
all 22814
spec 1205 308 2513
spec 22815 142 22816
spec 22769 5 22817
spec 22747 1 22818
mp 8379 22819 2513
mp 1200 22820 8435
intro 22821
dne 22822
subst 1942 5 51 22823 8440
imp 14779 6269
imp 22825 89
imp 22826 89
imp 278 22827
imp 22828 89
imp 22829 89
imp 262 22830
imp 22831 89
imp 22832 89
all 22833
imp 22834 89
imp 22835 89
all 22836
imp 22837 89
imp 22838 89
all 22839
imp 22840 89
imp 22841 89
all 22842
imp 22843 89
imp 22844 6292
spec 22769 127 22817
spec 22845 17 22846
mp 22719 22847 2513
mp 6160 22848 19618
intro 22849
dne 22850
subst 14251 51 5 22824 22851
mp 1434 2513 22852
mp 1200 22820 8446
intro 22854
dne 22855
subst 6045 1 0 22856 6047
mp 6160 22848 6444
intro 22858
dne 22859
subst 12230 0 1 22857 22860
mp 1435 22853 22861
intro 22862
intro 22863
intro 22864
gen 22865
gen 22866
gen 22867
gen 22868
mp 22725 22726 22869
= 308 7649
= 142 7651
imp 22872 89
imp 22871 22873
imp 22874 89
imp 22875 89
imp 7647 22876
imp 22877 89
imp 22878 89
all 22879
imp 22880 89
imp 22881 89
all 22882
imp 14706 20091
imp 22884 89
imp 22885 89
imp 278 22886
imp 22887 89
imp 22888 89
imp 262 22889
imp 22890 89
imp 22891 89
all 22892
imp 22893 89
imp 22894 89
all 22895
imp 22896 89
imp 22897 89
all 22898
imp 22899 89
imp 22900 89
all 22901
imp 22902 89
= 285 7711
imp 22904 7716
imp 22905 89
imp 22906 89
imp 14870 22907
imp 22908 89
imp 22909 89
all 22910
imp 22911 89
imp 22912 89
all 22913
imp 22914 89
imp 22903 22915
imp 14885 20167
imp 22917 89
imp 22918 89
imp 278 22919
imp 22920 89
imp 22921 89
imp 262 22922
imp 22923 89
imp 22924 89
all 22925
imp 22926 89
imp 22927 89
all 22928
imp 22929 89
imp 22930 89
all 22931
imp 22932 89
imp 22933 89
all 22934
imp 22935 89
= 127 14941
imp 22937 7823
imp 22938 89
imp 22939 89
imp 7121 22940
imp 22941 89
imp 22942 89
all 22943
imp 22944 89
imp 22945 89
all 22946
imp 22947 89
imp 22936 22948
all 22949
imp 1025 1487
all 22951
all 22952
all 22953
imp 22954 1234
imp 22955 89
imp 22956 89
imp 278 22957
imp 22958 89
imp 22959 89
imp 262 22960
imp 22961 89
imp 22962 89
all 22963
imp 22964 89
imp 22965 89
all 22966
imp 22967 89
imp 22968 89
all 22969
imp 22970 89
imp 22971 89
all 22972
imp 22973 89
imp 1258 2630
all 22975
all 22976
all 22977
imp 22978 1337
imp 22979 89
imp 22980 89
imp 278 22981
imp 22982 89
imp 22983 89
imp 262 22984
imp 22985 89
imp 22986 89
all 22987
imp 22988 89
imp 22989 89
all 22990
imp 22991 89
imp 22992 89
all 22993
imp 22994 89
imp 22995 89
all 22996
imp 22997 89
imp 22998 15088
imp 22999 89
imp 23000 89
all 23001
imp 23002 89
imp 23003 89
all 23004
imp 23005 89
imp 22974 23006
all 23007
all 23008
imp 1025 8032
all 23010
all 23011
all 23012
imp 23013 1234
imp 23014 89
imp 23015 89
imp 278 23016
imp 23017 89
imp 23018 89
imp 262 23019
imp 23020 89
imp 23021 89
all 23022
imp 23023 89
imp 23024 89
all 23025
imp 23026 89
imp 23027 89
all 23028
imp 23029 89
imp 23030 89
all 23031
imp 23032 89
+ 2697 1262
s 23034
+ 23035 1
= 23036 327
imp 23037 89
all 23038
imp 23039 89
+ 332 23034
= 292 23041
imp 23042 89
all 23043
imp 23044 89
imp 23045 89
imp 23040 23046
imp 23047 89
imp 23048 2730
imp 23049 89
imp 317 23050
imp 301 23051
imp 1258 23052
all 23053
all 23054
all 23055
imp 23056 1337
imp 23057 89
imp 23058 89
imp 278 23059
imp 23060 89
imp 23061 89
imp 262 23062
imp 23063 89
imp 23064 89
all 23065
imp 23066 89
imp 23067 89
all 23068
imp 23069 89
imp 23070 89
all 23071
imp 23072 89
imp 23073 89
all 23074
imp 23075 89
+ 938 1359
= 127 23077
imp 23078 15152
imp 23079 89
imp 23080 89
imp 23076 23081
imp 23082 89
imp 23083 89
all 23084
imp 23085 89
imp 23086 89
all 23087
imp 23088 89
imp 23033 23089
all 23090
all 23091
all 23092
spec 1381 285 2513
spec 23093 308 23094
spec 23009 142 23095
spec 22950 127 23096
spec 22916 17 23097
mp 22691 23098 2513
= 308 127
imp 12452 89
imp 23100 23101
imp 23102 89
= 308 14941
= 142 7821
imp 23105 89
imp 23104 23106
imp 23107 89
imp 23108 89
imp 7121 23109
imp 23110 89
imp 23111 89
all 23112
imp 23113 89
imp 23114 89
all 23115
= 1384 14888
imp 23117 89
all 23118
imp 23119 89
+ 14893 320
= 142 23121
imp 23122 89
all 23123
imp 23124 89
imp 23125 89
imp 23120 23126
imp 23127 89
= 1397 14903
imp 23129 89
all 23130
imp 23131 89
+ 14908 292
= 17 23133
imp 23134 89
all 23135
imp 23136 89
imp 23137 89
imp 23132 23138
imp 23139 89
imp 23140 89
imp 23128 23141
imp 23142 89
imp 23143 89
imp 14885 23144
imp 23145 89
imp 23146 89
imp 278 23147
imp 23148 89
imp 23149 89
imp 262 23150
imp 23151 89
imp 23152 89
all 23153
imp 23154 89
imp 23155 89
all 23156
imp 23157 89
imp 23158 89
all 23159
imp 23160 89
imp 23161 89
all 23162
imp 23163 89
= 3487 14965
imp 23165 89
all 23166
imp 23167 89
+ 14970 318
= 142 23169
imp 23170 89
all 23171
imp 23172 89
imp 23173 89
imp 23168 23174
imp 23175 89
imp 23176 14994
imp 23177 89
imp 23178 89
imp 14962 23179
imp 23180 89
imp 23181 89
imp 278 23182
imp 23183 89
imp 23184 89
imp 262 23185
imp 23186 89
imp 23187 89
all 23188
imp 23189 89
imp 23190 89
all 23191
imp 23192 89
imp 23193 89
all 23194
imp 23195 89
imp 23196 89
all 23197
imp 23198 89
= 285 15080
imp 23200 15085
imp 23201 89
imp 23202 89
imp 15079 23203
imp 23204 89
imp 23205 89
all 23206
imp 23207 89
imp 23208 89
all 23209
imp 23210 89
imp 23199 23211
= 280 3090
imp 23213 89
all 23214
imp 23215 89
imp 23216 6520
all 23217
all 23218
all 23219
s 3106
* 23221 127
s 23222
= 964 23223
imp 23224 89
all 23225
imp 23226 89
* 1 23223
+ 23228 285
= 142 23229
imp 23230 89
all 23231
imp 23232 89
imp 23233 89
imp 23227 23234
imp 23235 89
* 23221 5
s 23237
= 981 23238
imp 23239 89
all 23240
imp 23241 89
* 1 23238
+ 23243 308
= 17 23244
imp 23245 89
all 23246
imp 23247 89
imp 23248 89
imp 23242 23249
imp 23250 89
imp 23251 89
imp 23236 23252
imp 23253 89
imp 23254 89
imp 23220 23255
imp 23256 89
imp 23257 89
imp 278 23258
imp 23259 89
imp 23260 89
imp 262 23261
imp 23262 89
imp 23263 89
all 23264
imp 23265 89
imp 23266 89
all 23267
imp 23268 89
imp 23269 89
all 23270
imp 23271 89
imp 23272 89
all 23273
imp 23274 89
imp 15633 15155
imp 23276 89
imp 23277 89
all 23278
imp 23279 89
imp 23280 89
all 23281
imp 23282 89
imp 23275 23283
all 23284
imp 1025 2630
all 23286
all 23287
all 23288
imp 23289 1234
imp 23290 89
imp 23291 89
imp 278 23292
imp 23293 89
imp 23294 89
imp 262 23295
imp 23296 89
imp 23297 89
all 23298
imp 23299 89
imp 23300 89
all 23301
imp 23302 89
imp 23303 89
all 23304
imp 23305 89
imp 23306 89
all 23307
imp 23308 89
imp 2890 20216
imp 23310 89
imp 23311 89
all 23312
imp 23313 89
imp 23314 89
all 23315
imp 23316 89
imp 23309 23317
all 23318
all 23319
imp 1025 7266
all 23321
all 23322
all 23323
imp 23324 1234
imp 23325 89
imp 23326 89
imp 278 23327
imp 23328 89
imp 23329 89
imp 262 23330
imp 23331 89
imp 23332 89
all 23333
imp 23334 89
imp 23335 89
all 23336
imp 23337 89
imp 23338 89
all 23339
imp 23340 89
imp 23341 89
all 23342
imp 23343 89
+ 1278 1359
= 127 23345
imp 23346 20257
imp 23347 89
imp 23348 89
imp 19939 23349
imp 23350 89
imp 23351 89
all 23352
imp 23353 89
imp 23354 89
all 23355
imp 23356 89
imp 23344 23357
all 23358
all 23359
all 23360
spec 1381 320 2513
spec 23361 292 23362
spec 23320 285 23363
spec 23285 127 23364
spec 23212 17 23365
mp 23164 23366 2513
= 285 142
imp 23100 89
imp 23368 23369
imp 23370 89
= 292 308
imp 23368 89
imp 23372 23373
imp 23374 89
= 320 1
+ 21758 5476
+ 21876 21101
= 23378 1
subst 12072 308 14941 2513 16420
+ 15082 21101
= 23381 1111
imp 15025 21148
imp 23383 89
imp 23384 89
imp 278 23385
imp 23386 89
imp 23387 89
imp 262 23388
imp 23389 89
imp 23390 89
all 23391
imp 23392 89
imp 23393 89
all 23394
imp 23395 89
imp 23396 89
all 23397
imp 23398 89
imp 23399 89
all 23400
imp 23401 89
= 1397 15027
imp 23403 89
all 23404
imp 23405 89
+ 15032 292
= 142 23407
imp 23408 89
all 23409
imp 23410 89
imp 23411 89
imp 23406 23412
imp 23413 89
imp 23414 15056
imp 23415 89
imp 23416 89
imp 15025 23417
imp 23418 89
imp 23419 89
imp 278 23420
imp 23421 89
imp 23422 89
imp 262 23423
imp 23424 89
imp 23425 89
all 23426
imp 23427 89
imp 23428 89
all 23429
imp 23430 89
imp 23431 89
all 23432
imp 23433 89
imp 23434 89
all 23435
imp 23436 89
imp 12452 12276
imp 23438 89
imp 23437 23439
imp 23402 23440
imp 15579 21247
imp 23442 89
imp 23443 89
imp 278 23444
imp 23445 89
imp 23446 89
imp 262 23447
imp 23448 89
imp 23449 89
all 23450
imp 23451 89
imp 23452 89
all 23453
imp 23454 89
imp 23455 89
all 23456
imp 23457 89
imp 23458 89
all 23459
imp 23460 89
imp 16013 89
imp 15633 23462
imp 23461 23463
all 23464
imp 3087 21298
imp 23466 89
imp 23467 89
imp 278 23468
imp 23469 89
imp 23470 89
imp 262 23471
imp 23472 89
imp 23473 89
all 23474
imp 23475 89
imp 23476 89
all 23477
imp 23478 89
imp 23479 89
all 23480
imp 23481 89
imp 23482 89
all 23483
imp 23484 89
imp 15748 12294
imp 23485 23486
all 23487
all 23488
imp 3214 21427
imp 23490 89
imp 23491 89
imp 278 23492
imp 23493 89
imp 23494 89
imp 262 23495
imp 23496 89
imp 23497 89
all 23498
imp 23499 89
imp 23500 89
all 23501
imp 23502 89
imp 23503 89
all 23504
imp 23505 89
imp 23506 89
all 23507
imp 23508 89
imp 15817 1438
imp 23509 23510
all 23511
all 23512
all 23513
spec 23514 127 2513
spec 23489 17 23515
spec 23465 5 23516
spec 23441 1 23517
mp 19783 23518 2513
mp 7121 23519 2513
mp 1434 2513 2513
intro 23521
intro 23522
mp 1437 23520 23523
intro 23524
dne 23525
subst 8495 127 5 23526 8497
+ 1109 2842
= 23528 1111
mp 1435 2513 2513
intro 23530
intro 23531
mp 1437 23520 23532
intro 23533
dne 23534
subst 1922 17 1 23535 7854
refl 14941
law 23537
subst 23529 1 17 23536 23538
subst 23382 5 127 23527 23539
subst 23379 14941 308 23380 23540
subst 23376 23377 308 23541 2513
mp 23372 2513 23542
+ 127 7991
+ 142 15889
= 23545 1
subst 6152 142 7821 2513 6610
+ 1 15889
= 23548 1127
+ 17 15082
= 23550 1127
refl 7821
law 23552
subst 23551 1 17 23536 23553
subst 23549 5 127 23527 23554
subst 23546 7821 142 23547 23555
subst 12611 23544 142 23556 2513
mp 23368 23543 23557
intro 23558
intro 23559
mp 23105 2513 2513
intro 23561
intro 23562
mp 23107 2513 23563
intro 23564
dne 23565
mp 23105 23560 23566
intro 23567
mp 23104 2513 2513
intro 23569
intro 23570
mp 23107 2513 23571
intro 23572
dne 23573
mp 23104 23568 23574
intro 23575
mp 23108 2513 2513
intro 23577
intro 23578
mp 23110 2513 23579
intro 23580
dne 23581
mp 23108 23576 23582
intro 23583
mp 7121 2513 2513
intro 23585
intro 23586
mp 23110 2513 23587
intro 23588
dne 23589
mp 7121 23584 23590
intro 23591
mp 23111 23592 2513
mp 23375 2513 23593
intro 23594
gen 23595
mp 23113 2513 23596
intro 23597
dne 23598
mp 23371 2513 23599
intro 23600
gen 23601
mp 23116 23367 23602
intro 23603
dne 23604
intro 23605
mp 22872 2513 2513
intro 23607
intro 23608
mp 22874 2513 23609
intro 23610
dne 23611
mp 22872 23606 23612
intro 23613
mp 22871 2513 2513
intro 23615
intro 23616
mp 22874 2513 23617
intro 23618
dne 23619
mp 22871 23614 23620
intro 23621
mp 22875 2513 2513
intro 23623
intro 23624
mp 22877 2513 23625
intro 23626
dne 23627
mp 22875 23622 23628
intro 23629
mp 7647 2513 2513
intro 23631
intro 23632
mp 22877 2513 23633
intro 23634
dne 23635
mp 7647 23630 23636
intro 23637
mp 22878 23638 2513
mp 23103 2513 23639
intro 23640
gen 23641
mp 22880 2513 23642
intro 23643
dne 23644
mp 12455 2513 23645
intro 23646
gen 23647
mp 22883 23099 23648
intro 23649
dne 23650
intro 23651
intro 23652
gen 23653
gen 23654
gen 23655
gen 23656
intro 23657
gen 23658
mp 22699 22870 23659
gen 23660
gen 23661
mp 1447 22671 23662
intro 23663
= 127 7550
imp 23665 89
imp 7548 23666
imp 23667 89
imp 23668 89
imp 1874 23669
imp 23670 89
imp 23671 89
all 23672
imp 23673 89
imp 23674 89
all 23675
imp 23676 89
imp 22883 89
= 308 7714
imp 23679 89
imp 22904 23680
imp 23681 89
imp 23682 89
imp 14870 23683
imp 23684 89
imp 23685 89
all 23686
imp 23687 89
imp 23688 89
all 23689
imp 23690 89
= 292 14941
= 285 7821
imp 23693 89
imp 23692 23694
imp 23695 89
imp 23696 89
imp 7121 23697
imp 23698 89
imp 23699 89
all 23700
imp 23701 89
imp 23702 89
all 23703
imp 23704 89
* 1383 142
s 23706
= 7 23707
imp 23708 89
all 23709
imp 23710 89
* 1 23707
+ 23712 5
= 308 23713
imp 23714 89
all 23715
imp 23716 89
imp 23717 89
imp 23711 23718
imp 23719 89
imp 23720 89
all 23721
= 7 557
imp 23723 89
all 23724
imp 23725 89
* 1 557
+ 23727 5
= 285 23728
imp 23729 89
all 23730
imp 23731 89
imp 23732 89
imp 23726 23733
imp 23734 89
imp 23735 89
all 23736
imp 23737 89
= 292 495
imp 23739 89
all 23740
imp 23741 89
imp 23742 89
imp 484 23743
imp 23744 89
imp 23745 89
all 23746
imp 23747 89
all 23748
spec 512 127 2513
spec 23749 17 23750
spec 23738 285 23751
= 320 15080
= 292 15083
imp 23754 89
imp 23753 23755
imp 23756 89
imp 23757 89
imp 15079 23758
imp 23759 89
imp 23760 89
all 23761
imp 23762 89
imp 23763 89
all 23764
imp 23765 89
= 7 1305
imp 23767 89
all 23768
imp 23769 89
+ 1310 5
= 142 23771
imp 23772 89
all 23773
imp 23774 89
imp 23775 89
imp 23770 23776
imp 23777 89
imp 23778 89
all 23779
imp 903 89
all 23781
imp 23782 89
= 285 495
imp 23784 89
all 23785
imp 23786 89
imp 23787 89
imp 484 23788
imp 23789 89
imp 23790 89
all 23791
imp 23792 89
all 23793
spec 512 17 2513
spec 23794 5 23795
spec 23783 292 23796
= 318 15147
= 320 15150
imp 23799 89
imp 23798 23800
imp 23801 89
imp 23802 89
imp 15633 23803
imp 23804 89
imp 23805 89
all 23806
imp 23807 89
imp 23808 89
all 23809
imp 23810 89
= 320 23528
= 292 23550
imp 23813 89
imp 23812 23814
imp 23815 89
imp 23816 89
imp 23437 23817
imp 23818 89
imp 23819 89
all 23820
imp 23821 89
spec 23809 5 2513
spec 23820 1 2513
= 318 255
imp 23825 89
all 23826
imp 23827 89
imp 23828 89
imp 253 23829
imp 23830 89
= 919 294
imp 23832 89
all 23833
imp 23834 89
imp 23835 89
imp 291 23836
imp 23837 89
= 919 1459
imp 23839 89
all 23840
imp 23841 89
imp 23842 89
imp 1458 23843
imp 23844 89
imp 23845 1483
imp 23846 89
imp 317 23847
imp 23838 23848
imp 3443 23849
all 23850
all 23851
all 23852
= 981 3490
imp 23854 89
all 23855
imp 23856 89
+ 3495 308
= 318 23858
imp 23859 89
all 23860
imp 23861 89
imp 23862 89
imp 23857 23863
imp 23864 89
= 733 3505
imp 23866 89
all 23867
imp 23868 89
+ 3510 142
= 17 23870
imp 23871 89
all 23872
imp 23873 89
imp 23874 89
imp 23869 23875
imp 23876 89
imp 23877 89
imp 23865 23878
imp 23879 89
imp 23880 89
imp 23853 23881
imp 23882 89
imp 23883 89
imp 278 23884
imp 23885 89
imp 23886 89
imp 23831 23887
imp 23888 89
imp 23889 89
all 23890
imp 23891 89
imp 23892 89
all 23893
imp 23894 89
imp 23895 89
all 23896
imp 23897 89
spec 7119 308 2513
* 51 292
s 23900
= 247 23901
imp 23902 89
all 23903
imp 23904 89
* 1 23901
+ 23906 51
= 320 23907
imp 23908 89
all 23909
imp 23910 89
imp 23911 89
imp 23905 23912
imp 23913 89
* 279 914
s 23915
= 184 23916
imp 23917 89
all 23918
imp 23919 89
* 1 23916
+ 23921 17
= 921 23922
imp 23923 89
all 23924
imp 23925 89
imp 23926 89
imp 23920 23927
imp 23928 89
* 325 914
s 23930
= 6217 23931
imp 23932 89
all 23933
imp 23934 89
* 1 23931
+ 23936 6215
= 921 23937
imp 23938 89
all 23939
imp 23940 89
imp 23941 89
imp 23935 23942
imp 23943 89
imp 23944 6246
imp 23945 89
imp 317 23946
imp 23929 23947
imp 3289 23948
all 23949
all 23950
all 23951
* 3314 292
s 23953
= 733 23954
imp 23955 89
all 23956
imp 23957 89
* 1 23954
+ 23959 142
= 320 23960
imp 23961 89
all 23962
imp 23963 89
imp 23964 89
imp 23958 23965
imp 23966 89
= 280 3331
imp 23968 89
all 23969
imp 23970 89
+ 3336 127
= 17 23972
imp 23973 89
all 23974
imp 23975 89
imp 23976 89
imp 23971 23977
imp 23978 89
imp 23979 89
imp 23967 23980
imp 23981 89
imp 23982 89
imp 23952 23983
imp 23984 89
imp 23985 89
imp 278 23986
imp 23987 89
imp 23988 89
imp 23914 23989
imp 23990 89
imp 23991 89
all 23992
imp 23993 89
imp 23994 89
all 23995
imp 23996 89
spec 23896 142 2513
* 51 285
s 23999
= 247 24000
imp 24001 89
all 24002
imp 24003 89
* 1 24000
+ 24005 51
= 292 24006
imp 24007 89
all 24008
imp 24009 89
imp 24010 89
imp 24004 24011
imp 24012 89
= 308 271
imp 24014 89
all 24015
imp 24016 89
imp 24017 89
imp 269 24018
imp 24019 89
* 279 318
s 24021
= 184 24022
imp 24023 89
all 24024
imp 24025 89
* 1 24022
+ 24027 17
= 914 24028
imp 24029 89
all 24030
imp 24031 89
imp 24032 89
imp 24026 24033
imp 24034 89
= 320 310
imp 24036 89
all 24037
imp 24038 89
imp 24039 89
imp 307 24040
imp 24041 89
* 325 318
s 24043
= 1624 24044
imp 24045 89
all 24046
imp 24047 89
* 1 24044
+ 24049 1622
= 914 24050
imp 24051 89
all 24052
imp 24053 89
imp 24054 89
imp 24048 24055
imp 24056 89
= 320 1645
imp 24058 89
all 24059
imp 24060 89
imp 24061 89
imp 1644 24062
imp 24063 89
imp 24064 89
imp 24057 24065
imp 24066 89
imp 24042 24067
imp 24035 24068
imp 1816 24069
all 24070
all 24071
all 24072
* 1021 285
s 24074
= 280 24075
imp 24076 89
all 24077
imp 24078 89
* 1 24075
+ 24080 127
= 292 24081
imp 24082 89
all 24083
imp 24084 89
imp 24085 89
imp 24079 24086
imp 24087 89
= 184 1837
imp 24089 89
all 24090
imp 24091 89
+ 1842 17
= 308 24093
imp 24094 89
all 24095
imp 24096 89
imp 24097 89
imp 24092 24098
imp 24099 89
imp 24100 89
imp 24088 24101
imp 24102 89
imp 24103 89
imp 24073 24104
imp 24105 89
imp 24106 89
imp 24020 24107
imp 24108 89
imp 24109 89
imp 24013 24110
imp 24111 89
imp 24112 89
all 24113
imp 24114 89
spec 23995 127 2513
* 51 308
s 24117
= 247 24118
imp 24119 89
all 24120
imp 24121 89
* 1 24118
+ 24123 51
= 285 24124
imp 24125 89
all 24126
imp 24127 89
imp 24128 89
imp 24122 24129
imp 24130 89
= 263 249
imp 24132 89
all 24133
imp 24134 89
+ 254 0
= 142 24136
imp 24137 89
all 24138
imp 24139 89
imp 24140 89
imp 24135 24141
imp 24142 89
* 279 320
s 24144
= 184 24145
imp 24146 89
all 24147
imp 24148 89
* 1 24145
+ 24150 17
= 318 24151
imp 24152 89
all 24153
imp 24154 89
imp 24155 89
imp 24149 24156
imp 24157 89
= 7 287
imp 24159 89
all 24160
imp 24161 89
+ 293 5
= 292 24163
imp 24164 89
all 24165
imp 24166 89
imp 24167 89
imp 24162 24168
imp 24169 89
* 325 320
s 24171
= 1265 24172
imp 24173 89
all 24174
imp 24175 89
* 1 24172
+ 24177 1263
= 318 24178
imp 24179 89
all 24180
imp 24181 89
imp 24182 89
imp 24176 24183
imp 24184 89
= 1281 327
imp 24186 89
all 24187
imp 24188 89
+ 332 1279
= 292 24190
imp 24191 89
all 24192
imp 24193 89
imp 24194 89
imp 24189 24195
imp 24196 89
imp 24197 89
imp 24185 24198
imp 24199 89
imp 24170 24200
imp 24158 24201
imp 1258 24202
all 24203
all 24204
all 24205
* 1303 308
s 24207
= 184 24208
imp 24209 89
all 24210
imp 24211 89
* 1 24208
+ 24213 17
= 285 24214
imp 24215 89
all 24216
imp 24217 89
imp 24218 89
imp 24212 24219
imp 24220 89
imp 24221 23779
imp 24222 89
imp 24223 89
imp 24206 24224
imp 24225 89
imp 24226 89
imp 24143 24227
imp 24228 89
imp 24229 89
imp 24131 24230
imp 24231 89
spec 24113 17 2513
mp 24131 2513 2513
mp 24143 2513 2513
= 733 3106
imp 24236 89
all 24237
imp 24238 89
* 732 318
s 24240
= 280 24241
imp 24242 89
all 24243
imp 24244 89
* 1 24241
+ 24246 127
= 914 24247
imp 24248 89
all 24249
imp 24250 89
imp 24251 89
imp 24245 24252
imp 24253 89
* 732 292
s 24255
= 7 24256
imp 24257 89
all 24258
imp 24259 89
* 1 24256
+ 24261 5
= 320 24262
imp 24263 89
all 24264
imp 24265 89
imp 24266 89
imp 24260 24267
imp 24268 89
* 127 1512
+ 24270 1621
s 24271
+ 24272 1
s 732
* 24274 318
s 24275
= 24273 24276
imp 24277 89
all 24278
imp 24279 89
* 1 24276
+ 24281 24271
= 914 24282
imp 24283 89
all 24284
imp 24285 89
imp 24286 89
imp 24280 24287
imp 24288 89
+ 127 1637
s 24290
+ 24291 1
* 24274 292
s 24293
= 24292 24294
imp 24295 89
all 24296
imp 24297 89
* 1 24294
+ 24299 24290
= 320 24300
imp 24301 89
all 24302
imp 24303 89
imp 24304 89
imp 24298 24305
imp 24306 89
imp 24307 89
imp 24289 24308
imp 24309 89
imp 24269 24310
imp 24254 24311
imp 24239 24312
= 981 3088
imp 24314 89
all 24315
imp 24316 89
* 734 914
s 24318
= 184 24319
imp 24320 89
all 24321
imp 24322 89
* 1 24319
+ 24324 17
= 921 24325
imp 24326 89
all 24327
imp 24328 89
imp 24329 89
imp 24323 24330
imp 24331 89
* 734 320
s 24333
= 7 24334
imp 24335 89
all 24336
imp 24337 89
* 1 24334
+ 24339 5
= 318 24340
imp 24341 89
all 24342
imp 24343 89
imp 24344 89
imp 24338 24345
imp 24346 89
s 734
* 24348 914
s 24349
= 6217 24350
imp 24351 89
all 24352
imp 24353 89
* 1 24350
+ 24355 6215
= 921 24356
imp 24357 89
all 24358
imp 24359 89
imp 24360 89
imp 24354 24361
imp 24362 89
* 24348 320
s 24364
= 6233 24365
imp 24366 89
all 24367
imp 24368 89
* 1 24365
+ 24370 6231
= 318 24371
imp 24372 89
all 24373
imp 24374 89
imp 24375 89
imp 24369 24376
imp 24377 89
imp 24378 89
imp 24363 24379
imp 24380 89
imp 24347 24381
imp 24332 24382
imp 24317 24383
all 24384
* 279 921
s 24386
= 184 24387
imp 24388 89
all 24389
imp 24390 89
* 1 24387
+ 24392 17
= 919 24393
imp 24394 89
all 24395
imp 24396 89
imp 24397 89
imp 24391 24398
imp 24399 89
= 7 24022
imp 24401 89
all 24402
imp 24403 89
+ 24027 5
= 914 24405
imp 24406 89
all 24407
imp 24408 89
imp 24409 89
imp 24404 24410
imp 24411 89
* 325 921
s 24413
= 1454 24414
imp 24415 89
all 24416
imp 24417 89
* 1 24414
+ 24419 1452
= 919 24420
imp 24421 89
all 24422
imp 24423 89
imp 24424 89
imp 24418 24425
imp 24426 89
= 1470 24044
imp 24428 89
all 24429
imp 24430 89
+ 24049 1468
= 914 24432
imp 24433 89
all 24434
imp 24435 89
imp 24436 89
imp 24431 24437
imp 24438 89
imp 24439 89
imp 24427 24440
imp 24441 89
imp 24412 24442
imp 24400 24443
imp 14958 24444
all 24445
all 24446
spec 24447 17 2513
spec 24385 5 24448
spec 24313 1 24449
+ 919 1
= 24451 3488
imp 24452 89
all 24453
imp 24454 89
= 733 1261
imp 24456 89
all 24457
imp 24458 89
+ 1261 1
= 24460 5
imp 24461 89
all 24462
imp 24463 89
imp 24464 12435
imp 24459 24465
imp 123 12668
imp 3609 24467
all 24468
spec 140 183 2513
spec 24469 921 24470
spec 24466 3314 24471
mp 1258 24472 2513
spec 117 921 2513
mp 24455 24473 24474
mp 7568 24450 24475
mp 24158 24476 2513
mp 24170 24477 2513
intro 24478
intro 24479
intro 24480
gen 24481
gen 24482
gen 24483
mp 24206 2513 24484
mp 24221 2513 2513
mp 23778 24486 2513
intro 24487
mp 24223 24485 24488
intro 24489
mp 24226 24235 24490
intro 24491
mp 24229 24234 24492
intro 24493
mp 24232 24233 24494
intro 24495
mp 24115 24116 24496
intro 24497
mp 23997 23998 24498
intro 24499
mp 23898 23899 24500
intro 24501
mp 7121 2513 24502
* 7573 308
s 24504
= 1113 24505
imp 24506 89
all 24507
imp 24508 89
* 1 24505
+ 24510 1111
= 285 24511
imp 24512 89
all 24513
imp 24514 89
imp 24515 89
imp 24509 24516
imp 24517 89
= 1384 24505
imp 24519 89
all 24520
imp 24521 89
+ 24510 320
= 285 24523
imp 24524 89
all 24525
imp 24526 89
imp 24527 89
imp 24522 24528
imp 24529 89
* 14707 285
s 24531
= 3487 24532
imp 24533 89
all 24534
imp 24535 89
* 1 24532
+ 24537 318
= 292 24538
imp 24539 89
all 24540
imp 24541 89
imp 24542 89
imp 24536 24543
imp 24544 89
= 7 24532
imp 24546 89
all 24547
imp 24548 89
+ 24537 5
= 292 24550
imp 24551 89
all 24552
imp 24553 89
imp 24554 89
imp 24549 24555
imp 24556 89
imp 24557 23376
imp 24545 24558
* 14886 292
s 24560
= 184 24561
imp 24562 89
all 24563
imp 24564 89
* 1 24561
+ 24566 17
= 320 24567
imp 24568 89
all 24569
imp 24570 89
imp 24571 89
imp 24565 24572
imp 24573 89
= 7 24561
imp 24575 89
all 24576
imp 24577 89
+ 24566 5
= 320 24579
imp 24580 89
all 24581
imp 24582 89
imp 24583 89
imp 24578 24584
imp 24585 89
imp 24586 119
imp 24574 24587
all 24588
= 7 24145
imp 24590 89
all 24591
imp 24592 89
+ 24150 5
= 318 24594
imp 24595 89
all 24596
imp 24597 89
imp 24598 89
imp 24593 24599
imp 24600 89
imp 24601 119
imp 24158 24602
all 24603
all 24604
= 914 635
imp 24606 89
all 24607
imp 24608 89
imp 24609 89
imp 634 24610
imp 24611 89
= 914 310
imp 24613 89
all 24614
imp 24615 89
imp 24616 89
imp 307 24617
imp 24618 89
imp 24619 119
imp 24612 24620
all 24621
all 24622
all 24623
spec 789 308 2513
spec 24624 142 24625
spec 24605 1383 24626
spec 24589 292 24627
spec 24559 14941 24628
mp 24530 24629 2513
= 1129 7575
imp 24631 89
all 24632
imp 24633 89
+ 7580 1127
= 142 24635
imp 24636 89
all 24637
imp 24638 89
imp 24639 89
imp 24634 24640
imp 24641 89
imp 24642 89
imp 24518 24643
= 3487 1303
imp 24645 89
all 24646
imp 24647 89
= 6951 1021
imp 24649 89
all 24650
imp 24651 89
* 1021 142
s 24653
= 7 24654
imp 24655 89
all 24656
imp 24657 89
* 1 24654
+ 24659 5
= 308 24660
imp 24661 89
all 24662
imp 24663 89
imp 24664 89
imp 24658 24665
imp 24666 89
+ 21693 922
s 24668
+ 24669 1
= 24670 24532
imp 24671 89
all 24672
imp 24673 89
+ 24537 24668
= 292 24675
imp 24676 89
all 24677
imp 24678 89
imp 24679 89
imp 24674 24680
imp 24681 89
+ 127 938
s 24683
+ 24684 1
* 14707 142
s 24686
= 24685 24687
imp 24688 89
all 24689
imp 24690 89
* 1 24687
+ 24692 24683
= 308 24693
imp 24694 89
all 24695
imp 24696 89
imp 24697 89
imp 24691 24698
imp 24699 89
imp 24700 89
imp 24682 24701
imp 24702 89
imp 24667 24703
imp 24088 24704
imp 24652 24705
= 4969 3314
imp 24707 89
all 24708
imp 24709 89
= 184 23954
imp 24711 89
all 24712
imp 24713 89
+ 23959 17
= 320 24715
imp 24716 89
all 24717
imp 24718 89
imp 24719 89
imp 24714 24720
imp 24721 89
* 3314 308
s 24723
= 7 24724
imp 24725 89
all 24726
imp 24727 89
* 1 24724
+ 24729 5
= 285 24730
imp 24731 89
all 24732
imp 24733 89
imp 24734 89
imp 24728 24735
imp 24736 89
= 7454 24561
imp 24738 89
all 24739
imp 24740 89
+ 24566 7452
= 320 24742
imp 24743 89
all 24744
imp 24745 89
imp 24746 89
imp 24741 24747
imp 24748 89
* 14886 308
s 24750
= 7470 24751
imp 24752 89
all 24753
imp 24754 89
* 1 24751
+ 24756 7468
= 285 24757
imp 24758 89
all 24759
imp 24760 89
imp 24761 89
imp 24755 24762
imp 24763 89
imp 24764 89
imp 24749 24765
imp 24766 89
imp 24737 24767
imp 24722 24768
imp 24710 24769
all 24770
imp 7568 24202
all 24772
all 24773
spec 24774 320 2513
spec 24771 5 24775
spec 24706 1 24776
spec 107 1383 2513
mp 24648 24777 24778
mp 24221 24779 2513
mp 23778 24780 2513
mp 24518 2513 2513
intro 24782
intro 24783
mp 24644 24781 24784
intro 24785
dne 24786
mp 24518 24630 24787
mp 23692 2513 24788
= 1397 7575
imp 24790 89
all 24791
imp 24792 89
+ 7580 292
= 142 24794
imp 24795 89
all 24796
imp 24797 89
imp 24798 89
imp 24793 24799
imp 24800 89
= 1384 24687
imp 24802 89
all 24803
imp 24804 89
+ 24692 320
= 308 24806
imp 24807 89
all 24808
imp 24809 89
imp 24810 89
imp 24805 24811
imp 24812 89
= 7 24687
imp 24814 89
all 24815
imp 24816 89
+ 24692 5
= 308 24818
imp 24819 89
all 24820
imp 24821 89
imp 24822 89
imp 24817 24823
imp 24824 89
imp 24825 12611
imp 24813 24826
= 184 24751
imp 24828 89
all 24829
imp 24830 89
+ 24756 17
= 285 24832
imp 24833 89
all 24834
imp 24835 89
imp 24836 89
imp 24831 24837
imp 24838 89
= 7 24751
imp 24840 89
all 24841
imp 24842 89
+ 24756 5
= 285 24844
imp 24845 89
all 24846
imp 24847 89
imp 24848 89
imp 24843 24849
imp 24850 89
imp 24851 119
imp 24839 24852
all 24853
imp 24170 119
imp 301 24855
all 24856
all 24857
= 320 635
imp 24859 89
all 24860
imp 24861 89
imp 24862 89
imp 634 24863
imp 24864 89
imp 24042 119
imp 24865 24866
all 24867
all 24868
all 24869
spec 789 127 2513
spec 24870 17 24871
spec 24858 1383 24872
spec 24854 285 24873
spec 24827 7821 24874
mp 24801 24875 2513
mp 24642 2513 2513
intro 24877
intro 24878
mp 24644 24781 24879
intro 24880
dne 24881
mp 24642 24876 24882
mp 23693 24789 24883
intro 24884
mp 23696 24503 24885
intro 24886
mp 23699 23824 24887
intro 24888
mp 23822 23823 24889
intro 24890
mp 23811 2513 24891
intro 24892
gen 24893
mp 23780 23797 24894
intro 24895
dne 24896
mp 23766 2513 24897
intro 24898
gen 24899
mp 23722 23752 24900
intro 24901
dne 24902
intro 24903
mp 1230 2513 2513
intro 24905
intro 24906
mp 1232 2513 24907
intro 24908
dne 24909
mp 1230 24904 24910
intro 24911
mp 1218 2513 2513
intro 24913
intro 24914
mp 1232 2513 24915
intro 24916
dne 24917
mp 1218 24912 24918
intro 24919
mp 1233 2513 2513
intro 24921
intro 24922
mp 1235 2513 24923
intro 24924
dne 24925
mp 1233 24920 24926
intro 24927
mp 1029 2513 2513
intro 24929
intro 24930
mp 1235 2513 24931
intro 24932
dne 24933
mp 1029 24928 24934
intro 24935
mp 1236 2513 2513
intro 24937
intro 24938
mp 1238 2513 24939
intro 24940
dne 24941
mp 1236 24936 24942
intro 24943
mp 278 2513 2513
intro 24945
intro 24946
mp 1238 2513 24947
intro 24948
dne 24949
mp 278 24944 24950
intro 24951
mp 1239 2513 2513
intro 24953
intro 24954
mp 1241 2513 24955
intro 24956
dne 24957
mp 1239 24952 24958
intro 24959
mp 262 2513 2513
intro 24961
intro 24962
mp 1241 2513 24963
intro 24964
dne 24965
mp 262 24960 24966
intro 24967
mp 1242 24968 2513
mp 23705 2513 24969
intro 24970
gen 24971
mp 1244 2513 24972
intro 24973
dne 24974
mp 23691 2513 24975
intro 24976
gen 24977
mp 1247 2513 24978
intro 24979
dne 24980
mp 23678 2513 24981
intro 24982
gen 24983
mp 1250 2513 24984
intro 24985
dne 24986
mp 23677 2513 24987
intro 24988
gen 24989
mp 1253 2513 24990
intro 24991
dne 24992
intro 24993
gen 24994
gen 24995
gen 24996
gen 24997
gen 24998
mp 1382 23664 24999
intro 25000
imp 8352 10695
imp 25002 89
imp 6160 89
imp 6290 11199
imp 25005 89
= 308 51
imp 25007 11200
imp 25008 89
* 51 142
s 25010
= 1397 25011
imp 25012 89
all 25013
imp 25014 89
* 1 25011
+ 25016 292
= 308 25017
imp 25018 89
all 25019
imp 25020 89
imp 25021 89
imp 25015 25022
imp 25023 89
= 7 25011
imp 25025 89
all 25026
imp 25027 89
+ 25016 5
= 308 25029
imp 25030 89
all 25031
imp 25032 89
imp 25033 89
imp 25028 25034
imp 25035 89
imp 25036 16153
imp 25024 25037
= 184 24118
imp 25039 89
all 25040
imp 25041 89
+ 24123 17
= 285 25043
imp 25044 89
all 25045
imp 25046 89
imp 25047 89
imp 25042 25048
imp 25049 89
= 7 24118
imp 25051 89
all 25052
imp 25053 89
+ 24123 5
= 285 25055
imp 25056 89
all 25057
imp 25058 89
imp 25059 89
imp 25054 25060
imp 25061 89
imp 25062 119
imp 25050 25063
all 25064
spec 24858 0 24872
spec 25065 308 25066
spec 25038 51 25067
mp 1162 25068 2513
mp 262 25069 2513
mp 25007 2513 25070
* 51 17
s 25072
= 964 25073
imp 25074 89
all 25075
imp 25076 89
* 1 25073
+ 25078 285
= 127 25079
imp 25080 89
all 25081
imp 25082 89
imp 25083 89
imp 25077 25084
imp 25085 89
= 7 25073
imp 25087 89
all 25088
imp 25089 89
+ 25078 5
= 127 25091
imp 25092 89
all 25093
imp 25094 89
imp 25095 89
imp 25090 25096
imp 25097 89
imp 25098 12484
imp 25086 25099
= 184 249
imp 25101 89
all 25102
imp 25103 89
+ 254 17
= 142 25105
imp 25106 89
all 25107
imp 25108 89
imp 25109 89
imp 25104 25110
imp 25111 89
= 7 249
imp 25113 89
all 25114
imp 25115 89
+ 254 5
= 142 25117
imp 25118 89
all 25119
imp 25120 89
imp 25121 89
imp 25116 25122
imp 25123 89
imp 25124 119
imp 25112 25125
all 25126
= 285 635
imp 25128 89
all 25129
imp 25130 89
imp 25131 89
imp 634 25132
imp 25133 89
= 285 310
imp 25135 89
all 25136
imp 25137 89
imp 25138 89
imp 307 25139
imp 25140 89
imp 25141 119
imp 25134 25142
all 25143
all 25144
all 25145
spec 789 5 2513
spec 25146 1 25147
spec 787 0 25148
spec 25127 142 25149
spec 25100 0 25150
mp 1174 25151 2513
mp 278 25152 2513
mp 5943 25071 25153
intro 25154
intro 25155
mp 1174 2513 2513
intro 25157
intro 25158
mp 1176 2513 25159
intro 25160
dne 25161
mp 1174 25156 25162
intro 25163
mp 1162 2513 2513
intro 25165
intro 25166
mp 1176 2513 25167
intro 25168
dne 25169
mp 1162 25164 25170
intro 25171
mp 1177 2513 2513
intro 25173
intro 25174
mp 1179 2513 25175
intro 25176
dne 25177
mp 1177 25172 25178
intro 25179
mp 1150 2513 2513
intro 25181
intro 25182
mp 1179 2513 25183
intro 25184
dne 25185
mp 1150 25180 25186
intro 25187
mp 1180 2513 2513
intro 25189
intro 25190
mp 1182 2513 25191
intro 25192
dne 25193
mp 1180 25188 25194
intro 25195
mp 1182 2513 24947
intro 25197
dne 25198
mp 278 25196 25199
intro 25200
mp 1183 2513 2513
intro 25202
intro 25203
mp 1185 2513 25204
intro 25205
dne 25206
mp 1183 25201 25207
intro 25208
mp 1185 2513 24963
intro 25210
dne 25211
mp 262 25209 25212
intro 25213
mp 1186 25214 2513
mp 25009 2513 25215
intro 25216
gen 25217
mp 1188 2513 25218
intro 25219
dne 25220
mp 25006 2513 25221
intro 25222
gen 25223
mp 1191 2513 25224
intro 25225
dne 25226
mp 25004 2513 25227
intro 25228
gen 25229
mp 1194 2513 25230
intro 25231
dne 25232
mp 25003 2513 25233
intro 25234
gen 25235
mp 1197 2513 25236
intro 25237
dne 25238
intro 25239
gen 25240
gen 25241
gen 25242
gen 25243
mp 1206 25001 25244
intro 25245
imp 1254 89
all 25247
imp 25248 89
imp 25249 89
all 25250
imp 25251 89
imp 1105 25252
all 25253
imp 1198 89
all 25255
imp 25256 89
imp 25257 89
all 25258
imp 25259 89
ind 1105
s 7993
+ 25262 1
= 25263 327
imp 25264 89
all 25265
imp 25266 89
+ 332 7993
= 292 25268
imp 25269 89
all 25270
imp 25271 89
imp 25272 89
imp 25267 25273
imp 25274 89
s 7998
+ 25276 1
= 25277 346
imp 25278 89
all 25279
imp 25280 89
+ 351 7998
= 308 25282
imp 25283 89
all 25284
imp 25285 89
imp 25286 89
imp 25281 25287
imp 25288 89
imp 25289 89
imp 25275 25290
imp 25291 89
imp 317 25292
imp 301 25293
imp 284 25294
all 25295
all 25296
all 25297
imp 262 1175
imp 25299 89
imp 25300 89
imp 25298 25301
imp 25302 89
imp 25303 89
imp 278 25304
imp 25305 89
imp 25306 89
imp 262 25307
imp 25308 89
imp 25309 89
all 25310
imp 25311 89
imp 25312 89
all 25313
imp 25314 89
imp 25315 89
all 25316
imp 25317 89
imp 25318 89
all 25319
imp 25320 89
imp 25321 89
all 25322
imp 25323 89
spec 25258 51 2513
spec 25322 0 2513
+ 7991 321
s 25327
+ 25328 1
= 25329 327
imp 25330 89
all 25331
imp 25332 89
+ 332 25327
= 292 25334
imp 25335 89
all 25336
imp 25337 89
imp 25338 89
imp 25333 25339
imp 25340 89
imp 25341 25290
imp 25342 89
imp 317 25343
imp 301 25344
imp 284 25345
all 25346
all 25347
all 25348
imp 25349 372
imp 25350 89
imp 25351 89
imp 278 25352
imp 25353 89
imp 25354 89
imp 262 25355
imp 25356 89
imp 25357 89
all 25358
imp 25359 89
imp 25360 89
all 25361
imp 25362 89
imp 25363 89
all 25364
imp 25365 89
imp 25366 89
all 25367
imp 25368 89
spec 393 5 2513
spec 25369 1 25370
mp 392 25326 25371
intro 25372
mp 25324 25325 25373
intro 25374
mp 25260 25261 25375
= 964 7494
imp 25377 89
all 25378
imp 25379 89
+ 7499 285
= 142 25381
imp 25382 89
all 25383
imp 25384 89
imp 25385 89
imp 25380 25386
imp 25387 89
imp 25388 7523
imp 25389 89
imp 25390 89
imp 7491 25391
imp 25392 89
imp 25393 89
imp 278 25394
imp 25395 89
imp 25396 89
imp 262 25397
imp 25398 89
imp 25399 89
all 25400
imp 25401 89
imp 25402 89
all 25403
imp 25404 89
imp 25405 89
all 25406
imp 25407 89
imp 25408 89
all 25409
imp 25410 89
imp 25411 89
all 25412
imp 25413 89
imp 25414 89
all 25415
imp 25416 89
imp 7627 89
all 25418
imp 25419 89
imp 25420 89
all 25421
imp 25422 89
* 292 914
+ 25424 20323
s 25425
+ 25426 1
= 25427 7494
imp 25428 89
all 25429
imp 25430 89
+ 7499 25425
= 142 25432
imp 25433 89
all 25434
imp 25435 89
imp 25436 89
imp 25431 25437
imp 25438 89
imp 25439 7523
imp 25440 89
imp 25441 89
imp 7491 25442
imp 25443 89
imp 25444 89
imp 278 25445
imp 25446 89
imp 25447 89
imp 262 25448
imp 25449 89
imp 25450 89
all 25451
imp 25452 89
imp 25453 89
all 25454
imp 25455 89
imp 25456 89
all 25457
imp 25458 89
imp 25459 89
all 25460
imp 25461 89
imp 25462 89
all 25463
imp 25464 89
spec 25421 16525 2513
spec 25463 17009 2513
+ 25424 21078
s 25468
+ 25469 1
= 25470 7494
imp 25471 89
all 25472
imp 25473 89
+ 7499 25468
= 142 25475
imp 25476 89
all 25477
imp 25478 89
imp 25479 89
imp 25474 25480
imp 25481 89
+ 292 17402
s 25483
+ 25484 1
= 25485 7509
imp 25486 89
all 25487
imp 25488 89
+ 7514 25483
= 17 25490
imp 25491 89
all 25492
imp 25493 89
imp 25494 89
imp 25489 25495
imp 25496 89
imp 25497 89
imp 25482 25498
imp 25499 89
imp 25500 89
imp 7491 25501
imp 25502 89
imp 25503 89
imp 278 25504
imp 25505 89
imp 25506 89
imp 262 25507
imp 25508 89
imp 25509 89
all 25510
imp 25511 89
imp 25512 89
all 25513
imp 25514 89
imp 25515 89
all 25516
imp 25517 89
imp 25518 89
all 25519
imp 25520 89
imp 8216 25521
* 285 921
* 914 308
+ 25523 25524
s 25525
+ 25526 1
= 25527 7575
imp 25528 89
all 25529
imp 25530 89
+ 7580 25525
= 142 25532
imp 25533 89
all 25534
imp 25535 89
imp 25536 89
imp 25531 25537
imp 25538 89
* 308 921
+ 285 25540
s 25541
+ 25542 1
= 25543 7590
imp 25544 89
all 25545
imp 25546 89
+ 7595 25541
= 17 25548
imp 25549 89
all 25550
imp 25551 89
imp 25552 89
imp 25547 25553
imp 25554 89
imp 25555 89
imp 25539 25556
imp 25557 89
imp 25558 89
imp 7572 25559
imp 25560 89
imp 25561 89
imp 278 25562
imp 25563 89
imp 25564 89
imp 262 25565
imp 25566 89
imp 25567 89
all 25568
imp 25569 89
imp 25570 89
all 25571
imp 25572 89
imp 25573 89
all 25574
imp 25575 89
imp 25576 89
all 25577
imp 25578 89
imp 1357 25579
all 25580
* 285 919
+ 25582 4812
s 25583
+ 25584 1
= 25585 1037
imp 25586 89
all 25587
imp 25588 89
+ 1042 25583
= 142 25590
imp 25591 89
all 25592
imp 25593 89
imp 25594 89
imp 25589 25595
imp 25596 89
+ 285 22329
s 25598
+ 25599 1
= 25600 1056
imp 25601 89
all 25602
imp 25603 89
+ 1061 25598
= 17 25605
imp 25606 89
all 25607
imp 25608 89
imp 25609 89
imp 25604 25610
imp 25611 89
imp 25612 89
imp 25597 25613
imp 25614 89
imp 25615 89
imp 7670 25616
imp 25617 89
imp 25618 89
imp 278 25619
imp 25620 89
imp 25621 89
imp 262 25622
imp 25623 89
imp 25624 89
all 25625
imp 25626 89
imp 25627 89
all 25628
imp 25629 89
imp 25630 89
all 25631
imp 25632 89
imp 25633 89
all 25634
imp 25635 89
imp 8243 25636
all 25637
all 25638
* 285 1261
+ 25640 1031
s 25641
+ 25642 1
= 25643 1037
imp 25644 89
all 25645
imp 25646 89
+ 1042 25641
= 142 25648
imp 25649 89
all 25650
imp 25651 89
imp 25652 89
imp 25647 25653
imp 25654 89
* 308 1261
+ 285 25656
s 25657
+ 25658 1
= 25659 1056
imp 25660 89
all 25661
imp 25662 89
+ 1061 25657
= 17 25664
imp 25665 89
all 25666
imp 25667 89
imp 25668 89
imp 25663 25669
imp 25670 89
imp 25671 89
imp 25655 25672
imp 25673 89
imp 25674 89
imp 7753 25675
imp 25676 89
imp 25677 89
imp 278 25678
imp 25679 89
imp 25680 89
imp 262 25681
imp 25682 89
imp 25683 89
all 25684
imp 25685 89
imp 25686 89
all 25687
imp 25688 89
imp 25689 89
all 25690
imp 25691 89
imp 25692 89
all 25693
imp 25694 89
imp 8278 25695
all 25696
all 25697
all 25698
spec 1098 142 2513
spec 25699 127 25700
spec 25639 17 25701
spec 25581 5 25702
spec 25522 1 25703
mp 1020 25704 2513
mp 1093 25467 25705
intro 25706
mp 25465 25466 25707
intro 25708
mp 25423 2513 25709
intro 25710
gen 25711
mp 1101 2513 25712
intro 25713
dne 25714
mp 25417 2513 25715
intro 25716
gen 25717
mp 1104 2513 25718
intro 25719
dne 25720
intro 25721
gen 25722
mp 25254 25376 25723
gen 25724
gen 25725
mp 1108 25246 25726
intro 25727
* 285 914
+ 292 25729
s 25730
+ 25731 1
= 25732 7509
imp 25733 89
all 25734
imp 25735 89
+ 7514 25730
= 17 25737
imp 25738 89
all 25739
imp 25740 89
imp 25741 89
imp 25736 25742
imp 25743 89
imp 25744 89
imp 25439 25745
imp 25746 89
imp 25747 89
imp 7491 25748
imp 25749 89
imp 25750 89
imp 278 25751
imp 25752 89
imp 25753 89
imp 262 25754
imp 25755 89
imp 25756 89
all 25757
imp 25758 89
imp 25759 89
all 25760
imp 25761 89
imp 25762 89
all 25763
imp 25764 89
imp 25765 89
all 25766
imp 25767 89
* 320 921
+ 25769 1662
s 25770
+ 25771 1
= 25772 7575
imp 25773 89
all 25774
imp 25775 89
+ 7580 25770
= 142 25777
imp 25778 89
all 25779
imp 25780 89
imp 25781 89
imp 25776 25782
imp 25783 89
* 292 921
+ 320 25785
s 25786
+ 25787 1
= 25788 7590
imp 25789 89
all 25790
imp 25791 89
+ 7595 25786
= 17 25793
imp 25794 89
all 25795
imp 25796 89
imp 25797 89
imp 25792 25798
imp 25799 89
imp 25800 89
imp 25784 25801
imp 25802 89
imp 25803 89
imp 7572 25804
imp 25805 89
imp 25806 89
imp 278 25807
imp 25808 89
imp 25809 89
imp 262 25810
imp 25811 89
imp 25812 89
all 25813
imp 25814 89
imp 25815 89
all 25816
imp 25817 89
imp 25818 89
all 25819
imp 25820 89
imp 25821 89
all 25822
imp 25823 89
+ 21577 21074
s 25825
+ 25826 1
= 25827 14709
imp 25828 89
all 25829
imp 25830 89
+ 14714 25825
= 142 25832
imp 25833 89
all 25834
imp 25835 89
imp 25836 89
imp 25831 25837
imp 25838 89
* 320 919
+ 318 25840
s 25841
+ 25842 1
= 25843 14724
imp 25844 89
all 25845
imp 25846 89
+ 14729 25841
= 17 25848
imp 25849 89
all 25850
imp 25851 89
imp 25852 89
imp 25847 25853
imp 25854 89
imp 25855 89
imp 25839 25856
imp 25857 89
imp 25858 89
imp 14706 25859
imp 25860 89
imp 25861 89
imp 278 25862
imp 25863 89
imp 25864 89
imp 262 25865
imp 25866 89
imp 25867 89
all 25868
imp 25869 89
imp 25870 89
all 25871
imp 25872 89
imp 25873 89
all 25874
imp 25875 89
imp 25876 89
all 25877
imp 25878 89
+ 21579 17884
s 25880
+ 25881 1
= 25882 14888
imp 25883 89
all 25884
imp 25885 89
+ 14893 25880
= 142 25887
imp 25888 89
all 25889
imp 25890 89
imp 25891 89
imp 25886 25892
imp 25893 89
+ 914 22273
s 25895
+ 25896 1
= 25897 14903
imp 25898 89
all 25899
imp 25900 89
+ 14908 25895
= 17 25902
imp 25903 89
all 25904
imp 25905 89
imp 25906 89
imp 25901 25907
imp 25908 89
imp 25909 89
imp 25894 25910
imp 25911 89
imp 25912 89
imp 14885 25913
imp 25914 89
imp 25915 89
imp 278 25916
imp 25917 89
imp 25918 89
imp 262 25919
imp 25920 89
imp 25921 89
all 25922
imp 25923 89
imp 25924 89
all 25925
imp 25926 89
imp 25927 89
all 25928
imp 25929 89
imp 25930 89
all 25931
imp 25932 89
= 25772 7590
imp 25934 89
all 25935
imp 25936 89
+ 7595 25770
= 17 25938
imp 25939 89
all 25940
imp 25941 89
imp 25942 89
imp 25937 25943
imp 25944 89
= 184 3314
imp 25946 89
all 25947
imp 25948 89
imp 25949 857
all 25950
all 25951
imp 25952 89
imp 25945 25953
imp 25954 89
imp 25955 89
all 25956
imp 25957 89
imp 25958 89
all 25959
= 280 14724
imp 25961 89
all 25962
imp 25963 89
+ 14729 127
= 17 25965
imp 25966 89
all 25967
imp 25968 89
imp 25969 89
imp 25964 25970
imp 25971 89
= 184 3488
imp 25973 89
all 25974
imp 25975 89
imp 888 502
imp 25976 25977
all 25978
all 25979
imp 25980 89
imp 25972 25981
imp 25982 89
imp 25983 89
all 25984
imp 25985 89
imp 25986 89
all 25987
imp 25988 89
+ 11019 18935
* 183 318
s 25991
= 7 25992
imp 25993 89
all 25994
imp 25995 89
* 1 25992
+ 25997 5
= 914 25998
imp 25999 89
all 26000
imp 26001 89
imp 26002 89
imp 25996 26003
imp 26004 89
imp 26005 502
imp 841 26006
all 26007
all 26008
imp 26009 89
imp 837 26010
imp 26011 89
imp 26012 89
all 26013
imp 26014 89
imp 26015 89
all 26016
imp 26017 89
all 26018
= 921 849
imp 26020 89
all 26021
imp 26022 89
imp 26023 89
imp 847 26024
imp 26025 89
imp 26026 502
imp 841 26027
all 26028
all 26029
imp 26030 89
imp 837 26031
imp 26032 89
imp 26033 89
all 26034
imp 26035 89
imp 26036 89
all 26037
imp 26038 89
all 26039
all 26040
spec 872 127 2513
spec 26041 17 26042
spec 26019 963 26043
spec 25989 25990 26044
+ 21598 1615
s 26046
+ 26047 1
= 26048 14965
imp 26049 89
all 26050
imp 26051 89
+ 14970 26046
= 142 26053
imp 26054 89
all 26055
imp 26056 89
imp 26057 89
imp 26052 26058
imp 26059 89
+ 921 22290
s 26061
+ 26062 1
= 26063 14980
imp 26064 89
all 26065
imp 26066 89
+ 14985 26061
= 17 26068
imp 26069 89
all 26070
imp 26071 89
imp 26072 89
imp 26067 26073
imp 26074 89
imp 26075 89
imp 26060 26076
imp 26077 89
imp 26078 89
imp 14962 26079
imp 26080 89
imp 26081 89
imp 278 26082
imp 26083 89
imp 26084 89
imp 262 26085
imp 26086 89
imp 26087 89
all 26088
imp 26089 89
imp 26090 89
all 26091
imp 26092 89
imp 26093 89
all 26094
imp 26095 89
imp 26096 89
all 26097
imp 26098 89
+ 21647 18199
s 26100
+ 26101 1
= 26102 23223
imp 26103 89
all 26104
imp 26105 89
+ 23228 26100
= 142 26107
imp 26108 89
all 26109
imp 26110 89
imp 26111 89
imp 26106 26112
imp 26113 89
* 921 1512
+ 919 26115
s 26116
+ 26117 1
= 26118 23238
imp 26119 89
all 26120
imp 26121 89
+ 23243 26116
= 17 26123
imp 26124 89
all 26125
imp 26126 89
imp 26127 89
imp 26122 26128
imp 26129 89
imp 26130 89
imp 26114 26131
imp 26132 89
imp 26133 89
imp 23220 26134
imp 26135 89
imp 26136 89
imp 278 26137
imp 26138 89
imp 26139 89
imp 262 26140
imp 26141 89
imp 26142 89
all 26143
imp 26144 89
imp 26145 89
all 26146
imp 26147 89
imp 26148 89
all 26149
imp 26150 89
imp 26151 89
all 26152
imp 26153 89
= 184 3106
imp 26155 89
all 26156
imp 26157 89
imp 26158 857
all 26159
all 26160
imp 26161 89
imp 25909 26162
imp 26163 89
imp 26164 89
all 26165
imp 26166 89
imp 26167 89
all 26168
= 280 14980
imp 26170 89
all 26171
imp 26172 89
+ 14985 127
= 17 26174
imp 26175 89
all 26176
imp 26177 89
imp 26178 89
imp 26173 26179
imp 26180 89
= 184 3088
imp 26182 89
all 26183
imp 26184 89
imp 26185 25977
all 26186
all 26187
imp 26188 89
imp 26181 26189
imp 26190 89
imp 26191 89
all 26192
imp 26193 89
imp 26194 89
all 26195
imp 26196 89
spec 26019 1383 26043
spec 26197 25730 26198
= 280 3217
imp 26200 89
all 26201
imp 26202 89
imp 26203 2630
all 26204
all 26205
all 26206
* 1261 1450
+ 26208 17875
s 26209
+ 26210 1
s 3088
* 26212 127
s 26213
= 26211 26214
imp 26215 89
all 26216
imp 26217 89
* 1 26214
+ 26219 26209
= 142 26220
imp 26221 89
all 26222
imp 26223 89
imp 26224 89
imp 26218 26225
imp 26226 89
* 919 1450
+ 1261 26228
s 26229
+ 26230 1
* 26212 5
s 26232
= 26231 26233
imp 26234 89
all 26235
imp 26236 89
* 1 26233
+ 26238 26229
= 17 26239
imp 26240 89
all 26241
imp 26242 89
imp 26243 89
imp 26237 26244
imp 26245 89
imp 26246 89
imp 26227 26247
imp 26248 89
imp 26249 89
imp 26207 26250
imp 26251 89
imp 26252 89
imp 278 26253
imp 26254 89
imp 26255 89
imp 262 26256
imp 26257 89
imp 26258 89
all 26259
imp 26260 89
imp 26261 89
all 26262
imp 26263 89
imp 26264 89
all 26265
imp 26266 89
imp 26267 89
all 26268
imp 26269 89
= 280 3377
imp 26271 89
all 26272
imp 26273 89
imp 26274 2734
all 26275
all 26276
all 26277
* 1259 1448
+ 26279 18077
s 26280
+ 26281 1
s 3215
* 26283 127
s 26284
= 26282 26285
imp 26286 89
all 26287
imp 26288 89
* 1 26285
+ 26290 26280
= 142 26291
imp 26292 89
all 26293
imp 26294 89
imp 26295 89
imp 26289 26296
imp 26297 89
* 1261 1448
+ 1259 26299
s 26300
+ 26301 1
* 26283 5
s 26303
= 26302 26304
imp 26305 89
all 26306
imp 26307 89
* 1 26304
+ 26309 26300
= 17 26310
imp 26311 89
all 26312
imp 26313 89
imp 26314 89
imp 26308 26315
imp 26316 89
imp 26317 89
imp 26298 26318
imp 26319 89
imp 26320 89
imp 26278 26321
imp 26322 89
imp 26323 89
imp 278 26324
imp 26325 89
imp 26326 89
imp 262 26327
imp 26328 89
imp 26329 89
all 26330
imp 26331 89
imp 26332 89
all 26333
imp 26334 89
imp 26335 89
all 26336
imp 26337 89
imp 26338 89
all 26339
imp 26340 89
= 292 255
imp 26342 89
all 26343
imp 26344 89
imp 26345 89
imp 253 26346
imp 26347 89
= 914 294
imp 26349 89
all 26350
imp 26351 89
imp 26352 89
imp 291 26353
imp 26354 89
= 914 2602
imp 26356 89
all 26357
imp 26358 89
imp 26359 89
imp 2601 26360
imp 26361 89
imp 26362 2626
imp 26363 89
imp 317 26364
imp 26355 26365
imp 26203 26366
all 26367
all 26368
all 26369
= 292 26220
imp 26371 89
all 26372
imp 26373 89
imp 26374 89
imp 26218 26375
imp 26376 89
imp 26377 26247
imp 26378 89
imp 26379 89
imp 26370 26380
imp 26381 89
imp 26382 89
imp 278 26383
imp 26384 89
imp 26385 89
imp 26348 26386
imp 26387 89
imp 26388 89
all 26389
imp 26390 89
imp 26391 89
all 26392
imp 26393 89
imp 26394 89
all 26395
imp 26396 89
spec 26339 127 2513
= 6504 24172
imp 26399 89
all 26400
imp 26401 89
+ 24177 6502
= 318 26403
imp 26404 89
all 26405
imp 26406 89
imp 26407 89
imp 26402 26408
imp 26409 89
imp 26410 6352
imp 26411 89
imp 317 26412
imp 24158 26413
imp 23216 26414
all 26415
all 26416
all 26417
* 23221 308
s 26419
= 26102 26420
imp 26421 89
all 26422
imp 26423 89
* 1 26420
+ 26425 26100
= 285 26426
imp 26427 89
all 26428
imp 26429 89
imp 26430 89
imp 26424 26431
imp 26432 89
imp 26433 26131
imp 26434 89
imp 26435 89
imp 26418 26436
imp 26437 89
imp 26438 89
imp 278 26439
imp 26440 89
imp 26441 89
imp 24131 26442
imp 26443 89
imp 26444 89
all 26445
imp 26446 89
imp 26447 89
all 26448
imp 26449 89
spec 26395 17 2513
= 247 25011
imp 26452 89
all 26453
imp 26454 89
+ 25016 51
= 308 26456
imp 26457 89
all 26458
imp 26459 89
imp 26460 89
imp 26455 26461
imp 26462 89
= 127 271
imp 26464 89
all 26465
imp 26466 89
imp 26467 89
imp 269 26468
imp 26469 89
* 279 292
s 26471
= 184 26472
imp 26473 89
all 26474
imp 26475 89
* 1 26472
+ 26477 17
= 320 26478
imp 26479 89
all 26480
imp 26481 89
imp 26482 89
imp 26476 26483
imp 26484 89
* 325 292
s 26486
= 1454 26487
imp 26488 89
all 26489
imp 26490 89
* 1 26487
+ 26492 1452
= 320 26493
imp 26494 89
all 26495
imp 26496 89
imp 26497 89
imp 26491 26498
imp 26499 89
= 285 1475
imp 26501 89
all 26502
imp 26503 89
imp 26504 89
imp 1474 26505
imp 26506 89
imp 26507 89
imp 26500 26508
imp 26509 89
imp 25141 26510
imp 26485 26511
imp 14958 26512
all 26513
all 26514
all 26515
* 14963 142
s 26517
= 26048 26518
imp 26519 89
all 26520
imp 26521 89
* 1 26518
+ 26523 26046
= 308 26524
imp 26525 89
all 26526
imp 26527 89
imp 26528 89
imp 26522 26529
imp 26530 89
= 127 26068
imp 26532 89
all 26533
imp 26534 89
imp 26535 89
imp 26067 26536
imp 26537 89
imp 26538 89
imp 26531 26539
imp 26540 89
imp 26541 89
imp 26516 26542
imp 26543 89
imp 26544 89
imp 26470 26545
imp 26546 89
imp 26547 89
imp 26463 26548
imp 26549 89
imp 26550 89
all 26551
imp 26552 89
spec 26448 5 2513
spec 26551 1 2513
= 263 3314
imp 26556 89
all 26557
imp 26558 89
= 263 3488
imp 26560 89
all 26561
imp 26562 89
* 51 320
s 26564
= 7 26565
imp 26566 89
all 26567
imp 26568 89
* 1 26565
+ 26570 5
= 318 26571
imp 26572 89
all 26573
imp 26574 89
imp 26575 89
imp 26569 26576
imp 26577 89
imp 26578 25036
imp 26563 26579
imp 26005 23735
imp 26158 26581
all 26582
spec 26583 0 2513
spec 26580 51 26584
spec 398 914 2513
mp 26559 26585 26586
mp 23914 26587 2513
mp 262 2513 26588
= 263 24118
imp 26590 89
all 26591
imp 26592 89
+ 24123 0
= 285 26594
imp 26595 89
all 26596
imp 26597 89
imp 26598 89
imp 26593 26599
imp 26600 89
= 7 24000
imp 26602 89
all 26603
imp 26604 89
+ 24005 5
= 292 26606
imp 26607 89
all 26608
imp 26609 89
imp 26610 89
imp 26605 26611
imp 26612 89
imp 26613 25098
imp 26563 26614
spec 26160 0 2513
spec 26615 0 26616
mp 26559 26617 26586
mp 26601 26618 2513
mp 278 2513 26619
= 17 1261
imp 26621 89
+ 325 1
= 26623 3088
imp 26624 89
all 26625
imp 26626 89
+ 24274 1
= 26628 3215
imp 26629 89
all 26630
imp 26631 89
* 24274 921
s 26633
= 7 26634
imp 26635 89
all 26636
imp 26637 89
* 1 26634
+ 26639 5
= 919 26640
imp 26641 89
all 26642
imp 26643 89
imp 26644 89
imp 26638 26645
imp 26646 89
= 7 24294
imp 26648 89
all 26649
imp 26650 89
+ 24299 5
= 320 26652
imp 26653 89
all 26654
imp 26655 89
imp 26656 89
imp 26651 26657
imp 26658 89
imp 26647 26659
imp 26632 26660
= 184 3090
imp 26662 89
all 26663
imp 26664 89
* 183 919
s 26666
= 7 26667
imp 26668 89
all 26669
imp 26670 89
* 1 26667
+ 26672 5
= 1261 26673
imp 26674 89
all 26675
imp 26676 89
imp 26677 89
imp 26671 26678
imp 26679 89
imp 26680 888
imp 26665 26681
all 26682
spec 26683 183 2513
spec 26661 20756 26684
= 26628 6
imp 26686 89
all 26687
imp 26688 89
imp 12435 26689
spec 190 183 2513
spec 26690 1261 26691
mp 3289 26692 2513
mp 26627 26685 26693
= 6233 24172
imp 26695 89
all 26696
imp 26697 89
+ 24177 6231
= 318 26699
imp 26700 89
all 26701
imp 26702 89
imp 26703 89
imp 26698 26704
imp 26705 89
imp 26706 89
imp 23944 26707
= 733 1512
imp 26709 89
all 26710
imp 26711 89
* 732 921
s 26713
= 280 26714
imp 26715 89
all 26716
imp 26717 89
* 1 26714
+ 26719 127
= 919 26720
imp 26721 89
all 26722
imp 26723 89
imp 26724 89
imp 26718 26725
imp 26726 89
= 7 24241
imp 26728 89
all 26729
imp 26730 89
+ 24246 5
= 914 26732
imp 26733 89
all 26734
imp 26735 89
imp 26736 89
imp 26731 26737
imp 26738 89
* 127 1448
+ 26740 1451
s 26741
+ 26742 1
= 26743 26634
imp 26744 89
all 26745
imp 26746 89
+ 26639 26741
= 919 26748
imp 26749 89
all 26750
imp 26751 89
imp 26752 89
imp 26747 26753
imp 26754 89
+ 127 1467
s 26756
+ 26757 1
= 26758 24276
imp 26759 89
all 26760
imp 26761 89
+ 24281 26756
= 914 26763
imp 26764 89
all 26765
imp 26766 89
imp 26767 89
imp 26762 26768
imp 26769 89
imp 26770 89
imp 26755 26771
imp 26772 89
imp 26739 26773
imp 26727 26774
imp 26712 26775
= 981 1450
imp 26777 89
all 26778
imp 26779 89
* 734 919
s 26781
= 184 26782
imp 26783 89
all 26784
imp 26785 89
* 1 26782
+ 26787 17
= 1261 26788
imp 26789 89
all 26790
imp 26791 89
imp 26792 89
imp 26786 26793
imp 26794 89
= 7 24319
imp 26796 89
all 26797
imp 26798 89
+ 24324 5
= 921 26800
imp 26801 89
all 26802
imp 26803 89
imp 26804 89
imp 26799 26805
imp 26806 89
* 24348 919
s 26808
= 6504 26809
imp 26810 89
all 26811
imp 26812 89
* 1 26809
+ 26814 6502
= 1261 26815
imp 26816 89
all 26817
imp 26818 89
imp 26819 89
imp 26813 26820
imp 26821 89
= 6339 24350
imp 26823 89
all 26824
imp 26825 89
+ 24355 6337
= 921 26827
imp 26828 89
all 26829
imp 26830 89
imp 26831 89
imp 26826 26832
imp 26833 89
imp 26834 89
imp 26822 26835
imp 26836 89
imp 26807 26837
imp 26795 26838
imp 26780 26839
all 26840
* 279 1261
s 26842
= 184 26843
imp 26844 89
all 26845
imp 26846 89
* 1 26843
+ 26848 17
= 1259 26849
imp 26850 89
all 26851
imp 26852 89
imp 26853 89
imp 26847 26854
imp 26855 89
= 7 24387
imp 26857 89
all 26858
imp 26859 89
+ 24392 5
= 919 26861
imp 26862 89
all 26863
imp 26864 89
imp 26865 89
imp 26860 26866
imp 26867 89
* 325 1261
s 26869
= 2597 26870
imp 26871 89
all 26872
imp 26873 89
* 1 26870
+ 26875 2595
= 1259 26876
imp 26877 89
all 26878
imp 26879 89
imp 26880 89
imp 26874 26881
imp 26882 89
= 2613 24414
imp 26884 89
all 26885
imp 26886 89
+ 24419 2611
= 919 26888
imp 26889 89
all 26890
imp 26891 89
imp 26892 89
imp 26887 26893
imp 26894 89
imp 26895 89
imp 26883 26896
imp 26897 89
imp 26868 26898
imp 26856 26899
imp 15021 26900
all 26901
all 26902
spec 26903 17 2513
spec 26841 5 26904
spec 26776 1 26905
mp 3289 26906 2513
all 26683
= 184 3217
imp 26909 89
all 26910
imp 26911 89
* 183 1261
s 26913
= 7 26914
imp 26915 89
all 26916
imp 26917 89
* 1 26914
+ 26919 5
= 1259 26920
imp 26921 89
all 26922
imp 26923 89
imp 26924 89
imp 26918 26925
imp 26926 89
imp 26927 26005
imp 26912 26928
all 26929
all 26930
= 733 3215
imp 26932 89
all 26933
imp 26934 89
= 7 26714
imp 26936 89
all 26937
imp 26938 89
+ 26719 5
= 919 26940
imp 26941 89
all 26942
imp 26943 89
imp 26944 89
imp 26939 26945
imp 26946 89
imp 24269 26947
imp 26935 26948
imp 26931 26949
= 184 3377
imp 26951 89
all 26952
imp 26953 89
* 183 1259
s 26955
= 7 26956
imp 26957 89
all 26958
imp 26959 89
* 1 26956
+ 26961 5
= 1512 26962
imp 26963 89
all 26964
imp 26965 89
imp 26966 89
imp 26960 26967
imp 26968 89
* 183 914
s 26970
= 7 26971
imp 26972 89
all 26973
imp 26974 89
* 1 26971
+ 26976 5
= 921 26977
imp 26978 89
all 26979
imp 26980 89
imp 26981 89
imp 26975 26982
imp 26983 89
imp 26969 26984
imp 26954 26985
all 26986
all 26987
imp 888 26680
imp 26665 26989
imp 26988 26990
all 26991
* 183 1512
s 26993
= 7 26994
imp 26995 89
all 26996
imp 26997 89
* 1 26994
+ 26999 5
= 1450 27000
imp 27001 89
all 27002
imp 27003 89
imp 27004 89
imp 26998 27005
imp 27006 89
* 183 921
s 27008
= 7 27009
imp 27010 89
all 27011
imp 27012 89
* 1 27009
+ 27014 5
= 919 27015
imp 27016 89
all 27017
imp 27018 89
imp 27019 89
imp 27013 27020
imp 27021 89
imp 27007 27022
imp 684 27023
all 27024
all 27025
imp 26005 26927
imp 896 27027
imp 27026 27028
all 27029
all 27030
* 183 1450
s 27032
= 7 27033
imp 27034 89
all 27035
imp 27036 89
* 1 27033
+ 27038 5
= 1448 27039
imp 27040 89
all 27041
imp 27042 89
imp 27043 89
imp 27037 27044
imp 27045 89
= 1261 692
imp 27047 89
all 27048
imp 27049 89
imp 27050 89
imp 690 27051
imp 27052 89
imp 27046 27053
imp 684 27054
all 27055
all 27056
= 921 802
imp 27058 89
all 27059
imp 27060 89
imp 27061 89
imp 800 27062
imp 27063 89
imp 27064 26969
imp 896 27065
imp 27057 27066
all 27067
all 27068
all 27069
* 183 1448
s 27071
= 7 27072
imp 27073 89
all 27074
imp 27075 89
* 1 27072
+ 27077 5
= 2593 27078
imp 27079 89
all 27080
imp 27081 89
imp 27082 89
imp 27076 27083
imp 27084 89
imp 27085 699
imp 684 27086
all 27087
all 27088
imp 903 27007
imp 896 27090
imp 27089 27091
all 27092
all 27093
all 27094
all 27095
= 2591 881
imp 27097 89
all 27098
imp 27099 89
imp 27100 89
imp 879 27101
imp 27102 89
imp 27103 699
imp 684 27104
all 27105
all 27106
= 1448 692
imp 27108 89
all 27109
imp 27110 89
imp 27111 89
imp 690 27112
imp 27113 89
imp 903 27114
imp 896 27115
imp 27107 27116
all 27117
all 27118
all 27119
all 27120
all 27121
spec 912 914 2513
spec 27122 318 27123
spec 27096 285 27124
spec 27070 308 27125
spec 27031 3106 27126
spec 26992 17 27127
spec 26950 5 27128
mp 26908 27129 2513
mp 14881 27130 2513
mp 301 27131 2513
mp 23929 26907 27132
imp 26984 699
imp 26665 27134
all 27135
all 27136
imp 27022 856
imp 26912 27138
all 27139
all 27140
* 732 308
s 27142
= 7 27143
imp 27144 89
all 27145
imp 27146 89
* 1 27143
+ 27148 5
= 285 27149
imp 27150 89
all 27151
imp 27152 89
imp 27153 89
imp 27147 27154
imp 27155 89
imp 27156 26739
imp 26935 27157
imp 27141 27158
imp 26954 26681
all 27160
all 27161
imp 699 26984
imp 26665 27163
imp 27162 27164
all 27165
imp 684 26928
all 27167
all 27168
imp 856 27022
imp 896 27170
imp 27169 27171
all 27172
all 27173
= 921 692
imp 27175 89
all 27176
imp 27177 89
imp 27178 89
imp 690 27179
imp 27180 89
imp 26969 27181
imp 684 27182
all 27183
all 27184
= 318 802
imp 27186 89
all 27187
imp 27188 89
imp 27189 89
imp 800 27190
imp 27191 89
imp 27192 26680
imp 896 27193
imp 27185 27194
all 27195
all 27196
all 27197
imp 27007 699
imp 684 27199
all 27200
all 27201
imp 903 26927
imp 896 27203
imp 27202 27204
all 27205
all 27206
all 27207
all 27208
= 1448 881
imp 27210 89
all 27211
imp 27212 89
imp 27213 89
imp 879 27214
imp 27215 89
imp 27216 699
imp 684 27217
all 27218
all 27219
= 1512 692
imp 27221 89
all 27222
imp 27223 89
imp 27224 89
imp 690 27225
imp 27226 89
imp 903 27227
imp 896 27228
imp 27220 27229
all 27230
all 27231
all 27232
all 27233
all 27234
spec 912 320 2513
spec 27235 292 27236
spec 27209 142 27237
spec 27198 127 27238
spec 27174 3106 27239
spec 27166 17 27240
spec 27159 1 27241
mp 27137 27242 2513
mp 14881 27243 2513
mp 317 27244 2513
mp 24601 27133 27245
mp 23944 2513 2513
intro 27247
intro 27248
mp 26708 27246 27249
intro 27250
dne 27251
mp 23944 26694 27252
mp 6229 2513 27253
= 7 24276
imp 27255 89
all 27256
imp 27257 89
+ 24281 5
= 914 27259
imp 27260 89
all 27261
imp 27262 89
imp 27263 89
imp 27258 27264
imp 27265 89
* 24274 308
s 27267
= 7 27268
imp 27269 89
all 27270
imp 27271 89
* 1 27268
+ 27273 5
= 285 27274
imp 27275 89
all 27276
imp 27277 89
imp 27278 89
imp 27272 27279
imp 27280 89
imp 27266 27281
imp 26632 27282
spec 27136 183 2513
spec 27283 20299 27284
mp 26627 27285 26693
mp 26706 2513 2513
intro 27287
intro 27288
mp 26708 27246 27289
intro 27290
dne 27291
mp 26706 27286 27292
mp 6245 27254 27293
intro 27294
intro 27295
= 128 1259
imp 27297 89
all 27298
imp 27299 89
imp 12276 12435
imp 794 27301
spec 225 17 2513
spec 27302 1261 27303
imp 12459 794
spec 430 17 2513
spec 27305 1261 27306
mp 14881 27307 2513
mp 27300 27304 27308
mp 26622 27309 2513
mp 3289 27296 27310
mp 6248 2513 27311
intro 27312
* 1450 17
+ 26740 27314
s 27315
+ 27316 1
s 6
* 27318 292
s 27319
= 27317 27320
imp 27321 89
all 27322
imp 27323 89
* 1 27320
+ 27325 27315
= 320 27326
imp 27327 89
all 27328
imp 27329 89
imp 27330 89
imp 27324 27331
imp 27332 89
+ 127 1449
s 27334
+ 27335 1
* 27318 308
s 27337
= 27336 27338
imp 27339 89
all 27340
imp 27341 89
* 1 27338
+ 27343 27334
= 285 27344
imp 27345 89
all 27346
imp 27347 89
imp 27348 89
imp 27342 27349
imp 27350 89
imp 27351 89
imp 27333 27352
imp 27353 89
subst 1922 17 1261 2513 7854
+ 1467 27314
s 27356
+ 27357 1
* 26283 292
s 27359
= 27358 27360
imp 27361 89
all 27362
imp 27363 89
* 1 27360
+ 27365 27356
= 320 27366
imp 27367 89
all 27368
imp 27369 89
imp 27370 89
imp 27364 27371
imp 27372 89
+ 5 1449
s 27374
+ 27375 1
* 26283 308
s 27377
= 27376 27378
imp 27379 89
all 27380
imp 27381 89
* 1 27378
+ 27383 27374
= 285 27384
imp 27385 89
all 27386
imp 27387 89
imp 27388 89
imp 27382 27389
imp 27390 89
imp 27391 89
imp 27373 27392
imp 27393 89
* 3088 285
s 27395
= 184 27396
imp 27397 89
all 27398
imp 27399 89
* 1 27396
+ 27401 17
= 292 27402
imp 27403 89
all 27404
imp 27405 89
imp 27406 89
imp 27400 27407
imp 27408 89
= 3107 27396
imp 27410 89
all 27411
imp 27412 89
+ 27401 1261
= 292 27414
imp 27415 89
all 27416
imp 27417 89
imp 27418 89
imp 27413 27419
imp 27420 89
* 3215 292
s 27422
= 3089 27423
imp 27424 89
all 27425
imp 27426 89
* 1 27423
+ 27428 1259
= 320 27429
imp 27430 89
all 27431
imp 27432 89
imp 27433 89
imp 27427 27434
imp 27435 89
= 7 27423
imp 27437 89
all 27438
imp 27439 89
+ 27428 5
= 320 27441
imp 27442 89
all 27443
imp 27444 89
imp 27445 89
imp 27440 27446
imp 27447 89
= 1261 1
imp 27448 27449
imp 27436 27450
* 3090 320
s 27452
= 184 27453
imp 27454 89
all 27455
imp 27456 89
* 1 27453
+ 27458 17
= 318 27459
imp 27460 89
all 27461
imp 27462 89
imp 27463 89
imp 27457 27464
imp 27465 89
= 7 27453
imp 27467 89
all 27468
imp 27469 89
+ 27458 5
= 318 27471
imp 27472 89
all 27473
imp 27474 89
imp 27475 89
imp 27470 27476
imp 27477 89
imp 27478 119
imp 27466 27479
all 27480
imp 24412 119
imp 24035 27482
all 27483
all 27484
= 921 635
imp 27486 89
all 27487
imp 27488 89
imp 27489 89
imp 634 27490
imp 27491 89
= 921 310
imp 27493 89
all 27494
imp 27495 89
imp 27496 89
imp 307 27497
imp 27498 89
imp 27499 119
imp 27492 27500
all 27501
all 27502
all 27503
spec 789 285 2513
spec 27504 308 27505
spec 27485 1261 27506
spec 27481 919 27507
spec 27451 5 27508
* 3088 914
s 27510
= 3107 27511
imp 27512 89
all 27513
imp 27514 89
* 1 27511
+ 27516 1261
= 921 27517
imp 27518 89
all 27519
imp 27520 89
imp 27521 89
imp 27515 27522
imp 27523 89
= 3089 3088
imp 27525 89
all 27526
imp 27527 89
= 3216 3215
imp 27529 89
all 27530
imp 27531 89
* 3215 921
s 27533
= 7 27534
imp 27535 89
all 27536
imp 27537 89
* 1 27534
+ 27539 5
= 919 27540
imp 27541 89
all 27542
imp 27543 89
imp 27544 89
imp 27538 27545
imp 27546 89
imp 27547 27448
imp 27532 27548
spec 26683 1261 2513
spec 27549 919 27550
spec 107 3106 2513
mp 27528 27551 27552
mp 27524 27553 2513
mp 27421 27509 27554
* 6 292
s 27556
= 280 27557
imp 27558 89
all 27559
imp 27560 89
* 1 27557
+ 27562 127
= 320 27563
imp 27564 89
all 27565
imp 27566 89
imp 27567 89
imp 27561 27568
imp 27569 89
subst 27570 17 1261 2513 2513
mp 27409 27555 27571
+ 26279 1451
s 27573
+ 27574 1
= 27575 27360
imp 27576 89
all 27577
imp 27578 89
+ 27365 27573
= 320 27580
imp 27581 89
all 27582
imp 27583 89
imp 27584 89
imp 27579 27585
imp 27586 89
+ 1259 1467
s 27588
+ 27589 1
= 27590 27378
imp 27591 89
all 27592
imp 27593 89
+ 27383 27588
= 285 27595
imp 27596 89
all 27597
imp 27598 89
imp 27599 89
imp 27594 27600
imp 27601 89
imp 27602 89
imp 27587 27603
imp 27604 89
* 3088 142
s 27606
= 7 27607
imp 27608 89
all 27609
imp 27610 89
* 1 27607
+ 27612 5
= 308 27613
imp 27614 89
all 27615
imp 27616 89
imp 27617 89
imp 27611 27618
imp 27619 89
= 4951 27607
imp 27621 89
all 27622
imp 27623 89
+ 27612 919
= 308 27625
imp 27626 89
all 27627
imp 27628 89
imp 27629 89
imp 27624 27630
imp 27631 89
* 3215 308
s 27633
= 3107 27634
imp 27635 89
all 27636
imp 27637 89
* 1 27634
+ 27639 1261
= 285 27640
imp 27641 89
all 27642
imp 27643 89
imp 27644 89
imp 27638 27645
imp 27646 89
= 7 27634
imp 27648 89
all 27649
imp 27650 89
+ 27639 5
= 285 27652
imp 27653 89
all 27654
imp 27655 89
imp 27656 89
imp 27651 27657
imp 27658 89
= 919 1
imp 27659 27660
imp 27647 27661
* 3090 285
s 27663
= 184 27664
imp 27665 89
all 27666
imp 27667 89
* 1 27664
+ 27669 17
= 292 27670
imp 27671 89
all 27672
imp 27673 89
imp 27674 89
imp 27668 27675
imp 27676 89
= 7 27664
imp 27678 89
all 27679
imp 27680 89
+ 27669 5
= 292 27682
imp 27683 89
all 27684
imp 27685 89
imp 27686 89
imp 27681 27687
imp 27688 89
imp 27689 119
imp 27677 27690
all 27691
= 7 26472
imp 27693 89
all 27694
imp 27695 89
+ 26477 5
= 320 27697
imp 27698 89
all 27699
imp 27700 89
imp 27701 89
imp 27696 27702
imp 27703 89
imp 27704 119
imp 26485 27705
all 27706
all 27707
= 318 635
imp 27709 89
all 27710
imp 27711 89
imp 27712 89
imp 634 27713
imp 27714 89
= 318 310
imp 27716 89
all 27717
imp 27718 89
imp 27719 89
imp 307 27720
imp 27721 89
imp 27722 119
imp 27715 27723
all 27724
all 27725
all 27726
spec 789 142 2513
spec 27727 127 27728
spec 27708 1261 27729
spec 27692 921 27730
spec 27662 1 27731
* 3088 320
s 27733
= 4951 27734
imp 27735 89
all 27736
imp 27737 89
* 1 27734
+ 27739 919
= 318 27740
imp 27741 89
all 27742
imp 27743 89
imp 27744 89
imp 27738 27745
imp 27746 89
* 3215 318
s 27748
= 7 27749
imp 27750 89
all 27751
imp 27752 89
* 1 27749
+ 27754 5
= 914 27755
imp 27756 89
all 27757
imp 27758 89
imp 27759 89
imp 27753 27760
imp 27761 89
imp 27762 27659
imp 27532 27763
spec 27136 1261 2513
spec 27764 921 27765
mp 27528 27766 27552
mp 27747 27767 2513
mp 27632 27732 27768
s 12559
= 184 27770
imp 27771 89
all 27772
imp 27773 89
* 1 27770
+ 27775 17
= 285 27776
imp 27777 89
all 27778
imp 27779 89
imp 27780 89
imp 27774 27781
imp 27782 89
subst 27783 17 1261 2513 2513
mp 27620 27769 27784
* 26212 142
s 27786
= 26231 27787
imp 27788 89
all 27789
imp 27790 89
* 1 27787
+ 27792 26229
= 308 27793
imp 27794 89
all 27795
imp 27796 89
imp 27797 89
imp 27791 27798
imp 27799 89
* 26212 285
s 27801
= 26211 27802
imp 27803 89
all 27804
imp 27805 89
* 1 27802
+ 27807 26209
= 292 27808
imp 27809 89
all 27810
imp 27811 89
imp 27812 89
imp 27806 27813
imp 27814 89
mp 27815 2513 2513
mp 27800 27816 2513
intro 27817
subst 27605 921 1 27785 27818
subst 27394 919 5 27572 27819
subst 27354 1261 17 27355 27820
mp 6248 2513 27821
intro 27822
mp 26622 27313 27823
intro 27824
dne 27825
intro 27826
intro 27827
intro 27828
gen 27829
gen 27830
gen 27831
mp 14885 2513 27832
mp 25894 2513 2513
mp 25909 27834 2513
intro 27835
mp 25912 27833 27836
intro 27837
mp 25915 26620 27838
intro 27839
mp 25918 26589 27840
intro 27841
mp 25921 26555 27842
intro 27843
mp 26553 26554 27844
intro 27845
mp 26450 26451 27846
intro 27847
mp 26397 26398 27848
intro 27849
intro 27850
mp 26161 2513 2513
intro 27852
intro 27853
mp 26163 2513 27854
intro 27855
dne 27856
mp 26161 27851 27857
intro 27858
mp 25909 2513 2513
intro 27860
intro 27861
mp 26163 2513 27862
intro 27863
dne 27864
mp 25909 27859 27865
intro 27866
mp 26164 27867 2513
mp 26341 2513 27868
intro 27869
gen 27870
mp 26166 2513 27871
intro 27872
dne 27873
mp 26270 2513 27874
intro 27875
gen 27876
mp 26169 26199 27877
intro 27878
dne 27879
intro 27880
mp 25952 2513 2513
intro 27882
intro 27883
mp 25954 2513 27884
intro 27885
dne 27886
mp 25952 27881 27887
intro 27888
mp 25945 2513 2513
intro 27890
intro 27891
mp 25954 2513 27892
intro 27893
dne 27894
mp 25945 27889 27895
intro 27896
mp 25955 27897 2513
mp 26154 2513 27898
intro 27899
gen 27900
mp 25957 2513 27901
intro 27902
dne 27903
mp 26099 2513 27904
intro 27905
gen 27906
mp 25960 26045 27907
intro 27908
dne 27909
intro 27910
mp 996 2513 2513
intro 27912
intro 27913
mp 998 2513 27914
intro 27915
dne 27916
mp 996 27911 27917
intro 27918
mp 980 2513 2513
intro 27920
intro 27921
mp 998 2513 27922
intro 27923
dne 27924
mp 980 27919 27925
intro 27926
mp 999 2513 2513
intro 27928
intro 27929
mp 1001 2513 27930
intro 27931
dne 27932
mp 999 27927 27933
intro 27934
mp 962 2513 2513
intro 27936
intro 27937
mp 1001 2513 27938
intro 27939
dne 27940
mp 962 27935 27941
intro 27942
mp 1002 2513 2513
intro 27944
intro 27945
mp 1004 2513 27946
intro 27947
dne 27948
mp 1002 27943 27949
intro 27950
mp 1004 2513 24947
intro 27952
dne 27953
mp 278 27951 27954
intro 27955
mp 1005 2513 2513
intro 27957
intro 27958
mp 1007 2513 27959
intro 27960
dne 27961
mp 1005 27956 27962
intro 27963
mp 1007 2513 24963
intro 27965
dne 27966
mp 262 27964 27967
intro 27968
mp 1008 27969 2513
mp 25933 2513 27970
intro 27971
gen 27972
mp 1010 2513 27973
intro 27974
dne 27975
mp 25879 2513 27976
intro 27977
gen 27978
mp 1013 2513 27979
intro 27980
dne 27981
mp 25824 2513 27982
intro 27983
gen 27984
mp 1016 2513 27985
intro 27986
dne 27987
mp 25768 2513 27988
intro 27989
gen 27990
mp 1019 2513 27991
intro 27992
dne 27993
intro 27994
gen 27995
gen 27996
gen 27997
gen 27998
gen 27999
mp 1099 25728 28000
intro 28001
imp 27704 89
all 28003
imp 888 89
all 28005
imp 28006 89
= 914 495
imp 28008 89
all 28009
imp 28010 89
imp 28011 89
imp 484 28012
imp 28013 89
imp 28014 89
all 28015
imp 28016 89
all 28017
spec 512 285 2513
spec 28018 308 28019
spec 28007 5 28020
* 732 320
s 28022
= 7 28023
imp 28024 89
all 28025
imp 28026 89
* 1 28023
+ 28028 5
= 318 28029
imp 28030 89
all 28031
imp 28032 89
imp 28033 89
imp 28027 28034
imp 28035 89
= 184 560
imp 28037 89
all 28038
imp 28039 89
* 1 560
+ 28041 17
= 285 28042
imp 28043 89
all 28044
imp 28045 89
imp 28046 89
imp 28040 28047
imp 28048 89
= 7 560
imp 28050 89
all 28051
imp 28052 89
+ 28041 5
= 285 28054
imp 28055 89
all 28056
imp 28057 89
imp 28058 89
imp 28053 28059
imp 28060 89
* 732 285
s 28062
= 184 28063
imp 28064 89
all 28065
imp 28066 89
* 1 28063
+ 28068 17
= 292 28069
imp 28070 89
all 28071
imp 28072 89
imp 28073 89
imp 28067 28074
imp 28075 89
= 7 28063
imp 28077 89
all 28078
imp 28079 89
+ 28068 5
= 292 28081
imp 28082 89
all 28083
imp 28084 89
imp 28085 89
imp 28080 28086
imp 28087 89
imp 28088 119
imp 28076 28089
* 734 292
s 28091
= 184 28092
imp 28093 89
all 28094
imp 28095 89
* 1 28092
+ 28097 17
= 320 28098
imp 28099 89
all 28100
imp 28101 89
imp 28102 89
imp 28096 28103
imp 28104 89
= 7 28092
imp 28106 89
all 28107
imp 28108 89
+ 28097 5
= 320 28110
imp 28111 89
all 28112
imp 28113 89
imp 28114 89
imp 28109 28115
imp 28116 89
imp 28117 119
imp 28105 28118
all 28119
spec 24605 17 24626
spec 28120 1 28121
spec 28090 5 28122
= 280 142
imp 28124 89
all 28125
imp 28126 89
= 733 308
imp 28128 89
all 28129
imp 28130 89
imp 28036 28088
imp 28131 28132
imp 26005 856
imp 841 28134
all 28135
spec 28136 17 2513
spec 28133 1 28137
mp 28127 28138 2513
mp 27704 28139 2513
mp 28061 28123 28140
mp 28049 28141 2513
subst 28036 1 5 28142 2513
mp 26485 2513 28143
intro 28144
gen 28145
mp 28004 28021 28146
intro 28147
dne 28148
intro 28149
intro 28150
intro 28151
gen 28152
gen 28153
gen 28154
gen 28155
gen 28156
gen 28157
gen 28158
mp 913 28002 28159
intro 28160
imp 540 446
imp 407 28162
all 28163
= 16626 5
imp 28165 89
all 28166
imp 28167 89
imp 28168 89
imp 28164 28169
imp 28170 89
imp 28171 89
imp 407 28172
imp 28173 89
imp 28174 89
all 28175
+ 285 127
+ 28177 1
= 28178 5
imp 28179 89
all 28180
imp 28181 89
imp 28182 89
imp 449 28183
imp 28184 89
imp 28185 89
imp 407 28186
imp 28187 89
imp 28188 89
all 28189
imp 28190 89
spec 459 128 2513
spec 28191 5 28192
= 733 5851
imp 28194 89
all 28195
imp 28196 89
+ 5856 142
= 17 28198
imp 28199 89
all 28200
imp 28201 89
imp 28202 89
imp 28197 28203
imp 28204 89
imp 11703 25977
all 28206
all 28207
imp 28208 89
imp 28205 28209
imp 28210 89
imp 28211 89
all 28212
imp 28213 89
imp 28214 89
all 28215
imp 28216 89
imp 856 809
imp 841 28218
all 28219
all 28220
imp 28221 89
all 28222
= 8 308
imp 28224 89
all 28225
imp 28226 89
imp 28227 446
imp 407 28228
all 28229
imp 888 809
imp 11703 28231
all 28232
all 28233
imp 28234 89
all 28235
imp 28236 89
imp 5925 28237
imp 28230 28238
imp 407 28239
imp 26005 809
imp 684 28241
all 28242
all 28243
imp 28244 89
all 28245
imp 28246 89
imp 6025 28247
imp 449 28248
imp 407 28249
all 28250
imp 27181 809
imp 684 28252
all 28253
all 28254
imp 28255 89
all 28256
imp 28257 89
imp 15837 28258
imp 449 28259
imp 407 28260
all 28261
all 28262
spec 822 142 2513
spec 28263 127 28264
spec 28251 17 28265
spec 28240 1 28266
mp 407 28267 2513
mp 28164 28268 2513
= 5912 16625
imp 28270 89
all 28271
imp 28272 89
= 5921 28177
imp 28274 89
all 28275
imp 28276 89
imp 28182 5925
imp 28277 28278
= 6021 17
imp 28280 89
all 28281
imp 28282 89
imp 123 6025
imp 28283 28284
all 28285
spec 140 142 2513
spec 28286 9885 28287
spec 28279 1 28288
= 9885 9885
spec 28271 5 2513
refl 9885
law 28292
mp 28290 28291 28293
intro 28294
mp 28273 28289 28295
mp 28168 28296 2513
mp 5916 28269 28297
* 963 5
s 28299
= 981 28300
imp 28301 89
all 28302
imp 28303 89
* 1 28300
+ 28305 308
= 17 28306
imp 28307 89
all 28308
imp 28309 89
imp 28310 89
imp 28304 28311
imp 28312 89
= 184 320
imp 28314 89
all 28315
imp 28316 89
imp 28317 26006
all 28318
all 28319
imp 28320 89
imp 28313 28321
imp 28322 89
imp 28323 89
all 28324
imp 28325 89
imp 28326 89
all 28327
imp 28328 89
= 733 5836
imp 28330 89
all 28331
imp 28332 89
+ 5841 142
= 5 28334
imp 28335 89
all 28336
imp 28337 89
imp 28338 89
imp 28333 28339
imp 28340 89
= 142 23728
imp 28342 89
all 28343
imp 28344 89
imp 28345 89
imp 23726 28346
imp 28347 89
= 127 23728
imp 28349 89
all 28350
imp 28351 89
imp 28352 89
imp 23726 28353
imp 28354 89
imp 28348 28355
imp 11703 28356
all 28357
all 28358
imp 28359 89
imp 28341 28360
imp 28361 89
imp 28362 89
all 28363
imp 28227 592
imp 407 28365
all 28366
imp 12483 670
imp 407 28368
all 28369
* 963 142
s 28371
= 184 28372
imp 28373 89
all 28374
imp 28375 89
* 1 28372
+ 28377 17
= 5 28378
imp 28379 89
all 28380
imp 28381 89
imp 28382 89
imp 28376 28383
imp 28384 89
= 308 692
imp 28386 89
all 28387
imp 28388 89
imp 28389 89
imp 690 28390
imp 28391 89
imp 28392 706
imp 28317 28393
all 28394
all 28395
imp 28396 89
imp 28385 28397
imp 28398 89
imp 28399 89
all 28400
imp 28401 89
imp 442 28402
imp 28370 28403
imp 666 28404
imp 442 544
imp 407 28406
all 28407
= 5 28042
imp 28409 89
all 28410
imp 28411 89
imp 28412 89
imp 28040 28413
imp 28414 89
= 285 849
imp 28416 89
all 28417
imp 28418 89
imp 28419 89
imp 847 28420
imp 28421 89
= 127 849
imp 28423 89
all 28424
imp 28425 89
imp 28426 89
imp 847 28427
imp 28428 89
imp 28422 28429
imp 684 28430
all 28431
all 28432
imp 28433 89
imp 28415 28434
imp 28435 89
imp 28436 89
all 28437
imp 28438 89
imp 540 28439
imp 28408 28440
imp 536 28441
all 28442
spec 722 1 2513
spec 721 5 28444
spec 28443 127 28445
spec 28405 17 28446
mp 403 28447 2513
mp 28367 28448 2513
= 28178 17
imp 28450 89
all 28451
imp 28452 89
= 128 28177
imp 28454 89
all 28455
imp 28456 89
+ 292 142
= 143 28458
imp 28459 89
all 28460
imp 28461 89
+ 28458 1
= 28463 5
imp 28464 89
all 28465
imp 28466 89
imp 28467 794
imp 28462 28468
spec 14657 16625 14658
spec 28469 5 28470
+ 17 308
= 28472 16625
spec 28455 308 2513
spec 9607 308 9608
mp 28473 28474 28475
intro 28476
mp 28457 28471 28477
mp 28453 28478 2513
mp 132 28449 28479
= 964 983
imp 28481 89
all 28482
imp 28483 89
+ 988 285
= 17 28485
imp 28486 89
all 28487
imp 28488 89
imp 28489 89
imp 28484 28490
imp 28491 89
= 184 318
imp 28493 89
all 28494
imp 28495 89
imp 26984 502
imp 28496 28497
all 28498
all 28499
imp 28500 89
imp 28492 28501
imp 28502 89
imp 28503 89
all 28504
imp 28505 89
imp 28506 89
all 28507
imp 28508 89
spec 28507 1 2513
imp 888 28355
imp 11703 28511
all 28512
all 28513
imp 28514 89
imp 28341 28515
imp 28516 89
spec 28324 17 2513
mp 28341 2513 2513
= 308 24163
imp 28520 89
all 28521
imp 28522 89
imp 28523 89
imp 24162 28524
imp 28525 89
= 142 24163
imp 28527 89
all 28528
imp 28529 89
imp 28530 89
imp 24162 28531
imp 28532 89
imp 28526 28533
imp 5830 28534
= 308 849
imp 28536 89
all 28537
imp 28538 89
imp 28539 89
imp 847 28540
imp 28541 89
imp 28422 28542
imp 28496 28543
all 28544
spec 28545 5 2513
spec 28535 1 28546
mp 11703 28547 2513
imp 24412 28526
imp 5830 28549
imp 26984 28422
imp 28496 28551
all 28552
spec 28553 5 2513
spec 28550 1 28554
mp 11703 28555 2513
mp 888 28556 2513
mp 28348 28548 28557
intro 28558
intro 28559
gen 28560
gen 28561
mp 28514 28519 28562
intro 28563
mp 28517 28518 28564
intro 28565
mp 28326 28510 28566
intro 28567
intro 28568
mp 28359 2513 2513
intro 28570
intro 28571
mp 28361 2513 28572
intro 28573
dne 28574
mp 28359 28569 28575
intro 28576
intro 28519
intro 28578
mp 28361 2513 28579
intro 28580
dne 28581
mp 28341 28577 28582
intro 28583
mp 28362 28584 2513
mp 28509 2513 28585
intro 28586
gen 28587
mp 28364 28480 28588
intro 28589
dne 28590
mp 28329 2513 28591
intro 28592
gen 28593
mp 28223 28298 28594
intro 28595
dne 28596
intro 28597
mp 28168 2513 2513
intro 28599
intro 28600
mp 28170 2513 28601
intro 28602
dne 28603
mp 28168 28598 28604
intro 28605
mp 28164 2513 2513
intro 28607
intro 28608
mp 28170 2513 28609
intro 28610
dne 28611
mp 28164 28606 28612
intro 28613
mp 28171 2513 2513
intro 28615
intro 28616
mp 28173 2513 28617
intro 28618
dne 28619
mp 28171 28614 28620
intro 28621
mp 407 2513 2513
intro 28623
intro 28624
mp 28173 2513 28625
intro 28626
dne 28627
mp 407 28622 28628
intro 28629
mp 28174 28630 2513
mp 28217 2513 28631
intro 28632
gen 28633
mp 28176 28193 28634
intro 28635
dne 28636
gen 28637
gen 28638
gen 28639
gen 28640
mp 873 28161 28641
intro 28642
imp 856 28355
imp 2185 28644
all 28645
all 28646
imp 28647 89
all 28648
imp 28649 89
imp 442 28650
all 28651
spec 28651 5 2513
mp 11463 28653 11489
intro 28654
= 184 732
imp 28656 89
all 28657
imp 28658 89
imp 28659 28644
all 28660
all 28661
imp 28662 89
all 28663
imp 28664 89
imp 599 28665
imp 28651 28666
all 28667
= 2 17
imp 28669 89
all 28670
imp 28671 89
= 184 0
imp 28673 89
all 28674
imp 28675 89
imp 28676 810
all 28677
all 28678
imp 28679 89
all 28680
imp 28681 89
imp 28672 28682
ind 28651
= 0 495
imp 28685 89
all 28686
imp 28687 89
imp 28688 89
imp 484 28689
imp 28690 89
imp 23735 28691
imp 28676 28692
all 28693
all 28694
spec 28680 0 2513
= 184 17
imp 28697 89
all 28698
imp 28699 89
spec 196 5 2513
imp 112 1882
imp 284 28702
spec 16528 0 16530
spec 28703 5 28704
mp 28676 28705 2513
spec 112 5 2513
mp 28672 28706 28707
mp 28700 28701 28708
intro 28709
dne 28710
intro 28711
intro 28712
gen 28713
gen 28714
mp 28695 28696 28715
intro 28716
intro 28717
mp 28683 28684 28718
mp 442 2513 2513
= 184 734
imp 28721 89
all 28722
imp 28723 89
imp 888 706
imp 28724 28725
all 28726
all 28727
imp 28728 89
all 28729
imp 28730 89
imp 24170 89
all 28732
imp 856 89
all 28734
imp 28735 89
= 318 495
imp 28737 89
all 28738
imp 28739 89
imp 28740 89
imp 484 28741
imp 28742 89
imp 28743 89
all 28744
imp 28745 89
all 28746
spec 512 308 2513
spec 28747 142 28748
spec 28736 5 28749
= 184 963
imp 28751 89
all 28752
imp 28753 89
imp 26005 28429
imp 28754 28755
all 28756
all 28757
imp 28758 89
all 28759
imp 28760 89
= 184 27143
imp 28762 89
all 28763
imp 28764 89
+ 27148 17
= 5 28766
imp 28767 89
all 28768
imp 28769 89
imp 28770 89
imp 28765 28771
imp 28772 89
imp 28542 28429
imp 841 28774
all 28775
all 28776
imp 28777 89
imp 28773 28778
imp 28779 89
imp 28780 89
all 28781
imp 28227 2252
imp 407 28783
all 28784
* 734 285
s 28786
= 184 28787
imp 28788 89
all 28789
imp 28790 89
* 1 28787
+ 28792 17
= 5 28793
imp 28794 89
all 28795
imp 28796 89
imp 28797 89
imp 28791 28798
imp 28799 89
= 285 881
imp 28801 89
all 28802
imp 28803 89
imp 28804 89
imp 879 28805
imp 28806 89
= 127 881
imp 28808 89
all 28809
imp 28810 89
imp 28811 89
imp 879 28812
imp 28813 89
imp 28807 28814
imp 11703 28815
all 28816
all 28817
imp 28818 89
imp 28800 28819
imp 28820 89
imp 28821 89
all 28822
imp 28823 89
imp 28227 28824
imp 28785 28825
imp 5920 28826
imp 442 4190
imp 407 28828
all 28829
= 5 26478
imp 28831 89
all 28832
imp 28833 89
imp 28834 89
imp 26476 28835
imp 28836 89
= 292 25998
imp 28838 89
all 28839
imp 28840 89
imp 28841 89
imp 25996 28842
imp 28843 89
= 127 25998
imp 28845 89
all 28846
imp 28847 89
imp 28848 89
imp 25996 28849
imp 28850 89
imp 28844 28851
imp 684 28852
all 28853
all 28854
imp 28855 89
imp 28837 28856
imp 28857 89
imp 28858 89
all 28859
imp 28860 89
imp 12483 28861
imp 28830 28862
imp 2541 28863
all 28864
= 320 692
imp 28866 89
all 28867
imp 28868 89
imp 28869 89
imp 690 28870
imp 28871 89
imp 28872 706
imp 684 28873
all 28874
all 28875
imp 28876 89
imp 680 28877
imp 28878 89
imp 28879 89
all 28880
imp 28881 89
imp 442 28882
imp 673 28883
imp 666 28884
all 28885
all 28886
spec 722 5 2513
spec 28887 127 28888
spec 28865 17 28889
spec 28827 1 28890
mp 536 28891 2513
= 8 292
imp 28893 89
all 28894
imp 28895 89
imp 28896 2252
imp 407 28897
spec 28898 1 2513
mp 407 28899 2513
= 143 285
imp 28901 89
all 28902
imp 28903 89
imp 5916 123
imp 11569 28905
spec 139 127 15994
spec 28906 308 28907
mp 540 28908 2513
mp 28904 28909 2513
mp 12483 28900 28910
intro 28911
intro 28912
gen 28913
mp 547 28892 28914
= 6021 142
imp 28916 89
all 28917
imp 28918 89
= 25 320
imp 28920 89
all 28921
imp 28922 89
imp 15837 123
imp 28923 28924
spec 139 285 15994
spec 28925 127 28926
= 8 320
imp 28928 89
all 28929
imp 28930 89
imp 24269 28931
= 8 318
imp 28933 89
all 28934
imp 28935 89
imp 888 28936
all 28937
= 8 914
imp 28939 89
all 28940
imp 28941 89
imp 28014 28942
all 28943
all 28944
spec 727 285 2513
spec 28945 308 28946
spec 28938 17 28947
spec 28932 1 28948
mp 24170 28949 2513
mp 28896 28927 28950
mp 28919 28951 2513
mp 540 28915 28952
= 184 965
imp 28954 89
all 28955
imp 28956 89
imp 26984 28814
imp 28957 28958
all 28959
all 28960
imp 28961 89
all 28962
imp 28963 89
spec 28962 1 2513
imp 19665 89
= 280 292
imp 28967 89
all 28968
imp 28969 89
= 285 24594
imp 28971 89
all 28972
imp 28973 89
imp 28974 89
imp 24593 28975
imp 28976 89
= 142 24594
imp 28978 89
all 28979
imp 28980 89
imp 28981 89
imp 24593 28982
imp 28983 89
imp 28977 28984
imp 28970 28985
= 308 25998
imp 28987 89
all 28988
imp 28989 89
imp 28990 89
imp 25996 28991
imp 28992 89
imp 28844 28993
imp 28317 28994
all 28995
spec 28996 5 2513
spec 28986 1 28997
mp 841 28998 2513
= 7 23916
imp 29000 89
all 29001
imp 29002 89
+ 23921 5
= 921 29004
imp 29005 89
all 29006
imp 29007 89
imp 29008 89
imp 29003 29009
imp 29010 89
imp 29011 28977
imp 28970 29012
imp 27022 28844
imp 28317 29014
all 29015
spec 29016 5 2513
spec 29013 1 29017
mp 841 29018 2513
mp 26005 29019 2513
mp 28542 28999 29020
intro 29021
imp 1436 1882
imp 136 29023
spec 225 5 2513
spec 29024 308 29025
= 280 6
imp 29027 89
all 29028
imp 29029 89
imp 29030 136
spec 430 5 2513
spec 29031 308 29032
mp 28754 29033 2513
mp 11574 29026 29034
mp 28966 29035 2513
mp 841 29022 29036
mp 28429 2513 29037
intro 29038
* 6 320
s 29040
= 184 29041
imp 29042 89
all 29043
imp 29044 89
* 1 29041
+ 29046 17
= 142 29047
imp 29048 89
all 29049
imp 29050 89
imp 29051 89
imp 29045 29052
imp 29053 89
subst 1942 5 308 2513 8440
* 963 318
s 29056
= 7 29057
imp 29058 89
all 29059
imp 29060 89
* 1 29057
+ 29062 5
= 914 29063
imp 29064 89
all 29065
imp 29066 89
imp 29067 89
imp 29061 29068
imp 29069 89
* 965 320
s 29071
= 7 29072
imp 29073 89
all 29074
imp 29075 89
* 1 29072
+ 29077 5
= 142 29078
imp 29079 89
all 29080
imp 29081 89
imp 29082 89
imp 29076 29083
imp 29084 89
= 733 29057
imp 29086 89
all 29087
imp 29088 89
+ 29062 142
= 914 29090
imp 29091 89
all 29092
imp 29093 89
imp 29094 89
imp 29089 29095
imp 29096 89
* 965 914
s 29098
= 981 29099
imp 29100 89
all 29101
imp 29102 89
* 1 29099
+ 29104 308
= 921 29105
imp 29106 89
all 29107
imp 29108 89
imp 29109 89
imp 29103 29110
imp 29111 89
= 7 29099
imp 29113 89
all 29114
imp 29115 89
+ 29104 5
= 921 29117
imp 29118 89
all 29119
imp 29120 89
imp 29121 89
imp 29116 29122
imp 29123 89
imp 29124 14251
imp 29112 29125
* 1383 921
s 29127
= 184 29128
imp 29129 89
all 29130
imp 29131 89
* 1 29128
+ 29133 17
= 919 29134
imp 29135 89
all 29136
imp 29137 89
imp 29138 89
imp 29132 29139
imp 29140 89
= 7 29128
imp 29142 89
all 29143
imp 29144 89
+ 29133 5
= 919 29146
imp 29147 89
all 29148
imp 29149 89
imp 29150 89
imp 29145 29151
imp 29152 89
imp 29153 119
imp 29141 29154
all 29155
* 279 919
s 29157
= 184 29158
imp 29159 89
all 29160
imp 29161 89
* 1 29158
+ 29163 17
= 1261 29164
imp 29165 89
all 29166
imp 29167 89
imp 29168 89
imp 29162 29169
imp 29170 89
= 7 29158
imp 29172 89
all 29173
imp 29174 89
+ 29163 5
= 1261 29176
imp 29177 89
all 29178
imp 29179 89
imp 29180 89
imp 29175 29181
imp 29182 89
imp 29183 119
imp 29171 29184
all 29185
all 29186
= 1259 635
imp 29188 89
all 29189
imp 29190 89
imp 29191 89
imp 634 29192
imp 29193 89
= 1259 310
imp 29195 89
all 29196
imp 29197 89
imp 29198 89
imp 307 29199
imp 29200 89
imp 29201 119
imp 29194 29202
all 29203
all 29204
all 29205
spec 789 318 2513
spec 29206 320 29207
spec 29187 308 29208
spec 29156 127 29209
spec 29126 1 29210
mp 29097 29211 2513
mp 29070 29212 2513
subst 29085 127 1 29213 2513
intro 29214
* 6 914
s 29216
= 184 29217
imp 29218 89
all 29219
imp 29220 89
* 1 29217
+ 29222 17
= 921 29223
imp 29224 89
all 29225
imp 29226 89
imp 29227 89
imp 29221 29228
imp 29229 89
subst 12072 308 5 29055 16420
subst 29230 5 308 29231 2513
mp 29070 29215 29232
subst 29054 308 5 29055 29233
mp 28429 2513 29234
intro 29235
mp 28966 29039 29236
intro 29237
dne 29238
intro 29239
intro 29240
gen 29241
gen 29242
mp 28758 28965 29243
intro 29244
intro 29245
mp 28777 2513 2513
intro 29247
intro 29248
mp 28779 2513 29249
intro 29250
dne 29251
mp 28777 29246 29252
intro 29253
mp 28773 2513 2513
intro 29255
intro 29256
mp 28779 2513 29257
intro 29258
dne 29259
mp 28773 29254 29260
intro 29261
mp 28780 29262 2513
mp 28964 2513 29263
intro 29264
gen 29265
mp 28782 28953 29266
intro 29267
dne 29268
mp 28761 2513 29269
intro 29270
gen 29271
mp 28733 28750 29272
intro 29273
dne 29274
mp 28731 2513 29275
intro 29276
gen 29277
mp 28649 28720 29278
intro 29279
dne 29280
intro 29281
spec 15993 17 15995
mp 117 29283 15997
mp 599 29284 2513
mp 442 29282 29285
intro 29286
intro 29287
gen 29288
mp 28668 28719 29289
mp 28652 28655 29290
intro 29291
intro 29292
intro 29293
gen 29294
gen 29295
gen 29296
gen 29297
mp 823 28643 29298
intro 29299
+ 643 5
= 29301 308
imp 29302 89
all 29303
imp 29304 89
imp 29305 89
imp 307 29306
imp 29307 89
+ 643 17
= 29309 308
imp 29310 89
all 29311
imp 29312 89
imp 29313 89
imp 634 29314
imp 29315 89
= 280 27143
imp 29317 89
all 29318
imp 29319 89
* 27143 1
+ 29321 127
= 29322 285
imp 29323 89
all 29324
imp 29325 89
imp 29326 89
imp 29320 29327
imp 29328 89
+ 29321 5
= 29330 285
imp 29331 89
all 29332
imp 29333 89
imp 29334 89
imp 27147 29335
imp 29336 89
imp 29337 1435
imp 29329 29338
* 28787 1
+ 29340 17
= 29341 292
imp 29342 89
all 29343
imp 29344 89
imp 29345 89
imp 28791 29346
imp 29347 89
= 7 28787
imp 29349 89
all 29350
imp 29351 89
+ 29340 5
= 29353 292
imp 29354 89
all 29355
imp 29356 89
imp 29357 89
imp 29352 29358
imp 29359 89
imp 29360 119
imp 29348 29361
all 29362
= 758 320
imp 29364 89
all 29365
imp 29366 89
imp 29367 89
imp 757 29368
imp 29369 89
= 466 320
imp 29371 89
all 29372
imp 29373 89
imp 29374 89
imp 464 29375
imp 29376 89
imp 29377 119
imp 29370 29378
all 29379
all 29380
spec 777 142 2513
spec 29381 479 29382
spec 29363 5 29383
spec 29339 1 29384
imp 27156 29337
* 686 1
+ 29387 5
= 29388 292
imp 29389 89
all 29390
imp 29391 89
imp 29392 89
imp 690 29393
imp 29394 89
imp 699 29395
all 29396
= 320 495
imp 29398 89
all 29399
imp 29400 89
imp 29401 89
imp 484 29402
imp 29403 89
= 486 320
imp 29405 89
all 29406
imp 29407 89
imp 29408 89
imp 484 29409
imp 29410 89
imp 29404 29411
all 29412
all 29413
spec 782 142 2513
spec 29414 127 29415
spec 29397 17 29416
spec 29386 5 29417
mp 642 29418 2513
mp 29316 29385 29419
spec 29386 1 29417
mp 317 29421 2513
mp 29308 29420 29422
intro 29423
intro 29424
gen 29425
gen 29426
gen 29427
gen 29428
gen 29429
mp 790 29300 29430
intro 29431
mp 484 2513 2513
intro 29433
intro 29434
mp 501 2513 29435
intro 29436
dne 29437
mp 484 2513 29438
mp 499 2513 2513
intro 29440
intro 29441
mp 501 2513 29442
intro 29443
dne 29444
spec 29311 1 2513
* 303 5
+ 29447 17
= 29448 1
subst 6152 142 495 2513 6610
= 29448 42
= 643 309
spec 66 480 2513
spec 29452 1 29453
refl 486
law 29455
subst 29451 485 494 29454 29456
subst 29449 495 142 29450 29457
mp 487 29446 29458
intro 29459
mp 29313 2513 29460
intro 29461
gen 29462
mp 498 29445 29463
intro 29464
dne 29465
mp 490 29439 29466
intro 29467
intro 29468
gen 29469
gen 29470
gen 29471
gen 29472
mp 783 29432 29473
intro 29474
imp 744 89
all 29476
= 127 17
+ 739 17
= 740 29479
= 12600 9606
= 142 127
imp 29481 29482
spec 12606 17 12607
spec 29483 739 29484
* 734 17
+ 29486 142
= 29487 1
* 734 1
+ 29489 127
+ 29486 127
= 29490 29491
= 280 734
imp 29493 89
all 29494
imp 29495 89
= 733 963
imp 29497 89
all 29498
imp 29499 89
+ 5850 127
= 29501 285
+ 29489 142
= 29503 285
imp 29504 219
imp 29502 29505
imp 29500 29506
= 981 965
imp 29508 89
all 29509
imp 29510 89
+ 28299 142
= 29512 292
* 963 1
+ 29514 308
= 29515 292
imp 29516 219
imp 29513 29517
imp 29511 29518
all 29519
= 964 1383
imp 29521 89
all 29522
imp 29523 89
+ 982 308
= 29525 320
* 965 1
+ 29527 17
= 29528 320
imp 29529 219
imp 29526 29530
imp 29524 29531
all 29532
all 29533
= 733 1303
imp 29535 89
all 29536
imp 29537 89
+ 8178 127
= 29539 318
* 1383 1
+ 29541 17
= 29542 318
imp 29543 219
imp 29540 29544
imp 29538 29545
all 29546
all 29547
all 29548
all 12535
spec 752 308 2513
spec 29550 142 29551
spec 29549 17 29552
spec 29534 127 29553
spec 29520 1 29554
spec 29507 5 29555
mp 29496 29556 2513
mp 744 29557 2513
mp 741 29558 2513
mp 123 10699 29559
= 29487 285
= 29490 285
imp 29562 442
imp 29561 29563
imp 14698 29564
= 964 965
imp 29566 89
all 29567
imp 29568 89
+ 28299 308
= 29570 292
+ 29514 142
= 29572 292
imp 29573 219
imp 29571 29574
imp 29569 29575
all 29576
+ 982 285
= 29578 320
imp 29579 29530
imp 15846 29580
all 29581
all 29582
spec 29549 127 29552
spec 29583 17 29584
spec 29577 5 29585
spec 29565 1 29586
mp 738 29587 2513
mp 741 29588 2513
mp 744 29589 2513
mp 219 29560 29590
subst 1942 5 1 29591 8440
subst 6045 1 5 29592 6047
refl 29479
law 29594
subst 29492 5 1 29593 29595
= 1 29501
refl 743
law 29598
subst 29597 743 308 2513 29599
subst 16153 743 29479 29596 29600
subst 29488 308 29479 29601 2513
mp 29480 29485 29602
mp 29478 2513 29603
intro 29604
gen 29605
mp 29477 2513 29606
intro 29607
dne 29608
mp 37 2513 29609
intro 29610
gen 29611
mp 761 2513 29612
intro 29613
dne 29614
intro 29615
mp 769 2513 2513
intro 29617
intro 29618
mp 771 2513 29619
intro 29620
dne 29621
mp 769 29616 29622
intro 29623
mp 464 2513 2513
intro 29625
intro 29626
mp 771 2513 29627
intro 29628
dne 29629
mp 464 29624 29630
intro 29631
mp 772 29632 2513
intro 29633
mp 762 2513 2513
intro 29635
intro 29636
mp 764 2513 29637
intro 29638
dne 29639
mp 762 29634 29640
intro 29641
intro 17527
intro 29643
mp 764 2513 29644
intro 29645
dne 29646
mp 757 29642 29647
intro 29648
mp 765 29649 2513
intro 29650
intro 29651
gen 29652
gen 29653
gen 29654
gen 29655
mp 778 29475 29656
intro 29657
s 29487
+ 29659 1
= 29660 29487
imp 29661 89
all 29662
imp 29663 89
spec 196 740 2513
+ 29501 1
= 29666 29487
imp 29667 89
all 29668
imp 29669 89
= 29660 29501
imp 29671 89
all 29672
imp 29673 89
* 963 127
+ 29675 308
s 29676
+ 29677 1
* 963 17
+ 29679 142
= 29678 29680
imp 29681 89
all 29682
imp 29683 89
+ 29680 1
= 29685 5
imp 29686 89
all 29687
imp 29688 89
= 29678 5
imp 29690 89
all 29691
imp 29692 89
imp 29689 29693
imp 29684 29694
* 965 142
+ 29696 285
s 29697
+ 29698 1
= 29699 17
imp 29700 89
all 29701
imp 29702 89
= 29699 5
imp 29704 89
all 29705
imp 29706 89
imp 123 29707
imp 29703 29708
all 29709
s 740
spec 140 29711 2513
spec 29710 743 29712
spec 29695 740 29713
+ 29486 734
+ 29715 1
= 29716 29501
imp 29717 89
all 29718
imp 29719 89
= 29660 29715
imp 29721 89
all 29722
imp 29723 89
+ 29675 963
= 29678 29725
imp 29726 89
all 29727
imp 29728 89
+ 29725 1
= 29730 5
imp 29731 89
all 29732
imp 29733 89
imp 29734 29693
imp 29729 29735
+ 739 732
spec 29710 29737 29712
spec 29736 743 29738
+ 29486 732
+ 29740 1
= 29741 29715
imp 29742 89
all 29743
imp 29744 89
= 29660 29740
imp 29746 89
all 29747
imp 29748 89
+ 29675 734
= 29678 29750
imp 29751 89
all 29752
imp 29753 89
+ 29750 1
= 29755 5
imp 29756 89
all 29757
imp 29758 89
imp 29759 29693
imp 29754 29760
+ 739 279
spec 29710 29762 29712
spec 29761 29737 29763
= 29711 29762
= 29659 1
imp 29766 29693
spec 125 29711 2513
spec 29767 29762 29768
= 1 29740
addS 739 127
law 29771
refl 29762
law 29773
subst 29770 29762 29711 29772 29774
mp 29765 29769 29775
mp 29749 29764 29776
+ 29486 1
= 29778 29486
imp 29779 89
all 29780
imp 29781 89
+ 29675 1
= 29783 29675
imp 29784 89
all 29785
imp 29786 89
+ 29675 5
= 29755 29788
imp 29789 89
all 29790
imp 29791 89
imp 12668 29792
imp 29787 29793
+ 29696 1
= 29795 29696
imp 29796 89
all 29797
imp 29798 89
+ 29696 17
+ 29800 1
+ 29696 5
= 29801 29802
imp 29803 89
all 29804
imp 29805 89
imp 123 29806
imp 29799 29807
all 29808
* 1383 308
+ 29810 1
= 29811 127
imp 29812 89
all 29813
imp 29814 89
+ 29810 17
+ 29816 1
= 29817 150
imp 29818 89
all 29819
imp 29820 89
imp 123 29821
imp 29815 29822
all 29823
all 29824
spec 159 739 2513
spec 29825 739 29826
spec 29809 279 29827
spec 29794 732 29828
spec 107 739 2513
mp 29782 29829 29830
mp 738 29831 2513
mp 29745 29777 29832
mp 29724 29739 29833
+ 5850 1
= 29835 29501
imp 29836 89
all 29837
imp 29838 89
= 29716 5850
imp 29840 89
all 29841
imp 29842 89
= 29730 29679
imp 29844 89
all 29845
imp 29846 89
+ 29679 1
= 29848 5
imp 29849 89
all 29850
imp 29851 89
imp 29852 29734
imp 29847 29853
+ 29696 965
+ 29855 1
= 29856 17
imp 29857 89
all 29858
imp 29859 89
= 29856 5
imp 29861 89
all 29862
imp 29863 89
imp 123 29864
imp 29860 29865
all 29866
spec 140 29737 2513
spec 29867 742 29868
spec 29854 743 29869
* 734 183
+ 29871 1
= 29872 5850
imp 29873 89
all 29874
imp 29875 89
= 29716 29871
imp 29877 89
all 29878
imp 29879 89
* 963 279
= 29730 29881
imp 29882 89
all 29883
imp 29884 89
+ 29881 1
= 29886 5
imp 29887 89
all 29888
imp 29889 89
imp 29890 29734
imp 29885 29891
* 732 6
spec 29867 29893 29868
spec 29892 742 29894
= 29737 29893
= 29715 1
imp 29897 29734
spec 125 29737 2513
spec 29898 29893 29899
= 1 29871
mulS 732 5
law 29902
refl 29893
law 29904
subst 29901 29893 29737 29903 29905
mp 29896 29900 29906
mp 29880 29895 29907
= 981 734
imp 29909 89
all 29910
imp 29911 89
= 964 963
imp 29913 89
all 29914
imp 29915 89
= 29886 28299
imp 29917 89
all 29918
imp 29919 89
imp 1882 29920
imp 29916 29921
= 1397 965
imp 29923 89
all 29924
imp 29925 89
* 965 17
+ 29927 1
= 29928 982
imp 29929 89
all 29930
imp 29931 89
imp 123 29932
imp 29926 29933
all 29934
= 1384 127
imp 29936 89
all 29937
imp 29938 89
* 1383 17
+ 29940 1
= 29941 163
imp 29942 89
all 29943
imp 29944 89
imp 123 29945
imp 29939 29946
all 29947
all 29948
spec 172 732 2513
spec 29949 732 29950
spec 29935 6 29951
spec 29922 1 29952
spec 107 732 2513
mp 29912 29953 29954
mp 201 29955 2513
mp 29876 29908 29956
mp 29843 29870 29957
= 743 743
spec 29837 17 2513
mp 29959 29960 29599
intro 29961
mp 29839 29958 29962
mp 29720 29834 29963
mp 29674 29714 29964
= 743 740
= 29501 1
imp 29967 29689
spec 125 743 2513
spec 29968 740 29969
= 1 29487
refl 740
law 29972
subst 29971 740 308 2513 29973
subst 29967 308 740 29974 2513
mp 29966 29970 29975
mp 29670 29965 29976
mp 29664 29665 29977
intro 29978
imp 219 89
spec 730 1 2513
spec 729 5 29981
mp 29980 29982 2513
mp 201 29979 29983
intro 29984
dne 29985
intro 29986
intro 29987
intro 29988
gen 29989
gen 29990
gen 29991
gen 29992
gen 29993
gen 29994
mp 753 29658 29995
intro 29996
imp 6045 89
spec 225 1 2513
spec 224 5 29999
mp 219 30000 14380
imp 1435 136
spec 125 5 2513
spec 30002 1 30003
subst 6045 1 5 2513 6047
mp 119 30004 30005
mp 123 2513 30006
intro 30007
mp 29998 30001 30008
intro 30009
gen 30010
gen 30011
mp 731 29997 30012
intro 30013
+ 5 494
= 30015 142
spec 11567 494 2513
* 5 303
+ 17 30018
= 30019 1
spec 9138 494 9139
subst 30020 495 142 29450 30021
mp 30016 30017 30022
intro 30023
mp 11569 2513 30024
intro 30025
gen 30026
mp 498 29445 30027
intro 30028
dne 30029
intro 30030
gen 30031
gen 30032
gen 30033
gen 30034
mp 728 30014 30035
intro 30036
* 27770 1
* 27143 17
s 30039
= 30038 30040
imp 30041 89
all 30042
imp 30043 89
imp 2099 30044
all 30045
imp 30046 89
all 30047
imp 219 544
imp 407 30049
all 30050
* 6 285
s 30052
* 30053 1
* 287 17
s 30055
= 30054 30056
imp 30057 89
all 30058
imp 30059 89
imp 599 30060
all 30061
imp 30062 89
all 30063
imp 30064 89
imp 30051 30065
imp 536 30066
spec 616 17 2513
spec 30067 5 30068
mp 666 30069 2513
mp 673 30070 2513
+ 27148 127
= 5 30072
imp 30073 89
all 30074
imp 30075 89
imp 30076 89
imp 29320 30077
imp 30078 89
imp 856 28429
imp 841 30080
all 30081
all 30082
imp 30083 89
imp 30079 30084
imp 30085 89
imp 30086 89
all 30087
imp 30088 89
s 29447
* 302 308
+ 30091 17
* 30090 30092
+ 308 30093
= 30094 635
imp 30095 89
all 30096
imp 30097 89
imp 30098 89
imp 634 30099
imp 30100 89
* 28787 127
s 30102
* 28786 292
+ 30104 142
* 30103 30105
+ 292 30106
= 30107 692
imp 30108 89
all 30109
imp 30110 89
imp 30111 89
imp 690 30112
imp 30113 89
imp 699 30114
imp 684 30115
all 30116
all 30117
imp 30118 89
imp 30101 30119
imp 30120 89
s 485
* 479 142
+ 30123 5
* 30122 30124
+ 142 30125
spec 30087 30126 2513
= 25 302
imp 30128 89
all 30129
imp 30130 89
imp 136 29030
spec 190 5 2513
spec 30132 479 30133
= 143 302
imp 30135 89
all 30136
imp 30137 89
imp 5916 136
imp 12475 30139
spec 15883 127 15884
spec 30140 479 30141
mp 11483 30142 2513
+ 25010 1
= 30144 302
imp 30145 89
all 30146
imp 30147 89
= 143 25010
imp 30149 89
all 30150
imp 30151 89
= 5912 24117
imp 30153 89
all 30154
imp 30155 89
+ 24117 1
= 30157 5
imp 30158 89
all 30159
imp 30160 89
imp 30161 5916
imp 30156 30162
= 5921 17
imp 30164 89
all 30165
imp 30166 89
imp 123 5925
imp 30167 30168
all 30169
spec 140 127 2513
spec 30170 248 30171
spec 30163 479 30172
= 127 248
spec 14252 248 14253
= 1 25010
spec 56 127 2513
refl 248
law 30178
subst 30176 248 127 30177 30179
mp 30174 30175 30180
mp 30152 30173 30181
= 30157 739
imp 30183 89
all 30184
imp 30185 89
imp 5916 30186
imp 12431 30187
= 263 734
imp 30189 89
all 30190
imp 30191 89
+ 25072 1
= 30193 5850
imp 30194 89
all 30195
imp 30196 89
imp 123 30197
imp 30192 30198
all 30199
= 30193 163
imp 30201 89
all 30202
imp 30203 89
imp 123 30204
imp 666 30205
all 30206
all 30207
spec 172 51 2513
spec 30208 183 30209
spec 30200 127 30210
spec 30188 127 30211
spec 398 17 2513
mp 12427 30212 30213
spec 107 127 2513
mp 16617 30214 30215
mp 30148 30182 30216
mp 30138 30143 30217
mp 30131 30134 30218
mp 634 2513 30219
* 1 30124
+ 30221 142
* 30222 480
+ 30223 5
= 30126 30224
spec 30096 30222 2513
s 643
* 30227 30092
+ 308 30228
* 1 30092
+ 30230 308
* 30231 303
+ 30232 17
= 30229 30233
s 29321
* 27142 285
+ 30236 5
* 30235 30237
+ 285 30238
* 1 30237
+ 30240 285
* 30241 27143
+ 30242 5
= 30239 30243
all 30244
s 29340
* 28786 17
+ 30247 5
* 30246 30248
+ 17 30249
* 1 30248
+ 30251 17
* 30252 28787
+ 30253 5
= 30250 30254
all 30255
all 30256
spec 629 479 2513
spec 30257 142 30258
spec 30245 5 30259
spec 30234 1 30260
mp 30225 30226 30261
intro 30262
mp 30098 30220 30263
intro 30264
mp 30101 2513 30265
= 29387 30106
imp 30267 89
all 30268
imp 30269 89
* 26472 1
= 30271 5
imp 30272 89
all 30273
imp 30274 89
= 20990 26478
imp 30276 89
all 30277
imp 30278 89
imp 30279 89
imp 26476 30280
imp 30281 89
imp 30275 30282
imp 26485 30283
+ 30236 127
* 30040 30285
= 184 28023
imp 30287 89
all 30288
imp 30289 89
+ 28028 17
= 318 30291
imp 30292 89
all 30293
imp 30294 89
imp 30295 89
imp 30290 30296
imp 30297 89
* 28023 1
= 30299 5
imp 30300 89
all 30301
imp 30302 89
+ 318 5
= 30304 30291
imp 30305 89
all 30306
imp 30307 89
imp 30308 89
imp 30290 30309
imp 30310 89
imp 30303 30311
imp 30298 30312
all 30313
* 24022 1
= 30315 5
imp 30316 89
all 30317
imp 30318 89
+ 914 5
= 30320 24028
imp 30321 89
all 30322
imp 30323 89
imp 30324 89
imp 24026 30325
imp 30326 89
imp 30319 30327
imp 24035 30328
all 30329
all 30330
+ 921 5
= 30332 635
imp 30333 89
all 30334
imp 30335 89
imp 30336 89
imp 634 30337
imp 30338 89
imp 647 30339
imp 27492 30340
all 30341
all 30342
all 30343
spec 661 285 2513
spec 30344 308 30345
spec 30331 5 30346
spec 30314 1 30347
spec 30284 30286 30348
mp 699 30349 2513
= 29387 30103
imp 30351 89
all 30352
imp 30353 89
* 963 292
s 30355
* 30356 142
s 30357
= 30271 30358
imp 30359 89
all 30360
imp 30361 89
* 30358 5
= 30271 30363
imp 30364 89
all 30365
imp 30366 89
imp 30362 30367
= 30299 17
imp 30369 89
all 30370
imp 30371 89
= 30299 69
imp 30373 89
all 30374
imp 30375 89
imp 30372 30376
all 30377
spec 427 27770 2513
spec 30378 30040 30379
spec 30368 30285 30380
* 27557 1
= 30382 30358
imp 30383 89
all 30384
imp 30385 89
imp 12033 30386
spec 30387 5 2513
mp 684 30388 2513
mp 30354 30381 30389
mp 30270 30350 30390
intro 30391
intro 30392
gen 30393
gen 30394
mp 30118 30266 30395
intro 30396
mp 30121 30127 30397
intro 30398
mp 30089 2513 30399
intro 30400
gen 30401
mp 30048 30071 30402
intro 30403
dne 30404
intro 30405
intro 30406
intro 30407
gen 30408
gen 30409
gen 30410
gen 30411
mp 723 30037 30412
intro 30413
mp 634 2513 2513
intro 30415
intro 30416
mp 641 2513 30417
intro 30418
dne 30419
mp 634 2513 30420
mp 639 2513 2513
intro 30422
intro 30423
mp 641 2513 30424
intro 30425
dne 30426
+ 285 17
= 30428 30072
imp 30429 89
all 30430
imp 30431 89
= 29321 17
imp 30433 89
all 30434
+ 292 127
+ 28792 142
= 30436 30437
imp 30438 89
all 30439
imp 30440 89
* 8 27143
+ 30442 127
= 30428 30443
spec 30439 8 2513
* 18 28787
+ 30446 142
= 9606 30447
* 5 27143
+ 30449 127
subst 21567 285 30450 2513 21569
* 17 28787
+ 30452 142
+ 30453 1
= 30454 30447
* 28787 5
= 1 30456
refl 29321
law 30458
subst 30457 29321 17 2513 30459
subst 1922 17 29321 30460 7854
+ 30453 30456
= 30462 1
* 1 8673
* 5 8673
+ 1769 127
+ 30465 30466
+ 5 30467
+ 11307 30468
+ 30464 30469
+ 1 30470
= 1 30447
= 30447 1
+ 30465 1769
+ 5 30474
+ 11307 30475
+ 30464 30476
+ 1 30477
+ 30478 127
* 5 11141
* 17 11141
+ 30481 13267
+ 17 30482
+ 1358 30483
+ 30480 30484
+ 5 30485
+ 30486 142
= 30487 1
+ 30477 127
+ 1 30489
+ 30485 142
+ 5 30491
= 30492 8
= 30491 1
+ 30476 127
+ 30464 30495
+ 30484 142
+ 30480 30497
+ 30480 1
= 30498 30499
= 30497 1
+ 30475 127
+ 11307 30502
+ 30483 142
+ 1358 30504
+ 1358 1
= 30505 30506
= 30504 1
+ 30474 127
+ 5 30509
+ 30482 142
+ 17 30511
= 30512 25
+ 30482 1
+ 30481 17134
= 30514 30515
* 285 292
* 127 30517
+ 30518 5
+ 30519 1
+ 30518 8
= 30520 30521
all 30522
spec 23 30465 2513
spec 30523 1769 30524
spec 30516 127 30525
refl 30510
law 30527
subst 30513 30509 30467 30526 30528
+ 30483 1
+ 17 30514
= 30530 30531
+ 127 8
= 174 30533
all 30534
spec 23 5 2513
spec 30535 30474 30536
spec 30532 127 30537
subst 30508 30510 30468 30529 30538
refl 30503
law 30540
subst 30507 30502 30468 30539 30541
+ 30484 1
+ 1358 30530
= 30543 30544
+ 7920 5
+ 30546 1
+ 7920 8
= 30547 30548
all 30549
spec 23 11307 2513
spec 30550 30475 30551
spec 30545 127 30552
subst 30501 30503 30469 30542 30553
refl 30496
law 30555
subst 30500 30495 30469 30554 30556
+ 30485 1
+ 30480 30543
= 30558 30559
* 17 30517
+ 30561 5
+ 30562 1
+ 30561 8
= 30563 30564
all 30565
spec 23 30464 2513
spec 30566 30476 30567
spec 30560 127 30568
subst 30494 30496 30470 30557 30569
refl 30490
law 30571
subst 30493 30489 30470 30570 30572
+ 30486 1
+ 5 30558
= 30574 30575
spec 23 1 2513
spec 22 30477 30577
spec 30576 127 30578
subst 30488 30490 30471 30573 30579
= 30447 12600
= 30446 1
+ 8673 308
+ 51 30583
* 13 30584
+ 11141 285
+ 51 30586
* 14085 30587
= 30588 1
+ 30464 11307
+ 1 30590
+ 30591 30475
+ 30480 1358
+ 5 30593
+ 30594 30483
= 30595 1
+ 30590 30475
+ 1 30597
+ 30593 30483
+ 5 30599
= 30600 8
+ 30593 1
+ 30480 30506
= 30602 30603
spec 30566 11307 30567
spec 30604 30475 30605
refl 30598
law 30607
subst 30601 30597 30477 30606 30608
+ 30594 1
+ 5 30602
= 30610 30611
spec 22 30590 30577
spec 30612 30475 30613
subst 30596 30598 30478 30609 30614
* 1 30584
* 5 30584
+ 30616 30617
* 5 30587
* 17 30587
+ 30619 30620
= 30621 1
+ 30591 30617
+ 30594 30620
= 30624 30610
= 30620 1
* 5 30583
+ 16743 30627
* 17 30586
+ 9901 30629
= 30630 1
+ 5 30627
+ 17 30629
= 30633 25
+ 11141 1
* 17 30635
+ 30481 70
= 30636 30637
spec 9030 8673 9031
spec 30638 308 30639
refl 30632
law 30641
subst 30634 30627 30474 30640 30642
+ 1 30629
= 30630 30644
refl 30628
law 30646
subst 30645 16743 5 16750 30647
subst 30631 30632 30475 30643 30648
spec 16762 30583 16763
subst 30626 30628 30475 30649 30650
refl 30623
law 30652
subst 30625 30617 30475 30651 30653
+ 1 30620
= 30621 30655
= 30619 1
* 1 30583
+ 52 30658
* 5 30586
+ 16743 30660
= 30661 1
+ 1 30658
+ 5 30660
= 30664 8
* 5 30635
+ 30480 59
= 30666 30667
spec 74 1 2513
spec 73 8673 30669
spec 30668 308 30670
refl 30663
law 30672
subst 30665 30658 30590 30671 30673
+ 1 30660
= 30661 30675
refl 30659
law 30677
subst 30676 52 1 17119 30678
subst 30662 30663 30591 30674 30679
* 5 263
+ 16743 59
= 30681 30682
spec 73 51 30669
spec 30683 30583 30684
subst 30657 30659 30591 30680 30685
refl 30618
law 30687
subst 30656 30616 30591 30686 30688
subst 30622 30623 30592 30654 30689
* 14085 1
+ 59 70
= 30691 30692
spec 80 1 2513
spec 79 5 30694
spec 30693 30584 30695
subst 30589 30618 30592 30690 30696
subst 30589 30592 30478 30615 30697
* 13 27143
* 14085 28787
= 30700 30691
= 28787 1
+ 30583 51
+ 30586 51
= 30704 1
+ 8673 19062
+ 11141 263
+ 51 30635
= 30707 30708
+ 30517 8
+ 30517 1
+ 5 30711
= 30710 30712
all 30713
spec 34 8673 2513
spec 30714 51 30715
spec 30709 308 30716
+ 8673 8502
+ 11141 2418
= 30719 30635
spec 13741 51 13742
refl 30718
law 30722
subst 30720 8502 19062 30721 30723
+ 30586 1
+ 11141 5921
= 30725 30726
+ 30517 5
+ 30728 1
= 30729 30710
all 30730
spec 23 8673 2513
spec 30731 308 30732
spec 30727 51 30733
subst 30705 30718 30706 30724 30734
subst 30705 30706 30584 30717 30735
s 30583
= 1 30704
+ 30583 0
s 30739
+ 30586 0
s 30741
= 30742 208
add0 30583
law 30744
refl 30740
law 30746
subst 30743 30739 30583 30745 30747
addS 30583 0
law 30749
subst 30705 30740 30737 30748 30750
refl 30703
law 30752
subst 30738 30703 30737 30751 30753
= 28787 208
= 28786 1
* 19060 308
* 19062 285
= 30758 1
+ 308 8673
spec 13741 8673 13742
+ 24117 8673
+ 23999 11141
+ 1 11141
= 30763 30764
spec 56 308 2513
refl 30762
law 30767
subst 30765 24117 308 30766 30768
* 19062 1
+ 55 1359
= 30770 30771
spec 9336 142 9337
spec 30772 308 30773
subst 30759 30762 30760 30769 30774
subst 30759 30760 30583 30761 30775
= 28786 1362
refl 27142
law 30778
subst 30777 732 19060 19115 30779
subst 30756 30757 30583 30776 30780
refl 27143
law 30782
subst 30755 27142 30583 30781 30783
subst 30702 30737 30703 30754 30784
subst 30702 30703 30584 30736 30785
refl 30699
law 30787
subst 30701 27143 30584 30786 30788
= 30446 28792
refl 30442
law 30791
subst 30790 8 13 14107 30792
subst 30582 30699 30585 30789 30793
subst 30582 30585 30478 30698 30794
refl 30443
law 30796
subst 30581 30442 30478 30795 30797
subst 30473 30479 30471 30580 30798
subst 30472 30443 30471 30799 30797
+ 30468 30591
+ 13267 142
+ 30481 30802
+ 17 30803
+ 30804 30594
= 30805 1
+ 11307 30467
+ 30464 30807
+ 1 30808
+ 5 30809
+ 1358 30803
+ 30480 30811
+ 5 30812
+ 17 30813
= 30814 1
+ 5 30808
+ 1 30816
+ 17 30812
+ 5 30818
= 30819 8
= 30818 1
+ 5 30807
+ 30464 30822
+ 17 30811
+ 30480 30824
= 30825 30499
+ 17 30506
+ 1358 25
= 30827 30828
+ 5 128
= 30533 30830
all 30831
spec 34 5 2513
spec 30832 11307 30833
spec 30829 30467 30834
refl 30823
law 30836
subst 30826 30822 30469 30835 30837
+ 17 30499
+ 30480 25
= 30839 30840
spec 30832 30464 30833
spec 30841 30807 30842
subst 30821 30823 30470 30838 30843
refl 30817
law 30845
subst 30820 30816 30470 30844 30846
spec 30832 1 30833
spec 32 30808 30848
subst 30815 30817 30471 30847 30849
+ 30467 30591
+ 5 30851
+ 30803 30594
+ 17 30853
= 30854 25
= 30853 1
+ 11307 30466
+ 30464 30857
+ 1 30858
+ 30465 30859
+ 1358 30802
+ 30480 30861
+ 5 30862
+ 30481 30863
= 30864 1
+ 30465 30858
+ 1 30866
+ 30481 30862
+ 5 30868
= 30869 8
= 30868 1
+ 30465 30857
+ 30464 30872
+ 30481 30861
+ 30480 30874
= 30875 30499
+ 30481 30506
+ 30481 1
+ 1358 30878
= 30877 30879
+ 30518 1
+ 5 30881
= 30521 30882
all 30883
spec 34 30465 2513
spec 30884 11307 30885
spec 30880 30466 30886
refl 30873
law 30888
subst 30876 30872 30807 30887 30889
+ 30481 30499
+ 30480 30878
= 30891 30892
spec 30884 30464 30885
spec 30893 30857 30894
subst 30871 30873 30808 30890 30895
refl 30867
law 30897
subst 30870 30866 30808 30896 30898
+ 30481 8
+ 5 30878
= 30900 30901
spec 30884 1 30885
spec 30902 30858 30903
subst 30865 30867 30809 30899 30904
+ 30466 30591
+ 30465 30906
+ 30802 30594
+ 30481 30908
= 30909 30878
= 30908 1
+ 11307 127
+ 30464 30912
+ 1 30913
+ 1769 30914
+ 1358 142
+ 30480 30916
+ 5 30917
+ 13267 30918
= 30919 1
+ 1769 30913
+ 1 30921
+ 13267 30917
+ 5 30923
= 30924 8
= 30923 1
+ 1769 30912
+ 30464 30927
+ 13267 30916
+ 30480 30929
= 30930 30499
+ 13267 30506
+ 1358 17134
= 30932 30933
+ 13333 8
+ 13333 1
+ 5 30936
= 30935 30937
all 30938
spec 34 1769 2513
spec 30939 11307 30940
spec 30934 127 30941
refl 30928
law 30943
subst 30931 30927 30857 30942 30944
+ 13267 30499
+ 30480 17134
= 30946 30947
spec 30939 30464 30940
spec 30948 30912 30949
subst 30926 30928 30858 30945 30950
refl 30922
law 30952
subst 30925 30921 30858 30951 30953
+ 13267 8
+ 5 17134
= 30955 30956
spec 30939 1 30940
spec 30957 30913 30958
subst 30920 30922 30859 30954 30959
+ 127 30591
+ 1769 30961
+ 142 30594
+ 13267 30963
= 30964 17134
= 30963 1
+ 127 30590
+ 1 30967
+ 142 30593
+ 5 30969
= 30970 8
= 30969 1
+ 127 11307
+ 30464 30973
+ 142 1358
+ 30480 30975
= 30976 30499
spec 13275 11307 13276
refl 30974
law 30979
subst 30977 30973 30912 30978 30980
+ 142 30499
+ 30480 143
= 30982 30983
+ 308 8
+ 5 5912
= 30985 30986
all 30987
spec 34 127 2513
spec 30988 30464 30989
spec 30984 11307 30990
subst 30972 30974 30913 30981 30991
refl 30968
law 30993
subst 30971 30967 30913 30992 30994
spec 30988 1 30989
spec 9760 30590 30996
subst 30966 30968 30914 30995 30997
refl 30962
law 30999
subst 30965 30961 30914 30998 31000
+ 30802 1
+ 13267 143
= 31002 31003
+ 19142 1
= 31005 30935
all 31006
spec 23 1769 2513
spec 31007 127 31008
spec 31004 30591 31009
subst 30911 30962 30915 31001 31010
subst 30911 30915 30859 30960 31011
refl 30907
law 31013
subst 30910 30906 30859 31012 31014
+ 30803 1
+ 30481 31002
= 31016 31017
spec 30523 30466 30524
spec 31018 30591 31019
subst 30856 30907 30860 31015 31020
subst 30856 30860 30809 30905 31021
refl 30852
law 31023
subst 30855 30851 30809 31022 31024
+ 30804 1
+ 17 31016
= 31026 31027
spec 30535 30467 30536
spec 31028 30591 31029
subst 30806 30852 30810 31025 31030
subst 30806 30810 30471 30850 31031
+ 30468 29321
+ 30804 30456
= 31034 31026
= 30456 1
* 30584 1
* 30587 5
= 31038 1
* 30583 1
+ 55 31040
* 30586 5
+ 264 31042
= 31043 1
+ 1 31040
+ 5 31042
= 31046 8
= 31042 1
+ 11334 1359
* 11141 5
+ 31050 7921
= 31051 1
+ 30464 1359
+ 30480 7921
= 31054 30499
spec 19167 1 19168
refl 31053
law 31057
subst 31055 1359 11307 31056 31058
= 31051 14400
= 31050 1
* 142 11307
* 308 1358
= 31063 1
* 4902 308
* 1769 1
* 5 1359
= 31066 31067
spec 85 142 8859
spec 31068 308 31069
* 1718 308
* 2005 285
= 31072 1362
spec 11308 1 11309
refl 31071
law 31075
subst 31073 1718 4902 31074 31076
= 1 31072
spec 11433 1 11434
spec 9088 308 31079
subst 31078 31071 31062 31080 31076
subst 31064 31071 31065 31077 31081
subst 31064 31065 30464 31070 31082
* 308 7921
= 31084 1359
refl 11335
law 31086
subst 31085 1359 11307 31056 31087
* 11141 1
* 308 2488
= 31089 31090
spec 11433 308 11434
spec 31091 1 31092
subst 31061 11335 31062 31088 31093
subst 31061 31062 30464 31083 31094
refl 31049
law 31096
subst 31060 11334 30464 31095 31097
subst 31052 31053 30590 31059 31098
* 30586 1
+ 31089 2488
= 31100 31101
* 30728 1
* 30517 1
+ 31104 59
= 31103 31105
all 31106
spec 80 8673 2513
spec 31107 308 31108
spec 31102 1 31109
subst 31048 31049 30590 31099 31110
refl 31045
law 31112
subst 31047 31040 30590 31111 31113
+ 1 31042
= 31043 31115
spec 56 1 2513
refl 31041
law 31118
subst 31116 55 1 31117 31119
subst 31044 31045 30591 31114 31120
* 30587 1
+ 55 31100
= 31122 31123
spec 9336 30583 9337
spec 31124 1 31125
subst 31039 31041 30591 31121 31126
= 30456 64
subst 31128 27143 30584 30786 30459
subst 31036 31037 30591 31127 31129
refl 31033
law 31131
subst 31035 29321 30591 31130 31132
+ 1 30456
= 30462 31134
= 30453 1
= 30453 12600
= 30452 1
= 30452 70
refl 30449
law 31140
subst 31139 27143 30584 30786 31141
subst 31138 30617 30475 30651 31142
refl 30450
law 31144
subst 31137 30449 30475 31143 31145
subst 31136 30502 30468 30539 31146
+ 30450 29321
refl 31148
law 31149
subst 31135 30450 30468 31147 31150
subst 30463 31033 30801 31133 31151
subst 30463 30801 30471 31032 31152
subst 30463 30471 30443 30800 31153
subst 30455 29321 17 30461 31154
subst 30448 30450 285 30451 31155
mp 30444 30445 31156
intro 31157
mp 30441 2513 31158
intro 31159
gen 31160
mp 30435 2513 31161
intro 31162
dne 31163
mp 30432 2513 31164
intro 31165
gen 31166
mp 638 30427 31167
intro 31168
dne 31169
mp 652 30421 31170
intro 31171
intro 31172
intro 31173
gen 31174
gen 31175
gen 31176
gen 31177
gen 31178
mp 662 30414 31179
intro 31180
* 824 2132
+ 127 31182
= 31183 1
+ 17 2271
+ 5 31185
+ 8617 31186
+ 9348 31187
+ 8747 31188
+ 64 31189
* 5 2132
+ 31191 127
* 31192 732
+ 31193 17
= 1 31194
= 31194 1
+ 8617 31185
+ 9348 31197
+ 8747 31198
+ 64 31199
+ 31200 5
+ 127 8635
+ 8633 31202
+ 9350 31203
+ 8754 31204
+ 4889 31205
+ 31206 17
= 31207 1
+ 31199 5
+ 64 31209
+ 31205 17
+ 4889 31211
+ 4889 1
= 31212 31213
= 31211 1
+ 31198 5
+ 8747 31216
+ 31204 17
+ 8754 31218
= 31219 8881
= 31218 1
+ 31197 5
+ 9348 31222
+ 31203 17
+ 9350 31224
+ 9350 1
= 31225 31226
= 31224 1
+ 31185 5
+ 8617 31229
+ 31202 17
+ 8633 31231
+ 8633 1
= 31232 31233
= 31231 1
+ 5 2271
+ 17 31236
+ 127 25
+ 17 128
= 31238 31239
spec 9761 5 9762
spec 31240 2271 31241
+ 2271 5
+ 17 31243
+ 8635 17
+ 127 31245
= 31246 128
+ 8635 1
+ 1 8635
= 31248 31249
spec 15 2271 2513
spec 31250 5 31251
refl 31244
law 31253
subst 31247 31243 31236 31252 31254
+ 31202 1
+ 127 31248
= 31256 31257
= 14142 9758
all 31259
spec 23 17 2513
spec 31260 2271 31261
spec 31258 5 31262
subst 31235 31244 31237 31255 31263
subst 31235 31237 31186 31242 31264
refl 31230
law 31266
subst 31234 31229 31186 31265 31267
+ 31203 1
+ 8633 31256
= 31269 31270
+ 8651 5
+ 31272 1
+ 8651 8
= 31273 31274
all 31275
spec 23 8617 2513
spec 31276 31185 31277
spec 31271 5 31278
subst 31228 31230 31187 31268 31279
refl 31223
law 31281
subst 31227 31222 31187 31280 31282
+ 31204 1
+ 9350 31269
= 31284 31285
* 17 8673
+ 31287 5
+ 31288 1
+ 31287 8
= 31289 31290
all 31291
spec 23 9348 2513
spec 31292 31197 31293
spec 31286 5 31294
subst 31221 31223 31188 31283 31295
refl 31217
law 31297
subst 31220 31216 31188 31296 31298
+ 31205 1
+ 8754 31284
= 31300 31301
* 17 10491
+ 31303 5
+ 31304 1
+ 31303 8
= 31305 31306
all 31307
spec 23 8747 2513
spec 31308 31198 31309
spec 31302 5 31310
subst 31215 31217 31189 31299 31311
refl 31210
law 31313
subst 31214 31209 31189 31312 31314
+ 31206 1
+ 4889 31300
= 31316 31317
+ 31243 1
+ 2271 8
= 31319 31320
all 31321
spec 23 64 2513
spec 31322 31199 31323
spec 31318 5 31324
subst 31208 31210 31190 31315 31325
= 31194 42
= 31193 1
+ 9348 17
+ 64 31329
* 31330 9898
+ 9350 127
+ 4889 31332
* 31333 19060
= 31334 1
+ 64 8747
+ 31336 31198
+ 4889 8754
+ 31338 1
+ 4889 8881
= 31339 31340
spec 31322 8747 31323
spec 31341 31198 31342
* 64 9898
* 31329 9898
+ 31344 31345
* 4889 19060
* 31332 19060
+ 31347 31348
= 31349 1
+ 31336 31345
+ 31338 31348
= 31352 31339
= 31348 1
+ 9348 8617
+ 31355 31185
+ 9350 8633
+ 31357 1
+ 9350 31233
= 31358 31359
spec 31292 8617 31293
spec 31360 31185 31361
* 9348 9898
* 17 9898
+ 31363 31364
* 9350 19060
* 127 19060
+ 31366 31367
= 31368 1
+ 31355 31364
+ 31357 31367
= 31371 31358
= 31367 1
+ 9901 2271
+ 9903 8635
= 31375 31249
refl 31374
law 31377
subst 31376 9901 17 9907 31378
spec 9913 127 9914
subst 31373 31374 31185 31379 31380
refl 31370
law 31382
subst 31372 31364 31185 31381 31383
+ 1 31367
= 31368 31385
= 31366 1
* 9348 51
* 9348 127
+ 31388 31389
* 9350 51
* 9350 142
+ 31391 31392
= 31393 1
+ 9348 31389
+ 9350 31392
= 31396 31226
= 31392 1
* 2271 127
* 1 31399
* 8635 142
* 5 31401
= 31402 59
spec 9395 127 9396
refl 31400
law 31405
subst 31403 31399 8606 31404 31406
* 9350 1
* 5 9393
= 31408 31409
spec 85 2271 8859
spec 31410 127 31411
subst 31398 31400 8617 31407 31412
refl 31395
law 31414
subst 31397 31389 8617 31413 31415
+ 1 31392
= 31393 31417
spec 53 9348 2513
refl 31390
law 31420
subst 31418 31388 9348 31419 31421
subst 31394 31395 31355 31416 31422
* 9350 263
+ 31391 31408
= 31424 31425
* 31287 8
* 31287 5
* 31287 1
+ 31428 31429
= 31427 31430
all 31431
spec 74 9348 2513
spec 31432 51 31433
spec 31426 127 31434
subst 31387 31390 31355 31423 31435
refl 31365
law 31437
subst 31386 31363 31355 31436 31438
subst 31369 31370 31356 31384 31439
* 31332 1
+ 31408 416
= 31441 31442
* 31288 1
+ 31429 59
= 31444 31445
all 31446
spec 80 9348 2513
spec 31447 17 31448
spec 31443 9898 31449
subst 31354 31365 31356 31440 31450
subst 31354 31356 31198 31362 31451
refl 31351
law 31453
subst 31353 31345 31198 31452 31454
+ 1 31348
= 31349 31456
= 31347 1
* 64 51
+ 31459 9000
* 4889 51
* 4889 142
+ 31461 31462
= 31463 1
+ 64 9000
+ 4889 31462
= 31466 31213
refl 31465
law 31468
subst 31467 9000 8747 9005 31469
+ 1 31462
= 31463 31471
spec 53 64 2513
refl 31460
law 31474
subst 31472 31459 64 31473 31475
subst 31464 31465 31336 31470 31476
* 4889 263
+ 31461 9001
= 31478 31479
* 2271 8
+ 9412 8796
= 31481 31482
all 31483
spec 74 64 2513
spec 31484 51 31485
spec 31480 127 31486
subst 31458 31460 31336 31477 31487
refl 31346
law 31489
subst 31457 31344 31336 31488 31490
subst 31350 31351 31337 31455 31491
* 31333 1
+ 9001 31441
= 31493 31494
* 31243 1
+ 8796 59
= 31496 31497
all 31498
spec 80 64 2513
spec 31499 31329 31500
spec 31495 9898 31501
subst 31335 31346 31337 31492 31502
subst 31335 31337 31200 31343 31503
* 31330 279
* 31333 732
= 31506 31493
= 732 1
spec 13275 51 13276
= 1 16592
= 16592 1
s 11979
= 19100 208
refl 31512
law 31514
subst 31513 11979 127 11981 31515
addS 127 0
law 31517
subst 31511 31512 279 31516 31518
refl 8251
law 31520
subst 31510 8251 279 31519 31521
subst 31508 8251 9898 31509 31522
refl 31505
law 31524
subst 31507 279 9898 31523 31525
* 1 732
= 31193 31527
= 31192 1
+ 64 9348
+ 31530 17
+ 4889 9350
+ 31532 1
+ 4889 31226
= 31533 31534
spec 31322 9348 31323
spec 31535 17 31536
= 31192 9606
= 31191 1
* 1 31236
* 5 25
+ 4889 59
= 31541 31542
spec 73 5 30669
spec 31543 2271 31544
= 31191 59
= 2132 1
= 2132 42
refl 619
law 31549
subst 31548 525 2271 9425 31550
subst 31547 31243 31236 31252 31551
refl 622
law 31553
subst 31546 619 31236 31552 31554
subst 31539 31540 31530 31545 31555
refl 623
law 31557
subst 31538 622 31530 31556 31558
subst 31529 31531 31330 31537 31559
refl 624
law 31561
subst 31528 623 31330 31560 31562
subst 31328 31505 31331 31526 31563
subst 31328 31331 31200 31504 31564
refl 625
law 31566
subst 31327 624 31200 31565 31567
subst 31196 31201 31190 31326 31568
subst 31195 625 31190 31569 31567
+ 8617 31236
+ 9348 31571
+ 8747 31572
+ 64 31573
+ 17 31574
+ 17 8635
+ 8633 31576
+ 9350 31577
+ 8754 31578
+ 4889 31579
+ 127 31580
= 31581 1
+ 17 31573
+ 64 31583
+ 127 31579
+ 4889 31585
= 31586 31213
= 31585 1
+ 17 31572
+ 8747 31589
+ 127 31578
+ 8754 31591
= 31592 8881
= 31591 1
+ 17 31571
+ 9348 31595
+ 127 31577
+ 9350 31597
= 31598 31226
= 31597 1
+ 8617 31237
+ 127 31576
+ 8633 31602
= 31603 31233
refl 31601
law 31605
subst 31604 31237 31186 31242 31606
+ 127 31233
+ 8633 128
= 31608 31609
spec 9761 8617 9762
spec 31610 31236 31611
subst 31600 31601 31187 31607 31612
refl 31596
law 31614
subst 31599 31595 31187 31613 31615
+ 127 31226
+ 9350 128
= 31617 31618
spec 9761 9348 9762
spec 31619 31571 31620
subst 31594 31596 31188 31616 31621
refl 31590
law 31623
subst 31593 31589 31188 31622 31624
+ 127 8881
+ 8754 128
= 31626 31627
spec 9761 8747 9762
spec 31628 31572 31629
subst 31588 31590 31189 31625 31630
refl 31584
law 31632
subst 31587 31583 31189 31631 31633
+ 127 31213
+ 4889 128
= 31635 31636
spec 9761 64 9762
spec 31637 31573 31638
subst 31582 31584 31190 31634 31639
= 31183 128
= 31182 1
+ 1 2375
+ 51 31643
* 31644 31236
+ 5 4921
+ 51 31646
* 31647 31576
= 31648 1
+ 8747 31355
+ 64 31650
+ 31236 31651
+ 8754 31357
+ 4889 31653
+ 31576 31654
= 31655 1
+ 8617 2271
+ 9348 31657
+ 8747 31658
+ 64 31659
+ 5 31660
+ 8633 8635
+ 9350 31662
+ 8754 31663
+ 4889 31664
+ 17 31665
= 31666 1
+ 5 31659
+ 64 31668
+ 17 31664
+ 4889 31670
= 31671 31213
= 31670 1
+ 5 31658
+ 8747 31674
+ 17 31663
+ 8754 31676
= 31677 8881
= 31676 1
+ 5 31657
+ 9348 31680
+ 17 31662
+ 9350 31682
= 31683 31226
+ 17 31233
+ 8633 25
= 31685 31686
spec 30832 8617 30833
spec 31687 2271 31688
refl 31681
law 31690
subst 31684 31680 31571 31689 31691
+ 17 31226
+ 9350 25
= 31693 31694
spec 30832 9348 30833
spec 31695 31657 31696
subst 31679 31681 31572 31692 31697
refl 31675
law 31699
subst 31678 31674 31572 31698 31700
+ 17 8881
+ 8754 25
= 31702 31703
spec 30832 8747 30833
spec 31704 31658 31705
subst 31673 31675 31573 31701 31706
refl 31669
law 31708
subst 31672 31668 31573 31707 31709
+ 17 31213
+ 4889 25
= 31711 31712
spec 30832 64 30833
spec 31713 31659 31714
subst 31667 31669 31574 31710 31715
+ 2271 31651
+ 5 31717
+ 8635 31654
+ 17 31719
= 31720 25
= 31719 1
+ 2271 31650
+ 64 31723
+ 8635 31653
+ 4889 31725
= 31726 31213
= 31725 1
+ 2271 31355
+ 8747 31729
+ 8635 31357
+ 8754 31731
= 31732 8881
= 31731 1
+ 2271 8617
+ 9348 31735
+ 8635 8633
+ 9350 31737
= 31738 31226
spec 31250 8617 31251
refl 31736
law 31741
subst 31739 31735 31657 31740 31742
+ 8635 31226
+ 9350 31248
= 31744 31745
+ 8673 8
+ 8673 1
+ 5 31748
= 31747 31749
all 31750
spec 34 2271 2513
spec 31751 9348 31752
spec 31746 8617 31753
subst 31734 31736 31658 31743 31754
refl 31730
law 31756
subst 31733 31729 31658 31755 31757
+ 8635 8881
+ 8754 31248
= 31759 31760
spec 31751 8747 31752
spec 31761 31355 31762
subst 31728 31730 31659 31758 31763
refl 31724
law 31765
subst 31727 31723 31659 31764 31766
+ 8635 31213
+ 4889 31248
= 31768 31769
spec 31751 64 31752
spec 31770 31650 31771
subst 31722 31724 31660 31767 31772
refl 31718
law 31774
subst 31721 31717 31660 31773 31775
+ 31576 1
+ 17 31248
= 31777 31778
spec 30535 2271 30536
spec 31779 31651 31780
subst 31656 31718 31661 31776 31781
subst 31656 31661 31574 31716 31782
* 51 31236
* 31643 31236
+ 31784 31785
* 51 31576
* 31646 31576
+ 31787 31788
= 31789 1
+ 31236 31785
+ 31576 31788
= 31792 31777
= 31788 1
+ 8747 8617
+ 31530 31795
+ 8754 8633
+ 31532 31797
= 31798 1
+ 9348 31795
+ 64 31800
+ 9350 31797
+ 4889 31802
= 31803 31213
+ 9350 8881
+ 8754 31226
= 31805 31806
+ 31287 1
+ 5 31808
= 31290 31809
all 31810
spec 34 9348 2513
spec 31811 8747 31812
spec 31807 8617 31813
refl 31801
law 31815
subst 31804 31800 31650 31814 31816
spec 31535 31795 31536
subst 31799 31801 31651 31817 31818
* 2375 31236
+ 31540 31820
* 5 31576
* 4921 31576
+ 31822 31823
= 31824 1
+ 31530 31820
+ 31532 31823
= 31827 31533
= 31823 1
* 2375 2271
+ 9042 31830
* 4921 8635
+ 9045 31832
= 31833 1
+ 8747 31830
+ 8754 31832
= 31836 8881
= 31832 1
* 127 2271
* 1 31839
* 142 8635
* 5 31841
= 31842 59
= 31841 1
* 525 127
* 2131 142
= 31846 4902
refl 31845
law 31848
subst 31847 525 2271 9425 31849
= 1 31846
* 142 416
= 11374 31852
spec 9089 17 9090
spec 31853 127 31854
subst 31851 31845 31839 31855 31849
subst 31844 31845 31399 31850 31856
subst 31844 31399 8606 31404 31857
refl 31840
law 31859
subst 31843 31839 8606 31858 31860
spec 9061 2271 9062
subst 31838 31840 8617 31861 31862
refl 31835
law 31864
subst 31837 31830 8617 31863 31865
+ 1 31832
= 31833 31867
refl 31831
law 31869
subst 31868 9042 8747 9064 31870
subst 31834 31835 31795 31866 31871
* 4921 25
+ 9045 9059
= 31873 31874
spec 9113 5 9114
spec 31875 2271 31876
subst 31829 31831 31795 31872 31877
refl 31826
law 31879
subst 31828 31820 31795 31878 31880
+ 1 31823
= 31824 31882
refl 31821
law 31884
subst 31883 31540 31530 31545 31885
subst 31825 31826 31796 31881 31886
* 31646 1
+ 59 9059
= 31888 31889
spec 79 2375 30694
spec 31890 31236 31891
subst 31794 31821 31796 31887 31892
subst 31794 31796 31651 31819 31893
refl 31791
law 31895
subst 31793 31785 31651 31894 31896
+ 1 31788
= 31789 31898
= 31787 1
* 51 2271
+ 264 31901
* 51 8635
+ 25072 31903
= 31904 1
+ 5 31901
+ 17 31903
= 31907 25
spec 56 2271 2513
refl 31906
law 31910
subst 31908 31901 2271 31909 31911
+ 1 31903
= 31904 31913
spec 56 5 2513
refl 31902
law 31916
subst 31914 264 5 31915 31917
subst 31905 31906 31236 31912 31918
* 51 25
+ 25072 55
= 31920 31921
spec 10195 5 10196
spec 31922 2271 31923
subst 31900 31902 31236 31919 31924
refl 31786
law 31926
subst 31899 31784 31236 31925 31927
subst 31790 31791 31652 31897 31928
* 31647 1
+ 55 31888
= 31930 31931
spec 9336 31643 9337
spec 31932 31236 31933
subst 31649 31786 31652 31929 31934
subst 31649 31652 31574 31783 31935
* 31644 619
* 31647 2132
= 31938 31930
refl 31937
law 31940
subst 31939 619 31236 31552 31941
* 1 2132
= 31182 31943
= 824 1
+ 31643 51
+ 31646 51
= 31947 1
+ 51 2375
+ 1 31949
+ 5 263
= 31951 10092
spec 34 1 2513
spec 33 51 31953
spec 31952 2375 31954
+ 2375 51
+ 1 31956
+ 4921 51
+ 5 31958
= 31959 8
+ 1 4921
= 4923 31961
spec 15 2375 2513
spec 31962 51 31963
refl 31957
law 31965
subst 31960 31956 31949 31964 31966
+ 31646 1
+ 5 4923
= 31968 31969
spec 22 2375 30577
spec 31970 51 31971
subst 31948 31957 31950 31967 31972
subst 31948 31950 31644 31955 31973
s 31643
= 1 31947
+ 31643 0
s 31977
+ 31646 0
s 31979
= 31980 208
add0 31643
law 31982
refl 31978
law 31984
subst 31981 31977 31643 31983 31985
addS 31643 0
law 31987
subst 31948 31978 31975 31986 31988
refl 31946
law 31990
subst 31976 31946 31975 31989 31991
= 824 208
= 739 1
* 19060 5
= 31995 1
+ 264 1763
= 31997 1
+ 1 416
+ 5 1763
= 32000 8
refl 31999
law 32002
subst 32001 416 2375 4905 32003
= 31997 4909
refl 10205
law 32006
subst 32005 55 1 31117 32007
subst 31998 31999 31643 32004 32008
* 19060 1
+ 55 1718
= 32010 32011
spec 9336 127 9337
spec 32012 1 32013
subst 31996 10205 31643 32009 32014
= 739 64
refl 465
law 32017
subst 32016 279 9898 31523 32018
subst 31994 10204 31643 32015 32019
refl 618
law 32021
subst 31993 465 31643 32020 32022
subst 31945 31975 31946 31992 32023
subst 31945 31946 31644 31974 32024
refl 620
law 32026
subst 31944 618 31644 32025 32027
subst 31642 31937 31645 31942 32028
subst 31642 31645 31574 31936 32029
refl 621
law 32031
subst 31641 620 31574 32030 32032
subst 31184 31575 31190 31640 32033
subst 31184 31190 625 31570 32034
gen 32035
gen 32036
gen 32037
gen 32038
mp 630 31181 32039
intro 32040
imp 599 30044
all 32042
imp 32043 89
all 32044
imp 32045 89
imp 219 32046
all 32047
spec 32047 1 2513
mp 107 32049 17173
intro 32050
imp 464 30044
all 32052
imp 32053 89
all 32054
imp 32055 89
imp 555 32056
imp 32047 32057
all 32058
= 7 0
imp 32060 89
all 32061
imp 32062 89
imp 32063 608
all 32064
imp 32065 89
all 32066
imp 32067 89
imp 112 32068
ind 32047
s 12493
* 32071 1
* 480 0
s 32073
= 32072 32074
imp 32075 89
all 32076
imp 32077 89
imp 32063 32078
all 32079
spec 32066 0 2513
imp 112 201
imp 28676 32082
spec 3074 0 3075
spec 32083 1 32084
mp 32063 32085 2513
mp 112 32086 7441
mp 195 3047 32087
intro 32088
dne 32089
intro 32090
gen 32091
mp 32080 32081 32092
intro 32093
intro 32094
mp 32069 32070 32095
spec 15993 5 15995
mp 117 32097 15997
mp 555 32098 2513
mp 219 2513 32099
* 28787 17
s 32101
= 30054 32102
imp 32103 89
all 32104
imp 32105 89
imp 11582 32106
all 32107
imp 32108 89
all 32109
imp 32110 89
* 560 5
= 32112 30235
imp 32113 89
all 32114
imp 32115 89
imp 32116 89
all 32117
* 686 5
= 32119 30246
imp 32120 89
all 32121
imp 32122 89
imp 32123 89
all 32124
imp 32125 89
imp 2099 32126
imp 16617 32127
imp 28785 32128
imp 5920 32129
imp 12483 4190
imp 407 32131
all 32132
* 843 5
s 30271
= 32134 32135
imp 32136 89
all 32137
imp 32138 89
imp 32139 89
all 32140
imp 32141 89
imp 555 32142
imp 11569 32143
imp 32133 32144
imp 2541 32145
all 32146
imp 540 11165
imp 407 32148
all 32149
* 875 5
* 24145 1
s 32152
= 32151 32153
imp 32154 89
all 32155
imp 32156 89
imp 32157 89
all 32158
imp 32159 89
imp 555 32160
imp 551 32161
imp 32150 32162
imp 11699 32163
all 32164
all 32165
spec 576 127 2513
spec 32166 17 32167
spec 32147 17 32168
spec 32130 5 32169
mp 536 32170 2513
mp 547 32171 2513
spec 107 17 2513
mp 11467 32172 32173
mp 896 32174 2513
* 30356 17
s 32176
= 30382 32177
imp 32178 89
all 32179
imp 32180 89
imp 17511 32181
all 32182
imp 32183 89
all 32184
imp 32185 89
= 7 963
imp 32187 89
all 32188
imp 32189 89
* 29041 1
* 29072 17
s 32192
= 32191 32193
imp 32194 89
all 32195
imp 32196 89
imp 32190 32197
all 32198
imp 32199 89
all 32200
imp 32201 89
* 142 32177
+ 32203 17
* 30356 32204
s 32205
= 30382 32206
imp 32207 89
all 32208
imp 32209 89
imp 17511 32210
all 32211
* 17 30235
+ 32213 1
spec 32200 32214 2513
* 875 1
= 32216 5
imp 32217 89
all 32218
imp 32219 89
s 30456
* 30103 32221
* 127 32221
+ 32223 5
* 28787 32224
s 32225
= 1 32206
* 30356 1
s 32228
* 142 32229
+ 32230 1
* 30356 32231
s 32232
* 30358 32229
= 32233 32234
* 29072 1
s 32236
* 5 32237
+ 32238 1
* 29072 32239
s 32240
* 29072 5
s 32242
* 32243 32237
= 32241 32244
all 32245
spec 587 28787 2513
spec 32246 127 32247
spec 32235 5 32248
refl 32226
law 32250
subst 32227 32226 32222 32249 32251
* 30358 32177
= 30382 32253
imp 32254 89
all 32255
imp 32256 89
* 29072 308
s 32258
= 32216 32259
imp 32260 89
all 32261
imp 32262 89
* 32259 5
= 32216 32264
imp 32265 89
all 32266
imp 32267 89
imp 32263 32268
= 30315 17
imp 32270 89
all 32271
imp 32272 89
= 30315 69
imp 32274 89
all 32275
imp 32276 89
imp 32273 32277
all 32278
* 208 285
s 32280
spec 427 32281 2513
spec 32279 30103 32282
spec 32269 32221 32283
= 32191 32259
imp 32285 89
all 32286
imp 32287 89
imp 12033 32288
spec 32289 1 2513
spec 224 142 29999
spec 429 142 11583
mp 17511 32292 2513
mp 28227 32291 32293
mp 19666 32294 2513
mp 2140 32290 32295
mp 30386 32284 32296
mp 32257 2513 32297
intro 32298
* 29072 127
s 32300
* 32259 32301
= 32191 32302
imp 32303 89
all 32304
imp 32305 89
subst 6045 1 142 2513 6047
* 963 320
s 32308
* 32309 1
= 32310 5
imp 32311 89
all 32312
imp 32313 89
* 32221 30103
= 1 32253
* 30358 1
* 1 30358
= 32317 32318
spec 66 30103 2513
spec 32319 32221 32320
refl 32222
law 32322
subst 32316 32222 32315 32321 32323
* 28092 1
= 32325 32177
imp 32326 89
all 32327
imp 32328 89
= 32310 32301
imp 32330 89
all 32331
imp 32332 89
* 32301 5
= 32310 32334
imp 32335 89
all 32336
imp 32337 89
imp 32333 32338
* 965 318
s 32340
* 32341 1
= 32342 17
imp 32343 89
all 32344
imp 32345 89
= 32342 69
imp 32347 89
all 32348
imp 32349 89
imp 32346 32350
all 32351
spec 427 28063 2513
spec 32352 32221 32353
spec 32339 30103 32354
* 28063 17
= 32356 32221
spec 32327 17 2513
mp 32357 32358 2513
intro 32359
mp 32329 32355 32360
subst 32314 32315 32222 32324 32361
subst 32306 142 1 32307 32362
mp 32257 2513 32363
intro 32364
mp 19666 32299 32365
intro 32366
dne 32367
subst 32220 32222 32226 32252 32368
intro 32369
gen 32370
mp 32212 32215 32371
intro 32372
mp 32202 2513 32373
intro 32374
gen 32375
mp 32115 2513 32376
intro 32377
dne 32378
mp 32186 2513 32379
intro 32380
gen 32381
mp 32118 32175 32382
intro 32383
dne 32384
mp 32111 2513 32385
intro 32386
gen 32387
mp 32045 32100 32388
intro 32389
dne 32390
intro 32391
intro 32392
gen 32393
mp 32059 32096 32394
mp 32048 32051 32395
intro 32396
intro 32397
gen 32398
gen 32399
mp 617 32041 32400
intro 32401
s 163
* 17 32403
+ 32404 5
* 127 32405
s 32406
= 32407 1
* 5 8146
* 1 32409
+ 8808 4889
+ 32410 32411
+ 51 32412
s 525
* 32414 32403
= 1 32415
= 32415 1
+ 51 4889
+ 51 8808
* 32418 32419
+ 51 2271
+ 51 2372
* 32421 32422
= 32423 1
+ 32410 4889
+ 32419 32425
* 5 8606
+ 32427 2271
+ 32422 32428
= 32429 1
+ 8808 32425
+ 51 32431
+ 2372 32428
+ 51 32433
= 32434 263
+ 32427 1
+ 2372 32436
+ 32427 10487
= 32437 32438
+ 2266 8
+ 5 10562
= 32440 32441
all 32442
spec 34 8808 2513
spec 32443 32410 32444
spec 32439 4889 32445
refl 32432
law 32447
subst 32435 32431 32412 32446 32448
+ 32422 1
+ 51 10487
= 32450 32451
spec 10094 8808 10095
spec 32452 32425 32453
subst 32430 32432 32413 32449 32454
* 51 32419
* 4889 32419
+ 32456 32457
* 51 32422
* 2271 32422
+ 32459 32460
= 32461 1
+ 32419 32457
+ 32422 32460
= 32464 32450
= 32460 1
+ 4889 32410
spec 4896 32410 4897
* 4889 8808
+ 31461 32469
* 2271 51
* 2271 2372
+ 32471 32472
= 32473 1
+ 4889 32469
+ 2271 32472
= 32476 4894
= 32472 1
* 5 9480
* 17 9530
= 32480 1
* 64 8146
spec 9003 8146 9004
* 59 8146
* 69 2369
= 32485 8745
refl 32484
law 32487
subst 32486 59 64 9011 32488
= 1 32485
spec 84 8146 9016
subst 32490 32484 32479 32491 32488
subst 32481 32484 32482 32489 32492
subst 32481 32482 32410 32483 32493
* 5 9803
* 17 9805
= 32496 70
refl 32495
law 32498
subst 32497 9803 9480 9821 32499
spec 8798 8808 8804
subst 32478 32495 32479 32500 32501
subst 32478 32479 32410 32494 32502
refl 32475
law 32504
subst 32477 32469 32410 32503 32505
+ 1 32472
= 32473 32507
spec 53 4889 2513
refl 32470
law 32510
subst 32508 31461 4889 32509 32511
subst 32474 32475 32467 32506 32512
* 2271 263
+ 32471 8796
= 32514 32515
* 8635 8
+ 9368 9393
= 32517 32518
all 32519
spec 74 4889 2513
spec 32520 51 32521
spec 32516 8808 32522
subst 32466 32470 32467 32513 32523
subst 32466 32467 32425 32468 32524
refl 32463
law 32526
subst 32465 32457 32425 32525 32527
+ 1 32460
= 32461 32529
= 32459 1
* 51 8808
+ 8442 32532
* 51 2372
+ 8442 32534
= 32535 1
+ 51 32532
+ 51 32534
= 32538 263
spec 56 8808 2513
refl 32537
law 32541
subst 32539 32532 8808 32540 32542
+ 1 32534
= 32535 32544
refl 32533
law 32546
subst 32545 8442 51 8478 32547
subst 32536 32537 32419 32543 32548
spec 10191 8808 10197
subst 32531 32533 32419 32549 32550
refl 32458
law 32552
subst 32530 32456 32419 32551 32553
subst 32462 32463 32426 32528 32554
* 32421 1
+ 55 8796
= 32556 32557
spec 9336 4889 9337
spec 32558 32419 32559
subst 32424 32458 32426 32555 32560
subst 32424 32426 32413 32455 32561
* 32418 578
* 32421 32403
= 32564 32556
= 32403 1
+ 8808 51
+ 1 2372
= 10487 32568
spec 15 8808 2513
spec 32569 51 32570
s 8808
+ 2372 51
= 1 32573
= 32573 1
+ 8808 0
s 32576
+ 2372 0
s 32578
= 32579 208
add0 8808
law 32581
refl 32577
law 32583
subst 32580 32576 8808 32582 32584
addS 8808 0
law 32586
subst 32575 32577 32572 32585 32587
refl 32567
law 32589
subst 32574 32567 32572 32588 32590
= 32403 208
refl 578
law 32593
subst 32592 70 8808 8866 32594
subst 32566 32572 32567 32591 32595
subst 32566 32567 32419 32571 32596
refl 32563
law 32598
subst 32565 578 32419 32597 32599
* 1 32403
= 32415 32601
= 32414 1
+ 4889 51
spec 4896 51 4897
s 4889
+ 2271 51
= 1 32607
= 32607 1
+ 4889 0
s 32610
+ 2271 0
s 32612
= 32613 208
add0 4889
law 32615
refl 32611
law 32617
subst 32614 32610 4889 32616 32618
addS 4889 0
law 32620
subst 32609 32611 32606 32619 32621
refl 32604
law 32623
subst 32608 32604 32606 32622 32624
= 32414 208
refl 583
law 32627
subst 32626 69 4889 4913 32628
subst 32603 32606 32604 32625 32629
subst 32603 32604 32418 32605 32630
refl 584
law 32632
subst 32602 583 32418 32631 32633
subst 32417 32563 32420 32600 32634
subst 32417 32420 32413 32562 32635
subst 32416 584 32413 32636 32633
+ 32412 51
+ 2372 2271
+ 32427 32639
+ 32640 51
= 32641 1
+ 51 32411
+ 32410 32643
+ 32427 263
+ 51 32436
= 32645 32646
* 17 8612
+ 32648 8
+ 32648 1
+ 5 32650
= 32649 32651
all 32652
spec 34 32410 2513
spec 32653 51 32654
spec 32647 32411 32655
+ 32411 51
+ 32410 32657
+ 32639 51
+ 32427 32659
= 32660 32436
= 32659 1
+ 8808 32418
+ 2372 263
= 32664 32451
spec 32443 51 32444
spec 32665 4889 32666
+ 8808 32604
+ 2372 32607
= 32669 10487
refl 32668
law 32671
subst 32670 32604 32418 32605 32672
+ 32639 1
+ 2372 4894
= 32674 32675
+ 10547 1
= 32677 32440
all 32678
spec 23 8808 2513
spec 32679 4889 32680
spec 32676 51 32681
subst 32662 32668 32663 32673 32682
subst 32662 32663 32643 32667 32683
refl 32658
law 32685
subst 32661 32657 32643 32684 32686
+ 32640 1
+ 32427 32674
= 32688 32689
+ 32648 5
+ 32691 1
= 32692 32649
all 32693
spec 23 32410 2513
spec 32694 32411 32695
spec 32690 51 32696
subst 32642 32658 32644 32687 32697
subst 32642 32644 32413 32656 32698
s 32412
= 1 32641
+ 32412 0
s 32702
+ 32640 0
s 32704
= 32705 208
add0 32412
law 32707
refl 32703
law 32709
subst 32706 32702 32412 32708 32710
addS 32412 0
law 32712
subst 32642 32703 32700 32711 32713
refl 32638
law 32715
subst 32701 32638 32700 32714 32716
= 32407 208
= 32406 1
* 1 4889
+ 32720 5
+ 1 32721
* 17 32722
+ 8619 17
+ 5 32724
* 127 32725
= 32726 1
* 17 32721
+ 70 32728
* 127 32724
+ 163 32730
= 32731 1
+ 8808 32728
+ 2372 32730
= 32734 10487
= 32730 1
* 17 32720
+ 32737 69
* 127 8619
+ 32739 525
= 32740 1
+ 32410 69
+ 32427 525
= 32743 32436
refl 32742
law 32745
subst 32744 69 4889 4913 32746
= 32740 4928
= 32739 1
* 17 4889
* 1 32750
* 5 31839
= 32752 59
= 31839 1
* 4889 17
spec 8798 17 8804
* 69 17
= 31845 2375
refl 32757
law 32759
subst 32758 69 4889 4913 32760
= 1 31845
spec 8815 17 8821
subst 32762 32757 32750 32763 32760
subst 32754 32757 32755 32761 32764
subst 32754 32755 32409 32756 32765
refl 32751
law 32767
subst 32753 32750 32409 32766 32768
* 8808 4889
spec 8858 4889 8860
* 70 4889
* 163 2271
= 32773 9348
refl 32772
law 32775
subst 32774 70 8808 8866 32776
= 1 32773
spec 8801 4889 8871
subst 32778 32772 32737 32779 32776
subst 32749 32772 32770 32777 32780
subst 32749 32770 32751 32771 32781
subst 32749 32751 32410 32769 32782
refl 32738
law 32784
subst 32748 32737 32410 32783 32785
subst 32741 32742 32425 32747 32786
+ 8619 1
* 127 32788
+ 32739 416
= 32789 32790
spec 8888 32720 8889
spec 32791 5 32792
subst 32736 32738 32425 32787 32793
refl 32733
law 32795
subst 32735 32728 32425 32794 32796
+ 1 32730
= 32731 32798
refl 32729
law 32800
subst 32799 70 8808 8866 32801
subst 32732 32733 32431 32797 32802
spec 8888 1 8889
spec 9029 32721 32804
subst 32727 32729 32431 32803 32805
subst 32727 32431 32412 32446 32806
= 32406 416
= 32405 1
+ 32721 1
+ 32724 5
= 32811 1
+ 32720 13
+ 8619 8
+ 5 32788
= 32814 32815
+ 8636 8
+ 8636 1
+ 5 32818
= 32817 32819
all 32820
spec 34 32720 2513
spec 32821 1 32822
spec 32816 5 32823
+ 32720 8
+ 8619 18
= 32826 32788
refl 32825
law 32828
subst 32827 8 13 14107 32829
+ 32724 1
+ 8619 25
= 32831 32832
+ 8636 5
+ 32834 1
= 32835 32817
all 32836
spec 23 32720 2513
spec 32837 5 32838
spec 32833 1 32839
subst 32812 32825 32813 32830 32840
subst 32812 32813 32722 32824 32841
= 32405 13
= 32404 1
* 5 32419
* 17 32422
= 32846 1
+ 5 32720
spec 9138 32720 9139
* 5 8808
+ 16743 32850
+ 9901 8833
= 32852 1
+ 5 32850
+ 17 8833
= 32855 25
= 8833 1
* 64 17
spec 9003 17 9004
* 59 17
= 8841 2375
refl 32860
law 32862
subst 32861 59 64 9011 32863
= 1 8841
spec 84 17 9016
subst 32865 32860 32850 32866 32863
subst 32857 32860 32858 32864 32867
subst 32857 32858 32720 32859 32868
refl 32854
law 32870
subst 32856 32850 32720 32869 32871
+ 1 8833
= 32852 32873
refl 32851
law 32875
subst 32874 16743 5 16750 32876
subst 32853 32854 32848 32872 32877
spec 16762 8808 16763
subst 32847 32851 32848 32878 32879
subst 32847 32848 32721 32849 32880
= 32404 70
refl 579
law 32883
subst 32882 578 32419 32597 32884
subst 32844 32845 32721 32881 32885
refl 580
law 32887
subst 32843 579 32721 32886 32888
subst 32809 32810 32722 32842 32889
refl 581
law 32891
subst 32808 580 32722 32890 32892
subst 32719 32723 32412 32807 32893
refl 582
law 32895
subst 32718 581 32412 32894 32896
subst 32408 32700 32638 32717 32897
subst 32408 32638 32413 32699 32898
subst 32408 32413 584 32637 32899
gen 32900
gen 32901
gen 32902
mp 588 32402 32903
intro 32904
* 287 5
* 28063 1
s 32907
= 32906 32908
imp 32909 89
all 32910
imp 32911 89
imp 32912 89
all 32913
imp 32914 89
= 58 308
imp 32916 89
all 32917
spec 28784 208 2513
spec 398 1 2513
mp 398 32919 32920
= 128 142
imp 32922 89
all 32923
imp 32924 89
spec 11590 127 11591
+ 208 5
= 32927 17
spec 597 5 2513
+ 6 17
= 32930 1
+ 51 13
+ 183 5
= 1 32933
= 32933 1
+ 9600 5
= 32936 1
+ 51 18
= 32938 263
refl 10092
law 32940
subst 32939 8 13 14107 32941
+ 51 25
= 17002 32943
spec 10094 5 10095
spec 32944 1 32945
subst 32937 10092 32932 32942 32946
= 32933 13
refl 7
law 32949
subst 32948 6 9332 16578 32950
subst 32935 10091 32932 32947 32951
subst 32934 7 32932 32952 32950
+ 263 5
spec 10094 1 10095
spec 10093 5 32955
= 32930 42
refl 32927
law 32958
subst 32957 208 263 17034 32959
subst 32931 32954 32932 32956 32960
subst 32931 32932 7 32953 32961
subst 32931 7 17 2513 32962
mp 32928 32929 32963
intro 32964
mp 599 32926 32965
mp 32925 32966 2513
mp 2099 32921 32967
* 24256 5
s 32325
= 32969 32970
imp 32971 89
all 32972
imp 32973 89
imp 32974 89
all 32975
imp 32976 89
* 287 1
* 286 286
* 286 32979
s 32980
= 32978 32981
imp 32982 89
all 32983
= 263 286
imp 32985 89
all 32986
imp 32987 89
spec 523 556 2513
= 263 739
imp 32990 89
all 32991
imp 32992 89
imp 407 32993
imp 12431 32994
spec 414 183 2513
spec 32995 308 32996
mp 12427 32997 30213
mp 2541 32998 2513
mp 32988 32989 32999
* 24334 5
s 32310
= 33001 33002
imp 33003 89
all 33004
imp 33005 89
imp 33006 89
all 33007
imp 33008 89
* 732 17
* 732 24255
* 33010 33011
+ 33012 5
* 24256 33013
= 33014 32970
imp 33015 89
all 33016
imp 33017 89
* 279 286
* 12519 33019
+ 33020 1
spec 33007 33021 2513
* 287 33021
* 28063 33020
s 33024
= 33023 33025
spec 33016 33020 2513
= 33014 1
* 287 33020
+ 33029 32978
* 24256 33012
+ 33031 32969
= 33032 1
+ 33029 32981
* 24255 24255
* 24255 33035
s 33036
+ 33031 33037
= 33038 1
* 685 33020
s 33040
+ 33029 33041
* 26471 33012
s 33043
+ 33031 33044
= 33045 1
+ 287 685
* 33047 33020
s 33048
+ 24256 26471
* 33050 33012
s 33051
* 1 33012
s 33053
= 33052 33054
= 1 28092
= 28092 1
+ 279 183
* 33058 285
s 33059
+ 732 279
* 33061 292
s 33062
= 33063 1
+ 286 685
s 33065
= 1 33050
+ 24256 1
+ 24255 1
s 33069
= 33068 33070
spec 11 286 2513
spec 33071 685 33072
refl 33047
law 33074
subst 33067 33047 33066 33073 33075
= 33063 208
* 33061 1
+ 742 465
= 33078 33079
+ 734 5
* 33081 1
+ 29489 59
= 33082 33083
all 33084
spec 80 279 2513
spec 33085 183 33086
spec 33080 285 33087
refl 33060
law 33089
subst 33077 33059 33065 33088 33090
subst 33064 33066 33047 33076 33091
s 7549
= 28092 33093
+ 279 17
s 33095
= 1 33061
addS 279 17
law 33098
refl 33058
law 33100
subst 33097 33058 33096 33099 33101
= 734 208
+ 732 127
= 1 33104
refl 33095
law 33106
subst 33105 33095 142 2513 33107
refl 732
law 33109
subst 33103 142 33095 33108 33110
subst 19095 33096 33058 33102 33111
refl 28063
law 33113
subst 33094 732 33058 33112 33114
subst 33057 33060 33047 33092 33115
subst 33056 28063 33047 33116 33114
refl 33049
law 33118
subst 33055 33047 28063 33117 33119
+ 33029 33040
s 33121
+ 33031 33043
s 33123
= 33124 208
= 1 33051
* 33050 1
* 24256 1
* 26471 1
+ 33128 33129
= 33127 33130
+ 24334 5
* 33132 1
* 24334 1
+ 33134 59
= 33133 33135
all 33136
spec 80 287 2513
spec 33137 685 33138
spec 33131 33020 33139
refl 33048
law 33141
subst 33126 33048 33121 33140 33142
refl 33122
law 33144
subst 33125 33121 33048 33143 33145
addS 33029 33040
law 33147
subst 33046 33122 33049 33146 33148
subst 33046 33049 33025 33120 33149
+ 33031 208
= 33038 33151
= 1 33043
= 33043 1
* 183 12519
* 285 33019
* 33155 33156
* 292 33011
* 1 33158
= 33159 33036
* 279 33010
= 1 33161
= 33161 1
* 279 12505
* 279 17
* 732 33165
= 33166 742
refl 33164
law 33168
subst 33167 12505 285 2513 33169
+ 8619 2372
+ 4889 33171
+ 5 33172
= 1 33166
= 33166 1
+ 5 4889
* 9898 33176
* 19060 31185
= 33178 1
+ 33176 33171
+ 31185 1
+ 17 4894
= 33181 33182
spec 30535 4889 30536
spec 33183 33171 33184
* 51 33176
* 127 33176
+ 33186 33187
* 51 31185
* 142 31185
+ 33189 33190
= 33191 1
+ 33176 33187
+ 31185 33190
= 33194 33181
= 33190 1
+ 2372 8619
spec 10564 8619 10565
* 127 4889
+ 163 33199
* 142 2271
+ 161 33201
= 33202 1
+ 2372 33199
+ 2266 33201
= 33205 10562
= 33201 1
* 5 525
* 17 2131
= 33209 70
refl 33208
law 33211
subst 33210 525 2271 9425 33212
* 2372 17
spec 10339 17 10340
* 163 17
* 161 127
= 33217 2375
refl 33216
law 33219
subst 33218 163 2372 9055 33220
= 1 33217
spec 10350 17 10351
subst 33222 33216 33199 33223 33220
subst 33207 33216 33214 33221 33224
subst 33207 33214 33208 33215 33225
subst 33207 33208 8619 33213 33226
refl 33204
law 33228
subst 33206 33199 8619 33227 33229
+ 1 33201
= 33202 33231
refl 33200
law 33233
subst 33232 163 2372 9055 33234
subst 33203 33204 33197 33230 33235
* 142 25
+ 161 1718
= 33237 33238
* 308 8
+ 2005 1359
= 33240 33241
all 33242
spec 74 127 2513
spec 33243 5 33244
spec 33239 4889 33245
subst 33196 33200 33197 33236 33246
subst 33196 33197 33171 33198 33247
refl 33193
law 33249
subst 33195 33187 33171 33248 33250
+ 1 33190
= 33191 33252
= 33189 1
* 51 4889
+ 264 33255
+ 25072 31901
= 33257 1
+ 5 33255
+ 17 31901
= 33260 25
spec 56 4889 2513
refl 33259
law 33263
subst 33261 33255 4889 33262 33264
+ 1 31901
= 33257 33266
refl 33256
law 33268
subst 33267 264 5 31915 33269
subst 33258 33259 33176 33265 33270
spec 31922 4889 31923
subst 33254 33256 33176 33271 33272
refl 33188
law 33274
subst 33253 33186 33176 33273 33275
subst 33192 33193 33180 33251 33276
spec 32012 33176 32013
subst 33179 33188 33180 33277 33278
subst 33179 33180 33173 33185 33279
* 9898 12505
* 19060 33165
= 33282 32010
= 33165 1
* 9600 5
* 9898 17
= 33286 1
+ 264 69
+ 25072 525
= 33289 1
+ 5 69
+ 17 525
= 33292 25
refl 33291
law 33294
subst 33293 69 4889 4913 33295
= 33289 4928
refl 33288
law 33298
subst 33297 264 5 31915 33299
subst 33290 33291 33176 33296 33300
spec 10206 5 10207
subst 33287 33288 33176 33301 33302
= 33165 8808
= 279 1
= 1 8251
= 8251 1
= 31512 208
add0 17
law 33309
refl 16569
law 33311
subst 33308 16568 17 33310 33312
addS 17 0
law 33314
subst 33307 16569 183 33313 33315
refl 2370
law 33317
subst 33306 2370 183 33316 33318
subst 33305 2370 9600 9609 33319
refl 12505
law 33321
subst 33304 183 9600 33320 33322
subst 33284 33285 33176 33303 33323
refl 33281
law 33325
subst 33283 12505 33176 33324 33326
* 1 33165
= 33166 33328
subst 33329 279 9898 31523 33169
subst 33175 33281 33177 33327 33330
subst 33175 33177 33173 33280 33331
subst 33174 33164 33173 33332 33169
+ 5 2372
* 9600 33334
+ 17 2266
* 9898 33336
= 33337 1
+ 4889 8619
+ 33334 33339
+ 2271 8636
+ 33336 33341
= 33342 1
+ 2372 33339
+ 5 33344
+ 2266 33341
+ 17 33346
= 33347 25
= 33346 1
+ 4889 33197
+ 2266 8636
+ 2271 33351
= 33352 4894
refl 33350
law 33354
subst 33353 33197 33171 33198 33355
+ 2266 4894
+ 2271 10562
= 33357 33358
+ 10491 8
+ 10491 1
+ 5 33361
= 33360 33362
all 33363
spec 34 2372 2513
spec 33364 4889 33365
spec 33359 8619 33366
subst 33349 33350 33172 33356 33367
refl 33345
law 33369
subst 33348 33344 33172 33368 33370
+ 33336 1
+ 17 10562
= 33372 33373
spec 30535 2372 30536
spec 33374 33339 33375
subst 33343 33345 33173 33371 33376
* 51 33334
* 17 33334
+ 33378 33379
* 51 33336
* 127 33336
+ 33381 33382
= 33383 1
+ 33334 33379
+ 33336 33382
= 33386 33372
= 33382 1
+ 69 8833
+ 525 8835
= 33390 1
+ 4889 8833
+ 2271 8835
= 33393 4894
refl 33392
law 33395
subst 33394 8833 8619 8851 33396
+ 1 8835
= 33390 33398
refl 33389
law 33400
subst 33399 69 4889 4913 33401
subst 33391 33392 33339 33397 33402
* 127 25
+ 525 416
= 33404 33405
spec 8888 5 8889
spec 33406 2372 33407
subst 33388 33389 33339 33403 33408
refl 33385
law 33410
subst 33387 33379 33339 33409 33411
+ 1 33382
= 33383 33413
= 33381 1
+ 264 32534
* 51 2266
+ 25072 33417
= 33418 1
+ 5 32534
+ 17 33417
= 33421 25
spec 56 2372 2513
refl 33420
law 33424
subst 33422 32534 2372 33423 33425
+ 1 33417
= 33418 33427
refl 33416
law 33429
subst 33428 264 5 31915 33430
subst 33419 33420 33334 33426 33431
spec 31922 2372 31923
subst 33415 33416 33334 33432 33433
refl 33380
law 33435
subst 33414 33378 33334 33434 33436
subst 33384 33385 33340 33412 33437
spec 10206 33334 10207
subst 33338 33380 33340 33438 33439
subst 33338 33340 33173 33377 33440
* 9600 12519
* 9898 33010
= 33443 10204
= 33010 1
* 9898 5
* 19060 17
= 33447 1
+ 264 163
+ 25072 161
= 33450 1
+ 5 163
+ 17 161
= 33453 25
refl 33452
law 33455
subst 33454 163 2372 9055 33456
+ 1 161
= 33450 33458
refl 33449
law 33460
subst 33459 264 5 31915 33461
subst 33451 33452 33334 33457 33462
spec 32012 5 32013
subst 33448 33449 33334 33463 33464
= 33010 8808
refl 12519
law 33467
subst 33466 279 9898 31523 33468
subst 33445 33446 33334 33465 33469
refl 33442
law 33471
subst 33444 12519 33334 33470 33472
* 1 33010
= 33161 33474
refl 33155
law 33476
subst 33475 183 9600 33320 33477
subst 33163 33442 33335 33473 33478
subst 33163 33335 33173 33441 33479
subst 33163 33173 33164 33333 33480
subst 33163 33164 286 33170 33481
subst 33162 33155 286 33482 33477
* 24255 1
= 33484 33036
= 1 33158
= 33158 1
* 285 279
* 33488 286
* 19046 24255
* 1 24255
= 33490 33491
spec 13286 279 13287
refl 33489
law 33494
subst 33492 33488 286 33493 33495
= 1 33490
* 19046 1
* 292 742
= 33498 33499
spec 13312 279 13313
spec 33500 286 33501
subst 33497 33489 33156 33502 33495
subst 33487 33489 32979 33496 33503
refl 33156
law 33505
subst 33486 33156 32979 33504 33506
refl 32980
law 33508
subst 33485 32979 33156 33507 33509
subst 33160 286 33155 33483 33510
* 33010 1
* 26471 33512
* 33161 2576
= 33513 33514
* 28022 59
* 739 2581
= 33516 33517
all 33518
* 29486 59
* 5850 70
= 33520 33521
all 33522
all 33523
spec 531 183 2513
spec 33524 285 33525
spec 33519 12519 33526
spec 33515 33019 33527
subst 33154 33157 32980 33511 33528
refl 33040
law 33530
subst 33153 33040 32980 33529 33531
refl 33034
law 33533
subst 33152 32980 33040 33532 33534
subst 33039 33042 33025 33150 33535
+ 33031 1
= 33032 33537
refl 33030
law 33539
subst 33538 32978 32981 2513 33540
subst 33033 33034 33025 33536 33541
+ 33012 1
* 24256 33543
+ 33031 33128
= 33544 33545
* 24334 8
+ 33001 33134
= 33547 33548
all 33549
spec 74 287 2513
spec 33550 33020 33551
spec 33546 1 33552
subst 33028 33030 33025 33542 33553
mp 33026 33027 33554
intro 33555
mp 33018 33022 33556
intro 33557
mp 33009 2513 33558
intro 33559
gen 33560
mp 32984 33000 33561
intro 33562
dne 33563
mp 32977 2513 33564
intro 33565
gen 33566
mp 32918 32968 33567
intro 33568
dne 33569
mp 32915 2513 33570
intro 33571
gen 33572
mp 554 2513 33573
intro 33574
dne 33575
intro 33576
intro 33577
intro 33578
intro 33579
gen 33580
gen 33581
gen 33582
gen 33583
mp 577 32905 33584
intro 33585
* 2131 69
= 33587 1
* 127 83
* 127 69
* 142 33590
= 33591 1
* 127 9002
* 161 163
= 1 33594
spec 10350 70 10351
refl 527
law 33597
subst 33595 527 33593 33596 33598
= 33591 1718
= 33590 1
= 1 9415
= 9415 1
= 9415 70
refl 9002
law 33605
subst 33604 70 8808 8866 33606
subst 33603 32850 32720 32869 33607
subst 33602 9002 32720 33608 33606
* 17 64
= 33199 1
* 1 69
= 33208 59
refl 33612
law 33614
subst 33613 69 4889 4913 33615
* 8808 5
spec 8858 5 8860
* 70 5
= 33216 8808
refl 33619
law 33621
subst 33620 70 8808 8866 33622
= 1 33216
spec 8801 5 8871
subst 33624 33619 33610 33625 33622
subst 33611 33619 33617 33623 33626
subst 33611 33617 33612 33618 33627
subst 33611 33612 32720 33616 33628
= 33590 416
refl 83
law 33631
subst 33630 59 64 9011 33632
subst 33601 33610 32720 33629 33633
subst 33601 32720 9002 33609 33634
refl 33589
law 33636
subst 33600 83 9002 33635 33637
subst 33592 33593 527 33599 33638
spec 31853 59 31854
subst 33588 33589 527 33639 33640
gen 33641
gen 33642
gen 33643
gen 33644
mp 532 33586 33645
intro 33646
* 17 8146
s 33648
= 12508 33649
imp 33650 89
all 33651
imp 33652 89
s 59
* 6 33654
= 33655 518
spec 33651 33654 2513
s 64
* 208 33658
* 1 2361
s 33660
= 33659 33661
* 6 5
s 33663
* 27318 33664
= 33665 1
+ 2361 33660
+ 2361 33667
+ 2361 33668
+ 1 33669
+ 1 33670
+ 1 33671
+ 51 33672
+ 51 33673
* 208 208
* 208 33675
s 33676
* 6 6
* 6 33678
s 33679
= 1 33680
= 33680 1
+ 33673 51
+ 516 517
+ 516 33684
+ 516 33685
+ 5 33686
+ 5 33687
+ 5 33688
+ 51 33689
+ 33690 51
= 33691 1
+ 33672 51
+ 51 33693
+ 33689 51
+ 51 33695
= 33696 263
= 33695 1
+ 51 33671
+ 1 33699
spec 31952 33671 31954
+ 33671 51
+ 1 33702
+ 33688 51
+ 5 33704
= 33705 8
= 33704 1
+ 51 33670
+ 1 33708
spec 31952 33670 31954
+ 33670 51
+ 1 33711
+ 33687 51
+ 5 33713
= 33714 8
= 33713 1
+ 51 33669
+ 1 33717
spec 31952 33669 31954
+ 33669 51
+ 1 33720
+ 33686 51
+ 5 33722
= 33723 8
= 33722 1
+ 51 33668
+ 2361 33726
+ 516 263
+ 516 1
+ 51 33729
= 33728 33730
+ 8146 8
+ 8146 1
+ 5 33733
= 33732 33734
all 33735
spec 34 2361 2513
spec 33736 51 33737
spec 33731 33668 33738
+ 33668 51
+ 2361 33740
+ 33685 51
+ 516 33742
= 33743 33729
= 33742 1
+ 51 33667
+ 2361 33746
spec 33731 33667 33738
+ 33667 51
+ 2361 33749
+ 33684 51
+ 516 33751
= 33752 33729
= 33751 1
+ 51 33660
+ 2361 33755
spec 33731 33660 33738
+ 33660 51
+ 2361 33758
+ 517 51
+ 516 33760
= 33761 33729
+ 517 1
+ 1 517
= 33763 33764
spec 15 33660 2513
spec 33765 51 33766
refl 33759
law 33768
subst 33762 33758 33755 33767 33769
+ 33684 1
+ 516 33763
= 33771 33772
+ 8146 5
+ 33774 1
= 33775 33732
all 33776
spec 23 2361 2513
spec 33777 33660 33778
spec 33773 51 33779
subst 33754 33759 33756 33770 33780
subst 33754 33756 33746 33757 33781
refl 33750
law 33783
subst 33753 33749 33746 33782 33784
+ 33685 1
+ 516 33771
= 33786 33787
spec 33777 33667 33778
spec 33788 51 33789
subst 33745 33750 33747 33785 33790
subst 33745 33747 33726 33748 33791
refl 33741
law 33793
subst 33744 33740 33726 33792 33794
+ 33686 1
+ 516 33786
= 33796 33797
spec 33777 33668 33778
spec 33798 51 33799
subst 33725 33741 33727 33795 33800
subst 33725 33727 33717 33739 33801
refl 33721
law 33803
subst 33724 33720 33717 33802 33804
+ 33687 1
+ 5 33796
= 33806 33807
spec 22 33669 30577
spec 33808 51 33809
subst 33716 33721 33718 33805 33810
subst 33716 33718 33708 33719 33811
refl 33712
law 33813
subst 33715 33711 33708 33812 33814
+ 33688 1
+ 5 33806
= 33816 33817
spec 22 33670 30577
spec 33818 51 33819
subst 33707 33712 33709 33815 33820
subst 33707 33709 33699 33710 33821
refl 33703
law 33823
subst 33706 33702 33699 33822 33824
+ 33689 1
+ 5 33816
= 33826 33827
spec 22 33671 30577
spec 33828 51 33829
subst 33698 33703 33700 33825 33830
subst 33698 33700 33673 33701 33831
refl 33694
law 33833
subst 33697 33693 33673 33832 33834
+ 33690 1
+ 51 33826
= 33836 33837
spec 10094 33672 10095
spec 33838 51 33839
subst 33692 33694 33674 33835 33840
s 33673
= 1 33691
+ 33673 0
s 33844
+ 33690 0
s 33846
= 33847 208
add0 33673
law 33849
refl 33845
law 33851
subst 33848 33844 33673 33850 33852
addS 33673 0
law 33854
subst 33692 33845 33842 33853 33855
refl 33683
law 33857
subst 33843 33683 33842 33856 33858
= 33680 208
= 33679 1
+ 1 2361
+ 1 33862
+ 51 33863
* 263 33864
+ 5 516
+ 5 33866
+ 51 33867
* 9332 33868
= 33869 1
+ 1 33668
+ 33864 33871
+ 5 33685
+ 33868 33873
= 33874 1
+ 33863 33871
+ 51 33876
+ 33867 33873
+ 51 33878
= 33879 263
= 33878 1
+ 33862 33871
+ 1 33882
+ 33866 33873
+ 5 33884
= 33885 8
= 33884 1
+ 2361 33871
+ 1 33888
+ 516 33873
+ 5 33890
= 33891 8
+ 516 8
+ 5 33729
= 33893 33894
spec 33736 1 33737
spec 33895 33668 33896
refl 33889
law 33898
subst 33892 33888 33670 33897 33899
+ 33866 1
= 33901 33894
spec 22 2361 30577
spec 33902 33871 33903
subst 33887 33889 33671 33900 33904
refl 33883
law 33906
subst 33886 33882 33671 33905 33907
+ 33867 1
+ 5 33901
= 33909 33910
spec 22 33862 30577
spec 33911 33871 33912
subst 33881 33883 33672 33908 33913
refl 33877
law 33915
subst 33880 33876 33672 33914 33916
+ 33868 1
+ 51 33909
= 33918 33919
spec 10094 33863 10095
spec 33920 33871 33921
subst 33875 33877 33673 33917 33922
* 51 33864
* 1 33864
+ 33924 33925
* 51 33868
* 5 33868
+ 33927 33928
= 33929 1
+ 33864 33925
+ 33868 33928
= 33932 33918
= 33928 1
* 1 33863
+ 52 33935
* 5 33867
+ 16743 33937
= 33938 1
+ 1 33935
+ 5 33937
= 33941 8
= 33937 1
* 1 33862
+ 2361 33944
* 5 33866
+ 516 33946
= 33947 33729
* 5 8
+ 516 59
= 33949 33950
spec 73 1 30669
spec 33951 2361 33952
refl 33945
law 33954
subst 33948 33944 33667 33953 33955
spec 33951 33862 33952
subst 33943 33945 33668 33956 33957
refl 33940
law 33959
subst 33942 33935 33668 33958 33960
+ 1 33937
= 33938 33962
refl 33936
law 33964
subst 33963 52 1 17119 33965
subst 33939 33940 33871 33961 33966
spec 30683 33863 30684
subst 33934 33936 33871 33967 33968
refl 33931
law 33970
subst 33933 33925 33871 33969 33971
+ 1 33928
= 33929 33973
= 33927 1
* 51 33863
+ 8442 33976
* 51 33867
+ 8442 33978
= 33979 1
+ 51 33976
+ 51 33978
= 33982 263
= 33978 1
* 51 33862
+ 55 33985
* 51 33866
+ 264 33987
= 33988 1
+ 1 33985
+ 5 33987
= 33991 8
= 33987 1
* 51 2361
+ 55 33994
* 51 516
+ 264 33996
= 33997 1
+ 1 33994
+ 5 33996
= 34000 8
spec 56 2361 2513
refl 33999
law 34003
subst 34001 33994 2361 34002 34004
+ 1 33996
= 33997 34006
refl 33995
law 34008
subst 34007 55 1 31117 34009
subst 33998 33999 33862 34005 34010
spec 10195 1 10196
spec 10194 2361 34012
subst 33993 33995 33862 34011 34013
refl 33990
law 34015
subst 33992 33985 33862 34014 34016
+ 1 33987
= 33988 34018
refl 33986
law 34020
subst 34019 55 1 31117 34021
subst 33989 33990 33863 34017 34022
spec 10194 33862 34012
subst 33984 33986 33863 34023 34024
refl 33981
law 34026
subst 33983 33976 33863 34025 34027
+ 1 33978
= 33979 34029
refl 33977
law 34031
subst 34030 8442 51 8478 34032
subst 33980 33981 33864 34028 34033
spec 10191 33863 10197
subst 33975 33977 33864 34034 34035
refl 33926
law 34037
subst 33974 33924 33864 34036 34038
subst 33930 33931 33872 33972 34039
spec 9336 1 9337
spec 9335 33864 34041
subst 33870 33926 33872 34040 34042
subst 33870 33872 33673 33923 34043
* 263 33675
* 9332 33678
= 34046 9333
= 33678 1
* 263 263
* 9332 9332
= 34050 1
+ 263 33862
spec 10093 33862 32955
* 1 263
+ 10189 34054
* 51 9332
* 5 9332
+ 34056 34057
= 34058 1
+ 263 34054
+ 9332 34057
= 34061 10091
= 34057 1
+ 52 2361
+ 16743 516
+ 1 516
= 34065 34066
refl 34064
law 34068
subst 34067 52 1 17119 34069
spec 30683 1 30684
subst 34063 34064 33862 34070 34071
refl 34060
law 34073
subst 34062 34054 33862 34072 34074
+ 1 34057
= 34058 34076
= 34056 1
+ 8442 264
= 34079 1
+ 51 55
+ 51 264
= 34082 263
refl 34081
law 34084
subst 34083 55 1 31117 34085
+ 1 264
= 34079 34087
refl 10190
law 34089
subst 34088 8442 51 8478 34090
subst 34080 34081 263 34086 34091
spec 10191 1 10197
subst 34078 10190 263 34092 34093
refl 34055
law 34095
subst 34077 10189 263 34094 34096
subst 34059 34060 34052 34075 34097
spec 9335 263 34041
subst 34051 34055 34052 34098 34099
subst 34051 34052 33864 34053 34100
* 263 208
* 9332 6
= 34103 9333
refl 34102
law 34105
subst 34104 208 263 17034 34106
* 1 6
= 33678 34108
refl 33675
law 34110
subst 34109 208 263 17034 34111
subst 34048 34102 34049 34107 34112
subst 34048 34049 33864 34101 34113
refl 34045
law 34115
subst 34047 33675 33864 34114 34116
* 1 33678
= 33679 34118
refl 33676
law 34120
subst 34119 208 263 17034 34121
subst 33861 34045 33865 34117 34122
subst 33861 33865 33673 34044 34123
refl 33677
law 34125
subst 33860 33676 33673 34124 34126
subst 33682 33842 33683 33859 34127
subst 33682 33683 33674 33841 34128
subst 33681 33677 33674 34129 34126
+ 51 263
+ 51 33862
* 34131 34132
+ 51 9332
+ 51 33866
* 34134 34135
= 34136 1
+ 1 33871
+ 51 34138
+ 34132 34139
+ 5 33873
+ 51 34141
+ 34135 34142
= 34143 1
+ 33862 34139
+ 51 34145
+ 33866 34142
+ 51 34147
= 34148 263
= 34147 1
+ 2361 34139
+ 1 34151
+ 516 34142
+ 5 34153
= 34154 8
= 34153 1
+ 2361 34138
+ 51 34157
+ 516 34141
+ 51 34159
= 34160 263
= 34159 1
spec 33895 33871 33896
subst 34162 33889 33671 33900 34163
refl 34158
law 34165
subst 34161 34157 33671 34164 34166
spec 33731 34138 33738
subst 34156 34158 33699 34167 34168
refl 34152
law 34170
subst 34155 34151 33699 34169 34171
spec 33902 34139 33903
subst 34150 34152 33700 34172 34173
subst 34150 33700 33673 33701 34174
refl 34146
law 34176
subst 34149 34145 33673 34175 34177
+ 34135 1
+ 51 33901
= 34179 34180
spec 10094 33862 10095
spec 34181 34139 34182
subst 34144 34146 33674 34178 34183
* 51 34132
* 263 34132
+ 34185 34186
* 51 34135
* 9332 34135
+ 34188 34189
= 34190 1
+ 34132 34186
+ 34135 34189
= 34193 34179
= 34189 1
+ 1 33667
+ 34132 34196
+ 5 33684
+ 34135 34198
= 34199 1
+ 33862 34196
+ 51 34201
+ 33866 34198
+ 51 34203
= 34204 263
= 34203 1
+ 2361 34196
+ 1 34207
+ 516 34198
+ 5 34209
= 34210 8
spec 33895 33667 33896
refl 34208
law 34213
subst 34211 34207 33871 34212 34214
spec 33902 34196 33903
subst 34206 34208 34138 34215 34216
refl 34202
law 34218
subst 34205 34201 34138 34217 34219
spec 34181 34196 34182
subst 34200 34202 34139 34220 34221
* 1 34132
+ 34185 34223
* 5 34135
+ 34188 34225
= 34226 1
+ 34132 34223
+ 34135 34225
= 34229 34179
= 34225 1
+ 52 33944
+ 16743 33946
= 34233 1
+ 1 33944
+ 5 33946
= 34236 8
refl 34235
law 34238
subst 34237 33944 33667 33953 34239
+ 1 33946
= 34233 34241
refl 34232
law 34243
subst 34242 52 1 17119 34244
subst 34234 34235 34196 34240 34245
spec 30683 33862 30684
subst 34231 34232 34196 34246 34247
refl 34228
law 34249
subst 34230 34223 34196 34248 34250
+ 1 34225
= 34226 34252
= 34188 1
+ 8442 33985
+ 8442 33987
= 34256 1
+ 51 33985
+ 51 33987
= 34259 263
refl 34258
law 34261
subst 34260 33985 33862 34014 34262
= 34256 34018
refl 34255
law 34265
subst 34264 8442 51 8478 34266
subst 34257 34258 34132 34263 34267
spec 10191 33862 10197
subst 34254 34255 34132 34268 34269
refl 34224
law 34271
subst 34253 34185 34132 34270 34272
subst 34227 34228 34197 34251 34273
spec 9335 34132 34041
subst 34195 34224 34197 34274 34275
subst 34195 34197 34139 34222 34276
refl 34192
law 34278
subst 34194 34186 34139 34277 34279
+ 1 34189
= 34190 34281
refl 34187
law 34283
subst 34282 34185 34132 34270 34284
subst 34191 34192 34140 34280 34285
* 34134 1
+ 55 9333
= 34287 34288
spec 9336 263 9337
spec 34289 34132 34290
subst 34137 34187 34140 34286 34291
subst 34137 34140 33674 34184 34292
* 208 1
s 34294
* 34131 34295
* 34134 33664
= 34297 34287
= 33664 1
+ 33862 51
+ 33866 51
= 34301 1
+ 51 2361
+ 1 34303
spec 31952 2361 31954
+ 2361 51
+ 1 34306
+ 516 51
+ 5 34308
= 34309 8
= 33729 34066
spec 15 2361 2513
spec 34311 51 34312
refl 34307
law 34314
subst 34310 34306 34303 34313 34315
spec 33902 51 33903
subst 34302 34307 34304 34316 34317
subst 34302 34304 34132 34305 34318
s 33862
= 1 34301
+ 33862 0
s 34322
+ 33866 0
s 34324
= 34325 208
add0 33862
law 34327
refl 34323
law 34329
subst 34326 34322 33862 34328 34330
addS 33862 0
law 34332
subst 34302 34323 34320 34331 34333
refl 34300
law 34335
subst 34321 34300 34320 34334 34336
= 33664 208
= 33663 1
* 263 1
* 9332 5
= 34341 1
+ 55 2361
+ 264 516
= 34344 34066
refl 34343
law 34346
subst 34345 55 1 31117 34347
spec 9335 1 34041
subst 34342 34343 33862 34348 34349
= 33663 64
refl 34294
law 34352
subst 34351 208 263 17034 34353
subst 34339 34340 33862 34350 34354
refl 34295
law 34356
subst 34338 34294 33862 34355 34357
subst 34299 34320 34300 34337 34358
subst 34299 34300 34132 34319 34359
refl 34296
law 34361
subst 34298 34295 34132 34360 34362
* 1 33664
= 33665 34364
s 208
= 27318 1
+ 263 51
+ 9332 51
= 34369 1
+ 51 2387
+ 51 16553
= 34372 263
refl 34371
law 34374
subst 34373 2387 263 17018 34375
spec 10093 51 32955
subst 34370 34371 34131 34376 34377
s 263
= 1 34369
+ 263 0
s 34381
+ 9332 0
s 34383
= 34384 208
add0 263
law 34386
refl 34382
law 34388
subst 34385 34381 263 34387 34389
addS 263 0
law 34391
subst 34370 34382 34379 34390 34392
refl 34368
law 34394
subst 34380 34368 34379 34393 34395
= 27318 208
refl 34366
law 34398
subst 34397 208 263 17034 34399
subst 34367 34379 34368 34396 34400
subst 34367 34368 34131 34378 34401
* 34366 34295
refl 34403
law 34404
subst 34365 34366 34131 34402 34405
subst 33666 34296 34133 34363 34406
subst 33666 34133 33674 34293 34407
subst 33666 33674 33677 34130 34408
subst 33662 208 5 17480 34409
mp 33656 33657 34410
intro 34411
mp 33653 2513 34412
intro 34413
gen 34414
mp 211 17473 34415
intro 34416
dne 34417
intro 34418
gen 34419
mp 524 33647 34420
intro 34421
spec 213 1 2513
mp 207 34423 12772
intro 34424
gen 34425
mp 515 34422 34426
intro 34427
imp 493 89
all 34429
= 29301 17
imp 34431 89
all 34432
imp 34433 89
imp 34434 89
imp 307 34435
imp 34436 89
imp 34437 89
all 34438
imp 34439 89
* 208 5
spec 477 34441 2513
spec 34440 17 34442
imp 317 89
all 34444
imp 34445 89
spec 34444 1 2513
imp 29308 317
* 557 1
+ 34449 5
= 34450 285
imp 34451 89
all 34452
imp 34453 89
imp 34454 89
imp 23726 34455
imp 34456 89
imp 34457 23735
all 34458
= 486 292
imp 34460 89
all 34461
imp 34462 89
imp 34463 89
imp 484 34464
imp 34465 89
imp 34466 23745
all 34467
all 34468
spec 506 127 2513
spec 34469 17 34470
spec 34459 5 34471
spec 34448 1 34472
mp 493 34473 2513
mp 502 34447 34474
intro 34475
mp 34446 2513 34476
intro 34477
gen 34478
mp 34430 34443 34479
intro 34480
dne 34481
gen 34482
gen 34483
gen 34484
mp 513 34428 34485
intro 34486
mp 492 2513 29435
intro 34488
dne 34489
mp 484 2513 34490
mp 490 2513 2513
intro 34492
intro 34493
mp 492 2513 34494
intro 34495
dne 34496
spec 637 1 2513
= 1 29448
subst 34499 486 142 2513 29456
subst 12484 486 495 29457 34500
mp 496 34498 34501
intro 34502
mp 639 2513 34503
intro 34504
gen 34505
mp 489 34497 34506
intro 34507
dne 34508
mp 499 34491 34509
intro 34510
intro 34511
gen 34512
gen 34513
gen 34514
gen 34515
mp 507 34487 34516
intro 34517
= 466 183
imp 34519 89
all 34520
imp 34521 89
imp 34522 89
imp 464 34523
imp 34524 89
imp 34525 89
all 34526
imp 34527 89
imp 476 34528
all 34529
= 17485 0
imp 34531 89
all 34532
imp 34533 89
imp 34534 89
imp 17484 34535
imp 34536 89
imp 34537 89
all 34538
imp 34539 89
ind 476
+ 58 0
= 34542 0
imp 34543 89
all 34544
imp 34545 89
imp 34546 89
imp 398 34547
imp 34548 89
spec 34538 0 2513
mp 398 2513 32920
* 208 0
+ 34552 0
= 34553 0
spec 34544 0 2513
* 6 0
+ 34556 0
= 34557 1
mul0 208
law 34559
add0 34552
law 34561
subst 34558 34552 0 34560 34562
mp 34554 34555 34563
intro 34564
mp 34546 34551 34565
intro 34566
mp 34549 34550 34567
intro 34568
mp 34540 34541 34569
+ 742 5
= 34571 279
imp 34572 89
all 34573
imp 34574 89
imp 34575 89
imp 11582 34576
imp 34577 89
imp 34578 89
all 34579
imp 34580 89
mp 470 2513 2513
intro 34582
intro 34583
mp 472 2513 34584
intro 34585
dne 34586
+ 29489 5
= 34588 732
imp 34589 89
all 34590
imp 34591 89
imp 34592 89
imp 17511 34593
imp 34594 89
imp 34595 89
all 34596
imp 34597 89
= 6 279
imp 34599 89
s 183
+ 34601 1
= 34602 732
imp 34603 89
all 34604
imp 34605 89
+ 742 183
= 34607 279
imp 34608 89
all 34609
imp 34610 89
imp 34611 89
imp 34606 34612
imp 34613 89
spec 34596 6 2513
imp 16557 89
= 26623 5
imp 34617 89
all 34618
imp 34619 89
imp 34616 34620
imp 1882 34621
spec 225 6 2513
spec 34622 279 34623
mp 28659 34624 2513
mp 34600 34625 2513
mp 34606 2513 34626
+ 465 6
= 34628 183
spec 34609 1 2513
+ 739 183
= 34631 1
s 466
s 29479
= 34634 208
refl 34633
law 34636
subst 34635 466 17 2513 34637
addS 465 5
law 34639
subst 34632 34633 183 34638 34640
mp 34629 34630 34641
intro 34642
mp 34611 34627 34643
intro 34644
mp 34614 34615 34645
intro 34646
mp 34598 2513 34647
intro 34648
+ 742 0
= 34650 279
imp 34651 89
all 34652
imp 34653 89
imp 34654 89
imp 12431 34655
imp 34656 89
spec 34596 0 2513
spec 398 127 2513
mp 12431 2513 34659
* 279 208
+ 34661 0
= 34662 183
spec 34652 208 2513
+ 29893 0
= 34665 1
+ 465 279
= 29737 1
+ 64 1
+ 64 183
= 34669 34670
= 1 732
= 1 183
refl 6
law 34674
subst 34673 6 279 2513 34675
refl 279
law 34677
subst 34672 279 6 34676 34678
+ 58 6
refl 34680
law 34681
subst 34671 6 279 34679 34682
subst 34668 34628 183 34641 34683
mulS 279 1
law 34685
add0 34661
law 34687
subst 34666 34661 34667 34686 34688
subst 34666 34667 183 34684 34689
mp 34663 34664 34690
intro 34691
mp 34654 34660 34692
intro 34693
mp 34657 34658 34694
intro 34695
mp 34598 2513 34696
intro 34697
mp 34600 34649 34698
intro 34699
dne 34700
mp 34598 2513 34701
intro 34702
gen 34703
mp 469 34587 34704
intro 34705
dne 34706
intro 34707
mp 472 2513 29627
intro 34709
dne 34710
mp 464 34708 34711
mp 34581 2513 34712
intro 34713
gen 34714
mp 475 2513 34715
intro 34716
dne 34717
intro 34718
gen 34719
mp 34530 34570 34720
gen 34721
mp 478 34518 34722
intro 34723
= 8 279
imp 34725 89
all 34726
imp 34727 89
imp 34728 446
imp 407 34729
all 34730
imp 34731 450
imp 34732 89
imp 34733 89
imp 407 34734
imp 34735 89
imp 34736 89
all 34737
imp 34738 89
imp 458 34739
all 34740
imp 1908 446
imp 407 34742
all 34743
imp 34744 215
imp 34745 89
imp 34746 89
imp 407 34747
imp 34748 89
imp 34749 89
all 34750
imp 34751 89
ind 458
= 59 183
imp 34754 89
all 34755
imp 34756 89
imp 1908 34757
imp 407 34758
all 34759
imp 117 89
imp 34760 34761
imp 34762 89
imp 34763 89
imp 398 34764
imp 34765 89
spec 34750 208 2513
= 263 0
imp 34768 89
all 34769
imp 34770 89
spec 196 0 2513
spec 5930 1 5931
spec 5929 0 34773
mp 407 34774 2513
mp 1908 34775 2513
mp 34771 34772 34776
intro 34777
dne 34778
intro 34779
intro 34780
gen 34781
mp 34760 2513 34782
mp 117 34783 15997
intro 34784
mp 34763 34551 34785
intro 34786
mp 34766 34767 34787
intro 34788
mp 34752 34753 34789
= 8 732
imp 34791 89
all 34792
imp 34793 89
imp 34794 446
imp 407 34795
all 34796
imp 794 89
imp 34797 34798
imp 34799 89
imp 34800 89
imp 407 34801
imp 34802 89
imp 34803 89
all 34804
imp 34805 89
* 5 183
= 263 34807
imp 34808 89
all 34809
imp 34810 89
* 17 279
= 59 34812
imp 34813 89
all 34814
imp 34815 89
imp 34728 34816
imp 407 34817
all 34818
= 128 34807
imp 34820 89
all 34821
imp 34822 89
imp 34823 89
imp 34819 34824
imp 34825 89
imp 34826 89
imp 34811 34827
imp 34828 89
spec 34804 34108 2513
spec 414 1 2513
spec 413 6 34831
mp 407 34832 2513
spec 398 5 2513
mp 12792 34833 34834
mp 34811 2513 34835
imp 34673 89
spec 10655 183 10656
imp 540 592
imp 407 34839
spec 34840 1 2513
mp 407 34841 2513
spec 429 17 11583
spec 224 183 29999
mp 34728 34844 2513
mp 34837 34845 2513
mp 464 34843 34846
mp 442 34842 34847
mp 446 34838 34848
mp 34816 2513 34849
intro 34850
= 64 34807
spec 34814 5 2513
= 8808 34812
subst 6045 1 183 2513 6047
* 1 279
= 465 34856
spec 66 183 2513
spec 34857 5 34858
subst 34854 183 1 34855 34859
mp 34852 34853 34860
intro 34861
mp 34816 2513 34862
intro 34863
mp 34837 34851 34864
intro 34865
dne 34866
intro 34867
intro 34868
gen 34869
mp 34819 2513 34870
= 8 34807
imp 34872 89
all 34873
imp 34874 89
spec 14657 1 14658
spec 15882 34108 34876
mp 136 34877 2513
spec 437 1 2513
spec 436 6 34879
mp 12792 34880 34834
mp 34875 34878 34881
mp 34823 34871 34882
intro 34883
mp 34826 34836 34884
intro 34885
mp 34829 34830 34886
intro 34887
intro 34888
mp 136 2513 2513
intro 34890
intro 34891
mp 451 2513 34892
intro 34893
dne 34894
mp 136 34889 34895
intro 34896
mp 449 2513 2513
intro 34898
intro 34899
mp 451 2513 34900
intro 34901
dne 34902
mp 449 34897 34903
intro 34904
mp 452 2513 2513
intro 34906
intro 34907
mp 454 2513 34908
intro 34909
dne 34910
mp 452 34905 34911
intro 34912
mp 454 2513 28625
intro 34914
dne 34915
mp 407 34913 34916
intro 34917
mp 455 34918 2513
mp 34806 2513 34919
intro 34920
gen 34921
mp 457 2513 34922
intro 34923
dne 34924
intro 34925
gen 34926
mp 34741 34790 34927
gen 34928
mp 460 34724 34929
intro 34930
= 128 9903
imp 34932 89
all 34933
imp 34934 89
imp 17149 136
imp 34935 34936
spec 15883 16743 15884
spec 34937 59 34938
= 5 16743
spec 30002 16743 30003
= 1 9901
refl 16743
law 34943
subst 34942 16743 5 16750 34944
mp 34940 34941 34945
mp 17105 34939 34946
= 17141 163
imp 34948 89
all 34949
imp 34950 89
imp 407 34951
imp 11467 34952
spec 16816 51 16826
spec 34953 1 34954
mp 11463 34955 11489
mp 407 34956 2513
mp 17159 34947 34957
intro 34958
gen 34959
gen 34960
mp 438 34931 34961
intro 34962
= 16533 16553
imp 34964 89
all 34965
imp 34966 89
= 14142 18
imp 34968 89
all 34969
imp 34970 89
imp 34971 15880
all 34972
spec 181 5 2513
spec 34973 1 34974
spec 179 51 34975
= 184 16553
imp 34977 89
all 34978
imp 34979 89
= 16533 183
imp 34981 89
all 34982
imp 34983 89
= 16546 279
imp 34985 89
all 34986
imp 34987 89
imp 1882 16550
imp 34988 34989
spec 16604 6 16605
spec 34990 2387 34991
= 16553 6
imp 16566 16550
spec 125 16553 2513
spec 34994 6 34995
subst 34673 6 9332 16578 34675
subst 16566 9332 6 34997 16562
mp 34993 34996 34998
mp 34984 34992 34999
= 7 16553
imp 35001 89
all 35002
imp 35003 89
imp 201 1882
imp 12492 35005
spec 16528 208 16530
spec 35006 2387 35007
mp 188 35008 2513
= 208 2387
spec 17014 2387 17015
subst 17019 2387 263 17018 17032
subst 17013 263 2387 35012 17034
mp 35010 35011 35013
mp 35004 35009 35014
mp 34980 35000 35015
mp 34967 34976 35016
intro 35017
gen 35018
gen 35019
mp 431 34963 35020
intro 35021
= 1718 525
imp 35023 89
all 35024
imp 35025 89
* 127 64
= 35027 69
spec 35024 64 2513
* 142 4889
= 35030 1
* 416 5
* 1763 17
= 35033 8808
refl 35032
law 35035
subst 35034 416 17 2513 35036
= 1 35033
spec 8818 5 9091
subst 35038 35032 35027 35039 35036
subst 35031 35032 69 35037 35040
mp 35028 35029 35041
intro 35042
mp 35026 2513 35043
intro 35044
gen 35045
mp 419 2513 35046
intro 35047
dne 35048
intro 35049
gen 35050
gen 35051
gen 35052
mp 428 35022 35053
intro 35054
+ 8442 1
= 35056 69
imp 35057 89
all 35058
imp 35059 89
= 263 8442
imp 35061 89
all 35062
imp 35063 89
= 35056 5
imp 35065 89
all 35066
imp 35067 89
imp 35068 407
imp 35064 35069
spec 5930 8442 5931
spec 35070 59 35071
= 51 8442
= 51 1
imp 35074 407
spec 125 51 2513
spec 35075 8442 35076
= 1 8442
refl 8442
law 35079
subst 35078 8442 51 8478 35080
mp 35073 35077 35081
mp 35064 35072 35082
= 35056 163
imp 35084 89
all 35085
imp 35086 89
imp 407 35087
imp 666 35088
= 30193 1763
imp 35090 89
all 35091
imp 35092 89
imp 123 35093
imp 536 35094
all 35095
spec 30208 5 30209
spec 35096 51 35097
spec 35089 1 35098
mp 403 35099 2513
mp 407 35100 2513
mp 35060 35083 35101
intro 35102
intro 35103
gen 35104
gen 35105
mp 415 35055 35106
intro 35107
gen 12798
mp 399 35108 35109
intro 35110
= 51 255
imp 35112 89
all 35113
imp 35114 89
imp 35115 89
imp 253 35116
imp 35117 89
= 51 294
imp 35119 89
all 35120
imp 35121 89
imp 35122 89
imp 291 35123
imp 35124 89
+ 13730 2527
s 35126
+ 35127 1
= 35128 327
imp 35129 89
all 35130
imp 35131 89
+ 332 35126
= 51 35133
imp 35134 89
all 35135
imp 35136 89
imp 35137 89
imp 35132 35138
imp 35139 89
+ 17 7648
s 35141
+ 35142 1
= 35143 346
imp 35144 89
all 35145
imp 35146 89
+ 351 35141
= 308 35148
imp 35149 89
all 35150
imp 35151 89
imp 35152 89
imp 35147 35153
imp 35154 89
imp 35155 89
imp 35140 35156
imp 35157 89
imp 317 35158
imp 35125 35159
imp 284 35160
all 35161
all 35162
all 35163
imp 35118 369
imp 35165 89
imp 35166 89
imp 35164 35167
imp 35168 89
imp 35169 89
imp 278 35170
imp 35171 89
imp 35172 89
imp 35118 35173
imp 35174 89
imp 35175 89
all 35176
imp 35177 89
imp 35178 89
all 35179
imp 35180 89
imp 35181 89
all 35182
imp 35183 89
spec 390 51 2513
s 8442
= 247 35186
imp 35187 89
all 35188
imp 35189 89
* 1 35186
+ 35191 51
= 51 35192
imp 35193 89
all 35194
imp 35195 89
imp 35196 89
imp 35190 35197
imp 35198 89
* 279 51
s 35200
= 184 35201
imp 35202 89
all 35203
imp 35204 89
* 1 35201
+ 35206 17
= 51 35207
imp 35208 89
all 35209
imp 35210 89
imp 35211 89
imp 35205 35212
imp 35213 89
s 7922
+ 35215 1
* 325 51
s 35217
= 35216 35218
imp 35219 89
all 35220
imp 35221 89
* 1 35218
+ 35223 7922
= 51 35224
imp 35225 89
all 35226
imp 35227 89
imp 35228 89
imp 35222 35229
imp 35230 89
s 7856
+ 35232 1
= 35233 346
imp 35234 89
all 35235
imp 35236 89
+ 351 7856
= 308 35238
imp 35239 89
all 35240
imp 35241 89
imp 35242 89
imp 35237 35243
imp 35244 89
imp 35245 89
imp 35231 35246
imp 35247 89
imp 317 35248
imp 35214 35249
imp 284 35250
all 35251
all 35252
all 35253
imp 35199 369
imp 35255 89
imp 35256 89
imp 35254 35257
imp 35258 89
imp 35259 89
imp 278 35260
imp 35261 89
imp 35262 89
imp 35199 35263
imp 35264 89
imp 35265 89
all 35266
imp 35267 89
imp 35268 89
all 35269
imp 35270 89
spec 35182 51 2513
= 0 271
imp 35273 89
all 35274
imp 35275 89
imp 35276 89
imp 269 35277
imp 35278 89
= 0 310
imp 35280 89
all 35281
imp 35282 89
imp 35283 89
imp 307 35284
imp 35285 89
+ 13267 2005
s 35287
+ 35288 1
= 35289 35218
imp 35290 89
all 35291
imp 35292 89
+ 35223 35287
= 51 35294
imp 35295 89
all 35296
imp 35297 89
imp 35298 89
imp 35293 35299
imp 35300 89
+ 17 1358
s 35302
+ 35303 1
= 35304 346
imp 35305 89
all 35306
imp 35307 89
+ 351 35302
= 0 35309
imp 35310 89
all 35311
imp 35312 89
imp 35313 89
imp 35308 35314
imp 35315 89
imp 35316 89
imp 35301 35317
imp 35318 89
imp 35286 35319
imp 35214 35320
imp 284 35321
all 35322
all 35323
all 35324
imp 35279 89
imp 35199 35326
imp 35327 89
imp 35328 89
imp 35325 35329
imp 35330 89
imp 35331 89
imp 35279 35332
imp 35333 89
imp 35334 89
imp 35199 35335
imp 35336 89
imp 35337 89
all 35338
imp 35339 89
spec 35269 0 2513
= 263 35186
imp 35342 89
all 35343
imp 35344 89
+ 35191 0
= 0 35346
imp 35347 89
all 35348
imp 35349 89
imp 35350 89
imp 35345 35351
imp 35352 89
= 7 35201
imp 35354 89
all 35355
imp 35356 89
+ 35206 5
= 0 35358
imp 35359 89
all 35360
imp 35361 89
imp 35362 89
imp 35357 35363
imp 35364 89
s 1764
+ 35366 1
= 35367 35218
imp 35368 89
all 35369
imp 35370 89
+ 35223 1764
= 51 35372
imp 35373 89
all 35374
imp 35375 89
imp 35376 89
imp 35371 35377
imp 35378 89
s 1770
+ 35380 1
= 35381 35218
imp 35382 89
all 35383
imp 35384 89
+ 35223 1770
= 0 35386
imp 35387 89
all 35388
imp 35389 89
imp 35390 89
imp 35385 35391
imp 35392 89
imp 35393 89
imp 35379 35394
imp 35395 89
imp 35365 35396
imp 35214 35397
imp 284 35398
all 35399
all 35400
all 35401
imp 35353 89
imp 35199 35403
imp 35404 89
imp 35405 89
imp 35402 35406
imp 35407 89
imp 35408 89
imp 35353 35409
imp 35410 89
imp 35411 89
imp 35199 35412
imp 35413 89
spec 35338 51 2513
+ 246 0
= 35416 35186
spec 35188 0 2513
= 35416 1
= 1 35186
= 35186 1
= 35186 208
refl 35186
law 35423
subst 35422 8442 51 8478 35424
subst 35421 246 9307 9454 35425
subst 35420 35186 9307 35426 35424
+ 9307 0
add0 9307
law 35429
= 35416 6095
refl 35416
law 35432
subst 35431 246 9307 9454 35433
subst 35419 35428 9307 35430 35434
subst 35419 9307 35186 35427 35435
mp 35417 35418 35436
intro 35437
mp 35190 2513 35438
* 0 35186
+ 35440 51
= 51 35441
spec 35194 0 2513
= 1 35441
= 35441 1
= 35441 2387
= 35440 1
* 0 9307
spec 49 9307 2513
= 35440 48
refl 35440
law 35451
subst 35450 35186 9307 35426 35452
subst 35447 35448 0 35449 35453
refl 35441
law 35455
subst 35446 35440 0 35454 35456
subst 35445 8459 51 8460 35457
subst 35444 35441 51 35458 35456
mp 35442 35443 35459
intro 35460
mp 35196 35439 35461
intro 35462
mp 35199 2513 35463
= 9307 35186
spec 35343 51 2513
mp 35465 35466 35427
intro 35467
mp 35345 2513 35468
+ 35440 0
= 0 35470
spec 35348 0 2513
= 1 35470
= 35470 1
+ 0 0
add0 0
law 35476
= 35470 6095
refl 35470
law 35479
subst 35478 35440 0 35454 35480
subst 35474 35475 0 35477 35481
subst 35473 35470 0 35482 35480
mp 35471 35472 35483
intro 35484
mp 35350 35469 35485
intro 35486
mp 35353 2513 35487
= 280 127
imp 35489 89
all 35490
imp 35491 89
spec 196 17 2513
= 733 0
imp 35494 89
all 35495
imp 35496 89
imp 112 12435
imp 35497 35498
spec 24469 0 24470
spec 35499 17 35500
mp 284 35501 2513
mp 11604 35502 11606
mp 35492 35493 35503
intro 35504
dne 35505
intro 35506
intro 35507
intro 35508
gen 35509
gen 35510
gen 35511
mp 35402 2513 35512
mp 35353 35464 35487
intro 35514
mp 35405 35513 35515
intro 35516
mp 35408 35488 35517
intro 35518
mp 35411 35464 35519
intro 35520
mp 35414 35415 35521
intro 35522
mp 35340 35341 35523
intro 35524
mp 35271 35272 35525
intro 35526
mp 35184 35185 35527
intro 35528
gen 35529
gen 35530
mp 394 35111 35531
intro 35532
imp 132 89
= 236 235
= 235 11289
imp 35536 11635
imp 32925 35537
= 11289 236
imp 35539 1434
imp 15880 35540
all 35541
spec 241 5 2513
spec 35542 17 35543
spec 35538 1 35544
imp 34798 540
spec 221 17 2513
spec 35546 5 35547
mp 35534 35548 2513
mp 551 35545 35549
* 127 6
= 1 35551
refl 235
law 35553
subst 35552 235 236 2513 35554
mp 35535 35550 35555
subst 1942 5 17 35556 8440
mp 37 2513 35557
intro 35558
= 11289 235
imp 35560 29478
imp 147 35561
* 142 208
= 35563 236
imp 35564 12251
imp 14161 35565
all 35566
spec 241 17 2513
spec 35567 5 35568
spec 35562 1 35569
mp 132 35570 2513
mp 237 35571 2513
mp 37 2513 35572
intro 35573
mp 35534 35559 35574
intro 35575
dne 35576
intro 35577
gen 35578
gen 35579
gen 35580
mp 245 35533 35581
intro 35582
= 34108 0
= 142 143
= 1 19099
refl 11979
law 35587
subst 35586 11979 127 11981 35588
subst 35585 0 1 6048 35589
subst 14251 128 17 2513 35590
intro 35591
= 34669 0
= 31213 0
imp 35594 206
spec 233 64 2513
spec 35595 1 35596
+ 4889 5
= 35598 1
= 1 34807
mulS 1 5
law 35601
refl 34108
law 35603
subst 35600 34108 34669 35602 35604
subst 35599 34108 0 2513 35605
mp 35593 35597 35606
mp 206 35592 35607
intro 35608
+ 35551 34108
+ 35551 0
= 35610 35611
+ 1 34807
= 35613 6095
= 34807 0
imp 35614 35615
+ 1 34812
= 35617 13
= 34812 5
imp 35618 35619
all 35620
spec 46 34108 2513
spec 35621 0 35622
spec 35616 35551 35623
* 142 183
+ 35625 34807
= 35626 1
* 128 6
* 9885 183
= 35629 1
* 17 6
* 127 183
= 35632 1
+ 35625 0
= 1 35634
add0 35551
law 35636
refl 35611
law 35638
subst 35635 35611 35551 35637 35639
= 1 35625
refl 35551
law 35642
subst 35641 35551 35631 2513 35643
subst 35633 35551 35611 35640 35644
* 1 183
= 35629 35646
refl 35628
law 35648
subst 35647 128 17 2513 35649
subst 35630 35631 35611 35645 35650
+ 2372 127
+ 64 35652
+ 1 35653
= 1 35629
* 9606 9332
+ 5 142
* 35657 9600
= 35658 1
+ 1 64
+ 35660 35652
+ 33176 1
+ 5 31213
= 35662 35663
spec 22 64 30577
spec 35664 35652 35665
* 1 9332
* 127 9332
+ 35667 35668
* 5 9600
* 142 9600
+ 35670 35671
= 35672 1
+ 35660 35668
+ 33176 35671
= 35675 35662
= 35671 1
+ 127 2372
spec 13275 2372 13276
+ 9903 163
+ 10888 161
= 35681 1
+ 127 163
+ 142 161
= 35684 143
refl 35683
law 35686
subst 35685 163 2372 9055 35687
= 35681 33458
spec 53 127 2513
refl 35680
law 35691
subst 35689 9903 127 35690 35692
subst 35682 35683 35678 35688 35693
* 142 263
+ 10888 1718
= 35695 35696
spec 33243 51 33244
spec 35697 5 35698
subst 35677 35680 35678 35694 35699
subst 35677 35678 35652 35679 35700
refl 35674
law 35702
subst 35676 35668 35652 35701 35703
+ 1 35671
= 35672 35705
= 35670 1
+ 52 64
+ 16743 4889
+ 1 4889
= 35709 35710
refl 35708
law 35712
subst 35711 52 1 17119 35713
spec 30683 5 30684
subst 35707 35708 35660 35714 35715
refl 35669
law 35717
subst 35706 35667 35660 35716 35718
subst 35673 35674 35661 35704 35719
* 35657 1
+ 59 1718
= 35721 35722
spec 79 127 30694
spec 35723 9332 35724
subst 35659 35669 35661 35720 35725
subst 35659 35661 35654 35666 35726
* 9606 6
* 35657 183
= 35729 35721
refl 35728
law 35731
subst 35730 6 9332 16578 35732
spec 13275 1 13276
subst 35647 128 9606 35734 35649
subst 35630 35728 35656 35733 35735
subst 35630 35656 35654 35727 35736
subst 35655 35628 35654 35737 35649
+ 35652 35660
+ 2266 142
+ 35740 33176
= 35741 1
+ 64 127
+ 1 35743
+ 2372 35744
+ 4889 142
+ 5 35746
+ 2266 35747
= 35748 1
+ 2372 35743
+ 1 35750
+ 2266 35746
+ 5 35752
= 35753 8
+ 2266 31213
+ 4889 10562
= 35755 35756
spec 33364 64 33365
spec 35757 127 35758
refl 35751
law 35760
subst 35754 35750 35653 35759 35761
spec 33364 1 33365
spec 32442 35743 35763
subst 35749 35751 35654 35762 35764
+ 127 35660
+ 2372 35766
+ 142 33176
+ 2266 35768
= 35769 10562
= 35768 1
+ 127 64
+ 1 35772
+ 142 4889
+ 5 35774
= 35775 8
spec 13275 64 13276
refl 35773
law 35778
subst 35776 35772 35743 35777 35779
spec 9760 64 30996
subst 35771 35773 35744 35780 35781
refl 35767
law 35783
subst 35770 35766 35744 35782 35784
+ 35740 1
+ 2266 143
= 35786 35787
+ 10491 5
+ 35789 1
= 35790 33360
all 35791
spec 23 2372 2513
spec 35792 127 35793
spec 35788 35660 35794
subst 35742 35767 35745 35785 35795
subst 35742 35745 35654 35765 35796
+ 35652 34108
+ 35740 34807
= 35799 35786
= 34807 1
= 34807 59
subst 35802 6 9332 16578 35604
subst 35801 35667 35660 35716 35803
refl 35798
law 35805
subst 35800 34108 35660 35804 35806
= 35626 35613
= 35625 1
= 35625 1718
subst 35810 6 9332 16578 35643
subst 35809 35668 35652 35701 35811
refl 35610
law 35813
subst 35808 35551 35652 35812 35814
subst 35627 35798 35739 35807 35815
subst 35627 35739 35654 35797 35816
subst 35627 35654 35628 35738 35817
subst 35627 35628 35611 35651 35818
mp 35612 35624 35819
mp 35584 35609 35820
mp 29478 2513 35821
intro 35822
gen 35823
mp 131 2513 35824
intro 35825
dne 35826
intro 35827
intro 35828
gen 35829
gen 35830
gen 35831
mp 242 35583 35832
intro 35833
+ 5 208
= 35835 0
= 208 0
imp 35836 35837
imp 232 35838
all 35839
= 6095 0
imp 35841 12752
ind 232
mp 35842 35843 12768
= 9 0
nz 8
law 35846
s 18
= 35848 1
+ 17 6
= 1 35850
addS 5 1
law 35852
refl 35835
law 35854
subst 35851 35835 9 35853 35855
subst 35849 35835 0 2513 35856
mp 35845 35847 35857
intro 35858
dne 35859
intro 35860
intro 35861
gen 35862
mp 35840 35844 35863
gen 35864
mp 234 35834 35865
intro 35866
spec 16528 1 16530
spec 3073 5 35868
spec 29024 1 29025
mp 123 35870 2513
mp 202 35871 2513
mp 201 35869 35872
mp 219 35873 2513
mp 28700 28701 35874
intro 35875
dne 35876
intro 35877
intro 35878
gen 35879
gen 35880
mp 230 35867 35881
intro 35882
mp 207 34423 2513
= 733 127
imp 35885 89
all 35886
imp 35887 89
spec 35886 1 2513
+ 732 5
= 35890 1
= 1 148
refl 150
law 35893
subst 35892 150 17 2513 35894
subst 1922 17 150 35895 7854
= 35890 143
+ 51 9606
+ 127 208
+ 142 6
= 1 35900
= 35900 1
+ 127 263
+ 142 9332
= 35904 1
+ 51 128
+ 51 9885
= 35907 263
refl 35906
law 35909
subst 35908 128 9606 35734 35910
+ 142 263
+ 51 143
= 35912 35913
spec 30988 51 30989
spec 35914 1 35915
subst 35905 35906 35898 35911 35916
= 35900 143
refl 35899
law 35919
subst 35918 208 263 17034 35920
subst 35902 35903 35898 35917 35921
subst 35901 35899 35898 35922 35920
+ 19060 5
= 35924 1
+ 19060 1
= 35926 35913
spec 10094 127 10095
spec 35927 1 35928
subst 35925 35906 35898 35911 35929
= 35890 13
refl 280
law 35932
subst 35931 279 9898 31523 35933
subst 35891 17054 35898 35930 35934
subst 35891 35898 35899 35923 35935
subst 35897 208 5 17480 35936
subst 35891 150 17 35896 35937
mp 3068 35889 35938
intro 35939
mp 35888 2513 35940
intro 35941
gen 35942
mp 211 35884 35943
intro 35944
dne 35945
mp 3071 2513 35946
intro 35947
= 127 128
= 1 11979
refl 16568
law 35951
subst 35950 16568 17 33310 35952
subst 35949 0 1 6048 35953
subst 12230 25 5 2513 35954
mp 37 2513 35955
intro 35956
dne 35957
mp 3071 2513 35958
intro 35959
mp 207 35948 35960
intro 35961
dne 35962
mp 3071 2513 35963
intro 35964
gen 35965
mp 122 2513 35966
intro 35967
dne 35968
intro 35969
intro 35970
gen 35971
gen 35972
mp 226 35883 35973
intro 35974
= 8 183
imp 35976 89
all 35977
imp 35978 89
imp 3276 35979
all 35980
imp 221 35981
all 35982
imp 112 89
imp 35984 1908
all 35985
ind 221
mp 112 2513 7441
intro 35988
dne 35989
intro 35990
gen 35991
mp 35986 35987 35992
spec 190 1 2513
spec 189 17 35994
spec 35546 1 2513
imp 794 12459
spec 190 17 2513
spec 35997 1 35998
mp 136 35999 2513
subst 12435 208 5 17480 36000
mp 3071 2513 36001
intro 36002
mp 450 35996 36003
mp 442 35995 36004
subst 34794 208 5 17480 36005
mp 11498 2513 36006
intro 36007
gen 36008
mp 211 35884 36009
intro 36010
dne 36011
mp 35979 2513 36012
intro 36013
spec 112 6 2513
subst 34728 0 1 6048 36015
mp 35979 2513 36016
intro 36017
mp 207 36014 36018
intro 36019
dne 36020
intro 36021
gen 36022
intro 36023
gen 36024
mp 35983 35993 36025
mp 222 35975 36026
intro 36027
imp 35837 89
= 6 208
imp 36030 89
all 36031
imp 36032 89
imp 36029 36033
imp 213 36034
all 36035
imp 12752 89
= 0 208
imp 36038 89
all 36039
imp 36040 89
imp 36037 36041
ind 213
mp 12752 2513 2570
intro 36044
dne 36045
intro 36046
mp 36042 36043 36047
= 208 208
spec 36031 1 2513
refl 208
law 36051
mp 36049 36050 36052
intro 36053
intro 36054
intro 36055
gen 36056
mp 36036 36048 36057
mp 214 36028 36058
intro 36059
mp 201 35869 2513
spec 124 5 17116
subst 1942 5 1 2513 8440
mp 6045 36062 36063
mp 219 36061 36064
mp 28700 28701 36065
intro 36066
intro 36067
gen 36068
gen 36069
mp 205 36060 36070
intro 36071
nz 1
law 36073
= 35835 13192
+ 1 6
= 36076 6095
= 6 0
imp 36077 36078
+ 1 183
= 36080 13
= 183 5
imp 36081 36082
all 36083
spec 46 208 2513
spec 36084 0 36085
spec 36079 5 36086
= 35850 1
= 1 16568
refl 13192
law 36090
subst 36089 13192 5 13194 36091
subst 32935 5 13192 36092 2513
+ 17 9332
= 36094 1
+ 17 263
= 36096 32943
spec 30832 51 30833
spec 36097 1 36098
subst 36095 10092 32932 32942 36099
= 35850 25
subst 36101 208 263 17034 35855
subst 36088 31951 32932 36100 36102
subst 36088 32932 7 32953 36103
subst 36088 7 13192 36093 36104
mp 36075 36087 36105
mp 35837 36074 36106
mp 89 2513 36107
intro 36108
gen 36109
mp 194 2513 36110
intro 36111
dne 36112
intro 36113
gen 36114
mp 197 36072 36115
intro 36116
spec 12490 1 2513
+ 279 5
= 36119 208
= 1 150
refl 25
law 36122
subst 36121 25 5 2513 36123
subst 1942 5 25 36124 8440
= 36119 1
+ 51 42
s 25
s 150
= 1 36129
= 36129 1
+ 42 51
+ 13641 51
= 36133 1
+ 1 9600
spec 31952 17 31954
+ 1 2370
+ 5 8251
= 36138 8
refl 36137
law 36140
subst 36139 2370 9600 9609 36141
+ 13641 1
= 36143 30830
spec 22 17 30577
spec 36144 51 36145
subst 36134 36137 36135 36142 36146
subst 36134 36135 36127 36136 36147
s 42
= 1 36133
+ 42 0
s 36151
+ 13641 0
s 36153
= 36154 208
add0 42
law 36156
refl 36152
law 36158
subst 36155 36151 42 36157 36159
addS 42 0
law 36161
subst 36134 36152 36149 36160 36162
refl 36132
law 36164
subst 36150 36132 36149 36163 36165
= 36129 208
refl 36128
law 36168
subst 36167 25 42 13673 36169
subst 36131 36149 36132 36166 36170
subst 36131 36132 36127 36148 36171
subst 36130 36128 36127 36172 36169
+ 9898 5
= 36174 1
+ 51 150
= 36176 263
refl 32943
law 36178
subst 36177 25 42 13673 36179
= 17054 35906
spec 10094 17 10095
spec 36181 1 36182
subst 36175 32943 36127 36180 36183
= 36119 13
refl 184
law 36186
subst 36185 183 9600 33320 36187
subst 36126 17002 36127 36184 36188
subst 36126 36127 36128 36173 36189
subst 36120 25 5 36125 36190
mp 185 36118 36191
intro 36192
mp 12492 2513 36193
intro 36194
gen 36195
mp 122 2513 36196
intro 36197
dne 36198
intro 36199
gen 36200
gen 36201
mp 191 36117 36202
intro 36203
spec 145 1 2513
+ 128 5
= 36206 18
= 14142 128
= 9885 127
imp 36208 36209
= 16626 8
= 16625 5
imp 36211 36212
all 36213
spec 40 128 2513
spec 36214 17 36215
spec 36210 5 36216
+ 9885 17
= 36218 1
+ 1 13641
+ 148 5
= 1 36221
= 36221 1
+ 13933 5
= 36224 1
+ 5 9606
spec 32 127 30848
+ 17 9885
= 36228 25
refl 30830
law 36230
subst 36229 128 9606 35734 36231
+ 13933 1
+ 17 143
= 36233 36234
spec 30535 127 30536
spec 36235 1 36236
subst 36225 30830 36226 36232 36237
subst 36225 36226 36220 36227 36238
= 36221 13
refl 174
law 36241
subst 36240 150 13641 13958 36242
subst 36223 36143 36220 36239 36243
subst 36222 174 36220 36244 36242
+ 9606 5
+ 35657 17
= 36247 1
+ 1 150
+ 5 148
= 36250 8
refl 36249
law 36252
subst 36251 150 13641 13958 36253
+ 35657 1
= 36255 9759
spec 22 127 30577
spec 36256 5 36257
subst 36248 36249 36220 36254 36258
= 36218 42
refl 36206
law 36261
subst 36260 128 9606 35734 36262
subst 36219 36246 36220 36259 36263
subst 36219 36220 174 36245 36264
subst 36219 174 18 2513 36265
mp 36207 36217 36266
mp 129 36205 36267
intro 36268
mp 147 2513 36269
intro 36270
gen 36271
mp 177 2513 36272
intro 36273
dne 36274
intro 36275
gen 36276
gen 36277
gen 36278
mp 182 36204 36279
intro 36280
+ 1583 1
= 36282 161
imp 36283 89
all 36284
imp 36285 89
+ 5226 1
= 36287 1583
imp 36288 89
all 36289
imp 36290 89
+ 2372 1718
+ 1583 36292
= 36293 161
spec 36289 36292 2513
+ 2266 64
+ 5226 36296
= 36297 2375
= 1 30428
refl 648
law 36300
subst 36299 648 142 2513 36301
subst 6152 142 648 36302 6610
* 30428 5
+ 2266 36304
+ 5226 36305
* 30428 1
= 36306 36307
= 1 9885
refl 128
law 36310
subst 36309 128 17 2513 36311
subst 1922 17 128 36312 7854
= 36306 1
+ 2372 10491
+ 11307 36315
+ 64 36316
* 648 128
* 30428 9885
= 1 36319
= 36319 1
+ 5 308
* 36322 9606
+ 17 285
* 36324 35657
= 36325 1
+ 64 2372
+ 11307 10491
+ 36327 36328
+ 4889 2266
+ 1358 11003
+ 36330 36331
= 36332 1
+ 2372 36328
+ 64 36334
+ 2266 36331
+ 4889 36336
= 36337 31213
+ 2266 30506
+ 1358 10562
= 36339 36340
spec 33364 11307 33365
spec 36341 10491 36342
refl 36335
law 36344
subst 36338 36334 36316 36343 36345
+ 36330 1
= 36347 35756
spec 31322 2372 31323
spec 36348 36328 36349
subst 36333 36335 36317 36346 36350
* 5 9606
* 308 9606
+ 36352 36353
* 17 35657
* 285 35657
+ 36355 36356
= 36357 1
+ 36327 36353
+ 36330 36356
= 36360 36347
= 36356 1
+ 1359 1583
+ 7921 5226
= 36364 1
+ 11307 1583
+ 1358 5226
= 36367 30506
spec 19167 127 19168
refl 36366
law 36370
subst 36368 1583 10491 36369 36371
+ 1 5226
= 36364 36373
refl 36363
law 36375
subst 36374 1359 11307 31056 36376
subst 36365 36366 36328 36372 36377
spec 14431 1 14432
spec 19266 127 36379
subst 36362 36363 36328 36378 36380
refl 36359
law 36382
subst 36361 36353 36328 36381 36383
+ 1 36356
= 36357 36385
= 36355 1
+ 59 2372
+ 69 2266
= 36389 10563
refl 36388
law 36391
subst 36390 59 64 9011 36392
spec 9030 1 9031
spec 72 127 36394
subst 36387 36388 36327 36393 36395
refl 36354
law 36397
subst 36386 36352 36327 36396 36398
subst 36358 36359 36329 36384 36399
* 36324 1
+ 70 2488
= 36401 36402
* 150 1
+ 416 59
= 36404 36405
all 36406
spec 80 5 2513
spec 36407 308 36408
spec 36403 9606 36409
subst 36326 36354 36329 36400 36410
subst 36326 36329 36317 36351 36411
* 36322 128
* 36324 9885
= 36414 36401
refl 36413
law 36416
subst 36415 128 9606 35734 36417
* 1 9885
= 36319 36419
spec 13741 5 13742
refl 36318
law 36422
subst 36420 648 36322 36421 36423
subst 36321 36413 36323 36418 36424
subst 36321 36323 36317 36412 36425
subst 36320 36318 36317 36426 36423
+ 11307 2372
+ 64 36428
+ 10491 36429
+ 1358 2266
+ 4889 36431
+ 11003 36432
= 36433 1
+ 10491 36428
+ 64 36435
+ 11003 36431
+ 4889 36437
= 36438 31213
= 36437 1
+ 10491 2372
+ 11307 36441
+ 11003 2266
+ 1358 36443
= 36444 30506
+ 11003 1
+ 1 11003
= 36446 36447
spec 15 10491 2513
spec 36448 2372 36449
refl 36442
law 36451
subst 36445 36441 36315 36450 36452
+ 11003 30506
+ 1358 36446
= 36454 36455
+ 11104 8
+ 11104 1
+ 5 36458
= 36457 36459
all 36460
spec 34 10491 2513
spec 36461 11307 36462
spec 36456 2372 36463
subst 36440 36442 36316 36453 36464
refl 36436
law 36466
subst 36439 36435 36316 36465 36467
+ 11003 31213
+ 4889 36446
= 36469 36470
spec 36461 64 36462
spec 36471 36428 36472
subst 36434 36436 36317 36468 36473
* 648 1
+ 2372 36475
+ 10491 36476
+ 11003 36305
= 36478 36446
= 36305 1
+ 64 11307
+ 2372 36481
+ 4889 1358
+ 2266 36483
= 36484 1
+ 2372 11307
+ 64 36486
+ 2266 1358
+ 4889 36488
= 36489 31213
spec 10564 11307 10565
refl 36487
law 36492
subst 36490 36486 36428 36491 36493
spec 35757 11307 35758
subst 36485 36487 36429 36494 36495
= 36305 10562
= 36304 1
* 36322 1
* 36324 5
= 36500 1
+ 59 1359
+ 69 7921
= 36503 1
+ 64 1359
+ 4889 7921
= 36506 31213
refl 36505
law 36508
subst 36507 1359 11307 31056 36509
= 36503 14400
refl 36502
law 36512
subst 36511 59 64 9011 36513
subst 36504 36505 36481 36510 36514
spec 36403 1 36409
subst 36501 36502 36481 36515 36516
= 36304 64
refl 36475
law 36519
subst 36518 648 36322 36421 36520
subst 36498 36499 36481 36517 36521
refl 36476
law 36523
subst 36497 36475 36481 36522 36524
subst 36480 36482 36429 36496 36525
refl 36477
law 36527
subst 36479 36476 36429 36526 36528
+ 1 36305
= 36306 36530
+ 1583 36476
refl 36532
law 36533
subst 36531 1583 10491 36369 36534
subst 36314 36477 36430 36529 36535
subst 36314 36430 36317 36474 36536
subst 36314 36317 36318 36427 36537
subst 36308 128 17 36313 36538
subst 36298 648 142 36303 36539
mp 36294 36295 36540
intro 36541
mp 36291 2513 36542
intro 36543
gen 36544
mp 131 2513 36545
intro 36546
dne 36547
mp 36286 2513 36548
intro 36549
gen 36550
mp 146 2513 36551
intro 36552
dne 36553
intro 36554
intro 36555
gen 36556
gen 36557
gen 36558
gen 36559
mp 173 36281 36560
intro 36561
+ 308 127
+ 36563 1
= 36564 148
imp 36565 89
all 36566
imp 36567 89
+ 285 142
+ 36569 1
= 36570 36563
imp 36571 89
all 36572
imp 36573 89
+ 36563 8
= 36575 148
spec 36572 8 2513
+ 36569 18
= 36578 9606
+ 30428 1
= 36578 36580
= 36578 1
+ 127 308
+ 5 36583
+ 1 36584
+ 648 128
+ 30428 9885
= 1 36587
= 36587 1
+ 36322 9606
+ 36324 35657
= 36591 1
+ 1 36583
+ 5 36593
spec 32 36583 30848
+ 308 9606
+ 5 36596
+ 285 35657
+ 17 36598
= 36599 25
= 36598 1
+ 1 36563
+ 5 36569
= 36603 8
spec 13741 127 13742
refl 36602
law 36606
subst 36604 36563 36583 36605 36607
+ 292 8
+ 5 6021
= 36609 36610
all 36611
spec 34 308 2513
spec 36612 1 36613
spec 13632 127 36614
subst 36601 36602 36593 36608 36615
refl 36597
law 36617
subst 36600 36596 36593 36616 36618
+ 36324 1
+ 17 5921
= 36620 36621
spec 30535 308 30536
spec 36622 9606 36623
subst 36592 36597 36594 36619 36624
subst 36592 36594 36585 36595 36625
+ 36322 128
+ 36324 9885
= 36628 36620
refl 36627
law 36630
subst 36629 128 9606 35734 36631
+ 1 9885
= 36587 36633
refl 36586
law 36635
subst 36634 648 36322 36421 36636
subst 36589 36627 36590 36632 36637
subst 36589 36590 36585 36626 36638
subst 36588 36586 36585 36639 36636
+ 36583 13
+ 142 285
+ 36642 14085
= 36643 1
+ 1 36322
+ 127 36645
+ 5 36324
+ 142 36647
= 36648 1
+ 127 36322
+ 1 36650
+ 142 36324
+ 5 36652
= 36653 8
+ 142 25
= 36655 36234
spec 30988 5 30989
spec 36656 308 36657
refl 36651
law 36659
subst 36654 36650 36584 36658 36660
spec 9760 36322 30996
subst 36649 36651 36585 36661 36662
+ 308 13
+ 127 36664
+ 285 14085
+ 142 36666
= 36667 143
= 36666 1
+ 1 648
+ 5 30428
= 36671 8
refl 36670
law 36673
subst 36672 648 36322 36421 36674
spec 13632 5 36614
subst 36669 36670 36645 36675 36676
refl 36665
law 36678
subst 36668 36664 36645 36677 36679
+ 36642 1
+ 142 5921
= 36681 36682
= 14153 30985
all 36684
spec 23 127 2513
spec 36685 308 36686
spec 36683 13 36687
subst 36644 36665 36646 36680 36688
subst 36644 36646 36585 36663 36689
+ 36583 8
+ 36642 18
= 36692 36681
refl 36691
law 36694
subst 36693 8 13 14107 36695
+ 1 18
= 36578 36697
refl 36575
law 36699
subst 36698 36563 36583 36605 36700
subst 36582 36691 36641 36696 36701
subst 36582 36641 36585 36690 36702
subst 36582 36585 36586 36640 36703
subst 36581 128 17 36313 36704
subst 36579 648 142 36303 36705
mp 36576 36577 36706
intro 36707
mp 36574 2513 36708
intro 36709
gen 36710
mp 131 2513 36711
intro 36712
dne 36713
mp 36568 2513 36714
intro 36715
gen 36716
mp 146 2513 36717
intro 36718
dne 36719
intro 36720
intro 36721
gen 36722
gen 36723
gen 36724
gen 36725
mp 160 36562 36726
intro 36727
= 9758 17
spec 12477 8 2513
+ 308 18
= 36731 1
= 36731 13
= 1 16625
subst 36734 9885 127 2513 28293
subst 8495 127 9885 36735 8497
+ 1 35657
+ 16625 5
= 1 36738
= 36738 1
+ 28472 5
= 36741 1
+ 5 12600
spec 32 142 30848
+ 17 648
= 36745 25
spec 13396 1 13397
refl 9759
law 36748
subst 36746 143 12600 36747 36749
+ 28472 1
+ 17 5912
= 36751 36752
spec 30535 142 30536
spec 36753 1 36754
subst 36742 9759 36743 36750 36755
subst 36742 36743 36737 36744 36756
= 36738 13
spec 13396 5 13397
refl 14142
law 36760
subst 36758 9885 35657 36759 36761
subst 36740 36255 36737 36757 36762
subst 36739 14142 36737 36763 36761
+ 142 13
+ 308 14085
= 36766 1
+ 5 16625
= 36768 8
refl 36633
law 36770
subst 36769 9885 35657 36759 36771
spec 13633 1 13634
spec 30987 5 36773
subst 36767 36633 36737 36772 36774
= 36731 5912
refl 9758
law 36777
subst 36776 8 13 14107 36778
subst 36732 36765 36737 36775 36779
subst 36732 36737 14142 36764 36780
subst 36733 9885 127 36736 36781
subst 36732 128 17 36313 36782
mp 36729 36730 36783
intro 36784
mp 12479 2513 36785
intro 36786
gen 36787
mp 131 2513 36788
intro 36789
dne 36790
mp 15880 2513 36791
intro 36792
gen 36793
mp 131 2513 36794
intro 36795
dne 36796
intro 36797
intro 36798
gen 36799
gen 36800
gen 36801
mp 141 36728 36802
intro 36803
= 13192 1
spec 121 0 2513
= 16568 1
subst 36807 5 1 2513 13194
mp 36805 36806 36808
intro 36809
intro 36810
gen 36811
gen 36812
mp 126 36804 36813
intro 36814
= 2387 208
spec 115 51 2513
= 1 6
subst 36818 208 263 17034 36052
subst 17020 263 208 36819 17018
mp 36816 36817 36820
intro 36821
gen 36822
mp 118 36815 36823
intro 36824
spec 110 1 2513
mp 3 36826 12180
intro 36827
gen 36828
mp 113 36825 36829
intro 36830
= 6095 1
spec 105 0 2513
mp 36832 36833 17024
intro 36834
gen 36835
mp 108 36831 36836
intro 36837
= 19647 0
spec 100 0 2513
mul0 1
law 36841
mp 36839 36840 36842
intro 36843
gen 36844
mp 103 36838 36845
intro 36846
spec 95 1 2513
mp 56 36848 31117
intro 36849
gen 36850
mp 98 36847 36851
intro 36852
spec 90 51 2513
mp 53 36854 17119
intro 36855
gen 36856
mp 93 36853 36857
intro 36858
* 69 208
* 17 236
= 36860 36861
imp 84 36862
all 36863
* 59 0
* 5 19647
= 36865 36866
ind 84
* 69 0
= 36869 1
= 8463 70
= 1 12754
refl 19647
law 36873
subst 36872 19647 0 36842 36874
refl 12754
law 36876
subst 36871 0 19647 36875 36877
= 1 8463
mul0 5
law 36880
subst 36879 12754 0 36881 36877
subst 2561 12754 36866 36878 36882
mul0 59
law 36884
subst 36870 0 36866 36883 36885
mp 36867 36868 36886
* 525 6
= 36888 1
+ 82 69
+ 8591 525
= 36891 1
+ 83 69
+ 33590 525
= 36894 1
+ 59 5
* 17 36896
+ 69 17
* 127 36898
= 36899 416
= 1 35631
mulS 5 1
law 36902
refl 236
law 36904
subst 36901 236 36896 36903 36905
refl 36897
law 36907
subst 36900 36896 236 36906 36908
= 1 36899
* 127 1733
+ 33590 416
= 36911 36912
spec 8888 59 8889
spec 36913 5 36914
subst 36910 36897 36893 36915 36908
subst 36895 36897 36861 36909 36916
= 36891 4928
refl 36890
law 36919
subst 36918 82 83 2513 36920
subst 36892 36893 36861 36917 36921
mulS 69 1
law 36923
subst 36889 36890 36861 36922 36924
intro 36925
gen 36926
mp 36864 36887 36927
gen 36928
gen 36929
mp 87 36859 36930
intro 36931
* 14117 5
= 36933 1
* 1 18
* 5 14117
= 36936 1
+ 8808 64
+ 2372 4889
= 36939 1
+ 70 64
+ 163 4889
= 36942 11929
spec 66 1 2513
spec 65 5 36944
refl 36941
law 36946
subst 36943 64 59 36945 36947
= 36939 35710
spec 65 17 36944
refl 36938
law 36951
subst 36949 8808 70 36950 36952
subst 36940 36941 77 36948 36953
* 5 128
+ 2372 59
= 36955 36956
spec 73 17 30669
spec 36957 5 36958
subst 36937 36938 77 36954 36959
* 14117 1
* 1 14117
= 36961 36962
spec 66 18 2513
spec 36963 1 36964
subst 36934 36935 77 36960 36965
gen 36966
gen 36967
gen 36968
mp 81 36932 36969
intro 36970
* 17 35835
+ 69 235
= 36972 36973
imp 72 36974
all 36975
* 5 6095
+ 59 12754
= 36977 36978
ind 72
* 17 13192
= 36981 1
= 69 1
+ 59 0
+ 69 0
= 36985 1733
refl 36984
law 36987
subst 36986 0 12754 36882 36988
= 1 36985
add0 59
law 36991
subst 36990 36984 59 36992 36988
subst 36983 36984 36978 36989 36993
= 36981 70
refl 36977
law 36996
subst 36995 6095 1 17024 36997
subst 36982 59 36978 36994 36998
mp 36979 36980 36999
* 127 35850
= 37001 1
* 17 9
* 127 35848
= 37004 1
+ 68 17
* 127 18
+ 37007 127
= 37008 1
+ 71 17
+ 525 163
+ 37011 127
= 37012 1
+ 70 17
+ 69 37014
+ 163 127
+ 525 37016
= 37017 2100
mulS 17 1
law 37019
subst 35552 235 37014 37020 35554
refl 37015
law 37022
subst 37018 37014 235 37021 37023
+ 37011 1
+ 525 11929
= 37025 37026
+ 4852 1
+ 2131 8
= 37028 37029
all 37030
spec 23 69 2513
spec 37031 70 37032
spec 37027 17 37033
subst 37013 37015 36973 37024 37034
= 37008 9606
refl 37006
law 37037
subst 37036 68 71 2513 37038
subst 37009 37010 36973 37035 37039
mulS 17 8
law 37041
subst 37005 37006 36973 37040 37042
= 37001 416
refl 36972
law 37045
subst 37044 35835 9 35853 37046
subst 37002 37003 36973 37043 37047
intro 37048
gen 37049
mp 36976 37000 37050
gen 37051
gen 37052
mp 75 36971 37053
intro 37054
= 236 34441
imp 65 37056
all 37057
= 19647 48
ind 65
= 12754 1
subst 10751 48 0 10749 10753
subst 37061 0 48 37062 36842
mp 37059 37060 37063
= 35631 1
= 36898 1
+ 64 5
* 6 17
= 1 37068
spec 62 1 2513
spec 61 5 37070
refl 34441
law 37072
subst 37069 34441 37067 37071 37073
= 36898 42
refl 36896
law 37076
subst 37075 59 64 2513 37077
subst 37066 37067 34441 37074 37078
subst 37065 36896 34441 37079 36903
intro 37080
gen 37081
mp 37058 37064 37082
gen 37083
mp 67 37055 37084
intro 37085
* 6 208
+ 236 208
= 37087 37088
imp 61 37089
all 37090
+ 19647 0
= 34552 37092
ind 61
= 34556 1
+ 12754 0
= 1 37096
add0 19647
law 37098
refl 37092
law 37100
subst 37097 37092 19647 37099 37101
subst 2561 19647 37092 37102 36875
subst 37095 0 37092 37103 34560
mp 37093 37094 37104
* 183 6
= 37106 1
+ 12505 183
= 37108 1
+ 60 6
+ 69 5
+ 37111 183
= 37112 1
+ 60 5
s 37114
+ 37111 17
s 37116
= 37117 1
+ 36896 1
s 37119
+ 36898 5
s 37121
= 37122 1
+ 36896 208
+ 36898 6
= 37125 36076
refl 37124
law 37127
subst 37126 36896 236 36906 37128
= 1 37125
addS 36896 1
law 37131
subst 37130 37124 37120 37132 37128
subst 37123 37124 37088 37129 37133
= 37117 208
+ 37111 1
+ 1733 5
= 37136 37137
+ 619 1
+ 2100 5
= 37139 37140
all 37141
spec 29 59 2513
spec 37142 1 37143
spec 37138 5 37144
refl 37115
law 37146
subst 37135 37114 37119 37145 37147
subst 37118 37120 37088 37134 37148
addS 60 5
law 37150
subst 37113 37115 37088 37149 37151
= 37108 36080
subst 37153 58 60 2513 34682
subst 37109 37110 37088 37152 37154
mulS 6 1
law 37156
subst 37107 34680 37088 37155 37157
intro 37158
gen 37159
mp 37091 37105 37160
gen 37161
mp 63 37086 37162
intro 37163
* 51 208
= 37165 208
imp 56 37166
all 37167
* 51 0
= 37169 0
ind 56
mul0 51
law 37172
mp 37170 37171 37173
* 51 6
= 37175 1
+ 55 51
+ 264 51
= 37178 1
+ 55 0
s 37180
+ 264 0
s 37182
= 37183 1
s 55
= 265 208
refl 37185
law 37187
subst 37186 55 1 2513 37188
= 37183 208
add0 55
law 37191
refl 37181
law 37193
subst 37190 37180 55 37192 37194
subst 37184 37185 208 37189 37195
addS 55 0
law 37197
subst 37179 37181 208 37196 37198
mulS 51 1
law 37200
subst 37176 37177 208 37199 37201
intro 37202
gen 37203
mp 37168 37174 37204
mp 57 37164 37205
intro 37206
= 16743 1
+ 19647 1
+ 12754 5
= 37210 1
= 37210 13
refl 37209
law 37213
subst 37212 19647 0 36842 37214
subst 37211 2 1 12180 37215
mulS 1 0
law 37217
subst 37208 37209 1 37216 37218
gen 37219
mp 54 37207 37220
intro 37221
* 0 208
= 37223 0
imp 49 37224
all 37225
= 8452 0
ind 49
mp 37227 37228 8468
* 0 6
= 37230 1
+ 48 0
+ 10750 0
= 37233 1
add0 48
law 37235
subst 37234 48 0 2513 37236
mulS 0 1
law 37238
subst 37231 37232 0 37237 37239
intro 37240
gen 37241
mp 37226 37229 37242
mp 50 37222 37243
intro 37244
= 128 25
imp 37246 29478
= 143 8
imp 37248 12251
all 37249
spec 40 17 2513
spec 37250 5 37251
spec 37247 1 37252
= 150 1
= 13641 1
spec 14 5 17017
subst 37255 13 8 37256 2513
subst 37254 42 8 37257 13673
mp 36 37253 37258
intro 37259
gen 37260
gen 37261
gen 37262
mp 47 37245 37263
intro 37264
+ 17 208
= 37266 35835
imp 37267 37
imp 38 37268
all 37269
= 13192 6095
imp 37271 119
ind 38
subst 36807 6095 1 17024 2513
subst 1435 13192 1 37274 36092
intro 37275
mp 37272 37273 37276
= 36128 9
inj 25 8
law 37279
+ 127 6
= 37281 1
subst 37282 35835 9 35853 2513
= 1 37281
addS 17 1
law 37285
refl 37266
law 37287
subst 37284 37266 36128 37286 37288
subst 36131 37266 9 37283 37289
mp 37278 37280 37290
mp 36 2513 37291
intro 37292
intro 37293
gen 37294
mp 37270 37277 37295
gen 37296
gen 37297
mp 41 37265 37298
intro 37299
+ 127 18
= 37301 1
+ 14117 5
= 37303 1
+ 14085 1
+ 14207 1
= 37306 31239
spec 30535 17 30536
spec 37307 1 37308
= 37303 13
spec 9607 5 9608
refl 19
law 37312
subst 37310 18 14085 37311 37313
subst 37304 37305 31 37309 37314
= 1 37303
+ 14117 1
= 37317 31238
spec 31260 5 31261
spec 37318 1 37319
subst 37316 19 20 37320 37313
subst 37302 19 31 37315 37321
gen 37322
gen 37323
gen 37324
mp 35 37300 37325
intro 37326
+ 17 13
+ 150 17
= 1 37329
spec 31260 1 31261
spec 30534 5 37331
refl 26
law 37333
subst 37330 26 37328 37332 37334
= 37301 128
refl 20
law 37337
subst 37336 8 13 14107 37338
subst 37302 37328 26 37335 37339
subst 37304 20 26 37340 37320
gen 37341
gen 37342
gen 37343
mp 30 37327 37344
intro 37345
+ 18 208
+ 17 35835
= 37347 37348
imp 21 37349
all 37350
+ 8 0
+ 5 6095
= 37352 37353
ind 21
+ 18 0
= 37356 1
= 18 25
= 1 13192
refl 6095
law 37360
subst 37359 6095 1 17024 37361
refl 8
law 37363
subst 37358 1 6095 37362 37364
add0 8
law 37366
subst 37357 8 37353 37365 37367
mp 37354 37355 37368
+ 14117 6
= 37370 1
s 19
s 37303
= 37373 1
s 20
s 37301
= 37376 1
+ 17 9
+ 127 35848
= 37379 128
refl 37378
law 37381
subst 37380 9 35835 35856 37382
= 1 37379
addS 17 8
law 37385
subst 37384 37378 37375 37386 37382
subst 37377 37378 37348 37383 37387
= 37373 208
refl 37372
law 37390
subst 37389 19 20 2513 37391
subst 37374 37375 37348 37388 37392
addS 18 1
law 37394
subst 37371 37372 37348 37393 37395
intro 37396
gen 37397
mp 37351 37369 37398
gen 37399
gen 37400
mp 24 37346 37401
intro 37402
= 35835 32927
imp 14 37404
all 37405
= 6095 2
ind 14
= 1 14143
refl 2
law 37410
subst 37409 2 1 12180 37411
subst 36805 1 2 37412 17024
mp 37407 37408 37413
s 13
= 1 32930
spec 11 1 2513
spec 10 5 37417
subst 37416 32927 37415 37418 32959
= 35848 208
refl 9
law 37421
subst 37420 8 13 2513 37422
subst 35849 37415 32927 37419 37423
subst 36088 9 32927 37424 35853
intro 37425
gen 37426
mp 37406 37414 37427
gen 37428
mp 16 37403 37429
intro 37430
+ 6 208
s 35835
= 37432 37433
imp 10 37434
all 37435
+ 208 0
= 37437 17021
ind 10
+ 6 0
= 37440 1
subst 36030 1 6095 37362 36052
add0 208
law 37443
subst 37441 208 17021 37442 37444
mp 37438 37439 37445
+ 183 6
= 37447 1
s 7
s 32933
= 37450 1
s 9
s 35848
= 37453 208
refl 37452
law 37455
subst 37454 9 35835 35856 37456
= 37450 208
refl 37449
law 37459
subst 37458 7 9 2513 37460
subst 37451 37452 37433 37457 37461
addS 6 1
law 37463
subst 37448 37449 37433 37462 37464
intro 37465
gen 37466
mp 37436 37446 37467
gen 37468
mp 12 37431 37469
intro 37470
+ 0 208
= 37472 208
imp 3 37473
all 37474
= 35475 0
ind 3
mp 37476 37477 35477
+ 0 6
= 37479 1
s 2
s 14143
= 37482 208
refl 37481
law 37484
subst 37483 2 1 2513 37485
addS 0 1
law 37487
subst 37480 37481 208 37486 37488
intro 37489
gen 37490
mp 37475 37478 37491
mp 4 37471 37492"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (n2 * n5)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n12) * n9))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ ((n13 * n0) + (n1 * n14))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + ((n13 * n0) + (n1 * n14)))) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + (n14 * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + (n14 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ (n2 * n5)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (n2 * n5)) * n9))) + n6)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n2 * n5)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (n2 * n5)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n4 * n8) = n7) → False)) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n0 * n0) = (n1 + (Nat.succ 0))) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n12) * n9))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ ((n13 * n0) + (n1 * n14))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + ((n13 * n0) + (n1 * n14)))) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + (n14 * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + (n14 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n12 : Nat, ((((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n2) * n9))) + n4)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n12) * n9))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ ((n13 * n0) + (n1 * n14))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + ((n13 * n0) + (n1 * n14)))) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + (n14 * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + (n14 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n3) * n9))) + n6)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((n5 * n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((n2 * n8) = n3) → False)) → False)) → ((((∀ n8 : Nat, (((n2 * n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((n5 * n8) = n7) → False)) → False)) → False)) → False))))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))))))) → (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (n2 * n5))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n12) * n9))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ ((n13 * n0) + (n1 * n14))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + ((n13 * n0) + (n1 * n14)))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + (n14 * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + (n14 * n0))))))))))))) ∧ (((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ (n2 * n5)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (n2 * n5)) * n9))) + n6)))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n2 * n5)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (n2 * n5)) * n11))) + n7)))))))))))) → (∃ n8 : Nat, ((n4 * n8) = n7)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n0 * n0) = (n1 + (Nat.succ 0))) → ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n12) * n9))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ ((n13 * n0) + (n1 * n14))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + ((n13 * n0) + (n1 * n14)))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + (n14 * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + (n14 * n0))))))))))))) ∧ (((∃ n12 : Nat, (((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n2) * n9))) + n4)))) ∧ ((∃ n12 : Nat, (((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n5)))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n12) * n9))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ ((n13 * n0) + (n1 * n14))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + ((n13 * n0) + (n1 * n14)))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + (n14 * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + (n14 * n0))))))))))))) ∧ (((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n3) * n9))) + n6)))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n7)))))))))))) → (((∃ n8 : Nat, ((n5 * n8) = n7)) → (∃ n8 : Nat, ((n2 * n8) = n3))) ∧ ((∃ n8 : Nat, ((n2 * n8) = n3)) → (∃ n8 : Nat, ((n5 * n8) = n7)))))))))))))))))) :=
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
