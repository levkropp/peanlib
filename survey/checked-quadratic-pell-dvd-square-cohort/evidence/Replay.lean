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
v n8
= 4 204
imp 205 9
all 206
imp 207 9
* 57 57
+ 50 1
= 209 210
v n13
= 42 212
imp 213 9
all 214
imp 215 9
v n15
* 31 217
v n14
* 219 24
+ 218 220
s 221
+ 222 3
= 223 94
imp 224 9
all 225
imp 226 9
+ 99 221
= 57 228
imp 229 9
all 230
imp 231 9
imp 232 9
imp 227 233
imp 234 9
* 24 217
+ 31 236
s 237
+ 238 3
= 239 113
imp 240 9
all 241
imp 242 9
+ 118 237
= 75 244
imp 245 9
all 246
imp 247 9
imp 248 9
imp 243 249
imp 250 9
imp 251 9
imp 235 252
imp 253 9
imp 84 254
imp 66 255
imp 216 256
all 257
all 258
all 259
s 204
+ 261 3
s 43
* 263 5
s 264
= 262 265
imp 266 9
all 267
imp 268 9
* 3 265
+ 270 204
= 13 271
imp 272 9
all 273
imp 274 9
imp 275 9
imp 269 276
imp 277 9
+ 138 3
* 263 24
s 280
= 279 281
imp 282 9
all 283
imp 284 9
* 3 281
+ 286 57
= 31 287
imp 288 9
all 289
imp 290 9
imp 291 9
imp 285 292
imp 293 9
imp 294 9
imp 278 295
imp 296 9
imp 297 9
imp 260 298
imp 299 9
imp 300 9
imp 40 301
imp 302 9
imp 303 9
imp 22 304
imp 305 9
imp 306 9
all 307
imp 308 9
imp 309 9
all 310
imp 311 9
imp 312 9
all 313
imp 314 9
imp 315 9
all 316
imp 317 9
= 42 85
imp 319 9
all 320
imp 321 9
imp 322 256
all 323
all 324
all 325
v n9
s 327
* 328 5
s 329
= 137 330
imp 331 9
all 332
imp 333 9
* 3 330
+ 335 50
= 13 336
imp 337 9
all 338
imp 339 9
imp 340 9
imp 334 341
imp 342 9
* 328 24
s 344
= 155 345
imp 346 9
all 347
imp 348 9
* 3 345
+ 350 75
= 31 351
imp 352 9
all 353
imp 354 9
imp 355 9
imp 349 356
imp 357 9
imp 358 9
imp 343 359
imp 360 9
imp 361 9
imp 326 362
imp 363 9
imp 364 9
imp 40 365
imp 366 9
imp 367 9
imp 22 368
imp 369 9
imp 370 9
all 371
imp 372 9
imp 373 9
all 374
imp 375 9
imp 376 9
all 377
imp 378 9
imp 379 9
all 380
imp 381 9
* 5 5
* 383 3
= 384 24
imp 385 9
all 386
imp 387 9
* 5 3
= 389 75
imp 390 9
all 391
imp 392 9
imp 388 393
imp 382 394
imp 318 395
imp 211 396
imp 208 397
all 398
all 399
all 400
all 401
all 402
all 403
all 404
all 405
imp 406 9
imp 203 407
imp 408 9"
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
+ 69 1
= 1109 127
imp 1110 89
imp 599 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 407 1119
all 1120
all 1121
= 964 1037
imp 1123 89
all 1124
imp 1125 89
+ 1042 285
= 142 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1126 1132
imp 1133 89
= 981 1056
imp 1135 89
all 1136
imp 1137 89
+ 1061 308
= 17 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1138 1144
imp 1145 89
imp 1146 89
imp 1134 1147
imp 1148 89
imp 1149 89
imp 1029 1150
imp 1151 89
imp 1152 89
imp 278 1153
imp 1154 89
imp 1155 89
imp 262 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
= 280 919
imp 1171 89
all 1172
imp 1173 89
v n14
* 17 1175
v n13
* 1177 5
+ 1176 1178
s 1179
+ 1180 1
= 1181 327
imp 1182 89
all 1183
imp 1184 89
+ 332 1179
= 292 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1185 1191
imp 1192 89
* 5 1175
+ 17 1194
s 1195
+ 1196 1
= 1197 346
imp 1198 89
all 1199
imp 1200 89
+ 351 1195
= 308 1202
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 1201 1207
imp 1208 89
imp 1209 89
imp 1193 1210
imp 1211 89
imp 317 1212
imp 301 1213
imp 1174 1214
all 1215
all 1216
all 1217
s 318
* 1219 127
s 1220
= 964 1221
imp 1222 89
all 1223
imp 1224 89
* 1 1221
+ 1226 285
= 142 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
imp 1225 1232
imp 1233 89
* 1219 5
s 1235
= 981 1236
imp 1237 89
all 1238
imp 1239 89
* 1 1236
+ 1241 308
= 17 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1240 1247
imp 1248 89
imp 1249 89
imp 1234 1250
imp 1251 89
imp 1252 89
imp 1218 1253
imp 1254 89
imp 1255 89
imp 278 1256
imp 1257 89
imp 1258 89
imp 262 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
* 5 285
* 308 1
+ 1274 1275
= 127 1276
* 1 285
+ 5 1278
= 17 1279
imp 1280 89
imp 1277 1281
imp 1282 89
imp 1283 89
imp 1273 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 1170 1292
all 1293
all 1294
all 1295
all 1296
all 1297
* 17 921
* 914 5
+ 1299 1300
s 1301
+ 1302 1
= 1303 327
imp 1304 89
all 1305
imp 1306 89
+ 332 1301
= 292 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1307 1313
imp 1314 89
* 5 921
+ 17 1316
s 1317
+ 1318 1
= 1319 346
imp 1320 89
all 1321
imp 1322 89
+ 351 1317
= 308 1324
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
imp 1323 1329
imp 1330 89
imp 1331 89
imp 1315 1332
imp 1333 89
imp 317 1334
imp 301 1335
imp 284 1336
all 1337
all 1338
all 1339
= 964 249
imp 1341 89
all 1342
imp 1343 89
+ 254 285
= 142 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 1344 1350
imp 1351 89
= 981 265
imp 1353 89
all 1354
imp 1355 89
+ 270 308
= 17 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1356 1362
imp 1363 89
imp 1364 89
imp 1352 1365
imp 1366 89
imp 1367 89
imp 1340 1368
imp 1369 89
imp 1370 89
imp 278 1371
imp 1372 89
imp 1373 89
imp 262 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
= 5 51
imp 1389 207
imp 1390 89
imp 1388 1391
all 1392
all 1393
all 1394
all 1395
= 247 17
imp 1397 89
all 1398
imp 1399 89
imp 1020 403
all 1401
all 1402
all 1403
imp 1400 1404
all 1405
all 1406
= 247 308
imp 1408 89
all 1409
imp 1410 89
* 17 308
* 142 5
+ 1412 1413
= 184 1414
imp 1415 89
all 1416
imp 1417 89
* 5 308
+ 17 1419
= 7 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 1418 1425
imp 1426 89
imp 1020 1427
imp 1411 1428
all 1429
all 1430
all 1431
all 1432
all 1433
s 320
+ 1435 1
= 1436 1221
imp 1437 89
all 1438
imp 1439 89
+ 1226 320
= 142 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
imp 1440 1446
imp 1447 89
+ 965 1
= 1449 1236
imp 1450 89
all 1451
imp 1452 89
+ 1241 292
= 17 1454
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 1453 1459
imp 1460 89
imp 1461 89
imp 1448 1462
imp 1463 89
imp 1464 89
imp 1218 1465
imp 1466 89
imp 1467 89
imp 278 1468
imp 1469 89
imp 1470 89
imp 262 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
= 127 5
= 17 1
imp 1487 89
imp 1486 1488
imp 1489 89
imp 1273 1490
imp 1485 1491
all 1492
all 1493
all 1494
all 1495
all 1496
all 1497
all 1498
= 981 285
imp 1500 89
all 1501
imp 1502 89
v n15
* 17 1504
* 1175 5
+ 1505 1506
s 1507
+ 1508 1
= 1509 327
imp 1510 89
all 1511
imp 1512 89
+ 332 1507
= 292 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1513 1519
imp 1520 89
* 5 1504
+ 17 1522
s 1523
+ 1524 1
= 1525 346
imp 1526 89
all 1527
imp 1528 89
+ 351 1523
= 308 1530
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
imp 1529 1535
imp 1536 89
imp 1537 89
imp 1521 1538
imp 1539 89
imp 317 1540
imp 301 1541
imp 1174 1542
all 1543
all 1544
all 1545
imp 1546 1465
imp 1547 89
imp 1548 89
imp 278 1549
imp 1550 89
imp 1551 89
imp 262 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
= 280 1177
imp 1567 89
all 1568
imp 1569 89
imp 1570 1542
all 1571
all 1572
all 1573
* 1021 127
s 1575
= 964 1576
imp 1577 89
all 1578
imp 1579 89
* 1 1576
+ 1581 285
= 142 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 1580 1587
imp 1588 89
* 1021 5
s 1590
= 981 1591
imp 1592 89
all 1593
imp 1594 89
* 1 1591
+ 1596 308
= 17 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1595 1602
imp 1603 89
imp 1604 89
imp 1589 1605
imp 1606 89
imp 1607 89
imp 1574 1608
imp 1609 89
imp 1610 89
imp 278 1611
imp 1612 89
imp 1613 89
imp 262 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
= 733 17
imp 1629 89
all 1630
imp 1631 89
= 280 5
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 1632 1637
imp 1638 89
imp 1628 1639
imp 1566 1640
imp 1503 1641
all 1642
all 1643
all 1644
all 1645
all 1646
all 1647
imp 1400 1648
all 1649
all 1650
= 70 5
imp 1652 89
all 1653
imp 1654 89
imp 207 123
imp 1655 1656
all 1657
all 1658
imp 231 89
all 1660
imp 1661 89
imp 1662 206
all 1663
imp 446 446
imp 102 1665
all 1666
imp 1667 89
imp 92 1668
imp 1669 89
imp 1670 89
imp 102 1671
imp 1672 89
all 1673
= 17 0
= 1 127
imp 1675 1676
+ 416 5
= 1678 142
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 599 1683
imp 1684 89
imp 666 1685
imp 1686 89
imp 1677 1687
imp 1688 89
imp 1113 1689
all 1690
all 1691
all 1692
all 1693
= 5 0
= 1 17
imp 1695 1696
+ 70 5
= 1698 127
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 555 1703
imp 1704 89
imp 403 1705
imp 1706 89
imp 1697 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
all 1712
all 1713
imp 592 446
imp 670 1715
all 1716
imp 1717 89
imp 446 1718
imp 1719 89
imp 1720 89
imp 592 1721
imp 1722 89
imp 670 446
imp 592 1724
all 1725
imp 1726 89
imp 592 1727
imp 1728 89
imp 1729 89
imp 446 1730
imp 1731 89
imp 1723 1732
all 1733
all 1734
all 1735
= 416 18
imp 1737 89
all 1738
imp 1739 89
= 416 5
imp 1741 89
all 1742
imp 1743 89
imp 1740 1744
imp 420 1745
all 1746
all 1747
all 1748
imp 1740 420
imp 1744 1750
all 1751
all 1752
all 1753
+ 17 163
+ 0 416
= 1755 1756
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1763 1655
all 1764
all 1765
* 308 5
+ 142 1767
+ 127 1275
= 1768 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
+ 127 1767
+ 17 1275
= 1777 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
= 1768 1778
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1785 1792
imp 1776 1793
all 1794
all 1795
all 1796
all 1797
+ 127 1413
* 142 1
+ 17 1800
= 1799 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
+ 17 1413
+ 127 1800
= 1809 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1808 1817
all 1818
all 1819
all 1820
= 1800 127
imp 1822 89
all 1823
imp 1824 89
imp 1808 1785
imp 1825 1826
all 1827
all 1828
all 1829
all 1830
imp 1655 1763
all 1832
all 1833
imp 544 446
imp 670 1835
all 1836
imp 1837 89
imp 670 1838
imp 1839 89
imp 1840 89
imp 592 1841
imp 1842 89
imp 592 1835
all 1844
imp 1845 89
imp 670 1846
imp 1847 89
imp 1848 89
imp 446 1849
imp 1850 89
imp 1843 1851
imp 1776 1852
all 1853
all 1854
all 1855
all 1856
imp 1675 1695
= 7 142
imp 1859 89
all 1860
imp 1861 89
+ 525 1
= 1863 142
imp 1864 89
imp 1862 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 666 1870
imp 1871 89
imp 1858 1872
imp 1873 89
imp 1113 1874
all 1875
all 1876
all 1877
all 1878
imp 1695 206
imp 403 1116
imp 1881 89
imp 1880 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
all 1887
all 1888
= 280 308
imp 1890 89
all 1891
imp 1892 89
* 142 127
+ 1894 17
= 1895 308
imp 1896 89
imp 1893 1897
imp 1898 89
= 7 308
imp 1900 89
all 1901
imp 1902 89
+ 1413 1
= 1904 308
imp 1905 89
imp 1903 1906
imp 1907 89
imp 1908 1490
imp 1899 1909
all 1910
all 1911
all 1912
all 1913
all 1914
all 1915
imp 1689 1113
imp 1874 1917
imp 666 1918
all 1919
all 1920
all 1921
all 1922
imp 1689 1110
imp 1874 1924
all 1925
all 1926
all 1927
all 1928
+ 142 416
= 1755 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1709 1937
all 1938
all 1939
all 1940
= 127 0
= 5 17
imp 1942 1943
= 184 142
imp 1945 89
all 1946
imp 1947 89
+ 1800 17
= 1949 127
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1948 1954
imp 1955 89
imp 536 1956
imp 1957 89
imp 1944 1958
imp 1959 89
imp 544 1724
all 1961
imp 1962 89
imp 592 1963
imp 1964 89
imp 1965 89
imp 670 1966
imp 1967 89
imp 1851 1968
imp 1960 1969
all 1970
all 1971
all 1972
all 1973
imp 1723 89
all 1975
imp 1976 89
imp 551 1977
all 1978
all 1979
all 1980
all 1977
all 1982
imp 1655 1744
imp 420 1984
all 1985
all 1986
all 1987
* 525 1
= 1989 163
imp 1990 89
all 1991
imp 1992 89
imp 1655 1993
all 1994
all 1995
all 1996
imp 1675 89
imp 1993 1655
imp 1998 1999
all 2000
all 2001
all 2002
= 416 308
imp 2004 89
all 2005
imp 2006 89
= 416 142
imp 2008 89
all 2009
imp 2010 89
= 59 285
imp 2012 89
all 2013
imp 2014 89
imp 544 670
imp 2015 2016
all 2017
imp 2018 89
imp 2011 2019
imp 2020 89
imp 2021 89
imp 2007 2022
imp 2023 89
= 59 1412
imp 2025 89
all 2026
imp 2027 89
* 17 142
= 59 2029
imp 2030 89
all 2031
imp 2032 89
* 17 127
= 59 2034
imp 2035 89
all 2036
imp 2037 89
imp 2033 2038
imp 2028 2039
imp 2024 2040
all 2041
all 2042
all 2043
all 2044
all 2045
imp 119 1655
all 2047
all 2048
= 1 51
imp 446 2050
imp 592 2051
all 2052
= 55 17
imp 2054 89
all 2055
imp 2056 89
= 59 51
imp 2058 89
all 2059
imp 2060 89
imp 446 2061
imp 592 2062
all 2063
imp 2064 89
imp 97 2065
imp 2066 89
imp 2067 89
imp 2057 2068
imp 2069 89
imp 2053 2070
all 2071
all 2072
imp 592 2050
imp 446 2074
all 2075
= 59 525
imp 2077 89
all 2078
imp 2079 89
imp 2080 592
imp 592 2080
imp 2082 89
imp 2081 2083
imp 2084 89
imp 2076 2085
all 2086
all 2087
all 2088
imp 670 2050
imp 446 2090
all 2091
imp 2080 446
imp 446 2080
imp 2094 89
imp 2093 2095
imp 2096 89
imp 2092 2097
all 2098
all 2099
all 2100
imp 670 2051
all 2102
imp 2053 2103
imp 420 2104
all 2105
all 2106
all 2107
v n17
* 17 2109
v n16
* 2111 5
+ 2110 2112
s 2113
+ 2114 1
= 2115 327
imp 2116 89
all 2117
imp 2118 89
+ 332 2113
= 292 2120
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
imp 2119 2125
imp 2126 89
* 5 2109
+ 17 2128
s 2129
+ 2130 1
= 2131 346
imp 2132 89
all 2133
imp 2134 89
+ 351 2129
= 308 2136
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2135 2141
imp 2142 89
imp 2143 89
imp 2127 2144
imp 2145 89
imp 317 2146
imp 301 2147
imp 1174 2148
all 2149
all 2150
all 2151
imp 2152 1465
imp 2153 89
imp 2154 89
imp 278 2155
imp 2156 89
imp 2157 89
imp 262 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
+ 1504 919
= 280 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 2148
all 2178
all 2179
all 2180
+ 919 318
s 2182
* 2183 127
s 2184
= 964 2185
imp 2186 89
all 2187
imp 2188 89
* 1 2185
+ 2190 285
= 142 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2189 2196
imp 2197 89
* 2183 5
s 2199
= 981 2200
imp 2201 89
all 2202
imp 2203 89
* 1 2200
+ 2205 308
= 17 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 2204 2211
imp 2212 89
imp 2213 89
imp 2198 2214
imp 2215 89
imp 2216 89
imp 2181 2217
imp 2218 89
imp 2219 89
imp 278 2220
imp 2221 89
imp 2222 89
imp 262 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
* 285 127
* 1031 17
+ 2238 2239
= 5 2240
* 285 17
* 308 127
+ 2242 2243
= 1 2244
imp 2245 89
imp 2241 2246
imp 2247 89
imp 2237 2248
imp 2172 2249
all 2250
all 2251
all 2252
all 2253
all 2254
imp 1020 2255
all 2256
all 2257
all 2258
all 2259
all 2260
imp 1744 1740
imp 420 2262
all 2263
all 2264
all 2265
* 1177 914
= 280 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 1542
all 2272
all 2273
all 2274
* 914 292
s 2276
* 2277 127
s 2278
= 964 2279
imp 2280 89
all 2281
imp 2282 89
* 1 2279
+ 2284 285
= 142 2285
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
imp 2283 2290
imp 2291 89
* 2277 5
s 2293
= 981 2294
imp 2295 89
all 2296
imp 2297 89
* 1 2294
+ 2299 308
= 17 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2298 2305
imp 2306 89
imp 2307 89
imp 2292 2308
imp 2309 89
imp 2310 89
imp 2275 2311
imp 2312 89
imp 2313 89
imp 278 2314
imp 2315 89
imp 2316 89
imp 262 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
= 1800 5
imp 2332 89
all 2333
imp 2334 89
imp 2331 2335
all 2336
all 2337
all 2338
imp 1020 2339
all 2340
all 2341
all 2342
all 2343
all 2344
imp 2053 2076
all 2346
all 2347
= 48 5
imp 2349 89
all 2350
imp 2351 89
imp 2352 206
all 2353
imp 446 119
imp 1655 2355
all 2356
all 2357
imp 2061 2050
all 2359
* 1 1
* 17 2361
+ 2362 51
= 516 2363
imp 2364 2053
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
imp 1020 2053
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
imp 1400 2409
all 2410
all 2411
= 247 320
imp 2413 89
all 2414
imp 2415 89
* 292 292
+ 285 51
= 2417 2418
= 1436 1576
imp 2420 89
all 2421
imp 2422 89
+ 1581 320
= 142 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2423 2429
imp 2430 89
= 1449 1591
imp 2432 89
all 2433
imp 2434 89
+ 1596 292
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
imp 1574 2447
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
imp 1546 1253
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
imp 1744 2492
imp 2492 1744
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
= 247 265
imp 2510 89
all 2511
imp 2512 89
+ 270 51
= 17 2514
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 2513 2519
imp 2520 89
= 184 0
imp 2522 89
all 2523
imp 2524 89
s 1419
+ 2526 1
s 183
* 2528 127
s 2529
= 2527 2530
imp 2531 89
all 2532
imp 2533 89
* 1 2530
+ 2535 1419
= 142 2536
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 2534 2541
imp 2542 89
imp 502 2543
imp 2525 2544
all 2545
all 2546
imp 2521 89
imp 2547 2548
imp 2549 89
imp 2550 89
imp 2521 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
all 2559
* 5 292
s 2561
+ 2562 1
= 2563 2530
imp 2564 89
all 2565
imp 2566 89
+ 2535 2561
= 142 2568
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 2567 2573
imp 2574 89
imp 502 2575
imp 841 2576
all 2577
all 2578
imp 837 89
imp 2579 2580
imp 2581 89
imp 2582 89
imp 2521 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
= 184 963
imp 2592 89
all 2593
imp 2594 89
imp 2595 2576
all 2596
all 2597
* 127 308
s 2599
+ 2600 1
s 732
* 2602 5
s 2603
= 2601 2604
imp 2605 89
all 2606
imp 2607 89
* 1 2604
+ 2609 2599
= 17 2610
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
imp 2608 2615
imp 2616 89
imp 2617 89
imp 2598 2618
imp 2619 89
imp 2620 89
imp 2521 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2591 2629
all 2630
all 2631
all 2632
imp 2591 89
all 2634
imp 2635 89
all 2636
all 2637
imp 551 216
imp 132 206
imp 2640 89
imp 2639 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
all 2646
all 2647
s 1274
+ 2649 1
= 2650 2530
imp 2651 89
all 2652
imp 2653 89
+ 2535 1274
= 142 2655
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2654 2660
imp 2661 89
imp 502 2662
imp 2525 2663
all 2664
all 2665
= 280 265
imp 2667 89
all 2668
imp 2669 89
+ 270 127
= 17 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
imp 2670 2676
imp 2677 89
imp 2678 89
imp 2666 2679
imp 2680 89
imp 2681 89
imp 2521 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 2050
all 2691
all 2692
= 280 2604
imp 2694 89
all 2695
imp 2696 89
+ 2609 127
= 17 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2697 2703
imp 2704 89
imp 2705 89
imp 2598 2706
imp 2707 89
imp 2708 89
imp 2521 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
= 184 292
imp 2718 89
all 2719
imp 2720 89
* 5 320
s 2722
+ 2723 1
= 2724 2530
imp 2725 89
all 2726
imp 2727 89
+ 2535 2722
= 142 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 2728 2734
imp 2735 89
imp 502 2736
imp 2721 2737
all 2738
all 2739
* 734 5
s 2741
= 280 2742
imp 2743 89
all 2744
imp 2745 89
* 1 2742
+ 2747 127
= 17 2748
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 2746 2753
imp 2754 89
imp 2755 89
imp 2740 2756
imp 2757 89
imp 2758 89
imp 2521 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
= 5 2375
imp 2768 89
imp 2767 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2717 2774
all 2775
all 2776
all 2777
imp 592 2090
all 2779
s 341
+ 2781 1
= 2782 2530
imp 2783 89
all 2784
imp 2785 89
+ 2535 341
= 142 2787
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 2786 2792
imp 2793 89
imp 502 2794
imp 841 2795
all 2796
all 2797
imp 2798 2580
imp 2799 89
imp 2800 89
imp 2521 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
= 1800 163
imp 2810 89
all 2811
imp 2812 89
imp 2813 1825
imp 2809 2814
all 2815
all 2816
imp 2780 2817
all 2818
all 2819
all 2820
+ 17 416
= 1755 2822
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
all 2829
all 2830
= 733 2742
imp 2832 89
all 2833
imp 2834 89
+ 2747 142
= 17 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 2835 2841
imp 2842 89
imp 2843 89
imp 2740 2844
imp 2845 89
imp 2846 89
imp 2521 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2767 119
imp 2855 2856
all 2857
all 2858
all 2859
all 2860
= 184 965
imp 2862 89
all 2863
imp 2864 89
imp 2865 2737
all 2866
all 2867
s 734
* 2869 5
s 2870
= 280 2871
imp 2872 89
all 2873
imp 2874 89
* 1 2871
+ 2876 127
= 17 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2875 2882
imp 2883 89
imp 2884 89
imp 2868 2885
imp 2886 89
imp 2887 89
imp 2521 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
= 1 2372
imp 2896 2897
imp 2855 2898
all 2899
all 2900
all 2901
all 2902
+ 148 1767
+ 127 17
+ 2905 1275
= 2904 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 1776 2913
all 2914
all 2915
all 2916
all 2917
+ 17 142
+ 2919 1767
+ 17 127
+ 2921 1275
= 2920 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 1776 2929
all 2930
all 2931
all 2932
all 2933
* 285 5
+ 308 2935
+ 142 2488
= 2936 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
+ 127 2935
+ 17 2488
= 2945 2946
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
+ 308 127
+ 2954 2935
+ 148 2488
= 2955 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2953 2963
imp 2944 2964
all 2965
all 2966
all 2967
all 2968
all 2969
+ 161 1767
+ 525 1275
= 2971 2972
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 1776 2979
all 2980
all 2981
all 2982
all 2983
+ 2029 1767
+ 2034 1275
= 2985 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 1776 2993
all 2994
all 2995
all 2996
all 2997
* 308 17
* 2999 5
+ 161 3000
* 2999 1
+ 525 3002
= 3001 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 1776 3010
all 3011
all 3012
all 3013
all 3014
* 2111 1177
= 280 3016
imp 3017 89
all 3018
imp 3019 89
v n18
* 17 3021
* 2109 5
+ 3022 3023
s 3024
+ 3025 1
= 3026 327
imp 3027 89
all 3028
imp 3029 89
+ 332 3024
= 292 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 3030 3036
imp 3037 89
* 5 3021
+ 17 3039
s 3040
+ 3041 1
= 3042 346
imp 3043 89
all 3044
imp 3045 89
+ 351 3040
= 308 3047
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
imp 3046 3052
imp 3053 89
imp 3054 89
imp 3038 3055
imp 3056 89
imp 317 3057
imp 301 3058
imp 3020 3059
all 3060
all 3061
all 3062
+ 1219 1
s 2267
* 3065 127
s 3066
= 3064 3067
imp 3068 89
all 3069
imp 3070 89
* 1 3067
+ 3072 318
= 142 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
imp 3071 3078
imp 3079 89
* 3065 5
s 3081
= 1436 3082
imp 3083 89
all 3084
imp 3085 89
* 1 3082
+ 3087 320
= 17 3088
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
imp 3086 3093
imp 3094 89
imp 3095 89
imp 3080 3096
imp 3097 89
imp 3098 89
imp 3063 3099
imp 3100 89
imp 3101 89
imp 278 3102
imp 3103 89
imp 3104 89
imp 262 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
= 184 914
imp 3120 89
all 3121
imp 3122 89
s 938
+ 3124 1
= 3125 2530
imp 3126 89
all 3127
imp 3128 89
+ 2535 938
= 142 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3129 3135
imp 3136 89
imp 502 3137
imp 3123 3138
all 3139
all 3140
* 1435 5
s 3142
= 981 3143
imp 3144 89
all 3145
imp 3146 89
* 1 3143
+ 3148 308
= 17 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 3147 3154
imp 3155 89
imp 3156 89
imp 3141 3157
imp 3158 89
imp 3159 89
imp 2521 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
= 263 285
imp 3169 89
all 3170
imp 3171 89
+ 51 5
= 3173 308
imp 3172 3174
+ 285 1
= 3176 51
imp 3177 89
all 3178
imp 3179 89
imp 3180 1695
imp 3181 89
imp 3175 3182
imp 3183 89
imp 841 3138
all 3185
all 3186
imp 3187 2580
imp 3188 89
imp 3189 89
imp 2521 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
* 320 320
* 3199 5
+ 285 3200
* 3199 1
+ 142 3202
= 3201 3203
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
* 3199 320
* 3211 5
+ 308 3212
* 292 17
* 3214 320
* 3211 1
+ 3215 3216
= 3213 3217
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 3210 3225
imp 3226 89
imp 3198 3227
imp 3184 3228
imp 3168 3229
imp 3119 3230
all 3231
all 3232
all 3233
all 3234
all 3235
all 3236
imp 1020 3237
all 3238
all 3239
all 3240
all 3241
all 3242
* 2369 1
= 3244 5
imp 3245 89
all 3246
imp 3247 89
imp 3248 2007
imp 2487 3249
imp 2467 3250
imp 2419 3251
imp 2416 3252
all 3253
all 3254
all 3255
all 3256
all 3257
all 3258
all 3259
all 3260
hyp
mp 1108 3262 3262
mp 3261 3263 3262
intro 3264
intro 3265
= 308 0
imp 3267 89
= 247 318
imp 3269 89
all 3270
imp 3271 89
+ 292 51
= 3199 3273
= 280 1175
imp 3275 89
all 3276
imp 3277 89
* 17 2111
* 1504 5
+ 3279 3280
s 3281
+ 3282 1
= 3283 327
imp 3284 89
all 3285
imp 3286 89
+ 332 3281
= 292 3288
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 3287 3293
imp 3294 89
* 5 2111
+ 17 3296
s 3297
+ 3298 1
= 3299 346
imp 3300 89
all 3301
imp 3302 89
+ 351 3297
= 308 3304
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 3303 3309
imp 3310 89
imp 3311 89
imp 3295 3312
imp 3313 89
imp 317 3314
imp 301 3315
imp 3278 3316
all 3317
all 3318
all 3319
s 921
* 3321 127
s 3322
= 3064 3323
imp 3324 89
all 3325
imp 3326 89
* 1 3323
+ 3328 318
= 142 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 3327 3334
imp 3335 89
* 3321 5
s 3337
= 1436 3338
imp 3339 89
all 3340
imp 3341 89
* 1 3338
+ 3343 320
= 17 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
imp 3342 3349
imp 3350 89
imp 3351 89
imp 3336 3352
imp 3353 89
imp 3354 89
imp 3320 3355
imp 3356 89
imp 3357 89
imp 278 3358
imp 3359 89
imp 3360 89
imp 262 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 1570 3316
all 3376
all 3377
all 3378
= 1449 1576
imp 3380 89
all 3381
imp 3382 89
+ 1581 292
= 142 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 3383 3389
imp 3390 89
imp 3391 1605
imp 3392 89
imp 3393 89
imp 3379 3394
imp 3395 89
imp 3396 89
imp 278 3397
imp 3398 89
imp 3399 89
imp 262 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
* 292 1
= 3415 285
imp 3416 89
all 3417
imp 3418 89
imp 2335 3419
imp 3419 2335
imp 3421 89
imp 3420 3422
imp 3423 89
imp 3414 3424
imp 3375 3425
imp 3274 3426
imp 3272 3427
= 247 914
imp 3429 89
all 3430
imp 3431 89
* 318 318
+ 320 51
= 3433 3434
= 280 1504
imp 3436 89
all 3437
imp 3438 89
imp 3439 2148
all 3440
all 3441
all 3442
+ 1021 1
s 919
* 3445 127
s 3446
= 3444 3447
imp 3448 89
all 3449
imp 3450 89
* 1 3447
+ 3452 914
= 142 3453
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 3451 3458
imp 3459 89
* 3445 5
s 3461
= 3064 3462
imp 3463 89
all 3464
imp 3465 89
* 1 3462
+ 3467 318
= 17 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 3466 3473
imp 3474 89
imp 3475 89
imp 3460 3476
imp 3477 89
imp 3478 89
imp 3443 3479
imp 3480 89
imp 3481 89
imp 278 3482
imp 3483 89
imp 3484 89
imp 262 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3278 2148
all 3500
all 3501
all 3502
= 964 3323
imp 3504 89
all 3505
imp 3506 89
+ 3328 285
= 142 3508
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 3507 3513
imp 3514 89
= 981 3338
imp 3516 89
all 3517
imp 3518 89
+ 3343 308
= 17 3520
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 3519 3525
imp 3526 89
imp 3527 89
imp 3515 3528
imp 3529 89
imp 3530 89
imp 3503 3531
imp 3532 89
imp 3533 89
imp 278 3534
imp 3535 89
imp 3536 89
imp 262 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
= 1275 5
imp 3552 89
all 3553
imp 3554 89
* 320 1
= 3556 292
imp 3557 89
all 3558
imp 3559 89
imp 3555 3560
imp 3560 3555
imp 3562 89
imp 3561 3563
imp 3564 89
imp 3551 3565
imp 3499 3566
imp 3435 3567
imp 3432 3568
all 3569
= 247 921
imp 3571 89
all 3572
imp 3573 89
* 914 914
+ 318 51
= 3575 3576
= 280 2111
imp 3578 89
all 3579
imp 3580 89
imp 3581 3059
all 3582
all 3583
all 3584
+ 3321 1
s 1177
* 3587 127
s 3588
= 3586 3589
imp 3590 89
all 3591
imp 3592 89
* 1 3589
+ 3594 921
= 142 3595
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 3593 3600
imp 3601 89
* 3587 5
s 3603
= 1449 3604
imp 3605 89
all 3606
imp 3607 89
* 1 3604
+ 3609 292
= 17 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3608 3615
imp 3616 89
imp 3617 89
imp 3602 3618
imp 3619 89
imp 3620 89
imp 3585 3621
imp 3622 89
imp 3623 89
imp 278 3624
imp 3625 89
imp 3626 89
imp 262 3627
imp 3628 89
imp 3629 89
all 3630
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
imp 3439 3059
all 3642
all 3643
all 3644
= 964 3447
imp 3646 89
all 3647
imp 3648 89
+ 3452 285
= 142 3650
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 3649 3655
imp 3656 89
= 981 3462
imp 3658 89
all 3659
imp 3660 89
+ 3467 308
= 17 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 3661 3667
imp 3668 89
imp 3669 89
imp 3657 3670
imp 3671 89
imp 3672 89
imp 3645 3673
imp 3674 89
imp 3675 89
imp 278 3676
imp 3677 89
imp 3678 89
imp 262 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
* 318 1
= 3694 320
imp 3695 89
all 3696
imp 3697 89
imp 1744 3698
imp 3698 1744
imp 3700 89
imp 3699 3701
imp 3702 89
imp 3693 3703
imp 3641 3704
imp 3577 3705
imp 3574 3706
all 3707
all 3708
= 247 919
imp 3710 89
all 3711
imp 3712 89
* 921 921
+ 914 51
= 3714 3715
= 280 2109
imp 3717 89
all 3718
imp 3719 89
v n19
* 17 3721
* 3021 5
+ 3722 3723
s 3724
+ 3725 1
= 3726 327
imp 3727 89
all 3728
imp 3729 89
+ 332 3724
= 292 3731
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
imp 3730 3736
imp 3737 89
* 5 3721
+ 17 3739
s 3740
+ 3741 1
= 3742 346
imp 3743 89
all 3744
imp 3745 89
+ 351 3740
= 308 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3746 3752
imp 3753 89
imp 3754 89
imp 3738 3755
imp 3756 89
imp 317 3757
imp 301 3758
imp 3720 3759
all 3760
all 3761
all 3762
s 1175
* 3764 127
s 3765
= 1436 3766
imp 3767 89
all 3768
imp 3769 89
* 1 3766
+ 3771 320
= 142 3772
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
imp 3770 3777
imp 3778 89
* 3764 5
s 3780
= 1449 3781
imp 3782 89
all 3783
imp 3784 89
* 1 3781
+ 3786 292
= 17 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
imp 3785 3792
imp 3793 89
imp 3794 89
imp 3779 3795
imp 3796 89
imp 3797 89
imp 3763 3798
imp 3799 89
imp 3800 89
imp 278 3801
imp 3802 89
imp 3803 89
imp 262 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3581 3759
all 3819
all 3820
all 3821
= 964 3589
imp 3823 89
all 3824
imp 3825 89
+ 3594 285
= 142 3827
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 3826 3832
imp 3833 89
= 981 3604
imp 3835 89
all 3836
imp 3837 89
+ 3609 308
= 17 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 3838 3844
imp 3845 89
imp 3846 89
imp 3834 3847
imp 3848 89
imp 3849 89
imp 3822 3850
imp 3851 89
imp 3852 89
imp 278 3853
imp 3854 89
imp 3855 89
imp 262 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
* 914 1
= 3871 318
imp 3872 89
all 3873
imp 3874 89
imp 1744 3875
imp 3875 1744
imp 3877 89
imp 3876 3878
imp 3879 89
imp 3870 3880
imp 3818 3881
imp 3716 3882
imp 3713 3883
all 3884
all 3885
all 3886
= 247 1177
imp 3888 89
all 3889
imp 3890 89
* 919 919
+ 921 51
= 3892 3893
= 280 3021
imp 3895 89
all 3896
imp 3897 89
v n20
* 17 3899
* 3721 5
+ 3900 3901
s 3902
+ 3903 1
= 3904 327
imp 3905 89
all 3906
imp 3907 89
+ 332 3902
= 292 3909
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
imp 3908 3914
imp 3915 89
* 5 3899
+ 17 3917
s 3918
+ 3919 1
= 3920 346
imp 3921 89
all 3922
imp 3923 89
+ 351 3918
= 308 3925
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
imp 3924 3930
imp 3931 89
imp 3932 89
imp 3916 3933
imp 3934 89
imp 317 3935
imp 301 3936
imp 3898 3937
all 3938
all 3939
all 3940
s 1504
* 3942 127
s 3943
= 1436 3944
imp 3945 89
all 3946
imp 3947 89
* 1 3944
+ 3949 320
= 142 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 3948 3955
imp 3956 89
* 3942 5
s 3958
= 1449 3959
imp 3960 89
all 3961
imp 3962 89
* 1 3959
+ 3964 292
= 17 3965
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
imp 3963 3970
imp 3971 89
imp 3972 89
imp 3957 3973
imp 3974 89
imp 3975 89
imp 3941 3976
imp 3977 89
imp 3978 89
imp 278 3979
imp 3980 89
imp 3981 89
imp 262 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 1174 3937
all 3997
all 3998
all 3999
imp 4000 1253
imp 4001 89
imp 4002 89
imp 278 4003
imp 4004 89
imp 4005 89
imp 262 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
* 921 1
= 4021 308
imp 4022 89
all 4023
imp 4024 89
imp 1744 4025
imp 4025 1744
imp 4027 89
imp 4026 4028
imp 4029 89
imp 4020 4030
imp 3996 4031
imp 3894 4032
imp 3891 4033
all 4034
all 4035
all 4036
all 4037
= 247 1175
imp 4039 89
all 4040
imp 4041 89
* 1177 1177
+ 919 51
= 4043 4044
v n21
* 17 4046
* 3899 5
+ 4047 4048
s 4049
+ 4050 1
= 4051 327
imp 4052 89
all 4053
imp 4054 89
+ 332 4049
= 292 4056
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 4055 4061
imp 4062 89
* 5 4046
+ 17 4064
s 4065
+ 4066 1
= 4067 346
imp 4068 89
all 4069
imp 4070 89
+ 351 4065
= 308 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 4071 4077
imp 4078 89
imp 4079 89
imp 4063 4080
imp 4081 89
imp 317 4082
imp 301 4083
imp 1570 4084
all 4085
all 4086
all 4087
imp 4088 2447
imp 4089 89
imp 4090 89
imp 278 4091
imp 4092 89
imp 4093 89
imp 262 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 1174 4084
all 4109
all 4110
all 4111
imp 4112 1253
imp 4113 89
imp 4114 89
imp 278 4115
imp 4116 89
imp 4117 89
imp 262 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 4132 2497
imp 4108 4133
imp 4045 4134
imp 4042 4135
all 4136
all 4137
all 4138
all 4139
all 4140
= 247 1504
imp 4142 89
all 4143
imp 4144 89
* 1175 1175
= 4146 2418
v n22
* 17 4148
+ 4149 1506
s 4150
+ 4151 1
= 4152 327
imp 4153 89
all 4154
imp 4155 89
+ 332 4150
= 292 4157
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 4156 4162
imp 4163 89
* 5 4148
+ 17 4165
s 4166
+ 4167 1
= 4168 346
imp 4169 89
all 4170
imp 4171 89
+ 351 4166
= 308 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 4172 4178
imp 4179 89
imp 4180 89
imp 4164 4181
imp 4182 89
imp 317 4183
imp 301 4184
imp 1570 4185
all 4186
all 4187
all 4188
imp 4189 2447
imp 4190 89
imp 4191 89
imp 278 4192
imp 4193 89
imp 4194 89
imp 262 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 1174 4185
all 4210
all 4211
all 4212
imp 4213 1253
imp 4214 89
imp 4215 89
imp 278 4216
imp 4217 89
imp 4218 89
imp 262 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 2497
imp 4209 4234
imp 4147 4235
imp 4145 4236
all 4237
all 4238
all 4239
all 4240
all 4241
all 4242
spec 2508 292 3262
spec 4243 285 4244
spec 4141 308 4245
spec 4038 142 4246
spec 3887 127 4247
spec 3709 17 4248
spec 3570 5 4249
spec 3428 1 4250
mp 2416 4251 3262
mp 2419 4252 3262
mp 2467 4253 3262
mp 2487 4254 3262
mp 2493 3262 3262
intro 4256
intro 4257
mp 2496 4255 4258
intro 4259
dne 4260
= 416 2369
imp 4262 89
all 4263
imp 4264 89
* 142 142
= 1800 4266
imp 4267 89
all 4268
imp 4269 89
* 4266 1
= 4271 5
imp 4272 89
all 4273
imp 4274 89
imp 4275 2335
imp 4270 4276
= 1275 17
imp 4278 89
all 4279
imp 4280 89
imp 1655 3555
imp 4281 4282
all 4283
* 17 17
spec 1987 17 3262
spec 4284 4285 4286
spec 4277 1 4287
= 4285 4285
spec 4263 17 3262
refl 4285
law 4291
mp 4289 4290 4292
intro 4293
mp 4265 4288 4294
mp 3248 4295 3262
mp 1744 4261 4296
= 1800 285
imp 4298 89
all 4299
imp 4300 89
* 5 914
s 4302
+ 4303 1
= 4304 2530
imp 4305 89
all 4306
imp 4307 89
+ 2535 4302
= 142 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 4308 4314
imp 4315 89
imp 502 4316
imp 841 4317
all 4318
all 4319
imp 4320 2580
imp 4321 89
imp 4322 89
imp 2521 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
all 4332
s 1316
+ 4334 1
= 4335 2530
imp 4336 89
all 4337
imp 4338 89
+ 2535 1316
= 142 4340
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
imp 4339 4345
imp 4346 89
imp 502 4347
imp 841 4348
all 4349
all 4350
imp 4351 2580
imp 4352 89
imp 4353 89
imp 2521 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
spec 2637 142 3262
spec 4365 1 4366
= 1275 292
imp 4368 89
all 4369
imp 4370 89
imp 666 400
= 128 51
imp 4373 89
all 4374
imp 4375 89
imp 4376 206
imp 4377 89
imp 4372 4378
imp 4379 89
imp 4380 89
all 4381
= 25 142
imp 4383 89
all 4384
imp 4385 89
imp 4386 439
= 143 17
imp 4388 89
all 4389
imp 4390 89
imp 4391 206
imp 4392 89
imp 4387 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
spec 2647 5 3262
spec 4398 51 4399
= 2488 320
imp 4401 89
all 4402
imp 4403 89
imp 3198 89
all 4405
* 5 1177
s 4407
+ 4408 1
= 4409 2530
imp 4410 89
all 4411
imp 4412 89
+ 2535 4407
= 142 4414
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
imp 4413 4419
imp 4420 89
imp 502 4421
imp 841 4422
all 4423
all 4424
imp 4425 2580
imp 4426 89
imp 4427 89
imp 2521 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
spec 2637 285 3262
spec 4439 1 4440
= 3415 318
imp 4442 89
all 4443
imp 4444 89
= 3556 5
imp 4446 89
all 4447
imp 4448 89
* 127 318
* 142 914
= 4451 1
* 318 127
* 914 142
= 1 4454
* 1 914
= 3871 4456
spec 66 318 3262
spec 4457 127 4458
refl 4453
law 4460
subst 4455 4453 4450 4459 4461
subst 4452 4453 320 3262 4462
= 3415 142
imp 4464 89
all 4465
imp 4466 89
= 3556 308
imp 4468 89
all 4469
imp 4470 89
= 3556 1767
imp 4472 89
all 4473
imp 4474 89
imp 4471 4475
= 3694 17
imp 4477 89
all 4478
imp 4479 89
= 3694 69
imp 4481 89
all 4482
imp 4483 89
imp 4480 4484
all 4485
spec 427 285 3262
spec 4486 127 4487
spec 4476 318 4488
= 3415 1413
imp 4490 89
all 4491
imp 4492 89
imp 2721 4422
all 4494
all 4495
imp 4496 2756
imp 4497 89
imp 4498 89
imp 2521 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4475 4471
imp 4507 4508
s 1194
+ 4510 1
= 4511 2530
imp 4512 89
all 4513
imp 4514 89
+ 2535 1194
= 142 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 4515 4521
imp 4522 89
imp 502 4523
imp 841 4524
all 4525
all 4526
imp 4527 2580
imp 4528 89
imp 4529 89
imp 2521 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
= 3694 2935
imp 4539 89
all 4540
imp 4541 89
= 3694 285
imp 4543 89
all 4544
imp 4545 89
imp 4542 4546
imp 4538 4547
all 4548
= 59 320
imp 4550 89
all 4551
imp 4552 89
= 59 318
imp 4554 89
all 4555
imp 4556 89
imp 4557 2050
imp 4553 4558
all 4559
= 59 914
imp 4561 89
all 4562
imp 4563 89
imp 4564 2050
imp 4557 4565
all 4566
s 1522
+ 4568 1
= 4569 2530
imp 4570 89
all 4571
imp 4572 89
+ 2535 1522
= 142 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4573 4579
imp 4580 89
imp 502 4581
imp 841 4582
all 4583
all 4584
imp 4585 2580
imp 4586 89
imp 4587 89
imp 2521 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
= 3871 163
imp 4597 89
all 4598
imp 4599 89
= 3871 127
imp 4601 89
all 4602
imp 4603 89
imp 4600 4604
imp 4596 4605
all 4606
all 4607
imp 4567 4608
= 59 921
imp 4610 89
all 4611
imp 4612 89
imp 4613 2050
imp 592 4614
all 4615
s 3296
+ 4617 1
= 4618 2530
imp 4619 89
all 4620
imp 4621 89
+ 2535 3296
= 142 4623
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
imp 4622 4628
imp 4629 89
imp 502 4630
imp 841 4631
all 4632
all 4633
imp 4634 2580
imp 4635 89
imp 4636 89
imp 2521 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 2814
all 4646
all 4647
imp 4616 4648
all 4649
spec 2820 292 3262
spec 4650 285 4651
spec 4609 127 4652
imp 4553 2050
imp 4557 4654
all 4655
imp 4564 2051
all 4657
imp 446 4565
all 4659
imp 4658 4660
spec 2347 292 3262
spec 4661 285 4662
+ 3445 1
= 4664 3766
imp 4665 89
all 4666
imp 4667 89
+ 3771 919
= 142 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4668 4674
imp 4675 89
= 3586 3781
imp 4677 89
all 4678
imp 4679 89
+ 3786 921
= 17 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4680 4686
imp 4687 89
imp 4688 89
imp 4676 4689
imp 4690 89
imp 4691 89
imp 3763 4692
imp 4693 89
imp 4694 89
imp 278 4695
imp 4696 89
imp 4697 89
imp 262 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
+ 3587 1
= 4713 3944
imp 4714 89
all 4715
imp 4716 89
+ 3949 1177
= 142 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 4717 4723
imp 4724 89
= 981 3959
imp 4726 89
all 4727
imp 4728 89
+ 3964 308
= 17 4730
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
imp 4729 4735
imp 4736 89
imp 4737 89
imp 4725 4738
imp 4739 89
imp 4740 89
imp 3941 4741
imp 4742 89
imp 4743 89
imp 278 4744
imp 4745 89
imp 4746 89
imp 262 4747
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
imp 4758 89
all 4759
imp 4760 89
imp 4761 4658
= 280 3721
imp 4763 89
all 4764
imp 4765 89
imp 4766 4084
all 4767
all 4768
all 4769
s 2111
* 4771 127
s 4772
= 964 4773
imp 4774 89
all 4775
imp 4776 89
* 1 4773
+ 4778 285
= 142 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4777 4784
imp 4785 89
* 4771 5
s 4787
= 981 4788
imp 4789 89
all 4790
imp 4791 89
* 1 4788
+ 4793 308
= 17 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 4792 4799
imp 4800 89
imp 4801 89
imp 4786 4802
imp 4803 89
imp 4804 89
imp 4770 4805
imp 4806 89
imp 4807 89
imp 278 4808
imp 4809 89
imp 4810 89
imp 262 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 2053
all 4826
* 4046 5
+ 4149 4828
s 4829
+ 4830 1
= 4831 327
imp 4832 89
all 4833
imp 4834 89
+ 332 4829
= 292 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 4835 4841
imp 4842 89
imp 4843 4181
imp 4844 89
imp 317 4845
imp 301 4846
imp 918 4847
all 4848
all 4849
all 4850
imp 4851 1000
imp 4852 89
imp 4853 89
imp 278 4854
imp 4855 89
imp 4856 89
imp 262 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 2053
all 4872
all 4873
= 3892 2387
v n23
* 17 4876
+ 4877 922
s 4878
+ 4879 1
= 4880 327
imp 4881 89
all 4882
imp 4883 89
+ 332 4878
= 292 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4884 4890
imp 4891 89
* 5 4876
+ 17 4893
s 4894
+ 4895 1
= 4896 346
imp 4897 89
all 4898
imp 4899 89
+ 351 4894
= 308 4901
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
imp 4900 4906
imp 4907 89
imp 4908 89
imp 4892 4909
imp 4910 89
imp 317 4911
imp 301 4912
imp 918 4913
all 4914
all 4915
all 4916
imp 4917 1000
imp 4918 89
imp 4919 89
imp 278 4920
imp 4921 89
imp 4922 89
imp 262 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 2053
all 4938
all 4939
all 4940
imp 4875 4941
spec 2404 921 3262
spec 4942 914 4943
mp 3716 4944 3262
spec 4874 318 4945
spec 4827 292 4946
spec 4762 285 4947
mp 4712 4948 3262
mp 4656 4663 4949
mp 4560 4653 4950
spec 4549 5 4951
spec 4509 1 4952
mp 3198 4953 3262
* 2417 1
* 292 1413
= 4955 4956
imp 4957 89
all 4958
imp 4959 89
= 285 0
imp 4961 89
= 292 0
imp 4963 89
= 3202 321
imp 4965 89
all 4966
imp 4967 89
imp 4968 4449
imp 4964 4969
= 320 0
imp 4971 89
* 318 17
* 4973 1
* 318 5
= 4974 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 1655
imp 4972 4980
all 4981
spec 2002 285 3262
spec 4982 285 4983
spec 4970 416 4984
= 0 285
= 263 292
imp 4987 89
all 4988
imp 4989 89
= 0 1
imp 4991 89
imp 407 4992
spec 204 0 3262
spec 4993 285 4994
+ 914 1
= 4996 292
imp 4997 89
all 4998
imp 4999 89
= 263 914
imp 5001 89
all 5002
imp 5003 89
= 263 921
imp 5005 89
all 5006
imp 5007 89
+ 921 1
= 5009 5
imp 5010 89
all 5011
imp 5012 89
imp 5013 407
imp 5008 5014
imp 123 407
imp 403 5016
all 5017
spec 140 51 3262
spec 5018 318 5019
spec 5015 285 5020
= 0 318
imp 5022 89
= 2 914
imp 5024 89
all 5025
imp 5026 89
imp 4992 407
imp 112 5028
spec 225 0 3262
spec 5029 318 5030
spec 112 318 3262
mp 5027 5031 5032
= 318 0
refl 0
law 5035
subst 206 0 318 3262 5036
mp 5034 3262 5037
intro 5038
mp 5023 5033 5039
mp 5004 5021 5040
imp 4761 5013
+ 919 1
= 5043 5
imp 5044 89
all 5045
imp 5046 89
imp 4825 5047
all 5048
imp 4871 136
all 5050
all 5051
imp 4937 136
all 5053
all 5054
all 5055
imp 3891 5056
spec 2411 921 3262
spec 5057 914 5058
mp 3713 5059 3262
spec 5052 318 5060
spec 5049 292 5061
spec 5042 285 5062
mp 4712 5063 3262
mp 5000 5041 5064
mp 4990 4995 5065
= 1 292
refl 285
law 5068
subst 5067 285 0 3262 5069
mp 4986 5066 5070
intro 5071
mp 4962 4985 5072
= 3202 5
imp 5074 89
all 5075
imp 5076 89
* 416 285
* 285 416
* 1413 292
= 5080 1
* 127 285
* 1 5082
= 1 4956
= 4956 1
* 285 2375
* 5 142
* 292 5087
= 5088 1
* 1 2238
* 292 142
* 5 5091
= 5092 59
* 1 292
= 3415 5094
spec 66 285 3262
spec 5095 127 5096
refl 5090
law 5098
subst 5093 2238 5082 5097 5099
* 1278 127
* 2561 1
* 5 3415
= 5102 5103
spec 86 1 3262
spec 85 285 5105
spec 5104 127 5106
* 2488 127
* 292 5
* 5109 142
* 1 142
= 5110 5111
spec 5095 1 5096
refl 5108
law 5114
subst 5112 2488 1278 5113 5115
= 1 5110
* 5109 1
* 292 59
= 5118 5119
* 321 1
* 320 59
= 5121 5122
all 5123
spec 86 285 3262
spec 5124 1 5125
spec 5120 127 5126
subst 5117 5108 5086 5127 5115
subst 5089 5108 5101 5116 5128
subst 5089 5101 5090 5107 5129
subst 5089 5090 5083 5100 5130
= 4956 3415
= 1800 5111
spec 66 127 3262
spec 5133 1 5134
refl 5079
law 5136
subst 5132 416 2375 5135 5137
subst 5085 5086 5083 5131 5138
subst 5084 5079 5083 5139 5137
* 2375 285
* 5087 1
* 5 1800
= 5142 5143
spec 85 127 5105
spec 5144 285 5145
= 5080 5094
refl 5078
law 5148
subst 5147 416 2375 5135 5149
subst 5081 5141 5083 5146 5150
subst 5081 5083 5079 5140 5151
* 2999 320
+ 5153 3200
+ 0 3202
= 5154 5155
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
* 3433 5
+ 17 5163
* 3433 1
+ 0 5165
= 5164 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 5077
* 285 285
spec 1765 5175 3262
spec 5174 5078 5176
= 3201 5155
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
+ 285 3202
= 5154 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
* 2238 318
+ 5193 5163
+ 292 5165
= 5194 5195
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
+ 292 5163
+ 17 5165
= 5203 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
= 5194 5204
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5211 5218
imp 5202 5219
* 5091 914
* 3575 5
+ 5221 5222
* 3575 1
+ 127 5224
= 5223 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
+ 127 5222
+ 17 5224
= 5233 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
= 5223 5234
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5241 5248
imp 5232 5249
all 5250
* 3714 5
+ 142 5252
* 3714 1
+ 127 5254
= 5253 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
+ 127 5252
+ 17 5254
= 5263 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
= 5253 5264
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 5271 5278
imp 5262 5279
all 5280
all 5281
spec 1797 5175 3262
spec 5282 5078 5283
spec 5251 142 5284
spec 5220 0 5285
+ 5153 3202
= 3201 5287
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
= 5164 5195
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5211 5301
+ 17 5222
= 5303 5225
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5241 5310
all 5311
spec 1820 5175 3262
spec 5312 142 5313
spec 5302 5078 5314
+ 285 3212
+ 5153 3216
= 5316 5317
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
* 2417 292
= 4955 5325
imp 5326 89
all 5327
imp 5328 89
= 3202 3211
imp 5330 89
all 5331
imp 5332 89
* 3433 318
* 5334 5
+ 292 5335
* 5334 1
+ 17 5337
= 5336 5338
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 5211
imp 5333 5346
= 5165 5334
imp 5348 89
all 5349
imp 5350 89
* 3575 914
* 5352 5
+ 127 5353
* 5352 1
+ 17 5355
= 5354 5356
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 5241
imp 5351 5364
all 5365
= 5224 127
imp 5367 89
all 5368
imp 5369 89
imp 1808 5271
imp 5370 5371
all 5372
all 5373
* 5175 285
spec 1830 5175 3262
spec 5374 5375 5376
spec 5366 142 5377
spec 5347 5078 5378
= 5375 5375
spec 5327 285 3262
refl 5375
law 5382
mp 5380 5381 5383
intro 5384
mp 5329 5379 5385
+ 292 3200
= 5387 3203
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5324 89
imp 5394 5395
= 3173 127
imp 536 5397
= 143 51
imp 5399 89
all 5400
imp 5401 89
imp 5402 1695
imp 5403 89
imp 5398 5404
imp 5405 89
= 184 320
imp 5407 89
all 5408
imp 5409 89
imp 5410 3138
all 5411
all 5412
* 963 5
s 5414
= 981 5415
imp 5416 89
all 5417
imp 5418 89
* 1 5415
+ 5420 308
= 17 5421
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
imp 5419 5426
imp 5427 89
imp 5428 89
imp 5413 5429
imp 5430 89
imp 5431 89
imp 2521 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
* 2109 921
= 280 5441
imp 5442 89
all 5443
imp 5444 89
imp 5445 3759
all 5446
all 5447
all 5448
* 1175 320
s 5450
* 5451 127
s 5452
= 3444 5453
imp 5454 89
all 5455
imp 5456 89
* 1 5453
+ 5458 914
= 142 5459
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 5457 5464
imp 5465 89
* 5451 5
s 5467
= 3064 5468
imp 5469 89
all 5470
imp 5471 89
* 1 5468
+ 5473 318
= 17 5474
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 5472 5479
imp 5480 89
imp 5481 89
imp 5466 5482
imp 5483 89
imp 5484 89
imp 5449 5485
imp 5486 89
imp 5487 89
imp 278 5488
imp 5489 89
imp 5490 89
imp 262 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
* 3021 919
= 280 5506
imp 5507 89
all 5508
imp 5509 89
imp 5510 3937
all 5511
all 5512
all 5513
* 1504 318
s 5515
* 5516 127
s 5517
= 3586 5518
imp 5519 89
all 5520
imp 5521 89
* 1 5518
+ 5523 921
= 142 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 5522 5529
imp 5530 89
* 5516 5
s 5532
= 3444 5533
imp 5534 89
all 5535
imp 5536 89
* 1 5533
+ 5538 914
= 17 5539
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 5537 5544
imp 5545 89
imp 5546 89
imp 5531 5547
imp 5548 89
imp 5549 89
imp 5514 5550
imp 5551 89
imp 5552 89
imp 278 5553
imp 5554 89
imp 5555 89
imp 262 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
= 184 318
imp 5571 89
all 5572
imp 5573 89
imp 5574 4422
all 5575
all 5576
= 964 983
imp 5578 89
all 5579
imp 5580 89
+ 988 285
= 17 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 5581 5587
imp 5588 89
imp 5589 89
imp 5577 5590
imp 5591 89
imp 5592 89
imp 2521 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
= 263 308
imp 5602 89
all 5603
imp 5604 89
+ 51 17
= 5606 142
imp 5605 5607
+ 308 1
= 5609 51
imp 5610 89
all 5611
imp 5612 89
imp 5613 1675
imp 5614 89
imp 5608 5615
imp 5616 89
+ 320 5163
+ 308 5165
= 5618 5619
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
* 2242 318
+ 5627 5337
= 5336 5628
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
imp 5626 5636
imp 5637 89
imp 4507 5638
imp 5617 5639
imp 5601 5640
imp 5570 5641
* 3721 1177
= 280 5643
imp 5644 89
all 5645
imp 5646 89
imp 5647 4084
all 5648
all 5649
all 5650
* 2111 914
s 5652
* 5653 127
s 5654
= 4664 5655
imp 5656 89
all 5657
imp 5658 89
* 1 5655
+ 5660 919
= 142 5661
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 5659 5666
imp 5667 89
* 5653 5
s 5669
= 3586 5670
imp 5671 89
all 5672
imp 5673 89
* 1 5670
+ 5675 921
= 17 5676
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
imp 5674 5681
imp 5682 89
imp 5683 89
imp 5668 5684
imp 5685 89
imp 5686 89
imp 5651 5687
imp 5688 89
imp 5689 89
imp 278 5690
imp 5691 89
imp 5692 89
imp 262 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 3123 4524
all 5708
all 5709
= 1449 3143
imp 5711 89
all 5712
imp 5713 89
+ 3148 292
= 17 5715
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 5714 5720
imp 5721 89
imp 5722 89
imp 5710 5723
imp 5724 89
imp 5725 89
imp 2521 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
+ 318 5222
+ 285 5224
= 5735 5736
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
+ 320 5353
* 3214 914
+ 5745 5355
= 5744 5746
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
imp 5743 5754
imp 5755 89
imp 4538 5756
imp 3184 5757
imp 5734 5758
imp 5707 5759
all 5760
* 3899 1175
= 280 5762
imp 5763 89
all 5764
imp 5765 89
imp 5766 4847
all 5767
all 5768
all 5769
s 5441
* 5771 127
s 5772
= 4713 5773
imp 5774 89
all 5775
imp 5776 89
* 1 5773
+ 5778 1177
= 142 5779
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
imp 5777 5784
imp 5785 89
* 5771 5
s 5787
= 4664 5788
imp 5789 89
all 5790
imp 5791 89
* 1 5788
+ 5793 919
= 17 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 5792 5799
imp 5800 89
imp 5801 89
imp 5786 5802
imp 5803 89
imp 5804 89
imp 5770 5805
imp 5806 89
imp 5807 89
imp 278 5808
imp 5809 89
imp 5810 89
imp 262 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
= 184 921
imp 5826 89
all 5827
imp 5828 89
imp 5829 4582
all 5830
all 5831
imp 5832 1250
imp 5833 89
imp 5834 89
imp 2521 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
= 3173 285
imp 4990 5844
+ 292 1
= 5846 51
imp 5847 89
all 5848
imp 5849 89
imp 5850 1695
imp 5851 89
imp 5845 5852
imp 5853 89
+ 914 5252
+ 142 5254
= 5855 5856
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
* 3714 921
* 5864 5
+ 318 5865
* 320 17
* 5867 921
* 5864 1
+ 5868 5869
= 5866 5870
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 5863 5878
imp 5879 89
imp 4596 5880
imp 5854 5881
imp 5843 5882
imp 5825 5883
all 5884
all 5885
* 4046 1504
= 280 5887
imp 5888 89
all 5889
imp 5890 89
* 4148 5
+ 4877 5892
s 5893
+ 5894 1
= 5895 327
imp 5896 89
all 5897
imp 5898 89
+ 332 5893
= 292 5900
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
imp 5899 5905
imp 5906 89
imp 5907 4909
imp 5908 89
imp 317 5909
imp 301 5910
imp 5891 5911
all 5912
all 5913
all 5914
+ 3764 1
s 5506
* 5917 127
s 5918
= 5916 5919
imp 5920 89
all 5921
imp 5922 89
* 1 5919
+ 5924 1175
= 142 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 5923 5930
imp 5931 89
* 5917 5
s 5933
= 1436 5934
imp 5935 89
all 5936
imp 5937 89
* 1 5934
+ 5939 320
= 17 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5938 5945
imp 5946 89
imp 5947 89
imp 5932 5948
imp 5949 89
imp 5950 89
imp 5915 5951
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
= 184 919
imp 5972 89
all 5973
imp 5974 89
imp 5975 4631
all 5976
all 5977
imp 5978 1605
imp 5979 89
imp 5980 89
imp 2521 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
= 263 320
imp 5990 89
all 5991
imp 5992 89
= 3173 292
imp 5993 5994
+ 320 1
= 5996 51
imp 5997 89
all 5998
imp 5999 89
imp 6000 1695
imp 6001 89
imp 5995 6002
imp 6003 89
* 3892 5
+ 921 6005
* 3892 1
+ 142 6007
= 6006 6008
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
* 3892 919
* 6016 5
+ 308 6017
* 4973 919
* 6016 1
+ 6019 6020
= 6018 6021
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 6015 6029
imp 6030 89
imp 4645 6031
imp 6004 6032
imp 5989 6033
imp 5971 6034
all 6035
all 6036
all 6037
* 4148 2111
= 280 6039
imp 6040 89
all 6041
imp 6042 89
v n24
* 17 6044
* 4876 5
+ 6045 6046
s 6047
+ 6048 1
= 6049 327
imp 6050 89
all 6051
imp 6052 89
+ 332 6047
= 292 6054
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
imp 6053 6059
imp 6060 89
* 5 6044
+ 17 6062
s 6063
+ 6064 1
= 6065 346
imp 6066 89
all 6067
imp 6068 89
+ 351 6063
= 308 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 6069 6075
imp 6076 89
imp 6077 89
imp 6061 6078
imp 6079 89
imp 317 6080
imp 301 6081
imp 6043 6082
all 6083
all 6084
all 6085
s 5643
* 6087 127
s 6088
= 3064 6089
imp 6090 89
all 6091
imp 6092 89
* 1 6089
+ 6094 318
= 142 6095
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 6093 6100
imp 6101 89
* 6087 5
s 6103
= 1436 6104
imp 6105 89
all 6106
imp 6107 89
* 1 6104
+ 6109 320
= 17 6110
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
imp 6108 6115
imp 6116 89
imp 6117 89
imp 6102 6118
imp 6119 89
imp 6120 89
imp 6086 6121
imp 6122 89
imp 6123 89
imp 278 6124
imp 6125 89
imp 6126 89
imp 262 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
= 184 1177
imp 6142 89
all 6143
imp 6144 89
s 2128
+ 6146 1
= 6147 2530
imp 6148 89
all 6149
imp 6150 89
+ 2535 2128
= 142 6152
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
imp 6151 6157
imp 6158 89
imp 502 6159
imp 6145 6160
all 6161
all 6162
imp 6163 3528
imp 6164 89
imp 6165 89
imp 2521 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
= 263 318
imp 6175 89
all 6176
imp 6177 89
= 3173 320
imp 6178 6179
+ 318 1
= 6181 51
imp 6182 89
all 6183
imp 6184 89
imp 6185 1695
imp 6186 89
imp 6180 6187
imp 6188 89
imp 841 6160
all 6190
all 6191
imp 6192 2580
imp 6193 89
imp 6194 89
imp 2521 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
* 4043 5
+ 285 6204
* 4043 1
+ 142 6206
= 6205 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
* 4043 1177
* 6215 5
+ 308 6216
* 914 17
* 6218 1177
* 6215 1
+ 6219 6220
= 6217 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
imp 6214 6229
imp 6230 89
imp 6203 6231
imp 6189 6232
imp 6174 6233
imp 6141 6234
all 6235
all 6236
all 6237
all 6238
* 4876 1177
= 280 6240
imp 6241 89
all 6242
imp 6243 89
v n25
* 17 6245
* 6044 5
+ 6246 6247
s 6248
+ 6249 1
= 6250 327
imp 6251 89
all 6252
imp 6253 89
+ 332 6248
= 292 6255
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 6254 6260
imp 6261 89
* 5 6245
+ 17 6263
s 6264
+ 6265 1
= 6266 346
imp 6267 89
all 6268
imp 6269 89
+ 351 6264
= 308 6271
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 6270 6276
imp 6277 89
imp 6278 89
imp 6262 6279
imp 6280 89
imp 317 6281
imp 301 6282
imp 6244 6283
all 6284
all 6285
all 6286
* 3899 914
s 6288
* 6289 127
s 6290
= 3064 6291
imp 6292 89
all 6293
imp 6294 89
* 1 6291
+ 6296 318
= 142 6297
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 6295 6302
imp 6303 89
* 6289 5
s 6305
= 1436 6306
imp 6307 89
all 6308
imp 6309 89
* 1 6306
+ 6311 320
= 17 6312
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
imp 6310 6317
imp 6318 89
imp 6319 89
imp 6304 6320
imp 6321 89
imp 6322 89
imp 6287 6323
imp 6324 89
imp 6325 89
imp 278 6326
imp 6327 89
imp 6328 89
imp 262 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
s 3039
+ 6344 1
= 6345 2530
imp 6346 89
all 6347
imp 6348 89
+ 2535 3039
= 142 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6349 6355
imp 6356 89
imp 502 6357
imp 3123 6358
all 6359
all 6360
imp 6361 3157
imp 6362 89
imp 6363 89
imp 2521 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 841 6358
all 6373
all 6374
imp 6375 2580
imp 6376 89
imp 6377 89
imp 2521 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
* 4146 5
+ 285 6387
* 4146 1
+ 142 6389
= 6388 6390
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
* 4146 1175
* 6398 5
+ 308 6399
* 3214 1175
* 6398 1
+ 6401 6402
= 6400 6403
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 6397 6411
imp 6412 89
imp 6386 6413
imp 3184 6414
imp 6372 6415
imp 6343 6416
all 6417
all 6418
all 6419
all 6420
all 6421
* 6044 1177
= 280 6423
imp 6424 89
all 6425
imp 6426 89
v n26
* 17 6428
* 6245 5
+ 6429 6430
s 6431
+ 6432 1
= 6433 327
imp 6434 89
all 6435
imp 6436 89
+ 332 6431
= 292 6438
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
imp 6437 6443
imp 6444 89
* 5 6428
+ 17 6446
s 6447
+ 6448 1
= 6449 346
imp 6450 89
all 6451
imp 6452 89
+ 351 6447
= 308 6454
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 6453 6459
imp 6460 89
imp 6461 89
imp 6445 6462
imp 6463 89
imp 317 6464
imp 301 6465
imp 6427 6466
all 6467
all 6468
all 6469
* 4046 914
s 6471
* 6472 127
s 6473
= 3064 6474
imp 6475 89
all 6476
imp 6477 89
* 1 6474
+ 6479 318
= 142 6480
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
imp 6478 6485
imp 6486 89
* 6472 5
s 6488
= 1436 6489
imp 6490 89
all 6491
imp 6492 89
* 1 6489
+ 6494 320
= 17 6495
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
imp 6493 6500
imp 6501 89
imp 6502 89
imp 6487 6503
imp 6504 89
imp 6505 89
imp 6470 6506
imp 6507 89
imp 6508 89
imp 278 6509
imp 6510 89
imp 6511 89
imp 262 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
s 3739
+ 6527 1
= 6528 2530
imp 6529 89
all 6530
imp 6531 89
+ 2535 3739
= 142 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 6532 6538
imp 6539 89
imp 502 6540
imp 3123 6541
all 6542
all 6543
imp 6544 3157
imp 6545 89
imp 6546 89
imp 2521 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 841 6541
all 6556
all 6557
imp 6558 2580
imp 6559 89
imp 6560 89
imp 2521 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 3227
imp 3184 6570
imp 6555 6571
imp 6526 6572
all 6573
all 6574
all 6575
all 6576
all 6577
all 6578
imp 4761 6579
* 6245 1177
= 280 6581
imp 6582 89
all 6583
imp 6584 89
v n27
* 17 6586
* 6428 5
+ 6587 6588
s 6589
+ 6590 1
= 6591 327
imp 6592 89
all 6593
imp 6594 89
+ 332 6589
= 292 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 6595 6601
imp 6602 89
* 5 6586
+ 17 6604
s 6605
+ 6606 1
= 6607 346
imp 6608 89
all 6609
imp 6610 89
+ 351 6605
= 308 6612
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
imp 6611 6617
imp 6618 89
imp 6619 89
imp 6603 6620
imp 6621 89
imp 317 6622
imp 301 6623
imp 6585 6624
all 6625
all 6626
all 6627
* 4148 914
s 6629
* 6630 127
s 6631
= 3064 6632
imp 6633 89
all 6634
imp 6635 89
* 1 6632
+ 6637 318
= 142 6638
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 6636 6643
imp 6644 89
* 6630 5
s 6646
= 1436 6647
imp 6648 89
all 6649
imp 6650 89
* 1 6647
+ 6652 320
= 17 6653
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 6651 6658
imp 6659 89
imp 6660 89
imp 6645 6661
imp 6662 89
imp 6663 89
imp 6628 6664
imp 6665 89
imp 6666 89
imp 278 6667
imp 6668 89
imp 6669 89
imp 262 6670
imp 6671 89
imp 6672 89
all 6673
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
imp 6684 3230
all 6685
all 6686
all 6687
all 6688
all 6689
all 6690
imp 4825 6691
all 6692
v n28
* 17 6694
* 6586 5
+ 6695 6696
s 6697
+ 6698 1
= 6699 327
imp 6700 89
all 6701
imp 6702 89
+ 332 6697
= 292 6704
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
imp 6703 6709
imp 6710 89
* 5 6694
+ 17 6712
s 6713
+ 6714 1
= 6715 346
imp 6716 89
all 6717
imp 6718 89
+ 351 6713
= 308 6720
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 6719 6725
imp 6726 89
imp 6727 89
imp 6711 6728
imp 6729 89
imp 317 6730
imp 301 6731
imp 3020 6732
all 6733
all 6734
all 6735
imp 6736 3099
imp 6737 89
imp 6738 89
imp 278 6739
imp 6740 89
imp 6741 89
imp 262 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 6756 3230
all 6757
all 6758
all 6759
all 6760
all 6761
all 6762
imp 4871 6763
all 6764
all 6765
v n29
* 17 6767
+ 6768 3023
s 6769
+ 6770 1
= 6771 327
imp 6772 89
all 6773
imp 6774 89
+ 332 6769
= 292 6776
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 6775 6781
imp 6782 89
* 5 6767
+ 17 6784
s 6785
+ 6786 1
= 6787 346
imp 6788 89
all 6789
imp 6790 89
+ 351 6785
= 308 6792
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 6791 6797
imp 6798 89
imp 6799 89
imp 6783 6800
imp 6801 89
imp 317 6802
imp 301 6803
imp 3020 6804
all 6805
all 6806
all 6807
imp 6808 3099
imp 6809 89
imp 6810 89
imp 278 6811
imp 6812 89
imp 6813 89
imp 262 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 3230
all 6829
all 6830
all 6831
all 6832
all 6833
all 6834
imp 4937 6835
all 6836
all 6837
all 6838
spec 3242 921 3262
spec 6839 914 6840
spec 6766 318 6841
spec 6693 292 6842
spec 6580 285 6843
mp 4712 6844 3262
spec 6422 127 6845
spec 6239 308 6846
spec 6038 142 6847
spec 5886 17 6848
spec 5761 5 6849
spec 5642 1 6850
= 280 320
imp 6852 89
all 6853
imp 6854 89
imp 6855 3937
all 6856
all 6857
all 6858
* 734 127
s 6860
= 3586 6861
imp 6862 89
all 6863
imp 6864 89
* 1 6861
+ 6866 921
= 142 6867
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 6865 6872
imp 6873 89
= 3444 2742
imp 6875 89
all 6876
imp 6877 89
+ 2747 914
= 17 6879
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 6878 6884
imp 6885 89
imp 6886 89
imp 6874 6887
imp 6888 89
imp 6889 89
imp 6859 6890
imp 6891 89
imp 6892 89
imp 278 6893
imp 6894 89
imp 6895 89
imp 262 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
subst 4455 4453 320 3262 4461
subst 6910 320 4453 6911 3262
mp 5505 6851 6912
mp 5440 6913 3262
mp 5406 6914 3262
mp 3198 6915 3262
mp 5324 3262 3262
intro 6917
intro 6918
mp 5396 6916 6919
intro 6920
dne 6921
mp 5324 5386 6922
mp 5294 5315 6923
mp 5192 5286 6924
= 4955 308
imp 6926 89
all 6927
imp 6928 89
imp 5077 5173
spec 1833 5175 3262
spec 6930 142 6931
mp 6929 6932 3262
mp 5184 6925 6933
mp 5162 5177 6934
subst 5077 5078 5079 5152 6935
mp 4960 5073 6936
mp 4493 4954 6937
mp 4467 4489 6938
subst 4449 4450 320 4463 6939
mp 4445 3262 6940
intro 6941
gen 6942
mp 4406 4441 6943
intro 6944
dne 6945
mp 4404 3262 6946
intro 6947
gen 6948
mp 4382 4400 6949
intro 6950
dne 6951
mp 4371 3262 6952
intro 6953
gen 6954
mp 4333 4367 6955
intro 6956
dne 6957
mp 4301 3262 6958
intro 6959
gen 6960
mp 2491 4297 6961
intro 6962
dne 6963
mp 2007 3262 6964
intro 6965
= 1 308
= 48 308
imp 6968 89
all 6969
imp 6970 89
spec 2353 142 3262
subst 2015 308 0 3262 4297
mp 6971 6972 6973
refl 142
law 6975
subst 6967 142 0 6974 6976
spec 102 17 3262
subst 2335 0 142 6977 6978
mp 2007 3262 6979
intro 6980
mp 3268 6966 6981
intro 6982
dne 6983
intro 6984
intro 6985
intro 6986
intro 6987
intro 6988
gen 6989
gen 6990
gen 6991
gen 6992
gen 6993
gen 6994
gen 6995
gen 6996
mp 3261 3266 6997
intro 6998
* 2111 3587
= 280 7000
imp 7001 89
all 7002
imp 7003 89
imp 7004 3059
all 7005
all 7006
all 7007
* 1177 1021
s 7009
* 7010 127
s 7011
= 3064 7012
imp 7013 89
all 7014
imp 7015 89
* 1 7012
+ 7017 318
= 142 7018
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
imp 7016 7023
imp 7024 89
* 7010 5
s 7026
= 1436 7027
imp 7028 89
all 7029
imp 7030 89
* 1 7027
+ 7032 320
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
= 184 1021
imp 7065 89
all 7066
imp 7067 89
imp 7068 3138
all 7069
all 7070
s 1435
* 7072 5
s 7073
= 981 7074
imp 7075 89
all 7076
imp 7077 89
* 1 7074
+ 7079 308
= 17 7080
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
imp 7078 7085
imp 7086 89
imp 7087 89
imp 7071 7088
imp 7089 89
imp 7090 89
imp 2521 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
= 263 963
imp 7100 89
all 7101
imp 7102 89
= 3173 734
imp 7103 7104
= 964 51
imp 7106 89
all 7107
imp 7108 89
imp 7109 1695
imp 7110 89
imp 7105 7111
imp 7112 89
* 965 17
* 7114 320
+ 7115 3216
= 3213 7116
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
imp 3210 7124
imp 7125 89
imp 3198 7126
imp 7113 7127
imp 7099 7128
imp 7064 7129
all 7130
all 7131
all 7132
all 7133
all 7134
imp 3236 7135
all 7136
* 1504 0
= 280 7138
imp 7139 89
all 7140
imp 7141 89
imp 7142 2148
all 7143
all 7144
all 7145
* 919 0
s 7147
* 7148 127
s 7149
= 3064 7150
imp 7151 89
all 7152
imp 7153 89
* 1 7150
+ 7155 318
= 142 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7154 7161
imp 7162 89
* 7148 5
s 7164
= 1436 7165
imp 7166 89
all 7167
imp 7168 89
* 1 7165
+ 7170 320
= 17 7171
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
imp 7169 7176
imp 7177 89
imp 7178 89
imp 7163 7179
imp 7180 89
imp 7181 89
imp 7146 7182
imp 7183 89
imp 7184 89
imp 278 7185
imp 7186 89
imp 7187 89
imp 262 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 2525 4348
all 7203
all 7204
imp 7205 1365
imp 7206 89
imp 7207 89
imp 2521 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
= 263 0
imp 7217 89
all 7218
imp 7219 89
= 3173 0
imp 7220 7221
= 2 51
imp 7223 89
all 7224
imp 7225 89
imp 7226 1695
imp 7227 89
imp 7222 7228
imp 7229 89
* 2417 5
+ 285 7231
+ 142 4955
= 7232 7233
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
* 5325 5
+ 308 7241
* 0 17
* 7243 292
* 5325 1
+ 7244 7245
= 7242 7246
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
imp 7240 7254
imp 7255 89
imp 4362 7256
imp 7230 7257
imp 7216 7258
imp 7202 7259
all 7260
all 7261
all 7262
all 7263
all 7264
ind 3236
+ 17 3202
= 5387 7267
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
= 308 1
imp 2525 3138
all 7276
all 7277
imp 7278 2679
imp 7279 89
imp 7280 89
imp 2521 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 7289 2050
spec 2692 285 3262
spec 7290 17 7291
mp 7216 7292 3262
refl 17
law 7294
subst 1676 17 51 7293 7295
= 142 51
imp 1942 89
imp 7297 7298
imp 284 2148
all 7300
all 7301
all 7302
= 3064 249
imp 7304 89
all 7305
imp 7306 89
+ 254 318
= 142 7308
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 7307 7313
imp 7314 89
= 1436 265
imp 7316 89
all 7317
imp 7318 89
+ 270 320
= 17 7320
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 7319 7325
imp 7326 89
imp 7327 89
imp 7315 7328
imp 7329 89
imp 7330 89
imp 7303 7331
imp 7332 89
imp 7333 89
imp 278 7334
imp 7335 89
imp 7336 89
imp 262 7337
imp 7338 89
imp 7339 89
all 7340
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
imp 284 3059
all 7352
all 7353
all 7354
= 3444 249
imp 7356 89
all 7357
imp 7358 89
+ 254 914
= 142 7360
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 7359 7365
imp 7366 89
imp 7367 1365
imp 7368 89
imp 7369 89
imp 7355 7370
imp 7371 89
imp 7372 89
imp 278 7373
imp 7374 89
imp 7375 89
imp 262 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
= 308 51
imp 7391 207
imp 7392 89
imp 7390 7393
imp 284 3759
all 7395
all 7396
all 7397
imp 7398 1368
imp 7399 89
imp 7400 89
imp 278 7401
imp 7402 89
imp 7403 89
imp 262 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 7418 1391
all 7419
+ 3900 1300
s 7421
+ 7422 1
= 7423 327
imp 7424 89
all 7425
imp 7426 89
+ 332 7421
= 292 7428
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
imp 7427 7433
imp 7434 89
imp 7435 3933
imp 7436 89
imp 317 7437
imp 301 7438
imp 284 7439
all 7440
all 7441
all 7442
imp 7443 1368
imp 7444 89
imp 7445 89
imp 278 7446
imp 7447 89
imp 7448 89
imp 262 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
imp 7463 1391
all 7464
all 7465
spec 1395 318 3262
spec 7466 320 7467
spec 7420 142 7468
spec 7394 127 7469
imp 6855 3059
all 7471
all 7472
all 7473
= 3444 6861
imp 7475 89
all 7476
imp 7477 89
+ 6866 914
= 142 7479
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
imp 7478 7484
imp 7485 89
= 3064 2742
imp 7487 89
all 7488
imp 7489 89
+ 2747 318
= 17 7491
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
imp 7490 7496
imp 7497 89
imp 7498 89
imp 7486 7499
imp 7500 89
imp 7501 89
imp 7474 7502
imp 7503 89
imp 7504 89
imp 278 7505
imp 7506 89
imp 7507 89
imp 262 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
* 292 0
mul0 292
law 7524
subst 7522 7523 0 7525 3262
mp 7351 7470 7526
mp 7297 3262 3262
intro 7528
intro 7529
mp 7299 7527 7530
intro 7531
dne 7532
subst 7275 51 17 7296 7533
+ 17 3200
= 7535 7267
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
* 308 308
spec 2830 7543 3262
spec 7542 142 7544
subst 7274 142 17 7534 7545
mp 7240 3262 7546
+ 17 3216
= 5316 7548
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
* 48 308
= 142 1
* 0 5
* 7558 285
= 1 7559
= 7559 1
* 0 308
spec 49 308 3262
= 7559 1278
spec 49 1 3262
refl 7556
law 7566
subst 7564 48 0 7565 7567
subst 7561 7562 0 7563 7568
subst 7560 7556 0 7569 7567
mp 1942 3262 3262
intro 7571
intro 7572
mp 7299 7527 7573
intro 7574
dne 7575
subst 7557 0 7556 7570 7576
+ 17 3212
= 7578 7548
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
* 7543 308
spec 2830 7586 3262
spec 7585 127 7587
subst 7555 127 7556 7577 7588
mp 7253 7547 7589
intro 7590
intro 7591
intro 7592
intro 7593
intro 7594
gen 7595
gen 7596
gen 7597
gen 7598
gen 7599
mp 7265 7266 7600
* 3021 1504
= 280 7602
imp 7603 89
all 7604
imp 7605 89
imp 7606 3937
all 7607
all 7608
all 7609
* 1504 919
s 7611
* 7612 127
s 7613
= 964 7614
imp 7615 89
all 7616
imp 7617 89
* 1 7614
+ 7619 285
= 142 7620
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
imp 7618 7625
imp 7626 89
* 7612 5
s 7628
= 981 7629
imp 7630 89
all 7631
imp 7632 89
* 1 7629
+ 7634 308
= 17 7635
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
imp 7633 7640
imp 7641 89
imp 7642 89
imp 7627 7643
imp 7644 89
imp 7645 89
imp 7610 7646
imp 7647 89
imp 7648 89
imp 278 7649
imp 7650 89
imp 7651 89
imp 262 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
all 7670
imp 918 4084
all 7672
all 7673
all 7674
imp 7675 1000
imp 7676 89
imp 7677 89
imp 278 7678
imp 7679 89
imp 7680 89
imp 262 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
+ 4149 922
s 7702
+ 7703 1
= 7704 327
imp 7705 89
all 7706
imp 7707 89
+ 332 7702
= 292 7709
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
imp 7708 7714
imp 7715 89
imp 7716 4181
imp 7717 89
imp 317 7718
imp 301 7719
imp 918 7720
all 7721
all 7722
all 7723
imp 7724 1000
imp 7725 89
imp 7726 89
imp 278 7727
imp 7728 89
imp 7729 89
imp 262 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
all 7750
spec 1107 914 3262
spec 7751 318 7752
spec 7701 1031 7753
= 5203 5619
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
+ 285 5335
* 1435 127
* 7763 318
+ 7764 5337
= 7762 7765
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 7761 7773
imp 7774 89
+ 320 5222
= 7776 5736
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
+ 292 5353
* 1219 142
* 7785 914
+ 7786 5355
= 7784 7787
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 7783 7795
imp 7796 89
imp 6145 4582
all 7798
all 7799
= 280 3338
imp 7801 89
all 7802
imp 7803 89
+ 3343 127
= 17 7805
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 7804 7810
imp 7811 89
imp 7812 89
imp 7800 7813
imp 7814 89
imp 7815 89
imp 2521 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
all 7825
imp 4645 89
all 7827
imp 7828 89
spec 2637 318 3262
spec 7829 292 7830
+ 318 5252
+ 292 5254
= 7832 7833
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
+ 320 5865
* 1021 308
* 7842 921
+ 7843 5869
= 7841 7844
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
imp 7840 7852
imp 7853 89
imp 5004 6175
= 4996 51
imp 7856 89
all 7857
imp 7858 89
imp 7859 206
imp 7860 89
imp 7855 7861
imp 7862 89
imp 7863 89
all 7864
= 25 921
imp 7866 89
all 7867
imp 7868 89
= 8 914
imp 7869 7870
= 5009 17
imp 7872 89
all 7873
imp 7874 89
imp 7875 206
imp 7876 89
imp 7871 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
spec 2647 320 3262
spec 7882 51 7883
+ 914 6005
+ 320 6007
= 7885 7886
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
+ 318 6017
* 3321 285
* 7895 919
+ 7896 6020
= 7894 7897
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
imp 7893 7905
imp 7906 89
imp 6203 89
all 7908
imp 6386 89
all 7910
imp 7911 89
spec 2637 921 3262
spec 7912 1 7913
+ 921 6204
+ 318 6206
= 7915 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
+ 914 6216
* 3445 292
* 7925 1177
+ 7926 6220
= 7924 7927
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 7923 7935
imp 7936 89
+ 919 6387
+ 17 6389
= 7938 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
* 1175 0
+ 920 7947
* 127 1177
+ 7949 7138
= 7950 1
= 1 320
= 184 3942
imp 7953 89
all 7954
imp 7955 89
imp 7956 6160
all 7957
all 7958
s 3587
* 7960 5
s 7961
= 3444 7962
imp 7963 89
all 7964
imp 7965 89
* 1 7962
+ 7967 914
= 17 7968
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 7966 7973
imp 7974 89
imp 7975 89
imp 7959 7976
imp 7977 89
imp 7978 89
imp 2521 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
= 184 1504
imp 7988 89
all 7989
imp 7990 89
imp 7991 6160
all 7992
all 7993
imp 7994 3847
imp 7995 89
imp 7996 89
imp 2521 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
= 184 2111
imp 8006 89
all 8007
imp 8008 89
imp 8009 6358
all 8010
all 8011
= 964 3781
imp 8013 89
all 8014
imp 8015 89
+ 3786 285
= 17 8017
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 8016 8022
imp 8023 89
imp 8024 89
imp 8012 8025
imp 8026 89
imp 8027 89
imp 2521 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
= 184 4771
imp 8037 89
all 8038
imp 8039 89
imp 8040 6358
all 8041
all 8042
s 3764
* 8044 5
s 8045
= 280 8046
imp 8047 89
all 8048
imp 8049 89
* 1 8046
+ 8051 127
= 17 8052
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
imp 8050 8057
imp 8058 89
imp 8059 89
imp 8043 8060
imp 8061 89
imp 8062 89
imp 2521 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
= 1 7949
imp 8071 8072
imp 8036 8073
= 184 2109
imp 8075 89
all 8076
imp 8077 89
imp 8078 6541
all 8079
all 8080
= 733 3959
imp 8082 89
all 8083
imp 8084 89
+ 3964 142
= 17 8086
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 8085 8091
imp 8092 89
imp 8093 89
imp 8081 8094
imp 8095 89
imp 8096 89
imp 2521 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
s 2109
= 184 8106
imp 8107 89
all 8108
imp 8109 89
imp 8110 6541
all 8111
all 8112
s 3942
* 8114 5
s 8115
= 280 8116
imp 8117 89
all 8118
imp 8119 89
* 1 8116
+ 8121 127
= 17 8122
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
imp 8120 8127
imp 8128 89
imp 8129 89
imp 8113 8130
imp 8131 89
imp 8132 89
imp 2521 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
= 1 1194
imp 8141 8142
imp 8105 8143
all 8144
s 3917
+ 8146 1
= 8147 2530
imp 8148 89
all 8149
imp 8150 89
+ 2535 3917
= 142 8152
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
imp 8151 8157
imp 8158 89
imp 502 8159
imp 2721 8160
all 8161
all 8162
imp 8163 2844
imp 8164 89
imp 8165 89
imp 2521 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 2865 8160
all 8175
all 8176
imp 8177 2885
imp 8178 89
imp 8179 89
imp 2521 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
= 1 1522
imp 8188 8189
imp 8174 8190
all 8191
all 8192
spec 2902 919 3262
spec 8193 914 8194
spec 8145 17 8195
spec 8074 292 8196
mp 8005 8197 3262
mp 7987 8198 3262
refl 292
law 8200
subst 7952 292 920 8199 8201
+ 920 0
add0 920
law 8204
+ 7949 1
= 7950 8206
mul0 1175
law 8208
refl 7948
law 8210
subst 8207 7947 0 8209 8211
subst 7951 8203 920 8205 8212
subst 7951 920 292 8202 8213
+ 17 6387
* 308 1504
* 2109 0
+ 8216 8217
+ 8218 6389
= 8215 8219
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
* 142 919
* 127 921
* 1175 8228
+ 8227 8229
* 308 1177
* 1504 8227
+ 8231 8232
= 8233 1
* 1175 127
* 8235 921
+ 8227 8236
= 1 914
= 318 8237
* 142 921
* 127 919
+ 8240 8241
= 320 8242
imp 8243 89
imp 8239 8244
* 4046 3021
+ 8246 4046
= 280 8247
imp 8248 89
all 8249
imp 8250 89
imp 8251 5911
all 8252
all 8253
all 8254
+ 7602 3021
s 8256
* 8257 127
s 8258
= 5916 8259
imp 8260 89
all 8261
imp 8262 89
* 1 8259
+ 8264 1175
= 142 8265
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 8263 8270
imp 8271 89
* 8257 5
s 8273
= 4713 8274
imp 8275 89
all 8276
imp 8277 89
* 1 8274
+ 8279 1177
= 17 8280
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
imp 8278 8285
imp 8286 89
imp 8287 89
imp 8272 8288
imp 8289 89
imp 8290 89
imp 8255 8291
imp 8292 89
imp 8293 89
imp 278 8294
imp 8295 89
imp 8296 89
imp 262 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
= 280 4046
imp 8312 89
all 8313
imp 8314 89
imp 8315 5911
all 8316
all 8317
all 8318
+ 8106 1
s 3021
* 8321 127
s 8322
= 8320 8323
imp 8324 89
all 8325
imp 8326 89
* 1 8323
+ 8328 2109
= 142 8329
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
imp 8327 8334
imp 8335 89
+ 4771 1
* 8321 5
s 8338
= 8337 8339
imp 8340 89
all 8341
imp 8342 89
* 1 8339
+ 8344 2111
= 17 8345
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
imp 8343 8350
imp 8351 89
imp 8352 89
imp 8336 8353
imp 8354 89
imp 8355 89
imp 8319 8356
imp 8357 89
imp 8358 89
imp 278 8359
imp 8360 89
imp 8361 89
imp 262 8362
imp 8363 89
imp 8364 89
all 8365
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
= 280 4148
imp 8377 89
all 8378
imp 8379 89
imp 8380 6082
all 8381
all 8382
all 8383
+ 8321 1
s 3721
* 8386 127
s 8387
= 8385 8388
imp 8389 89
all 8390
imp 8391 89
* 1 8388
+ 8393 3021
= 142 8394
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
imp 8392 8399
imp 8400 89
* 8386 5
s 8402
= 8320 8403
imp 8404 89
all 8405
imp 8406 89
* 1 8403
+ 8408 2109
= 17 8409
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
imp 8407 8414
imp 8415 89
imp 8416 89
imp 8401 8417
imp 8418 89
imp 8419 89
imp 8384 8420
imp 8421 89
imp 8422 89
imp 278 8423
imp 8424 89
imp 8425 89
imp 262 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
* 4148 3721
+ 8441 4148
= 280 8442
imp 8443 89
all 8444
imp 8445 89
imp 8446 6082
all 8447
all 8448
all 8449
+ 3942 1
* 3721 2111
+ 8452 3721
s 8453
* 8454 127
s 8455
= 8451 8456
imp 8457 89
all 8458
imp 8459 89
* 1 8456
+ 8461 1504
= 142 8462
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
imp 8460 8467
imp 8468 89
* 8454 5
s 8470
= 981 8471
imp 8472 89
all 8473
imp 8474 89
* 1 8471
+ 8476 308
= 17 8477
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 8475 8482
imp 8483 89
imp 8484 89
imp 8469 8485
imp 8486 89
imp 8487 89
imp 8450 8488
imp 8489 89
imp 8490 89
imp 278 8491
imp 8492 89
imp 8493 89
imp 262 8494
imp 8495 89
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
* 1504 142
* 8509 919
+ 8231 8510
= 914 8511
* 308 919
* 142 1177
+ 8513 8514
= 1 8515
imp 8516 89
imp 8512 8517
imp 8518 89
imp 8508 8519
imp 8440 8520
= 280 4876
imp 8522 89
all 8523
imp 8524 89
imp 8525 6283
all 8526
all 8527
all 8528
+ 8386 1
s 3899
* 8531 127
s 8532
= 8530 8533
imp 8534 89
all 8535
imp 8536 89
* 1 8533
+ 8538 3721
= 142 8539
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
imp 8537 8544
imp 8545 89
* 8531 5
s 8547
= 8385 8548
imp 8549 89
all 8550
imp 8551 89
* 1 8548
+ 8553 3021
= 17 8554
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
imp 8552 8559
imp 8560 89
imp 8561 89
imp 8546 8562
imp 8563 89
imp 8564 89
imp 8529 8565
imp 8566 89
imp 8567 89
imp 278 8568
imp 8569 89
imp 8570 89
imp 262 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
* 4876 3899
+ 8586 4876
= 280 8587
imp 8588 89
all 8589
imp 8590 89
imp 8591 6283
all 8592
all 8593
all 8594
* 3899 2109
+ 8596 3899
s 8597
* 8598 127
s 8599
= 964 8600
imp 8601 89
all 8602
imp 8603 89
* 1 8600
+ 8605 285
= 142 8606
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 8604 8611
imp 8612 89
* 8598 5
s 8614
= 981 8615
imp 8616 89
all 8617
imp 8618 89
* 1 8615
+ 8620 308
= 17 8621
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
imp 8619 8626
imp 8627 89
imp 8628 89
imp 8613 8629
imp 8630 89
imp 8631 89
imp 8595 8632
imp 8633 89
imp 8634 89
imp 278 8635
imp 8636 89
imp 8637 89
imp 262 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
* 285 1175
* 2111 308
* 8654 1177
+ 8653 8655
= 5 8656
* 285 1177
* 308 1175
+ 8658 8659
= 1 8660
imp 8661 89
imp 8657 8662
imp 8663 89
imp 8652 8664
imp 8585 8665
all 8666
= 280 6044
imp 8668 89
all 8669
imp 8670 89
imp 8671 6466
all 8672
all 8673
all 8674
+ 8531 1
s 4046
* 8677 127
s 8678
= 8676 8679
imp 8680 89
all 8681
imp 8682 89
* 1 8679
+ 8684 3899
= 142 8685
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 8683 8690
imp 8691 89
* 8677 5
s 8693
= 1449 8694
imp 8695 89
all 8696
imp 8697 89
* 1 8694
+ 8699 292
= 17 8700
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 8698 8705
imp 8706 89
imp 8707 89
imp 8692 8708
imp 8709 89
imp 8710 89
imp 8675 8711
imp 8712 89
imp 8713 89
imp 278 8714
imp 8715 89
imp 8716 89
imp 262 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
* 6044 4046
+ 8732 6044
= 280 8733
imp 8734 89
all 8735
imp 8736 89
imp 8737 6466
all 8738
all 8739
all 8740
s 8247
* 8742 127
s 8743
= 964 8744
imp 8745 89
all 8746
imp 8747 89
* 1 8744
+ 8749 285
= 142 8750
imp 8751 89
all 8752
imp 8753 89
imp 8754 89
imp 8748 8755
imp 8756 89
* 8742 5
s 8758
= 981 8759
imp 8760 89
all 8761
imp 8762 89
* 1 8759
+ 8764 308
= 17 8765
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
imp 8763 8770
imp 8771 89
imp 8772 89
imp 8757 8773
imp 8774 89
imp 8775 89
imp 8741 8776
imp 8777 89
imp 8778 89
imp 278 8779
imp 8780 89
imp 8781 89
imp 262 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
* 292 1504
* 2109 285
* 8798 17
+ 8797 8799
= 5 8800
* 285 1504
+ 3214 8802
= 1 8803
imp 8804 89
imp 8801 8805
imp 8806 89
imp 8796 8807
imp 8731 8808
all 8809
all 8810
= 280 6245
imp 8812 89
all 8813
imp 8814 89
imp 8815 6624
all 8816
all 8817
all 8818
s 4148
* 8820 127
s 8821
= 1436 8822
imp 8823 89
all 8824
imp 8825 89
* 1 8822
+ 8827 320
= 142 8828
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
imp 8826 8833
imp 8834 89
* 8820 5
s 8836
= 1449 8837
imp 8838 89
all 8839
imp 8840 89
* 1 8837
+ 8842 292
= 17 8843
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
imp 8841 8848
imp 8849 89
imp 8850 89
imp 8835 8851
imp 8852 89
imp 8853 89
imp 8819 8854
imp 8855 89
imp 8856 89
imp 278 8857
imp 8858 89
imp 8859 89
imp 262 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
all 8872
imp 8873 89
* 6245 4148
+ 8875 6245
= 280 8876
imp 8877 89
all 8878
imp 8879 89
imp 8880 6624
all 8881
all 8882
all 8883
s 8442
* 8885 127
s 8886
= 964 8887
imp 8888 89
all 8889
imp 8890 89
* 1 8887
+ 8892 285
= 142 8893
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
imp 8891 8898
imp 8899 89
* 8885 5
s 8901
= 981 8902
imp 8903 89
all 8904
imp 8905 89
* 1 8902
+ 8907 308
= 17 8908
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
imp 8906 8913
imp 8914 89
imp 8915 89
imp 8900 8916
imp 8917 89
imp 8918 89
imp 8884 8919
imp 8920 89
imp 8921 89
imp 278 8922
imp 8923 89
imp 8924 89
imp 262 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
* 320 127
* 3021 292
* 8941 17
+ 8940 8942
= 5 8943
* 292 127
+ 5867 8945
= 1 8946
imp 8947 89
imp 8944 8948
imp 8949 89
imp 8939 8950
imp 8874 8951
all 8952
all 8953
all 8954
imp 1174 6732
all 8956
all 8957
all 8958
imp 8959 1465
imp 8960 89
imp 8961 89
imp 278 8962
imp 8963 89
imp 8964 89
imp 262 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
* 6428 4876
+ 8980 919
= 280 8981
imp 8982 89
all 8983
imp 8984 89
imp 8985 6732
all 8986
all 8987
all 8988
+ 8586 318
s 8990
* 8991 127
s 8992
= 964 8993
imp 8994 89
all 8995
imp 8996 89
* 1 8993
+ 8998 285
= 142 8999
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
imp 8997 9004
imp 9005 89
* 8991 5
s 9007
= 981 9008
imp 9009 89
all 9010
imp 9011 89
* 1 9008
+ 9013 308
= 17 9014
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
imp 9012 9019
imp 9020 89
imp 9021 89
imp 9006 9022
imp 9023 89
imp 9024 89
imp 8989 9025
imp 9026 89
imp 9027 89
imp 278 9028
imp 9029 89
imp 9030 89
imp 262 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
* 3721 320
* 9046 17
+ 4453 9047
= 5 9048
+ 4973 8940
= 1 9050
imp 9051 89
imp 9049 9052
imp 9053 89
imp 9045 9054
imp 8979 9055
all 9056
all 9057
all 9058
all 9059
= 280 8246
imp 9061 89
all 9062
imp 9063 89
imp 9064 5911
all 9065
all 9066
all 9067
s 7602
* 9069 127
s 9070
= 3064 9071
imp 9072 89
all 9073
imp 9074 89
* 1 9071
+ 9076 318
= 142 9077
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
imp 9075 9082
imp 9083 89
* 9069 5
s 9085
= 1436 9086
imp 9087 89
all 9088
imp 9089 89
* 1 9086
+ 9091 320
= 17 9092
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
imp 9090 9097
imp 9098 89
imp 9099 89
imp 9084 9100
imp 9101 89
imp 9102 89
imp 9068 9103
imp 9104 89
imp 9105 89
imp 278 9106
imp 9107 89
imp 9108 89
imp 262 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
= 280 8441
imp 9124 89
all 9125
imp 9126 89
imp 9127 6082
all 9128
all 9129
all 9130
s 8452
* 9132 127
s 9133
= 3444 9134
imp 9135 89
all 9136
imp 9137 89
* 1 9134
+ 9139 914
= 142 9140
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 9138 9145
imp 9146 89
* 9132 5
s 9148
= 981 9149
imp 9150 89
all 9151
imp 9152 89
* 1 9149
+ 9154 308
= 17 9155
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
imp 9153 9160
imp 9161 89
imp 9162 89
imp 9147 9163
imp 9164 89
imp 9165 89
imp 9131 9166
imp 9167 89
imp 9168 89
imp 278 9169
imp 9170 89
imp 9171 89
imp 262 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
* 6694 5
+ 6768 9187
s 9188
+ 9189 1
= 9190 327
imp 9191 89
all 9192
imp 9193 89
+ 332 9188
= 292 9195
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
imp 9194 9200
imp 9201 89
imp 9202 6800
imp 9203 89
imp 317 9204
imp 301 9205
imp 1174 9206
all 9207
all 9208
all 9209
imp 9210 1465
imp 9211 89
imp 9212 89
imp 278 9213
imp 9214 89
imp 9215 89
imp 262 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
* 6586 6044
+ 9231 919
= 280 9232
imp 9233 89
all 9234
imp 9235 89
imp 9236 9206
all 9237
all 9238
all 9239
+ 8732 318
s 9241
* 9242 127
s 9243
= 964 9244
imp 9245 89
all 9246
imp 9247 89
* 1 9244
+ 9249 285
= 142 9250
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
imp 9248 9255
imp 9256 89
* 9242 5
s 9258
= 981 9259
imp 9260 89
all 9261
imp 9262 89
* 1 9259
+ 9264 308
= 17 9265
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
imp 9263 9270
imp 9271 89
imp 9272 89
imp 9257 9273
imp 9274 89
imp 9275 89
imp 9240 9276
imp 9277 89
imp 9278 89
imp 278 9279
imp 9280 89
imp 9281 89
imp 262 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
* 914 127
* 3899 308
* 9298 17
+ 9297 9299
= 5 9300
+ 6218 2243
= 1 9302
imp 9303 89
imp 9301 9304
imp 9305 89
imp 9296 9306
imp 9230 9307
all 9308
all 9309
all 9310
all 9311
all 9312
imp 9186 9313
= 280 8586
imp 9315 89
all 9316
imp 9317 89
imp 9318 6283
all 9319
all 9320
all 9321
s 8596
* 9323 127
s 9324
= 964 9325
imp 9326 89
all 9327
imp 9328 89
* 1 9325
+ 9330 285
= 142 9331
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
imp 9329 9336
imp 9337 89
* 9323 5
s 9339
= 981 9340
imp 9341 89
all 9342
imp 9343 89
* 1 9340
+ 9345 308
= 17 9346
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 9344 9351
imp 9352 89
imp 9353 89
imp 9338 9354
imp 9355 89
imp 9356 89
imp 9322 9357
imp 9358 89
imp 9359 89
imp 278 9360
imp 9361 89
imp 9362 89
imp 262 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
v n30
* 17 9378
* 6767 5
+ 9379 9380
s 9381
+ 9382 1
= 9383 327
imp 9384 89
all 9385
imp 9386 89
+ 332 9381
= 292 9388
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 9387 9393
imp 9394 89
* 5 9378
+ 17 9396
s 9397
+ 9398 1
= 9399 346
imp 9400 89
all 9401
imp 9402 89
+ 351 9397
= 308 9404
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
imp 9403 9409
imp 9410 89
imp 9411 89
imp 9395 9412
imp 9413 89
imp 317 9414
imp 301 9415
imp 1174 9416
all 9417
all 9418
all 9419
imp 9420 1465
imp 9421 89
imp 9422 89
imp 278 9423
imp 9424 89
imp 9425 89
imp 262 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
* 6694 6245
+ 9441 919
= 280 9442
imp 9443 89
all 9444
imp 9445 89
imp 9446 9416
all 9447
all 9448
all 9449
+ 8875 318
s 9451
* 9452 127
s 9453
= 964 9454
imp 9455 89
all 9456
imp 9457 89
* 1 9454
+ 9459 285
= 142 9460
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
imp 9458 9465
imp 9466 89
* 9452 5
s 9468
= 981 9469
imp 9470 89
all 9471
imp 9472 89
* 1 9469
+ 9474 308
= 17 9475
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
imp 9473 9480
imp 9481 89
imp 9482 89
imp 9467 9483
imp 9484 89
imp 9485 89
imp 9450 9486
imp 9487 89
imp 9488 89
imp 278 9489
imp 9490 89
imp 9491 89
imp 262 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
* 4046 308
* 9507 17
+ 2238 9508
= 5 9509
imp 9510 2246
imp 9511 89
imp 9506 9512
imp 9440 9513
all 9514
all 9515
all 9516
all 9517
all 9518
imp 9377 9519
all 9520
imp 918 6466
all 9522
all 9523
all 9524
imp 9525 1000
imp 9526 89
imp 9527 89
imp 278 9528
imp 9529 89
imp 9530 89
imp 262 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
imp 9542 89
all 9543
imp 9544 89
v n31
* 17 9546
* 9378 5
+ 9547 9548
s 9549
+ 9550 1
= 9551 327
imp 9552 89
all 9553
imp 9554 89
+ 332 9549
= 292 9556
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
imp 9555 9561
imp 9562 89
* 5 9546
+ 17 9564
s 9565
+ 9566 1
= 9567 346
imp 9568 89
all 9569
imp 9570 89
+ 351 9565
= 308 9572
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
imp 9571 9577
imp 9578 89
imp 9579 89
imp 9563 9580
imp 9581 89
imp 317 9582
imp 301 9583
imp 1174 9584
all 9585
all 9586
all 9587
imp 9588 1465
imp 9589 89
imp 9590 89
imp 278 9591
imp 9592 89
imp 9593 89
imp 262 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
imp 2177 9584
all 9609
all 9610
all 9611
imp 9612 2217
imp 9613 89
imp 9614 89
imp 278 9615
imp 9616 89
imp 9617 89
imp 262 9618
imp 9619 89
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
all 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
* 4148 308
* 9633 17
+ 2238 9634
= 5 9635
imp 9636 2246
imp 9637 89
imp 9632 9638
imp 9608 9639
all 9640
all 9641
all 9642
all 9643
all 9644
imp 9545 9645
all 9646
all 9647
+ 6587 922
s 9649
+ 9650 1
= 9651 327
imp 9652 89
all 9653
imp 9654 89
+ 332 9649
= 292 9656
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
imp 9655 9661
imp 9662 89
imp 9663 6620
imp 9664 89
imp 317 9665
imp 301 9666
imp 918 9667
all 9668
all 9669
all 9670
imp 9671 1000
imp 9672 89
imp 9673 89
imp 278 9674
imp 9675 89
imp 9676 89
imp 262 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
v n32
* 17 9692
+ 9693 2112
s 9694
+ 9695 1
= 9696 327
imp 9697 89
all 9698
imp 9699 89
+ 332 9694
= 292 9701
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
imp 9700 9706
imp 9707 89
* 5 9692
+ 17 9709
s 9710
+ 9711 1
= 9712 346
imp 9713 89
all 9714
imp 9715 89
+ 351 9710
= 308 9717
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
imp 9716 9722
imp 9723 89
imp 9724 89
imp 9708 9725
imp 9726 89
imp 317 9727
imp 301 9728
imp 1174 9729
all 9730
all 9731
all 9732
imp 9733 1465
imp 9734 89
imp 9735 89
imp 278 9736
imp 9737 89
imp 9738 89
imp 262 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 2177 9729
all 9754
all 9755
all 9756
imp 9757 2217
imp 9758 89
imp 9759 89
imp 278 9760
imp 9761 89
imp 9762 89
imp 262 9763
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
imp 9774 89
all 9775
imp 9776 89
imp 9777 2248
imp 9753 9778
all 9779
all 9780
all 9781
all 9782
all 9783
imp 9691 9784
all 9785
all 9786
all 9787
spec 2260 1504 3262
spec 9788 1175 9789
spec 9648 2267 9790
spec 9521 142 9791
spec 9314 127 9792
mp 9123 9793 3262
spec 9060 1177 9794
spec 8955 919 9795
spec 8811 921 9796
spec 8667 318 9797
spec 8521 320 9798
mp 8376 9799 3262
imp 6855 6082
all 9801
all 9802
all 9803
= 8451 6861
imp 9805 89
all 9806
imp 9807 89
+ 6866 1504
= 142 9809
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
imp 9808 9814
imp 9815 89
= 5916 2742
imp 9817 89
all 9818
imp 9819 89
+ 2747 1175
= 17 9821
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
imp 9820 9826
imp 9827 89
imp 9828 89
imp 9816 9829
imp 9830 89
imp 9831 89
imp 9804 9832
imp 9833 89
imp 9834 89
imp 278 9835
imp 9836 89
imp 9837 89
imp 262 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
+ 2267 1177
* 1175 3321
= 9854 1
* 914 1177
+ 9856 1177
* 1175 921
+ 9858 1175
= 1 9859
+ 1 1175
= 9859 9861
* 1175 1
* 1 1175
= 9863 9864
spec 66 1177 3262
spec 9865 914 9866
refl 9853
law 9868
subst 9862 2267 9856 9867 9869
subst 9860 9853 9857 9870 9869
+ 51 914
* 1177 9872
+ 51 921
* 1175 9874
= 9875 1
+ 1177 9856
+ 1175 1
= 9878 9861
spec 15 1177 3262
spec 9879 9856 9880
* 1177 51
+ 9882 2267
* 1175 51
+ 9884 9858
= 9885 1
+ 1177 2267
+ 1175 9858
= 9888 9878
refl 9887
law 9890
subst 9889 2267 9856 9867 9891
+ 1 9858
= 9885 9893
spec 53 1177 3262
refl 9883
law 9896
subst 9894 9882 1177 9895 9897
subst 9886 9887 9877 9892 9898
* 1175 263
+ 9884 9863
= 9900 9901
* 1504 8
* 1504 1
+ 3280 9904
= 9903 9905
all 9906
spec 74 1177 3262
spec 9907 51 9908
spec 9902 914 9909
subst 9876 9883 9877 9899 9910
subst 9876 9877 9857 9881 9911
= 9854 9863
= 3321 1
+ 1 921
= 5009 9915
spec 15 914 3262
spec 9916 51 9917
= 1 3893
= 3893 1
+ 914 0
s 9921
+ 921 0
s 9923
= 9924 208
add0 914
law 9926
refl 9922
law 9928
subst 9925 9921 914 9927 9929
addS 914 0
law 9931
subst 9920 9922 1021 9930 9932
refl 3715
law 9934
subst 9919 3715 1021 9933 9935
subst 9914 3715 9872 9918 9936
refl 7009
law 9938
subst 9913 1021 9872 9937 9939
subst 9855 9873 9857 9912 9940
subst 9855 9857 9853 9871 9941
subst 9852 7009 9853 9942 3262
mp 8311 9800 9943
mp 8239 3262 3262
intro 9945
intro 9946
mp 8245 9944 9947
intro 9948
dne 9949
refl 318
law 9951
subst 8238 318 8237 9950 9952
* 921 1175
* 127 9954
+ 9955 8227
= 1 8511
= 8511 1
+ 8227 9955
+ 8231 1
+ 1 8231
= 9960 9961
spec 15 8227 3262
spec 9962 9955 9963
= 8511 9960
= 8510 1
* 127 1175
* 9967 921
* 142 1504
* 9969 919
= 9970 1
* 127 9858
* 142 7611
= 9973 1800
* 1 1504
= 9904 9975
spec 66 1175 3262
spec 9976 921 9977
refl 9972
law 9979
subst 9974 9858 9954 9978 9980
* 9969 1
* 142 9904
= 9982 9983
* 1767 1
* 308 59
= 9985 9986
all 9987
spec 86 127 3262
spec 9988 1175 9989
spec 9984 921 9990
subst 9971 9972 9955 9981 9991
* 1 919
= 8510 9993
spec 9976 127 9977
refl 8236
law 9996
subst 9994 8235 9967 9995 9997
subst 9966 9968 9955 9992 9998
refl 8237
law 10000
subst 9965 8236 9955 9999 10001
subst 9958 9959 9956 9964 10002
subst 9957 8237 9956 10003 10001
= 8233 9960
= 8232 1
= 1 8510
* 8509 1
* 1504 1800
= 10008 10009
* 2112 1
* 2111 59
= 10011 10012
all 10013
spec 86 1175 3262
spec 10014 127 10015
spec 10010 921 10016
subst 10007 8236 8229 10017 9997
subst 10006 8236 9968 9998 10018
subst 10006 9968 9972 9991 10019
subst 10006 9972 9955 9981 10020
refl 8230
law 10022
subst 10005 8229 9955 10021 10023
subst 8234 9959 9956 9964 10024
subst 8234 9956 8237 10004 10025
subst 8234 8237 318 9953 10026
* 2111 8231
+ 10028 6204
* 2111 0
+ 10030 6206
= 10029 10031
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
all 10036
imp 10037 89
+ 8653 6204
* 142 1175
+ 10040 6206
= 10039 10041
imp 10042 89
all 10043
imp 10044 89
imp 10045 89
all 10046
imp 10047 89
+ 8797 6387
+ 8216 6389
= 10049 10050
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
* 2109 8653
+ 10058 6387
= 10059 7939
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
+ 8797 10058
+ 10067 6387
+ 8216 17
+ 10069 6389
= 10068 10070
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
imp 10066 10077
imp 10057 10078
* 320 2111
* 1504 1504
* 10081 5
+ 10080 10082
* 285 2111
* 10081 1
+ 10084 10085
= 10083 10086
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
+ 127 10082
+ 17 10085
= 10094 10095
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
+ 10080 127
+ 10103 10082
+ 10084 17
+ 10105 10085
= 10104 10106
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
imp 10102 10113
imp 10093 10114
all 10115
* 318 2109
* 2111 2111
* 10118 5
+ 10117 10119
* 10118 1
+ 142 10121
= 10120 10122
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
+ 127 10119
+ 17 10121
= 10130 10131
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
+ 10117 127
+ 10139 10119
+ 148 10121
= 10140 10141
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 10138 10148
imp 10129 10149
all 10150
all 10151
* 2109 2109
* 10153 5
+ 308 10154
* 10153 1
+ 142 10156
= 10155 10157
imp 10158 89
all 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
+ 127 10154
+ 17 10156
= 10165 10166
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
all 10171
imp 10172 89
+ 2954 10154
+ 148 10156
= 10174 10175
imp 10176 89
all 10177
imp 10178 89
imp 10179 89
all 10180
imp 10181 89
imp 10173 10182
imp 10164 10183
all 10184
all 10185
all 10186
spec 2969 3714 3262
spec 10187 8227 10188
spec 10152 920 10189
spec 10116 8229 10190
spec 10079 7947 10191
+ 292 6387
+ 308 6389
= 10193 10194
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
+ 3214 6387
+ 2999 6389
= 10202 10203
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
all 10208
imp 10209 89
imp 10201 10210
+ 320 10082
+ 127 10085
= 10212 10213
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
+ 5867 10082
+ 525 10085
= 10221 10222
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
imp 10220 10229
all 10230
+ 142 10119
+ 127 10121
= 10232 10233
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
+ 161 10119
+ 525 10121
= 10241 10242
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10240 10249
all 10250
all 10251
spec 2983 3714 3262
spec 10252 142 10253
spec 10231 17 10254
spec 10211 919 10255
* 919 17
* 10257 1177
+ 10258 6220
= 6217 10259
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
imp 6214 10267
= 3173 914
imp 5008 10269
= 5009 51
imp 10271 89
all 10272
imp 10273 89
imp 10274 1695
imp 10275 89
imp 10270 10276
imp 10277 89
= 3064 9149
imp 10279 89
all 10280
imp 10281 89
+ 9154 318
= 17 10283
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
imp 10282 10288
imp 10289 89
imp 10290 89
imp 9147 10291
imp 10292 89
imp 10293 89
imp 9131 10294
imp 10295 89
imp 10296 89
imp 278 10297
imp 10298 89
imp 10299 89
imp 262 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
= 263 919
imp 10315 89
all 10316
imp 10317 89
= 5606 921
imp 10318 10319
= 5043 51
imp 10321 89
all 10322
imp 10323 89
imp 10324 1675
imp 10325 89
imp 10320 10326
imp 10327 89
imp 2721 6358
all 10329
all 10330
imp 10331 2756
imp 10332 89
imp 10333 89
imp 2521 10334
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
+ 285 6399
* 1177 17
* 10344 1175
+ 10345 6402
= 10343 10346
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
imp 10201 10354
imp 10355 89
imp 10342 10356
imp 10328 10357
imp 8036 10358
imp 10314 10359
= 3586 9325
imp 10361 89
all 10362
imp 10363 89
+ 9330 921
= 142 10365
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
imp 10364 10370
imp 10371 89
= 3444 9340
imp 10373 89
all 10374
imp 10375 89
+ 9345 914
= 17 10377
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
imp 10376 10382
imp 10383 89
imp 10384 89
imp 10372 10385
imp 10386 89
imp 10387 89
imp 9322 10388
imp 10389 89
imp 10390 89
imp 278 10391
imp 10392 89
imp 10393 89
imp 262 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 8081 3973
imp 10409 89
imp 10410 89
imp 2521 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
= 263 1177
imp 10420 89
all 10421
imp 10422 89
= 3173 919
imp 10423 10424
+ 1177 1
= 10426 51
imp 10427 89
all 10428
imp 10429 89
imp 10430 1695
imp 10431 89
imp 10425 10432
imp 10433 89
+ 285 10085
= 10212 10435
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
* 10081 1504
* 10443 5
+ 292 10444
* 1175 17
* 10446 1504
* 10443 1
+ 10447 10448
= 10445 10449
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
imp 10442 10457
imp 10458 89
imp 6569 10459
imp 10434 10460
imp 10419 10461
imp 10408 10462
all 10463
= 280 8732
imp 10465 89
all 10466
imp 10467 89
imp 10468 6466
all 10469
all 10470
all 10471
s 8246
* 10473 127
s 10474
= 4664 10475
imp 10476 89
all 10477
imp 10478 89
* 1 10475
+ 10480 919
= 142 10481
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
imp 10479 10486
imp 10487 89
* 10473 5
s 10489
= 3586 10490
imp 10491 89
all 10492
imp 10493 89
* 1 10490
+ 10495 921
= 17 10496
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
imp 10494 10501
imp 10502 89
imp 10503 89
imp 10488 10504
imp 10505 89
imp 10506 89
imp 10472 10507
imp 10508 89
imp 10509 89
imp 278 10510
imp 10511 89
imp 10512 89
imp 262 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
imp 10518 89
all 10519
imp 10520 89
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
= 184 3021
imp 10528 89
all 10529
imp 10530 89
imp 10531 8160
all 10532
all 10533
imp 10534 4802
imp 10535 89
imp 10536 89
imp 2521 10537
imp 10538 89
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
= 263 1175
imp 10546 89
all 10547
imp 10548 89
= 3173 1177
imp 10549 10550
= 9878 51
imp 10552 89
all 10553
imp 10554 89
imp 10555 1695
imp 10556 89
imp 10551 10557
imp 10558 89
imp 841 8160
all 10560
all 10561
imp 10562 2580
imp 10563 89
imp 10564 89
imp 2521 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
+ 318 10119
= 10574 10122
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
all 10579
imp 10580 89
* 10118 2111
* 10582 5
+ 320 10583
* 1504 17
* 10585 2111
* 10582 1
+ 10586 10587
= 10584 10588
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
imp 10581 10596
imp 10597 89
imp 10573 10598
imp 10559 10599
imp 10545 10600
imp 10527 10601
all 10602
all 10603
= 280 8875
imp 10605 89
all 10606
imp 10607 89
imp 10608 6624
all 10609
all 10610
all 10611
s 8441
* 10613 127
s 10614
= 4713 10615
imp 10616 89
all 10617
imp 10618 89
* 1 10615
+ 10620 1177
= 142 10621
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
imp 10619 10626
imp 10627 89
* 10613 5
s 10629
= 1436 10630
imp 10631 89
all 10632
imp 10633 89
* 1 10630
+ 10635 320
= 17 10636
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
imp 10634 10641
imp 10642 89
imp 10643 89
imp 10628 10644
imp 10645 89
imp 10646 89
imp 10612 10647
imp 10648 89
imp 10649 89
imp 278 10650
imp 10651 89
imp 10652 89
imp 262 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
= 184 3721
imp 10668 89
all 10669
imp 10670 89
s 4064
+ 10672 1
= 10673 2530
imp 10674 89
all 10675
imp 10676 89
+ 2535 4064
= 142 10678
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
imp 10677 10683
imp 10684 89
imp 502 10685
imp 10671 10686
all 10687
all 10688
* 8106 5
s 10690
= 981 10691
imp 10692 89
all 10693
imp 10694 89
* 1 10691
+ 10696 308
= 17 10697
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
imp 10695 10702
imp 10703 89
imp 10704 89
imp 10689 10705
imp 10706 89
imp 10707 89
imp 2521 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
= 263 1504
imp 10717 89
all 10718
imp 10719 89
= 3173 1175
imp 10720 10721
+ 1504 1
= 10723 51
imp 10724 89
all 10725
imp 10726 89
imp 10727 1695
imp 10728 89
imp 10722 10729
imp 10730 89
imp 841 10686
all 10732
all 10733
imp 10734 2580
imp 10735 89
imp 10736 89
imp 2521 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
+ 914 10154
= 10746 10157
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
* 10153 2109
* 10754 5
+ 308 10755
* 2111 17
* 10757 2109
* 10754 1
+ 10758 10759
= 10756 10760
imp 10761 89
all 10762
imp 10763 89
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
imp 10753 10768
imp 10769 89
imp 10745 10770
imp 10731 10771
imp 10716 10772
imp 10667 10773
all 10774
all 10775
all 10776
= 280 8980
imp 10778 89
all 10779
imp 10780 89
imp 10781 6732
all 10782
all 10783
all 10784
s 8586
* 10786 127
s 10787
= 3064 10788
imp 10789 89
all 10790
imp 10791 89
* 1 10788
+ 10793 318
= 142 10794
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
imp 10792 10799
imp 10800 89
* 10786 5
s 10802
= 1436 10803
imp 10804 89
all 10805
imp 10806 89
* 1 10803
+ 10808 320
= 17 10809
imp 10810 89
all 10811
imp 10812 89
imp 10813 89
imp 10807 10814
imp 10815 89
imp 10816 89
imp 10801 10817
imp 10818 89
imp 10819 89
imp 10785 10820
imp 10821 89
imp 10822 89
imp 278 10823
imp 10824 89
imp 10825 89
imp 262 10826
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
all 10838
imp 10839 89
= 184 3899
imp 10841 89
all 10842
imp 10843 89
s 4165
+ 10845 1
= 10846 2530
imp 10847 89
all 10848
imp 10849 89
+ 2535 4165
= 142 10851
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
imp 10850 10856
imp 10857 89
imp 502 10858
imp 10844 10859
all 10860
all 10861
= 981 8339
imp 10863 89
all 10864
imp 10865 89
+ 8344 308
= 17 10867
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
imp 10866 10872
imp 10873 89
imp 10874 89
imp 10862 10875
imp 10876 89
imp 10877 89
imp 2521 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
= 263 2111
imp 10887 89
all 10888
imp 10889 89
= 3173 1504
imp 10890 10891
+ 2111 1
= 10893 51
imp 10894 89
all 10895
imp 10896 89
imp 10897 1695
imp 10898 89
imp 10892 10899
imp 10900 89
imp 841 10859
all 10902
all 10903
imp 10904 2580
imp 10905 89
imp 10906 89
imp 2521 10907
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
* 3021 3021
* 10916 5
+ 285 10917
* 10916 1
+ 142 10919
= 10918 10920
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
* 10916 3021
* 10928 5
+ 308 10929
* 2109 17
* 10931 3021
* 10928 1
+ 10932 10933
= 10930 10934
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
all 10939
imp 10940 89
imp 10941 89
imp 10927 10942
imp 10943 89
imp 10915 10944
imp 10901 10945
imp 10886 10946
imp 10840 10947
all 10948
all 10949
all 10950
all 10951
spec 10952 142 3262
spec 10777 127 10953
spec 10604 17 10954
spec 10464 5 10955
spec 10360 1 10956
mp 9123 10957 3262
mp 8005 10958 3262
mp 10278 10959 3262
mp 6203 10960 3262
mp 6214 3262 3262
intro 10962
intro 10963
mp 10268 10961 10964
intro 10965
dne 10966
mp 6214 10256 10967
mp 10048 10192 10968
+ 8231 6204
+ 0 6206
= 10970 10971
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
all 10976
imp 10977 89
+ 8653 6387
+ 0 6389
= 10979 10980
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
all 10985
imp 10986 89
* 17 8653
+ 10988 6387
* 17 0
+ 10990 6389
= 10989 10991
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
all 10996
imp 10997 89
imp 10987 10998
+ 8797 10082
= 11000 10213
imp 11001 89
all 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
* 17 8797
+ 11008 10082
+ 2034 10085
= 11009 11010
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
imp 11007 11017
all 11018
+ 2029 10119
+ 2034 10121
= 11020 11021
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
imp 10240 11028
all 11029
all 11030
spec 2997 3714 3262
spec 11031 8228 11032
spec 11019 0 11033
spec 10999 1175 11034
* 10258 1177
+ 11036 6204
= 11037 10971
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
+ 11036 6206
= 10970 11045
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
* 1177 127
* 11053 1175
* 11054 1175
+ 11055 6389
= 10979 11056
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
+ 11055 6387
= 11064 7939
imp 11065 89
all 11066
imp 11067 89
imp 11068 89
all 11069
imp 11070 89
= 10979 7939
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
imp 11071 11078
imp 11063 11079
= 11000 10095
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
imp 10102 11087
imp 11007 11088
all 11089
* 3871 921
* 11091 921
= 10232 10131
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
imp 10138 11099
imp 10240 11100
all 11101
all 11102
spec 1797 3714 3262
spec 11103 8228 11104
spec 11090 11092 11105
spec 11080 0 11106
+ 308 6204
+ 10258 6206
= 11108 11109
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
+ 11054 6389
= 6388 11117
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
+ 2242 6387
* 11054 17
+ 11126 6389
= 11125 11127
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
all 11132
imp 11133 89
imp 11124 11134
+ 292 10082
= 11136 10213
imp 11137 89
all 11138
imp 11139 89
imp 11140 89
all 11141
imp 11142 89
+ 3214 10082
= 11144 10222
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
imp 11143 11151
all 11152
spec 10252 127 10253
spec 11153 11091 11154
spec 11135 921 11155
= 6007 6016
imp 11157 89
all 11158
imp 11159 89
= 6206 6215
imp 11161 89
all 11162
imp 11163 89
+ 17 6402
= 10343 11165
imp 11166 89
all 11167
imp 11168 89
imp 11169 89
all 11170
imp 11171 89
= 6388 7939
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11172 11179
imp 11164 11180
= 6389 6398
imp 11182 89
all 11183
imp 11184 89
+ 127 10444
+ 17 10448
= 11186 11187
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
all 11192
imp 11193 89
imp 11194 10102
imp 11185 11195
all 11196
= 10085 127
imp 11198 89
all 11199
imp 11200 89
imp 1808 10138
imp 11201 11202
all 11203
all 11204
spec 1830 3714 3262
spec 11205 5864 11206
spec 11197 127 11207
spec 11181 11091 11208
= 5864 5864
spec 11158 921 3262
refl 5864
law 11212
mp 11210 11211 11213
intro 11214
mp 11160 11209 11215
mp 10266 3262 3262
intro 11217
intro 11218
mp 10268 10961 11219
intro 11220
dne 11221
mp 10266 11216 11222
mp 11116 11156 11223
mp 11052 11107 11224
* 922 919
* 11226 919
= 6007 11227
imp 11228 89
all 11229
imp 11230 89
= 6206 5
imp 11232 89
all 11233
imp 11234 89
= 8215 10980
imp 11236 89
all 11237
imp 11238 89
imp 11239 89
all 11240
imp 11241 89
imp 11235 11242
spec 1833 3714 3262
spec 11243 11092 11244
* 3714 3871
= 11246 11092
spec 11229 3871 3262
* 3892 922
= 11249 1
* 914 3714
* 1 11251
= 1 11227
= 11227 1
* 914 921
* 1 11255
* 11256 921
* 921 919
* 5 11258
* 11259 919
= 11260 1
* 11255 921
* 1 11262
* 11258 919
* 5 11264
= 11265 59
* 11258 1
* 919 1
* 921 11268
= 11267 11269
* 919 5
* 11271 1
* 919 59
= 11272 11273
all 11274
spec 86 914 3262
spec 11275 921 11276
spec 11270 921 11277
refl 11263
law 11279
subst 11266 11262 11251 11278 11280
* 11259 1
* 5 11267
= 11282 11283
spec 85 11255 5105
spec 11284 921 11285
subst 11261 11263 11252 11281 11286
= 11227 9993
= 11226 1
* 4456 921
* 1316 1
* 5 4021
= 11291 11292
spec 85 914 5105
spec 11293 921 11294
= 11226 9993
* 1 921
= 4021 11297
spec 66 914 3262
spec 11298 1 11299
refl 11091
law 11301
subst 11296 3871 4456 11300 11302
subst 11289 11290 11256 11295 11303
refl 11092
law 11305
subst 11288 11091 11256 11304 11306
subst 11254 11257 11252 11287 11307
subst 11253 11092 11252 11308 11306
* 3714 4456
* 3892 1316
= 11311 1
* 921 11256
* 919 11259
= 11314 1
* 921 11255
* 1 11316
* 919 11258
* 5 11318
= 11319 59
= 11318 1
* 921 914
* 11322 921
* 919 921
* 11324 919
= 11325 9993
= 11268 9993
spec 66 921 3262
spec 11327 914 11328
refl 11323
law 11330
subst 11326 11322 11255 11329 11331
= 1 11325
* 11324 1
* 919 4021
= 11334 11335
* 1178 1
* 1177 59
= 11337 11338
all 11339
spec 86 921 3262
spec 11340 914 11341
spec 11336 921 11342
subst 11333 11323 11316 11343 11331
subst 11321 11323 11262 11332 11344
subst 11321 11262 11251 11278 11345
refl 11317
law 11347
subst 11320 11316 11251 11346 11348
* 11297 11255
* 938 1
* 5 11268
= 11351 11352
spec 85 921 5105
spec 11353 11255 11354
* 4021 11255
* 11271 11258
* 1 11258
= 11357 11358
spec 11327 1 11328
refl 11356
law 11361
subst 11359 4021 11297 11360 11362
= 1 11357
spec 11340 1 11341
spec 11274 11255 11365
subst 11364 11356 11313 11366 11362
subst 11315 11356 11350 11363 11367
subst 11315 11350 11317 11355 11368
subst 11315 11317 11252 11349 11369
* 921 4456
* 921 11371
* 919 1316
* 919 11373
= 11374 11268
= 11373 1
* 1 11322
* 5 11324
= 11378 59
refl 11377
law 11380
subst 11379 11322 11255 11329 11381
* 11297 914
spec 11353 914 11354
* 4021 914
* 11271 921
= 11386 11297
refl 11385
law 11388
subst 11387 4021 11297 11360 11389
= 1 11386
spec 11274 914 11365
subst 11391 11385 11371 11392 11389
subst 11376 11385 11383 11390 11393
subst 11376 11383 11377 11384 11394
subst 11376 11377 11256 11382 11395
refl 11372
law 11397
subst 11375 11371 11256 11396 11398
* 919 11268
= 6007 11400
spec 11340 921 11341
spec 11401 4456 11402
subst 11312 11372 11313 11399 11403
subst 11312 11313 11252 11370 11404
= 11249 6007
refl 11246
law 11407
subst 11406 3871 4456 11300 11408
subst 11250 11310 11252 11405 11409
subst 11250 11252 11092 11309 11410
mp 11247 11248 11411
intro 11412
mp 11231 11245 11413
mp 11044 11225 11414
mp 10978 11035 11415
mp 10038 10969 11416
subst 8226 8230 318 10027 11417
subst 7946 7948 292 8214 11418
mp 7923 3262 11419
+ 921 6399
= 11421 11165
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
* 6218 921
+ 1299 11429
* 4021 919
+ 9993 11431
= 11432 7896
= 1 285
= 1436 3604
imp 11435 89
all 11436
imp 11437 89
+ 3609 320
= 17 11439
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
imp 11438 11444
imp 11445 89
imp 11446 89
imp 7994 11447
imp 11448 89
imp 11449 89
imp 2521 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
= 3064 3781
imp 11459 89
all 11460
imp 11461 89
+ 3786 318
= 17 11463
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
imp 11462 11468
imp 11469 89
imp 11470 89
imp 8012 11471
imp 11472 89
imp 11473 89
imp 2521 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
= 280 3781
imp 11483 89
all 11484
imp 11485 89
+ 3786 127
= 17 11487
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
imp 11486 11492
imp 11493 89
imp 11494 89
imp 8012 11495
imp 11496 89
imp 11497 89
imp 2521 11498
imp 11499 89
imp 11500 89
all 11501
imp 11502 89
imp 11503 89
all 11504
imp 11505 89
= 285 1
imp 11506 11507
imp 11482 11508
= 280 3959
imp 11510 89
all 11511
imp 11512 89
+ 3964 127
= 17 11514
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
imp 11513 11519
imp 11520 89
imp 11521 89
imp 8081 11522
imp 11523 89
imp 11524 89
imp 2521 11525
imp 11526 89
imp 11527 89
all 11528
imp 11529 89
imp 11530 89
all 11531
imp 11532 89
imp 11533 119
imp 8105 11534
all 11535
imp 8163 2756
imp 11537 89
imp 11538 89
imp 2521 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
imp 11547 119
imp 8174 11548
all 11549
all 11550
spec 2860 919 3262
spec 11551 914 11552
spec 11536 308 11553
spec 11509 17 11554
imp 684 6358
all 11556
all 11557
* 279 5
s 11559
= 3064 11560
imp 11561 89
all 11562
imp 11563 89
* 1 11560
+ 11565 318
= 17 11566
imp 11567 89
all 11568
imp 11569 89
imp 11570 89
imp 11564 11571
imp 11572 89
imp 11573 89
imp 11558 11574
imp 11575 89
imp 11576 89
imp 2521 11577
imp 11578 89
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
+ 51 285
= 11586 9872
+ 1 292
= 11588 9915
= 292 921
imp 11589 11590
+ 1 320
= 11592 13
= 320 5
imp 11593 11594
all 11595
spec 46 285 3262
spec 11596 914 11597
spec 11591 51 11598
+ 51 292
= 11600 1
= 263 3321
imp 11602 89
all 11603
imp 11604 89
= 11586 1021
imp 11605 11606
= 3586 51
imp 11608 89
all 11609
imp 11610 89
imp 11611 4961
imp 11612 89
imp 11607 11613
mp 11607 3262 3262
intro 11615
intro 11616
mp 11614 3262 11617
intro 11618
dne 11619
spec 398 914 3262
mp 11605 11620 11621
subst 11601 1021 9872 9937 11622
mp 11587 11599 11623
subst 11585 285 914 11624 3262
mp 11458 11555 11625
mp 8005 11626 3262
refl 308
law 11628
subst 11434 308 17 11627 11629
subst 1676 17 308 11630 7295
* 285 919
* 921 285
* 11633 919
+ 11632 11634
= 11635 1
* 308 11255
* 308 921
+ 11637 11638
= 1 7896
= 7896 1
* 308 914
+ 308 11642
* 11643 921
* 285 921
+ 285 11645
* 11646 919
= 11647 1
+ 11638 11637
+ 11632 1
+ 1 11632
= 11650 11651
spec 15 11638 3262
spec 11652 11637 11653
* 11642 921
+ 11638 11655
* 11645 919
+ 11632 11657
= 11658 11650
* 11645 1
* 285 4021
= 11660 11661
all 5120
spec 86 308 3262
spec 11663 914 11664
spec 11662 921 11665
refl 11656
law 11667
subst 11659 11655 11637 11666 11668
* 11646 1
+ 2488 11660
= 11670 11671
+ 292 5
* 11673 1
+ 3415 59
= 11674 11675
all 11676
spec 80 308 3262
spec 11677 11642 11678
spec 11672 921 11679
subst 11648 11656 11649 11669 11680
subst 11648 11649 11639 11654 11681
= 7896 9993
= 7895 1
* 9872 308
* 9874 285
= 11686 1
* 51 308
* 914 308
+ 11688 11689
* 51 285
+ 11691 11633
= 11692 1
+ 308 11689
+ 285 11633
= 11695 3176
spec 11298 308 11299
refl 11694
law 11698
subst 11696 11689 11642 11697 11699
+ 1 11633
= 11692 11701
spec 56 308 3262
refl 11690
law 11704
subst 11702 11688 308 11703 11705
subst 11693 11694 11643 11700 11706
* 9874 1
+ 55 4021
= 11708 11709
* 3173 1
+ 55 59
= 11711 11712
all 11713
spec 80 51 3262
spec 11714 914 11715
spec 11710 308 11716
subst 11687 11690 11643 11707 11717
= 7895 1278
refl 7842
law 11720
subst 11719 1021 9872 9937 11721
subst 11684 11685 11643 11718 11722
refl 7843
law 11724
subst 11683 7842 11643 11723 11725
subst 11641 11644 11639 11682 11726
subst 11640 7843 11639 11727 11725
= 11635 11650
* 11689 921
= 11634 1
= 11634 9993
refl 11730
law 11733
subst 11732 11689 11642 11697 11734
subst 11731 11655 11637 11666 11735
+ 11638 11730
refl 11737
law 11738
subst 11729 11730 11637 11736 11739
subst 11636 11649 11639 11654 11740
subst 11636 11639 7843 11728 11741
subst 11433 308 17 11631 11742
+ 17 6399
* 1177 308
* 11745 1175
+ 8659 11746
+ 11747 6402
= 11744 11748
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
all 11753
imp 11754 89
= 1 318
mp 8243 3262 3262
intro 11757
intro 11758
mp 8245 9944 11759
intro 11760
dne 11761
refl 320
law 11763
subst 11756 320 8242 11762 11764
+ 8659 6216
* 919 142
* 11767 1177
+ 11768 6220
= 11766 11769
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
+ 8658 6216
+ 8514 6220
= 11777 11778
imp 11779 89
all 11780
imp 11781 89
imp 11782 89
all 11783
imp 11784 89
* 292 1175
+ 11786 6399
+ 8659 6402
= 11787 11788
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
+ 8802 6399
= 11796 11165
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
all 11801
imp 11802 89
+ 11786 8802
+ 11804 6399
+ 8659 17
+ 11806 6402
= 11805 11807
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
all 11812
imp 11813 89
imp 11803 11814
imp 11795 11815
* 320 1504
+ 11817 10444
+ 8802 10448
= 11818 11819
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
all 11824
imp 11825 89
+ 11817 127
+ 11827 10444
+ 8802 17
+ 11829 10448
= 11828 11830
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
imp 11194 11837
imp 11826 11838
all 11839
* 318 2111
+ 11841 10583
+ 142 10587
= 11842 11843
imp 11844 89
all 11845
imp 11846 89
imp 11847 89
all 11848
imp 11849 89
+ 127 10583
+ 17 10587
= 11851 11852
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
+ 11841 127
+ 11860 10583
+ 148 10587
= 11861 11862
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
all 11867
imp 11868 89
imp 11859 11869
imp 11850 11870
all 11871
all 11872
+ 142 10759
= 10756 11874
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
all 11879
imp 11880 89
+ 127 10755
+ 17 10759
= 11882 11883
imp 11884 89
all 11885
imp 11886 89
imp 11887 89
all 11888
imp 11889 89
+ 2954 10755
+ 148 10759
= 11891 11892
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
all 11897
imp 11898 89
imp 11890 11899
imp 11881 11900
all 11901
all 11902
all 11903
spec 2969 5864 3262
spec 11904 8240 11905
spec 11873 1299 11906
spec 11840 8241 11907
spec 11816 11429 11908
* 4146 17
* 11910 5
+ 3214 11911
* 11910 1
+ 2999 11913
= 11912 11914
imp 11915 89
all 11916
imp 11917 89
imp 11918 89
all 11919
imp 11920 89
imp 10201 11921
* 10081 17
* 11923 5
+ 5867 11924
* 11923 1
+ 525 11926
= 11925 11927
imp 11928 89
all 11929
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
imp 10220 11934
all 11935
* 10118 17
* 11937 5
+ 161 11938
* 11937 1
+ 525 11940
= 11939 11941
imp 11942 89
all 11943
imp 11944 89
imp 11945 89
all 11946
imp 11947 89
imp 10240 11948
all 11949
all 11950
spec 3014 3714 3262
spec 11951 142 11952
spec 11936 17 11953
spec 11922 921 11954
mp 6214 11955 10967
mp 11785 11909 11956
* 11091 919
* 11226 1177
= 11959 1
* 3871 919
* 11961 921
* 921 127
* 11963 919
= 9993 11964
* 922 1177
= 1 11966
= 914 0
imp 11968 89
= 11961 6218
= 11966 1
* 914 9993
= 4021 11963
= 1 4407
* 127 1504
s 11975
+ 11976 1
= 11977 3604
imp 11978 89
all 11979
imp 11980 89
+ 3609 11975
= 17 11982
imp 11983 89
all 11984
imp 11985 89
imp 11986 89
imp 11981 11987
imp 11988 89
imp 11989 89
imp 7994 11990
imp 11991 89
imp 11992 89
imp 2521 11993
imp 11994 89
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
* 142 2111
s 12002
+ 12003 1
= 12004 3781
imp 12005 89
all 12006
imp 12007 89
+ 3786 12002
= 17 12009
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
imp 12008 12014
imp 12015 89
imp 12016 89
imp 8012 12017
imp 12018 89
imp 12019 89
imp 2521 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
= 4407 1
imp 11506 12029
imp 12028 12030
spec 11536 9993 11553
spec 12031 17 12032
= 12004 11560
imp 12034 89
all 12035
imp 12036 89
+ 11565 12002
= 17 12038
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
imp 12037 12043
imp 12044 89
imp 12045 89
imp 11558 12046
imp 12047 89
imp 12048 89
imp 2521 12049
imp 12050 89
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
= 183 1
mp 10270 3262 3262
intro 12059
intro 12060
mp 10277 3262 12061
intro 12062
dne 12063
= 0 914
imp 12065 89
= 2 921
imp 12067 89
all 12068
imp 12069 89
spec 5029 914 5030
spec 112 914 3262
mp 12070 12071 12072
subst 206 0 914 3262 5036
mp 11968 3262 12074
intro 12075
mp 12066 12073 12076
mp 5008 12064 12077
+ 5 51
= 25 42
spec 15 5 3262
spec 12080 51 12081
= 1 2370
= 2370 1
+ 5 0
s 12085
+ 17 0
s 12087
= 12088 208
add0 5
law 12090
refl 12086
law 12092
subst 12089 12085 5 12091 12093
addS 5 0
law 12095
subst 12084 12086 6 12094 12096
refl 12079
law 12098
subst 12083 12079 6 12097 12099
subst 12058 12079 3173 12082 12100
subst 12058 3173 914 12078 12101
imp 2865 6358
all 12103
all 12104
* 127 2111
s 12106
+ 12107 1
= 12108 2871
imp 12109 89
all 12110
imp 12111 89
+ 2876 12106
= 17 12113
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
imp 12112 12118
imp 12119 89
imp 12120 89
imp 12105 12121
imp 12122 89
imp 12123 89
imp 2521 12124
imp 12125 89
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
all 12130
imp 12131 89
imp 10342 12132
imp 2595 6541
all 12134
all 12135
* 127 2109
s 12137
+ 12138 1
= 12139 2604
imp 12140 89
all 12141
imp 12142 89
+ 2609 12137
= 17 12144
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
imp 12143 12149
imp 12150 89
imp 12151 89
imp 12136 12152
imp 12153 89
imp 12154 89
imp 2521 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 6569 12163
all 12164
spec 2632 919 3262
spec 12165 5 12166
spec 12133 1 12167
mp 6203 12168 3262
subst 12057 6 914 12102 12169
mp 12001 12033 12170
mp 8005 12171 3262
refl 9993
law 12173
subst 11974 9993 17 12172 12174
refl 6218
law 12176
subst 11973 17 9993 12175 12177
* 914 919
* 1 12179
* 921 4407
= 1 12181
= 12181 1
* 4456 919
spec 11293 919 11294
* 1 1177
= 11966 12186
refl 11961
law 12188
subst 12187 3871 4456 11300 12189
* 922 1
* 921 59
= 12191 12192
spec 11275 1 11276
spec 12193 919 12194
subst 11967 11961 11972 12195 12189
subst 12183 11961 12184 12190 12196
subst 12183 12184 12180 12185 12197
refl 11972
law 12199
subst 12182 11972 12180 12198 12200
subst 11971 12184 12180 12185 12190
subst 11971 12180 11972 12201 12202
subst 11971 11972 6218 12178 12203
mp 11970 3262 12204
intro 12205
* 64 1177
= 12207 2375
= 1 921
refl 914
law 12210
subst 12209 914 0 3262 12211
* 7558 1177
= 12213 1
* 0 127
= 1 12215
spec 49 17 3262
refl 7243
law 12218
subst 12216 7243 0 12217 12219
* 0 919
spec 49 919 3262
= 12213 12186
* 48 919
refl 12224
law 12225
subst 12223 48 0 7565 12226
subst 12214 12221 0 12222 12227
subst 12214 0 7243 12220 12228
subst 12208 0 914 12212 12229
mp 11970 3262 12230
intro 12231
mp 11969 12206 12232
intro 12233
dne 12234
subst 11967 11961 6218 12235 12189
refl 11429
law 12237
subst 11965 6218 11961 12236 12238
* 914 11258
* 1 12240
* 11966 919
= 1 12242
= 12242 1
* 12180 921
* 921 1177
* 5 12246
* 12247 919
= 12248 1
* 12179 921
* 1 12250
* 12246 919
* 5 12252
= 12253 59
= 12252 1
* 914 11324
* 1177 919
* 921 12257
= 12258 4021
* 1177 1
= 12260 12186
spec 66 919 3262
spec 12261 921 12262
refl 12256
law 12264
subst 12259 11324 11258 12263 12265
* 12246 1
* 921 12260
= 12267 12268
spec 11275 919 11276
spec 12269 921 12270
subst 12255 12256 12240 12266 12271
refl 12251
law 12273
subst 12254 12250 12240 12272 12274
* 12247 1
* 5 12267
= 12276 12277
spec 85 12179 5105
spec 12278 921 12279
subst 12249 12251 12241 12275 12280
= 12242 9993
refl 11962
law 12283
subst 12282 11961 12180 12202 12284
subst 12244 12245 12241 12281 12285
subst 12243 11962 12241 12286 12284
* 11256 919
* 11259 1177
= 12289 1
* 11255 919
* 1 12291
* 11258 1177
* 5 12293
= 12294 59
spec 11270 919 11277
refl 12292
law 12297
subst 12295 12291 12240 12296 12298
spec 11284 919 11285
subst 12290 12292 12241 12299 12300
= 11959 12186
refl 11958
law 12303
subst 12302 11091 11256 11304 12304
subst 11960 12288 12241 12301 12305
subst 11960 12241 11962 12287 12306
subst 11960 11962 11429 12239 12307
* 11054 1504
+ 12309 6402
= 11744 12310
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
all 12315
imp 12316 89
refl 8241
law 12318
+ 11054 6402
= 10343 12320
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
+ 2242 6399
+ 11126 6402
= 12328 12329
imp 12330 89
all 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
imp 12327 12336
+ 127 10448
= 10445 12338
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
all 12343
imp 12344 89
+ 3214 10444
+ 525 10448
= 12346 12347
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
imp 12345 12354
all 12355
+ 142 10583
+ 127 10587
= 12357 12358
imp 12359 89
all 12360
imp 12361 89
imp 12362 89
all 12363
imp 12364 89
+ 161 10583
+ 525 10587
= 12366 12367
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
all 12372
imp 12373 89
imp 12365 12374
all 12375
all 12376
spec 2983 5864 3262
spec 12377 127 12378
spec 12356 11091 12379
spec 12337 919 12380
mp 10266 12381 11222
subst 12317 8241 8241 12319 12382
subst 11803 11958 11429 12308 12383
mp 11776 11957 12384
subst 11755 8242 320 11765 12385
subst 11428 11430 7843 11743 12386
mp 7934 11420 12387
intro 12388
mp 7937 3262 12389
intro 12390
gen 12391
mp 7909 7914 12392
intro 12393
dne 12394
mp 7907 3262 12395
intro 12396
gen 12397
mp 7865 7884 12398
intro 12399
dne 12400
mp 7854 3262 12401
intro 12402
gen 12403
mp 7826 7831 12404
intro 12405
dne 12406
mp 7797 3262 12407
intro 12408
gen 12409
mp 7668 3262 12410
intro 12411
dne 12412
mp 7775 3262 12413
intro 12414
gen 12415
mp 7671 7754 12416
intro 12417
dne 12418
intro 12419
intro 12420
intro 12421
intro 12422
gen 12423
gen 12424
gen 12425
gen 12426
gen 12427
intro 12428
gen 12429
mp 7137 7601 12430
intro 12431
gen 12432
gen 12433
gen 12434
gen 12435
gen 12436
mp 3243 6999 12437
intro 12438
* 2238 5
+ 2243 12440
* 2238 1
+ 1894 12442
= 12441 12443
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
all 12448
imp 12449 89
* 285 142
* 5091 5
+ 12451 12452
* 308 142
* 5091 1
+ 12454 12455
= 12453 12456
imp 12457 89
all 12458
imp 12459 89
imp 12460 89
all 12461
imp 12462 89
* 2238 17
+ 2243 12464
= 12465 12443
imp 12466 89
all 12467
imp 12468 89
spec 12461 5 3262
spec 12467 1 3262
= 12465 1
* 1768 17
+ 308 2242
* 12474 127
= 12475 1
* 1769 17
+ 142 2935
* 12478 127
= 12479 1
* 1 1412
+ 12481 2034
+ 1894 12440
= 1 12483
= 12483 1
+ 2034 12481
* 127 142
+ 12487 1
+ 1 12487
= 12488 12489
spec 15 2034 3262
spec 12490 12481 12491
+ 2034 3002
+ 12487 12440
= 12494 12488
= 12440 1
* 1412 1
* 5082 5
= 12498 1
* 1 308
* 17 12500
* 127 1274
= 12502 1
* 1 17
* 12504 308
* 2372 1
* 5 416
= 12506 12507
spec 85 17 5105
spec 12508 308 12509
* 70 308
* 163 285
= 12512 1278
= 416 2375
spec 66 17 3262
spec 12514 1 12515
refl 12511
law 12517
subst 12513 70 12504 12516 12518
= 1 12512
* 163 1
* 127 59
= 12521 12522
* 1413 1
* 142 59
= 12524 12525
all 12526
spec 86 17 3262
spec 12527 1 12528
spec 12523 308 12529
subst 12520 12511 12501 12530 12518
subst 12503 12511 12505 12519 12531
subst 12503 12505 12481 12510 12532
* 17 1275
* 127 2935
= 12535 416
= 2488 1278
spec 66 308 3262
spec 12537 1 12538
refl 12534
law 12540
subst 12536 1275 12500 12539 12541
* 5082 1
* 127 2488
= 12543 12544
spec 12527 308 12528
spec 12545 1 12546
subst 12499 12534 12501 12542 12547
subst 12499 12501 12481 12533 12548
= 12440 64
spec 12537 17 12538
refl 3002
law 12552
subst 12550 2999 1412 12551 12553
subst 12496 12497 12481 12549 12554
refl 12493
law 12556
subst 12495 3002 12481 12555 12557
+ 1 12440
= 12483 12559
spec 5133 17 5134
refl 3003
law 12562
subst 12560 525 2034 12561 12563
subst 12485 12493 12486 12558 12564
subst 12485 12486 12482 12492 12565
subst 12484 3003 12482 12566 12563
+ 12500 127
* 12568 17
+ 1274 142
* 12570 127
= 12571 1
* 12500 17
+ 12573 525
* 1274 127
+ 12575 1894
= 12576 1
+ 12481 525
* 5 5082
+ 12579 1894
+ 12579 1
= 12580 12581
refl 12578
law 12583
subst 12582 525 2034 12561 12584
+ 1 1894
= 12576 12586
= 12575 1
* 1 2999
* 5 2238
= 12590 59
refl 12589
law 12592
subst 12591 2999 1412 12551 12593
* 1274 1
* 5 2488
= 12595 12596
spec 85 308 5105
spec 12597 17 12598
subst 12588 12589 12481 12594 12599
refl 12574
law 12601
subst 12587 12573 12481 12600 12602
subst 12577 12578 12482 12585 12603
* 12570 1
+ 12595 1800
= 12605 12606
* 17 292
+ 12608 5
* 12609 1
* 12608 1
+ 12611 59
= 12610 12612
all 12613
spec 80 12500 3262
spec 12614 127 12615
spec 12607 17 12616
subst 12572 12574 12482 12604 12617
= 12479 2375
= 12478 1
+ 127 12500
+ 1 142
= 143 12622
spec 15 127 3262
spec 12623 12500 12624
= 12478 143
refl 1769
law 12627
subst 12626 1275 12500 12539 12628
subst 12620 12621 12568 12625 12629
refl 12477
law 12631
subst 12619 1769 12568 12630 12632
subst 12480 12569 12482 12618 12633
subst 12480 12482 3003 12567 12634
= 12475 2375
refl 12473
law 12637
subst 12636 1768 1769 3262 12638
subst 12476 12477 3003 12635 12639
* 5 1412
+ 12641 2029
= 1 12475
+ 1419 142
* 12644 17
* 17 285
+ 12646 308
* 12647 127
= 12648 1
* 1419 17
+ 12650 161
* 12646 127
+ 12652 2243
= 12653 1
+ 12641 161
* 17 5082
+ 12656 2243
+ 12656 1
= 12657 12658
= 1275 12500
spec 66 142 3262
spec 12660 17 12661
refl 12655
law 12663
subst 12659 161 2029 12662 12664
+ 1 2243
= 12653 12666
= 12652 1
* 5 2999
* 17 2238
= 12670 70
refl 12669
law 12672
subst 12671 2999 1412 12551 12673
* 12646 1
* 17 2488
= 12675 12676
all 12523
spec 86 5 3262
spec 12678 308 12679
spec 12677 17 12680
subst 12668 12669 12641 12674 12681
refl 12651
law 12683
subst 12667 12650 12641 12682 12684
subst 12654 12655 12642 12665 12685
* 12647 1
+ 12675 1275
= 12687 12688
* 127 292
+ 12690 5
* 12691 1
* 12690 1
+ 12693 59
= 12692 12694
all 12695
spec 80 1419 3262
spec 12696 142 12697
spec 12689 17 12698
subst 12649 12651 12642 12686 12699
= 12474 1
+ 142 1419
+ 1 308
= 5609 12703
spec 15 142 3262
spec 12704 1419 12705
= 12474 5609
spec 12537 5 12538
refl 1768
law 12709
subst 12707 1767 1419 12708 12710
subst 12701 12702 12644 12706 12711
subst 12636 1768 12644 12712 12638
subst 12476 12645 12642 12700 12713
subst 12643 12473 12642 12714 12638
+ 2029 12641
+ 2599 1
+ 1 2599
= 12717 12718
spec 15 2029 3262
spec 12719 12641 12720
+ 2029 3000
+ 2599 12464
= 12723 12717
= 12464 1
* 1412 5
* 5082 17
= 12727 1
* 17 1419
* 127 12646
= 12730 1
* 5 17
* 12732 308
* 2034 1
* 17 416
= 12734 12735
spec 12678 17 12679
spec 12736 308 12737
* 69 308
* 525 285
= 12740 1278
spec 12514 5 12515
refl 12739
law 12743
subst 12741 69 12732 12742 12744
= 1 12740
* 127 70
= 1989 12747
spec 12527 5 12528
spec 12748 308 12749
subst 12746 12739 12729 12750 12744
subst 12731 12739 12733 12745 12751
subst 12731 12733 12641 12738 12752
* 17 1767
* 127 2242
= 12755 416
refl 12754
law 12757
subst 12756 1767 1419 12708 12758
spec 12545 5 12546
subst 12728 12754 12729 12759 12760
subst 12728 12729 12641 12753 12761
= 12464 12504
refl 3000
law 12764
subst 12763 2999 1412 12551 12765
subst 12725 12726 12641 12762 12766
refl 12722
law 12768
subst 12724 3000 12641 12767 12769
+ 1 12464
= 12465 12771
refl 3001
law 12773
subst 12772 161 2029 12662 12774
subst 12472 12722 12716 12770 12775
subst 12472 12716 12642 12721 12776
subst 12472 12642 12473 12715 12777
subst 12472 12473 3003 12640 12778
mp 3004 12471 12779
intro 12780
mp 12469 12470 12781
intro 12782
mp 12463 3262 12783
intro 12784
gen 12785
mp 1772 3262 12786
intro 12787
dne 12788
mp 12450 3262 12789
intro 12790
gen 12791
mp 1775 3262 12792
intro 12793
dne 12794
intro 12795
gen 12796
gen 12797
gen 12798
gen 12799
mp 3015 12439 12800
intro 12801
+ 2599 2935
+ 12487 2488
= 12803 12804
imp 12805 89
all 12806
imp 12807 89
imp 12808 89
all 12809
imp 12810 89
* 142 285
+ 12812 5109
* 142 308
+ 12814 3415
= 12813 12815
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
all 12820
imp 12821 89
* 285 525
+ 2599 12823
= 12824 12804
imp 12825 89
all 12826
imp 12827 89
spec 12820 69 3262
* 308 69
+ 2029 12830
* 308 70
+ 2034 12832
= 12831 12833
spec 12826 70 3262
= 12824 1
* 17 1768
* 127 12474
= 12838 1
* 17 1769
* 127 12478
= 12841 1
* 285 163
+ 12487 12843
= 1 12844
= 12844 1
= 12844 12488
= 12843 1
* 308 12504
* 285 2372
= 12850 1
* 1275 17
* 2935 127
= 12853 2375
refl 12852
law 12855
subst 12854 1275 12500 12539 12856
= 1 12853
* 2935 1
* 285 59
= 12859 12860
spec 11663 1 11664
spec 12861 17 12862
subst 12858 12852 12849 12863 12856
subst 12851 12852 12573 12857 12864
subst 12851 12573 12589 12599 12865
subst 12851 12589 12481 12594 12866
= 12843 2488
refl 12832
law 12869
subst 12868 70 12504 12516 12870
subst 12848 12849 12481 12867 12871
refl 12833
law 12873
subst 12847 12832 12481 12872 12874
subst 12846 12486 12482 12492 12875
subst 12845 12833 12482 12876 12874
* 17 12568
* 127 12570
= 12879 1
+ 12501 2034
+ 12502 12487
= 12882 12489
refl 12881
law 12884
subst 12883 12501 12481 12533 12885
+ 1274 1
* 127 12887
+ 12502 416
= 12888 12889
* 142 8
+ 1413 1800
= 12891 12892
all 12893
spec 74 17 3262
spec 12894 12500 12895
spec 12890 127 12896
subst 12880 12881 12482 12886 12897
= 12841 416
refl 12840
law 12900
subst 12899 1769 12568 12630 12901
subst 12842 12878 12482 12898 12902
subst 12842 12482 12833 12877 12903
= 12838 416
refl 12837
law 12906
subst 12905 1768 1769 3262 12907
subst 12839 12840 12833 12904 12908
= 1 12838
* 17 12644
* 127 12647
= 12912 1
+ 12729 2029
+ 12730 2599
= 12915 12718
refl 12914
law 12917
subst 12916 12729 12641 12753 12918
+ 12646 1
* 127 12920
+ 12730 416
= 12921 12922
spec 12894 1419 12895
spec 12923 142 12924
subst 12913 12914 12642 12919 12925
subst 12905 1768 12644 12712 12907
subst 12839 12911 12642 12926 12927
subst 12910 12837 12642 12928 12907
= 12824 12717
= 12823 1
* 308 12732
* 285 2034
= 12933 1
* 1767 17
* 2242 127
= 12936 2375
refl 12935
law 12938
subst 12937 1767 1419 12708 12939
= 1 12936
* 2242 1
* 285 70
= 12942 12943
spec 11663 5 11664
spec 12944 17 12945
subst 12941 12935 12932 12946 12939
subst 12934 12935 12650 12940 12947
subst 12934 12650 12669 12681 12948
subst 12934 12669 12641 12674 12949
= 12823 2488
refl 12830
law 12952
subst 12951 69 12732 12742 12953
subst 12931 12932 12641 12950 12954
refl 12831
law 12956
subst 12930 12830 12641 12955 12957
subst 12836 12716 12642 12721 12958
subst 12836 12642 12837 12929 12959
subst 12836 12837 12833 12909 12960
mp 12834 12835 12961
intro 12962
mp 12828 12829 12963
intro 12964
mp 12822 3262 12965
intro 12966
gen 12967
mp 1772 3262 12968
intro 12969
dne 12970
mp 12811 3262 12971
intro 12972
gen 12973
mp 1775 3262 12974
intro 12975
dne 12976
intro 12977
gen 12978
gen 12979
gen 12980
gen 12981
mp 2998 12802 12982
intro 12983
+ 2243 2935
+ 1894 2488
= 12985 12986
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
all 12991
imp 12992 89
+ 12451 5109
+ 12454 3415
= 12994 12995
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
+ 2243 12823
= 13003 12986
imp 13004 89
all 13005
imp 13006 89
spec 13000 69 3262
+ 161 12830
+ 525 12832
= 13009 13010
spec 13005 70 3262
= 13003 1
+ 1894 12843
= 1 13014
= 13014 1
+ 1 12843
= 13014 13017
refl 13010
law 13019
subst 13018 525 2034 12561 13020
subst 13016 12833 12486 12875 13021
subst 13016 12486 12482 12492 13022
subst 13015 13010 12482 13023 13020
subst 12480 12482 13010 13024 12634
subst 12476 12477 13010 13025 12639
+ 1 12823
= 13003 13027
refl 13009
law 13029
subst 13028 161 2029 12662 13030
subst 13013 12831 12716 12958 13031
subst 13013 12716 12642 12721 13032
subst 13013 12642 12473 12715 13033
subst 13013 12473 13010 13026 13034
mp 13011 13012 13035
intro 13036
mp 13007 13008 13037
intro 13038
mp 13002 3262 13039
intro 13040
gen 13041
mp 1772 3262 13042
intro 13043
dne 13044
mp 12993 3262 13045
intro 13046
gen 13047
mp 1775 3262 13048
intro 13049
dne 13050
intro 13051
gen 13052
gen 13053
gen 13054
gen 13055
mp 2984 12984 13056
intro 13057
+ 142 127
+ 13059 2935
= 13060 2956
imp 13061 89
all 13062
imp 13063 89
imp 13064 89
all 13065
imp 13066 89
+ 13059 2488
= 2955 13068
imp 13069 89
all 13070
imp 13071 89
imp 13072 89
all 13073
imp 13074 89
+ 285 142
+ 13076 5109
+ 308 142
+ 13078 3415
= 13077 13079
imp 13080 89
all 13081
imp 13082 89
imp 13083 89
all 13084
imp 13085 89
+ 13078 5109
+ 17 3415
= 13087 13088
imp 13089 89
all 13090
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
= 13077 13088
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
imp 13095 13102
imp 13086 13103
+ 292 308
+ 13105 321
+ 127 3556
= 13106 13107
imp 13108 89
all 13109
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
+ 127 321
+ 17 3556
= 13115 13116
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
all 13121
imp 13122 89
= 13106 13116
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
imp 13123 13130
imp 13114 13131
all 13132
+ 142 4975
+ 127 3694
= 13134 13135
imp 13136 89
all 13137
imp 13138 89
imp 13139 89
all 13140
imp 13141 89
+ 127 4975
+ 17 3694
= 13143 13144
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
all 13149
imp 13150 89
= 13134 13144
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
all 13156
imp 13157 89
imp 13151 13158
imp 13142 13159
all 13160
all 13161
spec 1797 142 3262
spec 13162 150 13163
spec 13133 18 13164
spec 13104 25 13165
+ 285 5109
+ 308 3415
= 13167 13168
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
+ 285 17
+ 13176 5109
+ 308 17
+ 13178 3415
= 13177 13179
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
all 13184
imp 13185 89
imp 13175 13186
+ 292 321
= 13188 13107
imp 13189 89
all 13190
imp 13191 89
imp 13192 89
all 13193
imp 13194 89
+ 292 17
+ 13196 321
+ 2905 3556
= 13197 13198
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
all 13203
imp 13204 89
imp 13195 13205
all 13206
+ 148 4975
+ 2905 3694
= 13208 13209
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
imp 13142 13216
all 13217
all 13218
spec 2917 142 3262
spec 13219 127 13220
spec 13207 17 13221
spec 13187 5 13222
mp 2944 13223 3262
mp 13075 13166 13224
+ 142 5109
+ 127 3415
= 13226 13227
imp 13228 89
all 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
+ 2919 5109
+ 2921 3415
= 13235 13236
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
imp 13234 13243
+ 308 321
= 13245 13107
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
+ 17 308
+ 13253 321
+ 2921 3556
= 13254 13255
imp 13256 89
all 13257
imp 13258 89
imp 13259 89
all 13260
imp 13261 89
imp 13252 13262
all 13263
+ 2919 4975
+ 2921 3694
= 13265 13266
imp 13267 89
all 13268
imp 13269 89
imp 13270 89
all 13271
imp 13272 89
imp 13142 13273
all 13274
all 13275
spec 2933 142 3262
spec 13276 5 13277
spec 13264 1 13278
spec 13244 17 13279
mp 2953 13280 3262
mp 13067 13225 13281
intro 13282
intro 13283
gen 13284
gen 13285
gen 13286
gen 13287
gen 13288
mp 2970 13058 13289
intro 13290
+ 127 308
+ 13292 2935
+ 127 142
+ 13294 2488
= 13293 13295
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
+ 142 285
+ 13303 5109
+ 142 308
+ 13305 3415
= 13304 13306
imp 13307 89
all 13308
imp 13309 89
imp 13310 89
all 13311
imp 13312 89
+ 13292 2242
= 13314 13295
imp 13315 89
all 13316
imp 13317 89
spec 13311 5 3262
spec 13316 1 3262
= 13314 1
+ 17 1768
+ 127 12474
= 13323 1
+ 17 1769
+ 127 12478
= 13326 1
+ 12500 2921
+ 13294 2935
= 1 13329
= 13329 1
+ 2921 12500
+ 13294 1274
= 13333 1
+ 17 12568
+ 127 12887
+ 1274 128
= 13336 13337
+ 142 8
+ 5 143
= 13339 13340
all 13341
spec 34 17 3262
spec 13342 12500 13343
spec 13338 127 13344
+ 17 12621
+ 142 1274
+ 127 13347
= 13348 128
refl 13346
law 13350
subst 13349 12621 12568 12625 13351
+ 13294 1
+ 127 143
= 13353 13354
+ 142 5
+ 13356 1
= 13357 13339
all 13358
spec 23 17 3262
spec 13359 127 13360
spec 13355 12500 13361
subst 13334 13346 13335 13352 13362
subst 13334 13335 13328 13345 13363
= 13329 13353
refl 2922
law 13366
subst 13365 1275 12500 12539 13367
subst 13331 13332 13328 13364 13368
subst 13330 2922 13328 13369 13367
= 13326 128
refl 13325
law 13372
subst 13371 1769 12568 12630 13373
subst 13327 13335 13328 13345 13374
subst 13327 13328 2922 13370 13375
= 13323 128
refl 13322
law 13378
subst 13377 1768 1769 3262 13379
subst 13324 13325 2922 13376 13380
+ 1419 2919
= 1 13323
+ 17 12644
+ 127 12920
+ 12646 128
= 13385 13386
spec 13342 1419 13343
spec 13387 142 13388
subst 13377 1768 12644 12712 13379
subst 13324 13384 13382 13389 13390
subst 13383 13322 13382 13391 13379
+ 2919 1419
+ 13292 12646
= 13394 1
+ 17 12702
+ 308 12646
+ 127 13397
= 13398 128
refl 13396
law 13400
subst 13399 12702 12644 12706 13401
+ 13292 1
+ 127 5609
= 13403 13404
spec 13359 142 13360
spec 13405 1419 13406
subst 13395 13396 13384 13402 13407
subst 13395 13384 13382 13389 13408
= 13314 13403
refl 2920
law 13411
subst 13410 1767 1419 12708 13412
subst 13321 13393 13382 13409 13413
subst 13321 13382 13322 13392 13414
subst 13321 13322 2922 13381 13415
mp 2923 13320 13416
intro 13417
mp 13318 13319 13418
intro 13419
mp 13313 3262 13420
intro 13421
gen 13422
mp 1772 3262 13423
intro 13424
dne 13425
mp 13302 3262 13426
intro 13427
gen 13428
mp 1775 3262 13429
intro 13430
dne 13431
intro 13432
gen 13433
gen 13434
gen 13435
gen 13436
mp 2934 13291 13437
intro 13438
+ 2954 2242
= 13440 13068
imp 13441 89
all 13442
imp 13443 89
spec 13084 5 3262
spec 13442 1 3262
= 13440 1
+ 1768 17
+ 12474 127
= 13449 1
+ 1769 17
+ 12478 127
= 13452 1
= 1 13060
= 13060 1
+ 1 2935
= 13060 13456
spec 12623 17 12624
refl 2906
law 13459
subst 13457 2905 2921 13458 13460
subst 13455 2922 13332 13368 13461
subst 13455 13332 13328 13364 13462
subst 13454 2906 13328 13463 13460
+ 12568 17
+ 12570 127
= 13466 1
+ 12500 2905
+ 1274 13059
= 13469 12887
refl 13468
law 13471
subst 13470 2905 2921 13458 13472
+ 12570 1
+ 1274 143
= 13474 13475
+ 12609 1
+ 12608 8
= 13477 13478
all 13479
spec 23 12500 3262
spec 13480 127 13481
spec 13476 17 13482
subst 13467 13468 13328 13473 13483
+ 1 127
= 13452 13485
refl 13451
law 13487
subst 13486 1769 12568 12630 13488
subst 13453 13465 13328 13484 13489
subst 13453 13328 2906 13464 13490
= 13449 13485
refl 13448
law 13493
subst 13492 1768 1769 3262 13494
subst 13450 13451 2906 13491 13495
= 1 13449
+ 12644 17
+ 12647 127
= 13499 1
+ 1419 148
+ 12646 2954
= 13502 12920
spec 12704 17 12705
refl 13501
law 13505
subst 13503 148 2919 13504 13506
+ 12647 1
+ 12646 5609
= 13508 13509
+ 12691 1
+ 12690 8
= 13511 13512
all 13513
spec 23 1419 3262
spec 13514 142 13515
spec 13510 17 13516
subst 13500 13501 13382 13507 13517
subst 13492 1768 12644 12712 13494
subst 13450 13498 13382 13518 13519
subst 13497 13448 13382 13520 13494
+ 1 2242
= 13440 13522
refl 2904
law 13524
subst 13523 148 2919 13504 13525
subst 13447 2920 13393 13413 13526
subst 13447 13393 13382 13409 13527
subst 13447 13382 13448 13521 13528
subst 13447 13448 2906 13496 13529
mp 2907 13446 13530
intro 13531
mp 13444 13445 13532
intro 13533
mp 13086 3262 13534
intro 13535
gen 13536
mp 1772 3262 13537
intro 13538
dne 13539
mp 13075 3262 13540
intro 13541
gen 13542
mp 1775 3262 13543
intro 13544
dne 13545
intro 13546
gen 13547
gen 13548
gen 13549
gen 13550
mp 2918 13439 13551
intro 13552
s 12812
+ 13554 1
= 13555 2871
imp 13556 89
all 13557
imp 13558 89
+ 2876 12812
= 17 13560
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
imp 13559 13565
imp 13566 89
imp 13567 89
imp 2868 13568
imp 13569 89
imp 13570 89
imp 2521 13571
imp 13572 89
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
all 13577
imp 13578 89
= 184 1435
imp 13580 89
all 13581
imp 13582 89
imp 13583 2795
all 13584
all 13585
s 963
* 13587 5
s 13588
= 733 13589
imp 13590 89
all 13591
imp 13592 89
* 1 13589
+ 13594 142
= 17 13595
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
imp 13593 13600
imp 13601 89
imp 13602 89
imp 13586 13603
imp 13604 89
imp 13605 89
imp 2521 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
= 280 13589
imp 13615 89
all 13616
imp 13617 89
+ 13594 127
= 17 13619
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
imp 13618 13624
imp 13625 89
imp 13626 89
imp 13586 13627
imp 13628 89
imp 13629 89
imp 2521 13630
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
imp 13638 119
imp 13614 13639
= 184 1219
imp 13641 89
all 13642
imp 13643 89
imp 13644 4317
all 13645
all 13646
= 733 1056
imp 13648 89
all 13649
imp 13650 89
+ 1061 142
= 17 13652
imp 13653 89
all 13654
imp 13655 89
imp 13656 89
imp 13651 13657
imp 13658 89
imp 13659 89
imp 13647 13660
imp 13661 89
imp 13662 89
imp 2521 13663
imp 13664 89
imp 13665 89
all 13666
imp 13667 89
imp 13668 89
all 13669
imp 13670 89
= 280 1056
imp 13672 89
all 13673
imp 13674 89
+ 1061 127
= 17 13676
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
imp 13675 13681
imp 13682 89
imp 13683 89
imp 13647 13684
imp 13685 89
imp 13686 89
imp 2521 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
imp 13692 89
all 13693
imp 13694 89
imp 13695 119
imp 13671 13696
all 13697
imp 2721 4348
all 13699
all 13700
imp 13701 2844
imp 13702 89
imp 13703 89
imp 2521 13704
imp 13705 89
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
all 13710
imp 13711 89
imp 13701 2756
imp 13713 89
imp 13714 89
imp 2521 13715
imp 13716 89
imp 13717 89
all 13718
imp 13719 89
imp 13720 89
all 13721
imp 13722 89
imp 13723 119
imp 13712 13724
all 13725
all 13726
spec 2860 127 3262
spec 13727 183 13728
spec 13698 1 13729
spec 13640 2372 13730
mp 2896 13731 3262
imp 5410 2795
all 13733
all 13734
= 280 5415
imp 13736 89
all 13737
imp 13738 89
+ 5420 127
= 17 13740
imp 13741 89
all 13742
imp 13743 89
imp 13744 89
imp 13739 13745
imp 13746 89
imp 13747 89
imp 13735 13748
imp 13749 89
imp 13750 89
imp 2521 13751
imp 13752 89
imp 13753 89
all 13754
imp 13755 89
imp 13756 89
all 13757
imp 13758 89
s 12690
+ 13760 1
= 13761 13589
imp 13762 89
all 13763
imp 13764 89
+ 13594 12690
= 17 13766
imp 13767 89
all 13768
imp 13769 89
imp 13770 89
imp 13765 13771
imp 13772 89
imp 13773 89
imp 13586 13774
imp 13775 89
imp 13776 89
imp 2521 13777
imp 13778 89
imp 13779 89
all 13780
imp 13781 89
imp 13782 89
all 13783
imp 13784 89
imp 13759 13785
imp 2595 4317
all 13787
all 13788
* 127 320
s 13790
+ 13791 1
= 13792 2604
imp 13793 89
all 13794
imp 13795 89
+ 2609 13790
= 17 13797
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
imp 13796 13802
imp 13803 89
imp 13804 89
imp 13789 13805
imp 13806 89
imp 13807 89
imp 2521 13808
imp 13809 89
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
imp 4331 13816
all 13817
spec 2632 127 3262
spec 13818 17 13819
spec 13786 5 13820
mp 2855 13821 3262
mp 13579 13732 13822
intro 13823
intro 13824
gen 13825
gen 13826
gen 13827
gen 13828
mp 2903 13553 13829
intro 13830
= 733 2871
imp 13832 89
all 13833
imp 13834 89
+ 2876 142
= 17 13836
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
imp 13835 13841
imp 13842 89
imp 13843 89
imp 2868 13844
imp 13845 89
imp 13846 89
imp 2521 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
all 13853
imp 13854 89
imp 2896 119
imp 13855 13856
all 13857
all 13858
imp 2859 13859
all 13860
imp 2525 2576
all 13862
all 13863
= 733 265
imp 13865 89
all 13866
imp 13867 89
+ 270 142
= 17 13869
imp 13870 89
all 13871
imp 13872 89
imp 13873 89
imp 13868 13874
imp 13875 89
imp 13876 89
imp 13864 13877
imp 13878 89
imp 13879 89
imp 2521 13880
imp 13881 89
imp 13882 89
all 13883
imp 13884 89
imp 13885 89
all 13886
imp 13887 89
imp 13864 2679
imp 13889 89
imp 13890 89
imp 2521 13891
imp 13892 89
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 13899 119
imp 13888 13900
all 13901
all 13902
ind 2859
= 1 5
imp 2525 2737
all 13906
all 13907
imp 13908 2679
imp 13909 89
imp 13910 89
imp 2521 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
imp 13916 89
all 13917
imp 13918 89
imp 13919 2050
spec 2692 17 3262
spec 13920 1 13921
mp 13899 13922 3262
refl 1
law 13924
subst 13905 1 51 13923 13925
spec 13920 5 13921
mp 13888 13927 3262
subst 1487 51 1 13926 13928
intro 13929
intro 13930
gen 13931
gen 13932
mp 13903 13904 13933
= 17 5111
imp 13935 89
imp 13759 13936
imp 13937 89
imp 13938 89
all 13939
imp 5574 4317
all 13941
all 13942
= 280 983
imp 13944 89
all 13945
imp 13946 89
+ 988 127
= 17 13948
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
imp 13947 13953
imp 13954 89
imp 13955 89
imp 13943 13956
imp 13957 89
imp 13958 89
imp 2521 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
= 5 12500
imp 13968 89
imp 13967 13969
imp 13970 89
imp 13971 89
all 13972
imp 13973 89
imp 13638 13974
imp 13789 2706
imp 13976 89
imp 13977 89
imp 2521 13978
imp 13979 89
imp 13980 89
all 13981
imp 13982 89
imp 13983 89
all 13984
imp 13985 89
= 5 1278
imp 13987 89
imp 13723 13988
imp 13989 89
imp 13990 89
all 13991
imp 13992 89
imp 13986 13993
all 13994
spec 2777 127 3262
spec 13995 17 13996
spec 13975 5 13997
mp 13855 13998 3262
= 17 12500
imp 14000 89
imp 13967 14001
imp 14002 89
imp 14003 89
all 14004
imp 3123 4348
all 14006
all 14007
= 280 3143
imp 14009 89
all 14010
imp 14011 89
+ 3148 127
= 17 14013
imp 14014 89
all 14015
imp 14016 89
imp 14017 89
imp 14012 14018
imp 14019 89
imp 14020 89
imp 14008 14021
imp 14022 89
imp 14023 89
imp 2521 14024
imp 14025 89
imp 14026 89
all 14027
imp 14028 89
imp 14029 89
all 14030
imp 14031 89
imp 14032 13988
imp 14033 89
imp 14034 89
all 14035
imp 14036 89
imp 13695 14037
imp 2595 4348
all 14039
all 14040
imp 14041 2706
imp 14042 89
imp 14043 89
imp 2521 14044
imp 14045 89
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 2721 3138
all 14053
all 14054
imp 14055 2756
imp 14056 89
imp 14057 89
imp 2521 14058
imp 14059 89
imp 14060 89
all 14061
imp 14062 89
imp 14063 89
all 14064
imp 14065 89
= 5 5094
imp 14067 89
imp 14066 14068
imp 14069 89
imp 14070 89
all 14071
imp 14072 89
imp 14052 14073
all 14074
spec 2777 142 3262
spec 14075 127 14076
spec 14038 5 14077
mp 13614 14078 3262
= 127 17
= 12646 1
mp 14000 3262 3262
intro 14082
intro 14083
mp 14002 3262 14084
intro 14085
dne 14086
subst 1676 17 12500 14087 7295
= 12646 1278
= 733 983
imp 14090 89
all 14091
imp 14092 89
+ 988 142
= 17 14094
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
imp 14093 14099
imp 14100 89
imp 14101 89
imp 13943 14102
imp 14103 89
imp 14104 89
imp 2521 14105
imp 14106 89
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
imp 14008 3157
imp 14114 89
imp 14115 89
imp 2521 14116
imp 14117 89
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
all 14122
imp 14123 89
imp 14032 1487
imp 14124 14125
imp 5829 3138
all 14127
all 14128
= 733 1236
imp 14130 89
all 14131
imp 14132 89
+ 1241 142
= 17 14134
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
imp 14133 14139
imp 14140 89
imp 14141 89
imp 14129 14142
imp 14143 89
imp 14144 89
imp 2521 14145
imp 14146 89
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
= 280 1236
imp 14154 89
all 14155
imp 14156 89
+ 1241 127
= 17 14158
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
imp 14157 14163
imp 14164 89
imp 14165 89
imp 14129 14166
imp 14167 89
imp 14168 89
imp 2521 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
imp 14174 89
all 14175
imp 14176 89
imp 14177 119
imp 14153 14178
all 14179
spec 14180 5 3262
spec 14126 1 14181
= 127 1419
imp 14183 89
imp 14113 14184
mp 14113 3262 3262
intro 14186
intro 14187
mp 14185 3262 14188
intro 14189
dne 14190
mp 14113 14182 14191
mp 13967 3262 3262
intro 14193
intro 14194
mp 14002 3262 14195
intro 14196
dne 14197
mp 13967 14192 14198
refl 1419
law 14200
subst 14089 5 1 14199 14201
subst 14081 12500 17 14088 14202
mp 14183 3262 3262
intro 14204
intro 14205
mp 14185 3262 14206
intro 14207
dne 14208
subst 7557 1419 17 14203 14209
mp 14080 3262 14210
intro 14211
gen 14212
mp 14005 14079 14213
intro 14214
dne 14215
mp 37 3262 14216
intro 14217
gen 14218
mp 13940 13999 14219
intro 14220
dne 14221
intro 14222
intro 14223
gen 14224
gen 14225
intro 14226
gen 14227
mp 13861 13934 14228
gen 14229
mp 2861 13831 14230
intro 14231
+ 5 10990
+ 5 70
= 14233 14234
imp 14235 89
all 14236
imp 14237 89
spec 2827 0 3262
* 5 0
+ 1 14240
= 14241 14241
spec 14236 0 3262
refl 14241
law 14244
mp 14242 14243 14245
intro 14246
mp 14238 14239 14247
intro 14248
gen 14249
gen 14250
mp 2831 14232 14251
intro 14252
imp 2595 2795
all 14254
all 14255
imp 14256 2706
imp 14257 89
imp 14258 89
imp 2521 14259
imp 14260 89
imp 14261 89
all 14262
imp 14263 89
imp 14264 89
all 14265
imp 14266 89
imp 14267 2814
all 14268
imp 2816 14269
all 14270
imp 424 420
imp 13919 14272
all 14273
ind 2816
= 69 1
* 5 51
spec 53 5 3262
* 17 51
= 70 14279
imp 2525 2795
all 14281
all 14282
imp 14283 2679
imp 14284 89
imp 14285 89
imp 2521 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
imp 14291 89
all 14292
imp 14293 89
imp 14294 2050
spec 2692 127 3262
spec 14295 1 14296
mp 13919 14297 3262
subst 13905 1 51 14298 13925
refl 14277
law 14300
subst 14280 51 1 14299 14301
subst 14276 14277 5 14278 14302
subst 2335 59 5 14303 3262
intro 14304
intro 14305
gen 14306
mp 14274 14275 14307
imp 2721 4317
all 14309
all 14310
imp 14311 2756
imp 14312 89
imp 14313 89
imp 2521 14314
imp 14315 89
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
imp 14322 13969
imp 14323 89
imp 14324 89
all 14325
imp 2865 4317
all 14327
all 14328
imp 14329 2885
imp 14330 89
imp 14331 89
imp 2521 14332
imp 14333 89
imp 14334 89
all 14335
imp 14336 89
imp 14337 89
all 14338
imp 14339 89
imp 5410 4348
all 14341
all 14342
imp 14343 13748
imp 14344 89
imp 14345 89
imp 2521 14346
imp 14347 89
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
all 14352
imp 14353 89
imp 14354 13988
imp 14355 89
imp 14356 89
all 14357
imp 14358 89
imp 14340 14359
spec 14075 5 14076
spec 14360 1 14361
mp 14267 14362 3262
= 1275 142
imp 14364 89
all 14365
imp 14366 89
= 1275 1413
imp 14368 89
all 14369
imp 14370 89
= 2488 1767
imp 14372 89
all 14373
imp 14374 89
imp 14375 2492
imp 14354 14376
spec 14377 1 3262
mp 14322 14378 3262
* 1413 285
= 1275 14380
imp 14381 89
all 14382
imp 14383 89
imp 14384 14371
imp 14371 14384
imp 14386 89
imp 14385 14387
= 59 292
imp 14389 89
all 14390
imp 14391 89
imp 14392 2050
imp 2015 14393
all 14394
imp 446 4654
all 14396
* 2999 292
= 59 14398
imp 14399 89
all 14400
imp 14401 89
= 59 2999
imp 14403 89
all 14404
imp 14405 89
imp 14402 14406
imp 14406 14402
imp 14408 89
imp 14407 14409
imp 14410 89
imp 14397 14411
= 59 12464
imp 14413 89
all 14414
imp 14415 89
= 59 2238
imp 14417 89
all 14418
imp 14419 89
imp 14416 14420
imp 14420 14416
imp 14422 89
imp 14421 14423
imp 14424 89
imp 2076 14425
all 14426
spec 2088 416 3262
spec 14427 308 14428
spec 14412 142 14429
mp 14395 14430 3262
mp 14385 3262 3262
intro 14432
intro 14433
mp 14388 14431 14434
intro 14435
dne 14436
= 2488 5
imp 14438 89
all 14439
imp 14440 89
* 416 308
= 161 1
* 127 12500
* 142 1274
= 14445 1
* 1 2599
= 1 14380
= 14380 1
* 2375 308
spec 5144 308 5145
= 14380 1278
refl 14442
law 14453
subst 14452 416 2375 5135 14454
subst 14449 14450 14447 14451 14455
subst 14448 14442 14447 14456 14454
spec 9988 1 9989
spec 12526 308 14458
subst 14448 14442 14444 14459 14454
subst 14446 14442 14450 14455 14460
subst 14446 14450 14447 14451 14461
subst 14446 14447 14442 14457 14462
= 1800 14445
refl 5
law 14465
subst 1696 5 12500 3262 14466
refl 14444
law 14468
subst 14464 12500 5 14467 14469
subst 14443 14444 14442 14463 14470
subst 14441 163 14442 14471 3262
mp 14384 14437 14472
mp 14371 14379 14473
intro 14474
mp 13968 3262 3262
intro 14476
intro 14477
mp 14323 3262 14478
intro 14479
dne 14480
mp 13968 14475 14481
intro 14482
mp 14322 3262 3262
intro 14484
intro 14485
mp 14323 3262 14486
intro 14487
dne 14488
mp 14322 14483 14489
intro 14490
mp 14324 14491 3262
mp 14367 3262 14492
intro 14493
gen 14494
mp 14326 14363 14495
intro 14496
dne 14497
intro 14498
intro 14499
gen 14500
intro 14501
gen 14502
mp 14271 14308 14503
intro 14504
gen 14505
gen 14506
gen 14507
mp 2821 14253 14508
intro 14509
imp 13940 89
= 127 12500
imp 14512 89
imp 13967 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
* 734 17
s 14519
= 7 14520
imp 14521 89
all 14522
imp 14523 89
* 1 14520
+ 14525 5
= 127 14526
imp 14527 89
all 14528
imp 14529 89
imp 14530 89
imp 14524 14531
imp 14532 89
imp 14533 89
all 14534
= 308 495
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
imp 484 14540
imp 14541 89
imp 14542 89
all 14543
imp 14544 89
all 14545
spec 512 5 3262
spec 14546 1 14547
spec 510 127 14548
= 142 1278
imp 14550 89
imp 14032 14551
imp 14552 89
imp 14553 89
all 14554
imp 14555 89
spec 14554 1 3262
= 142 2514
imp 14558 89
all 14559
imp 14560 89
imp 14561 89
imp 2513 14562
imp 14563 89
= 285 495
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
imp 484 14569
imp 14570 89
= 285 2787
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
imp 2786 14576
imp 14577 89
imp 14571 14578
imp 5410 14579
all 14580
all 14581
= 184 5415
imp 14583 89
all 14584
imp 14585 89
+ 5420 17
= 142 14587
imp 14588 89
all 14589
imp 14590 89
imp 14591 89
imp 14586 14592
imp 14593 89
imp 14594 89
imp 14582 14595
imp 14596 89
imp 14597 89
imp 14564 14598
imp 14599 89
imp 14600 89
all 14601
imp 14602 89
spec 13965 17 3262
* 51 17
s 14605
= 247 14606
imp 14607 89
all 14608
imp 14609 89
* 1 14606
+ 14611 51
= 127 14612
imp 14613 89
all 14614
imp 14615 89
imp 14616 89
imp 14610 14617
imp 14618 89
* 2528 142
s 14620
= 2724 14621
imp 14622 89
all 14623
imp 14624 89
* 1 14621
+ 14626 2722
= 308 14627
imp 14628 89
all 14629
imp 14630 89
imp 14631 89
imp 14625 14632
imp 14633 89
imp 903 14634
imp 2721 14635
all 14636
all 14637
imp 14638 14534
imp 14639 89
imp 14640 89
imp 14619 14641
imp 14642 89
spec 14601 5 3262
mp 14619 3262 3262
= 280 1435
imp 14646 89
all 14647
imp 14648 89
= 7 560
imp 14650 89
all 14651
imp 14652 89
* 1 560
+ 14654 5
= 285 14655
imp 14656 89
all 14657
imp 14658 89
imp 14659 89
imp 14653 14660
imp 14661 89
* 325 308
s 14663
= 2782 14664
imp 14665 89
all 14666
imp 14667 89
* 1 14664
+ 14669 341
= 285 14670
imp 14671 89
all 14672
imp 14673 89
imp 14674 89
imp 14668 14675
imp 14676 89
imp 14662 14677
imp 14649 14678
* 2528 285
s 14680
= 4304 14681
imp 14682 89
all 14683
imp 14684 89
* 1 14681
+ 14686 4302
= 292 14687
imp 14688 89
all 14689
imp 14690 89
imp 14691 89
imp 14685 14692
imp 14693 89
imp 699 14694
imp 13644 14695
all 14696
spec 14697 5 3262
spec 14679 1 14698
= 5846 965
imp 14700 89
all 14701
imp 14702 89
= 5996 5
imp 14704 89
all 14705
imp 14706 89
imp 14707 1636
imp 6855 14708
= 733 5
imp 14710 89
all 14711
imp 14712 89
imp 123 14713
imp 1632 14714
all 14715
spec 140 6 3262
spec 14716 285 14717
spec 14709 963 14718
mp 2721 14719 3262
spec 117 285 3262
mp 14703 14720 14721
mp 2865 14699 14722
mp 903 14723 3262
intro 14724
intro 14725
gen 14726
gen 14727
mp 14638 3262 14728
mp 14533 14729 3262
intro 14730
mp 14640 14645 14731
intro 14732
mp 14643 14644 14733
intro 14734
mp 14603 14604 14735
intro 14736
mp 13967 3262 14737
* 2869 17
s 14739
= 2650 14740
imp 14741 89
all 14742
imp 14743 89
* 1 14740
+ 14745 1274
= 127 14746
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
imp 14744 14751
imp 14752 89
= 733 14740
imp 14754 89
all 14755
imp 14756 89
+ 14745 142
= 127 14758
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
imp 14757 14763
imp 14764 89
* 13587 127
s 14766
= 981 14767
imp 14768 89
all 14769
imp 14770 89
* 1 14767
+ 14772 308
= 142 14773
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
imp 14771 14778
imp 14779 89
= 7 14767
imp 14781 89
all 14782
imp 14783 89
+ 14772 5
= 142 14785
imp 14786 89
all 14787
imp 14788 89
imp 14789 89
imp 14784 14790
imp 14791 89
imp 14792 7557
imp 14780 14793
* 1035 142
s 14795
= 184 14796
imp 14797 89
all 14798
imp 14799 89
* 1 14796
+ 14801 17
= 308 14802
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
imp 14800 14807
imp 14808 89
= 7 14796
imp 14810 89
all 14811
imp 14812 89
+ 14801 5
= 308 14814
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
imp 14813 14819
imp 14820 89
imp 14821 119
imp 14809 14822
all 14823
= 184 560
imp 14825 89
all 14826
imp 14827 89
+ 14654 17
= 285 14829
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
imp 14828 14834
imp 14835 89
imp 14662 119
imp 14836 14837
all 14838
all 14839
= 292 635
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
imp 634 14845
imp 14846 89
= 292 310
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
imp 307 14852
imp 14853 89
imp 14854 119
imp 14847 14855
all 14856
all 14857
all 14858
spec 789 17 3262
spec 14859 5 14860
spec 14840 732 14861
spec 14824 127 14862
spec 14794 12500 14863
mp 14765 14864 3262
= 981 734
imp 14866 89
all 14867
imp 14868 89
= 964 963
imp 14870 89
all 14871
imp 14872 89
* 963 127
s 14874
= 7 14875
imp 14876 89
all 14877
imp 14878 89
* 1 14875
+ 14880 5
= 142 14881
imp 14882 89
all 14883
imp 14884 89
imp 14885 89
imp 14879 14886
imp 14887 89
= 2563 14767
imp 14889 89
all 14890
imp 14891 89
+ 14772 2561
= 142 14893
imp 14894 89
all 14895
imp 14896 89
imp 14897 89
imp 14892 14898
imp 14899 89
imp 14888 14900
imp 14873 14901
imp 2865 14635
all 14903
spec 14904 142 3262
spec 14902 1 14905
spec 107 732 3262
mp 14869 14906 14907
mp 14533 14908 3262
mp 14753 14865 14909
mp 14512 14738 14910
intro 14911
mp 14515 14557 14912
intro 14913
mp 14556 3262 14914
intro 14915
gen 14916
mp 14535 14549 14917
intro 14918
dne 14919
intro 14920
mp 2705 3262 3262
intro 14922
intro 14923
mp 2707 3262 14924
intro 14925
dne 14926
mp 2705 14921 14927
intro 14928
mp 2598 3262 3262
intro 14930
intro 14931
mp 2707 3262 14932
intro 14933
dne 14934
mp 2598 14929 14935
intro 14936
mp 2708 3262 3262
intro 14938
intro 14939
mp 2710 3262 14940
intro 14941
dne 14942
mp 2708 14937 14943
intro 14944
mp 2521 3262 3262
intro 14946
intro 14947
mp 2710 3262 14948
intro 14949
dne 14950
mp 2521 14945 14951
intro 14952
mp 2711 14953 3262
mp 14518 3262 14954
intro 14955
gen 14956
mp 2713 3262 14957
intro 14958
dne 14959
mp 14511 3262 14960
intro 14961
gen 14962
mp 2716 3262 14963
intro 14964
dne 14965
intro 14966
gen 14967
gen 14968
gen 14969
mp 2778 14510 14970
intro 14971
= 17 51
= 733 14606
imp 14974 89
all 14975
imp 14976 89
+ 14611 142
= 127 14978
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
imp 14977 14983
imp 14984 89
= 7 14606
imp 14986 89
all 14987
imp 14988 89
+ 14611 5
= 127 14990
imp 14991 89
all 14992
imp 14993 89
imp 14994 89
imp 14989 14995
imp 14996 89
= 127 1
imp 14997 14998
imp 14985 14999
= 184 249
imp 15001 89
all 15002
imp 15003 89
+ 254 17
= 142 15005
imp 15006 89
all 15007
imp 15008 89
imp 15009 89
imp 15004 15010
imp 15011 89
= 7 249
imp 15013 89
all 15014
imp 15015 89
+ 254 5
= 142 15017
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
imp 15016 15022
imp 15023 89
imp 15024 119
imp 15012 15025
all 15026
= 285 635
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
imp 634 15032
imp 15033 89
= 285 310
imp 15035 89
all 15036
imp 15037 89
imp 15038 89
imp 307 15039
imp 15040 89
imp 15041 119
imp 15034 15042
all 15043
all 15044
all 15045
spec 789 5 3262
spec 15046 1 15047
spec 787 0 15048
spec 15027 17 15049
spec 15000 51 15050
mp 2678 15051 3262
mp 2521 15052 3262
intro 15053
mp 2678 3262 3262
intro 15055
intro 15056
mp 2680 3262 15057
intro 15058
dne 15059
mp 2678 15054 15060
intro 15061
mp 2666 3262 3262
intro 15063
intro 15064
mp 2680 3262 15065
intro 15066
dne 15067
mp 2666 15062 15068
intro 15069
mp 2681 3262 3262
intro 15071
intro 15072
mp 2683 3262 15073
intro 15074
dne 15075
mp 2681 15070 15076
intro 15077
mp 2683 3262 14948
intro 15079
dne 15080
mp 2521 15078 15081
intro 15082
mp 2684 15083 3262
mp 14973 3262 15084
intro 15085
gen 15086
mp 2686 3262 15087
intro 15088
dne 15089
mp 1389 3262 15090
intro 15091
gen 15092
mp 2689 3262 15093
intro 15094
dne 15095
intro 15096
gen 15097
gen 15098
mp 2693 14972 15099
intro 15100
imp 450 442
spec 221 5 3262
spec 15102 1 15103
mp 215 15104 3262
= 128 142
imp 15106 89
all 15107
imp 15108 89
imp 15109 548
imp 147 206
imp 15111 89
imp 15110 15112
imp 15113 89
imp 15114 89
all 15115
imp 15116 89
spec 15115 1 3262
intro 3262
mp 2639 3262 15119
mp 132 3262 3262
intro 15121
dne 15122
intro 15123
mp 2640 15120 15124
intro 15125
mp 2643 15118 15126
intro 15127
mp 15117 3262 15128
intro 15129
gen 15130
mp 218 15105 15131
intro 15132
dne 15133
mp 2646 3262 15134
intro 15135
+ 1 0
= 15137 5
imp 219 15138
= 0 0
imp 123 15140
imp 15141 89
imp 15139 15142
imp 15143 89
spec 2644 0 3262
= 12085 1
spec 229 1 3262
spec 228 5 15147
mp 219 15148 3262
mp 123 15149 3262
add0 1
law 15151
subst 15146 1 5 15150 15152
intro 15153
mp 15139 3262 15154
intro 5036
mp 15141 15155 15156
intro 15157
mp 15144 15145 15158
intro 15159
mp 2646 3262 15160
intro 15161
mp 215 15136 15162
intro 15163
dne 15164
gen 15165
gen 15166
mp 2648 15101 15167
intro 15168
imp 2717 89
all 15170
imp 15171 89
imp 2636 15172
all 15173
imp 2690 89
all 15175
imp 15176 89
ind 2636
spec 15175 51 3262
spec 2559 1 3262
mp 2559 15179 15180
intro 15181
mp 15177 15178 15182
imp 2896 89
all 15184
imp 15185 89
spec 15184 12504 3262
s 5082
+ 15188 1
= 15189 2871
imp 15190 89
all 15191
imp 15192 89
+ 2876 5082
= 17 15194
imp 15195 89
all 15196
imp 15197 89
imp 15198 89
imp 15193 15199
imp 15200 89
imp 15201 89
imp 2868 15202
imp 15203 89
imp 15204 89
imp 2521 15205
imp 15206 89
imp 15207 89
all 15208
imp 15209 89
imp 15210 89
all 15211
imp 15212 89
imp 2767 15213
= 13761 2604
imp 15215 89
all 15216
imp 15217 89
+ 2609 12690
= 17 15219
imp 15220 89
all 15221
imp 15222 89
imp 15223 89
imp 15218 15224
imp 15225 89
imp 15226 89
imp 14256 15227
imp 15228 89
imp 15229 89
imp 2521 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
imp 15235 89
all 15236
imp 15237 89
imp 2809 15238
all 15239
spec 2632 17 3262
spec 15240 5 15241
spec 15214 1 15242
mp 2591 15243 3262
mp 2629 15187 15244
intro 15245
mp 15186 3262 15246
intro 15247
gen 15248
mp 2635 3262 15249
intro 15250
dne 15251
intro 15252
gen 15253
mp 15174 15183 15254
gen 15255
mp 2638 15169 15256
intro 15257
* 308 292
s 15259
+ 15260 1
= 15261 13589
imp 15262 89
all 15263
imp 15264 89
+ 13594 15259
= 17 15266
imp 15267 89
all 15268
imp 15269 89
imp 15270 89
imp 15265 15271
imp 15272 89
imp 15273 89
imp 13586 15274
imp 15275 89
imp 15276 89
imp 2521 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
all 15283
imp 15284 89
= 7 557
imp 15286 89
all 15287
imp 15288 89
* 1 557
+ 15290 5
= 285 15291
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
imp 15289 15296
imp 15297 89
imp 15298 502
imp 13583 15299
all 15300
all 15301
imp 15302 89
imp 15273 15303
imp 15304 89
imp 15305 89
all 15306
imp 15307 89
imp 15308 89
all 15309
imp 699 502
imp 13644 15311
all 15312
all 15313
imp 15314 89
imp 13683 15315
imp 15316 89
imp 15317 89
all 15318
imp 15319 89
imp 15320 89
all 15321
imp 15322 89
= 318 849
imp 15324 89
all 15325
imp 15326 89
imp 15327 89
imp 847 15328
imp 15329 89
imp 15330 502
imp 841 15331
all 15332
all 15333
imp 15334 89
imp 837 15335
imp 15336 89
imp 15337 89
all 15338
imp 15339 89
imp 15340 89
all 15341
imp 15342 89
all 15343
all 15344
spec 872 5 3262
spec 15345 1 15346
spec 870 279 15347
spec 15323 2029 15348
* 285 320
s 15350
+ 15351 1
= 15352 1056
imp 15353 89
all 15354
imp 15355 89
+ 1061 15350
= 17 15357
imp 15358 89
all 15359
imp 15360 89
imp 15361 89
imp 15356 15362
imp 15363 89
imp 15364 89
imp 13647 15365
imp 15366 89
imp 15367 89
imp 2521 15368
imp 15369 89
imp 15370 89
all 15371
imp 15372 89
imp 15373 89
all 15374
imp 15375 89
imp 7068 4348
all 15377
all 15378
* 292 318
s 15380
+ 15381 1
= 15382 7074
imp 15383 89
all 15384
imp 15385 89
+ 7079 15380
= 17 15387
imp 15388 89
all 15389
imp 15390 89
imp 15391 89
imp 15386 15392
imp 15393 89
imp 15394 89
imp 15379 15395
imp 15396 89
imp 15397 89
imp 2521 15398
imp 15399 89
imp 15400 89
all 15401
imp 15402 89
imp 15403 89
all 15404
imp 15405 89
= 127 2514
imp 15407 89
all 15408
imp 15409 89
imp 15410 89
imp 2513 15411
imp 15412 89
= 308 4309
imp 15414 89
all 15415
imp 15416 89
imp 15417 89
imp 4308 15418
imp 15419 89
imp 14542 15420
imp 13644 15421
all 15422
all 15423
= 127 15357
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
imp 15356 15429
imp 15430 89
imp 15431 89
imp 15424 15432
imp 15433 89
imp 15434 89
imp 15413 15435
imp 15436 89
imp 15437 89
all 15438
imp 15439 89
spec 15404 5 3262
spec 15438 1 3262
= 263 965
imp 15443 89
all 15444
imp 15445 89
* 51 142
s 15447
= 7 15448
imp 15449 89
all 15450
imp 15451 89
* 1 15448
+ 15453 5
= 308 15454
imp 15455 89
all 15456
imp 15457 89
imp 15458 89
imp 15452 15459
imp 15460 89
imp 15461 14997
imp 15446 15462
spec 15301 0 3262
spec 15463 51 15464
spec 398 308 3262
mp 7103 15465 15466
mp 262 15467 3262
mp 2521 3262 15468
= 5 292
imp 15470 89
* 2528 308
s 15472
= 2782 15473
imp 15474 89
all 15475
imp 15476 89
* 1 15473
+ 15478 341
= 285 15479
imp 15480 89
all 15481
imp 15482 89
imp 15483 89
imp 15477 15484
imp 15485 89
+ 2528 1
= 15487 1435
imp 15488 89
all 15489
imp 15490 89
+ 325 1
= 15492 1219
imp 15493 89
all 15494
imp 15495 89
= 7 327
imp 15497 89
all 15498
imp 15499 89
+ 332 5
= 292 15501
imp 15502 89
all 15503
imp 15504 89
imp 15505 89
imp 15500 15506
imp 15507 89
= 7 346
imp 15509 89
all 15510
imp 15511 89
+ 351 5
= 308 15513
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
imp 15512 15518
imp 15519 89
imp 15508 15520
imp 15496 15521
* 1 320
imp 856 15298
imp 7068 15524
all 15525
spec 15526 6 3262
spec 15522 15523 15527
= 15492 6
imp 15529 89
all 15530
imp 15531 89
imp 1636 15532
spec 190 6 3262
spec 15533 292 15534
mp 5410 15535 3262
mp 15491 15528 15536
= 280 318
imp 15538 89
all 15539
imp 15540 89
= 7 287
imp 15542 89
all 15543
imp 15544 89
+ 293 5
= 292 15546
imp 15547 89
all 15548
imp 15549 89
imp 15550 89
imp 15545 15551
imp 15552 89
= 4304 327
imp 15554 89
all 15555
imp 15556 89
+ 332 4302
= 292 15558
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
imp 15557 15563
imp 15564 89
imp 15553 15565
imp 15541 15566
* 2528 292
s 15568
= 4335 15569
imp 15570 89
all 15571
imp 15572 89
* 1 15569
+ 15574 1316
= 320 15575
imp 15576 89
all 15577
imp 15578 89
imp 15579 89
imp 15573 15580
imp 15581 89
imp 856 15582
imp 3123 15583
all 15584
spec 15585 5 3262
spec 15567 1 15586
mp 5410 15587 3262
all 15526
= 184 3321
imp 15590 89
all 15591
imp 15592 89
imp 15593 889
all 15594
all 15595
= 280 1219
imp 15597 89
all 15598
imp 15599 89
imp 317 15553
imp 15600 15601
imp 15596 15602
= 184 3445
imp 15604 89
all 15605
imp 15606 89
* 183 318
s 15608
= 7 15609
imp 15610 89
all 15611
imp 15612 89
* 1 15609
+ 15614 5
= 914 15615
imp 15616 89
all 15617
imp 15618 89
imp 15619 89
imp 15613 15620
imp 15621 89
imp 15622 856
imp 15607 15623
all 15624
all 15625
imp 15298 856
imp 7068 15627
imp 15626 15628
all 15629
* 183 914
s 15631
= 7 15632
imp 15633 89
all 15634
imp 15635 89
* 1 15632
+ 15637 5
= 921 15638
imp 15639 89
all 15640
imp 15641 89
imp 15642 89
imp 15636 15643
imp 15644 89
imp 15645 888
imp 684 15646
all 15647
all 15648
imp 699 888
imp 896 15650
imp 15649 15651
all 15652
all 15653
* 183 921
s 15655
= 7 15656
imp 15657 89
all 15658
imp 15659 89
* 1 15656
+ 15661 5
= 919 15662
imp 15663 89
all 15664
imp 15665 89
imp 15666 89
imp 15660 15667
imp 15668 89
= 914 692
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
imp 690 15674
imp 15675 89
imp 15669 15676
imp 684 15677
all 15678
all 15679
= 320 802
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
imp 800 15685
imp 15686 89
imp 15687 15622
imp 896 15688
imp 15680 15689
all 15690
all 15691
all 15692
* 183 919
s 15694
= 7 15695
imp 15696 89
all 15697
imp 15698 89
* 1 15695
+ 15700 5
= 1177 15701
imp 15702 89
all 15703
imp 15704 89
imp 15705 89
imp 15699 15706
imp 15707 89
imp 15708 699
imp 684 15709
all 15710
all 15711
imp 903 15645
imp 896 15713
imp 15712 15714
all 15715
all 15716
all 15717
all 15718
= 1175 881
imp 15720 89
all 15721
imp 15722 89
imp 15723 89
imp 879 15724
imp 15725 89
imp 15726 699
imp 684 15727
all 15728
all 15729
= 919 692
imp 15731 89
all 15732
imp 15733 89
imp 15734 89
imp 690 15735
imp 15736 89
imp 903 15737
imp 896 15738
imp 15730 15739
all 15740
all 15741
all 15742
all 15743
all 15744
spec 912 308 3262
spec 15745 142 15746
spec 15719 127 15747
spec 15693 17 15748
spec 15654 965 15749
spec 15630 5 15750
spec 15603 1 15751
mp 15589 15752 3262
mp 13583 15753 3262
mp 502 15754 3262
mp 15298 15588 15755
mp 15486 15537 15756
intro 15757
= 25 320
imp 15759 89
all 15760
imp 15761 89
imp 1488 1636
imp 136 15763
spec 225 5 3262
spec 15764 292 15765
= 280 6
imp 15767 89
all 15768
imp 15769 89
imp 15770 136
spec 430 5 3262
spec 15771 292 15772
mp 13583 15773 3262
mp 15762 15766 15774
mp 15471 15775 3262
mp 5410 15758 15776
mp 2794 3262 15777
intro 15778
* 17 914
s 15780
+ 15781 1
s 6
* 15783 142
s 15784
= 15782 15785
imp 15786 89
all 15787
imp 15788 89
* 1 15785
+ 15790 15780
= 308 15791
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
imp 15789 15796
imp 15797 89
subst 1696 5 292 3262 14466
s 1219
* 15800 142
s 15801
= 4304 15802
imp 15803 89
all 15804
imp 15805 89
* 1 15802
+ 15807 4302
= 308 15808
imp 15809 89
all 15810
imp 15811 89
imp 15812 89
imp 15806 15813
imp 15814 89
s 7763
= 7 15816
imp 15817 89
all 15818
imp 15819 89
* 1 15816
+ 15821 5
= 142 15822
imp 15823 89
all 15824
imp 15825 89
imp 15826 89
imp 15820 15827
imp 15828 89
= 1449 15816
imp 15830 89
all 15831
imp 15832 89
+ 15821 292
= 142 15834
imp 15835 89
all 15836
imp 15837 89
imp 15838 89
imp 15833 15839
imp 15840 89
s 7785
= 1436 15842
imp 15843 89
all 15844
imp 15845 89
* 1 15842
+ 15847 320
= 308 15848
imp 15849 89
all 15850
imp 15851 89
imp 15852 89
imp 15846 15853
imp 15854 89
= 7 15842
imp 15856 89
all 15857
imp 15858 89
+ 15847 5
= 308 15860
imp 15861 89
all 15862
imp 15863 89
imp 15864 89
imp 15859 15865
imp 15866 89
= 292 1
imp 15867 15868
imp 15855 15869
s 7842
= 184 15871
imp 15872 89
all 15873
imp 15874 89
* 1 15871
+ 15876 17
= 285 15877
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
imp 15875 15882
imp 15883 89
= 7 15871
imp 15885 89
all 15886
imp 15887 89
+ 15876 5
= 285 15889
imp 15890 89
all 15891
imp 15892 89
imp 15893 89
imp 15888 15894
imp 15895 89
imp 15896 119
imp 15884 15897
all 15898
imp 15553 119
imp 301 15900
all 15901
all 15902
= 320 635
imp 15904 89
all 15905
imp 15906 89
imp 15907 89
imp 634 15908
imp 15909 89
= 320 310
imp 15911 89
all 15912
imp 15913 89
imp 15914 89
imp 307 15915
imp 15916 89
imp 15917 119
imp 15910 15918
all 15919
all 15920
all 15921
spec 789 127 3262
spec 15922 17 15923
spec 15903 292 15924
spec 15899 285 15925
spec 15870 1 15926
* 1435 308
s 15928
= 1449 15929
imp 15930 89
all 15931
imp 15932 89
* 1 15929
+ 15934 292
= 285 15935
imp 15936 89
all 15937
imp 15938 89
imp 15939 89
imp 15933 15940
imp 15941 89
= 1436 1435
imp 15943 89
all 15944
imp 15945 89
= 3064 1219
imp 15947 89
all 15948
imp 15949 89
* 1219 285
s 15951
= 7 15952
imp 15953 89
all 15954
imp 15955 89
* 1 15952
+ 15957 5
= 292 15958
imp 15959 89
all 15960
imp 15961 89
imp 15962 89
imp 15956 15963
imp 15964 89
imp 15965 15867
imp 15950 15966
spec 15526 292 3262
spec 15967 285 15968
spec 107 965 3262
mp 15946 15969 15970
mp 15942 15971 3262
mp 15841 15927 15972
= 184 601
imp 15974 89
all 15975
imp 15976 89
* 1 601
+ 15978 17
= 308 15979
imp 15980 89
all 15981
imp 15982 89
imp 15983 89
imp 15977 15984
imp 15985 89
subst 15986 5 292 3262 3262
mp 15829 15973 15987
subst 15815 285 1 15988 3262
subst 15798 292 5 15799 15989
mp 2794 3262 15990
intro 15991
mp 15471 15779 15992
intro 15993
dne 15994
intro 15995
intro 15996
gen 15997
gen 15998
mp 13586 3262 15999
mp 15273 16000 3262
intro 16001
mp 15276 15469 16002
intro 16003
mp 15279 15442 16004
intro 16005
mp 15440 15441 16006
intro 16007
intro 16008
mp 15302 3262 3262
intro 16010
intro 16011
mp 15304 3262 16012
intro 16013
dne 16014
mp 15302 16009 16015
intro 16016
mp 15273 3262 3262
intro 16018
intro 16019
mp 15304 3262 16020
intro 16021
dne 16022
mp 15273 16017 16023
intro 16024
mp 15305 16025 3262
mp 15406 3262 16026
intro 16027
gen 16028
mp 15307 3262 16029
intro 16030
dne 16031
mp 15376 3262 16032
intro 16033
gen 16034
mp 15310 15349 16035
intro 16036
dne 16037
intro 16038
mp 837 3262 3262
intro 16040
intro 16041
mp 2581 3262 16042
intro 16043
dne 16044
mp 837 16039 16045
intro 16046
mp 2579 3262 3262
intro 16048
intro 16049
mp 2581 3262 16050
intro 16051
dne 16052
mp 2579 16047 16053
intro 16054
mp 2582 3262 3262
intro 16056
intro 16057
mp 2584 3262 16058
intro 16059
dne 16060
mp 2582 16055 16061
intro 16062
mp 2584 3262 14948
intro 16064
dne 16065
mp 2521 16063 16066
intro 16067
mp 2585 16068 3262
mp 15285 3262 16069
intro 16070
gen 16071
mp 2587 3262 16072
intro 16073
dne 16074
mp 13579 3262 16075
intro 16076
gen 16077
mp 2590 3262 16078
intro 16079
dne 16080
intro 16081
gen 16082
gen 16083
gen 16084
mp 2633 15258 16085
intro 16086
= 51 2514
imp 16088 89
all 16089
imp 16090 89
imp 16091 89
imp 2513 16092
imp 16093 89
= 51 495
imp 16095 89
all 16096
imp 16097 89
imp 16098 89
imp 484 16099
imp 16100 89
s 5087
+ 16102 1
= 16103 2530
imp 16104 89
all 16105
imp 16106 89
+ 2535 5087
= 51 16108
imp 16109 89
all 16110
imp 16111 89
imp 16112 89
imp 16107 16113
imp 16114 89
imp 16101 16115
imp 2525 16116
all 16117
all 16118
imp 16094 89
imp 16119 16120
imp 16121 89
imp 16122 89
imp 16094 16123
imp 16124 89
imp 16125 89
all 16126
imp 16127 89
spec 2557 51 3262
* 51 51
s 16130
= 247 16131
imp 16132 89
all 16133
imp 16134 89
* 1 16131
+ 16136 51
= 51 16137
imp 16138 89
all 16139
imp 16140 89
imp 16141 89
imp 16135 16142
imp 16143 89
* 183 51
s 16145
= 7 16146
imp 16147 89
all 16148
imp 16149 89
* 1 16146
+ 16151 5
= 51 16152
imp 16153 89
all 16154
imp 16155 89
imp 16156 89
imp 16150 16157
imp 16158 89
s 2372
+ 16160 1
* 2528 51
s 16162
= 16161 16163
imp 16164 89
all 16165
imp 16166 89
* 1 16163
+ 16168 2372
= 51 16169
imp 16170 89
all 16171
imp 16172 89
imp 16173 89
imp 16167 16174
imp 16175 89
imp 16159 16176
imp 2525 16177
all 16178
all 16179
imp 16144 89
imp 16180 16181
imp 16182 89
imp 16183 89
imp 16144 16184
imp 16185 89
spec 16126 51 3262
+ 246 0
= 16188 16131
spec 16133 0 3262
= 16188 1
+ 51 51
= 1 16131
= 16131 1
= 1 16192
= 16192 1
+ 51 0
s 16197
= 16198 208
add0 51
law 16200
refl 16198
law 16202
subst 16199 16197 51 16201 16203
addS 51 0
law 16205
subst 16196 16198 246 16204 16206
refl 16192
law 16208
subst 16195 16192 246 16207 16209
= 16131 208
spec 56 51 3262
refl 16131
law 16213
subst 16211 16130 51 16212 16214
subst 16194 246 16192 16210 16215
subst 16193 16131 16192 16216 16214
+ 16192 0
add0 16192
law 16219
= 16188 15137
refl 16188
law 16222
subst 16221 246 16192 16210 16223
subst 16191 16218 16192 16220 16224
subst 16191 16192 16131 16217 16225
mp 16189 16190 16226
intro 16227
mp 16135 3262 16228
* 0 16131
+ 16230 51
= 51 16231
spec 16139 0 3262
= 1 16231
= 16231 1
+ 0 51
spec 3 51 3262
= 16231 2387
= 16230 1
* 0 16192
spec 49 16192 3262
= 16230 48
refl 16230
law 16243
subst 16242 16131 16192 16216 16244
subst 16239 16240 0 16241 16245
refl 16231
law 16247
subst 16238 16230 0 16246 16248
subst 16235 16236 51 16237 16249
subst 16234 16231 51 16250 16248
mp 16232 16233 16251
intro 16252
mp 16141 16229 16253
intro 16254
mp 16144 3262 16255
= 184 17
imp 16257 89
all 16258
imp 16259 89
spec 196 5 3262
= 2 17
imp 16262 89
all 16263
imp 16264 89
imp 112 1636
imp 284 16266
spec 14716 0 14717
spec 16267 5 16268
mp 2525 16269 3262
spec 112 5 3262
mp 16265 16270 16271
mp 16260 16261 16272
intro 16273
dne 16274
intro 16275
intro 16276
gen 16277
gen 16278
mp 16180 3262 16279
mp 16144 16280 16255
intro 16281
mp 16183 16256 16282
intro 16283
mp 16186 16187 16284
intro 16285
mp 16128 16129 16286
intro 16287
gen 16288
mp 2560 16087 16289
intro 16290
= 7 320
imp 16292 89
all 16293
imp 16294 89
+ 5109 1
= 16296 285
imp 16297 89
imp 16295 16298
imp 16299 89
imp 16300 89
all 16301
imp 16302 89
imp 16303 89
all 16304
= 1109 292
imp 16306 89
imp 599 16307
imp 16308 89
imp 16309 89
all 16310
imp 16311 89
imp 16312 89
all 16313
imp 16314 89
imp 407 16315
spec 1121 142 3262
spec 16316 308 16317
= 0 308
imp 16319 89
= 2 285
imp 16321 89
all 16322
imp 16323 89
spec 5029 308 5030
spec 112 308 3262
mp 16324 16325 16326
subst 206 0 308 3262 5036
mp 3267 3262 16328
intro 16329
mp 16320 16327 16330
mp 3172 16318 16331
= 964 5453
imp 16333 89
all 16334
imp 16335 89
+ 5458 285
= 142 16337
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
imp 16336 16342
imp 16343 89
= 981 5468
imp 16345 89
all 16346
imp 16347 89
+ 5473 308
= 17 16349
imp 16350 89
all 16351
imp 16352 89
imp 16353 89
imp 16348 16354
imp 16355 89
imp 16356 89
imp 16344 16357
imp 16358 89
imp 16359 89
imp 5449 16360
imp 16361 89
imp 16362 89
imp 278 16363
imp 16364 89
imp 16365 89
imp 262 16366
imp 16367 89
imp 16368 89
all 16369
imp 16370 89
imp 16371 89
all 16372
imp 16373 89
imp 16374 89
all 16375
imp 16376 89
imp 16377 89
all 16378
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 16383 89
all 16384
imp 918 3937
all 16386
all 16387
all 16388
imp 16389 1000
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
imp 16409 89
all 16410
imp 16411 89
imp 16412 89
all 16413
imp 16414 89
+ 4047 922
s 16416
+ 16417 1
= 16418 327
imp 16419 89
all 16420
imp 16421 89
+ 332 16416
= 292 16423
imp 16424 89
all 16425
imp 16426 89
imp 16427 89
imp 16422 16428
imp 16429 89
imp 16430 4080
imp 16431 89
imp 317 16432
imp 301 16433
imp 918 16434
all 16435
all 16436
all 16437
imp 16438 1000
imp 16439 89
imp 16440 89
imp 278 16441
imp 16442 89
imp 16443 89
imp 262 16444
imp 16445 89
imp 16446 89
all 16447
imp 16448 89
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
all 16453
imp 16454 89
imp 16455 89
all 16456
imp 16457 89
imp 16458 89
all 16459
imp 16460 89
imp 16461 89
all 16462
imp 16463 89
all 16464
spec 1107 318 3262
spec 16465 320 16466
spec 16415 5109 16467
imp 4132 89
all 16469
imp 16470 89
imp 16471 89
all 16472
imp 4871 89
all 16474
imp 16475 89
imp 16476 89
all 16477
imp 16478 89
imp 4937 89
all 16480
imp 16481 89
imp 16482 89
all 16483
imp 16484 89
all 16485
spec 1107 921 3262
spec 16486 914 16487
spec 16479 17 16488
= 4021 914
imp 16490 89
all 16491
imp 16492 89
= 11268 921
imp 16494 89
all 16495
imp 16496 89
spec 196 1 3262
= 6181 5
imp 16499 89
all 16500
imp 16501 89
= 7 318
imp 16503 89
all 16504
imp 16505 89
= 4996 5
imp 16507 89
all 16508
imp 16509 89
imp 16510 201
imp 3123 16511
= 280 17
imp 16513 89
all 16514
imp 16515 89
imp 123 1636
imp 16516 16517
all 16518
spec 140 208 3262
spec 16519 320 16520
spec 16512 1 16521
imp 16506 89
imp 3123 16523
= 5916 4773
imp 16525 89
all 16526
imp 16527 89
+ 4778 1175
= 142 16529
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
imp 16528 16534
imp 16535 89
= 4713 4788
imp 16537 89
all 16538
imp 16539 89
+ 4793 1177
= 17 16541
imp 16542 89
all 16543
imp 16544 89
imp 16545 89
imp 16540 16546
imp 16547 89
imp 16548 89
imp 16536 16549
imp 16550 89
imp 16551 89
imp 4770 16552
imp 16553 89
imp 16554 89
imp 278 16555
imp 16556 89
imp 16557 89
imp 262 16558
imp 16559 89
imp 16560 89
all 16561
imp 16562 89
imp 16563 89
all 16564
imp 16565 89
imp 16566 89
all 16567
imp 16568 89
imp 16569 89
all 16570
imp 16571 89
= 981 919
imp 16573 89
all 16574
imp 16575 89
= 964 1177
imp 16577 89
all 16578
imp 16579 89
imp 1570 4847
all 16581
all 16582
all 16583
= 964 1591
imp 16585 89
all 16586
imp 16587 89
+ 1596 285
= 17 16589
imp 16590 89
all 16591
imp 16592 89
imp 16593 89
imp 16588 16594
imp 16595 89
imp 16596 89
imp 3391 16597
imp 16598 89
imp 16599 89
imp 16584 16600
imp 16601 89
imp 16602 89
imp 278 16603
imp 16604 89
imp 16605 89
imp 262 16606
imp 16607 89
imp 16608 89
all 16609
imp 16610 89
imp 16611 89
all 16612
imp 16613 89
imp 16614 89
all 16615
imp 16616 89
imp 16617 89
all 16618
imp 16619 89
= 280 3899
imp 16621 89
all 16622
imp 16623 89
imp 16624 4847
all 16625
all 16626
all 16627
* 8106 127
s 16629
= 8451 16630
imp 16631 89
all 16632
imp 16633 89
* 1 16630
+ 16635 1504
= 142 16636
imp 16637 89
all 16638
imp 16639 89
imp 16640 89
imp 16634 16641
imp 16642 89
imp 16643 10705
imp 16644 89
imp 16645 89
imp 16628 16646
imp 16647 89
imp 16648 89
imp 278 16649
imp 16650 89
imp 16651 89
imp 262 16652
imp 16653 89
imp 16654 89
all 16655
imp 16656 89
imp 16657 89
all 16658
imp 16659 89
imp 16660 89
all 16661
imp 16662 89
imp 16663 89
all 16664
imp 16665 89
= 280 921
imp 16667 89
all 16668
imp 16669 89
imp 201 89
imp 16670 16671
imp 16672 89
imp 16666 16673
imp 16620 16674
imp 16580 16675
= 1449 1175
imp 16677 89
all 16678
imp 16679 89
imp 3278 5911
all 16681
all 16682
all 16683
= 1436 3323
imp 16685 89
all 16686
imp 16687 89
+ 3328 320
= 142 16689
imp 16690 89
all 16691
imp 16692 89
imp 16693 89
imp 16688 16694
imp 16695 89
= 1449 3338
imp 16697 89
all 16698
imp 16699 89
+ 3343 292
= 17 16701
imp 16702 89
all 16703
imp 16704 89
imp 16705 89
imp 16700 16706
imp 16707 89
imp 16708 89
imp 16696 16709
imp 16710 89
imp 16711 89
imp 16684 16712
imp 16713 89
imp 16714 89
imp 278 16715
imp 16716 89
imp 16717 89
imp 262 16718
imp 16719 89
imp 16720 89
all 16721
imp 16722 89
imp 16723 89
all 16724
imp 16725 89
imp 16726 89
all 16727
imp 16728 89
imp 16729 89
all 16730
imp 16731 89
= 964 8323
imp 16733 89
all 16734
imp 16735 89
+ 8328 285
= 142 16737
imp 16738 89
all 16739
imp 16740 89
imp 16741 89
imp 16736 16742
imp 16743 89
imp 16744 10875
imp 16745 89
imp 16746 89
imp 8319 16747
imp 16748 89
imp 16749 89
imp 278 16750
imp 16751 89
imp 16752 89
imp 262 16753
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
all 16762
imp 16763 89
imp 16764 89
all 16765
imp 16766 89
imp 16767 1639
imp 16732 16768
imp 16680 16769
all 16770
= 1436 1504
imp 16772 89
all 16773
imp 16774 89
imp 3439 6082
all 16776
all 16777
all 16778
= 3064 3447
imp 16780 89
all 16781
imp 16782 89
+ 3452 318
= 142 16784
imp 16785 89
all 16786
imp 16787 89
imp 16788 89
imp 16783 16789
imp 16790 89
= 1449 3462
imp 16792 89
all 16793
imp 16794 89
+ 3467 292
= 17 16796
imp 16797 89
all 16798
imp 16799 89
imp 16800 89
imp 16795 16801
imp 16802 89
imp 16803 89
imp 16791 16804
imp 16805 89
imp 16806 89
imp 16779 16807
imp 16808 89
imp 16809 89
imp 278 16810
imp 16811 89
imp 16812 89
imp 262 16813
imp 16814 89
imp 16815 89
all 16816
imp 16817 89
imp 16818 89
all 16819
imp 16820 89
imp 16821 89
all 16822
imp 16823 89
imp 16824 89
all 16825
imp 16826 89
= 964 8388
imp 16828 89
all 16829
imp 16830 89
+ 8393 285
= 142 16832
imp 16833 89
all 16834
imp 16835 89
imp 16836 89
imp 16831 16837
imp 16838 89
= 981 8403
imp 16840 89
all 16841
imp 16842 89
+ 8408 308
= 17 16844
imp 16845 89
all 16846
imp 16847 89
imp 16848 89
imp 16843 16849
imp 16850 89
imp 16851 89
imp 16839 16852
imp 16853 89
imp 16854 89
imp 8384 16855
imp 16856 89
imp 16857 89
imp 278 16858
imp 16859 89
imp 16860 89
imp 262 16861
imp 16862 89
imp 16863 89
all 16864
imp 16865 89
imp 16866 89
all 16867
imp 16868 89
imp 16869 89
all 16870
imp 16871 89
imp 16872 89
all 16873
imp 16874 89
= 981 17
imp 16876 89
all 16877
imp 16878 89
imp 16879 1637
imp 16880 89
imp 16875 16881
imp 16827 16882
imp 16775 16883
all 16884
all 16885
= 3064 2111
imp 16887 89
all 16888
imp 16889 89
imp 3581 6283
all 16891
all 16892
all 16893
= 1436 3589
imp 16895 89
all 16896
imp 16897 89
+ 3594 320
= 142 16899
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
imp 16898 16904
imp 16905 89
imp 16906 3618
imp 16907 89
imp 16908 89
imp 16894 16909
imp 16910 89
imp 16911 89
imp 278 16912
imp 16913 89
imp 16914 89
imp 262 16915
imp 16916 89
imp 16917 89
all 16918
imp 16919 89
imp 16920 89
all 16921
imp 16922 89
imp 16923 89
all 16924
imp 16925 89
imp 16926 89
all 16927
imp 16928 89
= 964 8533
imp 16930 89
all 16931
imp 16932 89
+ 8538 285
= 142 16934
imp 16935 89
all 16936
imp 16937 89
imp 16938 89
imp 16933 16939
imp 16940 89
= 981 8548
imp 16942 89
all 16943
imp 16944 89
+ 8553 308
= 17 16946
imp 16947 89
all 16948
imp 16949 89
imp 16950 89
imp 16945 16951
imp 16952 89
imp 16953 89
imp 16941 16954
imp 16955 89
imp 16956 89
imp 8529 16957
imp 16958 89
imp 16959 89
imp 278 16960
imp 16961 89
imp 16962 89
imp 262 16963
imp 16964 89
imp 16965 89
all 16966
imp 16967 89
imp 16968 89
all 16969
imp 16970 89
imp 16971 89
all 16972
imp 16973 89
imp 16974 89
all 16975
imp 16976 89
imp 16977 1639
imp 16929 16978
imp 16890 16979
all 16980
all 16981
all 16982
= 981 2109
imp 16984 89
all 16985
imp 16986 89
imp 1174 6466
all 16988
all 16989
all 16990
imp 16991 1465
imp 16992 89
imp 16993 89
imp 278 16994
imp 16995 89
imp 16996 89
imp 262 16997
imp 16998 89
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
all 17003
imp 17004 89
imp 17005 89
all 17006
imp 17007 89
imp 17008 89
all 17009
imp 17010 89
= 964 8679
imp 17012 89
all 17013
imp 17014 89
+ 8684 285
= 142 17016
imp 17017 89
all 17018
imp 17019 89
imp 17020 89
imp 17015 17021
imp 17022 89
= 981 8694
imp 17024 89
all 17025
imp 17026 89
+ 8699 308
= 17 17028
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
imp 17027 17033
imp 17034 89
imp 17035 89
imp 17023 17036
imp 17037 89
imp 17038 89
imp 8675 17039
imp 17040 89
imp 17041 89
imp 278 17042
imp 17043 89
imp 17044 89
imp 262 17045
imp 17046 89
imp 17047 89
all 17048
imp 17049 89
imp 17050 89
all 17051
imp 17052 89
imp 17053 89
all 17054
imp 17055 89
imp 17056 89
all 17057
imp 17058 89
imp 17059 1639
imp 17011 17060
imp 16987 17061
all 17062
all 17063
all 17064
all 17065
imp 1174 6624
all 17067
all 17068
all 17069
imp 17070 1465
imp 17071 89
imp 17072 89
imp 278 17073
imp 17074 89
imp 17075 89
imp 262 17076
imp 17077 89
imp 17078 89
all 17079
imp 17080 89
imp 17081 89
all 17082
imp 17083 89
imp 17084 89
all 17085
imp 17086 89
imp 17087 89
all 17088
imp 17089 89
imp 1570 6624
all 17091
all 17092
all 17093
imp 17094 1608
imp 17095 89
imp 17096 89
imp 278 17097
imp 17098 89
imp 17099 89
imp 262 17100
imp 17101 89
imp 17102 89
all 17103
imp 17104 89
imp 17105 89
all 17106
imp 17107 89
imp 17108 89
all 17109
imp 17110 89
imp 17111 89
all 17112
imp 17113 89
imp 17114 1639
imp 17090 17115
imp 1503 17116
all 17117
all 17118
all 17119
all 17120
all 17121
+ 6695 1506
s 17123
+ 17124 1
= 17125 327
imp 17126 89
all 17127
imp 17128 89
+ 332 17123
= 292 17130
imp 17131 89
all 17132
imp 17133 89
imp 17134 89
imp 17129 17135
imp 17136 89
imp 17137 6728
imp 17138 89
imp 317 17139
imp 301 17140
imp 1174 17141
all 17142
all 17143
all 17144
imp 17145 1465
imp 17146 89
imp 17147 89
imp 278 17148
imp 17149 89
imp 17150 89
imp 262 17151
imp 17152 89
imp 17153 89
all 17154
imp 17155 89
imp 17156 89
all 17157
imp 17158 89
imp 17159 89
all 17160
imp 17161 89
imp 17162 89
all 17163
imp 17164 89
imp 1570 17141
all 17166
all 17167
all 17168
imp 17169 1608
imp 17170 89
imp 17171 89
imp 278 17172
imp 17173 89
imp 17174 89
imp 262 17175
imp 17176 89
imp 17177 89
all 17178
imp 17179 89
imp 17180 89
all 17181
imp 17182 89
imp 17183 89
all 17184
imp 17185 89
imp 17186 89
all 17187
imp 17188 89
imp 17189 1639
imp 17165 17190
imp 1503 17191
all 17192
all 17193
all 17194
all 17195
all 17196
all 17197
imp 4145 17198
spec 1650 1177 3262
spec 17199 919 17200
mp 4042 17201 3262
spec 17122 921 17202
spec 17066 142 17203
spec 16983 5 17204
spec 16886 1 17205
spec 16771 318 17206
spec 16676 320 17207
mp 16576 17208 3262
mp 4132 17209 3262
mp 16572 17210 3262
mp 16506 3262 3262
intro 17212
intro 17213
mp 16524 17211 17214
intro 17215
dne 17216
mp 16506 16522 17217
= 3694 5
imp 17219 89
all 17220
imp 17221 89
= 3871 5
imp 17223 89
all 17224
imp 17225 89
imp 207 16510
imp 17226 17227
spec 1658 320 3262
spec 17228 1 17229
= 3694 1413
imp 17231 89
all 17232
imp 17233 89
imp 17234 17222
imp 17222 17234
imp 17236 89
imp 17235 17237
imp 544 2050
imp 4564 17239
all 17240
imp 2015 2050
imp 446 17242
all 17243
imp 14406 446
imp 446 14406
imp 17246 89
imp 17245 17247
imp 17248 89
imp 17244 17249
imp 446 14393
all 17251
= 59 2242
imp 17253 89
all 17254
imp 17255 89
imp 17256 446
imp 446 17256
imp 17258 89
imp 17257 17259
imp 17260 89
imp 17252 17261
all 17262
spec 2100 127 3262
spec 17263 1 17264
spec 17250 320 17265
imp 670 17239
all 17267
= 3694 127
imp 17269 89
all 17270
imp 17271 89
= 3871 142
imp 17273 89
all 17274
imp 17275 89
imp 544 2051
all 17277
imp 4613 2051
all 17279
imp 17278 17280
imp 17276 17281
= 4021 17
imp 17283 89
all 17284
imp 17285 89
= 59 919
imp 17287 89
all 17288
imp 17289 89
imp 17290 2051
all 17291
imp 2053 17292
imp 17286 17293
all 17294
spec 2107 320 3262
spec 17295 17 17296
spec 17282 127 17297
= 1436 5655
imp 17299 89
all 17300
imp 17301 89
+ 5660 320
= 142 17303
imp 17304 89
all 17305
imp 17306 89
imp 17307 89
imp 17302 17308
imp 17309 89
= 1449 5670
imp 17311 89
all 17312
imp 17313 89
+ 5675 292
= 17 17315
imp 17316 89
all 17317
imp 17318 89
imp 17319 89
imp 17314 17320
imp 17321 89
imp 17322 89
imp 17310 17323
imp 17324 89
imp 17325 89
imp 5651 17326
imp 17327 89
imp 17328 89
imp 278 17329
imp 17330 89
imp 17331 89
imp 262 17332
imp 17333 89
imp 17334 89
all 17335
imp 17336 89
imp 17337 89
all 17338
imp 17339 89
imp 17340 89
all 17341
imp 17342 89
imp 17343 89
all 17344
imp 17345 89
= 3064 5773
imp 17347 89
all 17348
imp 17349 89
+ 5778 318
= 142 17351
imp 17352 89
all 17353
imp 17354 89
imp 17355 89
imp 17350 17356
imp 17357 89
= 981 5788
imp 17359 89
all 17360
imp 17361 89
+ 5793 308
= 17 17363
imp 17364 89
all 17365
imp 17366 89
imp 17367 89
imp 17362 17368
imp 17369 89
imp 17370 89
imp 17358 17371
imp 17372 89
imp 17373 89
imp 5770 17374
imp 17375 89
imp 17376 89
imp 278 17377
imp 17378 89
imp 17379 89
imp 262 17380
imp 17381 89
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
all 17386
imp 17387 89
imp 17388 89
all 17389
imp 17390 89
imp 17391 89
all 17392
imp 17393 89
imp 17394 17226
= 964 5919
imp 17396 89
all 17397
imp 17398 89
+ 5924 285
= 142 17400
imp 17401 89
all 17402
imp 17403 89
imp 17404 89
imp 17399 17405
imp 17406 89
= 981 5934
imp 17408 89
all 17409
imp 17410 89
+ 5939 308
= 17 17412
imp 17413 89
all 17414
imp 17415 89
imp 17416 89
imp 17411 17417
imp 17418 89
imp 17419 89
imp 17407 17420
imp 17421 89
imp 17422 89
imp 5915 17423
imp 17424 89
imp 17425 89
imp 278 17426
imp 17427 89
imp 17428 89
imp 262 17429
imp 17430 89
imp 17431 89
all 17432
imp 17433 89
imp 17434 89
all 17435
imp 17436 89
imp 17437 89
all 17438
imp 17439 89
imp 17440 89
all 17441
imp 17442 89
= 4021 5
imp 17444 89
all 17445
imp 17446 89
imp 17443 17447
all 17448
= 280 6629
imp 17450 89
all 17451
imp 17452 89
imp 17453 6082
all 17454
all 17455
all 17456
* 3721 292
s 17458
* 17459 127
s 17460
= 964 17461
imp 17462 89
all 17463
imp 17464 89
* 1 17461
+ 17466 285
= 142 17467
imp 17468 89
all 17469
imp 17470 89
imp 17471 89
imp 17465 17472
imp 17473 89
* 17459 5
s 17475
= 981 17476
imp 17477 89
all 17478
imp 17479 89
* 1 17476
+ 17481 308
= 17 17482
imp 17483 89
all 17484
imp 17485 89
imp 17486 89
imp 17480 17487
imp 17488 89
imp 17489 89
imp 17474 17490
imp 17491 89
imp 17492 89
imp 17457 17493
imp 17494 89
imp 17495 89
imp 278 17496
imp 17497 89
imp 17498 89
imp 262 17499
imp 17500 89
imp 17501 89
all 17502
imp 17503 89
imp 17504 89
all 17505
imp 17506 89
imp 17507 89
all 17508
imp 17509 89
imp 17510 89
all 17511
imp 17512 89
= 11268 5
imp 17514 89
all 17515
imp 17516 89
imp 17513 17517
all 17518
all 17519
* 4876 914
= 280 17521
imp 17522 89
all 17523
imp 17524 89
imp 17525 6283
all 17526
all 17527
all 17528
* 3899 292
s 17530
* 17531 127
s 17532
= 964 17533
imp 17534 89
all 17535
imp 17536 89
* 1 17533
+ 17538 285
= 142 17539
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
imp 17537 17544
imp 17545 89
* 17531 5
s 17547
= 981 17548
imp 17549 89
all 17550
imp 17551 89
* 1 17548
+ 17553 308
= 17 17554
imp 17555 89
all 17556
imp 17557 89
imp 17558 89
imp 17552 17559
imp 17560 89
imp 17561 89
imp 17546 17562
imp 17563 89
imp 17564 89
imp 17529 17565
imp 17566 89
imp 17567 89
imp 278 17568
imp 17569 89
imp 17570 89
imp 262 17571
imp 17572 89
imp 17573 89
all 17574
imp 17575 89
imp 17576 89
all 17577
imp 17578 89
imp 17579 89
all 17580
imp 17581 89
imp 17582 89
all 17583
imp 17584 89
imp 17585 2335
all 17586
all 17587
all 17588
imp 16666 17589
* 6044 914
= 280 17591
imp 17592 89
all 17593
imp 17594 89
imp 17595 6466
all 17596
all 17597
all 17598
* 4046 292
s 17600
* 17601 127
s 17602
= 964 17603
imp 17604 89
all 17605
imp 17606 89
* 1 17603
+ 17608 285
= 142 17609
imp 17610 89
all 17611
imp 17612 89
imp 17613 89
imp 17607 17614
imp 17615 89
* 17601 5
s 17617
= 981 17618
imp 17619 89
all 17620
imp 17621 89
* 1 17618
+ 17623 308
= 17 17624
imp 17625 89
all 17626
imp 17627 89
imp 17628 89
imp 17622 17629
imp 17630 89
imp 17631 89
imp 17616 17632
imp 17633 89
imp 17634 89
imp 17599 17635
imp 17636 89
imp 17637 89
imp 278 17638
imp 17639 89
imp 17640 89
imp 262 17641
imp 17642 89
imp 17643 89
all 17644
imp 17645 89
imp 17646 89
all 17647
imp 17648 89
imp 17649 89
all 17650
imp 17651 89
imp 17652 89
all 17653
imp 17654 89
imp 17655 2335
all 17656
all 17657
all 17658
imp 16767 17659
all 17660
imp 918 6082
all 17662
all 17663
all 17664
imp 17665 1000
imp 17666 89
imp 17667 89
imp 278 17668
imp 17669 89
imp 17670 89
imp 262 17671
imp 17672 89
imp 17673 89
all 17674
imp 17675 89
imp 17676 89
all 17677
imp 17678 89
imp 17679 89
all 17680
imp 17681 89
imp 17682 89
all 17683
imp 17684 89
imp 2271 6624
all 17686
all 17687
all 17688
imp 17689 2311
imp 17690 89
imp 17691 89
imp 278 17692
imp 17693 89
imp 17694 89
imp 262 17695
imp 17696 89
imp 17697 89
all 17698
imp 17699 89
imp 17700 89
all 17701
imp 17702 89
imp 17703 89
all 17704
imp 17705 89
imp 17706 89
all 17707
imp 17708 89
imp 17709 2335
all 17710
all 17711
all 17712
imp 17685 17713
all 17714
all 17715
+ 6246 922
s 17717
+ 17718 1
= 17719 327
imp 17720 89
all 17721
imp 17722 89
+ 332 17717
= 292 17724
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
imp 17723 17729
imp 17730 89
imp 17731 6279
imp 17732 89
imp 317 17733
imp 301 17734
imp 918 17735
all 17736
all 17737
all 17738
imp 17739 1000
imp 17740 89
imp 17741 89
imp 278 17742
imp 17743 89
imp 17744 89
imp 262 17745
imp 17746 89
imp 17747 89
all 17748
imp 17749 89
imp 17750 89
all 17751
imp 17752 89
imp 17753 89
all 17754
imp 17755 89
imp 17756 89
all 17757
imp 17758 89
imp 2271 17141
all 17760
all 17761
all 17762
imp 17763 2311
imp 17764 89
imp 17765 89
imp 278 17766
imp 17767 89
imp 17768 89
imp 262 17769
imp 17770 89
imp 17771 89
all 17772
imp 17773 89
imp 17774 89
all 17775
imp 17776 89
imp 17777 89
all 17778
imp 17779 89
imp 17780 89
all 17781
imp 17782 89
imp 17783 2335
all 17784
all 17785
all 17786
imp 17759 17787
all 17788
all 17789
all 17790
spec 2344 1177 3262
spec 17791 919 17792
spec 17716 921 17793
spec 17661 318 17794
spec 17590 320 17795
mp 16572 17796 3262
spec 17520 308 17797
spec 17449 127 17798
spec 17395 17 17799
mp 17346 17800 3262
mp 17272 17298 17801
imp 544 2090
all 17803
imp 2015 2051
all 17805
imp 17806 17244
spec 2347 127 3262
spec 17807 17 17808
imp 17394 17806
imp 17443 2053
all 17811
imp 17685 2053
all 17813
all 17814
* 921 308
= 4146 2387
imp 17759 2053
all 17818
all 17819
all 17820
imp 17817 17821
spec 2404 1177 3262
spec 17822 919 17823
mp 4045 17824 3262
spec 17815 17816 17825
spec 17812 127 17826
spec 17810 17 17827
mp 17346 17828 3262
mp 17804 17809 17829
mp 17268 17802 17830
mp 17241 17266 17831
mp 17235 3262 3262
intro 17833
intro 17834
mp 17238 17832 17835
intro 17836
dne 17837
+ 525 1413
= 3694 17839
imp 17840 89
all 17841
imp 17842 89
= 3694 525
imp 17844 89
all 17845
imp 17846 89
= 3871 1894
imp 17848 89
all 17849
imp 17850 89
+ 1894 5
= 3871 17852
imp 17853 89
all 17854
imp 17855 89
imp 17856 17226
imp 17851 17857
= 4021 18
imp 17859 89
all 17860
imp 17861 89
imp 17862 17447
imp 17286 17863
all 17864
spec 1748 320 3262
spec 17865 69 17866
spec 17858 416 17867
= 3871 1413
imp 17869 89
all 17870
imp 17871 89
imp 17276 17872
= 4021 69
imp 17874 89
all 17875
imp 17876 89
imp 17286 17877
all 17878
spec 427 320 3262
spec 17879 17 17880
spec 17873 5 17881
mp 17272 17882 17801
mp 17847 17868 17883
+ 416 69
+ 69 416
+ 1413 525
= 17887 1
+ 2375 12732
= 1 17839
= 17839 1
+ 12732 2375
+ 2034 1
+ 1 2034
= 17893 17894
spec 15 12732 3262
spec 17895 2375 17896
+ 12732 416
+ 2034 1413
= 17899 17893
refl 17898
law 17901
subst 17900 416 2375 5135 17902
+ 1 1413
= 17839 17904
refl 17886
law 17906
subst 17905 69 12732 12742 17907
subst 17891 17898 17892 17903 17908
subst 17891 17892 17889 17897 17909
subst 17890 17886 17889 17910 17907
+ 2375 69
+ 5087 525
+ 5087 1
= 17913 17914
refl 17912
law 17916
subst 17915 69 12732 12742 17917
+ 1 525
= 17887 17919
refl 17885
law 17921
subst 17920 416 2375 5135 17922
subst 17888 17912 17889 17918 17923
subst 17888 17889 17886 17911 17924
* 10257 1
+ 163 17926
= 292 17927
= 285 17885
imp 17929 89
imp 17928 17930
+ 5643 919
= 280 17932
imp 17933 89
all 17934
imp 17935 89
imp 17936 4084
all 17937
all 17938
all 17939
+ 5652 318
s 17941
* 17942 127
s 17943
= 4664 17944
imp 17945 89
all 17946
imp 17947 89
* 1 17944
+ 17949 919
= 142 17950
imp 17951 89
all 17952
imp 17953 89
imp 17954 89
imp 17948 17955
imp 17956 89
* 17942 5
s 17958
= 3586 17959
imp 17960 89
all 17961
imp 17962 89
* 1 17959
+ 17964 921
= 17 17965
imp 17966 89
all 17967
imp 17968 89
imp 17969 89
imp 17963 17970
imp 17971 89
imp 17972 89
imp 17957 17973
imp 17974 89
imp 17975 89
imp 17940 17976
imp 17977 89
imp 17978 89
imp 278 17979
imp 17980 89
imp 17981 89
imp 262 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
imp 17987 89
all 17988
imp 17989 89
imp 17990 89
all 17991
imp 17992 89
imp 17993 89
all 17994
imp 17995 89
+ 5762 1177
= 280 17997
imp 17998 89
all 17999
imp 18000 89
imp 18001 4847
all 18002
all 18003
all 18004
+ 5441 914
s 18006
* 18007 127
s 18008
= 4713 18009
imp 18010 89
all 18011
imp 18012 89
* 1 18009
+ 18014 1177
= 142 18015
imp 18016 89
all 18017
imp 18018 89
imp 18019 89
imp 18013 18020
imp 18021 89
* 18007 5
s 18023
= 981 18024
imp 18025 89
all 18026
imp 18027 89
* 1 18024
+ 18029 308
= 17 18030
imp 18031 89
all 18032
imp 18033 89
imp 18034 89
imp 18028 18035
imp 18036 89
imp 18037 89
imp 18022 18038
imp 18039 89
imp 18040 89
imp 18005 18041
imp 18042 89
imp 18043 89
imp 278 18044
imp 18045 89
imp 18046 89
imp 262 18047
imp 18048 89
imp 18049 89
all 18050
imp 18051 89
imp 18052 89
all 18053
imp 18054 89
imp 18055 89
all 18056
imp 18057 89
imp 18058 89
all 18059
imp 18060 89
* 11053 5
+ 161 18062
= 320 18063
= 1 17887
imp 18065 89
imp 18064 18066
imp 18067 89
imp 18061 18068
imp 16620 18069
+ 5887 1175
= 280 18071
imp 18072 89
all 18073
imp 18074 89
imp 18075 5911
all 18076
all 18077
all 18078
+ 5506 921
s 18080
* 18081 127
s 18082
= 964 18083
imp 18084 89
all 18085
imp 18086 89
* 1 18083
+ 18088 285
= 142 18089
imp 18090 89
all 18091
imp 18092 89
imp 18093 89
imp 18087 18094
imp 18095 89
* 18081 5
s 18097
= 981 18098
imp 18099 89
all 18100
imp 18101 89
* 1 18098
+ 18103 308
= 17 18104
imp 18105 89
all 18106
imp 18107 89
imp 18108 89
imp 18102 18109
imp 18110 89
imp 18111 89
imp 18096 18112
imp 18113 89
imp 18114 89
imp 18079 18115
imp 18116 89
imp 18117 89
imp 278 18118
imp 18119 89
imp 18120 89
imp 262 18121
imp 18122 89
imp 18123 89
all 18124
imp 18125 89
imp 18126 89
all 18127
imp 18128 89
imp 18129 89
all 18130
imp 18131 89
imp 18132 89
all 18133
imp 18134 89
* 1175 142
* 18136 17
+ 2243 18137
= 5 18138
+ 2999 1894
= 1 18140
imp 18141 89
imp 18139 18142
imp 18143 89
imp 18135 18144
imp 16732 18145
all 18146
+ 6039 1504
= 280 18148
imp 18149 89
all 18150
imp 18151 89
imp 18152 6082
all 18153
all 18154
all 18155
s 17932
* 18157 127
s 18158
= 964 18159
imp 18160 89
all 18161
imp 18162 89
* 1 18159
+ 18164 285
= 142 18165
imp 18166 89
all 18167
imp 18168 89
imp 18169 89
imp 18163 18170
imp 18171 89
* 18157 5
s 18173
= 981 18174
imp 18175 89
all 18176
imp 18177 89
* 1 18174
+ 18179 308
= 17 18180
imp 18181 89
all 18182
imp 18183 89
imp 18184 89
imp 18178 18185
imp 18186 89
imp 18187 89
imp 18172 18188
imp 18189 89
imp 18190 89
imp 18156 18191
imp 18192 89
imp 18193 89
imp 278 18194
imp 18195 89
imp 18196 89
imp 262 18197
imp 18198 89
imp 18199 89
all 18200
imp 18201 89
imp 18202 89
all 18203
imp 18204 89
imp 18205 89
all 18206
imp 18207 89
imp 18208 89
all 18209
imp 18210 89
* 1504 308
* 18212 17
+ 12451 18213
= 5 18214
+ 2242 12454
= 1 18216
imp 18217 89
imp 18215 18218
imp 18219 89
imp 18211 18220
imp 16827 18221
all 18222
all 18223
* 4876 2109
+ 18225 2111
= 280 18226
imp 18227 89
all 18228
imp 18229 89
imp 18230 6283
all 18231
all 18232
all 18233
s 17997
* 18235 127
s 18236
= 964 18237
imp 18238 89
all 18239
imp 18240 89
* 1 18237
+ 18242 285
= 142 18243
imp 18244 89
all 18245
imp 18246 89
imp 18247 89
imp 18241 18248
imp 18249 89
* 18235 5
s 18251
= 981 18252
imp 18253 89
all 18254
imp 18255 89
* 1 18252
+ 18257 308
= 17 18258
imp 18259 89
all 18260
imp 18261 89
imp 18262 89
imp 18256 18263
imp 18264 89
imp 18265 89
imp 18250 18266
imp 18267 89
imp 18268 89
imp 18234 18269
imp 18270 89
imp 18271 89
imp 278 18272
imp 18273 89
imp 18274 89
imp 262 18275
imp 18276 89
imp 18277 89
all 18278
imp 18279 89
imp 18280 89
all 18281
imp 18282 89
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
all 18287
imp 18288 89
* 2111 285
* 18290 17
+ 8945 18291
= 5 18292
+ 3214 2238
= 1 18294
imp 18295 89
imp 18293 18296
imp 18297 89
imp 18289 18298
imp 16929 18299
all 18300
all 18301
all 18302
* 6044 3021
+ 18304 919
= 280 18305
imp 18306 89
all 18307
imp 18308 89
imp 18309 6466
all 18310
all 18311
all 18312
+ 5887 318
s 18314
* 18315 127
s 18316
= 964 18317
imp 18318 89
all 18319
imp 18320 89
* 1 18317
+ 18322 285
= 142 18323
imp 18324 89
all 18325
imp 18326 89
imp 18327 89
imp 18321 18328
imp 18329 89
* 18315 5
s 18331
= 981 18332
imp 18333 89
all 18334
imp 18335 89
* 1 18332
+ 18337 308
= 17 18338
imp 18339 89
all 18340
imp 18341 89
imp 18342 89
imp 18336 18343
imp 18344 89
imp 18345 89
imp 18330 18346
imp 18347 89
imp 18348 89
imp 18313 18349
imp 18350 89
imp 18351 89
imp 278 18352
imp 18353 89
imp 18354 89
imp 262 18355
imp 18356 89
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
all 18361
imp 18362 89
imp 18363 89
all 18364
imp 18365 89
imp 18366 89
all 18367
imp 18368 89
* 2109 292
* 18370 17
+ 8940 18371
= 5 18372
imp 18373 8948
imp 18374 89
imp 18369 18375
imp 17011 18376
all 18377
all 18378
all 18379
all 18380
* 6245 3721
+ 18382 919
= 280 18383
imp 18384 89
all 18385
imp 18386 89
imp 18387 6624
all 18388
all 18389
all 18390
+ 6039 318
s 18392
* 18393 127
s 18394
= 964 18395
imp 18396 89
all 18397
imp 18398 89
* 1 18395
+ 18400 285
= 142 18401
imp 18402 89
all 18403
imp 18404 89
imp 18405 89
imp 18399 18406
imp 18407 89
* 18393 5
s 18409
= 981 18410
imp 18411 89
all 18412
imp 18413 89
* 1 18410
+ 18415 308
= 17 18416
imp 18417 89
all 18418
imp 18419 89
imp 18420 89
imp 18414 18421
imp 18422 89
imp 18423 89
imp 18408 18424
imp 18425 89
imp 18426 89
imp 18391 18427
imp 18428 89
imp 18429 89
imp 278 18430
imp 18431 89
imp 18432 89
imp 262 18433
imp 18434 89
imp 18435 89
all 18436
imp 18437 89
imp 18438 89
all 18439
imp 18440 89
imp 18441 89
all 18442
imp 18443 89
imp 18444 89
all 18445
imp 18446 89
* 3021 308
* 18448 17
+ 4453 18449
= 5 18450
+ 4973 2243
= 1 18452
imp 18453 89
imp 18451 18454
imp 18455 89
imp 18447 18456
imp 17090 18457
all 18458
all 18459
all 18460
all 18461
all 18462
imp 17394 18463
* 6428 3899
+ 18465 919
= 280 18466
imp 18467 89
all 18468
imp 18469 89
imp 18470 6732
all 18471
all 18472
all 18473
+ 18225 318
s 18475
* 18476 127
s 18477
= 964 18478
imp 18479 89
all 18480
imp 18481 89
* 1 18478
+ 18483 285
= 142 18484
imp 18485 89
all 18486
imp 18487 89
imp 18488 89
imp 18482 18489
imp 18490 89
* 18476 5
s 18492
= 981 18493
imp 18494 89
all 18495
imp 18496 89
* 1 18493
+ 18498 308
= 17 18499
imp 18500 89
all 18501
imp 18502 89
imp 18503 89
imp 18497 18504
imp 18505 89
imp 18506 89
imp 18491 18507
imp 18508 89
imp 18509 89
imp 18474 18510
imp 18511 89
imp 18512 89
imp 278 18513
imp 18514 89
imp 18515 89
imp 262 18516
imp 18517 89
imp 18518 89
all 18519
imp 18520 89
imp 18521 89
all 18522
imp 18523 89
imp 18524 89
all 18525
imp 18526 89
imp 18527 89
all 18528
imp 18529 89
* 3721 308
* 18531 17
+ 2238 18532
= 5 18533
imp 18534 2246
imp 18535 89
imp 18530 18536
imp 8979 18537
all 18538
all 18539
all 18540
all 18541
all 18542
imp 17443 18543
all 18544
imp 2177 9206
all 18546
all 18547
all 18548
imp 18549 2217
imp 18550 89
imp 18551 89
imp 278 18552
imp 18553 89
imp 18554 89
imp 262 18555
imp 18556 89
imp 18557 89
all 18558
imp 18559 89
imp 18560 89
all 18561
imp 18562 89
imp 18563 89
all 18564
imp 18565 89
imp 18566 89
all 18567
imp 18568 89
+ 2238 9299
= 5 18570
imp 18571 2246
imp 18572 89
imp 18569 18573
imp 9230 18574
all 18575
all 18576
all 18577
all 18578
all 18579
imp 17685 18580
all 18581
all 18582
+ 9379 2112
s 18584
+ 18585 1
= 18586 327
imp 18587 89
all 18588
imp 18589 89
+ 332 18584
= 292 18591
imp 18592 89
all 18593
imp 18594 89
imp 18595 89
imp 18590 18596
imp 18597 89
imp 18598 9412
imp 18599 89
imp 317 18600
imp 301 18601
imp 1174 18602
all 18603
all 18604
all 18605
imp 18606 1465
imp 18607 89
imp 18608 89
imp 278 18609
imp 18610 89
imp 18611 89
imp 262 18612
imp 18613 89
imp 18614 89
all 18615
imp 18616 89
imp 18617 89
all 18618
imp 18619 89
imp 18620 89
all 18621
imp 18622 89
imp 18623 89
all 18624
imp 18625 89
imp 2177 18602
all 18627
all 18628
all 18629
imp 18630 2217
imp 18631 89
imp 18632 89
imp 278 18633
imp 18634 89
imp 18635 89
imp 262 18636
imp 18637 89
imp 18638 89
all 18639
imp 18640 89
imp 18641 89
all 18642
imp 18643 89
imp 18644 89
all 18645
imp 18646 89
imp 18647 89
all 18648
imp 18649 89
imp 18650 2248
imp 18626 18651
all 18652
all 18653
all 18654
all 18655
all 18656
imp 17759 18657
all 18658
all 18659
all 18660
spec 2260 1177 3262
spec 18661 919 18662
spec 18583 17816 18663
spec 18545 127 18664
spec 18464 17 18665
mp 17346 18666 3262
spec 18381 142 18667
spec 18303 5 18668
spec 18224 1 18669
spec 18147 292 18670
spec 18070 285 18671
mp 4132 18672 3262
imp 6855 4847
all 18674
all 18675
all 18676
= 4713 6861
imp 18678 89
all 18679
imp 18680 89
+ 6866 1177
= 142 18682
imp 18683 89
all 18684
imp 18685 89
imp 18686 89
imp 18681 18687
imp 18688 89
= 4664 2742
imp 18690 89
all 18691
imp 18692 89
+ 2747 919
= 17 18694
imp 18695 89
all 18696
imp 18697 89
imp 18698 89
imp 18693 18699
imp 18700 89
imp 18701 89
imp 18689 18702
imp 18703 89
imp 18704 89
imp 18677 18705
imp 18706 89
imp 18707 89
imp 278 18708
imp 18709 89
imp 18710 89
imp 262 18711
imp 18712 89
imp 18713 89
all 18714
imp 18715 89
imp 18716 89
all 18717
imp 18718 89
imp 18719 89
all 18720
imp 18721 89
imp 18722 89
all 18723
imp 18724 89
+ 17816 142
* 919 285
+ 18727 308
= 1 18728
refl 18726
law 18730
subst 18729 18726 914 3262 18731
subst 18725 914 18726 18732 3262
mp 17996 18673 18733
mp 17929 3262 3262
intro 18735
intro 18736
mp 17931 18734 18737
intro 18738
dne 18739
subst 17226 285 17885 18740 3262
subst 17226 17885 17886 17925 18741
mp 17843 17884 18742
mp 17234 17838 18743
mp 17222 17230 18744
spec 4993 1 4994
= 5609 5
imp 18747 89
all 18748
imp 18749 89
= 3176 5
imp 18751 89
all 18752
imp 18753 89
imp 18754 407
imp 3172 18755
spec 5018 142 5019
spec 18756 1 18757
= 0 142
imp 18759 89
= 2 308
imp 18761 89
all 18762
imp 18763 89
spec 5029 142 5030
spec 112 142 3262
mp 18764 18765 18766
= 142 0
subst 206 0 142 3262 5036
mp 18768 3262 18769
intro 18770
mp 18760 18767 18771
mp 5605 18758 18772
imp 16584 3394
imp 18774 89
imp 18775 89
imp 278 18776
imp 18777 89
imp 18778 89
imp 262 18779
imp 18780 89
imp 18781 89
all 18782
imp 18783 89
imp 18784 89
all 18785
imp 18786 89
imp 18787 89
all 18788
imp 18789 89
imp 18790 89
all 18791
imp 18792 89
imp 18793 18754
imp 16684 3531
imp 18795 89
imp 18796 89
imp 278 18797
imp 18798 89
imp 18799 89
imp 262 18800
imp 18801 89
imp 18802 89
all 18803
imp 18804 89
imp 18805 89
all 18806
imp 18807 89
imp 18808 89
all 18809
imp 18810 89
imp 18811 89
all 18812
imp 18813 89
= 5846 5
imp 18815 89
all 18816
imp 18817 89
imp 18814 18818
all 18819
imp 17685 136
all 18821
all 18822
imp 17759 136
all 18824
all 18825
all 18826
imp 4145 18827
spec 2411 1177 3262
spec 18828 919 18829
mp 4042 18830 3262
spec 18823 142 18831
spec 18820 5 18832
spec 18794 1 18833
mp 4132 18834 3262
mp 18750 18773 18835
mp 407 18746 18836
subst 13905 1 0 3262 13925
mp 4991 18837 18838
intro 18839
mp 207 18745 18840
mp 16502 17218 18841
mp 195 16498 18842
intro 18843
dne 18844
mp 16497 3262 18845
intro 18846
gen 18847
mp 16470 3262 18848
intro 18849
dne 18850
mp 16493 3262 18851
intro 18852
gen 18853
mp 16473 16489 18854
intro 18855
dne 18856
mp 3875 3262 18857
intro 18858
gen 18859
mp 16382 3262 18860
intro 18861
dne 18862
mp 3698 3262 18863
intro 18864
gen 18865
mp 16385 16468 18866
intro 18867
dne 18868
mp 3560 3262 18869
intro 18870
= 5109 285
spec 3558 5 3262
= 5867 1
+ 5867 1
= 5867 18875
+ 5109 0
+ 5867 0
= 1 18878
= 18878 1
+ 2561 0
add0 2561
law 18882
= 18878 15137
= 3556 15523
spec 66 292 3262
spec 18885 5 18886
refl 18877
law 18888
subst 18884 5109 2561 18887 18889
subst 18880 18881 2561 18883 18890
subst 18879 18877 2561 18891 18889
subst 18874 2561 18877 18892 18887
subst 18876 0 1 18838 18893
subst 18874 16296 285 3262 18894
mp 18872 18873 18895
intro 18896
mp 3560 3262 18897
intro 18898
mp 207 18871 18899
intro 18900
dne 18901
intro 18902
mp 16297 3262 3262
intro 18904
intro 18905
mp 16299 3262 18906
intro 18907
dne 18908
mp 16297 18903 18909
intro 18910
mp 16295 3262 3262
intro 18912
intro 18913
mp 16299 3262 18914
intro 18915
dne 18916
mp 16295 18911 18917
intro 18918
mp 16300 18919 3262
mp 3560 3262 18920
intro 18921
gen 18922
mp 16302 3262 18923
intro 18924
dne 18925
mp 3419 3262 18926
intro 18927
gen 18928
mp 16305 16332 18929
intro 18930
dne 18931
mp 2492 3262 18932
intro 18933
= 3415 5
imp 18935 89
all 18936
imp 18937 89
= 5609 0
imp 18939 89
all 18940
imp 18941 89
spec 1663 142 3262
spec 2353 1 3262
= 127 51
imp 18945 1998
imp 284 1542
all 18947
all 18948
all 18949
= 1436 249
imp 18951 89
all 18952
imp 18953 89
+ 254 320
= 142 18955
imp 18956 89
all 18957
imp 18958 89
imp 18959 89
imp 18954 18960
imp 18961 89
= 1449 265
imp 18963 89
all 18964
imp 18965 89
+ 270 292
= 17 18967
imp 18968 89
all 18969
imp 18970 89
imp 18971 89
imp 18966 18972
imp 18973 89
imp 18974 89
imp 18962 18975
imp 18976 89
imp 18977 89
imp 18950 18978
imp 18979 89
imp 18980 89
imp 278 18981
imp 18982 89
imp 18983 89
imp 262 18984
imp 18985 89
imp 18986 89
all 18987
imp 18988 89
imp 18989 89
all 18990
imp 18991 89
imp 18992 89
all 18993
imp 18994 89
imp 18995 89
all 18996
imp 18997 89
imp 284 3316
all 18999
all 19000
all 19001
imp 7315 1365
imp 19003 89
imp 19004 89
imp 19002 19005
imp 19006 89
imp 19007 89
imp 278 19008
imp 19009 89
imp 19010 89
imp 262 19011
imp 19012 89
imp 19013 89
all 19014
imp 19015 89
imp 19016 89
all 19017
imp 19018 89
imp 19019 89
all 19020
imp 19021 89
imp 19022 89
all 19023
imp 19024 89
imp 7297 207
imp 19026 89
imp 19025 19027
imp 7303 1368
imp 19029 89
imp 19030 89
imp 278 19031
imp 19032 89
imp 19033 89
imp 262 19034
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
imp 19045 89
all 19046
imp 19047 89
imp 19048 1391
all 19049
+ 3022 1300
s 19051
+ 19052 1
= 19053 327
imp 19054 89
all 19055
imp 19056 89
+ 332 19051
= 292 19058
imp 19059 89
all 19060
imp 19061 89
imp 19062 89
imp 19057 19063
imp 19064 89
imp 19065 3055
imp 19066 89
imp 317 19067
imp 301 19068
imp 284 19069
all 19070
all 19071
all 19072
imp 19073 1368
imp 19074 89
imp 19075 89
imp 278 19076
imp 19077 89
imp 19078 89
imp 262 19079
imp 19080 89
imp 19081 89
all 19082
imp 19083 89
imp 19084 89
all 19085
imp 19086 89
imp 19087 89
all 19088
imp 19089 89
imp 19090 89
all 19091
imp 19092 89
imp 19093 1391
all 19094
all 19095
spec 1395 292 3262
spec 19096 285 19097
spec 19050 127 19098
spec 19028 17 19099
imp 6855 3316
all 19101
all 19102
all 19103
= 3064 6861
imp 19105 89
all 19106
imp 19107 89
+ 6866 318
= 142 19109
imp 19110 89
all 19111
imp 19112 89
imp 19113 89
imp 19108 19114
imp 19115 89
= 1436 2742
imp 19117 89
all 19118
imp 19119 89
+ 2747 320
= 17 19121
imp 19122 89
all 19123
imp 19124 89
imp 19125 89
imp 19120 19126
imp 19127 89
imp 19128 89
imp 19116 19129
imp 19130 89
imp 19131 89
imp 19104 19132
imp 19133 89
imp 19134 89
imp 278 19135
imp 19136 89
imp 19137 89
imp 262 19138
imp 19139 89
imp 19140 89
all 19141
imp 19142 89
imp 19143 89
all 19144
imp 19145 89
imp 19146 89
all 19147
imp 19148 89
imp 19149 89
all 19150
imp 19151 89
subst 19152 308 0 3262 3262
mp 18998 19100 19153
mp 1675 3262 3262
intro 19155
intro 19156
mp 18946 19154 19157
intro 19158
dne 19159
subst 446 17 0 19160 3262
mp 2352 18944 19161
imp 3414 18754
imp 3551 18818
all 19164
imp 918 3059
all 19166
all 19167
all 19168
imp 19169 1000
imp 19170 89
imp 19171 89
imp 278 19172
imp 19173 89
imp 19174 89
imp 262 19175
imp 19176 89
imp 19177 89
all 19178
imp 19179 89
imp 19180 89
all 19181
imp 19182 89
imp 19183 89
all 19184
imp 19185 89
imp 19186 89
all 19187
imp 19188 89
imp 19189 136
all 19190
all 19191
+ 3722 922
s 19193
+ 19194 1
= 19195 327
imp 19196 89
all 19197
imp 19198 89
+ 332 19193
= 292 19200
imp 19201 89
all 19202
imp 19203 89
imp 19204 89
imp 19199 19205
imp 19206 89
imp 19207 3755
imp 19208 89
imp 317 19209
imp 301 19210
imp 918 19211
all 19212
all 19213
all 19214
imp 19215 1000
imp 19216 89
imp 19217 89
imp 278 19218
imp 19219 89
imp 19220 89
imp 262 19221
imp 19222 89
imp 19223 89
all 19224
imp 19225 89
imp 19226 89
all 19227
imp 19228 89
imp 19229 89
all 19230
imp 19231 89
imp 19232 89
all 19233
imp 19234 89
imp 19235 136
all 19236
all 19237
all 19238
imp 3272 19239
spec 2411 292 3262
spec 19240 285 19241
mp 2416 19242 3262
spec 19192 142 19243
spec 19165 5 19244
spec 19163 1 19245
mp 2487 19246 3262
subst 18754 1 0 19162 19247
mp 18942 18943 19248
subst 6967 142 0 19249 6976
spec 102 308 3262
subst 18938 0 142 19250 19251
mp 2492 3262 19252
intro 19253
mp 3268 18934 19254
intro 19255
dne 19256
intro 19257
mp 2493 3262 19258
= 1800 17
imp 19260 89
all 19261
imp 19262 89
= 280 5450
imp 19264 89
all 19265
imp 19266 89
imp 19267 3316
all 19268
all 19269
all 19270
s 17816
* 19272 127
s 19273
= 1449 19274
imp 19275 89
all 19276
imp 19277 89
* 1 19274
+ 19279 292
= 142 19280
imp 19281 89
all 19282
imp 19283 89
imp 19284 89
imp 19278 19285
imp 19286 89
* 19272 5
s 19288
= 964 19289
imp 19290 89
all 19291
imp 19292 89
* 1 19289
+ 19294 285
= 17 19295
imp 19296 89
all 19297
imp 19298 89
imp 19299 89
imp 19293 19300
imp 19301 89
imp 19302 89
imp 19287 19303
imp 19304 89
imp 19305 89
imp 19271 19306
imp 19307 89
imp 19308 89
imp 278 19309
imp 19310 89
imp 19311 89
imp 262 19312
imp 19313 89
imp 19314 89
all 19315
imp 19316 89
imp 19317 89
all 19318
imp 19319 89
imp 19320 89
all 19321
imp 19322 89
imp 19323 89
all 19324
imp 19325 89
= 280 5515
imp 19327 89
all 19328
imp 19329 89
imp 19330 2148
all 19331
all 19332
all 19333
s 18727
* 19335 127
s 19336
= 1436 19337
imp 19338 89
all 19339
imp 19340 89
* 1 19337
+ 19342 320
= 142 19343
imp 19344 89
all 19345
imp 19346 89
imp 19347 89
imp 19341 19348
imp 19349 89
* 19335 5
s 19351
= 981 19352
imp 19353 89
all 19354
imp 19355 89
* 1 19352
+ 19357 308
= 17 19358
imp 19359 89
all 19360
imp 19361 89
imp 19362 89
imp 19356 19363
imp 19364 89
imp 19365 89
imp 19350 19366
imp 19367 89
imp 19368 89
imp 19334 19369
imp 19370 89
imp 19371 89
imp 278 19372
imp 19373 89
imp 19374 89
imp 262 19375
imp 19376 89
imp 19377 89
all 19378
imp 19379 89
imp 19380 89
all 19381
imp 19382 89
imp 19383 89
all 19384
imp 19385 89
imp 19386 89
all 19387
imp 19388 89
imp 19389 3555
= 280 5652
imp 19391 89
all 19392
imp 19393 89
imp 19394 3059
all 19395
all 19396
all 19397
* 1177 292
s 19399
* 19400 127
s 19401
= 964 19402
imp 19403 89
all 19404
imp 19405 89
* 1 19402
+ 19407 285
= 142 19408
imp 19409 89
all 19410
imp 19411 89
imp 19412 89
imp 19406 19413
imp 19414 89
* 19400 5
s 19416
= 981 19417
imp 19418 89
all 19419
imp 19420 89
* 1 19417
+ 19422 308
= 17 19423
imp 19424 89
all 19425
imp 19426 89
imp 19427 89
imp 19421 19428
imp 19429 89
imp 19430 89
imp 19415 19431
imp 19432 89
imp 19433 89
imp 19398 19434
imp 19435 89
imp 19436 89
imp 278 19437
imp 19438 89
imp 19439 89
imp 262 19440
imp 19441 89
imp 19442 89
all 19443
imp 19444 89
imp 19445 89
all 19446
imp 19447 89
imp 19448 89
all 19449
imp 19450 89
imp 19451 89
all 19452
imp 19453 89
imp 19454 14441
all 19455
* 2109 914
= 280 19457
imp 19458 89
all 19459
imp 19460 89
imp 19461 3759
all 19462
all 19463
all 19464
* 1175 292
s 19466
* 19467 127
s 19468
= 964 19469
imp 19470 89
all 19471
imp 19472 89
* 1 19469
+ 19474 285
= 142 19475
imp 19476 89
all 19477
imp 19478 89
imp 19479 89
imp 19473 19480
imp 19481 89
* 19467 5
s 19483
= 981 19484
imp 19485 89
all 19486
imp 19487 89
* 1 19484
+ 19489 308
= 17 19490
imp 19491 89
all 19492
imp 19493 89
imp 19494 89
imp 19488 19495
imp 19496 89
imp 19497 89
imp 19482 19498
imp 19499 89
imp 19500 89
imp 19465 19501
imp 19502 89
imp 19503 89
imp 278 19504
imp 19505 89
imp 19506 89
imp 262 19507
imp 19508 89
imp 19509 89
all 19510
imp 19511 89
imp 19512 89
all 19513
imp 19514 89
imp 19515 89
all 19516
imp 19517 89
imp 19518 89
all 19519
imp 19520 89
imp 19521 18938
all 19522
all 19523
imp 3460 3670
imp 19525 89
imp 19526 89
imp 3443 19527
imp 19528 89
imp 19529 89
imp 278 19530
imp 19531 89
imp 19532 89
imp 262 19533
imp 19534 89
imp 19535 89
all 19536
imp 19537 89
imp 19538 89
all 19539
imp 19540 89
imp 19541 89
all 19542
imp 19543 89
imp 19544 89
all 19545
imp 19546 89
* 3021 914
= 280 19548
imp 19549 89
all 19550
imp 19551 89
imp 19552 3937
all 19553
all 19554
all 19555
* 1504 292
s 19557
* 19558 127
s 19559
= 964 19560
imp 19561 89
all 19562
imp 19563 89
* 1 19560
+ 19565 285
= 142 19566
imp 19567 89
all 19568
imp 19569 89
imp 19570 89
imp 19564 19571
imp 19572 89
* 19558 5
s 19574
= 981 19575
imp 19576 89
all 19577
imp 19578 89
* 1 19575
+ 19580 308
= 17 19581
imp 19582 89
all 19583
imp 19584 89
imp 19585 89
imp 19579 19586
imp 19587 89
imp 19588 89
imp 19573 19589
imp 19590 89
imp 19591 89
imp 19556 19592
imp 19593 89
imp 19594 89
imp 278 19595
imp 19596 89
imp 19597 89
imp 262 19598
imp 19599 89
imp 19600 89
all 19601
imp 19602 89
imp 19603 89
all 19604
imp 19605 89
imp 19606 89
all 19607
imp 19608 89
imp 19609 89
all 19610
imp 19611 89
imp 19612 2335
all 19613
all 19614
all 19615
imp 19547 19616
imp 3585 3850
imp 19618 89
imp 19619 89
imp 278 19620
imp 19621 89
imp 19622 89
imp 262 19623
imp 19624 89
imp 19625 89
all 19626
imp 19627 89
imp 19628 89
all 19629
imp 19630 89
imp 19631 89
all 19632
imp 19633 89
imp 19634 89
all 19635
imp 19636 89
* 3721 914
= 280 19638
imp 19639 89
all 19640
imp 19641 89
imp 19642 4084
all 19643
all 19644
all 19645
* 2111 292
s 19647
* 19648 127
s 19649
= 964 19650
imp 19651 89
all 19652
imp 19653 89
* 1 19650
+ 19655 285
= 142 19656
imp 19657 89
all 19658
imp 19659 89
imp 19660 89
imp 19654 19661
imp 19662 89
* 19648 5
s 19664
= 981 19665
imp 19666 89
all 19667
imp 19668 89
* 1 19665
+ 19670 308
= 17 19671
imp 19672 89
all 19673
imp 19674 89
imp 19675 89
imp 19669 19676
imp 19677 89
imp 19678 89
imp 19663 19679
imp 19680 89
imp 19681 89
imp 19646 19682
imp 19683 89
imp 19684 89
imp 278 19685
imp 19686 89
imp 19687 89
imp 262 19688
imp 19689 89
imp 19690 89
all 19691
imp 19692 89
imp 19693 89
all 19694
imp 19695 89
imp 19696 89
all 19697
imp 19698 89
imp 19699 89
all 19700
imp 19701 89
imp 19702 2335
all 19703
all 19704
all 19705
imp 19637 19706
all 19707
imp 918 3759
all 19709
all 19710
all 19711
imp 19712 1000
imp 19713 89
imp 19714 89
imp 278 19715
imp 19716 89
imp 19717 89
imp 262 19718
imp 19719 89
imp 19720 89
all 19721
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
imp 2271 4847
all 19733
all 19734
all 19735
imp 19736 2311
imp 19737 89
imp 19738 89
imp 278 19739
imp 19740 89
imp 19741 89
imp 262 19742
imp 19743 89
imp 19744 89
all 19745
imp 19746 89
imp 19747 89
all 19748
imp 19749 89
imp 19750 89
all 19751
imp 19752 89
imp 19753 89
all 19754
imp 19755 89
imp 19756 2335
all 19757
all 19758
all 19759
imp 19732 19760
all 19761
all 19762
+ 3900 922
s 19764
+ 19765 1
= 19766 327
imp 19767 89
all 19768
imp 19769 89
+ 332 19764
= 292 19771
imp 19772 89
all 19773
imp 19774 89
imp 19775 89
imp 19770 19776
imp 19777 89
imp 19778 3933
imp 19779 89
imp 317 19780
imp 301 19781
imp 918 19782
all 19783
all 19784
all 19785
imp 19786 1000
imp 19787 89
imp 19788 89
imp 278 19789
imp 19790 89
imp 19791 89
imp 262 19792
imp 19793 89
imp 19794 89
all 19795
imp 19796 89
imp 19797 89
all 19798
imp 19799 89
imp 19800 89
all 19801
imp 19802 89
imp 19803 89
all 19804
imp 19805 89
+ 4877 1506
s 19807
+ 19808 1
= 19809 327
imp 19810 89
all 19811
imp 19812 89
+ 332 19807
= 292 19814
imp 19815 89
all 19816
imp 19817 89
imp 19818 89
imp 19813 19819
imp 19820 89
imp 19821 4909
imp 19822 89
imp 317 19823
imp 301 19824
imp 2271 19825
all 19826
all 19827
all 19828
imp 19829 2311
imp 19830 89
imp 19831 89
imp 278 19832
imp 19833 89
imp 19834 89
imp 262 19835
imp 19836 89
imp 19837 89
all 19838
imp 19839 89
imp 19840 89
all 19841
imp 19842 89
imp 19843 89
all 19844
imp 19845 89
imp 19846 89
all 19847
imp 19848 89
imp 19849 2335
all 19850
all 19851
all 19852
imp 19806 19853
all 19854
all 19855
all 19856
spec 2344 320 3262
spec 19857 292 19858
spec 19763 285 19859
spec 19708 142 19860
spec 19617 127 19861
mp 3375 19862 3262
spec 19524 1 19863
spec 19456 17 19864
spec 19390 5 19865
imp 6855 2148
all 19867
all 19868
all 19869
= 1436 6861
imp 19871 89
all 19872
imp 19873 89
+ 6866 320
= 142 19875
imp 19876 89
all 19877
imp 19878 89
imp 19879 89
imp 19874 19880
imp 19881 89
= 1449 2742
imp 19883 89
all 19884
imp 19885 89
+ 2747 292
= 17 19887
imp 19888 89
all 19889
imp 19890 89
imp 19891 89
imp 19886 19892
imp 19893 89
imp 19894 89
imp 19882 19895
imp 19896 89
imp 19897 89
imp 19870 19898
imp 19899 89
imp 19900 89
imp 278 19901
imp 19902 89
imp 19903 89
imp 262 19904
imp 19905 89
imp 19906 89
all 19907
imp 19908 89
imp 19909 89
all 19910
imp 19911 89
imp 19912 89
all 19913
imp 19914 89
imp 19915 89
all 19916
imp 19917 89
= 1 5109
refl 2488
law 19920
subst 19919 2488 308 3262 19921
subst 19918 308 2488 19922 3262
mp 19326 19866 19923
mp 19263 3262 19924
intro 19925
gen 19926
mp 2491 3262 19927
intro 19928
dne 19929
intro 19930
mp 2494 19259 19931
intro 19932
intro 19933
intro 19934
intro 19935
intro 19936
gen 19937
gen 19938
gen 19939
gen 19940
gen 19941
gen 19942
gen 19943
gen 19944
mp 2509 16291 19945
intro 19946
imp 1170 1636
all 19948
all 19949
imp 2408 19950
all 19951
imp 1388 112
all 19953
all 19954
ind 2408
spec 112 1 3262
intro 19957
gen 19958
gen 19959
mp 19955 19956 19960
= 280 3321
imp 19962 89
all 19963
imp 19964 89
* 17 1177
+ 19966 11271
s 19967
+ 19968 1
= 19969 327
imp 19970 89
all 19971
imp 19972 89
+ 332 19967
= 292 19974
imp 19975 89
all 19976
imp 19977 89
imp 19978 89
imp 19973 19979
imp 19980 89
+ 17 4407
s 19982
+ 19983 1
= 19984 346
imp 19985 89
all 19986
imp 19987 89
+ 351 19982
= 308 19989
imp 19990 89
all 19991
imp 19992 89
imp 19993 89
imp 19988 19994
imp 19995 89
imp 19996 89
imp 19981 19997
imp 19998 89
imp 317 19999
imp 301 20000
imp 19965 20001
all 20002
all 20003
all 20004
* 7072 127
s 20006
= 1449 20007
imp 20008 89
all 20009
imp 20010 89
* 1 20007
+ 20012 292
= 142 20013
imp 20014 89
all 20015
imp 20016 89
imp 20017 89
imp 20011 20018
imp 20019 89
imp 20020 7088
imp 20021 89
imp 20022 89
imp 20005 20023
imp 20024 89
imp 20025 89
imp 278 20026
imp 20027 89
imp 20028 89
imp 262 20029
imp 20030 89
imp 20031 89
all 20032
imp 20033 89
imp 20034 89
all 20035
imp 20036 89
imp 20037 89
all 20038
imp 20039 89
imp 20040 89
all 20041
imp 20042 89
+ 2561 2488
= 142 20044
+ 5 5094
= 17 20046
imp 20047 89
imp 20045 20048
imp 20049 89
imp 20050 89
imp 1628 20051
imp 20052 89
imp 20053 89
all 20054
imp 20055 89
imp 20056 89
all 20057
imp 20058 89
imp 20043 20059
= 280 3445
imp 20061 89
all 20062
imp 20063 89
imp 20064 1214
all 20065
all 20066
all 20067
* 15800 127
s 20069
= 964 20070
imp 20071 89
all 20072
imp 20073 89
* 1 20070
+ 20075 285
= 142 20076
imp 20077 89
all 20078
imp 20079 89
imp 20080 89
imp 20074 20081
imp 20082 89
* 15800 5
s 20084
= 981 20085
imp 20086 89
all 20087
imp 20088 89
* 1 20085
+ 20090 308
= 17 20091
imp 20092 89
all 20093
imp 20094 89
imp 20095 89
imp 20089 20096
imp 20097 89
imp 20098 89
imp 20083 20099
imp 20100 89
imp 20101 89
imp 20068 20102
imp 20103 89
imp 20104 89
imp 278 20105
imp 20106 89
imp 20107 89
imp 262 20108
imp 20109 89
imp 20110 89
all 20111
imp 20112 89
imp 20113 89
all 20114
imp 20115 89
imp 20116 89
all 20117
imp 20118 89
imp 20119 89
all 20120
imp 20121 89
imp 3320 3531
imp 20123 89
imp 20124 89
imp 278 20125
imp 20126 89
imp 20127 89
imp 262 20128
imp 20129 89
imp 20130 89
all 20131
imp 20132 89
imp 20133 89
all 20134
imp 20135 89
imp 20136 89
all 20137
imp 20138 89
imp 20139 89
all 20140
imp 20141 89
+ 2722 3415
= 127 20143
+ 5 15523
= 17 20145
imp 20146 89
imp 20144 20147
imp 20148 89
imp 20149 89
imp 20142 20150
imp 20151 89
imp 20152 89
all 20153
imp 20154 89
imp 20155 89
all 20156
imp 20157 89
imp 20122 20158
all 20159
imp 1025 1542
all 20161
all 20162
all 20163
imp 20164 1150
imp 20165 89
imp 20166 89
imp 278 20167
imp 20168 89
imp 20169 89
imp 262 20170
imp 20171 89
imp 20172 89
all 20173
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
imp 2152 1253
imp 20185 89
imp 20186 89
imp 278 20187
imp 20188 89
imp 20189 89
imp 262 20190
imp 20191 89
imp 20192 89
all 20193
imp 20194 89
imp 20195 89
all 20196
imp 20197 89
imp 20198 89
all 20199
imp 20200 89
imp 20201 89
all 20202
imp 20203 89
+ 341 3556
= 127 20205
* 1 318
+ 5 20207
= 17 20208
imp 20209 89
imp 20206 20210
imp 20211 89
imp 20212 89
imp 20204 20213
imp 20214 89
imp 20215 89
all 20216
imp 20217 89
imp 20218 89
all 20219
imp 20220 89
imp 20184 20221
all 20222
all 20223
+ 3279 922
s 20225
+ 20226 1
= 20227 327
imp 20228 89
all 20229
imp 20230 89
+ 332 20225
= 292 20232
imp 20233 89
all 20234
imp 20235 89
imp 20236 89
imp 20231 20237
imp 20238 89
imp 20239 3312
imp 20240 89
imp 317 20241
imp 301 20242
imp 1025 20243
all 20244
all 20245
all 20246
imp 20247 1150
imp 20248 89
imp 20249 89
imp 278 20250
imp 20251 89
imp 20252 89
imp 262 20253
imp 20254 89
imp 20255 89
all 20256
imp 20257 89
imp 20258 89
all 20259
imp 20260 89
imp 20261 89
all 20262
imp 20263 89
imp 20264 89
all 20265
imp 20266 89
+ 3022 1178
s 20268
+ 20269 1
= 20270 327
imp 20271 89
all 20272
imp 20273 89
+ 332 20268
= 292 20275
imp 20276 89
all 20277
imp 20278 89
imp 20279 89
imp 20274 20280
imp 20281 89
imp 20282 3055
imp 20283 89
imp 317 20284
imp 301 20285
imp 1174 20286
all 20287
all 20288
all 20289
imp 20290 1253
imp 20291 89
imp 20292 89
imp 278 20293
imp 20294 89
imp 20295 89
imp 262 20296
imp 20297 89
imp 20298 89
all 20299
imp 20300 89
imp 20301 89
all 20302
imp 20303 89
imp 20304 89
all 20305
imp 20306 89
imp 20307 89
all 20308
imp 20309 89
+ 4302 1275
= 127 20311
+ 5 4456
= 17 20313
imp 20314 89
imp 20312 20315
imp 20316 89
imp 20317 89
imp 20310 20318
imp 20319 89
imp 20320 89
all 20321
imp 20322 89
imp 20323 89
all 20324
imp 20325 89
imp 20267 20326
all 20327
all 20328
all 20329
spec 1297 142 3262
spec 20330 127 20331
spec 20224 17 20332
spec 20160 5 20333
spec 20060 1 20334
mp 1170 20335 3262
= 981 127
imp 20337 89
all 20338
imp 20339 89
= 964 5
imp 20341 89
all 20342
imp 20343 89
subst 1676 17 1279 3262 7295
+ 17 2561
= 7 20346
imp 20347 89
all 20348
imp 20349 89
= 981 6
imp 20351 89
all 20352
imp 20353 89
= 964 183
imp 20355 89
all 20356
imp 20357 89
imp 201 20344
imp 20358 20359
= 1449 17
imp 20361 89
all 20362
imp 20363 89
= 1449 5
imp 20365 89
all 20366
imp 20367 89
imp 123 20368
imp 20364 20369
all 20370
spec 140 732 3262
spec 20371 208 20372
spec 20360 1279 20373
= 964 6
imp 20375 89
all 20376
imp 20377 89
imp 18754 20378
spec 190 142 3262
spec 20379 1 20380
imp 1574 3394
imp 20382 89
imp 20383 89
imp 278 20384
imp 20385 89
imp 20386 89
imp 262 20387
imp 20388 89
imp 20389 89
all 20390
imp 20391 89
imp 20392 89
all 20393
imp 20394 89
imp 20395 89
all 20396
imp 20397 89
imp 20398 89
all 20399
imp 20400 89
imp 20401 18754
imp 20142 18818
all 20403
spec 20404 5 3262
spec 20402 1 20405
mp 1273 20406 3262
mp 18750 20381 20407
mp 20354 20374 20408
+ 12608 2935
= 184 20410
imp 20411 89
all 20412
imp 20413 89
imp 20350 89
imp 20414 20415
= 247 292
imp 20417 89
all 20418
imp 20419 89
+ 13790 5109
= 280 20421
imp 20422 89
all 20423
imp 20424 89
+ 127 2722
= 7 20426
imp 20427 89
all 20428
imp 20429 89
imp 20430 89
imp 20425 20431
imp 20432 89
imp 20401 20433
imp 2416 20434
= 184 322
imp 20436 89
all 20437
imp 20438 89
= 7 342
imp 20440 89
all 20441
imp 20442 89
imp 20443 89
imp 20439 20444
imp 20445 89
imp 20142 20446
imp 3272 20447
all 20448
imp 918 2148
all 20450
all 20451
all 20452
imp 20453 1000
imp 20454 89
imp 20455 89
imp 278 20456
imp 20457 89
imp 20458 89
imp 262 20459
imp 20460 89
imp 20461 89
all 20462
imp 20463 89
imp 20464 89
all 20465
imp 20466 89
imp 20467 89
all 20468
imp 20469 89
imp 20470 89
all 20471
imp 20472 89
+ 15780 4975
= 184 20474
imp 20475 89
all 20476
imp 20477 89
+ 17 4302
= 7 20479
imp 20480 89
all 20481
imp 20482 89
imp 20483 89
imp 20478 20484
imp 20485 89
imp 20473 20486
imp 3432 20487
all 20488
all 20489
+ 3022 922
s 20491
+ 20492 1
= 20493 327
imp 20494 89
all 20495
imp 20496 89
+ 332 20491
= 292 20498
imp 20499 89
all 20500
imp 20501 89
imp 20502 89
imp 20497 20503
imp 20504 89
imp 20505 3055
imp 20506 89
imp 317 20507
imp 301 20508
imp 918 20509
all 20510
all 20511
all 20512
imp 20513 1000
imp 20514 89
imp 20515 89
imp 278 20516
imp 20517 89
imp 20518 89
imp 262 20519
imp 20520 89
imp 20521 89
all 20522
imp 20523 89
imp 20524 89
all 20525
imp 20526 89
imp 20527 89
all 20528
imp 20529 89
imp 20530 89
all 20531
imp 20532 89
+ 1299 1413
= 184 20534
imp 20535 89
all 20536
imp 20537 89
= 7 1317
imp 20539 89
all 20540
imp 20541 89
imp 20542 89
imp 20538 20543
imp 20544 89
imp 20533 20545
imp 3574 20546
all 20547
all 20548
all 20549
spec 1433 285 3262
spec 20550 308 20551
spec 20490 142 20552
spec 20449 5 20553
spec 20435 1 20554
mp 20420 20555 3262
mp 1273 20556 3262
mp 20350 3262 3262
intro 20558
intro 20559
mp 20416 20557 20560
intro 20561
dne 20562
mp 20350 20409 20563
subst 20344 1279 17 20345 20564
intro 20565
mp 1280 3262 3262
intro 20567
intro 20568
mp 1282 3262 20569
intro 20570
dne 20571
mp 1280 20566 20572
intro 20573
mp 1277 3262 3262
intro 20575
intro 20576
mp 1282 3262 20577
intro 20578
dne 20579
mp 1277 20574 20580
intro 20581
mp 1283 3262 3262
intro 20583
intro 20584
mp 1285 3262 20585
intro 20586
dne 20587
mp 1283 20582 20588
intro 20589
mp 1273 3262 3262
intro 20591
intro 20592
mp 1285 3262 20593
intro 20594
dne 20595
mp 1273 20590 20596
intro 20597
mp 1286 20598 3262
mp 20340 3262 20599
intro 20600
gen 20601
mp 1288 3262 20602
intro 20603
dne 20604
mp 1632 3262 20605
intro 20606
gen 20607
mp 1291 20336 20608
intro 20609
dne 20610
intro 20611
gen 20612
gen 20613
intro 20614
gen 20615
mp 19952 19961 20616
intro 20617
gen 20618
gen 20619
mp 2412 19947 20620
intro 20621
* 142 2361
+ 20623 51
= 4285 20624
imp 20625 2103
* 308 2361
+ 20627 51
= 516 20628
imp 20629 2053
all 20630
spec 2367 127 3262
spec 20631 5 20632
spec 20626 1 20633
imp 16670 20001
all 20635
all 20636
all 20637
imp 15841 3157
imp 20639 89
imp 20640 89
imp 20638 20641
imp 20642 89
imp 20643 89
imp 278 20644
imp 20645 89
imp 20646 89
imp 262 20647
imp 20648 89
imp 20649 89
all 20650
imp 20651 89
imp 20652 89
all 20653
imp 20654 89
imp 20655 89
all 20656
imp 20657 89
imp 20658 89
all 20659
imp 20660 89
imp 20661 20625
imp 1273 20629
all 20663
imp 918 1542
all 20665
all 20666
all 20667
imp 20668 1000
imp 20669 89
imp 20670 89
imp 278 20671
imp 20672 89
imp 20673 89
imp 262 20674
imp 20675 89
imp 20676 89
all 20677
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
* 285 2361
+ 20689 51
= 516 20690
imp 20688 20691
all 20692
all 20693
+ 127 51
= 4266 20695
= 7543 2387
imp 918 20243
all 20698
all 20699
all 20700
imp 20701 1000
imp 20702 89
imp 20703 89
imp 278 20704
imp 20705 89
imp 20706 89
imp 262 20707
imp 20708 89
imp 20709 89
all 20710
imp 20711 89
imp 20712 89
all 20713
imp 20714 89
imp 20715 89
all 20716
imp 20717 89
imp 20718 89
all 20719
imp 20720 89
imp 20721 2391
all 20722
all 20723
all 20724
imp 20697 20725
spec 2397 142 3262
spec 20726 127 20727
mp 20696 20728 3262
spec 20694 17 20729
spec 20664 5 20730
spec 20662 1 20731
mp 1020 20732 3262
mp 2391 20634 20733
intro 20734
gen 20735
gen 20736
gen 20737
intro 20738
gen 20739
gen 20740
mp 2405 20622 20741
intro 20742
imp 1170 2391
all 20744
all 20745
imp 2394 20746
all 20747
imp 1388 2364
all 20749
all 20750
ind 2394
* 127 516
+ 20753 51
= 2361 20754
imp 284 958
all 20756
all 20757
all 20758
= 1449 249
imp 20760 89
all 20761
imp 20762 89
+ 254 292
= 142 20764
imp 20765 89
all 20766
imp 20767 89
imp 20768 89
imp 20763 20769
imp 20770 89
imp 20771 1365
imp 20772 89
imp 20773 89
imp 20759 20774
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
imp 14973 207
imp 20795 89
imp 20794 20796
imp 284 20001
all 20798
all 20799
all 20800
imp 20801 1368
imp 20802 89
imp 20803 89
imp 278 20804
imp 20805 89
imp 20806 89
imp 262 20807
imp 20808 89
imp 20809 89
all 20810
imp 20811 89
imp 20812 89
all 20813
imp 20814 89
imp 20815 89
all 20816
imp 20817 89
imp 20818 89
all 20819
imp 20820 89
imp 20821 1391
all 20822
+ 1176 1300
s 20824
+ 20825 1
= 20826 327
imp 20827 89
all 20828
imp 20829 89
+ 332 20824
= 292 20831
imp 20832 89
all 20833
imp 20834 89
imp 20835 89
imp 20830 20836
imp 20837 89
imp 20838 1210
imp 20839 89
imp 317 20840
imp 301 20841
imp 284 20842
all 20843
all 20844
all 20845
imp 20846 1368
imp 20847 89
imp 20848 89
imp 278 20849
imp 20850 89
imp 20851 89
imp 262 20852
imp 20853 89
imp 20854 89
all 20855
imp 20856 89
imp 20857 89
all 20858
imp 20859 89
imp 20860 89
all 20861
imp 20862 89
imp 20863 89
all 20864
imp 20865 89
imp 20866 1391
all 20867
all 20868
spec 1395 127 3262
spec 20869 17 20870
spec 20823 5 20871
spec 20797 1 20872
mp 1388 20873 3262
mp 1389 3262 3262
intro 20875
intro 20876
mp 1390 20874 20877
intro 20878
dne 20879
subst 1696 5 51 20880 14466
= 16130 2390
mp 206 3262 3262
intro 20883
intro 20884
mp 1390 20874 20885
intro 20886
dne 20887
subst 13905 1 0 20888 13925
= 16130 1
* 0 0
* 17 20891
+ 20892 51
* 127 20891
+ 20894 51
= 1 20895
= 20895 1
= 20895 2387
= 20894 1
mul0 17
law 20900
= 20894 416
mul0 0
law 20903
refl 20892
law 20905
subst 20902 20891 0 20904 20906
subst 20899 10990 0 20901 20907
refl 20893
law 20909
subst 20898 20892 0 20908 20910
subst 20897 16236 51 16237 20911
subst 20896 20893 51 20912 20910
subst 20890 51 20893 20913 16212
subst 20882 0 1 20889 20914
subst 20755 51 5 20881 20915
intro 20916
gen 20917
gen 20918
mp 20751 20752 20919
* 142 516
+ 20921 51
= 4285 20922
* 308 4285
+ 20924 51
= 2369 20925
* 285 2369
+ 20927 51
= 2361 20928
= 1 142
refl 127
law 20931
subst 20930 127 1276 3262 20932
* 20410 20410
= 20934 20690
+ 308 51
= 5175 20936
= 4285 20690
+ 12608 2488
* 20939 20939
+ 17 5094
* 20941 20941
* 285 20942
+ 20943 51
= 20940 20944
imp 20938 20945
imp 2419 20946
* 292 2361
+ 20948 51
= 516 20949
* 20143 20143
* 20145 20145
* 292 20952
+ 20953 51
= 20951 20954
imp 20950 20955
imp 3274 20956
all 20957
= 3433 2370
+ 341 70
* 20960 20960
* 20208 20208
* 17 20962
+ 20963 51
= 20961 20964
imp 2364 20965
imp 20959 20966
all 20967
all 20968
spec 2385 285 3262
spec 20969 308 20970
spec 20958 5 20971
spec 20947 1 20972
mp 20937 20973 3262
imp 20401 20938
imp 20142 20950
all 20976
spec 20977 5 3262
spec 20975 1 20978
mp 1273 20979 3262
mp 20629 20974 20980
subst 20935 1279 17 20345 20981
subst 20929 1276 127 20933 20982
intro 20983
mp 1280 20984 20572
intro 20985
mp 1277 20986 20580
intro 20987
mp 1283 20988 20588
intro 20989
mp 1273 20990 20596
intro 20991
mp 1286 20992 3262
mp 20926 3262 20993
intro 20994
gen 20995
mp 1288 3262 20996
intro 20997
dne 20998
mp 20923 3262 20999
intro 21000
gen 21001
mp 1291 20336 21002
intro 21003
dne 21004
intro 21005
gen 21006
gen 21007
intro 21008
gen 21009
mp 20748 20920 21010
intro 21011
gen 21012
gen 21013
mp 2398 20743 21014
intro 21015
+ 2029 163
* 21017 21017
= 21018 1
* 2369 516
* 525 5
* 21021 1
* 246 21022
+ 21020 21023
* 4285 2361
+ 21024 21025
* 4266 4285
* 1894 17
* 21028 5
* 246 21029
+ 21027 21030
+ 21031 21020
= 21032 1
* 17 516
+ 21034 21023
* 17 2369
* 21036 2361
+ 21035 21037
+ 21038 51
* 127 4285
+ 21040 21030
* 127 4266
* 21042 516
+ 21041 21043
+ 21044 51
= 21045 1
* 1 21036
* 1 21047
* 5 2034
* 1 21049
* 5 12732
+ 21050 21051
+ 21050 21052
+ 21048 21053
+ 51 21054
+ 17 5087
* 21056 21056
* 127 21057
+ 21058 51
= 1 21059
= 21059 1
+ 21054 51
* 5 21042
* 5 21063
* 17 12487
* 5 21065
* 17 2034
+ 21066 21067
+ 21066 21068
+ 21064 21069
+ 21070 51
= 21071 1
+ 51 21053
+ 21048 21073
+ 21064 263
+ 21064 1
+ 51 21076
= 21075 21077
* 142 7543
* 17 21079
* 17 21080
+ 21081 8
+ 21081 1
+ 5 21083
= 21082 21084
all 21085
spec 34 21048 3262
spec 21086 51 21087
spec 21078 21053 21088
+ 21053 51
+ 21048 21090
+ 21069 51
+ 21064 21092
= 21093 21076
= 21092 1
+ 51 21052
+ 21050 21096
+ 21066 263
+ 21066 1
+ 51 21099
= 21098 21100
* 127 12814
* 17 21102
+ 21103 8
+ 21103 1
+ 5 21105
= 21104 21106
all 21107
spec 34 21050 3262
spec 21108 51 21109
spec 21101 21052 21110
+ 21052 51
+ 21050 21112
+ 21068 51
+ 21066 21114
= 21115 21099
= 21114 1
+ 51 21051
+ 21050 21118
spec 21101 21051 21110
+ 21051 51
+ 21050 21121
+ 21067 51
+ 21066 21123
= 21124 21099
+ 21067 1
+ 1 21067
= 21126 21127
spec 15 21051 3262
spec 21128 51 21129
refl 21122
law 21131
subst 21125 21121 21118 21130 21132
+ 21068 1
+ 21066 21126
= 21134 21135
+ 21103 5
+ 21137 1
= 21138 21104
all 21139
spec 23 21050 3262
spec 21140 21051 21141
spec 21136 51 21142
subst 21117 21122 21119 21133 21143
subst 21117 21119 21096 21120 21144
refl 21113
law 21146
subst 21116 21112 21096 21145 21147
+ 21069 1
+ 21066 21134
= 21149 21150
spec 21140 21052 21141
spec 21151 51 21152
subst 21095 21113 21097 21148 21153
subst 21095 21097 21073 21111 21154
refl 21091
law 21156
subst 21094 21090 21073 21155 21157
+ 21070 1
+ 21064 21149
= 21159 21160
+ 21081 5
+ 21162 1
= 21163 21082
all 21164
spec 23 21048 3262
spec 21165 21053 21166
spec 21161 51 21167
subst 21072 21091 21074 21158 21168
subst 21072 21074 21055 21089 21169
= 21059 2387
= 21058 1
* 1 2369
* 1 21173
* 1 2372
+ 21175 516
+ 21175 21176
+ 21174 21177
* 17 21178
* 5 4266
* 5 21180
* 5 2029
+ 21182 4285
+ 21182 21183
+ 21181 21184
* 127 21185
= 21186 1
* 17 21174
* 17 21177
+ 21188 21189
* 127 21181
* 127 21184
+ 21191 21192
= 21193 1
+ 21048 21189
+ 21064 21192
= 21196 21076
= 21192 1
* 17 21175
* 17 21176
+ 21199 21200
* 127 21182
* 127 21183
+ 21202 21203
= 21204 1
+ 21050 21200
+ 21066 21203
= 21207 21099
= 21203 1
+ 21199 21034
+ 21202 21040
= 21211 1
+ 21050 21034
+ 21066 21040
= 21214 21099
= 21040 1
* 5 69
* 17 525
= 21218 70
refl 21217
law 21220
subst 21219 69 12732 12742 21221
* 12732 5
spec 12736 5 12737
* 69 5
* 525 17
= 21226 12504
refl 21225
law 21228
subst 21227 69 12732 12742 21229
= 1 21226
spec 12748 5 12749
subst 21231 21225 21034 21232 21229
subst 21216 21225 21223 21230 21233
subst 21216 21223 21217 21224 21234
subst 21216 21217 21051 21222 21235
refl 21213
law 21237
subst 21215 21034 21051 21236 21238
+ 1 21040
= 21211 21240
= 21202 1
* 17 2372
* 1 21243
* 127 2029
* 5 21245
= 21246 59
= 21245 1
* 12732 127
spec 12736 127 12737
* 69 127
* 525 142
= 21252 5111
refl 21251
law 21254
subst 21253 69 12732 12742 21255
= 1 21252
spec 12748 127 12749
subst 21257 21251 21243 21258 21255
subst 21248 21251 21249 21256 21259
subst 21248 21249 21049 21250 21260
refl 21244
law 21262
subst 21247 21243 21049 21261 21263
* 12504 2372
spec 12508 2372 12509
* 70 2372
* 163 2029
* 1 2029
= 21268 21269
refl 21267
law 21271
subst 21270 70 12504 12516 21272
= 1 21268
spec 12523 2372 12529
subst 21274 21267 21199 21275 21272
subst 21242 21267 21265 21273 21276
subst 21242 21265 21244 21266 21277
subst 21242 21244 21050 21264 21278
refl 21210
law 21280
subst 21241 21199 21050 21279 21281
subst 21212 21213 21052 21239 21282
+ 21182 1
* 127 21284
+ 21202 416
= 21285 21286
spec 12894 21175 12895
spec 21287 516 21288
subst 21209 21210 21052 21283 21289
refl 21206
law 21291
subst 21208 21200 21052 21290 21292
+ 1 21203
= 21204 21294
refl 21201
law 21296
subst 21295 21199 21050 21279 21297
subst 21205 21206 21053 21293 21298
spec 21287 21176 21288
subst 21198 21201 21053 21299 21300
refl 21195
law 21302
subst 21197 21189 21053 21301 21303
+ 1 21192
= 21193 21305
= 21191 1
* 17 21173
* 1 21308
* 127 21180
* 5 21310
= 21311 59
= 21310 1
* 12504 2369
spec 12508 2369 12509
* 70 2369
* 163 4266
* 1 4266
= 21317 21318
refl 21316
law 21320
subst 21319 70 12504 12516 21321
= 1 21317
spec 12523 2369 12529
subst 21323 21316 21308 21324 21321
subst 21313 21316 21314 21322 21325
subst 21313 21314 21047 21315 21326
refl 21309
law 21328
subst 21312 21308 21047 21327 21329
* 12504 21173
spec 12508 21173 12509
* 70 21173
* 163 21180
* 1 21180
= 21334 21335
refl 21333
law 21337
subst 21336 70 12504 12516 21338
= 1 21334
spec 12523 21173 12529
subst 21340 21333 21188 21341 21338
subst 21307 21333 21331 21339 21342
subst 21307 21331 21309 21332 21343
subst 21307 21309 21048 21330 21344
refl 21190
law 21346
subst 21306 21188 21048 21345 21347
subst 21194 21195 21054 21304 21348
+ 21181 1
* 127 21350
+ 21191 416
= 21351 21352
spec 12894 21174 12895
spec 21353 21177 21354
subst 21187 21190 21054 21349 21355
= 21058 416
= 21057 1
+ 2375 5
* 21359 21359
+ 5087 17
* 21361 21361
= 21362 1
+ 21174 21175
+ 21364 21176
+ 21181 21182
+ 21366 1
+ 21181 21284
= 21367 21368
* 17 7543
* 17 21370
+ 21371 5
+ 21372 1
+ 21371 8
= 21373 21374
all 21375
spec 23 21174 3262
spec 21376 21175 21377
spec 21369 21176 21378
* 2375 21359
* 5 21359
+ 21380 21381
* 5087 21361
* 17 21361
+ 21383 21384
= 21385 1
+ 21364 21381
+ 21366 21384
= 21388 21367
= 21384 1
* 5 2375
+ 21391 516
* 17 5087
+ 21393 4285
+ 1 4285
= 21394 21395
= 21393 1
* 64 127
* 12732 1
* 5 70
= 21399 21400
spec 85 5 5105
spec 21401 127 21402
* 59 127
* 69 142
= 21405 5111
= 70 12504
spec 66 5 3262
spec 21407 1 21408
refl 21404
law 21410
subst 21406 59 64 21409 21411
= 1 21405
spec 12678 1 12679
spec 84 127 21414
subst 21413 21404 21391 21415 21411
subst 21397 21404 21398 21412 21416
subst 21397 21398 21175 21403 21417
refl 21392
law 21419
subst 21396 21391 21175 21418 21420
* 17 17914
+ 21393 70
= 21422 21423
* 127 8
+ 163 416
= 21425 21426
all 21427
spec 74 5 3262
spec 21428 2375 21429
spec 21424 5 21430
subst 21390 21392 21176 21421 21431
refl 21387
law 21433
subst 21389 21381 21176 21432 21434
+ 1 21384
= 21385 21436
= 21383 1
* 2375 2375
* 2375 5
+ 21439 21440
* 5087 5087
* 5087 17
+ 21442 21443
= 21444 1
+ 21174 21440
+ 21181 21443
= 21447 21350
= 21443 1
* 1 163
* 5 161
= 21451 59
spec 5133 5 5134
refl 21450
law 21454
subst 21452 163 2372 21453 21455
spec 5144 5 5145
subst 21449 21450 21175 21456 21457
refl 21446
law 21459
subst 21448 21440 21175 21458 21460
+ 1 21443
= 21444 21462
= 21442 1
* 127 2375
* 1 21465
* 142 5087
* 5 21467
= 21468 59
= 21467 1
* 2375 127
spec 5144 127 5145
* 416 127
* 1413 142
= 21474 5111
refl 21473
law 21476
subst 21475 416 2375 5135 21477
= 1 21474
spec 12526 127 14458
subst 21479 21473 21465 21480 21477
subst 21470 21473 21471 21478 21481
subst 21470 21471 21173 21472 21482
refl 21466
law 21484
subst 21469 21465 21173 21483 21485
spec 5144 2375 5145
subst 21464 21466 21174 21486 21487
refl 21441
law 21489
subst 21463 21439 21174 21488 21490
subst 21445 21446 21364 21461 21491
* 5087 17914
+ 21442 5142
= 21493 21494
* 1412 8
+ 12726 12497
= 21496 21497
all 21498
spec 74 2375 3262
spec 21499 2375 21500
spec 21495 5 21501
subst 21438 21441 21364 21492 21502
refl 21382
law 21504
subst 21437 21380 21364 21503 21505
subst 21386 21387 21365 21435 21506
* 21361 1
+ 5142 70
= 21508 21509
+ 1412 5
* 21511 1
+ 12497 59
= 21512 21513
all 21514
spec 80 2375 3262
spec 21515 5 21516
spec 21510 21359 21517
subst 21363 21382 21365 21507 21518
subst 21363 21365 21178 21379 21519
* 21359 2376
* 21361 21056
= 21522 21508
spec 12080 2375 12081
refl 21521
law 21525
subst 21523 2376 21359 21524 21526
* 1 21056
= 21057 21528
refl 2377
law 21530
subst 21529 2376 21359 21524 21531
subst 21358 21521 21360 21527 21532
subst 21358 21360 21178 21520 21533
refl 2378
law 21535
subst 21357 2377 21178 21534 21536
subst 21172 21179 21054 21356 21537
refl 2379
law 21539
subst 21171 2378 21054 21538 21540
subst 21061 21062 21055 21170 21541
subst 21060 2379 21055 21542 21540
= 21045 2387
= 21044 1
+ 21053 21048
+ 21069 21064
= 21547 1
+ 21048 21052
+ 21050 21549
+ 21066 21076
+ 21064 21099
= 21551 21552
spec 21108 21048 21109
spec 21553 21052 21554
+ 21052 21048
+ 21050 21556
+ 21068 21064
+ 21066 21558
= 21559 21099
= 21558 1
+ 21048 21051
+ 21050 21562
spec 21553 21051 21554
+ 21051 21048
+ 21050 21565
+ 21067 21064
+ 21066 21567
= 21568 21099
spec 21128 21048 21129
refl 21566
law 21571
subst 21569 21565 21562 21570 21572
spec 21136 21048 21142
subst 21561 21566 21563 21573 21574
subst 21561 21563 21549 21564 21575
refl 21557
law 21577
subst 21560 21556 21549 21576 21578
spec 21151 21048 21152
subst 21548 21557 21550 21579 21580
subst 21548 21550 21054 21555 21581
+ 21053 21037
+ 21069 21043
= 21584 21149
= 21043 1
* 2369 2361
* 17 21587
* 4266 516
* 127 21589
= 21590 416
= 21589 1
* 1 2375
* 127 21593
* 5 5087
* 142 21595
= 21596 1
* 416 2375
* 1413 5087
* 1 5087
= 21599 21600
refl 21598
law 21602
subst 21601 416 2375 5135 21603
= 1 21599
spec 12526 2375 14458
subst 21605 21598 21594 21606 21603
subst 21597 21598 21439 21604 21607
subst 21597 21439 21466 21487 21608
subst 21597 21466 21174 21486 21609
* 127 2389
* 142 20921
= 21612 1800
= 20921 1
* 1 416
* 5 1413
= 21616 59
refl 21615
law 21618
subst 21617 416 2375 5135 21619
* 2375 1
spec 5144 1 5145
* 416 1
* 1413 5
= 21624 64
refl 21623
law 21626
subst 21625 416 2375 5135 21627
= 1 21624
spec 12526 1 14458
subst 21629 21623 2389 21630 21627
subst 21614 21623 21621 21628 21631
subst 21614 21621 21615 21622 21632
subst 21614 21615 21593 21620 21633
refl 21611
law 21635
subst 21613 2389 21593 21634 21636
* 142 1800
= 4271 21638
spec 9988 127 9989
spec 21639 2361 21640
subst 21592 21611 21594 21637 21641
subst 21592 21594 21174 21610 21642
refl 21588
law 21644
subst 21591 21587 21174 21643 21645
* 21042 1
* 127 4271
= 21647 21648
spec 12527 2369 12528
spec 21649 2361 21650
subst 21586 21588 21188 21646 21651
subst 21586 21188 21048 21345 21652
refl 21583
law 21654
subst 21585 21037 21048 21653 21655
+ 1 21043
= 21044 21657
= 21041 1
+ 21050 21050
+ 21051 21660
+ 21066 21066
+ 21067 21662
= 21663 1
+ 21051 21050
+ 21050 21665
+ 21067 21066
+ 21066 21667
= 21668 21099
spec 21128 21050 21129
refl 21666
law 21671
subst 21669 21665 21052 21670 21672
+ 21067 21099
= 21674 21135
* 127 12487
+ 21676 8
+ 21676 1
+ 5 21678
= 21677 21679
all 21680
spec 34 21051 3262
spec 21681 21050 21682
spec 21675 21050 21683
subst 21664 21666 21053 21673 21684
+ 21051 21023
+ 21067 21030
= 21687 21126
= 21030 1
* 16192 21050
* 16192 21066
= 21691 1
* 51 21050
+ 21693 21693
* 51 21066
+ 21695 21695
= 21696 1
+ 21050 21693
+ 21066 21695
= 21699 21099
spec 56 21050 3262
refl 21698
law 21702
subst 21700 21693 21050 21701 21703
+ 1 21695
= 21696 21705
refl 21694
law 21707
subst 21706 21693 21050 21701 21708
subst 21697 21698 21660 21704 21709
* 16192 1
+ 55 55
= 21711 21712
spec 11714 51 11715
spec 21713 21050 21714
subst 21692 21694 21660 21710 21715
* 16192 21022
* 16192 21029
= 21718 21711
= 21029 1
* 21049 1
* 21065 5
= 21722 1
* 1 2034
* 5 21724
* 5 12487
* 17 21726
= 21727 1
* 64 2034
spec 21401 2034 21402
* 59 2034
* 69 12487
* 1 12487
= 21732 21733
refl 21731
law 21735
subst 21734 59 64 21409 21736
= 1 21732
spec 84 2034 21414
subst 21738 21731 21725 21739 21736
subst 21728 21731 21729 21737 21740
subst 21728 21729 21050 21730 21741
* 5 12734
* 12487 5
* 17 21744
= 21745 70
= 21744 1
* 17 2375
* 127 5087
= 21749 1
* 12504 127
spec 12508 127 12509
* 70 127
* 163 142
= 21754 5111
refl 21753
law 21756
subst 21755 70 12504 12516 21757
= 1 21754
spec 12523 127 12529
subst 21759 21753 21748 21760 21757
subst 21750 21753 21751 21758 21761
subst 21750 21751 21724 21752 21762
* 127 1413
= 21764 416
refl 12735
law 21766
subst 21765 416 2375 5135 21767
* 12487 1
* 127 1800
= 21769 21770
spec 12527 127 12528
spec 21771 1 21772
subst 21747 12735 21748 21768 21773
subst 21747 21748 21724 21763 21774
refl 21743
law 21776
subst 21746 12734 21724 21775 21777
* 21065 1
* 17 21769
= 21779 21780
spec 12678 2034 12679
spec 21781 1 21782
subst 21723 21743 21725 21778 21783
subst 21723 21725 21050 21742 21784
= 21029 64
= 21028 1
* 2034 5
* 12487 17
= 21789 1
* 17 163
* 127 161
= 21792 416
refl 21791
law 21794
subst 21793 163 2372 21453 21795
spec 21771 5 21772
subst 21790 21791 21243 21796 21797
subst 21790 21243 21049 21261 21798
= 21028 12504
refl 21021
law 21801
subst 21800 525 2034 12561 21802
subst 21787 21788 21049 21799 21803
refl 21022
law 21805
subst 21786 21021 21049 21804 21806
subst 21720 21721 21050 21785 21807
refl 21717
law 21809
subst 21719 21022 21050 21808 21810
* 1 21029
= 21030 21812
refl 21023
law 21814
subst 21813 246 16192 16210 21815
subst 21689 21717 21690 21811 21816
subst 21689 21690 21660 21716 21817
refl 21686
law 21819
subst 21688 21023 21660 21818 21820
+ 1 21030
= 21041 21822
refl 21035
law 21824
subst 21823 21034 21051 21236 21825
subst 21659 21686 21661 21821 21826
subst 21659 21661 21053 21685 21827
refl 21038
law 21829
subst 21658 21035 21053 21828 21830
subst 21545 21583 21546 21656 21831
subst 21545 21546 21054 21582 21832
refl 21039
law 21834
subst 21544 21038 21054 21833 21835
subst 21046 21062 21055 21170 21836
subst 21046 21055 2379 21543 21837
* 1 4285
+ 21839 21030
+ 21840 21020
* 416 516
+ 21041 21842
+ 21843 51
= 21841 21844
= 1 4266
refl 2369
law 21847
subst 21846 2369 2370 3262 21848
* 20695 1
+ 21850 21030
+ 21851 21020
+ 416 21030
* 127 20695
* 21854 516
+ 21853 21855
+ 21856 51
= 21852 21857
= 1 4285
refl 516
law 21860
subst 21859 516 2363 3262 21861
* 20695 20754
+ 21863 21030
+ 21864 21020
= 21865 1
* 1 12504
* 1 21839
+ 21050 17
+ 21050 21869
+ 21868 21870
+ 21868 21871
+ 21867 21872
+ 51 21873
* 17 2363
+ 21875 21023
* 17 2370
* 21877 2361
+ 21876 21878
+ 21879 51
* 127 20754
+ 21881 21030
+ 21882 21855
+ 21883 51
= 1 21884
= 21884 1
+ 21873 51
* 5 2372
* 5 2369
* 5 21889
+ 21066 127
+ 21066 21891
+ 21890 21892
+ 21890 21893
+ 21888 21894
+ 21895 51
= 21896 1
+ 51 21872
+ 21867 21898
+ 21888 263
+ 21888 1
+ 51 21901
= 21900 21902
* 17 2029
+ 21904 8
+ 21904 1
+ 5 21906
= 21905 21907
all 21908
spec 34 21867 3262
spec 21909 51 21910
spec 21903 21872 21911
+ 21872 51
+ 21867 21913
+ 21894 51
+ 21888 21915
= 21916 21901
= 21915 1
+ 51 21871
+ 21868 21919
+ 21890 263
+ 21890 1
+ 51 21922
= 21921 21923
* 17 4266
* 17 21925
+ 21926 8
+ 21926 1
+ 5 21928
= 21927 21929
all 21930
spec 34 21868 3262
spec 21931 51 21932
spec 21924 21871 21933
+ 21871 51
+ 21868 21935
+ 21893 51
+ 21890 21937
= 21938 21922
= 21937 1
+ 51 21870
+ 21868 21941
spec 21924 21870 21933
+ 21870 51
+ 21868 21944
+ 21892 51
+ 21890 21946
= 21947 21922
= 21946 1
+ 51 21869
+ 21050 21950
spec 21101 21869 21110
+ 21869 51
+ 21050 21953
+ 21891 51
+ 21066 21955
= 21956 21099
= 21955 1
+ 21050 5606
spec 21101 17 21110
+ 21050 2370
+ 21066 20695
= 21962 21099
= 128 13485
spec 15 17 3262
spec 21964 51 21965
refl 21961
law 21967
subst 21963 2370 5606 21966 21968
+ 21891 1
+ 21066 128
= 21970 21971
spec 21140 17 21141
spec 21972 51 21973
subst 21958 21961 21959 21969 21974
subst 21958 21959 21950 21960 21975
refl 21954
law 21977
subst 21957 21953 21950 21976 21978
+ 21892 1
+ 21066 21970
= 21980 21981
spec 21140 21869 21141
spec 21982 51 21983
subst 21949 21954 21951 21979 21984
subst 21949 21951 21941 21952 21985
refl 21945
law 21987
subst 21948 21944 21941 21986 21988
+ 21893 1
+ 21890 21980
= 21990 21991
+ 21926 5
+ 21993 1
= 21994 21927
all 21995
spec 23 21868 3262
spec 21996 21870 21997
spec 21992 51 21998
subst 21940 21945 21942 21989 21999
subst 21940 21942 21919 21943 22000
refl 21936
law 22002
subst 21939 21935 21919 22001 22003
+ 21894 1
+ 21890 21990
= 22005 22006
spec 21996 21871 21997
spec 22007 51 22008
subst 21918 21936 21920 22004 22009
subst 21918 21920 21898 21934 22010
refl 21914
law 22012
subst 21917 21913 21898 22011 22013
+ 21895 1
+ 21888 22005
= 22015 22016
+ 21904 5
+ 22018 1
= 22019 21905
all 22020
spec 23 21867 3262
spec 22021 21872 22022
spec 22017 51 22023
subst 21897 21914 21899 22014 22024
subst 21897 21899 21874 21912 22025
= 21884 2387
= 21883 1
+ 21867 21868
+ 21871 22029
+ 21888 21890
+ 21893 22031
= 22032 1
+ 21867 21871
+ 21868 22034
+ 21890 21901
+ 21888 21922
= 22036 22037
spec 21931 21867 21932
spec 22038 21871 22039
+ 21870 22029
+ 21868 22041
+ 21892 22031
+ 21890 22043
= 22044 21922
= 22043 1
+ 21868 21869
+ 21867 22047
+ 21050 22048
+ 21890 21891
+ 21888 22050
+ 21066 22051
= 22052 1
+ 21050 22047
+ 21867 22054
+ 21066 22050
+ 21888 22056
= 22057 21901
+ 21066 21922
+ 21890 21099
= 22059 22060
spec 21108 21868 21109
spec 22061 21869 22062
refl 22055
law 22064
subst 22058 22054 21871 22063 22065
+ 21066 21901
+ 21888 21099
= 22067 22068
spec 21108 21867 21109
spec 22069 22047 22070
subst 22053 22055 22034 22066 22071
+ 21869 22029
+ 21050 22073
+ 21891 22031
+ 21066 22075
= 22076 21099
= 22075 1
+ 21868 17
+ 21867 22079
+ 21050 22080
+ 21890 127
+ 21888 22082
+ 21066 22083
= 22084 1
+ 21050 22079
+ 21867 22086
+ 21066 22082
+ 21888 22088
= 22089 21901
spec 22061 17 22062
refl 22087
law 22092
subst 22090 22086 22047 22091 22093
spec 22069 22079 22070
subst 22085 22087 22048 22094 22095
+ 17 22029
+ 21050 22097
+ 127 22031
+ 21066 22099
= 22100 21099
= 22099 1
+ 17 21868
+ 21867 22103
+ 127 21890
+ 21888 22105
= 22106 21901
spec 21964 21868 21965
refl 22104
law 22109
subst 22107 22103 22079 22108 22110
+ 127 21901
+ 21888 128
= 22112 22113
spec 13342 21867 13343
spec 22114 21868 22115
subst 22102 22104 22080 22111 22116
refl 22098
law 22118
subst 22101 22097 22080 22117 22119
spec 21972 22029 21973
subst 22078 22098 22081 22120 22121
subst 22078 22081 22048 22096 22122
refl 22074
law 22124
subst 22077 22073 22048 22123 22125
spec 21982 22029 21983
subst 22046 22074 22049 22126 22127
subst 22046 22049 22034 22072 22128
refl 22042
law 22130
subst 22045 22041 22034 22129 22131
spec 21992 22029 21998
subst 22033 22042 22035 22132 22133
subst 22033 22035 21873 22040 22134
+ 21871 21878
+ 21893 21855
= 22137 21990
= 21855 1
+ 17 4285
* 22140 2361
+ 127 2369
* 22142 516
= 22143 1
+ 2362 21025
+ 20753 21020
= 22146 1
+ 21867 21025
+ 21888 21020
= 22149 21901
= 21020 1
* 17 21867
* 127 21888
= 22153 1
* 17 12504
* 1 22155
* 127 2372
* 5 22157
= 22158 59
= 22157 1
* 12504 17
spec 12508 17 12509
* 70 17
* 163 127
= 22164 2375
refl 22163
law 22166
subst 22165 70 12504 12516 22167
= 1 22164
spec 12523 17 12529
subst 22169 22163 22155 22170 22167
subst 22160 22163 22161 22168 22171
subst 22160 22161 21839 22162 22172
refl 22156
law 22174
subst 22159 22155 21839 22173 22175
* 12504 12504
spec 12508 12504 12509
* 70 12504
* 163 2372
= 22180 21175
refl 22179
law 22182
subst 22181 70 12504 12516 22183
= 1 22180
spec 12523 12504 12529
subst 22185 22179 22152 22186 22183
subst 22154 22179 22177 22184 22187
subst 22154 22177 22156 22178 22188
subst 22154 22156 21868 22176 22189
* 17 2362
* 127 20753
= 22192 416
= 20753 1
* 1 70
* 5 163
= 22196 59
refl 22195
law 22198
subst 22197 70 12504 12516 22199
* 12504 1
spec 12508 1 12509
* 70 1
* 163 5
= 22204 64
refl 22203
law 22206
subst 22205 70 12504 12516 22207
= 1 22204
spec 12523 1 12529
subst 22209 22203 2362 22210 22207
subst 22194 22203 22201 22208 22211
subst 22194 22201 22195 22202 22212
subst 22194 22195 21867 22200 22213
refl 22191
law 22215
subst 22193 2362 21867 22214 22216
* 127 416
= 3244 22218
spec 12527 17 12528
spec 22219 2361 22220
subst 22151 22191 22152 22217 22221
subst 22151 22152 21868 22190 22222
refl 22148
law 22224
subst 22150 21025 21868 22223 22225
+ 1 21020
= 22146 22227
refl 22145
law 22229
subst 22228 2362 21867 22214 22230
subst 22147 22148 22029 22226 22231
* 22142 1
+ 416 3244
= 22233 22234
* 13356 1
+ 1800 59
= 22236 22237
all 22238
spec 80 17 3262
spec 22239 4285 22240
spec 22235 2361 22241
subst 22144 22145 22029 22232 22242
* 1 516
= 21855 22244
= 21854 1
* 17 5606
+ 51 127
* 127 22248
= 22249 1
+ 14279 4285
* 127 51
+ 22252 2369
+ 1 2369
= 22253 22254
spec 53 17 3262
refl 22251
law 22257
subst 22255 14279 17 22256 22258
* 127 263
+ 22252 416
= 22260 22261
spec 12894 51 12895
spec 22262 17 22263
subst 22250 22251 22140 22259 22264
= 21854 416
refl 21877
law 22267
subst 22266 2370 5606 21966 22268
subst 22246 22247 22140 22265 22269
refl 21878
law 22271
subst 22245 21877 22140 22270 22272
subst 22139 22141 22029 22243 22273
refl 22136
law 22275
subst 22138 21878 22029 22274 22276
+ 1 21855
= 21883 22278
= 21882 1
+ 22079 21660
+ 22082 21662
= 22282 1
+ 17 21660
+ 21868 22284
+ 127 21662
+ 21890 22286
= 22287 21922
= 22286 1
+ 17 21050
+ 21050 22290
+ 127 21066
+ 21066 22292
= 22293 21099
spec 21964 21050 21965
refl 22291
law 22296
subst 22294 22290 21869 22295 22297
+ 127 21099
= 22299 21971
spec 13342 21050 13343
spec 22300 21050 22301
subst 22289 22291 21870 22298 22302
refl 22285
law 22304
subst 22288 22284 21870 22303 22305
+ 22082 1
+ 21890 128
= 22307 22308
spec 21996 17 21997
spec 22309 21660 22310
subst 22283 22285 21871 22306 22311
+ 22079 21023
+ 22082 21030
= 22314 22307
refl 22313
law 22316
subst 22315 21023 21660 21818 22317
= 21882 21822
= 21881 1
+ 51 21867
* 17 22321
+ 51 21888
* 127 22323
= 22324 1
+ 14279 22152
+ 22252 22153
= 22327 1
+ 17 22152
+ 127 22153
= 22330 128
refl 22329
law 22332
subst 22331 22152 21868 22190 22333
+ 1 22153
= 22327 22335
refl 22326
law 22337
subst 22336 14279 17 22256 22338
subst 22328 22329 22103 22334 22339
spec 22262 21867 22263
subst 22325 22326 22103 22340 22341
subst 22325 22103 22079 22108 22342
= 21881 416
= 20754 1
+ 21867 51
+ 1 21888
= 21901 22347
spec 15 21867 3262
spec 22348 51 22349
= 20754 2387
refl 2363
law 22352
subst 22351 2362 21867 22214 22353
subst 22345 22346 22321 22350 22354
refl 21875
law 22356
subst 22344 2363 22321 22355 22357
subst 22320 22322 22079 22343 22358
refl 21876
law 22360
subst 22319 21875 22079 22359 22361
subst 22280 22313 22281 22318 22362
subst 22280 22281 21871 22312 22363
refl 21879
law 22365
subst 22279 21876 21871 22364 22366
subst 22028 22136 22030 22277 22367
subst 22028 22030 21873 22135 22368
refl 21880
law 22370
subst 22027 21879 21873 22369 22371
subst 21886 21887 21874 22026 22372
subst 21885 21880 21874 22373 22371
+ 51 22034
+ 22375 21868
+ 21888 21893
+ 51 22377
+ 22378 21890
= 22379 1
+ 22034 21868
+ 51 22381
+ 22377 21890
+ 51 22383
= 22384 263
= 22383 1
+ 21871 21868
+ 21867 22387
+ 21893 21890
+ 21888 22389
= 22390 21901
= 22389 1
+ 21870 21868
+ 21868 22393
+ 21892 21890
+ 21890 22395
= 22396 21922
= 22395 1
+ 21869 21868
+ 21050 22399
+ 21891 21890
+ 21066 22401
= 22402 21099
= 22401 1
+ 21050 22103
+ 21066 22105
= 22406 21099
refl 22405
law 22408
subst 22407 22103 22079 22108 22409
spec 21972 21868 21973
subst 22404 22405 22086 22410 22411
subst 22404 22086 22047 22091 22412
refl 22400
law 22414
subst 22403 22399 22047 22413 22415
spec 21982 21868 21983
subst 22398 22400 22054 22416 22417
subst 22398 22054 21871 22063 22418
refl 22394
law 22420
subst 22397 22393 21871 22419 22421
spec 21992 21868 21998
subst 22392 22394 21872 22422 22423
refl 22388
law 22425
subst 22391 22387 21872 22424 22426
+ 22377 1
+ 21888 21990
= 22428 22429
spec 22021 21871 22022
spec 22430 21868 22431
subst 22386 22388 21873 22427 22432
refl 22382
law 22434
subst 22385 22381 21873 22433 22435
+ 22378 1
+ 51 22428
= 22437 22438
+ 3173 1
+ 51 8
= 22440 22441
all 22442
spec 23 51 3262
spec 22443 22034 22444
spec 22439 21868 22445
subst 22380 22382 21874 22436 22446
+ 22375 21025
+ 22378 21020
= 22449 22437
refl 22448
law 22451
subst 22450 21025 21868 22223 22452
= 21865 22227
* 2370 2363
+ 22455 21023
= 21864 1
+ 51 22080
+ 22458 21660
+ 51 22083
+ 22460 21662
= 22461 1
+ 22080 21660
+ 51 22463
+ 22083 21662
+ 51 22465
= 22466 263
= 22465 1
+ 21867 22281
+ 21888 22282
= 22470 21901
refl 22469
law 22472
subst 22471 22281 21871 22312 22473
+ 22083 1
+ 21888 22307
= 22475 22476
spec 22021 22079 22022
spec 22477 21660 22478
subst 22468 22469 22034 22474 22479
refl 22464
law 22481
subst 22467 22463 22034 22480 22482
+ 22460 1
+ 51 22475
= 22484 22485
spec 22443 22080 22444
spec 22486 21660 22487
subst 22462 22464 22375 22483 22488
+ 22458 21023
+ 22460 21030
= 22491 22484
refl 22490
law 22493
subst 22492 21023 21660 21818 22494
= 21864 21822
= 21863 1
* 5606 22321
* 22248 22323
= 22499 1
+ 22321 22079
+ 22323 1
= 22502 21902
spec 22443 21867 22444
spec 22503 22079 22504
* 51 22321
+ 22506 22322
* 51 22323
+ 22508 22324
= 22509 1
+ 22321 22322
+ 22323 22324
= 22512 22502
refl 22511
law 22514
subst 22513 22322 22079 22343 22515
+ 1 22324
= 22509 22517
= 22508 1
* 51 21867
+ 16130 22520
* 51 21888
+ 16130 22522
= 22523 1
+ 51 22520
+ 51 22522
= 22526 263
spec 56 21867 3262
refl 22525
law 22529
subst 22527 22520 21867 22528 22530
+ 1 22522
= 22523 22532
refl 22521
law 22534
subst 22533 16130 51 16212 22535
subst 22524 22525 22321 22531 22536
* 51 263
+ 16130 55
= 22538 22539
* 51 8
+ 264 55
= 22541 22542
all 22543
spec 74 51 3262
spec 22544 51 22545
spec 22540 21867 22546
subst 22519 22521 22321 22537 22547
refl 22507
law 22549
subst 22518 22506 22321 22548 22550
subst 22510 22511 22501 22516 22551
* 22248 1
+ 55 416
= 22553 22554
spec 11714 17 11715
spec 22555 22321 22556
subst 22500 22507 22501 22552 22557
subst 22500 22501 22458 22505 22558
* 5606 2363
* 22248 20754
= 22561 22553
refl 22560
law 22563
subst 22562 2363 22321 22355 22564
* 1 20754
= 21863 22566
refl 22455
law 22568
subst 22567 2370 5606 21966 22569
subst 22497 22560 22498 22565 22570
subst 22497 22498 22458 22559 22571
refl 22456
law 22573
subst 22496 22455 22458 22572 22574
subst 22457 22490 22459 22495 22575
subst 22457 22459 22375 22489 22576
+ 22456 21025
refl 22578
law 22579
subst 22454 22456 22375 22577 22580
subst 21866 22448 22376 22453 22581
subst 21866 22376 21874 22447 22582
subst 21866 21874 21880 22374 22583
subst 21858 2363 516 21862 22584
subst 21845 2370 2369 21849 22585
subst 21033 21039 2379 21838 22586
+ 21050 21890
+ 21050 22588
+ 21868 22589
= 1 21032
+ 22589 21868
+ 21066 21926
+ 21066 22593
+ 22594 21890
= 22595 1
+ 21868 22588
+ 21050 22597
spec 22061 22588 22062
+ 22588 21868
+ 21050 22600
+ 22593 21890
+ 21066 22602
= 22603 21099
= 22602 1
+ 21868 21890
+ 21050 22606
spec 22061 21890 22062
+ 21890 21868
+ 21050 22609
+ 21926 21890
+ 21066 22611
= 22612 21099
+ 1 21926
= 21928 22614
spec 15 21890 3262
spec 22615 21868 22616
refl 22610
law 22618
subst 22613 22609 22606 22617 22619
+ 22593 1
+ 21066 21928
= 22621 22622
spec 21140 21890 21141
spec 22623 21868 22624
subst 22605 22610 22607 22620 22625
subst 22605 22607 22597 22608 22626
refl 22601
law 22628
subst 22604 22600 22597 22627 22629
+ 22594 1
+ 21066 22621
= 22631 22632
spec 21140 22588 21141
spec 22633 21868 22634
subst 22596 22601 22598 22630 22635
subst 22596 22598 22590 22599 22636
+ 22589 21025
+ 22594 21020
= 22639 22631
refl 22638
law 22641
subst 22640 21025 21868 22223 22642
= 21032 22227
= 21031 1
+ 21890 21660
+ 21926 21662
= 22647 1
+ 21890 21050
+ 21050 22649
+ 21926 21066
+ 21066 22651
= 22652 21099
spec 22615 21050 22616
refl 22650
law 22655
subst 22653 22649 22588 22654 22656
+ 21926 21099
= 22658 22622
* 127 7543
* 127 22660
+ 22661 8
+ 22661 1
+ 5 22663
= 22662 22664
all 22665
spec 34 21890 3262
spec 22666 21050 22667
spec 22659 21050 22668
subst 22648 22650 22589 22657 22669
+ 21890 21023
+ 21926 21030
= 22672 21928
refl 22671
law 22674
subst 22673 21023 21660 21818 22675
= 21031 21822
= 21027 1
* 142 21904
= 22679 1
* 142 2029
* 17 22681
= 22682 70
= 22681 1
* 2372 127
* 2029 1
* 17 1800
= 22686 22687
spec 12678 127 12679
spec 22688 127 22689
* 161 142
= 22691 5111
refl 22164
law 22693
subst 22692 163 2372 21453 22694
= 1 22691
* 161 1
* 142 70
= 22697 22698
spec 9988 5 9989
spec 22699 127 22700
subst 22696 22164 22157 22701 22694
subst 22684 22164 22685 22695 22702
subst 22684 22685 21889 22690 22703
refl 22158
law 22705
subst 22683 22157 21889 22704 22706
* 2372 2372
spec 22688 2372 22689
* 161 2029
= 22710 21269
refl 22180
law 22712
subst 22711 163 2372 21453 22713
= 1 22710
spec 22699 2372 22700
subst 22715 22180 22153 22716 22713
subst 22680 22180 22708 22714 22717
subst 22680 22708 22158 22709 22718
subst 22680 22158 21890 22707 22719
* 142 4285
* 142 22721
= 22722 1800
= 22721 1
* 17 161
= 22725 70
refl 22196
law 22727
subst 22726 163 2372 21453 22728
* 2372 5
spec 22688 5 22689
* 161 17
= 22732 12504
refl 22204
law 22734
subst 22733 163 2372 21453 22735
= 1 22732
spec 22699 5 22700
subst 22737 22204 20753 22738 22735
subst 22724 22204 22730 22736 22739
subst 22724 22730 22196 22731 22740
subst 22724 22196 21888 22729 22741
refl 22192
law 22743
subst 22723 20753 21888 22742 22744
spec 21639 516 21640
subst 22678 22192 22153 22745 22746
subst 22678 22153 21890 22720 22747
refl 21024
law 22749
subst 22677 21020 21890 22748 22750
subst 22645 22671 22646 22676 22751
subst 22645 22646 22589 22670 22752
refl 21026
law 22754
subst 22644 21024 22589 22753 22755
subst 21033 22638 22592 22643 22756
subst 21033 22592 22590 22637 22757
subst 22591 21026 22590 22758 22755
+ 12504 2372
* 22760 22760
+ 2372 2029
* 22762 22762
= 22763 1
+ 21868 21050
+ 22765 22588
+ 21890 21066
+ 22767 1
= 22768 22060
spec 21996 21050 21997
spec 22769 22588 22770
* 12504 22760
* 2372 22760
+ 22772 22773
* 2372 22762
* 2029 22762
+ 22775 22776
= 22777 1
+ 22765 22773
+ 22767 22776
= 22780 22768
= 22776 1
* 2372 12504
+ 22783 22708
* 2029 2372
* 2029 2029
+ 22785 22786
= 22787 1
+ 21050 22708
+ 21066 22786
= 22790 21099
= 22786 1
subst 22792 22158 21890 22707 22709
refl 22789
law 22794
subst 22791 22708 21890 22793 22795
+ 1 22786
= 22787 22797
= 22785 1
* 127 12504
* 5 22800
* 142 2372
* 17 22802
= 22803 70
= 22802 1
* 1 525
* 5 1894
= 22807 59
refl 22806
law 22809
subst 22808 525 2034 12561 22810
* 2375 17
spec 5144 17 5145
* 416 17
* 1413 127
= 22815 2375
refl 22814
law 22817
subst 22816 416 2375 5135 22818
= 1 22815
spec 12526 17 14458
subst 22820 22814 22800 22821 22818
subst 22805 22814 22812 22819 22822
subst 22805 22812 22806 22813 22823
subst 22805 22806 21724 22811 22824
refl 22801
law 22826
subst 22804 22800 21724 22825 22827
spec 22688 12504 22689
subst 22799 22801 21725 22828 22829
subst 22799 21725 21050 21742 22830
refl 22784
law 22832
subst 22798 22783 21050 22831 22833
subst 22788 22789 22588 22796 22834
+ 2372 1
* 2029 22836
+ 22785 22686
= 22837 22838
* 2599 8
* 2599 5
* 2599 1
+ 22841 22842
= 22840 22843
all 22844
spec 74 2372 3262
spec 22845 12504 22846
spec 22839 2372 22847
subst 22782 22784 22588 22835 22848
refl 22779
law 22850
subst 22781 22773 22588 22849 22851
+ 1 22776
= 22777 22853
= 22775 1
+ 22177 21265
* 2372 2029
+ 22708 22857
= 22858 1
+ 21868 21265
+ 21890 22857
= 22861 21922
= 22857 1
subst 22863 21244 21050 21264 21266
refl 22860
law 22865
subst 22862 21265 21050 22864 22866
+ 1 22857
= 22858 22868
= 22708 1
subst 22870 22156 21868 22176 22178
refl 22856
law 22872
subst 22869 22177 21868 22871 22873
subst 22859 22860 22765 22867 22874
* 2372 22836
+ 22708 12506
= 22876 22877
* 2029 8
* 2029 5
+ 22880 22686
= 22879 22881
all 22882
spec 74 12504 3262
spec 22883 12504 22884
spec 22878 2372 22885
subst 22855 22856 22765 22875 22886
refl 22774
law 22888
subst 22854 22772 22765 22887 22889
subst 22778 22779 22766 22852 22890
* 22762 1
+ 12506 22686
= 22892 22893
+ 2029 5
* 22895 1
+ 22686 59
= 22896 22897
all 22898
spec 80 12504 3262
spec 22899 2372 22900
spec 22894 22760 22901
subst 22764 22774 22766 22891 22902
subst 22764 22766 22590 22771 22903
* 22760 2373
* 22762 21017
= 22906 22892
= 21017 1
+ 2372 12504
+ 2029 1
+ 1 2029
= 22910 22911
spec 15 2372 3262
spec 22912 12504 22913
= 21017 22910
refl 2373
law 22916
subst 22915 70 12504 12516 22917
subst 22908 22909 22760 22914 22918
refl 22905
law 22920
subst 22907 2373 22760 22919 22921
* 1 21017
= 21018 22923
refl 2374
law 22925
subst 22924 2373 22760 22919 22926
subst 21019 22905 22761 22922 22927
subst 21019 22761 22590 22904 22928
subst 21019 22590 21026 22759 22929
subst 21019 21026 2379 22587 22930
intro 22931
intro 22932
gen 22933
gen 22934
gen 22935
gen 22936
mp 2386 21016 22937
intro 22938
spec 2359 1 3262
+ 22721 51
= 59 22941
imp 22942 89
all 22943
imp 22944 89
= 59 22721
imp 22946 89
all 22947
imp 22948 89
* 308 2369
= 70 22950
imp 22951 89
all 22952
imp 22953 89
+ 22950 5
= 70 22955
imp 22956 89
all 22957
imp 22958 89
imp 22959 1655
imp 22954 22960
spec 1748 1 3262
spec 1747 20753 22962
spec 22961 51 22963
* 516 127
* 4285 142
= 22966 1
= 1 22721
refl 20753
law 22969
subst 22968 20753 21888 22742 22970
* 4285 1
* 17 70
= 22972 22973
spec 12678 5 12679
spec 22974 127 22975
subst 22967 21888 20753 22971 22976
= 59 4285
imp 22978 89
all 22979
imp 22980 89
= 70 2369
imp 22982 89
all 22983
imp 22984 89
* 2369 5
= 70 22986
imp 22987 89
all 22988
imp 22989 89
imp 22985 22990
spec 427 1 3262
spec 426 516 22992
spec 22991 127 22993
= 70 127
imp 22995 89
all 22996
imp 22997 89
= 70 163
imp 22999 89
all 23000
imp 23001 89
imp 22998 23002
spec 426 5 22992
spec 23003 5 23004
mp 446 23005 3262
mp 22981 22994 23006
subst 1655 22965 20753 22977 23007
mp 22949 22964 23008
= 70 142
imp 23010 89
all 23011
imp 23012 89
= 70 1413
imp 23014 89
all 23015
imp 23016 89
imp 23013 23017
spec 426 17 22992
spec 23018 17 23019
mp 592 23020 3262
subst 1655 4285 20754 3262 23021
mp 22945 23009 23022
mp 2061 22940 23023
intro 23024
intro 23025
gen 23026
intro 23027
gen 23028
gen 23029
gen 23030
mp 2368 22939 23031
intro 23032
spec 2357 1 3262
spec 2356 51 23034
mp 2061 23035 3262
spec 97 1 3262
mp 97 23036 23037
intro 23038
gen 23039
mp 2360 23033 23040
intro 23041
imp 1695 89
imp 442 1487
imp 136 23044
spec 229 5 3262
spec 23045 1 23046
imp 207 136
imp 1744 23048
spec 1658 5 3262
spec 23049 1 23050
mp 1655 23051 3262
mp 207 23052 3262
mp 123 23047 23053
spec 1658 1 3262
spec 1657 5 23055
mp 446 23056 3262
mp 23043 23057 3262
mp 219 23054 23058
mp 119 3262 23059
intro 23060
subst 1696 5 0 3262 14466
subst 119 0 5 23062 3262
intro 23063
= 48 17
imp 23065 89
all 23066
imp 23067 89
spec 2353 5 3262
subst 592 1 0 3262 3262
mp 23068 23069 23070
mp 1695 23064 23071
subst 13905 1 5 23072 13925
mp 119 3262 23073
intro 23074
mp 207 23061 23075
intro 23076
dne 23077
mp 119 3262 23078
intro 23079
subst 1487 0 1 18838 3262
intro 23081
subst 446 5 0 3262 3262
mp 2352 18944 23083
mp 206 23082 23084
mp 119 3262 23085
intro 23086
mp 23043 23080 23087
intro 23088
dne 23089
intro 23090
intro 23091
gen 23092
gen 23093
mp 2358 23042 23094
intro 23095
= 1 7558
refl 48
law 23098
subst 23097 48 5 3262 23099
subst 1487 48 0 7565 23100
mp 1695 3262 23101
intro 23102
gen 23103
mp 2351 3262 23104
intro 23105
dne 23106
intro 23107
gen 23108
mp 2354 23096 23109
intro 23110
imp 670 2074
spec 23112 1 3262
mp 592 23113 3262
mp 446 23114 3262
intro 23115
intro 23116
gen 23117
intro 23118
gen 23119
gen 23120
mp 2348 23111 23121
intro 23122
= 280 7009
imp 23124 89
all 23125
imp 23126 89
imp 23127 1542
all 23128
all 23129
all 23130
* 914 965
s 23132
* 23133 127
s 23134
= 964 23135
imp 23136 89
all 23137
imp 23138 89
* 1 23135
+ 23140 285
= 142 23141
imp 23142 89
all 23143
imp 23144 89
imp 23145 89
imp 23139 23146
imp 23147 89
* 23133 5
s 23149
= 981 23150
imp 23151 89
all 23152
imp 23153 89
* 1 23150
+ 23155 308
= 17 23156
imp 23157 89
all 23158
imp 23159 89
imp 23160 89
imp 23154 23161
imp 23162 89
imp 23163 89
imp 23148 23164
imp 23165 89
imp 23166 89
imp 23131 23167
imp 23168 89
imp 23169 89
imp 278 23170
imp 23171 89
imp 23172 89
imp 262 23173
imp 23174 89
imp 23175 89
all 23176
imp 23177 89
imp 23178 89
all 23179
imp 23180 89
imp 23181 89
all 23182
imp 23183 89
imp 23184 89
all 23185
imp 23186 89
imp 23187 2335
all 23188
all 23189
imp 2338 23190
all 23191
= 280 7147
imp 23193 89
all 23194
imp 23195 89
imp 23196 1214
all 23197
all 23198
all 23199
* 318 0
s 23201
* 23202 127
s 23203
= 964 23204
imp 23205 89
all 23206
imp 23207 89
* 1 23204
+ 23209 285
= 142 23210
imp 23211 89
all 23212
imp 23213 89
imp 23214 89
imp 23208 23215
imp 23216 89
* 23202 5
s 23218
= 981 23219
imp 23220 89
all 23221
imp 23222 89
* 1 23219
+ 23224 308
= 17 23225
imp 23226 89
all 23227
imp 23228 89
imp 23229 89
imp 23223 23230
imp 23231 89
imp 23232 89
imp 23217 23233
imp 23234 89
imp 23235 89
imp 23200 23236
imp 23237 89
imp 23238 89
imp 278 23239
imp 23240 89
imp 23241 89
imp 262 23242
imp 23243 89
imp 23244 89
all 23245
imp 23246 89
imp 23247 89
all 23248
imp 23249 89
imp 23250 89
all 23251
imp 23252 89
imp 23253 89
all 23254
imp 23255 89
imp 23256 1744
all 23257
all 23258
ind 2338
imp 284 1214
all 23261
all 23262
all 23263
imp 23264 1368
imp 23265 89
imp 23266 89
imp 278 23267
imp 23268 89
imp 23269 89
imp 262 23270
imp 23271 89
imp 23272 89
all 23273
imp 23274 89
imp 23275 89
all 23276
imp 23277 89
imp 23278 89
all 23279
imp 23280 89
imp 23281 89
all 23282
imp 23283 89
imp 18950 20774
imp 23285 89
imp 23286 89
imp 278 23287
imp 23288 89
imp 23289 89
imp 262 23290
imp 23291 89
imp 23292 89
all 23293
imp 23294 89
imp 23295 89
all 23296
imp 23297 89
imp 23298 89
all 23299
imp 23300 89
imp 23301 89
all 23302
imp 23303 89
imp 23304 20796
imp 19002 1368
imp 23306 89
imp 23307 89
imp 278 23308
imp 23309 89
imp 23310 89
imp 262 23311
imp 23312 89
imp 23313 89
all 23314
imp 23315 89
imp 23316 89
all 23317
imp 23318 89
imp 23319 89
all 23320
imp 23321 89
imp 23322 89
all 23323
imp 23324 89
imp 23325 1391
all 23326
+ 2110 1300
s 23328
+ 23329 1
= 23330 327
imp 23331 89
all 23332
imp 23333 89
+ 332 23328
= 292 23335
imp 23336 89
all 23337
imp 23338 89
imp 23339 89
imp 23334 23340
imp 23341 89
imp 23342 2144
imp 23343 89
imp 317 23344
imp 301 23345
imp 284 23346
all 23347
all 23348
all 23349
imp 23350 1368
imp 23351 89
imp 23352 89
imp 278 23353
imp 23354 89
imp 23355 89
imp 262 23356
imp 23357 89
imp 23358 89
all 23359
imp 23360 89
imp 23361 89
all 23362
imp 23363 89
imp 23364 89
all 23365
imp 23366 89
imp 23367 89
all 23368
imp 23369 89
imp 23370 1391
all 23371
all 23372
spec 1395 285 3262
spec 23373 308 23374
spec 23327 5 23375
spec 23305 1 23376
imp 6855 1542
all 23378
all 23379
all 23380
= 1449 6861
imp 23382 89
all 23383
imp 23384 89
+ 6866 292
= 142 23386
imp 23387 89
all 23388
imp 23389 89
imp 23390 89
imp 23385 23391
imp 23392 89
= 964 2742
imp 23394 89
all 23395
imp 23396 89
+ 2747 285
= 17 23398
imp 23399 89
all 23400
imp 23401 89
imp 23402 89
imp 23397 23403
imp 23404 89
imp 23405 89
imp 23393 23406
imp 23407 89
imp 23408 89
imp 23381 23409
imp 23410 89
imp 23411 89
imp 278 23412
imp 23413 89
imp 23414 89
imp 262 23415
imp 23416 89
imp 23417 89
all 23418
imp 23419 89
imp 23420 89
all 23421
imp 23422 89
imp 23423 89
all 23424
imp 23425 89
imp 23426 89
all 23427
imp 23428 89
* 142 0
mul0 142
law 23431
subst 23429 23430 0 23432 3262
mp 23284 23377 23433
mp 1390 23434 20885
intro 23435
dne 23436
subst 13905 1 0 23437 13925
subst 2335 0 1 23438 6978
intro 23439
gen 23440
gen 23441
mp 23259 23260 23442
= 280 7611
imp 23444 89
all 23445
imp 23446 89
imp 23447 2148
all 23448
all 23449
all 23450
* 919 318
s 23452
* 23453 127
s 23454
= 964 23455
imp 23456 89
all 23457
imp 23458 89
* 1 23455
+ 23460 285
= 142 23461
imp 23462 89
all 23463
imp 23464 89
imp 23465 89
imp 23459 23466
imp 23467 89
* 23453 5
s 23469
= 981 23470
imp 23471 89
all 23472
imp 23473 89
* 1 23470
+ 23475 308
= 17 23476
imp 23477 89
all 23478
imp 23479 89
imp 23480 89
imp 23474 23481
imp 23482 89
imp 23483 89
imp 23468 23484
imp 23485 89
imp 23486 89
imp 23451 23487
imp 23488 89
imp 23489 89
imp 278 23490
imp 23491 89
imp 23492 89
imp 262 23493
imp 23494 89
imp 23495 89
all 23496
imp 23497 89
imp 23498 89
all 23499
imp 23500 89
imp 23501 89
all 23502
imp 23503 89
imp 23504 89
all 23505
imp 23506 89
imp 23507 89
all 23508
imp 23509 89
imp 23510 89
all 23511
imp 19189 89
all 23513
imp 23514 89
imp 23515 89
all 23516
imp 23517 89
imp 19235 89
all 23519
imp 23520 89
imp 23521 89
all 23522
imp 23523 89
all 23524
spec 1107 292 3262
spec 23525 285 23526
spec 23518 2999 23527
= 2488 127
imp 23529 89
all 23530
imp 23531 89
+ 1419 1278
* 3556 308
+ 1274 23534
= 127 23535
= 17 23533
imp 23537 89
imp 23536 23538
+ 7611 1504
= 280 23540
imp 23541 89
all 23542
imp 23543 89
imp 23544 2148
all 23545
all 23546
all 23547
+ 23452 919
s 23549
* 23550 127
s 23551
= 1436 23552
imp 23553 89
all 23554
imp 23555 89
* 1 23552
+ 23557 320
= 142 23558
imp 23559 89
all 23560
imp 23561 89
imp 23562 89
imp 23556 23563
imp 23564 89
* 23550 5
s 23566
= 1449 23567
imp 23568 89
all 23569
imp 23570 89
* 1 23567
+ 23572 292
= 17 23573
imp 23574 89
all 23575
imp 23576 89
imp 23577 89
imp 23571 23578
imp 23579 89
imp 23580 89
imp 23565 23581
imp 23582 89
imp 23583 89
imp 23548 23584
imp 23585 89
imp 23586 89
imp 278 23587
imp 23588 89
imp 23589 89
imp 262 23590
imp 23591 89
imp 23592 89
all 23593
imp 23594 89
imp 23595 89
all 23596
imp 23597 89
imp 23598 89
all 23599
imp 23600 89
imp 23601 89
all 23602
imp 23603 89
= 3586 3447
imp 23605 89
all 23606
imp 23607 89
+ 3452 921
= 142 23609
imp 23610 89
all 23611
imp 23612 89
imp 23613 89
imp 23608 23614
imp 23615 89
= 3444 3462
imp 23617 89
all 23618
imp 23619 89
+ 3467 914
= 17 23621
imp 23622 89
all 23623
imp 23624 89
imp 23625 89
imp 23620 23626
imp 23627 89
imp 23628 89
imp 23616 23629
imp 23630 89
imp 23631 89
imp 3443 23632
imp 23633 89
imp 23634 89
imp 278 23635
imp 23636 89
imp 23637 89
imp 262 23638
imp 23639 89
imp 23640 89
all 23641
imp 23642 89
imp 23643 89
all 23644
imp 23645 89
imp 23646 89
all 23647
imp 23648 89
imp 23649 89
all 23650
imp 23651 89
= 4664 3589
imp 23653 89
all 23654
imp 23655 89
+ 3594 919
= 142 23657
imp 23658 89
all 23659
imp 23660 89
imp 23661 89
imp 23656 23662
imp 23663 89
= 3586 3604
imp 23665 89
all 23666
imp 23667 89
+ 3609 921
= 17 23669
imp 23670 89
all 23671
imp 23672 89
imp 23673 89
imp 23668 23674
imp 23675 89
imp 23676 89
imp 23664 23677
imp 23678 89
imp 23679 89
imp 3585 23680
imp 23681 89
imp 23682 89
imp 278 23683
imp 23684 89
imp 23685 89
imp 262 23686
imp 23687 89
imp 23688 89
all 23689
imp 23690 89
imp 23691 89
all 23692
imp 23693 89
imp 23694 89
all 23695
imp 23696 89
imp 23697 89
all 23698
imp 23699 89
+ 3016 2111
= 280 23701
imp 23702 89
all 23703
imp 23704 89
imp 23705 3059
all 23706
all 23707
all 23708
s 9853
* 23710 127
s 23711
= 3064 23712
imp 23713 89
all 23714
imp 23715 89
* 1 23712
+ 23717 318
= 142 23718
imp 23719 89
all 23720
imp 23721 89
imp 23722 89
imp 23716 23723
imp 23724 89
* 23710 5
s 23726
= 981 23727
imp 23728 89
all 23729
imp 23730 89
* 1 23727
+ 23732 308
= 17 23733
imp 23734 89
all 23735
imp 23736 89
imp 23737 89
imp 23731 23738
imp 23739 89
imp 23740 89
imp 23725 23741
imp 23742 89
imp 23743 89
imp 23709 23744
imp 23745 89
imp 23746 89
imp 278 23747
imp 23748 89
imp 23749 89
imp 262 23750
imp 23751 89
imp 23752 89
all 23753
imp 23754 89
imp 23755 89
all 23756
imp 23757 89
imp 23758 89
all 23759
imp 23760 89
imp 23761 89
all 23762
imp 23763 89
* 4975 285
+ 12608 23765
= 142 23766
+ 12646 2561
= 1 23768
imp 23769 89
imp 23767 23770
imp 23771 89
imp 23764 23772
imp 23700 23773
= 4713 3766
imp 23775 89
all 23776
imp 23777 89
+ 3771 1177
= 142 23779
imp 23780 89
all 23781
imp 23782 89
imp 23783 89
imp 23778 23784
imp 23785 89
= 4664 3781
imp 23787 89
all 23788
imp 23789 89
+ 3786 919
= 17 23791
imp 23792 89
all 23793
imp 23794 89
imp 23795 89
imp 23790 23796
imp 23797 89
imp 23798 89
imp 23786 23799
imp 23800 89
imp 23801 89
imp 3763 23802
imp 23803 89
imp 23804 89
imp 278 23805
imp 23806 89
imp 23807 89
imp 262 23808
imp 23809 89
imp 23810 89
all 23811
imp 23812 89
imp 23813 89
all 23814
imp 23815 89
imp 23816 89
all 23817
imp 23818 89
imp 23819 89
all 23820
imp 23821 89
* 2109 1175
+ 23823 2109
= 280 23824
imp 23825 89
all 23826
imp 23827 89
imp 23828 3759
all 23829
all 23830
all 23831
s 9859
* 23833 127
s 23834
= 964 23835
imp 23836 89
all 23837
imp 23838 89
* 1 23835
+ 23840 285
= 142 23841
imp 23842 89
all 23843
imp 23844 89
imp 23845 89
imp 23839 23846
imp 23847 89
* 23833 5
s 23849
= 981 23850
imp 23851 89
all 23852
imp 23853 89
* 1 23850
+ 23855 308
= 17 23856
imp 23857 89
all 23858
imp 23859 89
imp 23860 89
imp 23854 23861
imp 23862 89
imp 23863 89
imp 23848 23864
imp 23865 89
imp 23866 89
imp 23832 23867
imp 23868 89
imp 23869 89
imp 278 23870
imp 23871 89
imp 23872 89
imp 262 23873
imp 23874 89
imp 23875 89
all 23876
imp 23877 89
imp 23878 89
all 23879
imp 23880 89
imp 23881 89
all 23882
imp 23883 89
imp 23884 89
all 23885
imp 23886 89
* 6218 292
+ 13790 23888
= 5 23889
* 17 320
+ 12690 23891
= 1 23892
imp 23893 89
imp 23890 23894
imp 23895 89
imp 23887 23896
imp 23822 23897
all 23898
= 5916 3944
imp 23900 89
all 23901
imp 23902 89
+ 3949 1175
= 142 23904
imp 23905 89
all 23906
imp 23907 89
imp 23908 89
imp 23903 23909
imp 23910 89
imp 23911 3973
imp 23912 89
imp 23913 89
imp 3941 23914
imp 23915 89
imp 23916 89
imp 278 23917
imp 23918 89
imp 23919 89
imp 262 23920
imp 23921 89
imp 23922 89
all 23923
imp 23924 89
imp 23925 89
all 23926
imp 23927 89
imp 23928 89
all 23929
imp 23930 89
imp 23931 89
all 23932
imp 23933 89
= 280 8256
imp 23935 89
all 23936
imp 23937 89
imp 23938 3937
all 23939
all 23940
all 23941
s 23540
* 23943 127
s 23944
= 964 23945
imp 23946 89
all 23947
imp 23948 89
* 1 23945
+ 23950 285
= 142 23951
imp 23952 89
all 23953
imp 23954 89
imp 23955 89
imp 23949 23956
imp 23957 89
* 23943 5
s 23959
= 981 23960
imp 23961 89
all 23962
imp 23963 89
* 1 23960
+ 23965 308
= 17 23966
imp 23967 89
all 23968
imp 23969 89
imp 23970 89
imp 23964 23971
imp 23972 89
imp 23973 89
imp 23958 23974
imp 23975 89
imp 23976 89
imp 23942 23977
imp 23978 89
imp 23979 89
imp 278 23980
imp 23981 89
imp 23982 89
imp 262 23983
imp 23984 89
imp 23985 89
all 23986
imp 23987 89
imp 23988 89
all 23989
imp 23990 89
imp 23991 89
all 23992
imp 23993 89
imp 23994 89
all 23995
imp 23996 89
* 142 318
* 11963 17
+ 23998 23999
= 5 24000
+ 161 4450
= 1 24002
imp 24003 89
imp 24001 24004
imp 24005 89
imp 23997 24006
imp 23934 24007
all 24008
all 24009
= 1436 4773
imp 24011 89
all 24012
imp 24013 89
+ 4778 320
= 142 24015
imp 24016 89
all 24017
imp 24018 89
imp 24019 89
imp 24014 24020
imp 24021 89
= 1449 4788
imp 24023 89
all 24024
imp 24025 89
+ 4793 292
= 17 24027
imp 24028 89
all 24029
imp 24030 89
imp 24031 89
imp 24026 24032
imp 24033 89
imp 24034 89
imp 24022 24035
imp 24036 89
imp 24037 89
imp 4770 24038
imp 24039 89
imp 24040 89
imp 278 24041
imp 24042 89
imp 24043 89
imp 262 24044
imp 24045 89
imp 24046 89
all 24047
imp 24048 89
imp 24049 89
all 24050
imp 24051 89
imp 24052 89
all 24053
imp 24054 89
imp 24055 89
all 24056
imp 24057 89
= 280 8453
imp 24059 89
all 24060
imp 24061 89
imp 24062 4084
all 24063
all 24064
all 24065
s 23701
* 24067 127
s 24068
= 964 24069
imp 24070 89
all 24071
imp 24072 89
* 1 24069
+ 24074 285
= 142 24075
imp 24076 89
all 24077
imp 24078 89
imp 24079 89
imp 24073 24080
imp 24081 89
* 24067 5
s 24083
= 981 24084
imp 24085 89
all 24086
imp 24087 89
* 1 24084
+ 24089 308
= 17 24090
imp 24091 89
all 24092
imp 24093 89
imp 24094 89
imp 24088 24095
imp 24096 89
imp 24097 89
imp 24082 24098
imp 24099 89
imp 24100 89
imp 24066 24101
imp 24102 89
imp 24103 89
imp 278 24104
imp 24105 89
imp 24106 89
imp 262 24107
imp 24108 89
imp 24109 89
all 24110
imp 24111 89
imp 24112 89
all 24113
imp 24114 89
imp 24115 89
all 24116
imp 24117 89
imp 24118 89
all 24119
imp 24120 89
* 11767 17
+ 2243 24122
= 5 24123
imp 24124 18142
imp 24125 89
imp 24121 24126
imp 24058 24127
all 24128
all 24129
all 24130
imp 1174 4847
all 24132
all 24133
all 24134
imp 24135 1465
imp 24136 89
imp 24137 89
imp 278 24138
imp 24139 89
imp 24140 89
imp 262 24141
imp 24142 89
imp 24143 89
all 24144
imp 24145 89
imp 24146 89
all 24147
imp 24148 89
imp 24149 89
all 24150
imp 24151 89
imp 24152 89
all 24153
imp 24154 89
+ 8596 919
= 280 24156
imp 24157 89
all 24158
imp 24159 89
imp 24160 4847
all 24161
all 24162
all 24163
+ 23823 318
s 24165
* 24166 127
s 24167
= 964 24168
imp 24169 89
all 24170
imp 24171 89
* 1 24168
+ 24173 285
= 142 24174
imp 24175 89
all 24176
imp 24177 89
imp 24178 89
imp 24172 24179
imp 24180 89
* 24166 5
s 24182
= 981 24183
imp 24184 89
all 24185
imp 24186 89
* 1 24183
+ 24188 308
= 17 24189
imp 24190 89
all 24191
imp 24192 89
imp 24193 89
imp 24187 24194
imp 24195 89
imp 24196 89
imp 24181 24197
imp 24198 89
imp 24199 89
imp 24164 24200
imp 24201 89
imp 24202 89
imp 278 24203
imp 24204 89
imp 24205 89
imp 262 24206
imp 24207 89
imp 24208 89
all 24209
imp 24210 89
imp 24211 89
all 24212
imp 24213 89
imp 24214 89
all 24215
imp 24216 89
imp 24217 89
all 24218
imp 24219 89
* 11745 17
+ 2238 24221
= 5 24222
imp 24223 2246
imp 24224 89
imp 24220 24225
imp 24155 24226
all 24227
all 24228
all 24229
all 24230
= 1449 3067
imp 24232 89
all 24233
imp 24234 89
+ 3072 292
= 142 24236
imp 24237 89
all 24238
imp 24239 89
imp 24240 89
imp 24235 24241
imp 24242 89
= 981 3082
imp 24244 89
all 24245
imp 24246 89
+ 3087 308
= 17 24248
imp 24249 89
all 24250
imp 24251 89
imp 24252 89
imp 24247 24253
imp 24254 89
imp 24255 89
imp 24243 24256
imp 24257 89
imp 24258 89
imp 3063 24259
imp 24260 89
imp 24261 89
imp 278 24262
imp 24263 89
imp 24264 89
imp 262 24265
imp 24266 89
imp 24267 89
all 24268
imp 24269 89
imp 24270 89
all 24271
imp 24272 89
imp 24273 89
all 24274
imp 24275 89
imp 24276 89
all 24277
imp 24278 89
imp 1174 5911
all 24280
all 24281
all 24282
imp 24283 1465
imp 24284 89
imp 24285 89
imp 278 24286
imp 24287 89
imp 24288 89
imp 262 24289
imp 24290 89
imp 24291 89
all 24292
imp 24293 89
imp 24294 89
all 24295
imp 24296 89
imp 24297 89
all 24298
imp 24299 89
imp 24300 89
all 24301
imp 24302 89
+ 8246 919
= 280 24304
imp 24305 89
all 24306
imp 24307 89
imp 24308 5911
all 24309
all 24310
all 24311
+ 7602 318
s 24313
* 24314 127
s 24315
= 964 24316
imp 24317 89
all 24318
imp 24319 89
* 1 24316
+ 24321 285
= 142 24322
imp 24323 89
all 24324
imp 24325 89
imp 24326 89
imp 24320 24327
imp 24328 89
* 24314 5
s 24330
= 981 24331
imp 24332 89
all 24333
imp 24334 89
* 1 24331
+ 24336 308
= 17 24337
imp 24338 89
all 24339
imp 24340 89
imp 24341 89
imp 24335 24342
imp 24343 89
imp 24344 89
imp 24329 24345
imp 24346 89
imp 24347 89
imp 24312 24348
imp 24349 89
imp 24350 89
imp 278 24351
imp 24352 89
imp 24353 89
imp 262 24354
imp 24355 89
imp 24356 89
all 24357
imp 24358 89
imp 24359 89
all 24360
imp 24361 89
imp 24362 89
all 24363
imp 24364 89
imp 24365 89
all 24366
imp 24367 89
* 1175 308
* 24369 17
+ 8945 24370
= 5 24371
+ 3214 2243
= 1 24373
imp 24374 89
imp 24372 24375
imp 24376 89
imp 24368 24377
imp 24303 24378
all 24379
all 24380
all 24381
all 24382
all 24383
imp 24279 24384
= 280 23823
imp 24386 89
all 24387
imp 24388 89
imp 24389 3759
all 24390
all 24391
all 24392
s 9858
* 24394 127
s 24395
= 964 24396
imp 24397 89
all 24398
imp 24399 89
* 1 24396
+ 24401 285
= 142 24402
imp 24403 89
all 24404
imp 24405 89
imp 24406 89
imp 24400 24407
imp 24408 89
* 24394 5
s 24410
= 981 24411
imp 24412 89
all 24413
imp 24414 89
* 1 24411
+ 24416 308
= 17 24417
imp 24418 89
all 24419
imp 24420 89
imp 24421 89
imp 24415 24422
imp 24423 89
imp 24424 89
imp 24409 24425
imp 24426 89
imp 24427 89
imp 24393 24428
imp 24429 89
imp 24430 89
imp 278 24431
imp 24432 89
imp 24433 89
imp 262 24434
imp 24435 89
imp 24436 89
all 24437
imp 24438 89
imp 24439 89
all 24440
imp 24441 89
imp 24442 89
all 24443
imp 24444 89
imp 24445 89
all 24446
imp 24447 89
imp 1174 6082
all 24449
all 24450
all 24451
imp 24452 1465
imp 24453 89
imp 24454 89
imp 278 24455
imp 24456 89
imp 24457 89
imp 262 24458
imp 24459 89
imp 24460 89
all 24461
imp 24462 89
imp 24463 89
all 24464
imp 24465 89
imp 24466 89
all 24467
imp 24468 89
imp 24469 89
all 24470
imp 24471 89
+ 8441 919
= 280 24473
imp 24474 89
all 24475
imp 24476 89
imp 24477 6082
all 24478
all 24479
all 24480
+ 8452 318
s 24482
* 24483 127
s 24484
= 964 24485
imp 24486 89
all 24487
imp 24488 89
* 1 24485
+ 24490 285
= 142 24491
imp 24492 89
all 24493
imp 24494 89
imp 24495 89
imp 24489 24496
imp 24497 89
* 24483 5
s 24499
= 981 24500
imp 24501 89
all 24502
imp 24503 89
* 1 24500
+ 24505 308
= 17 24506
imp 24507 89
all 24508
imp 24509 89
imp 24510 89
imp 24504 24511
imp 24512 89
imp 24513 89
imp 24498 24514
imp 24515 89
imp 24516 89
imp 24481 24517
imp 24518 89
imp 24519 89
imp 278 24520
imp 24521 89
imp 24522 89
imp 262 24523
imp 24524 89
imp 24525 89
all 24526
imp 24527 89
imp 24528 89
all 24529
imp 24530 89
imp 24531 89
all 24532
imp 24533 89
imp 24534 89
all 24535
imp 24536 89
+ 2238 18213
= 5 24538
imp 24539 2246
imp 24540 89
imp 24537 24541
imp 24472 24542
all 24543
all 24544
all 24545
all 24546
all 24547
imp 24448 24548
all 24549
imp 1174 6283
all 24551
all 24552
all 24553
imp 24554 1465
imp 24555 89
imp 24556 89
imp 278 24557
imp 24558 89
imp 24559 89
imp 262 24560
imp 24561 89
imp 24562 89
all 24563
imp 24564 89
imp 24565 89
all 24566
imp 24567 89
imp 24568 89
all 24569
imp 24570 89
imp 24571 89
all 24572
imp 24573 89
imp 2177 6283
all 24575
all 24576
all 24577
imp 24578 2217
imp 24579 89
imp 24580 89
imp 278 24581
imp 24582 89
imp 24583 89
imp 262 24584
imp 24585 89
imp 24586 89
all 24587
imp 24588 89
imp 24589 89
all 24590
imp 24591 89
imp 24592 89
all 24593
imp 24594 89
imp 24595 89
all 24596
imp 24597 89
* 8654 17
+ 2238 24599
= 5 24600
imp 24601 2246
imp 24602 89
imp 24598 24603
imp 24574 24604
all 24605
all 24606
all 24607
all 24608
all 24609
imp 16409 24610
all 24611
all 24612
+ 6429 2112
s 24614
+ 24615 1
= 24616 327
imp 24617 89
all 24618
imp 24619 89
+ 332 24614
= 292 24621
imp 24622 89
all 24623
imp 24624 89
imp 24625 89
imp 24620 24626
imp 24627 89
imp 24628 6462
imp 24629 89
imp 317 24630
imp 301 24631
imp 1174 24632
all 24633
all 24634
all 24635
imp 24636 1465
imp 24637 89
imp 24638 89
imp 278 24639
imp 24640 89
imp 24641 89
imp 262 24642
imp 24643 89
imp 24644 89
all 24645
imp 24646 89
imp 24647 89
all 24648
imp 24649 89
imp 24650 89
all 24651
imp 24652 89
imp 24653 89
all 24654
imp 24655 89
imp 2177 24632
all 24657
all 24658
all 24659
imp 24660 2217
imp 24661 89
imp 24662 89
imp 278 24663
imp 24664 89
imp 24665 89
imp 262 24666
imp 24667 89
imp 24668 89
all 24669
imp 24670 89
imp 24671 89
all 24672
imp 24673 89
imp 24674 89
all 24675
imp 24676 89
imp 24677 89
all 24678
imp 24679 89
imp 24680 2248
imp 24656 24681
all 24682
all 24683
all 24684
all 24685
all 24686
imp 16458 24687
all 24688
all 24689
all 24690
spec 2260 318 3262
spec 24691 320 24692
spec 24613 5091 24693
spec 24550 5 24694
spec 24385 1 24695
mp 23507 24696 3262
spec 24231 292 24697
spec 24131 285 24698
spec 24010 308 24699
spec 23899 127 24700
spec 23774 17 24701
mp 23652 24702 3262
imp 7474 19132
imp 24704 89
imp 24705 89
imp 278 24706
imp 24707 89
imp 24708 89
imp 262 24709
imp 24710 89
imp 24711 89
all 24712
imp 24713 89
imp 24714 89
all 24715
imp 24716 89
imp 24717 89
all 24718
imp 24719 89
imp 24720 89
all 24721
imp 24722 89
* 292 732
+ 5091 292
* 320 734
= 24726 1
* 142 292
+ 24728 292
+ 1031 320
= 1 24730
= 24730 11592
spec 18885 142 18886
refl 24725
law 24734
subst 24732 5091 24728 24733 24735
subst 24731 24725 24729 24736 24735
+ 51 142
* 292 24738
+ 51 308
* 320 24740
= 24741 1
+ 292 24728
= 5996 11592
spec 15 292 3262
spec 24744 24728 24745
* 292 51
+ 24747 5091
* 320 51
+ 24749 1031
= 24750 1
+ 292 5091
+ 320 1031
= 24753 5996
refl 24752
law 24755
subst 24754 5091 24728 24733 24756
+ 1 1031
= 24750 24758
spec 53 292 3262
refl 24748
law 24761
subst 24759 24747 292 24760 24762
subst 24751 24752 24743 24757 24763
* 320 263
+ 24749 3556
= 24765 24766
* 318 8
+ 4975 3694
= 24768 24769
all 24770
spec 74 292 3262
spec 24771 51 24772
spec 24767 142 24773
subst 24742 24748 24743 24764 24774
subst 24742 24743 24729 24746 24775
= 24726 3556
= 734 1
+ 142 51
spec 12704 51 12705
= 1 20936
= 20936 1
+ 142 0
s 24783
+ 308 0
s 24785
= 24786 208
add0 142
law 24788
refl 24784
law 24790
subst 24787 24783 142 24789 24791
addS 142 0
law 24793
subst 24782 24784 732 24792 24794
refl 24779
law 24796
subst 24781 24779 732 24795 24797
subst 24778 24779 24738 24780 24798
refl 24724
law 24800
subst 24777 732 24738 24799 24801
subst 24727 24739 24729 24776 24802
subst 24727 24729 24725 24737 24803
subst 24723 24724 24725 24804 3262
mp 23604 24703 24805
mp 23537 3262 3262
intro 24807
intro 24808
mp 23539 24806 24809
intro 24810
dne 24811
subst 1676 17 23533 24812 7295
= 2488 2561
imp 24814 89
all 24815
imp 24816 89
= 2488 12646
imp 24818 89
all 24819
imp 24820 89
= 3415 12690
imp 24822 89
all 24823
imp 24824 89
= 3415 12691
imp 24826 89
all 24827
imp 24828 89
imp 18938 24829
imp 24825 24830
= 3556 17
imp 24832 89
all 24833
imp 24834 89
= 3556 18
imp 24836 89
all 24837
imp 24838 89
imp 4449 24839
imp 24835 24840
all 24841
spec 2265 308 3262
spec 24842 1419 24843
spec 24831 1278 24844
= 2488 285
imp 24846 89
all 24847
imp 24848 89
= 3415 292
imp 24850 89
all 24851
imp 24852 89
= 3415 5109
imp 24854 89
all 24855
imp 24856 89
imp 24853 24857
= 3556 69
imp 24859 89
all 24860
imp 24861 89
imp 24835 24862
all 24863
spec 427 308 3262
spec 24864 308 24865
spec 24858 5 24866
spec 92 308 3262
mp 24849 24867 24868
subst 18938 1767 1419 12708 24869
mp 24821 24845 24870
= 3415 17
imp 24872 89
all 24873
imp 24874 89
= 3415 69
imp 24876 89
all 24877
imp 24878 89
imp 24875 24879
spec 24864 1 24865
spec 24880 285 24881
imp 24279 18938
imp 24448 4449
all 24884
spec 24885 5 3262
spec 24883 1 24886
mp 23507 24887 3262
mp 14441 24882 24888
mp 24817 24871 24889
subst 18938 23533 17 24813 24890
mp 23532 3262 24891
intro 24892
gen 24893
mp 23509 3262 24894
intro 24895
dne 24896
mp 4281 3262 24897
intro 24898
gen 24899
mp 23512 23528 24900
intro 24901
dne 24902
intro 24903
gen 24904
gen 24905
intro 24906
gen 24907
mp 23192 23443 24908
intro 24909
gen 24910
gen 24911
gen 24912
gen 24913
gen 24914
mp 2345 23123 24915
intro 24916
= 1800 2905
imp 24918 89
all 24919
imp 24920 89
= 1275 13059
imp 24922 89
all 24923
imp 24924 89
= 12891 2905
spec 24923 8 3262
* 308 18
= 24928 1
+ 2999 1767
= 24930 1
= 1768 143
refl 1810
law 24933
subst 24932 1800 17 3262 24934
+ 1 1767
= 24930 24936
refl 12892
law 24938
subst 24937 1413 127 3262 24939
subst 24931 1810 2905 24935 24940
* 308 25
+ 2999 1275
= 24942 24943
* 285 8
+ 2935 2488
= 24945 24946
all 24947
spec 74 142 3262
spec 24948 5 24949
spec 24944 1 24950
subst 24929 12892 2905 24941 24951
mp 24926 24927 24952
intro 24953
mp 24925 3262 24954
intro 24955
gen 24956
mp 19262 3262 24957
intro 24958
dne 24959
mp 24921 3262 24960
intro 24961
gen 24962
mp 419 3262 24963
intro 24964
dne 24965
intro 24966
intro 24967
gen 24968
gen 24969
gen 24970
mp 2266 24917 24971
intro 24972
imp 20064 2148
all 24974
all 24975
all 24976
= 1436 20070
imp 24978 89
all 24979
imp 24980 89
+ 20075 320
= 142 24982
imp 24983 89
all 24984
imp 24985 89
imp 24986 89
imp 24981 24987
imp 24988 89
= 1449 20085
imp 24990 89
all 24991
imp 24992 89
+ 20090 292
= 17 24994
imp 24995 89
all 24996
imp 24997 89
imp 24998 89
imp 24993 24999
imp 25000 89
imp 25001 89
imp 24989 25002
imp 25003 89
imp 25004 89
imp 24977 25005
imp 25006 89
imp 25007 89
imp 278 25008
imp 25009 89
imp 25010 89
imp 262 25011
imp 25012 89
imp 25013 89
all 25014
imp 25015 89
imp 25016 89
all 25017
imp 25018 89
imp 25019 89
all 25020
imp 25021 89
imp 25022 89
all 25023
imp 25024 89
+ 1504 3445
= 280 25026
imp 25027 89
all 25028
imp 25029 89
imp 25030 2148
all 25031
all 25032
all 25033
+ 919 1219
s 25035
* 25036 127
s 25037
= 964 25038
imp 25039 89
all 25040
imp 25041 89
* 1 25038
+ 25043 285
= 142 25044
imp 25045 89
all 25046
imp 25047 89
imp 25048 89
imp 25042 25049
imp 25050 89
* 25036 5
s 25052
= 981 25053
imp 25054 89
all 25055
imp 25056 89
* 1 25053
+ 25058 308
= 17 25059
imp 25060 89
all 25061
imp 25062 89
imp 25063 89
imp 25057 25064
imp 25065 89
imp 25066 89
imp 25051 25067
imp 25068 89
imp 25069 89
imp 25034 25070
imp 25071 89
imp 25072 89
imp 278 25073
imp 25074 89
imp 25075 89
imp 262 25076
imp 25077 89
imp 25078 89
all 25079
imp 25080 89
imp 25081 89
all 25082
imp 25083 89
imp 25084 89
all 25085
imp 25086 89
imp 25087 89
all 25088
imp 25089 89
imp 25090 2248
imp 25025 25091
all 25092
all 25093
all 25094
all 25095
imp 2254 25096
all 25097
imp 19002 18978
imp 25099 89
imp 25100 89
imp 278 25101
imp 25102 89
imp 25103 89
imp 262 25104
imp 25105 89
imp 25106 89
all 25107
imp 25108 89
imp 25109 89
all 25110
imp 25111 89
imp 25112 89
all 25113
imp 25114 89
imp 25115 89
all 25116
imp 25117 89
+ 1175 0
= 280 25119
imp 25120 89
all 25121
imp 25122 89
imp 25123 3316
all 25124
all 25125
all 25126
* 9924 127
s 25128
= 964 25129
imp 25130 89
all 25131
imp 25132 89
* 1 25129
+ 25134 285
= 142 25135
imp 25136 89
all 25137
imp 25138 89
imp 25139 89
imp 25133 25140
imp 25141 89
* 9924 5
s 25143
= 981 25144
imp 25145 89
all 25146
imp 25147 89
* 1 25144
+ 25149 308
= 17 25150
imp 25151 89
all 25152
imp 25153 89
imp 25154 89
imp 25148 25155
imp 25156 89
imp 25157 89
imp 25142 25158
imp 25159 89
imp 25160 89
imp 25127 25161
imp 25162 89
imp 25163 89
imp 278 25164
imp 25165 89
imp 25166 89
imp 262 25167
imp 25168 89
imp 25169 89
all 25170
imp 25171 89
imp 25172 89
all 25173
imp 25174 89
imp 25175 89
all 25176
imp 25177 89
imp 25178 89
all 25179
imp 25180 89
* 5091 17
+ 2243 25182
= 5 25183
imp 25184 18142
imp 25185 89
imp 25181 25186
imp 25118 25187
all 25188
all 25189
all 25190
all 25191
ind 2254
* 1031 127
+ 2488 25194
= 17 25195
imp 7303 19005
imp 25197 89
imp 25198 89
imp 278 25199
imp 25200 89
imp 25201 89
imp 262 25202
imp 25203 89
imp 25204 89
all 25205
imp 25206 89
imp 25207 89
all 25208
imp 25209 89
imp 25210 89
all 25211
imp 25212 89
imp 25213 89
all 25214
imp 25215 89
imp 25216 19027
imp 7355 1368
imp 25218 89
imp 25219 89
imp 278 25220
imp 25221 89
imp 25222 89
imp 262 25223
imp 25224 89
imp 25225 89
all 25226
imp 25227 89
imp 25228 89
all 25229
imp 25230 89
imp 25231 89
all 25232
imp 25233 89
imp 25234 89
all 25235
imp 25236 89
imp 25237 1391
all 25238
+ 3722 1300
s 25240
+ 25241 1
= 25242 327
imp 25243 89
all 25244
imp 25245 89
+ 332 25240
= 292 25247
imp 25248 89
all 25249
imp 25250 89
imp 25251 89
imp 25246 25252
imp 25253 89
imp 25254 3755
imp 25255 89
imp 317 25256
imp 301 25257
imp 284 25258
all 25259
all 25260
all 25261
imp 25262 1368
imp 25263 89
imp 25264 89
imp 278 25265
imp 25266 89
imp 25267 89
imp 262 25268
imp 25269 89
imp 25270 89
all 25271
imp 25272 89
imp 25273 89
all 25274
imp 25275 89
imp 25276 89
all 25277
imp 25278 89
imp 25279 89
all 25280
imp 25281 89
imp 25282 1391
all 25283
all 25284
spec 1395 320 3262
spec 25285 292 25286
spec 25239 127 25287
spec 25217 17 25288
mp 25118 25289 3262
mp 18945 3262 3262
intro 25291
intro 25292
mp 18946 25290 25293
intro 25294
dne 25295
subst 20930 127 51 25296 20932
* 285 51
* 1031 1
+ 25298 25299
= 17 25300
mp 18946 25290 19157
intro 25302
dne 25303
subst 1676 17 0 25304 7295
* 308 51
* 5091 0
+ 25306 25307
* 1031 0
+ 25298 25309
= 1 25310
= 25310 1
add0 308
law 25313
+ 308 25307
+ 285 25309
= 25316 3176
= 25309 1
* 24728 0
mul0 24728
law 25320
* 1 0
= 25309 25322
refl 25307
law 25324
subst 25323 5091 24728 24733 25325
subst 25318 25319 0 25321 25326
refl 25315
law 25328
subst 25317 25307 0 25327 25329
+ 1 25309
= 25310 25331
spec 53 308 3262
refl 25308
law 25334
subst 25332 25306 308 25333 25335
subst 25312 25315 24785 25330 25336
subst 25312 24785 308 25314 25337
subst 25311 25308 308 25338 25335
= 5 308
imp 20930 89
imp 25340 25341
= 3444 3323
imp 25343 89
all 25344
imp 25345 89
+ 3328 914
= 142 25347
imp 25348 89
all 25349
imp 25350 89
imp 25351 89
imp 25346 25352
imp 25353 89
= 3064 3338
imp 25355 89
all 25356
imp 25357 89
+ 3343 318
= 17 25359
imp 25360 89
all 25361
imp 25362 89
imp 25363 89
imp 25358 25364
imp 25365 89
imp 25366 89
imp 25354 25367
imp 25368 89
imp 25369 89
imp 3320 25370
imp 25371 89
imp 25372 89
imp 278 25373
imp 25374 89
imp 25375 89
imp 262 25376
imp 25377 89
imp 25378 89
all 25379
imp 25380 89
imp 25381 89
all 25382
imp 25383 89
imp 25384 89
all 25385
imp 25386 89
imp 25387 89
all 25388
imp 25389 89
= 1449 3447
imp 25391 89
all 25392
imp 25393 89
+ 3452 292
= 142 25395
imp 25396 89
all 25397
imp 25398 89
imp 25399 89
imp 25394 25400
imp 25401 89
= 964 3462
imp 25403 89
all 25404
imp 25405 89
+ 3467 285
= 17 25407
imp 25408 89
all 25409
imp 25410 89
imp 25411 89
imp 25406 25412
imp 25413 89
imp 25414 89
imp 25402 25415
imp 25416 89
imp 25417 89
imp 3443 25418
imp 25419 89
imp 25420 89
imp 278 25421
imp 25422 89
imp 25423 89
imp 262 25424
imp 25425 89
imp 25426 89
all 25427
imp 25428 89
imp 25429 89
all 25430
imp 25431 89
imp 25432 89
all 25433
imp 25434 89
imp 25435 89
all 25436
imp 25437 89
imp 23616 3670
imp 25439 89
imp 25440 89
imp 3443 25441
imp 25442 89
imp 25443 89
imp 278 25444
imp 25445 89
imp 25446 89
imp 262 25447
imp 25448 89
imp 25449 89
all 25450
imp 25451 89
imp 25452 89
all 25453
imp 25454 89
imp 25455 89
all 25456
imp 25457 89
imp 25458 89
all 25459
imp 25460 89
= 17 285
imp 25462 202
imp 25463 89
imp 25461 25464
imp 25438 25465
imp 3585 16909
imp 25467 89
imp 25468 89
imp 278 25469
imp 25470 89
imp 25471 89
imp 262 25472
imp 25473 89
imp 25474 89
all 25475
imp 25476 89
imp 25477 89
all 25478
imp 25479 89
imp 25480 89
all 25481
imp 25482 89
imp 25483 89
all 25484
imp 25485 89
imp 19637 1490
imp 25486 25487
all 25488
= 3064 3766
imp 25490 89
all 25491
imp 25492 89
+ 3771 318
= 142 25494
imp 25495 89
all 25496
imp 25497 89
imp 25498 89
imp 25493 25499
imp 25500 89
imp 25501 3795
imp 25502 89
imp 25503 89
imp 3763 25504
imp 25505 89
imp 25506 89
imp 278 25507
imp 25508 89
imp 25509 89
imp 262 25510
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
imp 25521 89
all 25522
imp 25523 89
= 964 3766
imp 25525 89
all 25526
imp 25527 89
+ 3771 285
= 142 25529
imp 25530 89
all 25531
imp 25532 89
imp 25533 89
imp 25528 25534
imp 25535 89
= 981 3781
imp 25537 89
all 25538
imp 25539 89
+ 3786 308
= 17 25541
imp 25542 89
all 25543
imp 25544 89
imp 25545 89
imp 25540 25546
imp 25547 89
imp 25548 89
imp 25536 25549
imp 25550 89
imp 25551 89
imp 3763 25552
imp 25553 89
imp 25554 89
imp 278 25555
imp 25556 89
imp 25557 89
imp 262 25558
imp 25559 89
imp 25560 89
all 25561
imp 25562 89
imp 25563 89
all 25564
imp 25565 89
imp 25566 89
all 25567
imp 25568 89
imp 25569 89
all 25570
imp 25571 89
= 142 5
imp 25573 1488
imp 25574 89
imp 25572 25575
imp 25524 25576
all 25577
all 25578
= 964 3944
imp 25580 89
all 25581
imp 25582 89
+ 3949 285
= 142 25584
imp 25585 89
all 25586
imp 25587 89
imp 25588 89
imp 25583 25589
imp 25590 89
imp 25591 4738
imp 25592 89
imp 25593 89
imp 3941 25594
imp 25595 89
imp 25596 89
imp 278 25597
imp 25598 89
imp 25599 89
imp 262 25600
imp 25601 89
imp 25602 89
all 25603
imp 25604 89
imp 25605 89
all 25606
imp 25607 89
imp 25608 89
all 25609
imp 25610 89
imp 25611 89
all 25612
imp 25613 89
imp 25614 1490
imp 3996 25615
all 25616
all 25617
all 25618
imp 4112 1465
imp 25620 89
imp 25621 89
imp 278 25622
imp 25623 89
imp 25624 89
imp 262 25625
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
imp 25636 89
all 25637
imp 25638 89
imp 4132 1490
imp 25639 25640
all 25641
all 25642
all 25643
all 25644
+ 4149 1178
s 25646
+ 25647 1
= 25648 327
imp 25649 89
all 25650
imp 25651 89
+ 332 25646
= 292 25653
imp 25654 89
all 25655
imp 25656 89
imp 25657 89
imp 25652 25658
imp 25659 89
imp 25660 4181
imp 25661 89
imp 317 25662
imp 301 25663
imp 1174 25664
all 25665
all 25666
all 25667
imp 25668 1465
imp 25669 89
imp 25670 89
imp 278 25671
imp 25672 89
imp 25673 89
imp 262 25674
imp 25675 89
imp 25676 89
all 25677
imp 25678 89
imp 25679 89
all 25680
imp 25681 89
imp 25682 89
all 25683
imp 25684 89
imp 25685 89
all 25686
imp 25687 89
imp 25668 1253
imp 25689 89
imp 25690 89
imp 278 25691
imp 25692 89
imp 25693 89
imp 262 25694
imp 25695 89
imp 25696 89
all 25697
imp 25698 89
imp 25699 89
all 25700
imp 25701 89
imp 25702 89
all 25703
imp 25704 89
imp 25705 89
all 25706
imp 25707 89
imp 25708 1490
imp 25688 25709
all 25710
all 25711
all 25712
all 25713
all 25714
spec 1498 320 3262
spec 25715 292 25716
spec 25645 285 25717
spec 25619 5 25718
spec 25579 1 25719
spec 25489 308 25720
spec 25466 142 25721
imp 19870 23409
imp 25723 89
imp 25724 89
imp 278 25725
imp 25726 89
imp 25727 89
imp 262 25728
imp 25729 89
imp 25730 89
all 25731
imp 25732 89
imp 25733 89
all 25734
imp 25735 89
imp 25736 89
all 25737
imp 25738 89
imp 25739 89
all 25740
imp 25741 89
+ 285 0
add0 285
law 25744
subst 25742 25743 285 25745 3262
mp 20142 25722 25746
mp 25390 25747 3262
mp 25340 3262 3262
intro 25749
intro 25750
mp 25342 25748 25751
intro 25752
dne 25753
subst 1487 308 25308 25339 25754
subst 25301 0 17 25305 25755
subst 25196 51 127 25297 25756
mp 25184 3262 25757
+ 2238 1275
= 5 25759
+ 2488 25306
= 5 25761
* 308 0
* 142 51
+ 25763 25764
* 285 0
+ 25766 25306
= 1 25767
= 25767 1
+ 0 142
spec 3 142 3262
+ 0 25764
+ 0 25306
= 25773 2
spec 53 142 3262
refl 25772
law 25776
subst 25774 25764 142 25775 25777
+ 1 25306
= 25767 25779
mul0 308
law 25781
refl 25765
law 25783
subst 25780 25763 0 25782 25784
subst 25769 25772 25770 25778 25785
subst 25769 25770 142 25771 25786
subst 25768 25765 142 25787 25784
mp 20930 3262 3262
intro 25789
intro 25790
mp 25342 25748 25791
intro 25792
dne 25793
subst 119 142 25765 25788 25794
subst 25762 0 17 25305 25795
subst 25760 51 127 25297 25796
mp 18141 25758 25797
intro 25798
intro 25799
intro 25800
gen 25801
gen 25802
gen 25803
gen 25804
mp 25192 25193 25805
imp 3278 3759
all 25807
all 25808
all 25809
imp 25810 3531
imp 25811 89
imp 25812 89
imp 278 25813
imp 25814 89
imp 25815 89
imp 262 25816
imp 25817 89
imp 25818 89
all 25819
imp 25820 89
imp 25821 89
all 25822
imp 25823 89
imp 25824 89
all 25825
imp 25826 89
imp 25827 89
all 25828
imp 25829 89
+ 1316 3871
= 308 25831
+ 5 11297
= 142 25833
imp 25834 89
imp 25832 25835
imp 25836 89
imp 25837 89
imp 25830 25838
imp 25839 89
imp 25840 89
all 25841
imp 25842 89
imp 25843 89
all 25844
= 280 3587
imp 25846 89
all 25847
imp 25848 89
imp 25849 3059
all 25850
all 25851
all 25852
s 1021
* 25854 127
s 25855
= 3064 25856
imp 25857 89
all 25858
imp 25859 89
* 1 25856
+ 25861 318
= 142 25862
imp 25863 89
all 25864
imp 25865 89
imp 25866 89
imp 25860 25867
imp 25868 89
* 25854 5
s 25870
= 981 25871
imp 25872 89
all 25873
imp 25874 89
* 1 25871
+ 25876 308
= 17 25877
imp 25878 89
all 25879
imp 25880 89
imp 25881 89
imp 25875 25882
imp 25883 89
imp 25884 89
imp 25869 25885
imp 25886 89
imp 25887 89
imp 25853 25888
imp 25889 89
imp 25890 89
imp 278 25891
imp 25892 89
imp 25893 89
imp 262 25894
imp 25895 89
imp 25896 89
all 25897
imp 25898 89
imp 25899 89
all 25900
imp 25901 89
imp 25902 89
all 25903
imp 25904 89
imp 25905 89
all 25906
imp 25907 89
imp 3439 3937
all 25909
all 25910
all 25911
imp 25912 3673
imp 25913 89
imp 25914 89
imp 278 25915
imp 25916 89
imp 25917 89
imp 262 25918
imp 25919 89
imp 25920 89
all 25921
imp 25922 89
imp 25923 89
all 25924
imp 25925 89
imp 25926 89
all 25927
imp 25928 89
imp 25929 89
all 25930
imp 25931 89
+ 938 4021
= 285 25933
+ 5 9993
= 17 25935
imp 25936 89
imp 25934 25937
imp 25938 89
imp 25939 89
imp 25932 25940
imp 25941 89
imp 25942 89
all 25943
imp 25944 89
imp 25945 89
all 25946
imp 25947 89
imp 25908 25948
= 280 3764
imp 25950 89
all 25951
imp 25952 89
imp 25953 3759
all 25954
all 25955
all 25956
s 3321
* 25958 127
s 25959
= 964 25960
imp 25961 89
all 25962
imp 25963 89
* 1 25960
+ 25965 285
= 142 25966
imp 25967 89
all 25968
imp 25969 89
imp 25970 89
imp 25964 25971
imp 25972 89
* 25958 5
s 25974
= 981 25975
imp 25976 89
all 25977
imp 25978 89
* 1 25975
+ 25980 308
= 17 25981
imp 25982 89
all 25983
imp 25984 89
imp 25985 89
imp 25979 25986
imp 25987 89
imp 25988 89
imp 25973 25989
imp 25990 89
imp 25991 89
imp 25957 25992
imp 25993 89
imp 25994 89
imp 278 25995
imp 25996 89
imp 25997 89
imp 262 25998
imp 25999 89
imp 26000 89
all 26001
imp 26002 89
imp 26003 89
all 26004
imp 26005 89
imp 26006 89
all 26007
imp 26008 89
imp 26009 89
all 26010
imp 26011 89
imp 3581 4084
all 26013
all 26014
all 26015
imp 26016 3850
imp 26017 89
imp 26018 89
imp 278 26019
imp 26020 89
imp 26021 89
imp 262 26022
imp 26023 89
imp 26024 89
all 26025
imp 26026 89
imp 26027 89
all 26028
imp 26029 89
imp 26030 89
all 26031
imp 26032 89
imp 26033 89
all 26034
imp 26035 89
+ 4407 11268
= 127 26037
+ 5 12186
= 17 26039
imp 26040 89
imp 26038 26041
imp 26042 89
imp 26043 89
imp 26036 26044
imp 26045 89
imp 26046 89
all 26047
imp 26048 89
imp 26049 89
all 26050
imp 26051 89
imp 26012 26052
all 26053
imp 1025 3937
all 26055
all 26056
all 26057
imp 26058 1150
imp 26059 89
imp 26060 89
imp 278 26061
imp 26062 89
imp 26063 89
imp 262 26064
imp 26065 89
imp 26066 89
all 26067
imp 26068 89
imp 26069 89
all 26070
imp 26071 89
imp 26072 89
all 26073
imp 26074 89
imp 26075 89
all 26076
imp 26077 89
imp 24135 1253
imp 26079 89
imp 26080 89
imp 278 26081
imp 26082 89
imp 26083 89
imp 262 26084
imp 26085 89
imp 26086 89
all 26087
imp 26088 89
imp 26089 89
all 26090
imp 26091 89
imp 26092 89
all 26093
imp 26094 89
imp 26095 89
all 26096
imp 26097 89
+ 1194 12260
= 127 26099
+ 5 9864
= 17 26101
imp 26102 89
imp 26100 26103
imp 26104 89
imp 26105 89
imp 26098 26106
imp 26107 89
imp 26108 89
all 26109
imp 26110 89
imp 26111 89
all 26112
imp 26113 89
imp 26078 26114
all 26115
all 26116
imp 1025 16434
all 26118
all 26119
all 26120
imp 26121 1150
imp 26122 89
imp 26123 89
imp 278 26124
imp 26125 89
imp 26126 89
imp 262 26127
imp 26128 89
imp 26129 89
all 26130
imp 26131 89
imp 26132 89
all 26133
imp 26134 89
imp 26135 89
all 26136
imp 26137 89
imp 26138 89
all 26139
imp 26140 89
+ 4877 1178
s 26142
+ 26143 1
= 26144 327
imp 26145 89
all 26146
imp 26147 89
+ 332 26142
= 292 26149
imp 26150 89
all 26151
imp 26152 89
imp 26153 89
imp 26148 26154
imp 26155 89
imp 26156 4909
imp 26157 89
imp 317 26158
imp 301 26159
imp 1174 26160
all 26161
all 26162
all 26163
imp 26164 1253
imp 26165 89
imp 26166 89
imp 278 26167
imp 26168 89
imp 26169 89
imp 262 26170
imp 26171 89
imp 26172 89
all 26173
imp 26174 89
imp 26175 89
all 26176
imp 26177 89
imp 26178 89
all 26179
imp 26180 89
imp 26181 89
all 26182
imp 26183 89
+ 1522 1275
= 127 26185
+ 5 9975
= 17 26187
imp 26188 89
imp 26186 26189
imp 26190 89
imp 26191 89
imp 26184 26192
imp 26193 89
imp 26194 89
all 26195
imp 26196 89
imp 26197 89
all 26198
imp 26199 89
imp 26141 26200
all 26201
all 26202
all 26203
spec 1297 318 3262
spec 26204 320 26205
spec 26117 142 26206
spec 26054 127 26207
spec 25949 17 26208
mp 25025 26209 3262
* 318 285
* 26211 127
+ 5091 26212
= 17 26213
+ 8945 12451
= 5 26215
imp 26216 89
imp 26214 26217
imp 26218 89
* 2276 142
+ 1031 26220
= 127 26221
* 320 142
* 292 308
+ 26223 26224
= 17 26225
imp 26226 89
imp 26222 26227
imp 26228 89
+ 3721 2111
= 280 26230
imp 26231 89
all 26232
imp 26233 89
imp 26234 4084
all 26235
all 26236
all 26237
+ 2111 1177
s 26239
* 26240 127
s 26241
= 964 26242
imp 26243 89
all 26244
imp 26245 89
* 1 26242
+ 26247 285
= 142 26248
imp 26249 89
all 26250
imp 26251 89
imp 26252 89
imp 26246 26253
imp 26254 89
* 26240 5
s 26256
= 981 26257
imp 26258 89
all 26259
imp 26260 89
* 1 26257
+ 26262 308
= 17 26263
imp 26264 89
all 26265
imp 26266 89
imp 26267 89
imp 26261 26268
imp 26269 89
imp 26270 89
imp 26255 26271
imp 26272 89
imp 26273 89
imp 26238 26274
imp 26275 89
imp 26276 89
imp 278 26277
imp 26278 89
imp 26279 89
imp 262 26280
imp 26281 89
imp 26282 89
all 26283
imp 26284 89
imp 26285 89
all 26286
imp 26287 89
imp 26288 89
all 26289
imp 26290 89
imp 26291 89
all 26292
imp 26293 89
= 308 26037
= 142 26039
imp 26296 89
imp 26295 26297
imp 26298 89
imp 26299 89
imp 26294 26300
imp 26301 89
imp 26302 89
all 26303
imp 26304 89
imp 26305 89
all 26306
+ 2109 1175
s 26308
= 280 26309
imp 26310 89
all 26311
imp 26312 89
imp 26313 3759
all 26314
all 26315
all 26316
+ 1175 921
s 26318
s 26319
* 26320 127
s 26321
= 1436 26322
imp 26323 89
all 26324
imp 26325 89
* 1 26322
+ 26327 320
= 142 26328
imp 26329 89
all 26330
imp 26331 89
imp 26332 89
imp 26326 26333
imp 26334 89
* 26320 5
s 26336
= 1449 26337
imp 26338 89
all 26339
imp 26340 89
* 1 26337
+ 26342 292
= 17 26343
imp 26344 89
all 26345
imp 26346 89
imp 26347 89
imp 26341 26348
imp 26349 89
imp 26350 89
imp 26335 26351
imp 26352 89
imp 26353 89
imp 26317 26354
imp 26355 89
imp 26356 89
imp 278 26357
imp 26358 89
imp 26359 89
imp 262 26360
imp 26361 89
imp 26362 89
all 26363
imp 26364 89
imp 26365 89
all 26366
imp 26367 89
imp 26368 89
all 26369
imp 26370 89
imp 26371 89
all 26372
imp 26373 89
+ 3021 1504
s 26375
= 280 26376
imp 26377 89
all 26378
imp 26379 89
imp 26380 3937
all 26381
all 26382
all 26383
s 2173
s 26385
* 26386 127
s 26387
= 3064 26388
imp 26389 89
all 26390
imp 26391 89
* 1 26388
+ 26393 318
= 142 26394
imp 26395 89
all 26396
imp 26397 89
imp 26398 89
imp 26392 26399
imp 26400 89
* 26386 5
s 26402
= 981 26403
imp 26404 89
all 26405
imp 26406 89
* 1 26403
+ 26408 308
= 17 26409
imp 26410 89
all 26411
imp 26412 89
imp 26413 89
imp 26407 26414
imp 26415 89
imp 26416 89
imp 26401 26417
imp 26418 89
imp 26419 89
imp 26384 26420
imp 26421 89
imp 26422 89
imp 278 26423
imp 26424 89
imp 26425 89
imp 262 26426
imp 26427 89
imp 26428 89
all 26429
imp 26430 89
imp 26431 89
all 26432
imp 26433 89
imp 26434 89
all 26435
imp 26436 89
imp 26437 89
all 26438
imp 26439 89
+ 3899 2109
= 280 26441
imp 26442 89
all 26443
imp 26444 89
imp 26445 4847
all 26446
all 26447
all 26448
* 26309 127
s 26450
= 964 26451
imp 26452 89
all 26453
imp 26454 89
* 1 26451
+ 26456 285
= 142 26457
imp 26458 89
all 26459
imp 26460 89
imp 26461 89
imp 26455 26462
imp 26463 89
* 26309 5
s 26465
= 981 26466
imp 26467 89
all 26468
imp 26469 89
* 1 26466
+ 26471 308
= 17 26472
imp 26473 89
all 26474
imp 26475 89
imp 26476 89
imp 26470 26477
imp 26478 89
imp 26479 89
imp 26464 26480
imp 26481 89
imp 26482 89
imp 26449 26483
imp 26484 89
imp 26485 89
imp 278 26486
imp 26487 89
imp 26488 89
imp 262 26489
imp 26490 89
imp 26491 89
all 26492
imp 26493 89
imp 26494 89
all 26495
imp 26496 89
imp 26497 89
all 26498
imp 26499 89
imp 26500 89
all 26501
imp 26502 89
= 285 26099
imp 26504 26103
imp 26505 89
imp 26506 89
imp 26503 26507
imp 26508 89
imp 26509 89
all 26510
imp 26511 89
imp 26512 89
all 26513
imp 26514 89
imp 26440 26515
s 26230
= 280 26517
imp 26518 89
all 26519
imp 26520 89
imp 26521 4084
all 26522
all 26523
all 26524
s 26240
* 26526 127
s 26527
= 964 26528
imp 26529 89
all 26530
imp 26531 89
* 1 26528
+ 26533 285
= 142 26534
imp 26535 89
all 26536
imp 26537 89
imp 26538 89
imp 26532 26539
imp 26540 89
* 26526 5
s 26542
= 981 26543
imp 26544 89
all 26545
imp 26546 89
* 1 26543
+ 26548 308
= 17 26549
imp 26550 89
all 26551
imp 26552 89
imp 26553 89
imp 26547 26554
imp 26555 89
imp 26556 89
imp 26541 26557
imp 26558 89
imp 26559 89
imp 26525 26560
imp 26561 89
imp 26562 89
imp 278 26563
imp 26564 89
imp 26565 89
imp 262 26566
imp 26567 89
imp 26568 89
all 26569
imp 26570 89
imp 26571 89
all 26572
imp 26573 89
imp 26574 89
all 26575
imp 26576 89
imp 26577 89
all 26578
imp 26579 89
+ 4046 3021
= 280 26581
imp 26582 89
all 26583
imp 26584 89
imp 26585 5911
all 26586
all 26587
all 26588
* 26376 127
s 26590
= 964 26591
imp 26592 89
all 26593
imp 26594 89
* 1 26591
+ 26596 285
= 142 26597
imp 26598 89
all 26599
imp 26600 89
imp 26601 89
imp 26595 26602
imp 26603 89
* 26376 5
s 26605
= 981 26606
imp 26607 89
all 26608
imp 26609 89
* 1 26606
+ 26611 308
= 17 26612
imp 26613 89
all 26614
imp 26615 89
imp 26616 89
imp 26610 26617
imp 26618 89
imp 26619 89
imp 26604 26620
imp 26621 89
imp 26622 89
imp 26589 26623
imp 26624 89
imp 26625 89
imp 278 26626
imp 26627 89
imp 26628 89
imp 262 26629
imp 26630 89
imp 26631 89
all 26632
imp 26633 89
imp 26634 89
all 26635
imp 26636 89
imp 26637 89
all 26638
imp 26639 89
imp 26640 89
all 26641
imp 26642 89
+ 1522 9863
= 127 26644
imp 26645 26189
imp 26646 89
imp 26647 89
imp 26643 26648
imp 26649 89
imp 26650 89
all 26651
imp 26652 89
imp 26653 89
all 26654
imp 26655 89
imp 26580 26656
all 26657
imp 1025 4847
all 26659
all 26660
all 26661
imp 26662 1150
imp 26663 89
imp 26664 89
imp 278 26665
imp 26666 89
imp 26667 89
imp 262 26668
imp 26669 89
imp 26670 89
all 26671
imp 26672 89
imp 26673 89
all 26674
imp 26675 89
imp 26676 89
all 26677
imp 26678 89
imp 26679 89
all 26680
imp 26681 89
imp 24452 1253
imp 26683 89
imp 26684 89
imp 278 26685
imp 26686 89
imp 26687 89
imp 262 26688
imp 26689 89
imp 26690 89
all 26691
imp 26692 89
imp 26693 89
all 26694
imp 26695 89
imp 26696 89
all 26697
imp 26698 89
imp 26699 89
all 26700
imp 26701 89
+ 3296 9904
= 127 26703
* 1 2111
+ 5 26705
= 17 26706
imp 26707 89
imp 26704 26708
imp 26709 89
imp 26710 89
imp 26702 26711
imp 26712 89
imp 26713 89
all 26714
imp 26715 89
imp 26716 89
all 26717
imp 26718 89
imp 26682 26719
all 26720
all 26721
+ 318 285
imp 1025 4913
all 26724
all 26725
all 26726
imp 26727 1150
imp 26728 89
imp 26729 89
imp 278 26730
imp 26731 89
imp 26732 89
imp 262 26733
imp 26734 89
imp 26735 89
all 26736
imp 26737 89
imp 26738 89
all 26739
imp 26740 89
imp 26741 89
all 26742
imp 26743 89
imp 26744 89
all 26745
imp 26746 89
+ 6246 1178
s 26748
+ 26749 1
= 26750 327
imp 26751 89
all 26752
imp 26753 89
+ 332 26748
= 292 26755
imp 26756 89
all 26757
imp 26758 89
imp 26759 89
imp 26754 26760
imp 26761 89
imp 26762 6279
imp 26763 89
imp 317 26764
imp 301 26765
imp 1174 26766
all 26767
all 26768
all 26769
imp 26770 1253
imp 26771 89
imp 26772 89
imp 278 26773
imp 26774 89
imp 26775 89
imp 262 26776
imp 26777 89
imp 26778 89
all 26779
imp 26780 89
imp 26781 89
all 26782
imp 26783 89
imp 26784 89
all 26785
imp 26786 89
imp 26787 89
all 26788
imp 26789 89
+ 2128 1275
= 127 26791
* 1 2109
+ 5 26793
= 17 26794
imp 26795 89
imp 26792 26796
imp 26797 89
imp 26798 89
imp 26790 26799
imp 26800 89
imp 26801 89
all 26802
imp 26803 89
imp 26804 89
all 26805
imp 26806 89
imp 26747 26807
all 26808
all 26809
all 26810
spec 1297 921 3262
spec 26811 914 26812
spec 26722 26723 26813
spec 26658 127 26814
spec 26516 17 26815
imp 6859 19132
imp 26817 89
imp 26818 89
imp 278 26819
imp 26820 89
imp 26821 89
imp 262 26822
imp 26823 89
imp 26824 89
all 26825
imp 26826 89
imp 26827 89
all 26828
imp 26829 89
imp 26830 89
all 26831
imp 26832 89
imp 26833 89
all 26834
imp 26835 89
+ 318 963
s 26723
+ 914 965
= 26839 1
+ 285 318
+ 51 26841
+ 914 292
s 26843
= 1 26844
= 26844 1
+ 26841 51
+ 292 914
+ 26848 51
= 26849 1
+ 51 318
+ 285 26851
+ 292 263
+ 51 5846
= 26853 26854
+ 320 8
+ 5 5996
= 26856 26857
all 26858
spec 34 285 3262
spec 26859 51 26860
spec 26855 318 26861
+ 285 3576
+ 292 3715
= 26864 5846
+ 1 914
= 4996 26866
spec 15 318 3262
spec 26867 51 26868
refl 26863
law 26870
subst 26865 3576 26851 26869 26871
+ 26848 1
+ 292 4996
= 26873 26874
+ 320 5
+ 26876 1
= 26877 26856
all 26878
spec 23 285 3262
spec 26879 318 26880
spec 26875 51 26881
subst 26850 26863 26852 26872 26882
subst 26850 26852 26842 26862 26883
s 26841
= 1 26849
+ 26841 0
s 26887
+ 26848 0
s 26889
= 26890 208
add0 26841
law 26892
refl 26888
law 26894
subst 26891 26887 26841 26893 26895
addS 26841 0
law 26897
subst 26850 26888 26885 26896 26898
refl 26847
law 26900
subst 26886 26847 26885 26899 26901
= 26844 208
spec 26867 285 26868
refl 26838
law 26905
subst 26903 26723 26841 26904 26906
subst 26846 26885 26847 26902 26907
subst 26846 26847 26842 26884 26908
subst 26845 26838 26842 26909 26906
+ 318 11586
+ 914 11600
= 26912 1
+ 51 26723
+ 51 26843
= 26915 263
refl 26914
law 26917
subst 26916 26723 26841 26904 26918
+ 914 263
+ 51 4996
= 26920 26921
+ 921 8
+ 5 5009
= 26923 26924
all 26925
spec 34 318 3262
spec 26926 51 26927
spec 26922 285 26928
subst 26913 26914 26842 26919 26929
= 26839 4996
= 965 1
= 5846 11588
spec 15 285 3262
spec 26933 51 26934
= 1 3273
= 3273 1
s 25743
+ 292 0
s 26939
= 26940 208
refl 26938
law 26942
subst 26941 25743 285 25745 26943
addS 285 0
law 26945
subst 26937 26938 963 26944 26946
refl 2418
law 26948
subst 26936 2418 963 26947 26949
subst 26932 2418 11586 26935 26950
refl 26837
law 26952
subst 26931 963 11586 26951 26953
subst 26840 26911 26842 26930 26954
subst 26840 26842 26838 26910 26955
subst 26836 26837 26838 26956 3262
mp 26374 26816 26957
* 921 320
* 26959 308
+ 26211 26960
= 142 26961
* 318 308
* 320 285
+ 26963 26964
= 127 26965
imp 26966 89
imp 26962 26967
imp 26968 89
* 23452 285
+ 2276 26970
= 308 26971
* 914 285
* 318 292
+ 26973 26974
= 142 26975
imp 26976 89
imp 26972 26977
imp 26978 89
* 2267 292
+ 26959 26980
= 1 26981
subst 11434 308 26037 3262 11629
+ 9864 1178
= 26984 26981
* 23452 17
+ 9297 26986
= 5 26987
+ 6218 4453
= 1 26989
imp 26990 89
imp 26988 26991
imp 26016 16909
imp 26993 89
imp 26994 89
imp 278 26995
imp 26996 89
imp 26997 89
imp 262 26998
imp 26999 89
imp 27000 89
all 27001
imp 27002 89
imp 27003 89
all 27004
imp 27005 89
imp 27006 89
all 27007
imp 27008 89
imp 27009 89
all 27010
imp 27011 89
imp 3720 4847
all 27013
all 27014
all 27015
= 1436 3781
imp 27017 89
all 27018
imp 27019 89
+ 3786 320
= 17 27021
imp 27022 89
all 27023
imp 27024 89
imp 27025 89
imp 27020 27026
imp 27027 89
imp 27028 89
imp 25501 27029
imp 27030 89
imp 27031 89
imp 27016 27032
imp 27033 89
imp 27034 89
imp 278 27035
imp 27036 89
imp 27037 89
imp 262 27038
imp 27039 89
imp 27040 89
all 27041
imp 27042 89
imp 27043 89
all 27044
imp 27045 89
imp 27046 89
all 27047
imp 27048 89
imp 27049 89
all 27050
imp 27051 89
= 1449 26451
imp 27053 89
all 27054
imp 27055 89
+ 26456 292
= 142 27057
imp 27058 89
all 27059
imp 27060 89
imp 27061 89
imp 27056 27062
imp 27063 89
imp 27064 26480
imp 27065 89
imp 27066 89
imp 26449 27067
imp 27068 89
imp 27069 89
imp 278 27070
imp 27071 89
imp 27072 89
imp 262 27073
imp 27074 89
imp 27075 89
all 27076
imp 27077 89
imp 27078 89
all 27079
imp 27080 89
imp 27081 89
all 27082
imp 27083 89
imp 27084 89
all 27085
imp 27086 89
* 921 142
* 2267 127
+ 27088 27089
= 17 27090
+ 11963 4454
= 1 27092
imp 27093 89
imp 27091 27094
imp 27095 89
imp 27087 27096
imp 27052 27097
imp 3898 5911
all 27099
all 27100
all 27101
= 3444 3944
imp 27103 89
all 27104
imp 27105 89
+ 3949 914
= 142 27107
imp 27108 89
all 27109
imp 27110 89
imp 27111 89
imp 27106 27112
imp 27113 89
= 3064 3959
imp 27115 89
all 27116
imp 27117 89
+ 3964 318
= 17 27119
imp 27120 89
all 27121
imp 27122 89
imp 27123 89
imp 27118 27124
imp 27125 89
imp 27126 89
imp 27114 27127
imp 27128 89
imp 27129 89
imp 27102 27130
imp 27131 89
imp 27132 89
imp 278 27133
imp 27134 89
imp 27135 89
imp 262 27136
imp 27137 89
imp 27138 89
all 27139
imp 27140 89
imp 27141 89
all 27142
imp 27143 89
imp 27144 89
all 27145
imp 27146 89
imp 27147 89
all 27148
imp 27149 89
* 919 308
* 9858 142
+ 27151 27152
= 5 27153
+ 11767 17816
= 1 27155
imp 27156 89
imp 27154 27157
imp 27158 89
imp 26643 27159
imp 27150 27160
all 27161
imp 4766 6082
all 27163
all 27164
all 27165
= 3586 4773
imp 27167 89
all 27168
imp 27169 89
+ 4778 921
= 142 27171
imp 27172 89
all 27173
imp 27174 89
imp 27175 89
imp 27170 27176
imp 27177 89
imp 27178 24035
imp 27179 89
imp 27180 89
imp 27166 27181
imp 27182 89
imp 27183 89
imp 278 27184
imp 27185 89
imp 27186 89
imp 262 27187
imp 27188 89
imp 27189 89
all 27190
imp 27191 89
imp 27192 89
all 27193
imp 27194 89
imp 27195 89
all 27196
imp 27197 89
imp 27198 89
all 27199
imp 27200 89
+ 4148 3721
= 280 27202
imp 27203 89
all 27204
imp 27205 89
imp 27206 6082
all 27207
all 27208
all 27209
* 26517 127
s 27211
= 964 27212
imp 27213 89
all 27214
imp 27215 89
* 1 27212
+ 27217 285
= 142 27218
imp 27219 89
all 27220
imp 27221 89
imp 27222 89
imp 27216 27223
imp 27224 89
* 26517 5
s 27226
= 981 27227
imp 27228 89
all 27229
imp 27230 89
* 1 27227
+ 27232 308
= 17 27233
imp 27234 89
all 27235
imp 27236 89
imp 27237 89
imp 27231 27238
imp 27239 89
imp 27240 89
imp 27225 27241
imp 27242 89
imp 27243 89
imp 27210 27244
imp 27245 89
imp 27246 89
imp 278 27247
imp 27248 89
imp 27249 89
imp 262 27250
imp 27251 89
imp 27252 89
all 27253
imp 27254 89
imp 27255 89
all 27256
imp 27257 89
imp 27258 89
all 27259
imp 27260 89
imp 27261 89
all 27262
imp 27263 89
* 1177 285
* 7611 17
+ 27265 27266
= 5 27267
+ 10344 18727
= 1 27269
imp 27270 89
imp 27268 27271
imp 27272 89
imp 27264 27273
imp 27201 27274
all 27275
all 27276
imp 16624 6283
all 27278
all 27279
all 27280
= 1436 16630
imp 27282 89
all 27283
imp 27284 89
+ 16635 320
= 142 27286
imp 27287 89
all 27288
imp 27289 89
imp 27290 89
imp 27285 27291
imp 27292 89
= 1449 10691
imp 27294 89
all 27295
imp 27296 89
+ 10696 292
= 17 27298
imp 27299 89
all 27300
imp 27301 89
imp 27302 89
imp 27297 27303
imp 27304 89
imp 27305 89
imp 27293 27306
imp 27307 89
imp 27308 89
imp 27281 27309
imp 27310 89
imp 27311 89
imp 278 27312
imp 27313 89
imp 27314 89
imp 262 27315
imp 27316 89
imp 27317 89
all 27318
imp 27319 89
imp 27320 89
all 27321
imp 27322 89
imp 27323 89
all 27324
imp 27325 89
imp 27326 89
all 27327
imp 27328 89
+ 4876 3899
= 280 27330
imp 27331 89
all 27332
imp 27333 89
imp 27334 6283
all 27335
all 27336
all 27337
s 26441
* 27339 127
s 27340
= 964 27341
imp 27342 89
all 27343
imp 27344 89
* 1 27341
+ 27346 285
= 142 27347
imp 27348 89
all 27349
imp 27350 89
imp 27351 89
imp 27345 27352
imp 27353 89
* 27339 5
s 27355
= 981 27356
imp 27357 89
all 27358
imp 27359 89
* 1 27356
+ 27361 308
= 17 27362
imp 27363 89
all 27364
imp 27365 89
imp 27366 89
imp 27360 27367
imp 27368 89
imp 27369 89
imp 27354 27370
imp 27371 89
imp 27372 89
imp 27338 27373
imp 27374 89
imp 27375 89
imp 278 27376
imp 27377 89
imp 27378 89
imp 262 27379
imp 27380 89
imp 27381 89
all 27382
imp 27383 89
imp 27384 89
all 27385
imp 27386 89
imp 27387 89
all 27388
imp 27389 89
imp 27390 89
all 27391
imp 27392 89
* 3016 17
+ 8235 27394
= 5 27395
+ 10446 11053
= 1 27397
imp 27398 89
imp 27396 27399
imp 27400 89
imp 27393 27401
imp 27329 27402
all 27403
all 27404
all 27405
spec 27406 127 3262
spec 27277 17 27407
spec 27162 5 27408
spec 27098 1 27409
mp 27012 27410 3262
mp 26294 27411 3262
mp 26988 3262 3262
intro 27413
intro 27414
mp 26992 27412 27415
intro 27416
dne 27417
subst 1696 5 26987 27418 14466
* 27090 1175
+ 27420 12260
= 27421 26981
mp 26990 3262 3262
intro 27423
intro 27424
mp 26992 27412 27425
intro 27426
dne 27427
subst 13905 1 26989 27428 13925
* 1177 27092
+ 27420 27430
+ 4021 26980
= 27431 27432
+ 7949 10257
subst 7952 292 27434 3262 8201
+ 10040 11053
* 921 27436
* 2267 1
+ 27437 27438
= 27431 27439
+ 127 19966
subst 5067 285 27441 3262 5069
= 27431 1
* 919 1177
* 318 27444
* 17 27445
* 17 12179
* 318 919
* 127 27448
* 127 9856
+ 27449 27450
+ 27447 27451
+ 27446 27452
* 914 27434
* 23452 27441
+ 27454 27455
+ 142 9967
* 2267 27457
+ 27437 27458
= 1 27459
= 27459 1
+ 27447 27450
+ 27446 27449
+ 27462 27463
* 127 12246
* 142 9954
+ 27465 27466
* 1177 1175
* 914 27468
* 127 27469
* 142 9856
+ 27470 27471
+ 27467 27472
= 27473 1
+ 27446 27451
+ 27447 27475
+ 27470 1
+ 27465 27477
+ 27465 1
+ 27470 27479
= 27478 27480
* 919 1175
* 142 27482
+ 27483 8
+ 27483 1
+ 5 27485
= 27484 27486
all 27487
spec 34 27447 3262
spec 27488 27446 27489
spec 27481 27451 27490
+ 27450 27463
+ 27447 27492
+ 27466 27472
+ 27465 27494
= 27495 27479
= 27494 1
+ 27450 27449
+ 27446 27498
+ 27466 27471
+ 27470 27500
= 27501 27477
+ 27466 1
+ 1 27466
= 27503 27504
spec 15 27450 3262
spec 27505 27449 27506
refl 27499
law 27508
subst 27502 27498 27451 27507 27509
+ 27466 27477
+ 27470 27503
= 27511 27512
* 919 1504
* 308 27514
+ 27515 8
+ 27515 1
+ 5 27517
= 27516 27518
all 27519
spec 34 27450 3262
spec 27520 27446 27521
spec 27513 27449 27522
subst 27497 27499 27475 27510 27523
refl 27493
law 27525
subst 27496 27492 27475 27524 27526
+ 27467 1
+ 27465 27503
= 27528 27529
+ 27483 5
+ 27531 1
= 27532 27484
all 27533
spec 23 27447 3262
spec 27534 27450 27535
spec 27530 27463 27536
subst 27474 27493 27476 27527 27537
subst 27474 27476 27453 27491 27538
+ 27462 27455
+ 27467 27458
= 27541 27528
= 27458 1
+ 19966 127
* 27448 27544
+ 9967 142
* 9856 27546
= 27547 1
* 27448 19966
* 27448 127
+ 27549 27550
* 9856 9967
* 9856 142
+ 27552 27553
= 27554 1
+ 27446 27550
+ 27470 27553
= 27557 27477
= 27553 1
* 318 8241
* 914 8514
= 27561 1
* 4450 919
* 4451 1
* 142 3871
= 27564 27565
spec 9988 318 9989
spec 27566 919 27567
* 4453 919
* 4454 1177
= 27570 12186
refl 27569
law 27572
subst 27571 4453 4450 4459 27573
= 1 27570
* 4454 1
* 914 1800
= 27576 27577
all 12193
spec 86 318 3262
spec 27579 127 27580
spec 27578 919 27581
subst 27575 27569 27560 27582 27573
subst 27562 27569 27563 27574 27583
subst 27562 27563 27449 27568 27584
* 919 127
* 318 27586
* 1177 142
* 914 27588
= 27589 3871
spec 12261 127 12262
refl 27587
law 27592
subst 27590 27586 8241 27591 27593
* 9856 1
* 914 12260
= 27595 27596
spec 27579 919 27580
spec 27597 127 27598
subst 27559 27587 27560 27594 27599
subst 27559 27560 27449 27585 27600
refl 27556
law 27602
subst 27558 27550 27449 27601 27603
+ 1 27553
= 27554 27605
= 27552 1
* 17 27444
* 318 27608
* 127 27468
* 914 27610
= 27611 1
* 319 27444
* 127 914
* 27614 1
* 127 3871
= 27615 27616
spec 12527 318 12528
spec 27617 27444 27618
* 4973 27444
* 9297 27468
* 1 27468
= 27621 27622
spec 4457 17 4458
refl 27620
law 27625
subst 27623 4973 319 27624 27626
= 1 27621
* 9297 1
* 914 416
= 27629 27630
spec 27579 17 27580
spec 27631 27444 27632
subst 27628 27620 27609 27633 27626
subst 27612 27620 27613 27627 27634
subst 27612 27613 27446 27619 27635
* 919 19966
* 318 27637
* 1177 9967
* 914 27639
= 27640 3871
= 27639 1
* 920 1177
* 7949 1
* 127 12260
= 27644 27645
spec 12527 919 12528
spec 27646 1177 27647
= 11054 9864
spec 12261 17 12262
refl 10258
law 27651
subst 27649 10257 920 27650 27652
= 1 11054
* 11053 1
* 1177 416
= 27655 27656
* 1506 1
* 1175 59
= 27658 27659
all 27660
spec 86 919 3262
spec 27661 17 27662
spec 27657 1177 27663
subst 27654 10258 27637 27664 27652
subst 27642 10258 27643 27653 27665
subst 27642 27643 27608 27648 27666
refl 27638
law 27668
subst 27641 27637 27608 27667 27669
spec 27597 19966 27598
subst 27607 27638 27609 27670 27671
subst 27607 27609 27446 27636 27672
refl 27551
law 27674
subst 27606 27549 27446 27673 27675
subst 27555 27556 27463 27604 27676
+ 9967 1
* 9856 27678
+ 27552 27595
= 27679 27680
* 9954 8
* 9954 5
* 9954 1
+ 27683 27684
= 27682 27685
all 27686
spec 74 27448 3262
spec 27687 19966 27688
spec 27681 127 27689
subst 27548 27551 27463 27677 27690
* 27448 27441
* 9856 27457
= 27693 27595
spec 12623 19966 12624
refl 27692
law 27696
subst 27694 27441 27544 27695 27697
* 1 27457
= 27458 27699
spec 12261 318 12262
refl 27455
law 27702
subst 27700 23452 27448 27701 27703
subst 27543 27692 27545 27698 27704
subst 27543 27545 27463 27691 27705
refl 27540
law 27707
subst 27542 27455 27463 27706 27708
+ 1 27458
= 27459 27710
= 27437 1
+ 920 7949
* 914 27713
+ 7949 10040
* 921 27715
= 27716 1
* 914 920
* 914 7949
+ 27718 27719
* 921 7949
* 921 10040
+ 27721 27722
= 27723 1
+ 27447 27719
+ 27465 27722
= 27726 27479
= 27722 1
* 27614 1177
* 8240 1
* 142 4021
= 27730 27731
spec 9988 914 9989
spec 27732 1177 27733
* 9297 1177
* 27088 1175
= 27736 9864
spec 11298 127 11299
refl 27735
law 27739
subst 27737 9297 27614 27738 27740
= 1 27736
* 27088 1
* 921 1800
= 27743 27744
spec 11275 127 11276
spec 27745 1177 27746
subst 27742 27735 27719 27747 27740
subst 27728 27735 27729 27741 27748
subst 27728 27729 27450 27734 27749
refl 27725
law 27751
subst 27727 27719 27450 27750 27752
+ 1 27722
= 27723 27754
= 27721 1
* 15780 919
* 8228 1
* 127 4021
= 27758 27759
spec 12527 914 12528
spec 27760 919 27761
* 6218 919
* 11963 1177
= 27764 12186
spec 11298 17 11299
refl 27763
law 27767
subst 27765 6218 15780 27766 27768
= 1 27764
* 11963 1
* 921 416
= 27771 27772
spec 11275 17 11276
spec 27773 919 27774
subst 27770 27763 27718 27775 27768
subst 27756 27763 27757 27769 27776
subst 27756 27757 27447 27762 27777
refl 27720
law 27779
subst 27755 27718 27447 27778 27780
subst 27724 27725 27462 27753 27781
* 921 8206
+ 27721 4021
= 27783 27784
* 919 8
+ 11271 11268
= 27786 27787
all 27788
spec 74 914 3262
spec 27789 920 27790
spec 27785 7949 27791
subst 27717 27720 27462 27782 27792
= 27437 4021
= 27436 1
+ 7949 920
+ 10040 1
+ 1 10040
= 27797 27798
spec 15 7949 3262
spec 27799 920 27800
= 27436 27797
refl 27434
law 27803
subst 27802 10257 920 27650 27804
subst 27795 27796 27713 27801 27805
refl 27454
law 27807
subst 27794 27434 27713 27806 27808
subst 27712 27714 27462 27793 27809
refl 27456
law 27811
subst 27711 27454 27462 27810 27812
subst 27461 27540 27464 27709 27813
subst 27461 27464 27453 27539 27814
subst 27460 27456 27453 27815 27812
+ 27446 27450
+ 27447 27449
+ 27817 27818
+ 27470 27466
+ 27465 27471
+ 27820 27821
= 27822 1
+ 27450 27818
+ 27446 27824
+ 27466 27821
+ 27470 27826
= 27827 27477
= 27826 1
+ 27447 27498
+ 27465 27500
= 27831 27479
refl 27830
law 27833
subst 27832 27498 27451 27507 27834
+ 27466 27479
= 27836 27529
spec 27520 27447 27521
spec 27837 27449 27838
subst 27829 27830 27452 27835 27839
refl 27825
law 27841
subst 27828 27824 27452 27840 27842
+ 27820 1
= 27844 27512
* 1175 1504
* 921 27846
* 142 27847
+ 27848 5
+ 27849 1
+ 27848 8
= 27850 27851
all 27852
spec 23 27446 3262
spec 27853 27450 27854
spec 27845 27818 27855
subst 27823 27825 27453 27843 27856
* 919 26989
+ 27817 27858
+ 27820 27430
= 27860 27844
= 27430 1
+ 15780 4450
* 919 27863
+ 8228 4451
* 1177 27865
= 27866 1
* 919 15780
* 919 4450
+ 27868 27869
* 1177 8228
* 1177 4451
+ 27871 27872
= 27873 1
+ 27447 27869
+ 27465 27872
= 27876 27479
= 27872 1
* 127 23452
* 142 2267
= 27880 1800
refl 27879
law 27882
subst 27881 23452 27448 27701 27883
* 8241 318
* 8514 1
* 142 12260
= 27886 27887
spec 9988 919 9989
spec 27888 318 27889
* 27586 318
* 27588 914
= 27892 4456
refl 27891
law 27894
subst 27893 27586 8241 27591 27895
= 1 27892
* 27588 1
* 1177 1800
= 27898 27899
spec 27661 127 27662
spec 27900 318 27901
subst 27897 27891 27869 27902 27895
subst 27878 27891 27885 27896 27903
subst 27878 27885 27879 27890 27904
subst 27878 27879 27449 27884 27905
refl 27875
law 27907
subst 27877 27869 27449 27906 27908
+ 1 27872
= 27873 27910
= 27871 1
* 919 914
* 17 27913
* 1177 921
* 127 27915
= 27916 416
spec 12261 914 12262
refl 27914
law 27919
subst 27917 27913 12179 27918 27920
* 920 914
spec 27646 914 27647
* 10257 914
* 11053 921
= 27925 11297
refl 27924
law 27927
subst 27926 10257 920 27650 27928
= 1 27925
spec 27657 914 27663
subst 27930 27924 27868 27931 27928
subst 27912 27924 27922 27929 27932
subst 27912 27922 27914 27923 27933
subst 27912 27914 27447 27921 27934
refl 27870
law 27936
subst 27911 27868 27447 27935 27937
subst 27874 27875 27818 27909 27938
+ 8228 1
* 1177 27940
+ 27871 12260
= 27941 27942
* 1175 8
+ 1506 9863
= 27944 27945
all 27946
spec 74 919 3262
spec 27947 15780 27948
spec 27943 4450 27949
subst 27867 27870 27818 27939 27950
= 27430 12260
= 27092 1
+ 15780 4453
+ 8228 4454
= 27955 27940
refl 27954
law 27957
subst 27956 4453 4450 4459 27958
+ 1 4454
= 27092 27960
refl 26989
law 27962
subst 27961 6218 15780 27766 27963
subst 27953 27954 27863 27959 27964
refl 27858
law 27966
subst 27952 26989 27863 27965 27967
subst 27862 27864 27818 27951 27968
refl 27859
law 27970
subst 27861 27858 27818 27969 27971
+ 1 27430
= 27431 27973
* 26987 1177
= 27420 1
* 17 27448
+ 27977 27614
* 27978 1177
+ 27450 8240
* 27980 1175
= 27981 1
* 27977 1177
+ 27983 27729
* 27450 1175
* 8240 1175
+ 27985 27986
= 27987 1
+ 27446 27729
+ 27470 27986
= 27990 27477
refl 27989
law 27992
subst 27991 27729 27450 27734 27993
+ 1 27986
= 27987 27995
= 27985 1
* 27448 1177
* 17 27998
* 9856 1175
* 127 28000
= 28001 416
spec 27597 1177 27598
refl 27999
law 28004
subst 28002 27998 27445 28003 28005
* 27450 1
* 127 27595
= 28007 28008
spec 12527 27448 12528
spec 28009 1177 28010
subst 27997 27999 27446 28006 28011
refl 27984
law 28013
subst 27996 27983 27446 28012 28014
subst 27988 27989 27817 27994 28015
* 27980 1
+ 28007 27730
= 28017 28018
+ 27466 5
* 28020 1
* 27466 1
+ 28022 59
= 28021 28023
all 28024
spec 80 27977 3262
spec 28025 27614 28026
spec 28019 1177 28027
subst 27982 27984 27817 28016 28028
= 27420 9864
= 27090 1
+ 27614 27977
+ 8240 1
+ 1 8240
= 28033 28034
spec 15 27614 3262
spec 28035 27977 28036
+ 27614 26986
+ 8240 27089
= 28039 28033
= 27089 1
* 27448 17
* 9856 127
= 28043 1
* 318 920
= 27719 1
* 319 919
spec 27617 919 27618
= 27735 12186
refl 6019
law 28050
subst 28049 4973 319 27624 28051
= 1 27735
spec 27631 919 27632
subst 28053 6019 28045 28054 28051
subst 28046 6019 28047 28052 28055
subst 28046 28047 27977 28048 28056
* 318 10257
* 914 11053
= 28059 3871
refl 28058
law 28061
subst 28060 10257 920 27650 28062
spec 27597 17 27598
subst 28044 28058 28045 28063 28064
subst 28044 28045 27977 28057 28065
= 27089 2375
refl 26986
law 28068
subst 28067 23452 27448 27701 28069
subst 28041 28042 27977 28066 28070
refl 28038
law 28072
subst 28040 26986 27977 28071 28073
+ 1 27089
= 27090 28075
refl 26987
law 28077
subst 28076 9297 27614 27738 28078
subst 28031 28038 28032 28074 28079
subst 28031 28032 27978 28037 28080
refl 27975
law 28082
subst 28030 26987 27978 28081 28083
subst 27976 27979 27817 28029 28084
+ 27975 27858
refl 28086
law 28087
subst 27974 27975 27817 28085 28088
subst 27443 27859 27819 27972 28089
subst 27443 27819 27453 27857 28090
subst 27443 27453 27456 27816 28091
subst 27440 27441 285 27442 28092
subst 27433 27434 292 27435 28093
subst 27422 26989 1 27429 28094
subst 26985 26987 5 27419 28095
subst 26982 26037 308 26983 28096
mp 26972 3262 28097
* 921 292
* 914 320
+ 28099 28100
= 1 28101
subst 6967 142 26039 3262 6976
+ 1 1194
= 28104 28101
+ 27090 9864
= 28106 28101
* 27092 1175
+ 27090 28108
+ 28099 3871
= 28109 28110
* 914 27436
+ 4021 28112
= 28109 28113
= 28109 1
* 17 9856
* 318 1177
* 127 28117
+ 28118 27614
+ 28116 28119
+ 27977 28120
* 914 27441
* 318 27434
+ 28122 28123
* 921 27457
+ 28125 28112
= 1 28126
= 28126 1
+ 28116 27614
+ 27977 28118
+ 28129 28130
+ 9955 8240
* 914 1175
* 142 28133
+ 27450 28134
+ 28132 28135
= 28136 1
+ 27977 28119
+ 28116 28138
+ 27450 1
+ 9955 28140
+ 9955 1
+ 27450 28142
= 28141 28143
* 142 27514
+ 28145 8
+ 28145 1
+ 5 28147
= 28146 28148
all 28149
spec 34 28116 3262
spec 28150 27977 28151
spec 28144 28119 28152
+ 27614 28130
+ 28116 28154
+ 8240 28135
+ 9955 28156
= 28157 28142
= 28156 1
+ 27614 28118
+ 27977 28160
+ 8240 28134
+ 27450 28162
= 28163 28140
spec 28035 28118 28036
refl 28161
law 28166
subst 28164 28160 28119 28165 28167
+ 8240 28140
+ 27450 28033
= 28169 28170
+ 8513 8
+ 8513 1
+ 5 28173
= 28172 28174
all 28175
spec 34 27614 3262
spec 28176 27977 28177
spec 28171 28118 28178
subst 28159 28161 28138 28168 28179
refl 28155
law 28181
subst 28158 28154 28138 28180 28182
+ 28132 1
+ 9955 28033
= 28184 28185
+ 28145 5
+ 28187 1
= 28188 28146
all 28189
spec 23 28116 3262
spec 28190 27614 28191
spec 28186 28130 28192
subst 28137 28155 28139 28183 28193
subst 28137 28139 28121 28153 28194
+ 28129 28123
+ 28132 28112
= 28197 28184
= 28112 1
* 318 27713
* 914 27715
= 28201 1
* 318 7949
+ 28045 28203
* 914 10040
+ 27719 28205
= 28206 1
+ 27977 28203
+ 27450 28205
= 28209 28140
= 28205 1
* 4450 1177
spec 27566 1177 27567
* 4453 1177
* 4454 1175
= 28215 9864
refl 28214
law 28217
subst 28216 4453 4450 4459 28218
= 1 28215
spec 27578 1177 27581
subst 28220 28214 28203 28221 28218
subst 28211 28214 28212 28219 28222
subst 28211 28212 28118 28213 28223
refl 28208
law 28225
subst 28210 28203 28118 28224 28226
+ 1 28205
= 28206 28228
refl 28204
law 28230
subst 28229 28045 27977 28057 28231
subst 28207 28208 28130 28227 28232
* 914 8206
+ 27719 3871
= 28234 28235
* 921 8
+ 922 4021
= 28237 28238
all 28239
spec 74 318 3262
spec 28240 920 28241
spec 28236 7949 28242
subst 28202 28204 28130 28233 28243
= 28112 3871
refl 28123
law 28246
subst 28245 27434 27713 27806 28247
subst 28199 28200 28130 28244 28248
refl 28196
law 28250
subst 28198 28123 28130 28249 28251
+ 1 28112
= 28126 28253
= 28125 1
* 914 27544
* 921 27546
= 28257 1
* 914 19966
+ 28259 9297
* 921 9967
+ 28261 27088
= 28262 1
+ 28116 9297
+ 9955 27088
= 28265 28142
refl 28264
law 28267
subst 28266 9297 27614 27738 28268
+ 1 27088
= 28262 28270
= 28261 1
* 15780 1177
spec 27760 1177 27761
* 11963 1175
= 28275 9864
refl 6219
law 28277
subst 28276 6218 15780 27766 28278
= 1 28275
spec 27773 1177 27774
subst 28280 6219 28259 28281 28278
subst 28272 6219 28273 28279 28282
subst 28272 28273 28116 28274 28283
refl 28260
law 28285
subst 28271 28259 28116 28284 28286
subst 28263 28264 28129 28269 28287
* 921 27678
+ 28261 4021
= 28289 28290
spec 27789 19966 27790
spec 28291 127 28292
subst 28258 28260 28129 28288 28293
= 28125 4021
refl 28122
law 28296
subst 28295 27441 27544 27695 28297
subst 28255 28256 28129 28294 28298
refl 28124
law 28300
subst 28254 28122 28129 28299 28301
subst 28128 28196 28131 28252 28302
subst 28128 28131 28121 28195 28303
subst 28127 28124 28121 28304 28301
+ 28116 28118
+ 27978 28306
+ 9955 28134
+ 27980 28308
= 28309 1
+ 27614 28306
+ 27977 28311
+ 8240 28308
+ 27450 28313
= 28314 28140
= 28313 1
+ 28116 28160
+ 9955 28162
= 28318 28142
refl 28317
law 28320
subst 28319 28160 28119 28165 28321
+ 8240 28142
= 28323 28185
spec 28176 28116 28177
spec 28324 28118 28325
subst 28316 28317 28120 28322 28326
refl 28312
law 28328
subst 28315 28311 28120 28327 28329
+ 27980 1
= 28331 28170
+ 28020 1
+ 27466 8
= 28333 28334
all 28335
spec 23 27977 3262
spec 28336 27614 28337
spec 28332 28306 28338
subst 28310 28312 28121 28330 28339
* 26989 1177
+ 27978 28341
+ 27980 28108
= 28343 28331
= 28108 1
* 27863 1177
* 27865 1175
= 28347 1
+ 28273 28212
* 8228 1175
* 4451 1175
+ 28350 28351
= 28352 1
+ 28116 28212
+ 9955 28351
= 28355 28142
refl 28354
law 28357
subst 28356 28212 28118 28213 28358
+ 1 28351
= 28352 28360
refl 28349
law 28362
subst 28361 28273 28116 28274 28363
subst 28353 28354 28306 28359 28364
* 27865 1
+ 27758 27564
= 28366 28367
+ 8227 5
* 28369 1
* 8227 1
+ 28371 59
= 28370 28372
all 28373
spec 80 15780 3262
spec 28374 4450 28375
spec 28368 1177 28376
subst 28348 28349 28306 28365 28377
= 28108 9864
refl 28341
law 28380
subst 28379 26989 27863 27965 28381
subst 28345 28346 28306 28378 28382
refl 28342
law 28384
subst 28344 28341 28306 28383 28385
+ 1 28108
= 28109 28387
+ 26987 28341
refl 28389
law 28390
subst 28388 26987 27978 28081 28391
subst 28115 28342 28307 28386 28392
subst 28115 28307 28121 28340 28393
subst 28115 28121 28124 28305 28394
subst 28114 27441 285 27442 28395
subst 28111 27434 292 27435 28396
subst 28107 26989 1 27429 28397
subst 28105 26987 5 27419 28398
subst 28102 26039 142 28103 28399
mp 26976 28098 28400
intro 28401
intro 28402
mp 26296 3262 3262
intro 28404
intro 28405
mp 26298 3262 28406
intro 28407
dne 28408
mp 26296 28403 28409
intro 28410
mp 26295 3262 3262
intro 28412
intro 28413
mp 26298 3262 28414
intro 28415
dne 28416
mp 26295 28411 28417
intro 28418
mp 26299 3262 3262
intro 28420
intro 28421
mp 26301 3262 28422
intro 28423
dne 28424
mp 26299 28419 28425
intro 28426
mp 26294 3262 3262
intro 28428
intro 28429
mp 26301 3262 28430
intro 28431
dne 28432
mp 26294 28427 28433
intro 28434
mp 26302 28435 3262
mp 26979 3262 28436
intro 28437
gen 28438
mp 26304 3262 28439
intro 28440
dne 28441
mp 26969 3262 28442
intro 28443
gen 28444
mp 26307 26958 28445
intro 28446
dne 28447
intro 28448
mp 25834 3262 3262
intro 28450
intro 28451
mp 25836 3262 28452
intro 28453
dne 28454
mp 25834 28449 28455
intro 28456
mp 25832 3262 3262
intro 28458
intro 28459
mp 25836 3262 28460
intro 28461
dne 28462
mp 25832 28457 28463
intro 28464
mp 25837 3262 3262
intro 28466
intro 28467
mp 25839 3262 28468
intro 28469
dne 28470
mp 25837 28465 28471
intro 28472
mp 25830 3262 3262
intro 28474
intro 28475
mp 25839 3262 28476
intro 28477
dne 28478
mp 25830 28473 28479
intro 28480
mp 25840 28481 3262
mp 26229 3262 28482
intro 28483
gen 28484
mp 25842 3262 28485
intro 28486
dne 28487
mp 26219 3262 28488
intro 28489
gen 28490
mp 25845 26210 28491
intro 28492
dne 28493
intro 28494
intro 28495
gen 28496
gen 28497
gen 28498
gen 28499
intro 28500
gen 28501
mp 25098 25806 28502
intro 28503
gen 28504
gen 28505
gen 28506
gen 28507
gen 28508
mp 2261 24973 28509
intro 28510
= 70 308
imp 28512 89
all 28513
imp 28514 89
imp 3555 1655
imp 28515 28516
spec 1987 1 3262
spec 1986 127 28518
spec 28517 17 28519
mp 670 28520 3262
mp 1825 28521 3262
mp 592 23113 28522
mp 446 28523 3262
intro 28524
intro 28525
gen 28526
intro 28527
intro 28528
gen 28529
gen 28530
gen 28531
mp 2108 28511 28532
intro 28533
imp 2038 446
imp 446 2038
imp 28536 89
imp 28535 28537
imp 446 17239
all 28539
= 59 12487
imp 28541 89
all 28542
imp 28543 89
imp 28544 592
imp 592 28544
imp 28546 89
imp 28545 28547
imp 28548 89
imp 28540 28549
= 59 161
imp 28551 89
all 28552
imp 28553 89
imp 28554 670
imp 670 28554
imp 28556 89
imp 28555 28557
imp 28558 89
imp 2076 28559
all 28560
spec 2088 5 3262
spec 28561 17 28562
spec 28550 1 28563
mp 2092 28564 3262
mp 28535 3262 3262
intro 28566
intro 28567
mp 28538 28565 28568
intro 28569
dne 28570
subst 1655 69 12732 12742 3262
mp 2038 28571 28572
intro 28573
mp 2093 3262 28574
= 1 525
refl 69
law 28577
subst 28576 69 12732 12742 28578
spec 23003 17 23004
mp 446 28580 3262
subst 1655 12732 69 28579 28581
intro 28582
mp 2094 28575 28583
intro 28584
intro 28585
gen 28586
gen 28587
gen 28588
mp 2101 28534 28589
intro 28590
= 59 163
imp 28592 89
all 28593
imp 28594 89
imp 592 2061
imp 446 28596
all 28597
imp 28598 89
imp 2057 28599
imp 28600 89
imp 28601 89
imp 97 28602
imp 28603 89
= 55 127
imp 28605 89
all 28606
imp 28607 89
imp 670 2061
imp 592 28609
all 28610
imp 28611 89
imp 28608 28612
imp 28613 89
imp 28614 89
imp 2057 28615
imp 28616 89
= 59 1894
imp 28618 89
all 28619
imp 28620 89
= 59 25764
imp 28622 89
all 28623
imp 28624 89
imp 28621 28625
imp 28554 28626
imp 28617 28627
= 55 142
imp 28629 89
all 28630
imp 28631 89
imp 544 2061
imp 670 28633
all 28634
imp 28635 89
imp 28632 28636
imp 28637 89
imp 28638 89
imp 28608 28639
imp 28640 89
= 59 14279
imp 28642 89
all 28643
imp 28644 89
imp 2033 28645
imp 2038 28646
imp 28641 28647
all 28648
imp 2015 670
imp 544 28650
all 28651
imp 28652 89
imp 2007 28653
imp 28654 89
imp 28655 89
imp 2011 28656
imp 28657 89
imp 2028 2038
imp 2033 28659
imp 28658 28660
all 28661
all 28662
spec 2045 1 3262
spec 2044 5 28664
spec 28663 51 28665
spec 28649 17 28666
spec 28628 1 28667
spec 2072 1 3262
spec 2071 5 28669
mp 2076 28670 3262
mp 28604 28668 28671
= 12504 70
spec 28593 17 3262
= 1 163
refl 70
law 28676
subst 28675 70 12504 12516 28677
mp 28673 28674 28678
intro 28679
mp 28595 28672 28680
mp 2080 28681 3262
subst 1655 14279 17 22256 28682
intro 28683
mp 2081 3262 28684
spec 23018 5 23019
mp 592 28686 3262
intro 28687
mp 2082 28685 28688
intro 28689
intro 28690
gen 28691
gen 28692
gen 28693
mp 2089 28591 28694
intro 28695
spec 97 5 3262
mp 2057 3262 28697
mp 97 3262 23037
spec 2048 1 3262
spec 2047 51 28700
mp 2050 28701 23115
intro 28702
intro 28703
gen 28704
mp 2064 28699 28705
intro 28706
mp 2067 28698 28707
intro 28708
intro 28709
gen 28710
gen 28711
mp 2073 28696 28712
intro 28713
spec 92 5 3262
subst 1744 5 1 3262 28715
intro 28716
gen 28717
gen 28718
mp 2049 28714 28719
intro 28720
= 59 5082
imp 28722 89
all 28723
imp 28724 89
= 59 2599
imp 28726 89
all 28727
imp 28728 89
= 59 24728
imp 28730 89
all 28731
imp 28732 89
= 59 12812
imp 28734 89
all 28735
imp 28736 89
imp 28737 446
imp 28733 28738
all 28739
imp 28740 89
imp 28729 28741
imp 28742 89
imp 28743 89
imp 28725 28744
imp 28745 89
imp 28746 89
all 28747
* 308 320
= 59 28749
imp 28750 89
all 28751
imp 28752 89
imp 28753 1715
all 28754
imp 28755 89
imp 446 28756
imp 28757 89
imp 28758 89
imp 28733 28759
imp 28760 89
imp 28761 89
all 28762
imp 28763 89
spec 1982 5087 3262
spec 28764 2372 28765
= 70 12487
imp 28767 89
all 28768
imp 28769 89
= 416 2599
imp 28771 89
all 28772
imp 28773 89
= 416 5082
imp 28775 89
all 28776
imp 28777 89
mp 28743 3262 3262
intro 28779
intro 28780
mp 28745 3262 28781
intro 28782
dne 28783
mp 28740 3262 3262
intro 28785
intro 28786
mp 28742 28784 28787
intro 28788
dne 28789
spec 28739 17 28790
= 1412 1412
spec 28776 308 3262
refl 1412
law 28794
mp 28792 28793 28795
intro 28796
mp 28778 28791 28797
= 2029 2029
spec 28772 142 3262
refl 2029
law 28801
mp 28799 28800 28802
intro 28803
mp 28774 28798 28804
= 416 12814
imp 28806 89
all 28807
imp 28808 89
= 70 12814
imp 28810 89
all 28811
imp 28812 89
imp 1744 2335
imp 1825 28814
spec 4284 5 4286
spec 28815 12487 28816
= 416 12812
imp 28818 89
all 28819
imp 28820 89
= 416 24728
imp 28822 89
all 28823
imp 28824 89
= 59 15259
imp 28826 89
all 28827
imp 28828 89
imp 28829 592
imp 28753 28830
= 70 12812
imp 28832 89
all 28833
imp 28834 89
all 28831
imp 28836 89
imp 28835 28837
= 70 24728
imp 28839 89
all 28840
imp 28841 89
imp 28838 89
imp 28843 89
imp 28842 28844
mp 28843 3262 3262
intro 28846
intro 28847
mp 28845 3262 28848
intro 28849
dne 28850
mp 28836 3262 3262
intro 28852
intro 28853
mp 28838 28851 28854
intro 28855
dne 28856
spec 28831 17 28857
mp 28825 28858 3262
mp 28821 28859 3262
mp 420 28817 28860
* 308 285
= 59 28862
imp 28863 89
all 28864
imp 28865 89
= 3002 1767
imp 28867 89
all 28868
imp 28869 89
imp 1655 28870
= 12942 2935
imp 28872 89
all 28873
imp 28874 89
imp 1655 28875
all 28876
spec 1996 127 3262
spec 28877 1 28878
spec 28871 142 28879
imp 14392 2015
imp 4553 28881
= 1275 285
imp 28883 89
all 28884
imp 28885 89
all 28882
imp 28887 89
imp 28886 28888
imp 28889 89
imp 28890 89
imp 4371 28891
mp 28890 3262 3262
intro 28893
intro 28894
mp 28892 3262 28895
intro 28896
dne 28897
mp 28887 3262 3262
intro 28899
intro 28900
mp 28889 28898 28901
intro 28902
dne 28903
spec 28882 1 28904
= 12524 24728
imp 28906 89
all 28907
imp 28908 89
imp 18768 89
imp 28870 1655
imp 28910 28911
imp 28875 1655
imp 3268 28913
all 28914
spec 2002 127 3262
spec 28915 1 28916
spec 28912 285 28917
mp 7298 28918 3262
= 1 1413
refl 416
law 28921
subst 28920 416 5 3262 28922
mp 28842 3262 3262
intro 28924
intro 28925
mp 28845 3262 28926
intro 28927
dne 28928
subst 28753 5 416 28923 28929
mp 28909 28919 28930
mp 14392 28905 28931
= 12524 12812
imp 28933 89
all 28934
imp 28935 89
spec 28912 308 28917
mp 7298 28937 3262
mp 28835 3262 3262
intro 28939
intro 28940
mp 28838 28851 28941
intro 28942
dne 28943
subst 28829 5 416 28923 28944
mp 28936 28938 28945
mp 2015 28932 28946
mp 544 28880 28947
subst 28866 416 5 3262 28948
mp 28813 28861 28949
mp 28809 3262 28950
intro 28951
gen 28952
mp 1743 28805 28953
intro 28954
dne 28955
mp 28770 3262 28956
intro 28957
gen 28958
mp 28748 28766 28959
intro 28960
dne 28961
mp 2038 3262 28962
intro 28963
= 1 2034
= 2375 0
subst 28966 0 5 23062 12217
refl 12732
law 28968
subst 28965 12732 0 28967 28969
spec 102 1 3262
subst 1655 0 12732 28970 28971
mp 2038 3262 28972
intro 28973
mp 23043 28964 28974
intro 28975
dne 28976
intro 28977
intro 28978
intro 28979
gen 28980
gen 28981
gen 28982
gen 28983
gen 28984
mp 2046 28721 28985
intro 28986
spec 418 1 3262
= 142 208
imp 28989 89
all 28990
spec 213 127 3262
mp 7298 28992 3262
= 163 17
* 163 208
= 28995 235
* 161 208
* 127 208
= 28997 28998
= 161 127
imp 28999 29000
* 2243 208
= 29002 236
= 2243 5
imp 29003 29004
all 29005
spec 244 163 3262
spec 29006 17 29007
spec 29001 1 29008
= 22697 416
* 161 308
= 29011 1
* 1894 5
* 12454 17
= 29014 1
subst 29015 161 2029 12662 3262
= 1 29014
* 12814 17
= 29018 1
* 142 1412
= 29020 1
* 2372 142
spec 22688 142 22689
= 29011 12500
refl 21754
law 29025
subst 29024 163 2372 21453 29026
= 1 29011
spec 22699 142 22700
subst 29028 21754 21749 29029 29026
subst 29021 21754 29022 29027 29030
subst 29021 29022 21726 29023 29031
* 142 2999
= 29033 1800
spec 12660 5 12661
refl 21764
law 29036
subst 29034 1413 5087 29035 29037
* 12814 1
* 142 1275
= 29039 29040
spec 9988 142 9989
spec 29041 5 29042
subst 29019 21764 21749 29038 29043
subst 29019 21749 21726 29032 29044
= 29014 12504
spec 12660 127 12661
refl 29013
law 29048
subst 29046 1894 12487 29047 29049
subst 29015 21744 21726 29045 29050
subst 29017 29013 21726 29051 29049
subst 29012 29022 21726 29023 29027
subst 29012 21726 29013 29052 29053
subst 29012 29013 2029 29016 29054
subst 29010 142 208 3262 29055
mp 28996 29009 29056
mp 28994 3262 29057
intro 29058
gen 29059
mp 28991 28993 29060
intro 29061
dne 29062
mp 1652 28988 29063
intro 29064
mp 420 3262 29065
intro 29066
gen 29067
mp 1992 3262 29068
intro 29069
dne 29070
intro 29071
intro 29072
gen 29073
gen 29074
gen 29075
mp 2003 28987 29076
intro 29077
* 1894 1
= 29079 161
imp 29080 89
all 29081
imp 29082 89
spec 29081 1 3262
= 29013 1
* 142 163
= 29086 1800
refl 12747
law 29088
subst 29087 70 5 3262 29089
= 1 29086
= 29086 1
subst 29087 70 12504 12516 29089
subst 29092 22800 21724 22825 29093
subst 29091 12747 21724 29094 29089
= 29013 64
refl 1989
law 29097
subst 29096 525 2034 12561 29098
subst 29085 12734 21724 21775 29099
subst 29085 21724 12747 29095 29100
subst 29085 12747 163 29090 29101
mp 1990 29084 29102
intro 29103
mp 29083 3262 29104
intro 29105
gen 29106
mp 1654 3262 29107
intro 29108
dne 29109
intro 29110
gen 29111
gen 29112
gen 29113
mp 1997 29078 29114
intro 29115
= 1275 127
imp 29117 89
all 29118
imp 29119 89
= 12525 17
spec 29118 59 3262
= 12830 1
= 3000 1
= 3000 64
refl 12524
law 29126
subst 29125 1413 127 3262 29127
subst 29124 416 17 3262 29128
= 1 3000
= 3002 12832
all 12861
spec 86 142 3262
spec 29132 5 29133
spec 29131 1 29134
subst 29130 12524 12525 29135 29127
subst 29123 12524 17 29129 29136
mp 29121 29122 29137
intro 29138
mp 29120 3262 29139
intro 29140
gen 29141
mp 419 3262 29142
intro 29143
dne 29144
mp 19263 3262 29145
intro 29146
gen 29147
mp 419 3262 29148
intro 29149
dne 29150
intro 29151
intro 29152
gen 29153
gen 29154
gen 29155
mp 1988 29116 29156
intro 29157
= 25 17
imp 29159 89
all 29160
imp 29161 89
= 128 127
imp 29163 89
all 29164
imp 29165 89
imp 544 1715
all 29167
imp 29168 89
imp 446 29169
imp 29170 89
imp 29171 89
imp 670 29172
imp 29173 89
imp 29174 89
all 29175
imp 29176 89
imp 29166 29177
imp 4386 1977
all 29179
spec 1980 5 3262
spec 29180 5 29181
spec 29178 1 29182
spec 107 5 3262
mp 29162 29183 29184
gen 29185
gen 29186
mp 1983 29158 29187
intro 29188
= 25 279
imp 29190 89
all 29191
imp 29192 89
imp 29193 1977
all 29194
all 29195
imp 1980 29196
all 29197
= 25 0
imp 29199 89
all 29200
imp 29201 89
imp 29202 1977
all 29203
all 29204
ind 1980
imp 592 1665
all 29207
imp 29208 89
imp 92 29209
imp 29210 89
imp 29211 89
imp 446 29212
imp 29213 89
spec 1975 1 3262
= 70 17
imp 29216 89
all 29217
imp 29218 89
imp 592 592
imp 446 29220
all 29221
imp 29222 89
imp 29219 29223
imp 29224 89
imp 29225 89
imp 1655 29226
imp 29227 89
spec 1663 5 3262
mp 29202 29229 3262
subst 1696 5 0 29230 14466
spec 1673 1 3262
subst 29228 0 5 29231 29232
mp 29214 29215 29233
intro 29234
intro 29235
gen 29236
gen 29237
mp 29205 29206 29238
imp 1675 13905
= 1678 17
imp 29241 89
all 29242
imp 29243 89
imp 29244 89
imp 599 29245
imp 29246 89
imp 666 29247
imp 29248 89
imp 29240 29249
imp 29250 89
imp 29251 89
all 29252
spec 1713 1 3262
spec 1712 5 29254
imp 1968 89
all 29256
imp 29257 89
imp 1851 89
all 29259
= 25 308
imp 29261 89
all 29262
imp 29263 89
imp 29264 1977
= 25 285
imp 29266 89
all 29267
imp 29268 89
imp 29269 1977
all 29270
spec 29271 1 3262
spec 29265 17 29272
= 7 732
imp 29274 89
all 29275
imp 29276 89
spec 430 1 3262
spec 429 127 29278
= 128 732
imp 29280 89
all 29281
imp 29282 89
imp 794 201
imp 1948 29284
spec 16519 17 16520
spec 29285 279 29286
mp 29248 3262 3262
intro 29288
intro 29289
mp 29250 3262 29290
intro 29291
dne 29292
= 0 17
imp 29294 89
= 2 127
imp 29296 89
all 29297
imp 29298 89
spec 5029 17 5030
spec 112 17 3262
mp 29299 29300 29301
subst 206 0 17 3262 5036
mp 1675 3262 29303
intro 29304
mp 29295 29302 29305
mp 666 29293 29306
mp 599 3262 3262
intro 29308
intro 29309
mp 29246 29307 29310
intro 29311
dne 29312
mp 599 29287 29313
mp 29283 29314 3262
mp 29277 29279 29315
mp 540 29273 29316
imp 2015 1835
all 29318
imp 29319 89
imp 670 29320
imp 29321 89
imp 29322 89
imp 544 29323
imp 29324 89
imp 29325 89
all 29326
imp 29327 89
spec 29326 1 3262
= 17 127
imp 18768 29330
+ 1275 127
= 29332 142
imp 29333 89
all 29334
imp 29335 89
imp 29336 89
imp 1893 29337
imp 29338 89
imp 5605 29339
imp 29340 89
imp 29331 29341
imp 29342 89
imp 2015 446
imp 670 29344
all 29345
imp 29346 89
imp 544 29347
imp 29348 89
imp 29349 89
imp 592 29350
imp 29351 89
imp 29352 29325
imp 29343 29353
= 5 142
imp 3267 29355
+ 2488 17
= 29357 308
imp 29358 89
all 29359
imp 29360 89
imp 29361 89
imp 841 29362
imp 29363 89
imp 3172 29364
imp 29365 89
imp 29356 29366
imp 29367 89
imp 14392 446
imp 592 29369
all 29370
imp 29371 89
imp 2015 29372
imp 29373 89
imp 29374 89
imp 446 29375
imp 29376 89
imp 14392 29344
all 29378
imp 29379 89
imp 544 29380
imp 29381 89
imp 29382 89
imp 2015 29383
imp 29384 89
imp 29377 29385
imp 29368 29386
all 29387
imp 4961 1943
+ 3415 17
= 29390 127
imp 29391 89
all 29392
imp 29393 89
imp 29394 89
imp 2721 29395
imp 29396 89
imp 4990 29397
imp 29398 89
imp 29389 29399
imp 29400 89
imp 4553 446
imp 592 29402
all 29403
imp 29404 89
imp 14392 29405
imp 29406 89
imp 29407 89
imp 446 29408
imp 29409 89
imp 4553 1724
all 29411
imp 29412 89
imp 592 29413
imp 29414 89
imp 29415 89
imp 14392 29416
imp 29417 89
imp 29410 29418
imp 29401 29419
all 29420
all 29421
spec 1973 127 3262
spec 29422 17 29423
spec 29388 5 29424
spec 29354 1 29425
mp 1960 29426 3262
mp 1851 29427 3262
mp 1968 29329 29428
intro 29429
mp 29328 3262 29430
intro 29431
gen 29432
mp 29260 29317 29433
intro 29434
dne 29435
mp 29258 3262 29436
intro 29437
gen 29438
mp 29253 29255 29439
intro 29440
dne 29441
mp 1977 3262 29442
intro 29443
subst 29228 0 5 23062 29232
mp 29214 29215 29445
intro 29446
mp 1977 3262 29447
intro 29448
mp 23043 29444 29449
intro 29450
dne 29451
intro 29452
gen 29453
gen 29454
intro 29455
gen 29456
mp 29198 29239 29457
mp 1981 29189 29458
intro 29459
imp 544 29344
all 29461
imp 29462 89
imp 544 29463
imp 29464 89
imp 29465 89
imp 670 29466
imp 29467 89
imp 29468 29325
imp 2015 1715
all 29470
imp 29471 89
imp 446 29472
imp 29473 89
imp 29474 89
imp 544 29475
imp 29476 89
imp 592 29344
all 29478
imp 29479 89
imp 544 29480
imp 29481 89
imp 29482 89
imp 446 29483
imp 29484 89
imp 29477 29485
all 29486
spec 1735 17 3262
spec 29487 127 29488
spec 29469 1 29489
+ 142 1275
= 1777 29491
imp 29492 89
all 29493
imp 29494 89
imp 29495 89
all 29496
imp 29497 89
+ 308 2488
= 12478 29499
imp 29500 89
all 29501
imp 29502 89
imp 29503 89
all 29504
imp 29505 89
imp 29352 29468
imp 29506 29507
+ 308 5109
= 29509 13227
imp 29510 89
all 29511
imp 29512 89
imp 29513 89
all 29514
imp 29515 89
imp 544 29369
all 29517
imp 29518 89
imp 2015 29519
imp 29520 89
imp 29521 89
imp 670 29522
imp 29523 89
imp 29524 29377
imp 29516 29525
all 29526
+ 142 321
= 29528 13107
imp 29529 89
all 29530
imp 29531 89
imp 29532 89
all 29533
imp 29534 89
imp 670 29402
all 29536
imp 29537 89
imp 14392 29538
imp 29539 89
imp 29540 89
imp 592 29541
imp 29542 89
imp 29543 29410
imp 29535 29544
all 29545
all 29546
spec 1856 127 3262
spec 29547 5 29548
spec 29527 17 29549
spec 29508 1 29550
imp 18768 1676
+ 1275 5
= 29553 142
imp 29554 89
all 29555
imp 29556 89
imp 29557 89
imp 1903 29558
imp 29559 89
imp 5605 29560
imp 29561 89
imp 29552 29562
imp 29563 89
+ 17 2935
= 29565 29499
imp 29566 89
all 29567
imp 29568 89
imp 29569 89
all 29570
imp 29571 89
imp 29564 29572
imp 1695 20930
= 1698 308
imp 29575 89
all 29576
imp 29577 89
imp 29578 89
imp 555 29579
imp 29580 89
imp 403 29581
imp 29582 89
imp 29574 29583
imp 29584 89
+ 285 416
= 1755 29586
imp 29587 89
all 29588
imp 29589 89
imp 29590 89
all 29591
imp 29592 89
imp 29585 29593
all 29594
spec 1940 17 3262
spec 29595 127 29596
spec 29573 5 29597
mp 1960 29598 3262
mp 29498 29551 29599
mp 1851 29600 3262
mp 1843 29490 29601
intro 29602
intro 29603
gen 29604
gen 29605
gen 29606
gen 29607
mp 1974 29460 29608
intro 29609
imp 1675 206
+ 163 1
= 29612 142
imp 29613 89
imp 1862 29614
imp 29615 89
imp 29616 89
all 29617
imp 29618 89
imp 666 29619
imp 29620 89
imp 29611 29621
imp 29622 89
imp 29623 89
all 29624
= 1109 308
imp 29626 89
imp 599 29627
imp 29628 89
imp 29629 89
all 29630
imp 29631 89
imp 403 29632
imp 29633 89
imp 1880 29634
imp 29635 89
imp 29636 89
all 29637
imp 29638 89
spec 1888 17 3262
spec 29639 5 29640
+ 308 1800
= 1799 29642
imp 29643 89
all 29644
imp 29645 89
imp 29646 89
all 29647
imp 29648 89
spec 29647 1 3262
+ 127 10990
= 14234 29651
spec 1932 0 3262
= 1755 1
+ 163 17
= 29655 1
* 127 0
+ 142 29657
= 1 29658
= 29658 1
+ 127 0
add0 127
law 29662
= 29658 143
refl 29651
law 29665
subst 29664 10990 0 20901 29666
subst 29660 29661 127 29663 29667
subst 29659 29651 127 29668 29666
= 5 127
imp 1675 29670
+ 416 17
= 29672 142
imp 29673 89
all 29674
imp 29675 89
imp 29676 89
imp 896 29677
imp 29678 89
imp 666 29679
imp 29680 89
imp 29671 29681
imp 29682 89
imp 1942 1695
= 162 308
imp 29685 89
imp 1903 29686
imp 29687 89
imp 29688 89
all 29689
imp 29690 89
imp 536 29691
imp 29692 89
imp 29684 29693
imp 29694 89
imp 1942 20930
+ 1800 5
= 29697 308
imp 29698 89
all 29699
imp 29700 89
imp 29701 89
imp 1862 29702
imp 29703 89
imp 536 29704
imp 29705 89
imp 29696 29706
imp 29707 89
imp 29708 29613
imp 29695 29709
imp 18768 1695
= 7 285
imp 29712 89
all 29713
imp 29714 89
+ 2999 1
= 29716 285
imp 29717 89
imp 29715 29718
imp 29719 89
imp 29720 89
all 29721
imp 29722 89
imp 5605 29723
imp 29724 89
imp 29711 29725
imp 29726 89
imp 18768 6967
= 29553 285
imp 29729 89
all 29730
imp 29731 89
imp 29732 89
imp 1903 29733
imp 29734 89
imp 5605 29735
imp 29736 89
imp 29728 29737
imp 29738 89
imp 29739 1905
imp 29727 29740
all 29741
= 1863 292
imp 29743 89
imp 1862 29744
imp 29745 89
imp 29746 89
all 29747
imp 29748 89
imp 666 29749
imp 29750 89
imp 1858 29751
imp 29752 89
imp 1675 11434
= 1678 292
imp 29755 89
all 29756
imp 29757 89
imp 29758 89
imp 599 29759
imp 29760 89
imp 666 29761
imp 29762 89
imp 29754 29763
imp 29764 89
= 1109 285
imp 29765 29766
imp 29753 29767
all 29768
all 29769
spec 1928 127 3262
spec 29770 17 29771
spec 29742 1 29772
spec 29710 5 29773
mp 29623 29774 3262
mp 29683 29775 3262
subst 29656 127 29651 29669 29776
+ 12504 5
= 1 29655
= 29655 42
refl 1698
law 29781
subst 29780 70 12504 12516 29782
subst 29779 1698 29778 29783 29782
+ 5 12504
spec 12080 12504 12081
= 1755 25
refl 14234
law 29788
subst 29787 70 12504 12516 29789
subst 29654 29785 29778 29786 29790
subst 29654 29778 1698 29784 29791
subst 29654 1698 29651 29777 29792
mp 29652 29653 29793
intro 29794
mp 1934 29650 29795
intro 29796
mp 29649 3262 29797
intro 29798
gen 29799
mp 29625 29641 29800
intro 29801
dne 29802
intro 29803
gen 29804
gen 29805
gen 29806
mp 1941 29610 29807
intro 29808
imp 1942 1675
+ 1894 1
= 29811 308
imp 29812 89
imp 1903 29813
imp 29814 89
imp 29815 89
all 29816
imp 29817 89
imp 536 29818
imp 29819 89
imp 29810 29820
imp 29821 89
imp 29708 1867
imp 29822 29823
imp 536 29824
imp 29739 1908
imp 29727 29826
imp 5605 29827
all 29828
imp 29766 89
imp 599 29830
imp 29831 89
imp 29765 29832
imp 29753 29833
imp 666 29834
all 29835
all 29836
spec 1922 127 3262
spec 29837 17 29838
spec 29829 5 29839
spec 29825 1 29840
mp 666 29841 29306
mp 1874 29842 3262
mp 1689 29843 3262
mp 1110 3262 3262
intro 29845
intro 29846
mp 1112 29844 29847
intro 29848
dne 29849
mp 1110 3262 29850
intro 29851
= 619 1
mp 1677 3262 3262
intro 29854
intro 29855
mp 1688 3262 29856
intro 29857
dne 29858
mp 1675 29859 3262
spec 3 1 3262
= 619 13
= 525 1
spec 49 5 3262
= 525 12504
subst 29865 17 0 3262 28578
subst 29863 7558 0 29864 29866
refl 1109
law 29868
subst 29862 69 0 29867 29869
subst 29853 2 1 29861 29870
subst 29853 1 127 29860 29871
mp 1110 3262 29872
intro 29873
mp 1998 29852 29874
intro 29875
dne 29876
intro 29877
intro 29878
gen 29879
gen 29880
gen 29881
gen 29882
mp 1929 29809 29883
intro 29884
mp 1871 3262 3262
intro 29886
intro 29887
mp 1873 3262 29888
intro 29889
dne 29890
mp 666 29891 3262
= 619 142
imp 29893 89
imp 1948 29894
imp 29895 89
= 1949 308
imp 29897 89
all 29898
imp 29899 89
imp 29900 89
imp 1948 29901
imp 29902 89
imp 1893 29898
imp 29904 89
+ 12454 1
= 29906 285
imp 29907 89
imp 29715 29908
imp 29909 89
imp 1943 89
imp 14998 29911
= 17852 308
imp 29913 89
imp 684 29914
imp 29915 89
= 280 285
imp 29917 89
all 29918
imp 29919 89
+ 12454 17
= 29921 285
imp 29922 89
imp 29920 29923
imp 29924 89
+ 1767 1
= 29926 285
imp 29927 89
imp 29715 29928
imp 29929 89
imp 29930 25575
imp 29925 29931
= 733 292
imp 29933 89
all 29934
imp 29935 89
* 285 308
+ 29937 127
= 29938 292
imp 29939 89
imp 29936 29940
imp 29941 89
= 7 292
imp 29943 89
all 29944
imp 29945 89
+ 2935 1
= 29947 292
imp 29948 89
imp 29946 29949
imp 29950 89
= 308 5
imp 14998 89
imp 29952 29953
imp 29954 89
imp 29951 29955
imp 29942 29956
all 29957
* 292 285
+ 29959 17
= 29960 320
imp 29961 89
imp 6855 29962
imp 29963 89
= 16296 320
imp 29965 89
imp 16295 29966
imp 29967 89
= 285 5
imp 29969 1488
imp 29970 89
imp 29968 29971
imp 29964 29972
all 29973
all 29974
+ 8940 17
= 29976 318
imp 29977 89
imp 15541 29978
imp 29979 89
+ 321 1
= 29981 318
imp 29982 89
imp 16506 29983
imp 29984 89
imp 29985 1490
imp 29980 29986
all 29987
all 29988
all 29989
= 1895 914
imp 29991 89
imp 1893 29992
imp 29993 89
= 1904 914
imp 29995 89
imp 1903 29996
imp 29997 89
imp 29998 1490
imp 29994 29999
all 30000
all 30001
all 30002
all 30003
spec 1915 308 3262
spec 30004 142 30005
spec 29990 127 30006
spec 29975 5 30007
spec 29958 1 30008
spec 29932 17 30009
mp 29916 30010 3262
mp 29905 30011 3262
mp 1943 3262 3262
intro 30013
intro 30014
mp 29912 30012 30015
intro 30016
dne 30017
subst 29910 5 17 30018 3262
intro 30019
mp 1893 3262 3262
mp 29897 30021 3262
intro 30022
mp 29905 30020 30023
mp 1899 3262 30024
intro 30025
gen 30026
mp 29899 3262 30027
intro 30028
dne 30029
intro 30030
mp 29900 3262 3262
intro 30032
intro 30033
mp 29902 3262 30034
intro 30035
dne 30036
mp 29900 30031 30037
intro 30038
mp 1948 3262 3262
intro 30040
intro 30041
mp 29902 3262 30042
intro 30043
dne 30044
mp 1948 30039 30045
intro 30046
imp 1942 29355
imp 536 29903
imp 30049 89
imp 30048 30050
mp 30049 3262 3262
intro 30052
intro 30053
mp 30051 3262 30054
intro 30055
dne 30056
mp 536 30057 3262
mp 29903 30047 30058
intro 30059
mp 1864 3262 3262
intro 30061
intro 30062
mp 1866 3262 30063
intro 30064
dne 30065
mp 1864 30060 30066
intro 30067
mp 1862 3262 3262
intro 30069
intro 30070
mp 1866 3262 30071
intro 30072
dne 30073
mp 1862 30068 30074
intro 30075
mp 1867 30076 3262
mp 29896 3262 30077
intro 30078
gen 30079
mp 1869 29892 30080
intro 30081
dne 30082
intro 30083
intro 30084
intro 30085
gen 30086
gen 30087
gen 30088
gen 30089
mp 1923 29885 30090
intro 30091
= 308 208
imp 30093 89
all 30094
spec 514 142 3262
= 263 279
imp 30097 89
all 30098
imp 30099 89
= 263 732
imp 30101 89
all 30102
imp 30103 89
imp 14713 407
imp 30104 30105
spec 5018 183 5019
spec 30106 142 30107
imp 112 398
spec 190 0 3262
spec 30109 17 30110
mp 29299 30111 29301
mp 30100 30108 30112
intro 30021
intro 30114
mp 1898 3262 30115
intro 30116
dne 30117
mp 1893 30113 30118
mp 5605 30096 30119
= 142 17
imp 1486 89
imp 30121 30122
imp 30123 89
= 733 6
imp 30125 89
all 30126
imp 30127 89
* 208 142
+ 30129 127
= 30130 285
imp 30131 89
imp 30128 30132
imp 30133 89
* 208 17
+ 30135 5
= 30136 285
imp 30137 89
imp 188 30138
imp 30139 89
= 128 308
imp 30141 89
all 30142
imp 30143 89
= 5609 127
imp 30145 89
all 30146
imp 30147 89
= 8 285
imp 30149 89
all 30150
imp 30151 89
imp 30152 7275
imp 18754 30153
spec 229 142 3262
spec 30154 17 30155
= 280 183
imp 30157 89
all 30158
imp 30159 89
* 6 127
+ 30161 17
= 30162 292
+ 58 142
= 30164 292
imp 30165 540
imp 30163 30166
imp 30160 30167
= 733 279
imp 30169 89
all 30170
imp 30171 89
* 183 5
+ 30173 127
= 30174 320
* 183 1
+ 30176 308
= 30177 320
imp 30178 219
imp 30175 30179
imp 30172 30180
all 30181
= 981 732
imp 30183 89
all 30184
imp 30185 89
+ 11559 142
= 30187 318
= 758 318
imp 30189 219
imp 30188 30190
imp 30186 30191
all 30192
all 30193
= 740 914
= 743 914
imp 30196 219
imp 30195 30197
imp 738 30198
all 30199
all 30200
all 30201
= 740 921
= 743 921
imp 30204 219
imp 30203 30205
imp 738 30206
all 30207
all 30208
all 30209
all 30210
spec 752 285 3262
spec 30211 1 30212
spec 30202 5 30213
spec 30194 127 30214
spec 30182 17 30215
spec 30168 142 30216
mp 188 30217 3262
mp 30137 30218 3262
mp 30131 30219 3262
mp 30148 30156 30220
= 981 183
imp 30222 89
all 30223
imp 30224 89
* 6 308
+ 30226 142
= 30227 292
+ 58 17
= 30229 292
imp 30230 30152
imp 30228 30231
imp 30225 30232
= 964 279
imp 30234 89
all 30235
imp 30236 89
+ 30173 308
= 30238 320
+ 30176 127
= 30240 320
imp 30241 219
imp 30239 30242
imp 30237 30243
all 30244
= 1449 732
imp 30246 89
all 30247
imp 30248 89
+ 11559 285
= 30250 318
imp 30251 30190
imp 30249 30252
all 30253
all 30254
spec 30202 127 30213
spec 30255 5 30256
spec 30245 142 30257
spec 30233 17 30258
mp 30128 30259 3262
mp 30131 30260 3262
mp 30137 30261 3262
mp 30144 30221 30262
mp 30121 3262 30263
+ 30129 5
= 30130 30265
= 12622 42
imp 30267 30121
= 12703 13
imp 30269 29952
all 30270
spec 46 127 3262
spec 30271 5 30272
spec 30268 30129 30273
= 30227 1
= 30162 30229
subst 6967 142 17 30263 6976
refl 30136
law 30278
subst 30276 17 142 30277 30279
= 1 30162
subst 30281 30136 285 3262 30279
subst 15868 30136 30265 30280 30282
subst 30275 285 30265 30283 3262
mp 30266 30274 30284
mp 1486 30264 30285
intro 30286
intro 30287
mp 30137 3262 3262
intro 30289
intro 30290
mp 30139 3262 30291
intro 30292
dne 30293
mp 30137 30288 30294
intro 30295
mp 188 3262 3262
intro 30297
intro 30298
mp 30139 3262 30299
intro 30300
dne 30301
mp 188 30296 30302
intro 30303
+ 2375 17
= 30305 292
imp 30306 89
imp 1636 30307
imp 30308 89
subst 30309 308 208 3262 3262
mp 30140 30304 30310
intro 30311
mp 30131 3262 3262
intro 30313
intro 30314
mp 30133 3262 30315
intro 30316
dne 30317
mp 30131 30312 30318
intro 30319
mp 30128 3262 3262
intro 30321
intro 30322
mp 30133 3262 30323
intro 30324
dne 30325
mp 30128 30320 30326
intro 30327
= 981 5
imp 30329 89
all 30330
imp 30331 89
+ 12500 142
= 30333 292
imp 30334 89
imp 30332 30335
imp 30336 89
subst 30337 308 208 3262 3262
mp 30134 30328 30338
mp 30124 3262 30339
intro 30340
gen 30341
mp 30095 30120 30342
intro 30343
dne 30344
intro 30345
intro 30346
gen 30347
gen 30348
gen 30349
gen 30350
gen 30351
gen 30352
mp 1916 30092 30353
intro 30354
= 1109 142
imp 30356 89
imp 599 30357
imp 30358 89
imp 30359 89
all 30360
imp 30361 89
imp 30362 89
all 30363
imp 30364 89
imp 407 30365
spec 1121 5 3262
spec 30366 1 30367
spec 5029 1 5030
mp 112 30369 19957
subst 206 0 1 3262 5036
mp 206 3262 30371
intro 30372
mp 4992 30370 30373
mp 407 30368 30374
imp 29625 89
imp 1942 206
imp 1908 89
all 30378
imp 30379 89
imp 536 30380
imp 30381 89
imp 30377 30382
imp 30383 89
imp 30384 89
all 30385
imp 30386 89
spec 30385 5 3262
imp 1867 29822
imp 1908 29727
all 30390
imp 29832 29753
all 30392
all 30393
spec 1878 127 3262
spec 30394 17 30395
spec 30391 5 30396
spec 30389 1 30397
mp 1113 30398 3262
mp 1874 30388 30399
intro 30400
mp 30387 3262 30401
intro 30402
gen 30403
mp 1115 3262 30404
intro 30405
dne 30406
mp 30376 3262 30407
intro 30408
gen 30409
mp 1118 30375 30410
intro 30411
dne 30412
mp 1887 3262 30413
intro 30414
imp 206 15140
+ 14240 1
= 30417 17
imp 30418 89
imp 555 30419
imp 30420 89
imp 30421 89
all 30422
imp 30423 89
imp 407 30424
imp 30425 89
imp 30416 30426
imp 30427 89
spec 1885 0 3262
mp 30416 3262 15156
mp 407 18746 3262
mp 4991 30431 18838
intro 30432
dne 30433
intro 30434
mp 30425 30430 30435
intro 30436
mp 30428 30429 30437
intro 30438
mp 1887 3262 30439
intro 30440
mp 207 30415 30441
intro 30442
dne 30443
gen 30444
gen 30445
mp 1889 30355 30446
intro 30447
spec 4993 17 4994
= 263 183
imp 30450 89
all 30451
imp 30452 89
imp 201 407
imp 30453 30454
spec 5018 208 5019
spec 30455 17 30456
spec 30109 1 30110
mp 112 30458 19957
mp 398 30457 30459
mp 1112 3262 29310
intro 30461
dne 30462
mp 599 30460 30463
mp 666 30449 30464
subst 1676 17 0 3262 7295
mp 29294 30465 30466
intro 30467
dne 30468
intro 30469
mp 1858 3262 30470
spec 1868 1 3262
mp 1113 30472 3262
intro 30473
intro 30474
mp 1871 30471 30475
intro 30476
intro 30477
gen 30478
gen 30479
gen 30480
gen 30481
mp 1879 30448 30482
intro 30483
+ 127 69
+ 0 70
= 30485 30486
imp 30487 89
all 30488
imp 30489 89
imp 30490 89
all 30491
imp 30492 89
spec 1765 1 3262
spec 1764 5 30494
+ 142 69
= 30496 30486
imp 30497 89
all 30498
imp 30499 89
imp 30500 89
all 30501
imp 30502 89
+ 142 70
= 30485 30504
imp 30505 89
all 30506
imp 30507 89
imp 30508 89
all 30509
imp 30510 89
+ 142 163
+ 308 416
= 30512 30513
imp 30514 89
all 30515
imp 30516 89
imp 30517 89
all 30518
imp 30519 89
+ 308 163
= 30521 2822
imp 30522 89
all 30523
imp 30524 89
imp 30525 89
all 30526
imp 30527 89
= 30512 2822
imp 30529 89
all 30530
imp 30531 89
imp 30532 89
all 30533
imp 30534 89
imp 30528 30535
imp 30520 30536
+ 308 1413
= 30538 1810
imp 30539 89
all 30540
imp 30541 89
imp 30542 89
all 30543
imp 30544 89
= 30538 1801
imp 30546 89
all 30547
imp 30548 89
imp 30549 89
all 30550
imp 30551 89
imp 1808 30552
imp 30545 30553
all 30554
spec 1797 1 3262
spec 1796 5 30556
spec 30555 17 30557
spec 30537 0 30558
+ 127 70
= 30496 30560
imp 30561 89
all 30562
imp 30563 89
imp 30564 89
all 30565
imp 30566 89
= 1755 30513
imp 30568 89
all 30569
imp 30570 89
imp 30571 89
all 30572
imp 30573 89
imp 30528 30574
spec 1820 1 3262
spec 1819 17 30576
spec 30575 5 30577
= 2936 2946
imp 30579 89
all 30580
imp 30581 89
imp 30582 89
all 30583
imp 30584 89
imp 30585 30528
imp 28515 30586
= 416 285
imp 30588 89
all 30589
imp 30590 89
+ 127 5109
= 30592 13088
imp 30593 89
all 30594
imp 30595 89
imp 30596 89
all 30597
imp 30598 89
imp 30599 1808
imp 30591 30600
all 30601
spec 1830 1 3262
spec 1829 127 30603
spec 30602 17 30604
spec 30587 5 30605
mp 1840 3262 3262
intro 30607
intro 30608
mp 1842 3262 30609
intro 30610
dne 30611
mp 670 3262 3262
intro 30613
intro 30614
mp 1839 30612 30615
intro 30616
dne 30617
mp 670 30606 30618
mp 1776 30619 3262
mp 30567 30578 30620
mp 30511 30559 30621
spec 1833 1 3262
spec 1832 17 30623
mp 592 3262 3262
intro 30625
intro 30626
mp 1842 3262 30627
intro 30628
dne 30629
mp 592 30624 30630
mp 30503 30622 30631
mp 30493 30495 30632
mp 446 3262 30633
mp 670 3262 30618
imp 2015 592
imp 544 30636
all 30637
imp 30638 89
imp 28515 30639
imp 30640 89
imp 30641 89
imp 23013 30642
mp 30641 3262 3262
intro 30644
intro 30645
mp 30643 3262 30646
intro 30647
dne 30648
mp 30638 3262 3262
intro 30650
intro 30651
mp 30640 30649 30652
intro 30653
dne 30654
spec 30637 1 30655
+ 308 69
= 30657 30486
imp 30658 89
all 30659
imp 30660 89
imp 30661 89
all 30662
imp 30663 89
spec 1764 127 30494
= 30657 30504
imp 30666 89
all 30667
imp 30668 89
imp 30669 89
all 30670
imp 30671 89
+ 285 163
= 30673 30513
imp 30674 89
all 30675
imp 30676 89
imp 30677 89
all 30678
imp 30679 89
= 30673 2822
imp 30681 89
all 30682
imp 30683 89
imp 30684 89
all 30685
imp 30686 89
imp 30528 30687
imp 30680 30688
+ 292 1413
= 30690 1810
imp 30691 89
all 30692
imp 30693 89
imp 30694 89
all 30695
imp 30696 89
= 30690 1801
imp 30698 89
all 30699
imp 30700 89
imp 30701 89
all 30702
imp 30703 89
imp 1808 30704
imp 30697 30705
all 30706
spec 1796 127 30556
spec 30707 17 30708
spec 30689 0 30709
+ 308 70
= 30496 30711
imp 30712 89
all 30713
imp 30714 89
imp 30715 89
all 30716
imp 30717 89
spec 30575 127 30577
= 70 285
imp 30720 89
all 30721
imp 30722 89
= 29509 13088
imp 30724 89
all 30725
imp 30726 89
imp 30727 89
all 30728
imp 30729 89
imp 30730 30528
imp 30723 30731
= 416 292
imp 30733 89
all 30734
imp 30735 89
imp 13123 1808
imp 30736 30737
all 30738
spec 1829 142 30603
spec 30739 17 30740
spec 30732 127 30741
mp 544 30742 3262
= 13167 13088
imp 30744 89
all 30745
imp 30746 89
imp 30747 89
all 30748
imp 30749 89
+ 17 5109
+ 285 3415
= 30751 30752
imp 30753 89
all 30754
imp 30755 89
imp 30756 89
all 30757
imp 30758 89
imp 30750 30759
+ 17 321
= 30761 13107
imp 30762 89
all 30763
imp 30764 89
imp 30765 89
all 30766
imp 30767 89
imp 13123 30768
all 30769
spec 1820 142 3262
spec 30770 127 30771
spec 30760 17 30772
mp 2944 30773 3262
mp 29506 30743 30774
mp 30718 30719 30775
mp 30672 30710 30776
mp 592 30624 3262
mp 30503 30777 30778
mp 30664 30665 30779
mp 670 30656 30780
mp 544 30781 3262
intro 30782
intro 30783
gen 30784
mp 1845 30635 30785
intro 30786
mp 1848 30634 30787
intro 30788
intro 30789
intro 30790
gen 30791
gen 30792
gen 30793
gen 30794
mp 1857 30484 30795
intro 30796
+ 0 1800
= 1799 30798
imp 30799 89
all 30800
imp 30801 89
imp 30802 89
all 30803
imp 30804 89
+ 17 29657
= 30806 1756
imp 30807 89
all 30808
imp 30809 89
spec 30803 0 3262
= 14233 30486
spec 30808 1 3262
= 30806 1
= 163 1
+ 0 163
= 1 30816
= 30816 1
+ 0 12504
spec 3 12504 3262
= 30816 2
refl 30486
law 30822
subst 30821 70 12504 12516 30823
subst 30818 30819 12504 30820 30824
subst 30817 30486 12504 30825 30823
subst 30815 12504 30486 30826 12516
subst 28675 70 5 3262 28677
subst 1487 70 30486 30827 30828
= 30806 25
refl 14233
law 30831
subst 30830 10990 0 20901 30832
subst 30814 12085 5 12091 30833
subst 30814 5 30486 30829 30834
mp 30812 30813 30835
intro 30836
mp 30810 30811 30837
intro 30838
mp 30805 3262 30839
intro 30840
gen 30841
mp 1654 3262 30842
intro 30843
dne 30844
intro 30845
gen 30846
gen 30847
mp 1834 30797 30848
intro 30849
+ 127 2488
= 12478 30851
imp 30852 89
all 30853
imp 30854 89
imp 30855 89
all 30856
imp 30857 89
+ 142 3415
= 29509 30859
imp 30860 89
all 30861
imp 30862 89
imp 30863 89
all 30864
imp 30865 89
+ 285 321
+ 308 3556
= 30867 30868
imp 30869 89
all 30870
imp 30871 89
imp 30872 89
all 30873
imp 30874 89
* 292 525
+ 308 30876
= 30877 30859
imp 30878 89
all 30879
imp 30880 89
spec 30873 69 3262
* 285 69
+ 142 30883
+ 127 12943
= 30884 30885
spec 30879 70 3262
= 30877 1
* 2242 5
+ 142 30889
* 8945 17
+ 308 30891
= 30892 1
+ 127 12942
* 8945 5
+ 142 30895
= 30896 1
* 1 12646
+ 30898 127
* 292 163
+ 142 30900
= 1 30901
= 30901 1
+ 127 30898
spec 12623 30898 12624
= 30901 143
= 30900 1
* 285 12504
* 292 2372
= 30909 1
* 1 2242
* 5 8945
= 30912 59
spec 5095 17 5096
refl 30911
law 30915
subst 30913 2242 12646 30914 30916
* 1278 17
spec 5104 17 5106
* 2488 17
* 5109 127
= 30921 2375
refl 30920
law 30923
subst 30922 2488 1278 5113 30924
= 1 30921
spec 5120 17 5126
subst 30926 30920 30908 30927 30924
subst 30910 30920 30918 30925 30928
subst 30910 30918 30911 30919 30929
subst 30910 30911 30898 30917 30930
= 30900 3415
refl 12943
law 30933
subst 30932 70 12504 12516 30934
subst 30907 30908 30898 30931 30935
refl 30885
law 30937
subst 30906 12943 30898 30936 30938
subst 30903 30904 30899 30905 30939
subst 30902 30885 30899 30940 30938
= 30896 143
= 30895 1
* 12690 5
= 30944 1
* 17 1278
* 127 2561
= 30947 1
* 12504 285
spec 12508 285 12509
* 70 285
* 163 292
= 30952 5094
refl 30951
law 30954
subst 30953 70 12504 12516 30955
= 1 30952
spec 12523 285 12529
subst 30957 30951 30946 30958 30955
subst 30948 30951 30949 30956 30959
subst 30948 30949 30898 30950 30960
* 127 5109
= 30962 416
refl 12676
law 30964
subst 30963 2488 1278 5113 30965
* 127 3415
= 12693 30967
spec 12527 285 12528
spec 30968 1 30969
subst 30945 12676 30946 30966 30970
subst 30945 30946 30898 30961 30971
= 30895 64
refl 12942
law 30974
subst 30973 2242 12646 30914 30975
subst 30943 12675 30898 30972 30976
refl 30894
law 30978
subst 30942 12942 30898 30977 30979
subst 30897 30904 30899 30905 30980
subst 30897 30899 30885 30941 30981
+ 142 64
= 12478 30983
= 1 8945
refl 2242
law 30986
subst 30985 2242 308 3262 30987
subst 30984 308 2242 30988 12628
subst 12620 30894 30885 30982 30989
subst 12701 1769 30885 30990 3262
+ 308 12504
= 30892 30992
refl 30890
law 30994
subst 30993 2242 308 3262 30995
subst 30893 1768 30885 30991 30996
* 5 12646
+ 30998 142
= 1 30892
+ 142 30998
spec 12704 30998 12705
= 30892 5609
= 30891 1
* 12646 5
* 12690 17
= 31006 1
* 17 1274
* 127 12608
= 31009 1
* 12732 285
spec 12736 285 12737
* 69 285
* 525 292
= 31014 5094
refl 31013
law 31016
subst 31015 69 12732 12742 31017
= 1 31014
spec 12748 285 12749
subst 31019 31013 31008 31020 31017
subst 31010 31013 31011 31018 31021
subst 31010 31011 30998 31012 31022
* 17 2935
* 127 3214
= 31025 416
spec 5095 5 5096
refl 31024
law 31028
subst 31026 2935 1274 31027 31029
spec 30968 5 30969
subst 31007 31024 31008 31030 31031
subst 31007 31008 30998 31023 31032
= 30891 12504
refl 30889
law 31035
subst 31034 2242 12646 30914 31036
subst 31004 31005 30998 31033 31037
subst 31003 30889 30998 31038 30995
subst 30893 31001 30999 31002 31039
subst 31000 30890 30999 31040 30995
= 30877 5609
= 30876 1
* 285 12732
* 292 2034
= 31045 1
* 5 2242
* 17 8945
= 31048 70
refl 31047
law 31050
subst 31049 2242 12646 30914 31051
* 1274 17
* 17 3415
= 12611 31054
spec 12678 285 12679
spec 31055 17 31056
* 2935 17
* 3214 127
= 31059 2375
refl 31058
law 31061
subst 31060 2935 1274 31027 31062
= 1 31059
* 3214 1
* 292 70
= 31065 31066
spec 5124 5 5125
spec 31067 17 31068
subst 31064 31058 31044 31069 31062
subst 31046 31058 31053 31063 31070
subst 31046 31053 31047 31057 31071
subst 31046 31047 30998 31052 31072
= 30876 3415
refl 30883
law 31075
subst 31074 69 12732 12742 31076
subst 31043 31044 30998 31073 31077
refl 30884
law 31079
subst 31042 30883 30998 31078 31080
subst 30888 31001 30999 31002 31081
subst 30888 30999 30890 31041 31082
subst 30888 30890 30885 30997 31083
mp 30886 30887 31084
intro 31085
mp 30881 30882 31086
intro 31087
mp 30875 3262 31088
intro 31089
gen 31090
mp 1772 3262 31091
intro 31092
dne 31093
mp 30866 3262 31094
intro 31095
gen 31096
mp 1775 3262 31097
intro 31098
dne 31099
mp 30858 3262 31100
intro 31101
gen 31102
mp 1824 3262 31103
intro 31104
dne 31105
intro 31106
intro 31107
gen 31108
gen 31109
gen 31110
gen 31111
mp 1831 30850 31112
intro 31113
spec 29504 1 3262
= 1801 1799
spec 29493 5 3262
+ 142 2999
= 1 31118
refl 1799
law 31120
subst 31119 1799 1801 3262 31121
mp 31116 31117 31122
intro 31123
mp 29495 31115 31124
intro 31125
mp 29506 3262 31126
intro 31127
gen 31128
mp 1804 3262 31129
intro 31130
dne 31131
mp 29498 3262 31132
intro 31133
gen 31134
mp 1807 3262 31135
intro 31136
dne 31137
intro 31138
gen 31139
gen 31140
gen 31141
mp 1821 31114 31142
intro 31143
= 2936 30851
imp 31145 89
all 31146
imp 31147 89
imp 31148 89
all 31149
imp 31150 89
= 13167 30859
imp 31152 89
all 31153
imp 31154 89
imp 31155 89
all 31156
imp 31157 89
= 13188 30868
imp 31159 89
all 31160
imp 31161 89
imp 31162 89
all 31163
imp 31164 89
+ 320 4975
+ 285 3694
= 31166 31167
imp 31168 89
all 31169
imp 31170 89
imp 31171 89
all 31172
imp 31173 89
* 320 148
+ 292 31175
= 31176 30868
imp 31177 89
all 31178
imp 31179 89
spec 31172 150 3262
* 292 150
+ 285 31182
* 292 25
+ 142 31184
= 31183 31185
spec 31178 25 3262
= 31176 1
+ 285 8945
+ 31189 5109
+ 292 26223
+ 31191 5867
= 31192 1
+ 308 3214
+ 31194 5109
+ 285 8940
+ 31196 5867
= 31197 1
+ 29509 3214
+ 285 5867
+ 31200 8940
= 31201 1
+ 30859 3214
+ 13245 8940
= 31204 1
+ 12608 142
+ 5094 31206
* 320 150
+ 308 31208
= 1 31209
= 31209 1
+ 5094 12608
+ 142 31212
+ 2722 13790
+ 308 31214
= 31215 1
+ 142 12608
+ 5094 31217
+ 308 13790
+ 2722 31219
+ 2722 1
= 31220 31221
spec 12704 12608 12705
refl 31218
law 31224
subst 31222 31217 31206 31223 31225
+ 308 31221
+ 2722 5609
= 31227 31228
+ 285 8
+ 5 3176
= 31230 31231
all 31232
spec 34 142 3262
spec 31233 5094 31234
spec 31229 12608 31235
subst 31216 31218 31207 31226 31236
= 31209 5609
= 31208 1
* 292 42
+ 5 127
* 320 31241
= 31242 1
+ 3415 3214
+ 321 8940
= 31245 1
+ 5094 3214
+ 2722 8940
= 31248 31221
spec 18885 17 18886
refl 31247
law 31251
subst 31249 3214 12608 31250 31252
+ 1 8940
= 31245 31254
spec 18885 1 18886
refl 31244
law 31257
subst 31255 3415 5094 31256 31258
subst 31246 31247 31212 31253 31259
* 320 8
+ 321 3556
= 31261 31262
spec 24771 1 24772
spec 31263 17 31264
subst 31243 31244 31212 31260 31265
= 31208 3556
spec 21964 1 21965
refl 31184
law 31269
subst 31267 25 42 31268 31270
subst 31239 31240 31212 31266 31271
refl 31185
law 31273
subst 31238 31184 31212 31272 31274
subst 31211 31213 31207 31237 31275
subst 31210 31185 31207 31276 31274
+ 5094 142
+ 31278 12608
+ 2722 308
+ 31280 13790
= 31281 1
+ 31280 1
= 31283 31228
+ 319 5
+ 31285 1
+ 319 8
= 31286 31287
all 31288
spec 23 5094 3262
spec 31289 142 31290
spec 31284 12608 31291
subst 31282 31218 31207 31226 31292
+ 31278 3214
+ 31280 8940
= 31295 31283
refl 31294
law 31297
subst 31296 3214 12608 31250 31298
= 31204 31254
= 13245 1
+ 142 5094
spec 12704 5094 12705
= 13245 5609
refl 30859
law 31305
subst 31304 3415 5094 31256 31306
subst 31301 31302 31278 31303 31307
refl 31203
law 31309
subst 31300 30859 31278 31308 31310
subst 31205 31294 31279 31299 31311
subst 31205 31279 31207 31293 31312
subst 31205 31207 31185 31277 31313
= 31201 31254
refl 31199
law 31316
subst 31315 29509 30859 3262 31317
subst 31202 31203 31185 31314 31318
+ 12608 308
+ 2561 31320
= 1 31201
+ 2561 308
+ 31323 12608
+ 23891 285
+ 31325 13790
= 31326 1
+ 308 12608
+ 2561 31328
+ 285 13790
+ 23891 31330
+ 23891 1
= 31331 31332
+ 1 285
= 3176 31334
spec 15 308 3262
spec 31335 12608 31336
refl 31329
law 31338
subst 31333 31328 31320 31337 31339
+ 31325 1
+ 23891 3176
= 31341 31342
+ 4450 5
+ 31344 1
+ 4450 8
= 31345 31346
all 31347
spec 23 2561 3262
spec 31348 308 31349
spec 31343 12608 31350
subst 31327 31329 31321 31340 31351
+ 31323 3214
+ 31325 8940
= 31354 31341
refl 31353
law 31356
subst 31355 3214 12608 31250 31357
= 31200 1
+ 308 2561
spec 31335 2561 31336
= 31200 3176
refl 29509
law 31363
subst 31362 5109 2561 18887 31364
subst 31359 31360 31323 31361 31365
subst 31315 29509 31323 31366 31317
subst 31202 31353 31324 31358 31367
subst 31202 31324 31321 31352 31368
subst 31322 31199 31321 31369 31317
+ 31320 2561
+ 13790 285
+ 31372 23891
= 31373 1
+ 12608 31323
+ 13790 31332
+ 13790 1
+ 23891 31377
= 31376 31378
+ 23998 8
+ 23998 1
+ 5 31381
= 31380 31382
all 31383
spec 34 12608 3262
spec 31384 2561 31385
spec 31379 308 31386
+ 12608 31360
+ 285 23891
+ 13790 31389
= 31390 31377
refl 31388
law 31392
subst 31391 31360 31323 31361 31393
+ 31372 1
+ 13790 3176
= 31395 31396
+ 23998 5
+ 31398 1
= 31399 31380
all 31400
spec 23 12608 3262
spec 31401 308 31402
spec 31397 2561 31403
subst 31374 31388 31375 31394 31404
subst 31374 31375 31321 31387 31405
+ 31320 5109
+ 31372 5867
= 31408 31395
refl 31407
law 31410
subst 31409 5109 2561 18887 31411
+ 1 5867
= 31197 31413
= 31196 1
= 31196 3176
refl 31194
law 31417
subst 31416 3214 12608 31250 31418
subst 31415 31328 31320 31337 31419
refl 31195
law 31421
subst 31414 31194 31320 31420 31422
subst 31198 31407 31371 31412 31423
subst 31198 31371 31321 31406 31424
subst 31198 31321 31199 31370 31425
subst 31198 31199 31185 31319 31426
= 31192 31413
refl 31190
law 31429
subst 31428 31189 31194 3262 31430
subst 31193 31195 31185 31427 31431
+ 12690 285
+ 2561 31433
= 1 31192
+ 31433 2561
* 142 320
+ 31437 292
+ 31438 23891
= 31439 1
+ 2561 285
+ 12690 31441
+ 31437 31332
+ 31437 1
+ 23891 31444
= 31443 31445
+ 1051 8
+ 1051 1
+ 5 31448
= 31447 31449
all 31450
spec 34 12690 3262
spec 31451 2561 31452
spec 31446 285 31453
+ 285 2561
+ 12690 31455
+ 292 23891
+ 31437 31457
= 31458 31444
spec 26933 2561 26934
refl 31456
law 31461
subst 31459 31455 31441 31460 31462
+ 31438 1
+ 31437 5846
= 31464 31465
+ 1051 5
+ 31467 1
= 31468 31447
all 31469
spec 23 12690 3262
spec 31470 285 31471
spec 31466 2561 31472
subst 31440 31456 31442 31463 31473
subst 31440 31442 31434 31454 31474
+ 31433 5109
+ 31438 5867
= 31477 31464
refl 31476
law 31479
subst 31478 5109 2561 18887 31480
= 31191 1
+ 285 12690
spec 26933 12690 26934
= 31191 5846
spec 18885 127 18886
refl 31189
law 31487
subst 31485 8945 12690 31486 31488
subst 31482 31483 31433 31484 31489
subst 31428 31189 31433 31490 31430
subst 31193 31476 31436 31481 31491
subst 31193 31436 31434 31475 31492
subst 31435 31190 31434 31493 31430
+ 2561 12690
+ 285 31495
+ 23891 31437
+ 292 31497
= 31498 1
+ 2561 31483
+ 292 31437
+ 23891 31501
= 31502 31332
refl 31500
law 31504
subst 31503 31483 31433 31484 31505
+ 292 31332
+ 23891 5846
= 31507 31508
spec 26859 2561 26860
spec 31509 12690 31510
subst 31499 31500 31434 31506 31511
= 31176 5846
= 31175 1
* 292 31241
* 320 2919
= 31516 1
+ 5109 8945
+ 5867 26223
= 31519 1
+ 2561 8945
+ 23891 26223
= 31522 31332
refl 31521
law 31524
subst 31523 8945 12690 31486 31525
+ 1 26223
= 31519 31527
refl 31518
law 31529
subst 31528 5109 2561 18887 31530
subst 31520 31521 31495 31526 31531
* 320 25
+ 5867 3556
= 31533 31534
spec 24771 5 24772
spec 31535 127 31536
subst 31517 31518 31495 31532 31537
= 31175 3556
spec 12623 5 12624
refl 31182
law 31541
subst 31539 150 31241 31540 31542
subst 31514 31515 31495 31538 31543
refl 31183
law 31545
subst 31513 31182 31495 31544 31546
subst 31188 31496 31434 31512 31547
subst 31188 31434 31190 31494 31548
subst 31188 31190 31185 31432 31549
mp 31186 31187 31550
intro 31551
mp 31180 31181 31552
intro 31553
mp 31174 3262 31554
intro 31555
gen 31556
mp 30862 3262 31557
intro 31558
dne 31559
mp 31165 3262 31560
intro 31561
gen 31562
mp 30865 3262 31563
intro 31564
dne 31565
mp 31158 3262 31566
intro 31567
gen 31568
mp 1772 3262 31569
intro 31570
dne 31571
mp 31151 3262 31572
intro 31573
gen 31574
mp 1775 3262 31575
intro 31576
dne 31577
intro 31578
intro 31579
gen 31580
gen 31581
gen 31582
gen 31583
mp 1798 31144 31584
intro 31585
+ 127 161
= 1800 31587
imp 31588 89
all 31589
imp 31590 89
= 1800 161
imp 31592 89
all 31593
imp 31594 89
= 1275 13356
imp 31596 89
all 31597
imp 31598 89
imp 31599 14367
imp 3555 31600
= 2488 18
imp 31602 89
all 31603
imp 31604 89
= 2488 17
imp 31606 89
all 31607
imp 31608 89
imp 31605 31609
imp 14441 31610
all 31611
spec 1753 127 3262
spec 31612 17 31613
spec 31601 163 31614
= 163 163
spec 31593 5 3262
refl 163
law 31618
mp 31616 31617 31619
intro 31620
mp 31595 31615 31621
= 416 1755
spec 31589 1 3262
= 1413 1
= 1 31587
refl 1755
law 31627
subst 31626 1755 1756 3262 31628
+ 0 1413
= 1 31630
= 31630 1
+ 0 2375
spec 3 2375 3262
= 31630 2
refl 1756
law 31636
subst 31635 416 2375 5135 31637
subst 31632 31633 2375 31634 31638
subst 31631 1756 2375 31639 31637
subst 31625 2375 1756 31640 5135
subst 31625 1756 1755 31629 31641
mp 31623 31624 31642
intro 31643
mp 31591 31622 31644
mp 1825 3262 31645
intro 31646
gen 31647
mp 1759 3262 31648
intro 31649
dne 31650
mp 420 3262 31651
intro 31652
gen 31653
mp 1762 3262 31654
intro 31655
dne 31656
intro 31657
gen 31658
gen 31659
mp 1766 31586 31660
intro 31661
+ 5 17
= 416 31663
imp 31664 89
all 31665
imp 31666 89
= 1800 18
imp 31668 89
all 31669
imp 31670 89
imp 31671 2335
imp 19263 31672
= 1275 18
imp 31674 89
all 31675
imp 31676 89
imp 31677 3555
imp 4281 31678
all 31679
spec 1748 17 3262
spec 31680 1 31681
spec 31673 5 31682
mp 1744 31683 3262
spec 12080 1 12081
subst 2335 8 13 31685 3262
mp 31667 31684 31686
intro 31687
intro 31688
gen 31689
gen 31690
gen 31691
mp 1754 31662 31692
intro 31693
+ 13059 1
= 31695 142
imp 31696 89
all 31697
imp 31698 89
spec 102 142 3262
subst 14441 0 17 30466 31700
intro 31701
= 128 0
imp 31703 89
all 31704
imp 31705 89
spec 1663 17 3262
= 13353 25770
imp 31708 89
all 31709
imp 31710 89
+ 0 5
= 13357 31712
imp 31713 89
all 31714
imp 31715 89
= 143 0
imp 31717 89
all 31718
imp 31719 89
imp 31716 31720
+ 648 1
= 31722 18
imp 31723 89
all 31724
imp 31725 89
= 5609 17
imp 31727 89
all 31728
imp 31729 89
imp 31726 31730
all 31731
spec 181 17 3262
spec 31732 0 31733
spec 31721 127 31734
= 31695 25770
imp 31736 89
all 31737
imp 31738 89
= 13353 13059
imp 31740 89
all 31741
imp 31742 89
+ 13305 1
= 31744 13078
imp 31745 89
all 31746
imp 31747 89
+ 13078 1
= 31749 5
imp 31750 89
all 31751
imp 31752 89
= 31744 5
imp 31754 89
all 31755
imp 31756 89
imp 31753 31757
imp 31748 31758
+ 0 127
+ 308 285
+ 31761 1
= 31762 17
imp 31763 89
all 31764
imp 31765 89
= 31762 5
imp 31767 89
all 31768
imp 31769 89
imp 123 31770
imp 31766 31771
all 31772
spec 140 2921 3262
spec 31773 2905 31774
spec 31759 31760 31775
= 2921 2905
= 13294 1
imp 31778 31757
spec 125 2921 3262
spec 31779 2905 31780
= 1 13059
refl 2905
law 31783
subst 31782 2905 2921 13458 31784
mp 31777 31781 31785
mp 31743 31776 31786
= 143 25770
imp 31788 89
all 31789
imp 31790 89
= 31749 308
imp 31792 89
all 31793
imp 31794 89
imp 18750 31753
imp 31795 31796
+ 285 308
+ 31798 1
= 31799 17
imp 31800 89
all 31801
imp 31802 89
= 31799 5
imp 31804 89
all 31805
imp 31806 89
imp 123 31807
imp 31803 31808
all 31809
spec 140 2905 3262
spec 31810 127 31811
spec 31797 31760 31812
mp 31699 31813 3262
= 127 31760
imp 7557 18750
spec 125 127 3262
spec 31816 31760 31817
= 1 25770
spec 3 127 3262
refl 31760
law 31821
subst 31819 31760 127 31820 31822
mp 31815 31818 31823
mp 31791 31814 31824
mp 31739 31787 31825
mp 31711 31735 31826
mp 31706 31707 31827
mp 1675 31702 31828
intro 31829
= 29926 142
imp 31831 89
all 31832
imp 31833 89
= 31695 1767
imp 31835 89
all 31836
imp 31837 89
= 31749 2242
imp 31839 89
all 31840
imp 31841 89
+ 2242 1
= 31843 5
imp 31844 89
all 31845
imp 31846 89
imp 31847 31753
imp 31842 31848
spec 31810 1800 31811
spec 31849 127 31850
= 2905 1800
= 13059 1
imp 31853 31753
spec 125 2905 3262
spec 31854 1800 31855
= 1 1767
refl 1800
law 31858
subst 31857 1800 2905 3262 31859
mp 31852 31856 31860
mp 31838 31851 31861
= 29716 142
imp 31863 89
all 31864
imp 31865 89
= 29926 2999
imp 31867 89
all 31868
imp 31869 89
= 31843 2238
imp 31871 89
all 31872
imp 31873 89
+ 2238 1
= 31875 5
imp 31876 89
all 31877
imp 31878 89
imp 31879 31847
imp 31874 31880
+ 8945 1
= 31882 17
imp 31883 89
all 31884
imp 31885 89
= 31882 5
imp 31887 89
all 31888
imp 31889 89
imp 123 31890
imp 31886 31891
all 31892
spec 140 1800 3262
spec 31893 1413 31894
spec 31881 127 31895
= 5609 308
imp 31897 89
all 31898
imp 31899 89
= 3176 285
imp 31901 89
all 31902
imp 31903 89
= 31843 2935
imp 31905 89
all 31906
imp 31907 89
imp 123 31908
imp 31904 31909
= 5846 292
imp 31911 89
all 31912
imp 31913 89
+ 3214 1
= 31915 5109
imp 31916 89
all 31917
imp 31918 89
imp 123 31919
imp 31914 31920
all 31921
= 5996 127
imp 31923 89
all 31924
imp 31925 89
= 18875 163
imp 31927 89
all 31928
imp 31929 89
imp 123 31930
imp 31926 31931
all 31932
all 31933
spec 172 142 3262
spec 31934 142 31935
spec 31922 1 31936
spec 31910 5 31937
spec 107 142 3262
mp 31900 31938 31939
mp 219 31940 15105
mp 31870 31896 31941
= 1413 127
= 2999 1
imp 31944 31879
spec 125 1413 3262
spec 31945 127 31946
mp 31943 31947 3262
mp 31866 31942 31948
mp 31834 31862 31949
mp 31699 31830 31950
mp 29120 3262 31951
intro 31952
= 2488 142
imp 31954 89
all 31955
imp 31956 89
spec 31955 1 3262
= 29491 13059
= 13456 12622
= 2935 142
imp 31960 31961
+ 1 3214
= 31963 13
= 3214 5
imp 31964 31965
all 31966
spec 46 1275 3262
spec 31967 127 31968
spec 31962 142 31969
= 2936 1
+ 2238 2935
= 31972 1
* 285 150
= 31974 1
= 31974 2488
refl 24942
law 31977
subst 31976 25 5 3262 31978
subst 31975 1767 13059 3262 31979
= 1 31974
* 285 128
+ 2238 2488
= 31982 31983
* 292 8
+ 5109 3415
= 31985 31986
all 31987
spec 74 308 3262
spec 31988 17 31989
spec 31984 1 31990
subst 31981 24942 24943 31991 31978
subst 31973 24942 13059 31980 31992
= 2936 13456
= 1 2238
refl 2999
law 31996
subst 31995 2999 142 3262 31997
refl 29491
law 31999
subst 31994 142 2999 31998 32000
subst 31971 24943 13059 31993 32001
mp 31959 31970 32002
mp 29117 31958 32003
intro 32004
mp 31957 3262 32005
intro 32006
gen 32007
mp 122 3262 32008
intro 32009
dne 32010
mp 29120 3262 32011
intro 32012
mp 215 31953 32013
intro 32014
dne 32015
mp 29120 3262 32016
intro 32017
gen 32018
mp 24920 3262 32019
intro 32020
dne 32021
mp 19263 3262 32022
intro 32023
gen 32024
mp 419 3262 32025
intro 32026
dne 32027
intro 32028
intro 32029
gen 32030
gen 32031
gen 32032
mp 1749 31694 32033
intro 32034
mp 1720 3262 3262
intro 32036
intro 32037
mp 1722 3262 32038
intro 32039
dne 32040
mp 446 3262 3262
intro 32042
intro 32043
mp 1719 32041 32044
intro 32045
dne 32046
mp 446 3262 32047
mp 1722 3262 30627
intro 32049
dne 32050
mp 592 3262 32051
imp 670 592
imp 544 32053
all 32054
imp 32055 89
imp 22998 32056
imp 32057 89
imp 32058 89
imp 23013 32059
mp 32058 3262 3262
intro 32061
intro 32062
mp 32060 3262 32063
intro 32064
dne 32065
mp 32055 3262 3262
intro 32067
intro 32068
mp 32057 32066 32069
intro 32070
dne 32071
spec 32054 1 32072
mp 670 32073 3262
mp 592 32074 3262
intro 32075
intro 32076
gen 32077
mp 1726 32052 32078
intro 32079
mp 1729 32048 32080
intro 32081
intro 32082
gen 32083
gen 32084
gen 32085
mp 1736 32035 32086
intro 32087
imp 1689 89
all 32089
imp 32090 89
imp 29708 89
all 32092
imp 32093 89
spec 32092 1 3262
imp 1867 29708
imp 1908 29739
all 32097
imp 29832 29765
all 32099
all 32100
spec 1693 127 3262
spec 32101 17 32102
spec 32098 5 32103
spec 32096 1 32104
mp 1113 32105 3262
mp 1689 32095 32106
intro 32107
mp 32094 3262 32108
intro 32109
gen 32110
mp 1115 3262 32111
intro 32112
dne 32113
mp 32091 3262 32114
intro 32115
gen 32116
mp 1118 30375 32117
intro 32118
dne 32119
mp 1712 3262 32120
intro 32121
= 5 5
imp 206 32123
+ 59 17
= 32125 17
imp 32126 89
all 32127
imp 32128 89
imp 32129 89
imp 201 32130
imp 32131 89
imp 407 32132
imp 32133 89
imp 32124 32134
imp 32135 89
spec 1710 5 3262
intro 14466
mp 32124 3262 32138
mp 32133 32139 30435
intro 32140
mp 32136 32137 32141
intro 32142
mp 1712 3262 32143
intro 32144
mp 207 32122 32145
intro 32146
dne 32147
gen 32148
gen 32149
mp 1714 32088 32150
intro 32151
mp 1677 3262 30470
mp 599 3262 30463
spec 1680 5 3262
mp 1112 3262 29847
intro 32156
dne 32157
mp 1110 32155 32158
intro 32159
mp 1682 32154 32160
intro 32161
intro 32162
mp 1686 32153 32163
intro 32164
intro 32165
gen 32166
gen 32167
gen 32168
gen 32169
mp 1694 32152 32170
intro 32171
mp 102 3262 28971
spec 92 1 3262
mp 92 3262 32174
intro 15119
gen 32176
mp 1667 32175 32177
intro 32178
mp 1670 32173 32179
intro 32180
gen 32181
mp 1674 32172 32182
intro 32183
spec 228 0 15147
mp 1662 32185 3262
mp 112 32186 19957
intro 32187
gen 32188
mp 1664 32184 32189
intro 32190
= 29612 17
imp 32192 89
all 32193
imp 32194 89
= 128 163
imp 32196 89
all 32197
imp 32198 89
= 143 161
imp 32200 89
all 32201
imp 32202 89
= 162 5
imp 32204 89
all 32205
imp 32206 89
imp 32207 794
imp 32203 32208
imp 123 18750
imp 31730 32210
all 32211
spec 140 17 3262
spec 32212 70 32213
spec 32209 5 32214
= 143 1413
imp 32216 89
all 32217
imp 32218 89
imp 407 32219
spec 437 17 3262
spec 32220 1 32221
mp 407 32222 30374
mp 32199 32215 32223
imp 30815 32207
spec 125 70 3262
spec 32225 5 32226
mp 1652 32227 3262
mp 32195 32224 32228
intro 32229
= 163 416
subst 32231 1 0 3262 28677
subst 30815 10990 0 20901 32232
subst 1487 70 0 32233 30828
mp 1695 3262 32234
intro 32235
mp 207 32230 32236
mp 132 3262 32237
intro 32238
gen 32239
mp 1654 3262 32240
intro 32241
dne 32242
intro 32243
intro 32244
gen 32245
gen 32246
mp 1659 32191 32247
intro 32248
= 981 963
imp 32250 89
all 32251
imp 32252 89
imp 25849 1542
all 32254
all 32255
all 32256
= 964 25856
imp 32258 89
all 32259
imp 32260 89
+ 25861 285
= 142 32262
imp 32263 89
all 32264
imp 32265 89
imp 32266 89
imp 32261 32267
imp 32268 89
imp 32269 25885
imp 32270 89
imp 32271 89
imp 32257 32272
imp 32273 89
imp 32274 89
imp 278 32275
imp 32276 89
imp 32277 89
imp 262 32278
imp 32279 89
imp 32280 89
all 32281
imp 32282 89
imp 32283 89
all 32284
imp 32285 89
imp 32286 89
all 32287
imp 32288 89
imp 32289 89
all 32290
imp 32291 89
imp 32292 1639
imp 1566 32293
imp 32253 32294
all 32295
all 32296
all 32297
all 32298
all 32299
imp 1647 32300
all 32301
= 981 0
imp 32303 89
all 32304
imp 32305 89
imp 23284 1639
imp 1485 32307
imp 32306 32308
all 32309
all 32310
all 32311
all 32312
all 32313
ind 1647
= 981 308
imp 32316 89
all 32317
imp 32318 89
spec 196 142 3262
= 964 0
imp 32321 89
all 32322
imp 32323 89
imp 112 20344
imp 32324 32325
spec 20371 0 20372
spec 32326 142 32327
mp 32306 32328 3262
mp 18764 32329 18766
mp 32319 32320 32330
intro 32331
dne 32332
intro 32333
intro 32334
intro 32335
gen 32336
gen 32337
gen 32338
gen 32339
gen 32340
mp 32314 32315 32341
imp 3443 3673
imp 32343 89
imp 32344 89
imp 278 32345
imp 32346 89
imp 32347 89
imp 262 32348
imp 32349 89
imp 32350 89
all 32351
imp 32352 89
imp 32353 89
all 32354
imp 32355 89
imp 32356 89
all 32357
imp 32358 89
imp 32359 89
all 32360
imp 32361 89
imp 32362 20213
imp 32363 89
imp 32364 89
all 32365
imp 32366 89
imp 32367 89
all 32368
imp 25953 3316
all 32370
all 32371
all 32372
= 1449 25960
imp 32374 89
all 32375
imp 32376 89
+ 25965 292
= 142 32378
imp 32379 89
all 32380
imp 32381 89
imp 32382 89
imp 32377 32383
imp 32384 89
imp 32385 25989
imp 32386 89
imp 32387 89
imp 32373 32388
imp 32389 89
imp 32390 89
imp 278 32391
imp 32392 89
imp 32393 89
imp 262 32394
imp 32395 89
imp 32396 89
all 32397
imp 32398 89
imp 32399 89
all 32400
imp 32401 89
imp 32402 89
all 32403
imp 32404 89
imp 32405 89
all 32406
imp 32407 89
+ 4302 3694
= 142 32409
imp 32410 20315
imp 32411 89
imp 32412 89
imp 19637 32413
imp 32414 89
imp 32415 89
all 32416
imp 32417 89
imp 32418 89
all 32419
imp 32420 89
imp 32408 32421
= 280 3942
imp 32423 89
all 32424
imp 32425 89
imp 32426 2148
all 32427
all 32428
all 32429
s 3445
* 32431 127
s 32432
= 964 32433
imp 32434 89
all 32435
imp 32436 89
* 1 32433
+ 32438 285
= 142 32439
imp 32440 89
all 32441
imp 32442 89
imp 32443 89
imp 32437 32444
imp 32445 89
* 32431 5
s 32447
= 981 32448
imp 32449 89
all 32450
imp 32451 89
* 1 32448
+ 32453 308
= 17 32454
imp 32455 89
all 32456
imp 32457 89
imp 32458 89
imp 32452 32459
imp 32460 89
imp 32461 89
imp 32446 32462
imp 32463 89
imp 32464 89
imp 32430 32465
imp 32466 89
imp 32467 89
imp 278 32468
imp 32469 89
imp 32470 89
imp 262 32471
imp 32472 89
imp 32473 89
all 32474
imp 32475 89
imp 32476 89
all 32477
imp 32478 89
imp 32479 89
all 32480
imp 32481 89
imp 32482 89
all 32483
imp 32484 89
= 127 25831
= 17 25833
imp 32487 89
imp 32486 32488
imp 32489 89
imp 32490 89
imp 25572 32491
imp 32492 89
imp 32493 89
all 32494
imp 32495 89
imp 32496 89
all 32497
imp 32498 89
imp 32485 32499
all 32500
imp 1025 3059
all 32502
all 32503
all 32504
imp 32505 1150
imp 32506 89
imp 32507 89
imp 278 32508
imp 32509 89
imp 32510 89
imp 262 32511
imp 32512 89
imp 32513 89
all 32514
imp 32515 89
imp 32516 89
all 32517
imp 32518 89
imp 32519 89
all 32520
imp 32521 89
imp 32522 89
all 32523
imp 32524 89
= 127 25933
imp 32526 25937
imp 32527 89
imp 32528 89
imp 4020 32529
imp 32530 89
imp 32531 89
all 32532
imp 32533 89
imp 32534 89
all 32535
imp 32536 89
imp 32525 32537
all 32538
all 32539
imp 1025 19211
all 32541
all 32542
all 32543
imp 32544 1150
imp 32545 89
imp 32546 89
imp 278 32547
imp 32548 89
imp 32549 89
imp 262 32550
imp 32551 89
imp 32552 89
all 32553
imp 32554 89
imp 32555 89
all 32556
imp 32557 89
imp 32558 89
all 32559
imp 32560 89
imp 32561 89
all 32562
imp 32563 89
+ 4047 1178
s 32565
+ 32566 1
= 32567 327
imp 32568 89
all 32569
imp 32570 89
+ 332 32565
= 292 32572
imp 32573 89
all 32574
imp 32575 89
imp 32576 89
imp 32571 32577
imp 32578 89
imp 32579 4080
imp 32580 89
imp 317 32581
imp 301 32582
imp 1174 32583
all 32584
all 32585
all 32586
imp 32587 1253
imp 32588 89
imp 32589 89
imp 278 32590
imp 32591 89
imp 32592 89
imp 262 32593
imp 32594 89
imp 32595 89
all 32596
imp 32597 89
imp 32598 89
all 32599
imp 32600 89
imp 32601 89
all 32602
imp 32603 89
imp 32604 89
all 32605
imp 32606 89
+ 4407 1275
= 127 32608
imp 32609 26041
imp 32610 89
imp 32611 89
imp 32607 32612
imp 32613 89
imp 32614 89
all 32615
imp 32616 89
imp 32617 89
all 32618
imp 32619 89
imp 32564 32620
all 32621
all 32622
all 32623
spec 1297 292 3262
spec 32624 285 32625
spec 32540 308 32626
spec 32501 5 32627
spec 32422 1 32628
mp 32292 32629 3262
imp 1632 89
imp 20340 32631
imp 32632 89
= 964 142
imp 32634 89
all 32635
imp 32636 89
imp 20340 89
imp 32637 32638
imp 32639 89
= 285 292
imp 32641 89
subst 20930 127 20205 3262 20932
= 25 20474
imp 32644 89
all 32645
imp 32646 89
= 964 17
imp 32648 89
all 32649
imp 32650 89
= 1449 127
imp 32652 89
all 32653
imp 32654 89
imp 136 20368
imp 32655 32656
= 1436 17
imp 32658 89
all 32659
imp 32660 89
= 1436 5
imp 32662 89
all 32663
imp 32664 89
imp 123 32665
imp 32661 32666
all 32667
spec 140 734 3262
spec 32668 5 32669
spec 32657 20205 32670
imp 30332 89
imp 32651 32672
imp 3503 25370
imp 32674 89
imp 32675 89
imp 278 32676
imp 32677 89
imp 32678 89
imp 262 32679
imp 32680 89
imp 32681 89
all 32682
imp 32683 89
imp 32684 89
all 32685
imp 32686 89
imp 32687 89
all 32688
imp 32689 89
imp 32690 89
all 32691
imp 32692 89
= 1449 320
imp 32694 89
all 32695
imp 32696 89
= 1436 318
imp 32698 89
all 32699
imp 32700 89
imp 3645 23632
imp 32702 89
imp 32703 89
imp 278 32704
imp 32705 89
imp 32706 89
imp 262 32707
imp 32708 89
imp 32709 89
all 32710
imp 32711 89
imp 32712 89
all 32713
imp 32714 89
imp 32715 89
all 32716
imp 32717 89
imp 32718 89
all 32719
imp 32720 89
= 1449 3589
imp 32722 89
all 32723
imp 32724 89
+ 3594 292
= 142 32726
imp 32727 89
all 32728
imp 32729 89
imp 32730 89
imp 32725 32731
imp 32732 89
imp 32733 3847
imp 32734 89
imp 32735 89
imp 3585 32736
imp 32737 89
imp 32738 89
imp 278 32739
imp 32740 89
imp 32741 89
imp 262 32742
imp 32743 89
imp 32744 89
all 32745
imp 32746 89
imp 32747 89
all 32748
imp 32749 89
imp 32750 89
all 32751
imp 32752 89
imp 32753 89
all 32754
imp 32755 89
imp 20344 89
imp 32655 32757
imp 32758 89
imp 32756 32759
imp 32721 32760
imp 32701 32761
= 3064 914
imp 32763 89
all 32764
imp 32765 89
imp 3822 23680
imp 32767 89
imp 32768 89
imp 278 32769
imp 32770 89
imp 32771 89
imp 262 32772
imp 32773 89
imp 32774 89
all 32775
imp 32776 89
imp 32777 89
all 32778
imp 32779 89
imp 32780 89
all 32781
imp 32782 89
imp 32783 89
all 32784
imp 32785 89
imp 20368 89
imp 32661 32787
imp 32788 89
imp 25572 32789
imp 32786 32790
imp 32766 32791
all 32792
= 3444 921
imp 32794 89
all 32795
imp 32796 89
imp 3720 3937
all 32798
all 32799
all 32800
imp 23786 3795
imp 32802 89
imp 32803 89
imp 32801 32804
imp 32805 89
imp 32806 89
imp 278 32807
imp 32808 89
imp 32809 89
imp 262 32810
imp 32811 89
imp 32812 89
all 32813
imp 32814 89
imp 32815 89
all 32816
imp 32817 89
imp 32818 89
all 32819
imp 32820 89
imp 32821 89
all 32822
imp 32823 89
= 3064 17
imp 32825 89
all 32826
imp 32827 89
imp 32828 1637
imp 32829 89
imp 25614 32830
imp 32824 32831
imp 32797 32832
all 32833
all 32834
= 3586 919
imp 32836 89
all 32837
imp 32838 89
imp 3898 4084
all 32840
all 32841
all 32842
imp 32843 3976
imp 32844 89
imp 32845 89
imp 278 32846
imp 32847 89
imp 32848 89
imp 262 32849
imp 32850 89
imp 32851 89
all 32852
imp 32853 89
imp 32854 89
all 32855
imp 32856 89
imp 32857 89
all 32858
imp 32859 89
imp 32860 89
all 32861
imp 32862 89
imp 4825 1639
imp 32863 32864
imp 32839 32865
all 32866
all 32867
all 32868
= 981 1177
imp 32870 89
all 32871
imp 32872 89
= 964 16630
imp 32874 89
all 32875
imp 32876 89
+ 16635 285
= 142 32878
imp 32879 89
all 32880
imp 32881 89
imp 32882 89
imp 32877 32883
imp 32884 89
imp 32885 10705
imp 32886 89
imp 32887 89
imp 16628 32888
imp 32889 89
imp 32890 89
imp 278 32891
imp 32892 89
imp 32893 89
imp 262 32894
imp 32895 89
imp 32896 89
all 32897
imp 32898 89
imp 32899 89
all 32900
imp 32901 89
imp 32902 89
all 32903
imp 32904 89
imp 32905 89
all 32906
imp 32907 89
imp 32908 1639
imp 24155 32909
imp 32873 32910
all 32911
all 32912
all 32913
all 32914
spec 32915 285 3262
spec 32869 308 32916
spec 32835 142 32917
spec 32793 5 32918
spec 32762 1 32919
= 5846 320
imp 32921 89
all 32922
imp 32923 89
imp 15868 89
imp 32925 32665
imp 14707 32926
spec 225 285 3262
spec 32927 292 32928
= 1449 1435
imp 32930 89
all 32931
imp 32932 89
= 1436 6
imp 32934 89
all 32935
imp 32936 89
imp 32937 14707
spec 430 285 3262
spec 32938 292 32939
mp 32933 32940 3262
mp 32924 32929 32941
mp 32642 32942 3262
mp 32697 32920 32943
mp 32693 32944 3262
mp 32362 32945 3262
mp 32651 3262 3262
intro 32947
intro 32948
mp 32673 32946 32949
intro 32950
dne 32951
mp 32651 32671 32952
= 25 183
imp 32954 89
all 32955
imp 32956 89
= 128 279
imp 32958 89
all 32959
imp 32960 89
imp 1636 136
imp 32961 32962
imp 123 794
imp 4391 32964
all 32965
spec 140 5 3262
spec 32966 6 32967
spec 32963 20205 32968
spec 117 5 3262
mp 32957 32969 32970
+ 8228 1300
= 280 32972
imp 32973 89
all 32974
imp 32975 89
+ 127 1316
= 7 32977
imp 32978 89
all 32979
imp 32980 89
imp 32981 89
imp 32976 32982
imp 32983 89
imp 32756 32984
imp 3574 32985
= 184 923
imp 32987 89
all 32988
imp 32989 89
= 7 939
imp 32991 89
all 32992
imp 32993 89
imp 32994 89
imp 32990 32995
imp 32996 89
imp 25572 32997
imp 3713 32998
all 32999
= 184 19967
imp 33001 89
all 33002
imp 33003 89
= 7 19982
imp 33005 89
all 33006
imp 33007 89
imp 33008 89
imp 33004 33009
imp 33010 89
imp 16409 33011
imp 3891 33012
all 33013
all 33014
+ 1176 1413
= 184 33016
imp 33017 89
all 33018
imp 33019 89
= 7 1195
imp 33021 89
all 33022
imp 33023 89
imp 33024 89
imp 33020 33025
imp 33026 89
imp 16458 33027
imp 4042 33028
all 33029
all 33030
all 33031
spec 1433 318 3262
spec 33032 320 33033
spec 33015 292 33034
spec 33000 5 33035
spec 32986 1 33036
mp 3432 33037 3262
mp 32362 33038 3262
mp 20478 3262 3262
intro 33040
intro 33041
mp 20485 33039 33042
intro 33043
dne 33044
mp 20478 32971 33045
mp 32647 32953 33046
subst 20368 20205 127 32643 33047
mp 32637 3262 33048
subst 1676 17 20208 3262 7295
= 8 20479
imp 33051 89
all 33052
imp 33053 89
imp 123 20344
imp 32651 33055
spec 20371 1 20372
spec 33056 20208 33057
mp 30332 3262 3262
intro 33059
intro 33060
mp 32673 32946 33061
intro 33062
dne 33063
mp 30332 33058 33064
imp 201 123
imp 32957 33066
spec 140 1 3262
spec 139 208 33068
spec 33067 20208 33069
spec 117 1 3262
mp 117 33070 33071
mp 20483 3262 3262
intro 33073
intro 33074
mp 20485 33039 33075
intro 33076
dne 33077
mp 20483 33072 33078
mp 33054 33065 33079
subst 20344 20208 17 33050 33080
mp 20340 33049 33081
intro 33082
mp 32640 3262 33083
intro 33084
imp 7557 89
imp 29952 33086
= 3444 3604
imp 33088 89
all 33089
imp 33090 89
+ 3609 914
= 17 33092
imp 33093 89
all 33094
imp 33095 89
imp 33096 89
imp 33091 33097
imp 33098 89
imp 33099 89
imp 3602 33100
imp 33101 89
imp 33102 89
imp 3585 33103
imp 33104 89
imp 33105 89
imp 278 33106
imp 33107 89
imp 33108 89
imp 262 33109
imp 33110 89
imp 33111 89
all 33112
imp 33113 89
imp 33114 89
all 33115
imp 33116 89
imp 33117 89
all 33118
imp 33119 89
imp 33120 89
all 33121
imp 33122 89
= 285 17
imp 7275 89
imp 33124 33125
imp 33126 89
imp 32756 33127
imp 33123 33128
= 292 5
imp 11507 89
imp 33130 33131
imp 33132 89
imp 25572 33133
imp 4712 33134
all 33135
imp 4725 3973
imp 33137 89
imp 33138 89
imp 3941 33139
imp 33140 89
imp 33141 89
imp 278 33142
imp 33143 89
imp 33144 89
imp 262 33145
imp 33146 89
imp 33147 89
all 33148
imp 33149 89
imp 33150 89
all 33151
imp 33152 89
imp 33153 89
all 33154
imp 33155 89
imp 33156 89
all 33157
imp 33158 89
imp 11594 1488
imp 33160 89
imp 25614 33161
imp 33159 33162
all 33163
all 33164
imp 4825 1490
imp 24058 33166
all 33167
all 33168
all 33169
imp 26098 1490
imp 24155 33171
all 33172
all 33173
all 33174
all 33175
imp 26164 1465
imp 33177 89
imp 33178 89
imp 278 33179
imp 33180 89
imp 33181 89
imp 262 33182
imp 33183 89
imp 33184 89
all 33185
imp 33186 89
imp 33187 89
all 33188
imp 33189 89
imp 33190 89
all 33191
imp 33192 89
imp 33193 89
all 33194
imp 33195 89
imp 26184 1490
imp 33196 33197
all 33198
all 33199
all 33200
all 33201
all 33202
spec 1498 318 3262
spec 33203 320 33204
spec 33176 292 33205
spec 33170 308 33206
spec 33165 142 33207
spec 33136 5 33208
spec 33129 1 33209
imp 7474 6890
imp 33211 89
imp 33212 89
imp 278 33213
imp 33214 89
imp 33215 89
imp 262 33216
imp 33217 89
imp 33218 89
all 33219
imp 33220 89
imp 33221 89
all 33222
imp 33223 89
imp 33224 89
all 33225
imp 33226 89
imp 33227 89
all 33228
imp 33229 89
subst 33230 285 292 3262 3262
mp 3499 33210 33231
mp 32362 33232 3262
mp 29952 3262 3262
intro 33234
intro 33235
mp 33087 33233 33236
intro 33237
dne 33238
subst 11434 308 5 33239 11629
subst 1636 20205 127 32643 33045
subst 1903 5 308 33240 33241
mp 32637 3262 33242
mp 7557 3262 3262
intro 33244
intro 33245
mp 33087 33233 33246
intro 33247
dne 33248
subst 6967 142 1 33249 6976
subst 201 20208 17 33050 33078
subst 1862 1 142 33250 33251
mp 20340 33243 33252
intro 33253
mp 32640 3262 33254
intro 33255
mp 32642 33085 33256
intro 33257
dne 33258
intro 33259
mp 20209 3262 3262
intro 33261
intro 33262
mp 20211 3262 33263
intro 33264
dne 33265
mp 20209 33260 33266
intro 33267
mp 20206 3262 3262
intro 33269
intro 33270
mp 20211 3262 33271
intro 33272
dne 33273
mp 20206 33268 33274
intro 33275
mp 20212 3262 3262
intro 33277
intro 33278
mp 32363 3262 33279
intro 33280
dne 33281
mp 20212 33276 33282
intro 33283
mp 32362 3262 3262
intro 33285
intro 33286
mp 32363 3262 33287
intro 33288
dne 33289
mp 32362 33284 33290
intro 33291
mp 32364 33292 3262
mp 32640 3262 33293
intro 33294
gen 33295
mp 32366 3262 33296
intro 33297
dne 33298
mp 32633 3262 33299
intro 33300
gen 33301
mp 32369 32630 33302
intro 33303
dne 33304
intro 33305
intro 33306
intro 33307
gen 33308
gen 33309
gen 33310
gen 33311
gen 33312
intro 33313
gen 33314
mp 32302 32342 33315
intro 33316
gen 33317
gen 33318
mp 1651 32249 33319
intro 33320
imp 20068 25005
imp 33322 89
imp 33323 89
imp 278 33324
imp 33325 89
imp 33326 89
imp 262 33327
imp 33328 89
imp 33329 89
all 33330
imp 33331 89
imp 33332 89
all 33333
imp 33334 89
imp 33335 89
all 33336
imp 33337 89
imp 33338 89
all 33339
imp 33340 89
imp 20122 1490
imp 33341 33342
all 33343
all 33344
all 33345
all 33346
imp 1496 33347
all 33348
imp 20801 18978
imp 33350 89
imp 33351 89
imp 278 33352
imp 33353 89
imp 33354 89
imp 262 33355
imp 33356 89
imp 33357 89
all 33358
imp 33359 89
imp 33360 89
all 33361
imp 33362 89
imp 33363 89
all 33364
imp 33365 89
imp 33366 89
all 33367
imp 33368 89
imp 20821 1490
imp 33369 33370
all 33371
all 33372
all 33373
all 33374
ind 1496
imp 23264 20774
imp 33377 89
imp 33378 89
imp 278 33379
imp 33380 89
imp 33381 89
imp 262 33382
imp 33383 89
imp 33384 89
all 33385
imp 33386 89
imp 33387 89
all 33388
imp 33389 89
imp 33390 89
all 33391
imp 33392 89
imp 33393 89
all 33394
imp 33395 89
imp 33396 20796
imp 18950 1368
imp 33398 89
imp 33399 89
imp 278 33400
imp 33401 89
imp 33402 89
imp 262 33403
imp 33404 89
imp 33405 89
all 33406
imp 33407 89
imp 33408 89
all 33409
imp 33410 89
imp 33411 89
all 33412
imp 33413 89
imp 33414 89
all 33415
imp 33416 89
imp 33417 1391
all 33418
+ 3279 1300
s 33420
+ 33421 1
= 33422 327
imp 33423 89
all 33424
imp 33425 89
+ 332 33420
= 292 33427
imp 33428 89
all 33429
imp 33430 89
imp 33431 89
imp 33426 33432
imp 33433 89
imp 33434 3312
imp 33435 89
imp 317 33436
imp 301 33437
imp 284 33438
all 33439
all 33440
all 33441
imp 33442 1368
imp 33443 89
imp 33444 89
imp 278 33445
imp 33446 89
imp 33447 89
imp 262 33448
imp 33449 89
imp 33450 89
all 33451
imp 33452 89
imp 33453 89
all 33454
imp 33455 89
imp 33456 89
all 33457
imp 33458 89
imp 33459 89
all 33460
imp 33461 89
imp 33462 1391
all 33463
all 33464
spec 1395 308 3262
spec 33465 142 33466
spec 33419 5 33467
spec 33397 1 33468
mp 20821 33469 3262
mp 1390 33470 20877
intro 33471
dne 33472
subst 1696 5 51 33473 14466
imp 23264 19005
imp 33475 89
imp 33476 89
imp 278 33477
imp 33478 89
imp 33479 89
imp 262 33480
imp 33481 89
imp 33482 89
all 33483
imp 33484 89
imp 33485 89
all 33486
imp 33487 89
imp 33488 89
all 33489
imp 33490 89
imp 33491 89
all 33492
imp 33493 89
imp 33494 19027
spec 33419 127 33467
spec 33495 17 33496
mp 33369 33497 3262
mp 18946 33498 25293
intro 33499
dne 33500
subst 7557 51 5 33474 33501
mp 1486 3262 33502
mp 1390 33470 20885
intro 33504
dne 33505
subst 13905 1 0 33506 13925
mp 18946 33498 19157
intro 33508
dne 33509
subst 14998 0 1 33507 33510
mp 1487 33503 33511
intro 33512
intro 33513
intro 33514
gen 33515
gen 33516
gen 33517
gen 33518
mp 33375 33376 33519
= 308 20143
= 142 20145
imp 33522 89
imp 33521 33523
imp 33524 89
imp 33525 89
imp 20142 33526
imp 33527 89
imp 33528 89
all 33529
imp 33530 89
imp 33531 89
all 33532
imp 32257 25888
imp 33534 89
imp 33535 89
imp 278 33536
imp 33537 89
imp 33538 89
imp 262 33539
imp 33540 89
imp 33541 89
all 33542
imp 33543 89
imp 33544 89
all 33545
imp 33546 89
imp 33547 89
all 33548
imp 33549 89
imp 33550 89
all 33551
imp 33552 89
= 285 20205
imp 33554 20210
imp 33555 89
imp 33556 89
imp 32362 33557
imp 33558 89
imp 33559 89
all 33560
imp 33561 89
imp 33562 89
all 33563
imp 33564 89
imp 33553 33565
imp 32373 25992
imp 33567 89
imp 33568 89
imp 278 33569
imp 33570 89
imp 33571 89
imp 262 33572
imp 33573 89
imp 33574 89
all 33575
imp 33576 89
imp 33577 89
all 33578
imp 33579 89
imp 33580 89
all 33581
imp 33582 89
imp 33583 89
all 33584
imp 33585 89
= 127 32409
imp 33587 20315
imp 33588 89
imp 33589 89
imp 19637 33590
imp 33591 89
imp 33592 89
all 33593
imp 33594 89
imp 33595 89
all 33596
imp 33597 89
imp 33586 33598
all 33599
imp 1025 2148
all 33601
all 33602
all 33603
imp 33604 1150
imp 33605 89
imp 33606 89
imp 278 33607
imp 33608 89
imp 33609 89
imp 262 33610
imp 33611 89
imp 33612 89
all 33613
imp 33614 89
imp 33615 89
all 33616
imp 33617 89
imp 33618 89
all 33619
imp 33620 89
imp 33621 89
all 33622
imp 33623 89
imp 1174 3759
all 33625
all 33626
all 33627
imp 33628 1253
imp 33629 89
imp 33630 89
imp 278 33631
imp 33632 89
imp 33633 89
imp 262 33634
imp 33635 89
imp 33636 89
all 33637
imp 33638 89
imp 33639 89
all 33640
imp 33641 89
imp 33642 89
all 33643
imp 33644 89
imp 33645 89
all 33646
imp 33647 89
imp 33648 32491
imp 33649 89
imp 33650 89
all 33651
imp 33652 89
imp 33653 89
all 33654
imp 33655 89
imp 33624 33656
all 33657
all 33658
imp 1025 20509
all 33660
all 33661
all 33662
imp 33663 1150
imp 33664 89
imp 33665 89
imp 278 33666
imp 33667 89
imp 33668 89
imp 262 33669
imp 33670 89
imp 33671 89
all 33672
imp 33673 89
imp 33674 89
all 33675
imp 33676 89
imp 33677 89
all 33678
imp 33679 89
imp 33680 89
all 33681
imp 33682 89
+ 3900 1178
s 33684
+ 33685 1
= 33686 327
imp 33687 89
all 33688
imp 33689 89
+ 332 33684
= 292 33691
imp 33692 89
all 33693
imp 33694 89
imp 33695 89
imp 33690 33696
imp 33697 89
imp 33698 3933
imp 33699 89
imp 317 33700
imp 301 33701
imp 1174 33702
all 33703
all 33704
all 33705
imp 33706 1253
imp 33707 89
imp 33708 89
imp 278 33709
imp 33710 89
imp 33711 89
imp 262 33712
imp 33713 89
imp 33714 89
all 33715
imp 33716 89
imp 33717 89
all 33718
imp 33719 89
imp 33720 89
all 33721
imp 33722 89
imp 33723 89
all 33724
imp 33725 89
+ 938 1275
= 127 33727
imp 33728 25937
imp 33729 89
imp 33730 89
imp 33726 33731
imp 33732 89
imp 33733 89
all 33734
imp 33735 89
imp 33736 89
all 33737
imp 33738 89
imp 33683 33739
all 33740
all 33741
all 33742
spec 1297 285 3262
spec 33743 308 33744
spec 33659 142 33745
spec 33600 127 33746
spec 33566 17 33747
mp 33341 33748 3262
= 308 127
imp 30121 89
imp 33750 33751
imp 33752 89
= 308 32409
= 142 20313
imp 33755 89
imp 33754 33756
imp 33757 89
imp 33758 89
imp 19637 33759
imp 33760 89
imp 33761 89
all 33762
imp 33763 89
imp 33764 89
all 33765
= 1436 25960
imp 33767 89
all 33768
imp 33769 89
+ 25965 320
= 142 33771
imp 33772 89
all 33773
imp 33774 89
imp 33775 89
imp 33770 33776
imp 33777 89
= 1449 25975
imp 33779 89
all 33780
imp 33781 89
+ 25980 292
= 17 33783
imp 33784 89
all 33785
imp 33786 89
imp 33787 89
imp 33782 33788
imp 33789 89
imp 33790 89
imp 33778 33791
imp 33792 89
imp 33793 89
imp 32373 33794
imp 33795 89
imp 33796 89
imp 278 33797
imp 33798 89
imp 33799 89
imp 262 33800
imp 33801 89
imp 33802 89
all 33803
imp 33804 89
imp 33805 89
all 33806
imp 33807 89
imp 33808 89
all 33809
imp 33810 89
imp 33811 89
all 33812
imp 33813 89
= 3064 32433
imp 33815 89
all 33816
imp 33817 89
+ 32438 318
= 142 33819
imp 33820 89
all 33821
imp 33822 89
imp 33823 89
imp 33818 33824
imp 33825 89
imp 33826 32462
imp 33827 89
imp 33828 89
imp 32430 33829
imp 33830 89
imp 33831 89
imp 278 33832
imp 33833 89
imp 33834 89
imp 262 33835
imp 33836 89
imp 33837 89
all 33838
imp 33839 89
imp 33840 89
all 33841
imp 33842 89
imp 33843 89
all 33844
imp 33845 89
imp 33846 89
all 33847
imp 33848 89
= 285 25831
imp 33850 32488
imp 33851 89
imp 33852 89
imp 25572 33853
imp 33854 89
imp 33855 89
all 33856
imp 33857 89
imp 33858 89
all 33859
imp 33860 89
imp 33849 33861
= 280 4771
imp 33863 89
all 33864
imp 33865 89
imp 33866 3059
all 33867
all 33868
all 33869
* 7960 127
s 33871
= 964 33872
imp 33873 89
all 33874
imp 33875 89
* 1 33872
+ 33877 285
= 142 33878
imp 33879 89
all 33880
imp 33881 89
imp 33882 89
imp 33876 33883
imp 33884 89
= 981 7962
imp 33886 89
all 33887
imp 33888 89
+ 7967 308
= 17 33890
imp 33891 89
all 33892
imp 33893 89
imp 33894 89
imp 33889 33895
imp 33896 89
imp 33897 89
imp 33885 33898
imp 33899 89
imp 33900 89
imp 33870 33901
imp 33902 89
imp 33903 89
imp 278 33904
imp 33905 89
imp 33906 89
imp 262 33907
imp 33908 89
imp 33909 89
all 33910
imp 33911 89
imp 33912 89
all 33913
imp 33914 89
imp 33915 89
all 33916
imp 33917 89
imp 33918 89
all 33919
imp 33920 89
imp 25614 32529
imp 33922 89
imp 33923 89
all 33924
imp 33925 89
imp 33926 89
all 33927
imp 33928 89
imp 33921 33929
all 33930
imp 1025 3759
all 33932
all 33933
all 33934
imp 33935 1150
imp 33936 89
imp 33937 89
imp 278 33938
imp 33939 89
imp 33940 89
imp 262 33941
imp 33942 89
imp 33943 89
all 33944
imp 33945 89
imp 33946 89
all 33947
imp 33948 89
imp 33949 89
all 33950
imp 33951 89
imp 33952 89
all 33953
imp 33954 89
imp 4132 26044
imp 33956 89
imp 33957 89
all 33958
imp 33959 89
imp 33960 89
all 33961
imp 33962 89
imp 33955 33963
all 33964
all 33965
imp 1025 19782
all 33967
all 33968
all 33969
imp 33970 1150
imp 33971 89
imp 33972 89
imp 278 33973
imp 33974 89
imp 33975 89
imp 262 33976
imp 33977 89
imp 33978 89
all 33979
imp 33980 89
imp 33981 89
all 33982
imp 33983 89
imp 33984 89
all 33985
imp 33986 89
imp 33987 89
all 33988
imp 33989 89
+ 1194 1275
= 127 33991
imp 33992 26103
imp 33993 89
imp 33994 89
imp 25708 33995
imp 33996 89
imp 33997 89
all 33998
imp 33999 89
imp 34000 89
all 34001
imp 34002 89
imp 33990 34003
all 34004
all 34005
all 34006
spec 1297 320 3262
spec 34007 292 34008
spec 33966 285 34009
spec 33931 127 34010
spec 33862 17 34011
mp 33814 34012 3262
= 285 142
imp 33750 89
imp 34014 34015
imp 34016 89
= 292 308
imp 34014 89
imp 34018 34019
imp 34020 89
= 320 1
+ 27614 4973
+ 8240 9297
= 34024 1
subst 11434 308 32409 3262 11629
+ 11297 9297
= 34027 1301
imp 3763 27032
imp 34029 89
imp 34030 89
imp 278 34031
imp 34032 89
imp 34033 89
imp 262 34034
imp 34035 89
imp 34036 89
all 34037
imp 34038 89
imp 34039 89
all 34040
imp 34041 89
imp 34042 89
all 34043
imp 34044 89
imp 34045 89
all 34046
imp 34047 89
= 1449 3766
imp 34049 89
all 34050
imp 34051 89
+ 3771 292
= 142 34053
imp 34054 89
all 34055
imp 34056 89
imp 34057 89
imp 34052 34058
imp 34059 89
imp 34060 25549
imp 34061 89
imp 34062 89
imp 3763 34063
imp 34064 89
imp 34065 89
imp 278 34066
imp 34067 89
imp 34068 89
imp 262 34069
imp 34070 89
imp 34071 89
all 34072
imp 34073 89
imp 34074 89
all 34075
imp 34076 89
imp 34077 89
all 34078
imp 34079 89
imp 34080 89
all 34081
imp 34082 89
imp 30121 29953
imp 34084 89
imp 34083 34085
imp 34048 34086
imp 3941 27130
imp 34088 89
imp 34089 89
imp 278 34090
imp 34091 89
imp 34092 89
imp 262 34093
imp 34094 89
imp 34095 89
all 34096
imp 34097 89
imp 34098 89
all 34099
imp 34100 89
imp 34101 89
all 34102
imp 34103 89
imp 34104 89
all 34105
imp 34106 89
imp 33087 89
imp 25614 34108
imp 34107 34109
all 34110
imp 4770 27181
imp 34112 89
imp 34113 89
imp 278 34114
imp 34115 89
imp 34116 89
imp 262 34117
imp 34118 89
imp 34119 89
all 34120
imp 34121 89
imp 34122 89
all 34123
imp 34124 89
imp 34125 89
all 34126
imp 34127 89
imp 34128 89
all 34129
imp 34130 89
imp 4825 29971
imp 34131 34132
all 34133
all 34134
imp 16628 27309
imp 34136 89
imp 34137 89
imp 278 34138
imp 34139 89
imp 34140 89
imp 262 34141
imp 34142 89
imp 34143 89
all 34144
imp 34145 89
imp 34146 89
all 34147
imp 34148 89
imp 34149 89
all 34150
imp 34151 89
imp 34152 89
all 34153
imp 34154 89
imp 32908 1490
imp 34155 34156
all 34157
all 34158
all 34159
spec 34160 127 3262
spec 34135 17 34161
spec 34111 5 34162
spec 34087 1 34163
mp 25486 34164 3262
mp 19637 34165 3262
mp 1486 3262 3262
intro 34167
intro 34168
mp 1489 34166 34169
intro 34170
dne 34171
subst 20930 127 5 34172 20932
+ 1299 3871
= 34174 1301
mp 1487 3262 3262
intro 34176
intro 34177
mp 1489 34166 34178
intro 34179
dne 34180
subst 1676 17 1 34181 7295
refl 32409
law 34183
subst 34175 1 17 34182 34184
subst 34028 5 127 34173 34185
subst 34025 32409 308 34026 34186
subst 34022 34023 308 34187 3262
mp 34018 3262 34188
+ 127 15780
+ 142 8228
= 34191 1
subst 6967 142 20313 3262 6976
+ 1 8228
= 34194 1317
+ 17 11297
= 34196 1317
refl 20313
law 34198
subst 34197 1 17 34182 34199
subst 34195 5 127 34173 34200
subst 34192 20313 142 34193 34201
subst 15868 34190 142 34202 3262
mp 34014 34189 34203
intro 34204
intro 34205
mp 33755 3262 3262
intro 34207
intro 34208
mp 33757 3262 34209
intro 34210
dne 34211
mp 33755 34206 34212
intro 34213
mp 33754 3262 3262
intro 34215
intro 34216
mp 33757 3262 34217
intro 34218
dne 34219
mp 33754 34214 34220
intro 34221
mp 33758 3262 3262
intro 34223
intro 34224
mp 33760 3262 34225
intro 34226
dne 34227
mp 33758 34222 34228
intro 34229
mp 19637 3262 3262
intro 34231
intro 34232
mp 33760 3262 34233
intro 34234
dne 34235
mp 19637 34230 34236
intro 34237
mp 33761 34238 3262
mp 34021 3262 34239
intro 34240
gen 34241
mp 33763 3262 34242
intro 34243
dne 34244
mp 34017 3262 34245
intro 34246
gen 34247
mp 33766 34013 34248
intro 34249
dne 34250
intro 34251
mp 33522 3262 3262
intro 34253
intro 34254
mp 33524 3262 34255
intro 34256
dne 34257
mp 33522 34252 34258
intro 34259
mp 33521 3262 3262
intro 34261
intro 34262
mp 33524 3262 34263
intro 34264
dne 34265
mp 33521 34260 34266
intro 34267
mp 33525 3262 3262
intro 34269
intro 34270
mp 33527 3262 34271
intro 34272
dne 34273
mp 33525 34268 34274
intro 34275
mp 20142 3262 3262
intro 34277
intro 34278
mp 33527 3262 34279
intro 34280
dne 34281
mp 20142 34276 34282
intro 34283
mp 33528 34284 3262
mp 33753 3262 34285
intro 34286
gen 34287
mp 33530 3262 34288
intro 34289
dne 34290
mp 30124 3262 34291
intro 34292
gen 34293
mp 33533 33749 34294
intro 34295
dne 34296
intro 34297
intro 34298
gen 34299
gen 34300
gen 34301
gen 34302
intro 34303
gen 34304
mp 33349 33520 34305
gen 34306
gen 34307
mp 1499 33321 34308
intro 34309
+ 17 17
+ 34311 1
= 34312 1414
imp 34313 89
all 34314
imp 34315 89
= 184 34311
imp 34317 89
all 34318
imp 34319 89
+ 127 127
= 280 34321
imp 34322 89
all 34323
imp 34324 89
+ 34321 1
= 34326 5
imp 34327 89
all 34328
imp 34329 89
imp 34330 1636
imp 34325 34331
+ 5087 416
+ 5 5
spec 14716 34334 14717
spec 34332 34333 34335
+ 2370 1
= 34337 34311
imp 34338 89
all 34339
imp 34340 89
= 184 2370
imp 34342 89
all 34343
imp 34344 89
= 280 20695
imp 34346 89
all 34347
imp 34348 89
+ 20695 1
= 34350 5
imp 34351 89
all 34352
imp 34353 89
imp 34354 1636
imp 34349 34355
spec 14716 12079 14717
spec 34356 34334 34357
= 6 12079
imp 12058 1636
spec 125 6 3262
spec 34360 12079 34361
subst 12083 12079 3173 12082 12099
subst 12058 3173 12079 34363 12101
mp 34359 34362 34364
mp 34345 34358 34365
= 34312 34311
imp 34367 89
all 34368
imp 34369 89
= 34350 34321
imp 34371 89
all 34372
imp 34373 89
imp 34330 34354
imp 34374 34375
+ 24779 1
= 34377 17
imp 34378 89
all 34379
imp 34380 89
= 34377 5
imp 34382 89
all 34383
imp 34384 89
imp 123 34385
imp 34381 34386
all 34387
spec 140 12079 3262
spec 34388 34334 34389
spec 34376 34334 34390
= 34350 150
imp 34392 89
all 34393
imp 34394 89
imp 407 34395
imp 29166 34396
= 143 142
imp 34398 89
all 34399
imp 34400 89
= 149 13356
imp 34402 89
all 34403
imp 34404 89
imp 123 34405
imp 34401 34406
all 34407
+ 13178 1
= 34409 150
imp 34410 89
all 34411
imp 34412 89
imp 123 34413
imp 30148 34414
all 34415
all 34416
spec 159 5 3262
spec 34417 5 34418
spec 34408 51 34419
spec 34397 5 34420
mp 29162 34421 29184
imp 20661 666
imp 1273 403
all 34424
imp 20688 403
all 34426
all 34427
= 247 285
imp 34429 89
all 34430
imp 34431 89
imp 20721 403
all 34433
all 34434
all 34435
imp 34432 34436
spec 1406 142 3262
spec 34437 127 34438
mp 1411 34439 3262
spec 34428 17 34440
spec 34425 5 34441
spec 34423 1 34442
mp 1020 34443 3262
mp 403 34422 34444
mp 34341 34391 34445
= 34334 34334
= 34311 1
imp 34448 34330
spec 125 34334 3262
spec 34449 34334 34450
refl 34334
law 34452
mp 34447 34451 34453
mp 34370 34446 34454
mp 34341 34366 34455
mp 34320 34336 34456
+ 1412 1
= 34458 1414
imp 34459 89
all 34460
imp 34461 89
= 34312 1412
imp 34463 89
all 34464
imp 34465 89
= 34326 5082
imp 34467 89
all 34468
imp 34469 89
+ 5082 1
= 34471 5
imp 34472 89
all 34473
imp 34474 89
imp 34475 34330
imp 34470 34476
+ 142 142
+ 34478 1
= 34479 17
imp 34480 89
all 34481
imp 34482 89
= 34479 5
imp 34484 89
all 34485
imp 34486 89
imp 123 34487
imp 34483 34488
all 34489
spec 140 34334 3262
spec 34490 5087 34491
spec 34477 34333 34492
* 17 246
+ 34494 1
= 34495 1412
imp 34496 89
all 34497
imp 34498 89
= 34312 34494
imp 34500 89
all 34501
imp 34502 89
* 127 246
= 34326 34504
imp 34505 89
all 34506
imp 34507 89
+ 34504 1
= 34509 5
imp 34510 89
all 34511
imp 34512 89
imp 34513 34330
imp 34508 34514
* 5 246
spec 34490 34516 34491
spec 34515 5087 34517
= 34334 34516
spec 34449 34516 34450
= 1 34494
= 34494 1
* 5 16192
* 17 16192
= 34524 1
+ 14277 14277
+ 14279 14279
= 34527 1
+ 5 14277
+ 17 14279
= 34530 25
refl 34529
law 34532
subst 34531 14277 5 14278 34533
+ 1 14279
= 34527 34535
refl 34526
law 34537
subst 34536 14277 5 14278 34538
subst 34528 34529 34334 34534 34539
* 17 263
+ 14279 70
= 34541 34542
spec 21428 51 21429
spec 34543 51 34544
subst 34525 34526 34334 34540 34545
= 34494 70
refl 34516
law 34548
subst 34547 246 16192 16210 34549
subst 34522 34523 34334 34546 34550
subst 34521 34516 34334 34551 34549
mp 34519 34520 34552
mp 34503 34518 34553
= 34458 1412
imp 34555 89
all 34556
imp 34557 89
= 34509 5082
imp 34559 89
all 34560
imp 34561 89
imp 34475 34513
imp 34562 34563
* 142 246
+ 34565 1
= 34566 17
imp 34567 89
all 34568
imp 34569 89
= 34566 5
imp 34571 89
all 34572
imp 34573 89
imp 123 34574
imp 34570 34575
all 34576
spec 140 34516 3262
spec 34577 5087 34578
spec 34564 5087 34579
= 247 5
imp 34581 89
all 34582
imp 34583 89
= 34509 163
imp 34585 89
all 34586
imp 34587 89
imp 34584 34588
imp 29166 34589
= 162 1413
imp 34591 89
all 34592
imp 34593 89
imp 123 34594
imp 34401 34595
all 34596
= 29716 163
imp 34598 89
all 34599
imp 34600 89
imp 123 34601
imp 30148 34602
all 34603
all 34604
spec 172 5 3262
spec 34605 5 34606
spec 34597 246 34607
spec 34590 142 34608
mp 29162 34609 29184
mp 1411 34610 3262
mp 34499 34580 34611
= 5087 5087
= 1412 1
imp 34614 34475
spec 125 5087 3262
spec 34615 5087 34616
refl 5087
law 34618
mp 34613 34617 34619
mp 34558 34612 34620
mp 34499 34554 34621
mp 34466 34493 34622
+ 1412 0
+ 34624 1
= 34625 1414
imp 34626 89
all 34627
imp 34628 89
= 34458 34624
imp 34630 89
all 34631
imp 34632 89
+ 5082 0
= 34471 34634
imp 34635 89
all 34636
imp 34637 89
+ 34634 1
= 34639 5
imp 34640 89
all 34641
imp 34642 89
imp 34643 34475
imp 34638 34644
+ 24728 1
= 34646 17
imp 34647 89
all 34648
imp 34649 89
= 34646 5
imp 34651 89
all 34652
imp 34653 89
imp 123 34654
imp 34650 34655
all 34656
+ 5087 0
spec 140 5087 3262
spec 34657 34658 34659
spec 34645 34333 34660
= 5087 34658
spec 34615 34658 34616
= 1 34624
add0 5087
law 34665
refl 34658
law 34667
subst 34664 34658 5087 34666 34668
mp 34662 34663 34669
mp 34633 34661 34670
+ 1414 1
= 34672 1414
imp 34673 89
all 34674
imp 34675 89
+ 5082 2999
= 34639 34677
imp 34678 89
all 34679
imp 34680 89
+ 34677 1
= 34682 5
imp 34683 89
all 34684
imp 34685 89
imp 34686 34643
imp 34681 34687
+ 24728 0
+ 34689 1
= 34690 17
imp 34691 89
all 34692
imp 34693 89
= 34690 5
imp 34695 89
all 34696
imp 34697 89
imp 123 34698
imp 34694 34699
all 34700
spec 140 34658 3262
spec 34701 34333 34702
spec 34688 34333 34703
= 2 1413
imp 34705 89
all 34706
imp 34707 89
= 34471 5082
imp 34709 89
all 34710
imp 34711 89
+ 5082 5
= 34639 34713
imp 34714 89
all 34715
imp 34716 89
imp 112 34717
imp 34712 34718
= 34646 24728
imp 34720 89
all 34721
imp 34722 89
+ 24728 17
+ 34724 1
+ 24728 5
= 34725 34726
imp 34727 89
all 34728
imp 34729 89
imp 123 34730
imp 34723 34731
all 34732
+ 28749 1
= 34734 127
imp 34735 89
all 34736
imp 34737 89
+ 28749 17
+ 34739 1
= 34740 150
imp 34741 89
all 34742
imp 34743 89
imp 123 34744
imp 34738 34745
all 34746
all 34747
spec 159 5087 3262
spec 34748 5087 34749
spec 34733 0 34750
spec 34719 416 34751
spec 107 5087 3262
mp 34558 34752 34753
spec 112 416 3262
mp 34708 34754 34755
mp 34629 34704 34756
= 34333 34333
= 1414 1
imp 34759 34686
spec 125 34333 3262
spec 34760 34333 34761
refl 34333
law 34763
mp 34758 34762 34764
mp 34676 34757 34765
mp 34629 34671 34766
mp 34462 34623 34767
mp 34316 34457 34768
mp 1418 3262 34769
= 22440 1420
imp 34771 89
all 34772
imp 34773 89
= 7 3173
imp 34775 89
all 34776
imp 34777 89
= 184 5606
imp 34779 89
all 34780
imp 34781 89
+ 5606 1
= 34783 5
imp 34784 89
all 34785
imp 34786 89
imp 34787 201
imp 34782 34788
+ 5 5111
spec 16519 263 16520
spec 34789 34790 34791
= 208 263
= 6 1
imp 34794 201
spec 125 208 3262
spec 34795 263 34796
spec 15 1 3262
spec 14 51 34798
= 1 12079
= 12079 1
s 15137
= 12086 208
refl 34802
law 34804
subst 34803 15137 1 15152 34805
addS 1 0
law 34807
subst 34801 34802 208 34806 34808
refl 2387
law 34810
subst 34800 2387 208 34809 34811
subst 34794 2387 263 34799 34812
mp 34793 34797 34813
mp 34778 34792 34814
+ 1420 1
= 34816 1420
imp 34817 89
all 34818
imp 34819 89
+ 127 12646
= 34783 34821
imp 34822 89
all 34823
imp 34824 89
+ 34821 1
= 34826 5
imp 34827 89
all 34828
imp 34829 89
imp 34830 34787
imp 34825 34831
+ 22248 1
= 34833 17
imp 34834 89
all 34835
imp 34836 89
= 34833 5
imp 34838 89
all 34839
imp 34840 89
imp 123 34841
imp 34837 34842
all 34843
spec 140 263 3262
spec 34844 34790 34845
spec 34832 34790 34846
= 8 1419
imp 34848 89
all 34849
imp 34850 89
= 34783 150
imp 34852 89
all 34853
imp 34854 89
imp 123 34855
imp 666 34856
= 34783 13356
imp 34858 89
all 34859
imp 34860 89
imp 123 34861
imp 536 34862
all 34863
all 34857
all 34865
spec 159 51 3262
spec 34866 5 34867
spec 34864 1 34868
spec 34857 5111 34869
mp 403 34870 34444
+ 14277 1
= 34872 1419
imp 34873 89
all 34874
imp 34875 89
= 8 14277
imp 34877 89
all 34878
imp 34879 89
= 25 14279
imp 34881 89
all 34882
imp 34883 89
+ 14279 1
= 34885 5
imp 34886 89
all 34887
imp 34888 89
imp 34889 123
imp 34884 34890
spec 139 52 33068
spec 34891 5111 34892
= 1 52
spec 125 1 3262
spec 124 52 34895
= 1 14277
spec 53 1 3262
refl 52
law 34899
subst 34897 52 1 34898 34900
mp 34894 34896 34901
mp 34880 34893 34902
+ 1419 1
= 34904 1419
imp 34905 89
all 34906
imp 34907 89
= 34885 12646
imp 34909 89
all 34910
imp 34911 89
= 12920 5
imp 34913 89
all 34914
imp 34915 89
imp 34916 34889
imp 34912 34917
+ 22252 1
= 34919 17
imp 34920 89
all 34921
imp 34922 89
= 34919 5
imp 34924 89
all 34925
imp 34926 89
imp 123 34927
imp 34923 34928
all 34929
spec 140 52 3262
spec 34930 5111 34931
spec 34918 5111 34932
= 34885 69
imp 34934 89
all 34935
imp 34936 89
imp 407 34937
imp 29162 34938
= 1863 163
imp 34940 89
all 34941
imp 34942 89
imp 123 34943
imp 29166 34944
all 34945
spec 172 1 3262
spec 171 1 34947
spec 34946 51 34948
spec 34939 142 34949
spec 107 1 3262
mp 107 34950 34951
= 263 246
imp 34953 89
all 34954
imp 34955 89
imp 34584 407
imp 34956 34957
spec 5018 246 5019
spec 34958 142 34959
spec 117 51 3262
mp 34956 34960 34961
mp 1411 34962 3262
mp 5605 34952 34963
mp 34876 34933 34964
= 5111 5111
= 1419 1
imp 34967 34916
spec 125 5111 3262
spec 34968 5111 34969
refl 5111
law 34971
mp 34966 34970 34972
mp 34908 34965 34973
mp 34876 34903 34974
mp 34851 34871 34975
mp 34774 34847 34976
= 34790 34790
= 1420 1
imp 34979 34830
spec 125 34790 3262
spec 34980 34790 34981
refl 34790
law 34983
mp 34978 34982 34984
mp 34820 34977 34985
mp 34774 34815 34986
mp 1424 34770 34987
intro 34988
intro 34989
intro 34990
gen 34991
gen 34992
gen 34993
gen 34994
gen 34995
mp 1434 34310 34996
intro 34997
imp 1170 403
all 34999
all 35000
imp 1403 35001
all 35002
imp 1388 403
all 35004
all 35005
ind 1403
spec 398 0 3262
subst 407 51 5 20881 35008
intro 35009
gen 35010
gen 35011
mp 35006 35007 35012
+ 12608 1
= 35014 20410
imp 35015 89
all 35016
imp 35017 89
= 263 12608
imp 35019 89
all 35020
imp 35021 89
= 263 13790
imp 35023 89
all 35024
imp 35025 89
= 31377 5
imp 35027 89
all 35028
imp 35029 89
imp 35030 407
imp 35026 35031
spec 5018 1274 5019
spec 35032 1276 35033
= 263 163
imp 35035 89
all 35036
imp 35037 89
imp 407 35038
imp 666 35039
spec 414 5 3262
spec 35040 285 35041
imp 20401 666
imp 20142 403
all 35044
spec 35045 5 3262
spec 35043 1 35046
mp 1273 35047 3262
mp 403 35042 35048
= 263 51
imp 35050 89
all 35051
imp 35052 89
imp 407 407
imp 35053 35054
spec 5018 51 5019
spec 35055 285 35056
mp 35053 35057 35008
spec 34958 285 34959
mp 34956 35059 34961
mp 20420 35060 3262
mp 4990 35058 35061
mp 4990 35049 35062
mp 35022 35034 35063
+ 12608 0
+ 35065 1
= 35066 20410
imp 35067 89
all 35068
imp 35069 89
= 35014 35065
imp 35071 89
all 35072
imp 35073 89
+ 13790 0
= 31377 35075
imp 35076 89
all 35077
imp 35078 89
+ 35075 1
= 35080 5
imp 35081 89
all 35082
imp 35083 89
imp 35084 35030
imp 35079 35085
= 31381 17
imp 35087 89
all 35088
imp 35089 89
= 31381 5
imp 35091 89
all 35092
imp 35093 89
imp 123 35094
imp 35090 35095
all 35096
+ 1274 0
spec 140 1274 3262
spec 35097 35098 35099
spec 35086 1276 35100
= 1274 35098
= 12608 1
imp 35103 35030
spec 125 1274 3262
spec 35104 35098 35105
= 1 35065
add0 1274
law 35108
refl 35098
law 35110
subst 35107 35098 1274 35109 35111
mp 35102 35106 35112
mp 35074 35101 35113
+ 20410 1
= 35115 20410
imp 35116 89
all 35117
imp 35118 89
+ 13790 3214
= 35080 35120
imp 35121 89
all 35122
imp 35123 89
+ 35120 1
= 35125 5
imp 35126 89
all 35127
imp 35128 89
imp 35129 35084
imp 35124 35130
+ 23998 0
+ 35132 1
= 35133 17
imp 35134 89
all 35135
imp 35136 89
= 35133 5
imp 35138 89
all 35139
imp 35140 89
imp 123 35141
imp 35137 35142
all 35143
spec 140 35098 3262
spec 35144 1276 35145
spec 35131 1276 35146
= 2 2935
imp 35148 89
all 35149
imp 35150 89
= 35014 12608
imp 35152 89
all 35153
imp 35154 89
= 31377 13790
imp 35156 89
all 35157
imp 35158 89
+ 13790 5
= 35080 35160
imp 35161 89
all 35162
imp 35163 89
imp 112 35164
imp 35159 35165
= 31381 23998
imp 35167 89
all 35168
imp 35169 89
+ 23998 17
+ 35171 1
= 35172 31398
imp 35173 89
all 35174
imp 35175 89
imp 123 35176
imp 35170 35177
all 35178
+ 11642 1
= 35180 127
imp 35181 89
all 35182
imp 35183 89
+ 11642 17
+ 35185 1
= 35186 150
imp 35187 89
all 35188
imp 35189 89
imp 123 35190
imp 35184 35191
all 35192
all 35193
spec 159 1274 3262
spec 35194 1274 35195
spec 35179 0 35196
spec 35166 1275 35197
spec 107 1274 3262
mp 35155 35198 35199
spec 112 1275 3262
mp 35151 35200 35201
mp 35070 35147 35202
= 1276 1276
= 20410 1
imp 35205 35129
spec 125 1276 3262
spec 35206 1276 35207
refl 1276
law 35209
mp 35204 35208 35210
mp 35119 35203 35211
mp 35070 35114 35212
mp 35018 35064 35213
subst 407 1276 127 20933 35214
intro 35215
mp 1280 35216 20572
intro 35217
mp 1277 35218 20580
intro 35219
mp 1283 35220 20588
intro 35221
mp 1273 35222 20596
intro 35223
mp 1286 35224 3262
mp 536 3262 35225
intro 35226
gen 35227
mp 1288 3262 35228
intro 35229
dne 35230
mp 666 3262 35231
intro 35232
gen 35233
mp 1291 20336 35234
intro 35235
dne 35236
intro 35237
gen 35238
gen 35239
intro 35240
gen 35241
mp 35003 35013 35242
intro 35243
gen 35244
gen 35245
mp 1407 34998 35246
intro 35247
imp 14973 23043
imp 35249 89
imp 18946 89
imp 7299 89
imp 7391 28910
imp 35253 89
= 1449 15448
imp 35255 89
all 35256
imp 35257 89
+ 15453 292
= 308 35259
imp 35260 89
all 35261
imp 35262 89
imp 35263 89
imp 35258 35264
imp 35265 89
imp 15461 11507
imp 35266 35267
s 11688
= 184 35269
imp 35270 89
all 35271
imp 35272 89
* 1 35269
+ 35274 17
= 285 35275
imp 35276 89
all 35277
imp 35278 89
imp 35279 89
imp 35273 35280
imp 35281 89
= 7 35269
imp 35283 89
all 35284
imp 35285 89
+ 35274 5
= 285 35287
imp 35288 89
all 35289
imp 35290 89
imp 35291 89
imp 35286 35292
imp 35293 89
imp 35294 119
imp 35282 35295
all 35296
spec 15903 0 15924
spec 35297 308 35298
spec 35268 51 35299
mp 1352 35300 3262
mp 262 35301 3262
mp 7391 3262 35302
= 964 14606
imp 35304 89
all 35305
imp 35306 89
+ 14611 285
= 127 35308
imp 35309 89
all 35310
imp 35311 89
imp 35312 89
imp 35307 35313
imp 35314 89
imp 14997 7275
imp 35315 35316
spec 15027 142 15049
spec 35317 0 35318
mp 1364 35319 3262
mp 278 35320 3262
mp 18768 35303 35321
intro 35322
intro 35323
mp 1364 3262 3262
intro 35325
intro 35326
mp 1366 3262 35327
intro 35328
dne 35329
mp 1364 35324 35330
intro 35331
mp 1352 3262 3262
intro 35333
intro 35334
mp 1366 3262 35335
intro 35336
dne 35337
mp 1352 35332 35338
intro 35339
mp 1367 3262 3262
intro 35341
intro 35342
mp 1369 3262 35343
intro 35344
dne 35345
mp 1367 35340 35346
intro 35347
mp 1340 3262 3262
intro 35349
intro 35350
mp 1369 3262 35351
intro 35352
dne 35353
mp 1340 35348 35354
intro 35355
mp 1370 3262 3262
intro 35357
intro 35358
mp 1372 3262 35359
intro 35360
dne 35361
mp 1370 35356 35362
intro 35363
mp 278 3262 3262
intro 35365
intro 35366
mp 1372 3262 35367
intro 35368
dne 35369
mp 278 35364 35370
intro 35371
mp 1373 3262 3262
intro 35373
intro 35374
mp 1375 3262 35375
intro 35376
dne 35377
mp 1373 35372 35378
intro 35379
mp 262 3262 3262
intro 35381
intro 35382
mp 1375 3262 35383
intro 35384
dne 35385
mp 262 35380 35386
intro 35387
mp 1376 35388 3262
mp 35254 3262 35389
intro 35390
gen 35391
mp 1378 3262 35392
intro 35393
dne 35394
mp 35252 3262 35395
intro 35396
gen 35397
mp 1381 3262 35398
intro 35399
dne 35400
mp 35251 3262 35401
intro 35402
gen 35403
mp 1384 3262 35404
intro 35405
dne 35406
mp 35250 3262 35407
intro 35408
gen 35409
mp 1387 3262 35410
intro 35411
dne 35412
intro 35413
gen 35414
gen 35415
gen 35416
gen 35417
mp 1396 35248 35418
intro 35419
= 127 20046
imp 35421 89
imp 20045 35422
imp 35423 89
imp 35424 89
imp 1628 35425
imp 35426 89
imp 35427 89
all 35428
imp 35429 89
imp 35430 89
all 35431
imp 35432 89
imp 33533 89
= 308 20208
imp 35435 89
imp 33554 35436
imp 35437 89
imp 35438 89
imp 32362 35439
imp 35440 89
imp 35441 89
all 35442
imp 35443 89
imp 35444 89
all 35445
imp 35446 89
= 292 32409
= 285 20313
imp 35449 89
imp 35448 35450
imp 35451 89
imp 35452 89
imp 19637 35453
imp 35454 89
imp 35455 89
all 35456
imp 35457 89
imp 35458 89
all 35459
imp 35460 89
* 1435 142
s 35462
= 7 35463
imp 35464 89
all 35465
imp 35466 89
* 1 35463
+ 35468 5
= 308 35469
imp 35470 89
all 35471
imp 35472 89
imp 35473 89
imp 35467 35474
imp 35475 89
imp 35476 89
all 35477
imp 15298 89
all 35479
imp 35480 89
= 292 495
imp 35482 89
all 35483
imp 35484 89
imp 35485 89
imp 484 35486
imp 35487 89
imp 35488 89
all 35489
imp 35490 89
all 35491
spec 512 127 3262
spec 35492 17 35493
spec 35481 285 35494
= 320 25831
= 292 25833
imp 35497 89
imp 35496 35498
imp 35499 89
imp 35500 89
imp 25572 35501
imp 35502 89
imp 35503 89
all 35504
imp 35505 89
imp 35506 89
all 35507
imp 35508 89
= 7 1221
imp 35510 89
all 35511
imp 35512 89
+ 1226 5
= 142 35514
imp 35515 89
all 35516
imp 35517 89
imp 35518 89
imp 35513 35519
imp 35520 89
imp 35521 89
all 35522
imp 903 89
all 35524
imp 35525 89
imp 14571 89
all 35527
imp 35528 89
all 35529
spec 512 17 3262
spec 35530 5 35531
spec 35526 292 35532
= 318 25933
= 320 25935
imp 35535 89
imp 35534 35536
imp 35537 89
imp 35538 89
imp 25614 35539
imp 35540 89
imp 35541 89
all 35542
imp 35543 89
imp 35544 89
all 35545
imp 35546 89
= 320 34174
= 292 34196
imp 35549 89
imp 35548 35550
imp 35551 89
imp 35552 89
imp 34083 35553
imp 35554 89
imp 35555 89
all 35556
imp 35557 89
spec 35545 5 3262
spec 35556 1 3262
= 318 255
imp 35561 89
all 35562
imp 35563 89
imp 35564 89
imp 253 35565
imp 35566 89
= 919 294
imp 35568 89
all 35569
imp 35570 89
imp 35571 89
imp 291 35572
imp 35573 89
= 919 2120
imp 35575 89
all 35576
imp 35577 89
imp 35578 89
imp 2119 35579
imp 35580 89
imp 35581 2144
imp 35582 89
imp 317 35583
imp 35574 35584
imp 3439 35585
all 35586
all 35587
all 35588
= 981 3447
imp 35590 89
all 35591
imp 35592 89
+ 3452 308
= 318 35594
imp 35595 89
all 35596
imp 35597 89
imp 35598 89
imp 35593 35599
imp 35600 89
= 733 3462
imp 35602 89
all 35603
imp 35604 89
+ 3467 142
= 17 35606
imp 35607 89
all 35608
imp 35609 89
imp 35610 89
imp 35605 35611
imp 35612 89
imp 35613 89
imp 35601 35614
imp 35615 89
imp 35616 89
imp 35589 35617
imp 35618 89
imp 35619 89
imp 278 35620
imp 35621 89
imp 35622 89
imp 35567 35623
imp 35624 89
imp 35625 89
all 35626
imp 35627 89
imp 35628 89
all 35629
imp 35630 89
imp 35631 89
all 35632
imp 35633 89
spec 19635 308 3262
* 51 292
s 35636
= 247 35637
imp 35638 89
all 35639
imp 35640 89
* 1 35637
+ 35642 51
= 320 35643
imp 35644 89
all 35645
imp 35646 89
imp 35647 89
imp 35641 35648
imp 35649 89
* 279 914
s 35651
= 184 35652
imp 35653 89
all 35654
imp 35655 89
* 1 35652
+ 35657 17
= 921 35658
imp 35659 89
all 35660
imp 35661 89
imp 35662 89
imp 35656 35663
imp 35664 89
* 325 914
s 35666
= 3283 35667
imp 35668 89
all 35669
imp 35670 89
* 1 35667
+ 35672 3281
= 921 35673
imp 35674 89
all 35675
imp 35676 89
imp 35677 89
imp 35671 35678
imp 35679 89
imp 35680 3312
imp 35681 89
imp 317 35682
imp 35665 35683
imp 3278 35684
all 35685
all 35686
all 35687
* 3321 292
s 35689
= 733 35690
imp 35691 89
all 35692
imp 35693 89
* 1 35690
+ 35695 142
= 320 35696
imp 35697 89
all 35698
imp 35699 89
imp 35700 89
imp 35694 35701
imp 35702 89
imp 35703 7813
imp 35704 89
imp 35705 89
imp 35688 35706
imp 35707 89
imp 35708 89
imp 278 35709
imp 35710 89
imp 35711 89
imp 35650 35712
imp 35713 89
imp 35714 89
all 35715
imp 35716 89
imp 35717 89
all 35718
imp 35719 89
spec 35632 142 3262
s 11691
= 247 35722
imp 35723 89
all 35724
imp 35725 89
* 1 35722
+ 35727 51
= 292 35728
imp 35729 89
all 35730
imp 35731 89
imp 35732 89
imp 35726 35733
imp 35734 89
= 308 271
imp 35736 89
all 35737
imp 35738 89
imp 35739 89
imp 269 35740
imp 35741 89
* 279 318
s 35743
= 184 35744
imp 35745 89
all 35746
imp 35747 89
* 1 35744
+ 35749 17
= 914 35750
imp 35751 89
all 35752
imp 35753 89
imp 35754 89
imp 35748 35755
imp 35756 89
* 325 318
s 35758
= 1509 35759
imp 35760 89
all 35761
imp 35762 89
* 1 35759
+ 35764 1507
= 914 35765
imp 35766 89
all 35767
imp 35768 89
imp 35769 89
imp 35763 35770
imp 35771 89
= 320 1530
imp 35773 89
all 35774
imp 35775 89
imp 35776 89
imp 1529 35777
imp 35778 89
imp 35779 89
imp 35772 35780
imp 35781 89
imp 15917 35782
imp 35757 35783
imp 1570 35784
all 35785
all 35786
all 35787
* 1021 285
s 35789
= 280 35790
imp 35791 89
all 35792
imp 35793 89
* 1 35790
+ 35795 127
= 292 35796
imp 35797 89
all 35798
imp 35799 89
imp 35800 89
imp 35794 35801
imp 35802 89
= 184 1591
imp 35804 89
all 35805
imp 35806 89
+ 1596 17
= 308 35808
imp 35809 89
all 35810
imp 35811 89
imp 35812 89
imp 35807 35813
imp 35814 89
imp 35815 89
imp 35803 35816
imp 35817 89
imp 35818 89
imp 35788 35819
imp 35820 89
imp 35821 89
imp 35742 35822
imp 35823 89
imp 35824 89
imp 35735 35825
imp 35826 89
imp 35827 89
all 35828
imp 35829 89
spec 35718 127 3262
= 247 35269
imp 35832 89
all 35833
imp 35834 89
+ 35274 51
= 285 35836
imp 35837 89
all 35838
imp 35839 89
imp 35840 89
imp 35835 35841
imp 35842 89
= 263 249
imp 35844 89
all 35845
imp 35846 89
+ 254 0
= 142 35848
imp 35849 89
all 35850
imp 35851 89
imp 35852 89
imp 35847 35853
imp 35854 89
* 279 320
s 35856
= 184 35857
imp 35858 89
all 35859
imp 35860 89
* 1 35857
+ 35862 17
= 318 35863
imp 35864 89
all 35865
imp 35866 89
imp 35867 89
imp 35861 35868
imp 35869 89
* 325 320
s 35871
= 1181 35872
imp 35873 89
all 35874
imp 35875 89
* 1 35872
+ 35877 1179
= 318 35878
imp 35879 89
all 35880
imp 35881 89
imp 35882 89
imp 35876 35883
imp 35884 89
= 1197 327
imp 35886 89
all 35887
imp 35888 89
+ 332 1195
= 292 35890
imp 35891 89
all 35892
imp 35893 89
imp 35894 89
imp 35889 35895
imp 35896 89
imp 35897 89
imp 35885 35898
imp 35899 89
imp 15553 35900
imp 35870 35901
imp 1174 35902
all 35903
all 35904
all 35905
* 1219 308
s 35907
= 184 35908
imp 35909 89
all 35910
imp 35911 89
* 1 35908
+ 35913 17
= 285 35914
imp 35915 89
all 35916
imp 35917 89
imp 35918 89
imp 35912 35919
imp 35920 89
imp 35921 35522
imp 35922 89
imp 35923 89
imp 35906 35924
imp 35925 89
imp 35926 89
imp 35855 35927
imp 35928 89
imp 35929 89
imp 35843 35930
imp 35931 89
spec 35828 17 3262
mp 35843 3262 3262
mp 35855 3262 3262
= 733 3587
imp 35936 89
all 35937
imp 35938 89
* 732 318
s 35940
= 280 35941
imp 35942 89
all 35943
imp 35944 89
* 1 35941
+ 35946 127
= 914 35947
imp 35948 89
all 35949
imp 35950 89
imp 35951 89
imp 35945 35952
imp 35953 89
* 732 292
s 35955
= 7 35956
imp 35957 89
all 35958
imp 35959 89
* 1 35956
+ 35961 5
= 320 35962
imp 35963 89
all 35964
imp 35965 89
imp 35966 89
imp 35960 35967
imp 35968 89
+ 11975 1506
s 35970
+ 35971 1
* 2602 318
s 35973
= 35972 35974
imp 35975 89
all 35976
imp 35977 89
* 1 35974
+ 35979 35970
= 914 35980
imp 35981 89
all 35982
imp 35983 89
imp 35984 89
imp 35978 35985
imp 35986 89
+ 127 1522
s 35988
+ 35989 1
* 2602 292
s 35991
= 35990 35992
imp 35993 89
all 35994
imp 35995 89
* 1 35992
+ 35997 35988
= 320 35998
imp 35999 89
all 36000
imp 36001 89
imp 36002 89
imp 35996 36003
imp 36004 89
imp 36005 89
imp 35987 36006
imp 36007 89
imp 35969 36008
imp 35954 36009
imp 35939 36010
= 981 3764
imp 36012 89
all 36013
imp 36014 89
* 734 914
s 36016
= 184 36017
imp 36018 89
all 36019
imp 36020 89
* 1 36017
+ 36022 17
= 921 36023
imp 36024 89
all 36025
imp 36026 89
imp 36027 89
imp 36021 36028
imp 36029 89
* 734 320
s 36031
= 7 36032
imp 36033 89
all 36034
imp 36035 89
* 1 36032
+ 36037 5
= 318 36038
imp 36039 89
all 36040
imp 36041 89
imp 36042 89
imp 36036 36043
imp 36044 89
* 2869 914
s 36046
= 3283 36047
imp 36048 89
all 36049
imp 36050 89
* 1 36047
+ 36052 3281
= 921 36053
imp 36054 89
all 36055
imp 36056 89
imp 36057 89
imp 36051 36058
imp 36059 89
* 2869 320
s 36061
= 3299 36062
imp 36063 89
all 36064
imp 36065 89
* 1 36062
+ 36067 3297
= 318 36068
imp 36069 89
all 36070
imp 36071 89
imp 36072 89
imp 36066 36073
imp 36074 89
imp 36075 89
imp 36060 36076
imp 36077 89
imp 36045 36078
imp 36030 36079
imp 36015 36080
all 36081
* 279 921
s 36083
= 184 36084
imp 36085 89
all 36086
imp 36087 89
* 1 36084
+ 36089 17
= 919 36090
imp 36091 89
all 36092
imp 36093 89
imp 36094 89
imp 36088 36095
imp 36096 89
= 7 35744
imp 36098 89
all 36099
imp 36100 89
+ 35749 5
= 914 36102
imp 36103 89
all 36104
imp 36105 89
imp 36106 89
imp 36101 36107
imp 36108 89
* 325 921
s 36110
= 2115 36111
imp 36112 89
all 36113
imp 36114 89
* 1 36111
+ 36116 2113
= 919 36117
imp 36118 89
all 36119
imp 36120 89
imp 36121 89
imp 36115 36122
imp 36123 89
= 2131 35759
imp 36125 89
all 36126
imp 36127 89
+ 35764 2129
= 914 36129
imp 36130 89
all 36131
imp 36132 89
imp 36133 89
imp 36128 36134
imp 36135 89
imp 36136 89
imp 36124 36137
imp 36138 89
imp 36109 36139
imp 36097 36140
imp 32426 36141
all 36142
all 36143
spec 36144 17 3262
spec 36082 5 36145
spec 36011 1 36146
= 5043 3445
imp 36148 89
all 36149
imp 36150 89
= 733 1177
imp 36152 89
all 36153
imp 36154 89
= 10426 5
imp 36156 89
all 36157
imp 36158 89
imp 36159 14713
imp 36155 36160
imp 123 30332
imp 16879 36162
all 36163
spec 140 183 3262
spec 36164 921 36165
spec 36161 3321 36166
mp 1174 36167 3262
spec 117 921 3262
mp 36151 36168 36169
mp 20064 36147 36170
mp 35870 36171 3262
mp 15553 36172 3262
intro 36173
intro 36174
intro 36175
gen 36176
gen 36177
gen 36178
mp 35906 3262 36179
mp 35921 3262 3262
mp 35521 36181 3262
intro 36182
mp 35923 36180 36183
intro 36184
mp 35926 35935 36185
intro 36186
mp 35929 35934 36187
intro 36188
mp 35932 35933 36189
intro 36190
mp 35830 35831 36191
intro 36192
mp 35720 35721 36193
intro 36194
mp 35634 35635 36195
intro 36196
mp 19637 3262 36197
* 15800 308
s 36199
= 1303 36200
imp 36201 89
all 36202
imp 36203 89
* 1 36200
+ 36205 1301
= 285 36206
imp 36207 89
all 36208
imp 36209 89
imp 36210 89
imp 36204 36211
imp 36212 89
= 1436 36200
imp 36214 89
all 36215
imp 36216 89
+ 36205 320
= 285 36218
imp 36219 89
all 36220
imp 36221 89
imp 36222 89
imp 36217 36223
imp 36224 89
* 25854 285
s 36226
= 3064 36227
imp 36228 89
all 36229
imp 36230 89
* 1 36227
+ 36232 318
= 292 36233
imp 36234 89
all 36235
imp 36236 89
imp 36237 89
imp 36231 36238
imp 36239 89
= 7 36227
imp 36241 89
all 36242
imp 36243 89
+ 36232 5
= 292 36245
imp 36246 89
all 36247
imp 36248 89
imp 36249 89
imp 36244 36250
imp 36251 89
imp 36252 34022
imp 36240 36253
* 25958 292
s 36255
= 184 36256
imp 36257 89
all 36258
imp 36259 89
* 1 36256
+ 36261 17
= 320 36262
imp 36263 89
all 36264
imp 36265 89
imp 36266 89
imp 36260 36267
imp 36268 89
= 7 36256
imp 36270 89
all 36271
imp 36272 89
+ 36261 5
= 320 36274
imp 36275 89
all 36276
imp 36277 89
imp 36278 89
imp 36273 36279
imp 36280 89
imp 36281 119
imp 36269 36282
all 36283
= 7 35857
imp 36285 89
all 36286
imp 36287 89
+ 35862 5
= 318 36289
imp 36290 89
all 36291
imp 36292 89
imp 36293 89
imp 36288 36294
imp 36295 89
imp 36296 119
imp 35870 36297
all 36298
all 36299
= 914 635
imp 36301 89
all 36302
imp 36303 89
imp 36304 89
imp 634 36305
imp 36306 89
= 914 310
imp 36308 89
all 36309
imp 36310 89
imp 36311 89
imp 307 36312
imp 36313 89
imp 36314 119
imp 36307 36315
all 36316
all 36317
all 36318
spec 789 308 3262
spec 36319 142 36320
spec 36300 1435 36321
spec 36284 292 36322
spec 36254 32409 36323
mp 36225 36324 3262
= 1319 20070
imp 36326 89
all 36327
imp 36328 89
+ 20075 1317
= 142 36330
imp 36331 89
all 36332
imp 36333 89
imp 36334 89
imp 36329 36335
imp 36336 89
imp 36337 89
imp 36213 36338
= 3444 1021
imp 36340 89
all 36341
imp 36342 89
* 1021 142
s 36344
= 7 36345
imp 36346 89
all 36347
imp 36348 89
* 1 36345
+ 36350 5
= 308 36351
imp 36352 89
all 36353
imp 36354 89
imp 36355 89
imp 36349 36356
imp 36357 89
+ 8241 922
s 36359
+ 36360 1
= 36361 36227
imp 36362 89
all 36363
imp 36364 89
+ 36232 36359
= 292 36366
imp 36367 89
all 36368
imp 36369 89
imp 36370 89
imp 36365 36371
imp 36372 89
+ 127 938
s 36374
+ 36375 1
* 25854 142
s 36377
= 36376 36378
imp 36379 89
all 36380
imp 36381 89
* 1 36378
+ 36383 36374
= 308 36384
imp 36385 89
all 36386
imp 36387 89
imp 36388 89
imp 36382 36389
imp 36390 89
imp 36391 89
imp 36373 36392
imp 36393 89
imp 36358 36394
imp 35803 36395
imp 36343 36396
= 3586 3321
imp 36398 89
all 36399
imp 36400 89
= 184 35690
imp 36402 89
all 36403
imp 36404 89
+ 35695 17
= 320 36406
imp 36407 89
all 36408
imp 36409 89
imp 36410 89
imp 36405 36411
imp 36412 89
* 3321 308
s 36414
= 7 36415
imp 36416 89
all 36417
imp 36418 89
* 1 36415
+ 36420 5
= 285 36421
imp 36422 89
all 36423
imp 36424 89
imp 36425 89
imp 36419 36426
imp 36427 89
= 19969 36256
imp 36429 89
all 36430
imp 36431 89
+ 36261 19967
= 320 36433
imp 36434 89
all 36435
imp 36436 89
imp 36437 89
imp 36432 36438
imp 36439 89
* 25958 308
s 36441
= 19984 36442
imp 36443 89
all 36444
imp 36445 89
* 1 36442
+ 36447 19982
= 285 36448
imp 36449 89
all 36450
imp 36451 89
imp 36452 89
imp 36446 36453
imp 36454 89
imp 36455 89
imp 36440 36456
imp 36457 89
imp 36428 36458
imp 36413 36459
imp 36401 36460
all 36461
imp 20064 35902
all 36463
all 36464
spec 36465 320 3262
spec 36462 5 36466
spec 36397 1 36467
spec 107 1435 3262
mp 15950 36468 36469
mp 35921 36470 3262
mp 35521 36471 3262
mp 36213 3262 3262
intro 36473
intro 36474
mp 36339 36472 36475
intro 36476
dne 36477
mp 36213 36325 36478
mp 35448 3262 36479
= 1449 20070
imp 36481 89
all 36482
imp 36483 89
+ 20075 292
= 142 36485
imp 36486 89
all 36487
imp 36488 89
imp 36489 89
imp 36484 36490
imp 36491 89
= 1436 36378
imp 36493 89
all 36494
imp 36495 89
+ 36383 320
= 308 36497
imp 36498 89
all 36499
imp 36500 89
imp 36501 89
imp 36496 36502
imp 36503 89
= 7 36378
imp 36505 89
all 36506
imp 36507 89
+ 36383 5
= 308 36509
imp 36510 89
all 36511
imp 36512 89
imp 36513 89
imp 36508 36514
imp 36515 89
imp 36516 15868
imp 36504 36517
= 184 36442
imp 36519 89
all 36520
imp 36521 89
+ 36447 17
= 285 36523
imp 36524 89
all 36525
imp 36526 89
imp 36527 89
imp 36522 36528
imp 36529 89
= 7 36442
imp 36531 89
all 36532
imp 36533 89
+ 36447 5
= 285 36535
imp 36536 89
all 36537
imp 36538 89
imp 36539 89
imp 36534 36540
imp 36541 89
imp 36542 119
imp 36530 36543
all 36544
spec 15903 1435 15924
spec 36545 285 36546
spec 36518 20313 36547
mp 36492 36548 3262
mp 36337 3262 3262
intro 36550
intro 36551
mp 36339 36472 36552
intro 36553
dne 36554
mp 36337 36549 36555
mp 35449 36480 36556
intro 36557
mp 35452 36198 36558
intro 36559
mp 35455 35560 36560
intro 36561
mp 35558 35559 36562
intro 36563
mp 35547 3262 36564
intro 36565
gen 36566
mp 35523 35533 36567
intro 36568
dne 36569
mp 35509 3262 36570
intro 36571
gen 36572
mp 35478 35495 36573
intro 36574
dne 36575
intro 36576
mp 1146 3262 3262
intro 36578
intro 36579
mp 1148 3262 36580
intro 36581
dne 36582
mp 1146 36577 36583
intro 36584
mp 1134 3262 3262
intro 36586
intro 36587
mp 1148 3262 36588
intro 36589
dne 36590
mp 1134 36585 36591
intro 36592
mp 1149 3262 3262
intro 36594
intro 36595
mp 1151 3262 36596
intro 36597
dne 36598
mp 1149 36593 36599
intro 36600
mp 1029 3262 3262
intro 36602
intro 36603
mp 1151 3262 36604
intro 36605
dne 36606
mp 1029 36601 36607
intro 36608
mp 1152 3262 3262
intro 36610
intro 36611
mp 1154 3262 36612
intro 36613
dne 36614
mp 1152 36609 36615
intro 36616
mp 1154 3262 35367
intro 36618
dne 36619
mp 278 36617 36620
intro 36621
mp 1155 3262 3262
intro 36623
intro 36624
mp 1157 3262 36625
intro 36626
dne 36627
mp 1155 36622 36628
intro 36629
mp 1157 3262 35383
intro 36631
dne 36632
mp 262 36630 36633
intro 36634
mp 1158 36635 3262
mp 35461 3262 36636
intro 36637
gen 36638
mp 1160 3262 36639
intro 36640
dne 36641
mp 35447 3262 36642
intro 36643
gen 36644
mp 1163 3262 36645
intro 36646
dne 36647
mp 35434 3262 36648
intro 36649
gen 36650
mp 1166 3262 36651
intro 36652
dne 36653
mp 35433 3262 36654
intro 36655
gen 36656
mp 1169 3262 36657
intro 36658
dne 36659
intro 36660
gen 36661
gen 36662
gen 36663
gen 36664
gen 36665
mp 1298 35420 36666
intro 36667
spec 514 1 3262
mp 407 36669 3262
imp 29619 89
all 36671
imp 36672 89
imp 29632 89
all 36674
imp 36675 89
subst 1696 5 208 3262 14466
= 7 183
imp 36678 89
all 36679
imp 36680 89
+ 30176 5
= 36682 142
imp 36683 89
all 36684
imp 36685 89
imp 36686 89
imp 36681 36687
imp 36688 89
imp 36689 89
all 36690
spec 477 1 3262
spec 476 17 36692
+ 11559 1
= 36694 308
imp 36695 89
imp 29277 36696
imp 36697 89
imp 36698 89
all 36699
imp 36700 89
imp 36701 89
all 36702
imp 36703 89
= 7 734
imp 36705 89
all 36706
imp 36707 89
+ 739 1
= 36709 285
imp 36710 89
imp 36708 36711
imp 36712 89
imp 36713 89
all 36714
imp 36715 89
imp 36716 89
all 36717
imp 36718 89
spec 36717 1 3262
imp 757 36684
imp 36721 89
spec 36699 5 3262
mp 757 3262 3262
mp 36683 36724 3262
intro 36725
mp 36722 36723 36726
intro 36727
mp 36701 36720 36728
intro 36729
mp 36719 3262 36730
intro 36731
gen 36732
mp 36685 3262 36733
intro 36734
dne 36735
intro 36736
mp 36686 3262 3262
intro 36738
intro 36739
mp 36688 3262 36740
intro 36741
dne 36742
mp 36686 36737 36743
intro 36744
mp 36681 3262 3262
intro 36746
intro 36747
mp 36688 3262 36748
intro 36749
dne 36750
mp 36681 36745 36751
intro 36752
mp 36689 36753 3262
mp 36704 3262 36754
intro 36755
gen 36756
mp 36691 36693 36757
intro 36758
dne 36759
subst 36676 208 5 36677 36760
mp 36673 3262 36761
intro 36762
gen 36763
mp 211 36670 36764
intro 36765
dne 36766
intro 36767
gen 36768
gen 36769
mp 1122 36668 36770
intro 36771
imp 1170 89
all 36773
imp 36774 89
imp 36775 89
all 36776
imp 36777 89
imp 1105 36778
all 36779
imp 1388 89
all 36781
imp 36782 89
imp 36783 89
all 36784
imp 36785 89
ind 1105
s 20474
+ 36788 1
= 36789 327
imp 36790 89
all 36791
imp 36792 89
+ 332 20474
= 292 36794
imp 36795 89
all 36796
imp 36797 89
imp 36798 89
imp 36793 36799
imp 36800 89
s 20479
+ 36802 1
= 36803 346
imp 36804 89
all 36805
imp 36806 89
+ 351 20479
= 308 36808
imp 36809 89
all 36810
imp 36811 89
imp 36812 89
imp 36807 36813
imp 36814 89
imp 36815 89
imp 36801 36816
imp 36817 89
imp 317 36818
imp 301 36819
imp 284 36820
all 36821
all 36822
all 36823
imp 262 1365
imp 36825 89
imp 36826 89
imp 36824 36827
imp 36828 89
imp 36829 89
imp 278 36830
imp 36831 89
imp 36832 89
imp 262 36833
imp 36834 89
imp 36835 89
all 36836
imp 36837 89
imp 36838 89
all 36839
imp 36840 89
imp 36841 89
all 36842
imp 36843 89
imp 36844 89
all 36845
imp 36846 89
imp 36847 89
all 36848
imp 36849 89
spec 36784 51 3262
spec 36848 0 3262
+ 15780 321
s 36853
+ 36854 1
= 36855 327
imp 36856 89
all 36857
imp 36858 89
+ 332 36853
= 292 36860
imp 36861 89
all 36862
imp 36863 89
imp 36864 89
imp 36859 36865
imp 36866 89
imp 36867 36816
imp 36868 89
imp 317 36869
imp 301 36870
imp 284 36871
all 36872
all 36873
all 36874
imp 36875 372
imp 36876 89
imp 36877 89
imp 278 36878
imp 36879 89
imp 36880 89
imp 262 36881
imp 36882 89
imp 36883 89
all 36884
imp 36885 89
imp 36886 89
all 36887
imp 36888 89
imp 36889 89
all 36890
imp 36891 89
imp 36892 89
all 36893
imp 36894 89
spec 393 5 3262
spec 36895 1 36896
mp 392 36852 36897
intro 36898
mp 36850 36851 36899
intro 36900
mp 36786 36787 36901
= 964 20007
imp 36903 89
all 36904
imp 36905 89
+ 20012 285
= 142 36907
imp 36908 89
all 36909
imp 36910 89
imp 36911 89
imp 36906 36912
imp 36913 89
imp 36914 7088
imp 36915 89
imp 36916 89
imp 20005 36917
imp 36918 89
imp 36919 89
imp 278 36920
imp 36921 89
imp 36922 89
imp 262 36923
imp 36924 89
imp 36925 89
all 36926
imp 36927 89
imp 36928 89
all 36929
imp 36930 89
imp 36931 89
all 36932
imp 36933 89
imp 36934 89
all 36935
imp 36936 89
imp 36937 89
all 36938
imp 36939 89
imp 36940 89
all 36941
imp 36942 89
imp 20122 89
all 36944
imp 36945 89
imp 36946 89
all 36947
imp 36948 89
* 292 914
+ 36950 26211
s 36951
+ 36952 1
= 36953 20007
imp 36954 89
all 36955
imp 36956 89
+ 20012 36951
= 142 36958
imp 36959 89
all 36960
imp 36961 89
imp 36962 89
imp 36957 36963
imp 36964 89
imp 36965 7088
imp 36966 89
imp 36967 89
imp 20005 36968
imp 36969 89
imp 36970 89
imp 278 36971
imp 36972 89
imp 36973 89
imp 262 36974
imp 36975 89
imp 36976 89
all 36977
imp 36978 89
imp 36979 89
all 36980
imp 36981 89
imp 36982 89
all 36983
imp 36984 89
imp 36985 89
all 36986
imp 36987 89
imp 36988 89
all 36989
imp 36990 89
spec 36947 34333 3262
spec 36989 34790 3262
+ 36950 26963
s 36994
+ 36995 1
= 36996 20007
imp 36997 89
all 36998
imp 36999 89
+ 20012 36994
= 142 37001
imp 37002 89
all 37003
imp 37004 89
imp 37005 89
imp 37000 37006
imp 37007 89
+ 292 11642
s 37009
+ 37010 1
= 37011 7074
imp 37012 89
all 37013
imp 37014 89
+ 7079 37009
= 17 37016
imp 37017 89
all 37018
imp 37019 89
imp 37020 89
imp 37015 37021
imp 37022 89
imp 37023 89
imp 37008 37024
imp 37025 89
imp 37026 89
imp 20005 37027
imp 37028 89
imp 37029 89
imp 278 37030
imp 37031 89
imp 37032 89
imp 262 37033
imp 37034 89
imp 37035 89
all 37036
imp 37037 89
imp 37038 89
all 37039
imp 37040 89
imp 37041 89
all 37042
imp 37043 89
imp 37044 89
all 37045
imp 37046 89
imp 20661 37047
+ 11645 11689
s 37049
+ 37050 1
= 37051 20070
imp 37052 89
all 37053
imp 37054 89
+ 20075 37049
= 142 37056
imp 37057 89
all 37058
imp 37059 89
imp 37060 89
imp 37055 37061
imp 37062 89
+ 285 11638
s 37064
+ 37065 1
= 37066 20085
imp 37067 89
all 37068
imp 37069 89
+ 20090 37064
= 17 37071
imp 37072 89
all 37073
imp 37074 89
imp 37075 89
imp 37070 37076
imp 37077 89
imp 37078 89
imp 37063 37079
imp 37080 89
imp 37081 89
imp 20068 37082
imp 37083 89
imp 37084 89
imp 278 37085
imp 37086 89
imp 37087 89
imp 262 37088
imp 37089 89
imp 37090 89
all 37091
imp 37092 89
imp 37093 89
all 37094
imp 37095 89
imp 37096 89
all 37097
imp 37098 89
imp 37099 89
all 37100
imp 37101 89
imp 1273 37102
all 37103
+ 11632 17816
s 37105
+ 37106 1
= 37107 1037
imp 37108 89
all 37109
imp 37110 89
+ 1042 37105
= 142 37112
imp 37113 89
all 37114
imp 37115 89
imp 37116 89
imp 37111 37117
imp 37118 89
+ 285 8513
s 37120
+ 37121 1
= 37122 1056
imp 37123 89
all 37124
imp 37125 89
+ 1061 37120
= 17 37127
imp 37128 89
all 37129
imp 37130 89
imp 37131 89
imp 37126 37132
imp 37133 89
imp 37134 89
imp 37119 37135
imp 37136 89
imp 37137 89
imp 20164 37138
imp 37139 89
imp 37140 89
imp 278 37141
imp 37142 89
imp 37143 89
imp 262 37144
imp 37145 89
imp 37146 89
all 37147
imp 37148 89
imp 37149 89
all 37150
imp 37151 89
imp 37152 89
all 37153
imp 37154 89
imp 37155 89
all 37156
imp 37157 89
imp 20688 37158
all 37159
all 37160
+ 8658 1031
s 37162
+ 37163 1
= 37164 1037
imp 37165 89
all 37166
imp 37167 89
+ 1042 37162
= 142 37169
imp 37170 89
all 37171
imp 37172 89
imp 37173 89
imp 37168 37174
imp 37175 89
+ 285 8231
s 37177
+ 37178 1
= 37179 1056
imp 37180 89
all 37181
imp 37182 89
+ 1061 37177
= 17 37184
imp 37185 89
all 37186
imp 37187 89
imp 37188 89
imp 37183 37189
imp 37190 89
imp 37191 89
imp 37176 37192
imp 37193 89
imp 37194 89
imp 20247 37195
imp 37196 89
imp 37197 89
imp 278 37198
imp 37199 89
imp 37200 89
imp 262 37201
imp 37202 89
imp 37203 89
all 37204
imp 37205 89
imp 37206 89
all 37207
imp 37208 89
imp 37209 89
all 37210
imp 37211 89
imp 37212 89
all 37213
imp 37214 89
imp 20721 37215
all 37216
all 37217
all 37218
spec 1098 142 3262
spec 37219 127 37220
spec 37161 17 37221
spec 37104 5 37222
spec 37048 1 37223
mp 1020 37224 3262
mp 1093 36993 37225
intro 37226
mp 36991 36992 37227
intro 37228
mp 36949 3262 37229
intro 37230
gen 37231
mp 1101 3262 37232
intro 37233
dne 37234
mp 36943 3262 37235
intro 37236
gen 37237
mp 1104 3262 37238
intro 37239
dne 37240
intro 37241
gen 37242
mp 36780 36902 37243
gen 37244
gen 37245
mp 1108 36772 37246
intro 37247
* 285 914
+ 292 37249
s 37250
+ 37251 1
= 37252 7074
imp 37253 89
all 37254
imp 37255 89
+ 7079 37250
= 17 37257
imp 37258 89
all 37259
imp 37260 89
imp 37261 89
imp 37256 37262
imp 37263 89
imp 37264 89
imp 36965 37265
imp 37266 89
imp 37267 89
imp 20005 37268
imp 37269 89
imp 37270 89
imp 278 37271
imp 37272 89
imp 37273 89
imp 262 37274
imp 37275 89
imp 37276 89
all 37277
imp 37278 89
imp 37279 89
all 37280
imp 37281 89
imp 37282 89
all 37283
imp 37284 89
imp 37285 89
all 37286
imp 37287 89
* 320 921
+ 37289 2276
s 37290
+ 37291 1
= 37292 20070
imp 37293 89
all 37294
imp 37295 89
+ 20075 37290
= 142 37297
imp 37298 89
all 37299
imp 37300 89
imp 37301 89
imp 37296 37302
imp 37303 89
* 292 921
+ 320 37305
s 37306
+ 37307 1
= 37308 20085
imp 37309 89
all 37310
imp 37311 89
+ 20090 37306
= 17 37313
imp 37314 89
all 37315
imp 37316 89
imp 37317 89
imp 37312 37318
imp 37319 89
imp 37320 89
imp 37304 37321
imp 37322 89
imp 37323 89
imp 20068 37324
imp 37325 89
imp 37326 89
imp 278 37327
imp 37328 89
imp 37329 89
imp 262 37330
imp 37331 89
imp 37332 89
all 37333
imp 37334 89
imp 37335 89
all 37336
imp 37337 89
imp 37338 89
all 37339
imp 37340 89
imp 37341 89
all 37342
imp 37343 89
+ 27448 26959
s 37345
+ 37346 1
= 37347 25856
imp 37348 89
all 37349
imp 37350 89
+ 25861 37345
= 142 37352
imp 37353 89
all 37354
imp 37355 89
imp 37356 89
imp 37351 37357
imp 37358 89
* 320 919
+ 318 37360
s 37361
+ 37362 1
= 37363 25871
imp 37364 89
all 37365
imp 37366 89
+ 25876 37361
= 17 37368
imp 37369 89
all 37370
imp 37371 89
imp 37372 89
imp 37367 37373
imp 37374 89
imp 37375 89
imp 37359 37376
imp 37377 89
imp 37378 89
imp 32257 37379
imp 37380 89
imp 37381 89
imp 278 37382
imp 37383 89
imp 37384 89
imp 262 37385
imp 37386 89
imp 37387 89
all 37388
imp 37389 89
imp 37390 89
all 37391
imp 37392 89
imp 37393 89
all 37394
imp 37395 89
imp 37396 89
all 37397
imp 37398 89
+ 9856 23452
s 37400
+ 37401 1
= 37402 25960
imp 37403 89
all 37404
imp 37405 89
+ 25965 37400
= 142 37407
imp 37408 89
all 37409
imp 37410 89
imp 37411 89
imp 37406 37412
imp 37413 89
+ 914 28117
s 37415
+ 37416 1
= 37417 25975
imp 37418 89
all 37419
imp 37420 89
+ 25980 37415
= 17 37422
imp 37423 89
all 37424
imp 37425 89
imp 37426 89
imp 37421 37427
imp 37428 89
imp 37429 89
imp 37414 37430
imp 37431 89
imp 37432 89
imp 32373 37433
imp 37434 89
imp 37435 89
imp 278 37436
imp 37437 89
imp 37438 89
imp 262 37439
imp 37440 89
imp 37441 89
all 37442
imp 37443 89
imp 37444 89
all 37445
imp 37446 89
imp 37447 89
all 37448
imp 37449 89
imp 37450 89
all 37451
imp 37452 89
= 37292 20085
imp 37454 89
all 37455
imp 37456 89
+ 20090 37290
= 17 37458
imp 37459 89
all 37460
imp 37461 89
imp 37462 89
imp 37457 37463
imp 37464 89
imp 15593 857
all 37466
all 37467
imp 37468 89
imp 37465 37469
imp 37470 89
imp 37471 89
all 37472
imp 37473 89
imp 37474 89
all 37475
= 280 25871
imp 37477 89
all 37478
imp 37479 89
+ 25876 127
= 17 37481
imp 37482 89
all 37483
imp 37484 89
imp 37485 89
imp 37480 37486
imp 37487 89
imp 888 502
imp 15607 37489
all 37490
all 37491
imp 37492 89
imp 37488 37493
imp 37494 89
imp 37495 89
all 37496
imp 37497 89
imp 37498 89
all 37499
imp 37500 89
+ 28749 5091
imp 15622 502
imp 841 37503
all 37504
all 37505
imp 37506 89
imp 837 37507
imp 37508 89
imp 37509 89
all 37510
imp 37511 89
imp 37512 89
all 37513
imp 37514 89
all 37515
= 921 849
imp 37517 89
all 37518
imp 37519 89
imp 37520 89
imp 847 37521
imp 37522 89
imp 37523 502
imp 841 37524
all 37525
all 37526
imp 37527 89
imp 837 37528
imp 37529 89
imp 37530 89
all 37531
imp 37532 89
imp 37533 89
all 37534
imp 37535 89
all 37536
all 37537
spec 872 127 3262
spec 37538 17 37539
spec 37516 963 37540
spec 37501 37502 37541
+ 9954 2267
s 37543
+ 37544 1
= 37545 32433
imp 37546 89
all 37547
imp 37548 89
+ 32438 37543
= 142 37550
imp 37551 89
all 37552
imp 37553 89
imp 37554 89
imp 37549 37555
imp 37556 89
+ 921 28133
s 37558
+ 37559 1
= 37560 32448
imp 37561 89
all 37562
imp 37563 89
+ 32453 37558
= 17 37565
imp 37566 89
all 37567
imp 37568 89
imp 37569 89
imp 37564 37570
imp 37571 89
imp 37572 89
imp 37557 37573
imp 37574 89
imp 37575 89
imp 32430 37576
imp 37577 89
imp 37578 89
imp 278 37579
imp 37580 89
imp 37581 89
imp 262 37582
imp 37583 89
imp 37584 89
all 37585
imp 37586 89
imp 37587 89
all 37588
imp 37589 89
imp 37590 89
all 37591
imp 37592 89
imp 37593 89
all 37594
imp 37595 89
+ 27514 9858
s 37597
+ 37598 1
= 37599 33872
imp 37600 89
all 37601
imp 37602 89
+ 33877 37597
= 142 37604
imp 37605 89
all 37606
imp 37607 89
imp 37608 89
imp 37603 37609
imp 37610 89
* 921 1504
+ 919 37612
s 37613
+ 37614 1
= 37615 7962
imp 37616 89
all 37617
imp 37618 89
+ 7967 37613
= 17 37620
imp 37621 89
all 37622
imp 37623 89
imp 37624 89
imp 37619 37625
imp 37626 89
imp 37627 89
imp 37611 37628
imp 37629 89
imp 37630 89
imp 33870 37631
imp 37632 89
imp 37633 89
imp 278 37634
imp 37635 89
imp 37636 89
imp 262 37637
imp 37638 89
imp 37639 89
all 37640
imp 37641 89
imp 37642 89
all 37643
imp 37644 89
imp 37645 89
all 37646
imp 37647 89
imp 37648 89
all 37649
imp 37650 89
= 184 3587
imp 37652 89
all 37653
imp 37654 89
imp 37655 857
all 37656
all 37657
imp 37658 89
imp 37429 37659
imp 37660 89
imp 37661 89
all 37662
imp 37663 89
imp 37664 89
all 37665
= 280 32448
imp 37667 89
all 37668
imp 37669 89
+ 32453 127
= 17 37671
imp 37672 89
all 37673
imp 37674 89
imp 37675 89
imp 37670 37676
imp 37677 89
= 184 3764
imp 37679 89
all 37680
imp 37681 89
imp 37682 37489
all 37683
all 37684
imp 37685 89
imp 37678 37686
imp 37687 89
imp 37688 89
all 37689
imp 37690 89
imp 37691 89
all 37692
imp 37693 89
spec 37516 1435 37540
spec 37694 37250 37695
= 280 8106
imp 37697 89
all 37698
imp 37699 89
imp 37700 3759
all 37701
all 37702
all 37703
* 1177 2111
+ 37705 7611
s 37706
+ 37707 1
* 8044 127
s 37709
= 37708 37710
imp 37711 89
all 37712
imp 37713 89
* 1 37710
+ 37715 37706
= 142 37716
imp 37717 89
all 37718
imp 37719 89
imp 37720 89
imp 37714 37721
imp 37722 89
* 919 2111
+ 1177 37724
s 37725
+ 37726 1
= 37727 8046
imp 37728 89
all 37729
imp 37730 89
+ 8051 37725
= 17 37732
imp 37733 89
all 37734
imp 37735 89
imp 37736 89
imp 37731 37737
imp 37738 89
imp 37739 89
imp 37723 37740
imp 37741 89
imp 37742 89
imp 37704 37743
imp 37744 89
imp 37745 89
imp 278 37746
imp 37747 89
imp 37748 89
imp 262 37749
imp 37750 89
imp 37751 89
all 37752
imp 37753 89
imp 37754 89
all 37755
imp 37756 89
imp 37757 89
all 37758
imp 37759 89
imp 37760 89
all 37761
imp 37762 89
= 280 8321
imp 37764 89
all 37765
imp 37766 89
imp 37767 3937
all 37768
all 37769
all 37770
* 1175 2109
+ 37772 3016
s 37773
+ 37774 1
* 8114 127
s 37776
= 37775 37777
imp 37778 89
all 37779
imp 37780 89
* 1 37777
+ 37782 37773
= 142 37783
imp 37784 89
all 37785
imp 37786 89
imp 37787 89
imp 37781 37788
imp 37789 89
* 1177 2109
+ 1175 37791
s 37792
+ 37793 1
= 37794 8116
imp 37795 89
all 37796
imp 37797 89
+ 8121 37792
= 17 37799
imp 37800 89
all 37801
imp 37802 89
imp 37803 89
imp 37798 37804
imp 37805 89
imp 37806 89
imp 37790 37807
imp 37808 89
imp 37809 89
imp 37771 37810
imp 37811 89
imp 37812 89
imp 278 37813
imp 37814 89
imp 37815 89
imp 262 37816
imp 37817 89
imp 37818 89
all 37819
imp 37820 89
imp 37821 89
all 37822
imp 37823 89
imp 37824 89
all 37825
imp 37826 89
imp 37827 89
all 37828
imp 37829 89
= 292 255
imp 37831 89
all 37832
imp 37833 89
imp 37834 89
imp 253 37835
imp 37836 89
= 914 294
imp 37838 89
all 37839
imp 37840 89
imp 37841 89
imp 291 37842
imp 37843 89
= 914 3731
imp 37845 89
all 37846
imp 37847 89
imp 37848 89
imp 3730 37849
imp 37850 89
imp 37851 3755
imp 37852 89
imp 317 37853
imp 37844 37854
imp 37700 37855
all 37856
all 37857
all 37858
= 292 37716
imp 37860 89
all 37861
imp 37862 89
imp 37863 89
imp 37714 37864
imp 37865 89
imp 37866 37740
imp 37867 89
imp 37868 89
imp 37859 37869
imp 37870 89
imp 37871 89
imp 278 37872
imp 37873 89
imp 37874 89
imp 37837 37875
imp 37876 89
imp 37877 89
all 37878
imp 37879 89
imp 37880 89
all 37881
imp 37882 89
imp 37883 89
all 37884
imp 37885 89
spec 37828 127 3262
= 3026 35872
imp 37888 89
all 37889
imp 37890 89
+ 35877 3024
= 318 37892
imp 37893 89
all 37894
imp 37895 89
imp 37896 89
imp 37891 37897
imp 37898 89
imp 37899 3055
imp 37900 89
imp 317 37901
imp 35870 37902
imp 33866 37903
all 37904
all 37905
all 37906
* 7960 308
s 37908
= 37599 37909
imp 37910 89
all 37911
imp 37912 89
* 1 37909
+ 37914 37597
= 285 37915
imp 37916 89
all 37917
imp 37918 89
imp 37919 89
imp 37913 37920
imp 37921 89
imp 37922 37628
imp 37923 89
imp 37924 89
imp 37907 37925
imp 37926 89
imp 37927 89
imp 278 37928
imp 37929 89
imp 37930 89
imp 35843 37931
imp 37932 89
imp 37933 89
all 37934
imp 37935 89
imp 37936 89
all 37937
imp 37938 89
spec 37884 17 3262
= 247 15448
imp 37941 89
all 37942
imp 37943 89
+ 15453 51
= 308 37945
imp 37946 89
all 37947
imp 37948 89
imp 37949 89
imp 37944 37950
imp 37951 89
= 127 271
imp 37953 89
all 37954
imp 37955 89
imp 37956 89
imp 269 37957
imp 37958 89
* 279 292
s 37960
= 184 37961
imp 37962 89
all 37963
imp 37964 89
* 1 37961
+ 37966 17
= 320 37967
imp 37968 89
all 37969
imp 37970 89
imp 37971 89
imp 37965 37972
imp 37973 89
* 325 292
s 37975
= 2115 37976
imp 37977 89
all 37978
imp 37979 89
* 1 37976
+ 37981 2113
= 320 37982
imp 37983 89
all 37984
imp 37985 89
imp 37986 89
imp 37980 37987
imp 37988 89
= 285 2136
imp 37990 89
all 37991
imp 37992 89
imp 37993 89
imp 2135 37994
imp 37995 89
imp 37996 89
imp 37989 37997
imp 37998 89
imp 15041 37999
imp 37974 38000
imp 32426 38001
all 38002
all 38003
all 38004
* 32431 142
s 38006
= 37545 38007
imp 38008 89
all 38009
imp 38010 89
* 1 38007
+ 38012 37543
= 308 38013
imp 38014 89
all 38015
imp 38016 89
imp 38017 89
imp 38011 38018
imp 38019 89
= 127 37565
imp 38021 89
all 38022
imp 38023 89
imp 38024 89
imp 37564 38025
imp 38026 89
imp 38027 89
imp 38020 38028
imp 38029 89
imp 38030 89
imp 38005 38031
imp 38032 89
imp 38033 89
imp 37959 38034
imp 38035 89
imp 38036 89
imp 37952 38037
imp 38038 89
imp 38039 89
all 38040
imp 38041 89
spec 37937 5 3262
spec 38040 1 3262
= 263 3445
imp 38045 89
all 38046
imp 38047 89
* 51 320
s 38049
= 7 38050
imp 38051 89
all 38052
imp 38053 89
* 1 38050
+ 38055 5
= 318 38056
imp 38057 89
all 38058
imp 38059 89
imp 38060 89
imp 38054 38061
imp 38062 89
imp 38063 15461
imp 38048 38064
imp 15622 15298
imp 37655 38066
all 38067
spec 38068 0 3262
spec 38065 51 38069
mp 11605 38070 11621
mp 35650 38071 3262
mp 262 3262 38072
= 263 35269
imp 38074 89
all 38075
imp 38076 89
+ 35274 0
= 285 38078
imp 38079 89
all 38080
imp 38081 89
imp 38082 89
imp 38077 38083
imp 38084 89
= 7 35722
imp 38086 89
all 38087
imp 38088 89
+ 35727 5
= 292 38090
imp 38091 89
all 38092
imp 38093 89
imp 38094 89
imp 38089 38095
imp 38096 89
imp 38097 14997
imp 38048 38098
spec 37657 0 3262
spec 38099 0 38100
mp 11605 38101 11621
mp 38085 38102 3262
mp 278 3262 38103
= 17 1177
imp 38105 89
= 15492 3764
imp 38107 89
all 38108
imp 38109 89
+ 2602 1
= 38111 3942
imp 38112 89
all 38113
imp 38114 89
* 2602 921
s 38116
= 7 38117
imp 38118 89
all 38119
imp 38120 89
* 1 38117
+ 38122 5
= 919 38123
imp 38124 89
all 38125
imp 38126 89
imp 38127 89
imp 38121 38128
imp 38129 89
= 7 35992
imp 38131 89
all 38132
imp 38133 89
+ 35997 5
= 320 38135
imp 38136 89
all 38137
imp 38138 89
imp 38139 89
imp 38134 38140
imp 38141 89
imp 38130 38142
imp 38115 38143
imp 15708 888
imp 8040 38145
all 38146
spec 38147 183 3262
spec 38144 26644 38148
= 38111 6
imp 38150 89
all 38151
imp 38152 89
imp 14713 38153
spec 190 183 3262
spec 38154 1177 38155
mp 3278 38156 3262
mp 38110 38149 38157
= 3299 35872
imp 38159 89
all 38160
imp 38161 89
+ 35877 3297
= 318 38163
imp 38164 89
all 38165
imp 38166 89
imp 38167 89
imp 38162 38168
imp 38169 89
imp 38170 89
imp 35680 38171
= 733 1504
imp 38173 89
all 38174
imp 38175 89
* 732 921
s 38177
= 280 38178
imp 38179 89
all 38180
imp 38181 89
* 1 38178
+ 38183 127
= 919 38184
imp 38185 89
all 38186
imp 38187 89
imp 38188 89
imp 38182 38189
imp 38190 89
= 7 35941
imp 38192 89
all 38193
imp 38194 89
+ 35946 5
= 914 38196
imp 38197 89
all 38198
imp 38199 89
imp 38200 89
imp 38195 38201
imp 38202 89
+ 12137 2112
s 38204
+ 38205 1
= 38206 38117
imp 38207 89
all 38208
imp 38209 89
+ 38122 38204
= 919 38211
imp 38212 89
all 38213
imp 38214 89
imp 38215 89
imp 38210 38216
imp 38217 89
+ 127 2128
s 38219
+ 38220 1
= 38221 35974
imp 38222 89
all 38223
imp 38224 89
+ 35979 38219
= 914 38226
imp 38227 89
all 38228
imp 38229 89
imp 38230 89
imp 38225 38231
imp 38232 89
imp 38233 89
imp 38218 38234
imp 38235 89
imp 38203 38236
imp 38191 38237
imp 38176 38238
= 981 2111
imp 38240 89
all 38241
imp 38242 89
* 734 919
s 38244
= 184 38245
imp 38246 89
all 38247
imp 38248 89
* 1 38245
+ 38250 17
= 1177 38251
imp 38252 89
all 38253
imp 38254 89
imp 38255 89
imp 38249 38256
imp 38257 89
= 7 36017
imp 38259 89
all 38260
imp 38261 89
+ 36022 5
= 921 38263
imp 38264 89
all 38265
imp 38266 89
imp 38267 89
imp 38262 38268
imp 38269 89
* 2869 919
s 38271
= 3026 38272
imp 38273 89
all 38274
imp 38275 89
* 1 38272
+ 38277 3024
= 1177 38278
imp 38279 89
all 38280
imp 38281 89
imp 38282 89
imp 38276 38283
imp 38284 89
= 3042 36047
imp 38286 89
all 38287
imp 38288 89
+ 36052 3040
= 921 38290
imp 38291 89
all 38292
imp 38293 89
imp 38294 89
imp 38289 38295
imp 38296 89
imp 38297 89
imp 38285 38298
imp 38299 89
imp 38270 38300
imp 38258 38301
imp 38243 38302
all 38303
* 279 1177
s 38305
= 184 38306
imp 38307 89
all 38308
imp 38309 89
* 1 38306
+ 38311 17
= 1175 38312
imp 38313 89
all 38314
imp 38315 89
imp 38316 89
imp 38310 38317
imp 38318 89
= 7 36084
imp 38320 89
all 38321
imp 38322 89
+ 36089 5
= 919 38324
imp 38325 89
all 38326
imp 38327 89
imp 38328 89
imp 38323 38329
imp 38330 89
* 325 1177
s 38332
= 3726 38333
imp 38334 89
all 38335
imp 38336 89
* 1 38333
+ 38338 3724
= 1175 38339
imp 38340 89
all 38341
imp 38342 89
imp 38343 89
imp 38337 38344
imp 38345 89
= 3742 36111
imp 38347 89
all 38348
imp 38349 89
+ 36116 3740
= 919 38351
imp 38352 89
all 38353
imp 38354 89
imp 38355 89
imp 38350 38356
imp 38357 89
imp 38358 89
imp 38346 38359
imp 38360 89
imp 38331 38361
imp 38319 38362
imp 3720 38363
all 38364
all 38365
spec 38366 17 3262
spec 38304 5 38367
spec 38239 1 38368
mp 3278 38369 3262
all 38147
* 183 1177
s 38372
= 7 38373
imp 38374 89
all 38375
imp 38376 89
* 1 38373
+ 38378 5
= 1175 38379
imp 38380 89
all 38381
imp 38382 89
imp 38383 89
imp 38377 38384
imp 38385 89
imp 38386 15622
imp 8110 38387
all 38388
all 38389
= 733 3942
imp 38391 89
all 38392
imp 38393 89
= 7 38178
imp 38395 89
all 38396
imp 38397 89
+ 38183 5
= 919 38399
imp 38400 89
all 38401
imp 38402 89
imp 38403 89
imp 38398 38404
imp 38405 89
imp 35969 38406
imp 38394 38407
imp 38390 38408
= 184 8321
imp 38410 89
all 38411
imp 38412 89
* 183 1175
s 38414
= 7 38415
imp 38416 89
all 38417
imp 38418 89
* 1 38415
+ 38420 5
= 1504 38421
imp 38422 89
all 38423
imp 38424 89
imp 38425 89
imp 38419 38426
imp 38427 89
imp 38428 15645
imp 38413 38429
all 38430
all 38431
imp 888 15708
imp 8040 38433
imp 38432 38434
all 38435
* 183 1504
s 38437
= 7 38438
imp 38439 89
all 38440
imp 38441 89
* 1 38438
+ 38443 5
= 2111 38444
imp 38445 89
all 38446
imp 38447 89
imp 38448 89
imp 38442 38449
imp 38450 89
imp 38451 15669
imp 684 38452
all 38453
all 38454
imp 15622 38386
imp 896 38456
imp 38455 38457
all 38458
all 38459
* 183 2111
s 38461
= 7 38462
imp 38463 89
all 38464
imp 38465 89
* 1 38462
+ 38467 5
= 2109 38468
imp 38469 89
all 38470
imp 38471 89
imp 38472 89
imp 38466 38473
imp 38474 89
= 1177 692
imp 38476 89
all 38477
imp 38478 89
imp 38479 89
imp 690 38480
imp 38481 89
imp 38475 38482
imp 684 38483
all 38484
all 38485
= 921 802
imp 38487 89
all 38488
imp 38489 89
imp 38490 89
imp 800 38491
imp 38492 89
imp 38493 38428
imp 896 38494
imp 38486 38495
all 38496
all 38497
all 38498
* 183 2109
s 38500
= 7 38501
imp 38502 89
all 38503
imp 38504 89
* 1 38501
+ 38506 5
= 3021 38507
imp 38508 89
all 38509
imp 38510 89
imp 38511 89
imp 38505 38512
imp 38513 89
imp 38514 699
imp 684 38515
all 38516
all 38517
imp 903 38451
imp 896 38519
imp 38518 38520
all 38521
all 38522
all 38523
all 38524
= 3721 881
imp 38526 89
all 38527
imp 38528 89
imp 38529 89
imp 879 38530
imp 38531 89
imp 38532 699
imp 684 38533
all 38534
all 38535
= 2109 692
imp 38537 89
all 38538
imp 38539 89
imp 38540 89
imp 690 38541
imp 38542 89
imp 903 38543
imp 896 38544
imp 38536 38545
all 38546
all 38547
all 38548
all 38549
all 38550
spec 912 914 3262
spec 38551 318 38552
spec 38525 285 38553
spec 38499 308 38554
spec 38460 3587 38555
spec 38436 17 38556
spec 38409 5 38557
mp 38371 38558 3262
mp 25953 38559 3262
mp 301 38560 3262
mp 35665 38370 38561
imp 15645 699
imp 8040 38563
all 38564
all 38565
imp 15669 856
imp 8110 38567
all 38568
all 38569
* 732 308
s 38571
= 7 38572
imp 38573 89
all 38574
imp 38575 89
* 1 38572
+ 38577 5
= 285 38578
imp 38579 89
all 38580
imp 38581 89
imp 38582 89
imp 38576 38583
imp 38584 89
imp 38585 38203
imp 38394 38586
imp 38570 38587
imp 38413 38145
all 38589
all 38590
imp 699 15645
imp 8040 38592
imp 38591 38593
all 38594
imp 684 38387
all 38596
all 38597
imp 856 15669
imp 896 38599
imp 38598 38600
all 38601
all 38602
= 921 692
imp 38604 89
all 38605
imp 38606 89
imp 38607 89
imp 690 38608
imp 38609 89
imp 38428 38610
imp 684 38611
all 38612
all 38613
= 318 802
imp 38615 89
all 38616
imp 38617 89
imp 38618 89
imp 800 38619
imp 38620 89
imp 38621 15708
imp 896 38622
imp 38614 38623
all 38624
all 38625
all 38626
imp 38451 699
imp 684 38628
all 38629
all 38630
imp 903 38386
imp 896 38632
imp 38631 38633
all 38634
all 38635
all 38636
all 38637
= 2109 881
imp 38639 89
all 38640
imp 38641 89
imp 38642 89
imp 879 38643
imp 38644 89
imp 38645 699
imp 684 38646
all 38647
all 38648
= 1504 692
imp 38650 89
all 38651
imp 38652 89
imp 38653 89
imp 690 38654
imp 38655 89
imp 903 38656
imp 896 38657
imp 38649 38658
all 38659
all 38660
all 38661
all 38662
all 38663
spec 912 320 3262
spec 38664 292 38665
spec 38638 142 38666
spec 38627 127 38667
spec 38603 3587 38668
spec 38595 17 38669
spec 38588 1 38670
mp 38566 38671 3262
mp 25953 38672 3262
mp 317 38673 3262
mp 36296 38562 38674
mp 35680 3262 3262
intro 38676
intro 38677
mp 38172 38675 38678
intro 38679
dne 38680
mp 35680 38158 38681
mp 3295 3262 38682
= 7 35974
imp 38684 89
all 38685
imp 38686 89
+ 35979 5
= 914 38688
imp 38689 89
all 38690
imp 38691 89
imp 38692 89
imp 38687 38693
imp 38694 89
* 2602 308
s 38696
= 7 38697
imp 38698 89
all 38699
imp 38700 89
* 1 38697
+ 38702 5
= 285 38703
imp 38704 89
all 38705
imp 38706 89
imp 38707 89
imp 38701 38708
imp 38709 89
imp 38695 38710
imp 38115 38711
spec 38565 183 3262
spec 38712 26187 38713
mp 38110 38714 38157
mp 38170 3262 3262
intro 38716
intro 38717
mp 38172 38675 38718
intro 38719
dne 38720
mp 38170 38715 38721
mp 3311 38683 38722
intro 38723
intro 38724
= 128 1175
imp 38726 89
all 38727
imp 38728 89
imp 29953 14713
imp 794 38730
spec 225 17 3262
spec 38731 1177 38732
imp 30128 794
spec 430 17 3262
spec 38734 1177 38735
mp 25953 38736 3262
mp 38729 38733 38737
mp 38106 38738 3262
mp 3278 38725 38739
mp 3314 3262 38740
intro 38741
+ 12137 10757
s 38743
+ 38744 1
* 15783 292
s 38746
= 38745 38747
imp 38748 89
all 38749
imp 38750 89
* 1 38747
+ 38752 38743
= 320 38753
imp 38754 89
all 38755
imp 38756 89
imp 38757 89
imp 38751 38758
imp 38759 89
+ 127 2110
s 38761
+ 38762 1
* 15783 308
s 38764
= 38763 38765
imp 38766 89
all 38767
imp 38768 89
* 1 38765
+ 38770 38761
= 285 38771
imp 38772 89
all 38773
imp 38774 89
imp 38775 89
imp 38769 38776
imp 38777 89
imp 38778 89
imp 38760 38779
imp 38780 89
subst 1676 17 1177 3262 7295
+ 2128 10757
s 38783
+ 38784 1
* 8114 292
s 38786
= 38785 38787
imp 38788 89
all 38789
imp 38790 89
* 1 38787
+ 38792 38783
= 320 38793
imp 38794 89
all 38795
imp 38796 89
imp 38797 89
imp 38791 38798
imp 38799 89
+ 5 2110
s 38801
+ 38802 1
* 8114 308
s 38804
= 38803 38805
imp 38806 89
all 38807
imp 38808 89
* 1 38805
+ 38810 38801
= 285 38811
imp 38812 89
all 38813
imp 38814 89
imp 38815 89
imp 38809 38816
imp 38817 89
imp 38818 89
imp 38800 38819
imp 38820 89
* 3764 285
s 38822
= 184 38823
imp 38824 89
all 38825
imp 38826 89
* 1 38823
+ 38828 17
= 292 38829
imp 38830 89
all 38831
imp 38832 89
imp 38833 89
imp 38827 38834
imp 38835 89
= 4713 38823
imp 38837 89
all 38838
imp 38839 89
+ 38828 1177
= 292 38841
imp 38842 89
all 38843
imp 38844 89
imp 38845 89
imp 38840 38846
imp 38847 89
* 3942 292
s 38849
= 5916 38850
imp 38851 89
all 38852
imp 38853 89
* 1 38850
+ 38855 1175
= 320 38856
imp 38857 89
all 38858
imp 38859 89
imp 38860 89
imp 38854 38861
imp 38862 89
= 7 38850
imp 38864 89
all 38865
imp 38866 89
+ 38855 5
= 320 38868
imp 38869 89
all 38870
imp 38871 89
imp 38872 89
imp 38867 38873
imp 38874 89
= 1177 1
imp 38875 38876
imp 38863 38877
* 4771 320
s 38879
= 184 38880
imp 38881 89
all 38882
imp 38883 89
* 1 38880
+ 38885 17
= 318 38886
imp 38887 89
all 38888
imp 38889 89
imp 38890 89
imp 38884 38891
imp 38892 89
= 7 38880
imp 38894 89
all 38895
imp 38896 89
+ 38885 5
= 318 38898
imp 38899 89
all 38900
imp 38901 89
imp 38902 89
imp 38897 38903
imp 38904 89
imp 38905 119
imp 38893 38906
all 38907
imp 36109 119
imp 35757 38909
all 38910
all 38911
= 921 635
imp 38913 89
all 38914
imp 38915 89
imp 38916 89
imp 634 38917
imp 38918 89
= 921 310
imp 38920 89
all 38921
imp 38922 89
imp 38923 89
imp 307 38924
imp 38925 89
imp 38926 119
imp 38919 38927
all 38928
all 38929
all 38930
spec 789 285 3262
spec 38931 308 38932
spec 38912 1177 38933
spec 38908 919 38934
spec 38878 5 38935
* 3764 914
s 38937
= 4713 38938
imp 38939 89
all 38940
imp 38941 89
* 1 38938
+ 38943 1177
= 921 38944
imp 38945 89
all 38946
imp 38947 89
imp 38948 89
imp 38942 38949
imp 38950 89
= 5916 3764
imp 38952 89
all 38953
imp 38954 89
= 8451 3942
imp 38956 89
all 38957
imp 38958 89
* 3942 921
s 38960
= 7 38961
imp 38962 89
all 38963
imp 38964 89
* 1 38961
+ 38966 5
= 919 38967
imp 38968 89
all 38969
imp 38970 89
imp 38971 89
imp 38965 38972
imp 38973 89
imp 38974 38875
imp 38959 38975
spec 38147 1177 3262
spec 38976 919 38977
spec 107 3587 3262
mp 38955 38978 38979
mp 38951 38980 3262
mp 38848 38936 38981
* 6 292
s 38983
= 280 38984
imp 38985 89
all 38986
imp 38987 89
* 1 38984
+ 38989 127
= 320 38990
imp 38991 89
all 38992
imp 38993 89
imp 38994 89
imp 38988 38995
imp 38996 89
subst 38997 17 1177 3262 3262
mp 38836 38982 38998
+ 37772 2112
s 39000
+ 39001 1
= 39002 38787
imp 39003 89
all 39004
imp 39005 89
+ 38792 39000
= 320 39007
imp 39008 89
all 39009
imp 39010 89
imp 39011 89
imp 39006 39012
imp 39013 89
+ 1175 2128
s 39015
+ 39016 1
= 39017 38805
imp 39018 89
all 39019
imp 39020 89
+ 38810 39015
= 285 39022
imp 39023 89
all 39024
imp 39025 89
imp 39026 89
imp 39021 39027
imp 39028 89
imp 39029 89
imp 39014 39030
imp 39031 89
* 3764 142
s 39033
= 7 39034
imp 39035 89
all 39036
imp 39037 89
* 1 39034
+ 39039 5
= 308 39040
imp 39041 89
all 39042
imp 39043 89
imp 39044 89
imp 39038 39045
imp 39046 89
= 4664 39034
imp 39048 89
all 39049
imp 39050 89
+ 39039 919
= 308 39052
imp 39053 89
all 39054
imp 39055 89
imp 39056 89
imp 39051 39057
imp 39058 89
* 3942 308
s 39060
= 4713 39061
imp 39062 89
all 39063
imp 39064 89
* 1 39061
+ 39066 1177
= 285 39067
imp 39068 89
all 39069
imp 39070 89
imp 39071 89
imp 39065 39072
imp 39073 89
= 7 39061
imp 39075 89
all 39076
imp 39077 89
+ 39066 5
= 285 39079
imp 39080 89
all 39081
imp 39082 89
imp 39083 89
imp 39078 39084
imp 39085 89
= 919 1
imp 39086 39087
imp 39074 39088
* 4771 285
s 39090
= 184 39091
imp 39092 89
all 39093
imp 39094 89
* 1 39091
+ 39096 17
= 292 39097
imp 39098 89
all 39099
imp 39100 89
imp 39101 89
imp 39095 39102
imp 39103 89
= 7 39091
imp 39105 89
all 39106
imp 39107 89
+ 39096 5
= 292 39109
imp 39110 89
all 39111
imp 39112 89
imp 39113 89
imp 39108 39114
imp 39115 89
imp 39116 119
imp 39104 39117
all 39118
= 7 37961
imp 39120 89
all 39121
imp 39122 89
+ 37966 5
= 320 39124
imp 39125 89
all 39126
imp 39127 89
imp 39128 89
imp 39123 39129
imp 39130 89
imp 39131 119
imp 37974 39132
all 39133
all 39134
= 318 635
imp 39136 89
all 39137
imp 39138 89
imp 39139 89
imp 634 39140
imp 39141 89
= 318 310
imp 39143 89
all 39144
imp 39145 89
imp 39146 89
imp 307 39147
imp 39148 89
imp 39149 119
imp 39142 39150
all 39151
all 39152
all 39153
spec 789 142 3262
spec 39154 127 39155
spec 39135 1177 39156
spec 39119 921 39157
spec 39089 1 39158
* 3764 320
s 39160
= 4664 39161
imp 39162 89
all 39163
imp 39164 89
* 1 39161
+ 39166 919
= 318 39167
imp 39168 89
all 39169
imp 39170 89
imp 39171 89
imp 39165 39172
imp 39173 89
* 3942 318
s 39175
= 7 39176
imp 39177 89
all 39178
imp 39179 89
* 1 39176
+ 39181 5
= 914 39182
imp 39183 89
all 39184
imp 39185 89
imp 39186 89
imp 39180 39187
imp 39188 89
imp 39189 39086
imp 38959 39190
spec 38565 1177 3262
spec 39191 921 39192
mp 38955 39193 38979
mp 39174 39194 3262
mp 39059 39159 39195
s 30226
= 184 39197
imp 39198 89
all 39199
imp 39200 89
* 1 39197
+ 39202 17
= 285 39203
imp 39204 89
all 39205
imp 39206 89
imp 39207 89
imp 39201 39208
imp 39209 89
subst 39210 17 1177 3262 3262
mp 39047 39196 39211
* 8044 142
s 39213
= 37727 39214
imp 39215 89
all 39216
imp 39217 89
* 1 39214
+ 39219 37725
= 308 39220
imp 39221 89
all 39222
imp 39223 89
imp 39224 89
imp 39218 39225
imp 39226 89
* 8044 285
s 39228
= 37708 39229
imp 39230 89
all 39231
imp 39232 89
* 1 39229
+ 39234 37706
= 292 39235
imp 39236 89
all 39237
imp 39238 89
imp 39239 89
imp 39233 39240
imp 39241 89
mp 39242 3262 3262
mp 39227 39243 3262
intro 39244
subst 39032 921 1 39212 39245
subst 38821 919 5 38999 39246
subst 38781 1177 17 38782 39247
mp 3314 3262 39248
intro 39249
mp 38106 38742 39250
intro 39251
dne 39252
intro 39253
intro 39254
intro 39255
gen 39256
gen 39257
gen 39258
mp 32373 3262 39259
mp 37414 3262 3262
mp 37429 39261 3262
intro 39262
mp 37432 39260 39263
intro 39264
mp 37435 38104 39265
intro 39266
mp 37438 38073 39267
intro 39268
mp 37441 38044 39269
intro 39270
mp 38042 38043 39271
intro 39272
mp 37939 37940 39273
intro 39274
mp 37886 37887 39275
intro 39276
intro 39277
mp 37658 3262 3262
intro 39279
intro 39280
mp 37660 3262 39281
intro 39282
dne 39283
mp 37658 39278 39284
intro 39285
mp 37429 3262 3262
intro 39287
intro 39288
mp 37660 3262 39289
intro 39290
dne 39291
mp 37429 39286 39292
intro 39293
mp 37661 39294 3262
mp 37830 3262 39295
intro 39296
gen 39297
mp 37663 3262 39298
intro 39299
dne 39300
mp 37763 3262 39301
intro 39302
gen 39303
mp 37666 37696 39304
intro 39305
dne 39306
intro 39307
mp 37468 3262 3262
intro 39309
intro 39310
mp 37470 3262 39311
intro 39312
dne 39313
mp 37468 39308 39314
intro 39315
mp 37465 3262 3262
intro 39317
intro 39318
mp 37470 3262 39319
intro 39320
dne 39321
mp 37465 39316 39322
intro 39323
mp 37471 39324 3262
mp 37651 3262 39325
intro 39326
gen 39327
mp 37473 3262 39328
intro 39329
dne 39330
mp 37596 3262 39331
intro 39332
gen 39333
mp 37476 37542 39334
intro 39335
dne 39336
intro 39337
mp 996 3262 3262
intro 39339
intro 39340
mp 998 3262 39341
intro 39342
dne 39343
mp 996 39338 39344
intro 39345
mp 980 3262 3262
intro 39347
intro 39348
mp 998 3262 39349
intro 39350
dne 39351
mp 980 39346 39352
intro 39353
mp 999 3262 3262
intro 39355
intro 39356
mp 1001 3262 39357
intro 39358
dne 39359
mp 999 39354 39360
intro 39361
mp 962 3262 3262
intro 39363
intro 39364
mp 1001 3262 39365
intro 39366
dne 39367
mp 962 39362 39368
intro 39369
mp 1002 3262 3262
intro 39371
intro 39372
mp 1004 3262 39373
intro 39374
dne 39375
mp 1002 39370 39376
intro 39377
mp 1004 3262 35367
intro 39379
dne 39380
mp 278 39378 39381
intro 39382
mp 1005 3262 3262
intro 39384
intro 39385
mp 1007 3262 39386
intro 39387
dne 39388
mp 1005 39383 39389
intro 39390
mp 1007 3262 35383
intro 39392
dne 39393
mp 262 39391 39394
intro 39395
mp 1008 39396 3262
mp 37453 3262 39397
intro 39398
gen 39399
mp 1010 3262 39400
intro 39401
dne 39402
mp 37399 3262 39403
intro 39404
gen 39405
mp 1013 3262 39406
intro 39407
dne 39408
mp 37344 3262 39409
intro 39410
gen 39411
mp 1016 3262 39412
intro 39413
dne 39414
mp 37288 3262 39415
intro 39416
gen 39417
mp 1019 3262 39418
intro 39419
dne 39420
intro 39421
gen 39422
gen 39423
gen 39424
gen 39425
gen 39426
mp 1099 37248 39427
intro 39428
imp 39131 89
all 39430
imp 888 89
all 39432
imp 39433 89
= 914 495
imp 39435 89
all 39436
imp 39437 89
imp 39438 89
imp 484 39439
imp 39440 89
imp 39441 89
all 39442
imp 39443 89
all 39444
spec 512 285 3262
spec 39445 308 39446
spec 39434 5 39447
* 732 320
s 39449
= 7 39450
imp 39451 89
all 39452
imp 39453 89
* 1 39450
+ 39455 5
= 318 39456
imp 39457 89
all 39458
imp 39459 89
imp 39460 89
imp 39454 39461
imp 39462 89
* 732 285
s 39464
= 184 39465
imp 39466 89
all 39467
imp 39468 89
* 1 39465
+ 39470 17
= 292 39471
imp 39472 89
all 39473
imp 39474 89
imp 39475 89
imp 39469 39476
imp 39477 89
= 7 39465
imp 39479 89
all 39480
imp 39481 89
+ 39470 5
= 292 39483
imp 39484 89
all 39485
imp 39486 89
imp 39487 89
imp 39482 39488
imp 39489 89
imp 39490 119
imp 39478 39491
* 734 292
s 39493
= 184 39494
imp 39495 89
all 39496
imp 39497 89
* 1 39494
+ 39499 17
= 320 39500
imp 39501 89
all 39502
imp 39503 89
imp 39504 89
imp 39498 39505
imp 39506 89
= 7 39494
imp 39508 89
all 39509
imp 39510 89
+ 39499 5
= 320 39512
imp 39513 89
all 39514
imp 39515 89
imp 39516 89
imp 39511 39517
imp 39518 89
imp 39519 119
imp 39507 39520
all 39521
spec 36300 17 36321
spec 39522 1 39523
spec 39492 5 39524
= 280 142
imp 39526 89
all 39527
imp 39528 89
= 733 308
imp 39530 89
all 39531
imp 39532 89
imp 39463 39490
imp 39533 39534
imp 841 15623
all 39536
spec 39537 17 3262
spec 39535 1 39538
mp 39529 39539 3262
mp 39131 39540 3262
mp 14662 39525 39541
mp 14836 39542 3262
subst 39463 1 5 39543 3262
mp 37974 3262 39544
intro 39545
gen 39546
mp 39431 39448 39547
intro 39548
dne 39549
intro 39550
intro 39551
intro 39552
gen 39553
gen 39554
gen 39555
gen 39556
gen 39557
gen 39558
gen 39559
mp 913 39429 39560
intro 39561
imp 540 446
imp 407 39563
all 39564
= 34409 5
imp 39566 89
all 39567
imp 39568 89
imp 39569 89
imp 39565 39570
imp 39571 89
imp 39572 89
imp 407 39573
imp 39574 89
imp 39575 89
all 39576
+ 285 127
+ 39578 1
= 39579 5
imp 39580 89
all 39581
imp 39582 89
imp 39583 89
imp 449 39584
imp 39585 89
imp 39586 89
imp 407 39587
imp 39588 89
imp 39589 89
all 39590
imp 39591 89
spec 459 128 3262
spec 39592 5 39593
imp 2721 37489
all 39595
all 39596
imp 39597 89
imp 2843 39598
imp 39599 89
imp 39600 89
all 39601
imp 39602 89
imp 39603 89
all 39604
imp 39605 89
imp 856 809
imp 841 39607
all 39608
all 39609
imp 39610 89
all 39611
= 8 308
imp 39613 89
all 39614
imp 39615 89
imp 39616 446
imp 407 39617
all 39618
imp 888 809
imp 2721 39620
all 39621
all 39622
imp 39623 89
all 39624
imp 39625 89
imp 18754 39626
imp 39619 39627
imp 407 39628
imp 15622 809
imp 684 39630
all 39631
all 39632
imp 39633 89
all 39634
imp 39635 89
imp 18818 39636
imp 449 39637
imp 407 39638
all 39639
imp 38610 809
imp 684 39641
all 39642
all 39643
imp 39644 89
all 39645
imp 39646 89
imp 14707 39647
imp 449 39648
imp 407 39649
all 39650
all 39651
spec 822 142 3262
spec 39652 127 39653
spec 39640 17 39654
spec 39629 1 39655
mp 407 39656 3262
mp 39565 39657 3262
= 5609 13178
imp 39659 89
all 39660
imp 39661 89
= 3176 39578
imp 39663 89
all 39664
imp 39665 89
imp 39583 18754
imp 39666 39667
= 5846 17
imp 39669 89
all 39670
imp 39671 89
imp 123 18818
imp 39672 39673
all 39674
spec 140 142 3262
spec 39675 13356 39676
spec 39668 1 39677
= 13356 13356
spec 39660 5 3262
refl 13356
law 39681
mp 39679 39680 39682
intro 39683
mp 39662 39678 39684
mp 39569 39685 3262
mp 18750 39658 39686
imp 5410 37503
all 39688
all 39689
imp 39690 89
imp 5428 39691
imp 39692 89
imp 39693 89
all 39694
imp 39695 89
imp 39696 89
all 39697
imp 39698 89
= 733 6861
imp 39700 89
all 39701
imp 39702 89
+ 6866 142
= 5 39704
imp 39705 89
all 39706
imp 39707 89
imp 39708 89
imp 39703 39709
imp 39710 89
= 142 15291
imp 39712 89
all 39713
imp 39714 89
imp 39715 89
imp 15289 39716
imp 39717 89
= 127 15291
imp 39719 89
all 39720
imp 39721 89
imp 39722 89
imp 15289 39723
imp 39724 89
imp 39718 39725
imp 2721 39726
all 39727
all 39728
imp 39729 89
imp 39711 39730
imp 39731 89
imp 39732 89
all 39733
imp 39616 592
imp 407 39735
all 39736
imp 30152 670
imp 407 39738
all 39739
* 963 142
s 39741
= 184 39742
imp 39743 89
all 39744
imp 39745 89
* 1 39742
+ 39747 17
= 5 39748
imp 39749 89
all 39750
imp 39751 89
imp 39752 89
imp 39746 39753
imp 39754 89
= 308 692
imp 39756 89
all 39757
imp 39758 89
imp 39759 89
imp 690 39760
imp 39761 89
imp 39762 706
imp 5410 39763
all 39764
all 39765
imp 39766 89
imp 39755 39767
imp 39768 89
imp 39769 89
all 39770
imp 39771 89
imp 442 39772
imp 39740 39773
imp 666 39774
imp 442 544
imp 407 39776
all 39777
= 5 14829
imp 39779 89
all 39780
imp 39781 89
imp 39782 89
imp 14828 39783
imp 39784 89
= 285 849
imp 39786 89
all 39787
imp 39788 89
imp 39789 89
imp 847 39790
imp 39791 89
= 127 849
imp 39793 89
all 39794
imp 39795 89
imp 39796 89
imp 847 39797
imp 39798 89
imp 39792 39799
imp 684 39800
all 39801
all 39802
imp 39803 89
imp 39785 39804
imp 39805 89
imp 39806 89
all 39807
imp 39808 89
imp 540 39809
imp 39778 39810
imp 536 39811
all 39812
spec 722 1 3262
spec 721 5 39814
spec 39813 127 39815
spec 39775 17 39816
mp 403 39817 3262
mp 39737 39818 3262
= 39579 17
imp 39820 89
all 39821
imp 39822 89
= 128 39578
imp 39824 89
all 39825
imp 39826 89
+ 292 142
= 143 39828
imp 39829 89
all 39830
imp 39831 89
+ 39828 1
= 39833 5
imp 39834 89
all 39835
imp 39836 89
imp 39837 794
imp 39832 39838
spec 32212 13178 32213
spec 39839 5 39840
= 13253 13178
spec 39825 308 3262
spec 21964 308 21965
mp 39842 39843 39844
intro 39845
mp 39827 39841 39846
mp 39823 39847 3262
mp 132 39819 39848
imp 15645 502
imp 5574 39850
all 39851
all 39852
imp 39853 89
imp 5589 39854
imp 39855 89
imp 39856 89
all 39857
imp 39858 89
imp 39859 89
all 39860
imp 39861 89
spec 39860 1 3262
imp 888 39725
imp 2721 39864
all 39865
all 39866
imp 39867 89
imp 39711 39868
imp 39869 89
spec 39694 17 3262
mp 39711 3262 3262
= 308 15546
imp 39873 89
all 39874
imp 39875 89
imp 39876 89
imp 15545 39877
imp 39878 89
= 142 15546
imp 39880 89
all 39881
imp 39882 89
imp 39883 89
imp 15545 39884
imp 39885 89
imp 39879 39886
imp 6855 39887
= 308 849
imp 39889 89
all 39890
imp 39891 89
imp 39892 89
imp 847 39893
imp 39894 89
imp 39792 39895
imp 5574 39896
all 39897
spec 39898 5 3262
spec 39888 1 39899
mp 2721 39900 3262
imp 36109 39879
imp 6855 39902
imp 15645 39792
imp 5574 39904
all 39905
spec 39906 5 3262
spec 39903 1 39907
mp 2721 39908 3262
mp 888 39909 3262
mp 39718 39901 39910
intro 39911
intro 39912
gen 39913
gen 39914
mp 39867 39872 39915
intro 39916
mp 39870 39871 39917
intro 39918
mp 39696 39863 39919
intro 39920
intro 39921
mp 39729 3262 3262
intro 39923
intro 39924
mp 39731 3262 39925
intro 39926
dne 39927
mp 39729 39922 39928
intro 39929
intro 39872
intro 39931
mp 39731 3262 39932
intro 39933
dne 39934
mp 39711 39930 39935
intro 39936
mp 39732 39937 3262
mp 39862 3262 39938
intro 39939
gen 39940
mp 39734 39849 39941
intro 39942
dne 39943
mp 39699 3262 39944
intro 39945
gen 39946
mp 39612 39687 39947
intro 39948
dne 39949
intro 39950
mp 39569 3262 3262
intro 39952
intro 39953
mp 39571 3262 39954
intro 39955
dne 39956
mp 39569 39951 39957
intro 39958
mp 39565 3262 3262
intro 39960
intro 39961
mp 39571 3262 39962
intro 39963
dne 39964
mp 39565 39959 39965
intro 39966
mp 39572 3262 3262
intro 39968
intro 39969
mp 39574 3262 39970
intro 39971
dne 39972
mp 39572 39967 39973
intro 39974
mp 407 3262 3262
intro 39976
intro 39977
mp 39574 3262 39978
intro 39979
dne 39980
mp 407 39975 39981
intro 39982
mp 39575 39983 3262
mp 39606 3262 39984
intro 39985
gen 39986
mp 39577 39594 39987
intro 39988
dne 39989
gen 39990
gen 39991
gen 39992
gen 39993
mp 873 39562 39994
intro 39995
imp 856 39725
imp 1948 39997
all 39998
all 39999
imp 40000 89
all 40001
imp 40002 89
imp 442 40003
all 40004
spec 40004 5 3262
mp 29162 40006 29184
intro 40007
= 184 732
imp 40009 89
all 40010
imp 40011 89
imp 40012 39997
all 40013
all 40014
imp 40015 89
all 40016
imp 40017 89
imp 599 40018
imp 40004 40019
all 40020
imp 2525 810
all 40022
all 40023
imp 40024 89
all 40025
imp 40026 89
imp 16265 40027
ind 40004
= 0 495
imp 40030 89
all 40031
imp 40032 89
imp 40033 89
imp 484 40034
imp 40035 89
imp 15298 40036
imp 2525 40037
all 40038
all 40039
spec 40025 0 3262
mp 40040 40041 16279
intro 40042
intro 40043
mp 40028 40029 40044
mp 442 3262 3262
= 184 734
imp 40047 89
all 40048
imp 40049 89
imp 888 706
imp 40050 40051
all 40052
all 40053
imp 40054 89
all 40055
imp 40056 89
imp 15553 89
all 40058
imp 856 89
all 40060
imp 40061 89
= 318 495
imp 40063 89
all 40064
imp 40065 89
imp 40066 89
imp 484 40067
imp 40068 89
imp 40069 89
all 40070
imp 40071 89
all 40072
spec 512 308 3262
spec 40073 142 40074
spec 40062 5 40075
imp 15622 39799
imp 2595 40077
all 40078
all 40079
imp 40080 89
all 40081
imp 40082 89
= 184 38572
imp 40084 89
all 40085
imp 40086 89
+ 38577 17
= 5 40088
imp 40089 89
all 40090
imp 40091 89
imp 40092 89
imp 40087 40093
imp 40094 89
imp 39895 39799
imp 841 40096
all 40097
all 40098
imp 40099 89
imp 40095 40100
imp 40101 89
imp 40102 89
all 40103
imp 39616 2015
imp 407 40105
all 40106
* 734 285
s 40108
= 184 40109
imp 40110 89
all 40111
imp 40112 89
* 1 40109
+ 40114 17
= 5 40115
imp 40116 89
all 40117
imp 40118 89
imp 40119 89
imp 40113 40120
imp 40121 89
= 285 881
imp 40123 89
all 40124
imp 40125 89
imp 40126 89
imp 879 40127
imp 40128 89
= 127 881
imp 40130 89
all 40131
imp 40132 89
imp 40133 89
imp 879 40134
imp 40135 89
imp 40129 40136
imp 2721 40137
all 40138
all 40139
imp 40140 89
imp 40122 40141
imp 40142 89
imp 40143 89
all 40144
imp 40145 89
imp 39616 40146
imp 40107 40147
imp 5605 40148
imp 442 14392
imp 407 40150
all 40151
= 5 37967
imp 40153 89
all 40154
imp 40155 89
imp 40156 89
imp 37965 40157
imp 40158 89
= 292 15615
imp 40160 89
all 40161
imp 40162 89
imp 40163 89
imp 15613 40164
imp 40165 89
= 127 15615
imp 40167 89
all 40168
imp 40169 89
imp 40170 89
imp 15613 40171
imp 40172 89
imp 40166 40173
imp 684 40174
all 40175
all 40176
imp 40177 89
imp 40159 40178
imp 40179 89
imp 40180 89
all 40181
imp 40182 89
imp 30152 40183
imp 40152 40184
imp 3172 40185
all 40186
= 320 692
imp 40188 89
all 40189
imp 40190 89
imp 40191 89
imp 690 40192
imp 40193 89
imp 40194 706
imp 684 40195
all 40196
all 40197
imp 40198 89
imp 680 40199
imp 40200 89
imp 40201 89
all 40202
imp 40203 89
imp 442 40204
imp 673 40205
imp 666 40206
all 40207
all 40208
spec 722 5 3262
spec 40209 127 40210
spec 40187 17 40211
spec 40149 1 40212
mp 536 40213 3262
= 8 292
imp 40215 89
all 40216
imp 40217 89
imp 40218 2015
imp 407 40219
spec 40220 1 3262
mp 407 40221 3262
= 143 285
imp 40223 89
all 40224
imp 40225 89
imp 18750 123
imp 29264 40227
spec 139 127 33068
spec 40228 308 40229
mp 540 40230 3262
mp 40226 40231 3262
mp 30152 40222 40232
intro 40233
intro 40234
gen 40235
mp 547 40214 40236
= 5846 142
imp 40238 89
all 40239
imp 40240 89
imp 14707 123
imp 15762 40242
spec 139 285 33068
spec 40243 127 40244
= 8 320
imp 40246 89
all 40247
imp 40248 89
imp 35969 40249
= 8 318
imp 40251 89
all 40252
imp 40253 89
imp 888 40254
all 40255
imp 7870 89
all 40257
imp 40258 89
imp 39441 40259
all 40260
all 40261
spec 727 285 3262
spec 40262 308 40263
spec 40256 17 40264
spec 40250 1 40265
mp 15553 40266 3262
mp 40218 40245 40267
mp 40241 40268 3262
mp 540 40237 40269
imp 15645 40136
imp 2865 40271
all 40272
all 40273
imp 40274 89
all 40275
imp 40276 89
spec 40275 1 3262
imp 25340 89
= 280 292
imp 40280 89
all 40281
imp 40282 89
= 285 36289
imp 40284 89
all 40285
imp 40286 89
imp 40287 89
imp 36288 40288
imp 40289 89
= 142 36289
imp 40291 89
all 40292
imp 40293 89
imp 40294 89
imp 36288 40295
imp 40296 89
imp 40290 40297
imp 40283 40298
= 308 15615
imp 40300 89
all 40301
imp 40302 89
imp 40303 89
imp 15613 40304
imp 40305 89
imp 40166 40306
imp 5410 40307
all 40308
spec 40309 5 3262
spec 40299 1 40310
mp 841 40311 3262
= 7 35652
imp 40313 89
all 40314
imp 40315 89
+ 35657 5
= 921 40317
imp 40318 89
all 40319
imp 40320 89
imp 40321 89
imp 40316 40322
imp 40323 89
imp 40324 40290
imp 40283 40325
imp 15669 40166
imp 5410 40327
all 40328
spec 40329 5 3262
spec 40326 1 40330
mp 841 40331 3262
mp 15622 40332 3262
mp 39895 40312 40333
intro 40334
spec 15764 308 15765
spec 15771 308 15772
mp 2595 40337 3262
mp 29269 40336 40338
mp 40279 40339 3262
mp 841 40335 40340
mp 39799 3262 40341
intro 40342
* 6 320
s 40344
= 184 40345
imp 40346 89
all 40347
imp 40348 89
* 1 40345
+ 40350 17
= 142 40351
imp 40352 89
all 40353
imp 40354 89
imp 40355 89
imp 40349 40356
imp 40357 89
subst 1696 5 308 3262 14466
* 963 318
s 40360
= 7 40361
imp 40362 89
all 40363
imp 40364 89
* 1 40361
+ 40366 5
= 914 40367
imp 40368 89
all 40369
imp 40370 89
imp 40371 89
imp 40365 40372
imp 40373 89
* 965 320
s 40375
= 7 40376
imp 40377 89
all 40378
imp 40379 89
* 1 40376
+ 40381 5
= 142 40382
imp 40383 89
all 40384
imp 40385 89
imp 40386 89
imp 40380 40387
imp 40388 89
= 733 40361
imp 40390 89
all 40391
imp 40392 89
+ 40366 142
= 914 40394
imp 40395 89
all 40396
imp 40397 89
imp 40398 89
imp 40393 40399
imp 40400 89
* 965 914
s 40402
= 981 40403
imp 40404 89
all 40405
imp 40406 89
* 1 40403
+ 40408 308
= 921 40409
imp 40410 89
all 40411
imp 40412 89
imp 40413 89
imp 40407 40414
imp 40415 89
= 7 40403
imp 40417 89
all 40418
imp 40419 89
+ 40408 5
= 921 40421
imp 40422 89
all 40423
imp 40424 89
imp 40425 89
imp 40420 40426
imp 40427 89
imp 40428 7557
imp 40416 40429
* 1435 921
s 40431
= 184 40432
imp 40433 89
all 40434
imp 40435 89
* 1 40432
+ 40437 17
= 919 40438
imp 40439 89
all 40440
imp 40441 89
imp 40442 89
imp 40436 40443
imp 40444 89
= 7 40432
imp 40446 89
all 40447
imp 40448 89
+ 40437 5
= 919 40450
imp 40451 89
all 40452
imp 40453 89
imp 40454 89
imp 40449 40455
imp 40456 89
imp 40457 119
imp 40445 40458
all 40459
* 279 919
s 40461
= 184 40462
imp 40463 89
all 40464
imp 40465 89
* 1 40462
+ 40467 17
= 1177 40468
imp 40469 89
all 40470
imp 40471 89
imp 40472 89
imp 40466 40473
imp 40474 89
= 7 40462
imp 40476 89
all 40477
imp 40478 89
+ 40467 5
= 1177 40480
imp 40481 89
all 40482
imp 40483 89
imp 40484 89
imp 40479 40485
imp 40486 89
imp 40487 119
imp 40475 40488
all 40489
all 40490
= 1175 635
imp 40492 89
all 40493
imp 40494 89
imp 40495 89
imp 634 40496
imp 40497 89
= 1175 310
imp 40499 89
all 40500
imp 40501 89
imp 40502 89
imp 307 40503
imp 40504 89
imp 40505 119
imp 40498 40506
all 40507
all 40508
all 40509
spec 789 318 3262
spec 40510 320 40511
spec 40491 308 40512
spec 40460 127 40513
spec 40430 1 40514
mp 40401 40515 3262
mp 40374 40516 3262
subst 40389 127 1 40517 3262
intro 40518
* 6 914
s 40520
= 184 40521
imp 40522 89
all 40523
imp 40524 89
* 1 40521
+ 40526 17
= 921 40527
imp 40528 89
all 40529
imp 40530 89
imp 40531 89
imp 40525 40532
imp 40533 89
subst 11434 308 5 40359 11629
subst 40534 5 308 40535 3262
mp 40374 40519 40536
subst 40358 308 5 40359 40537
mp 39799 3262 40538
intro 40539
mp 40279 40343 40540
intro 40541
dne 40542
intro 40543
intro 40544
gen 40545
gen 40546
mp 40080 40278 40547
intro 40548
intro 40549
mp 40099 3262 3262
intro 40551
intro 40552
mp 40101 3262 40553
intro 40554
dne 40555
mp 40099 40550 40556
intro 40557
mp 40095 3262 3262
intro 40559
intro 40560
mp 40101 3262 40561
intro 40562
dne 40563
mp 40095 40558 40564
intro 40565
mp 40102 40566 3262
mp 40277 3262 40567
intro 40568
gen 40569
mp 40104 40270 40570
intro 40571
dne 40572
mp 40083 3262 40573
intro 40574
gen 40575
mp 40059 40076 40576
intro 40577
dne 40578
mp 40057 3262 40579
intro 40580
gen 40581
mp 40002 40046 40582
intro 40583
dne 40584
intro 40585
spec 33067 17 33069
mp 117 40587 33071
mp 599 40588 3262
mp 442 40586 40589
intro 40590
intro 40591
gen 40592
mp 40021 40045 40593
mp 40005 40008 40594
intro 40595
intro 40596
intro 40597
gen 40598
gen 40599
gen 40600
gen 40601
mp 823 39996 40602
intro 40603
+ 643 5
= 40605 308
imp 40606 89
all 40607
imp 40608 89
imp 40609 89
imp 307 40610
imp 40611 89
+ 643 17
= 40613 308
imp 40614 89
all 40615
imp 40616 89
imp 40617 89
imp 634 40618
imp 40619 89
= 280 38572
imp 40621 89
all 40622
imp 40623 89
* 38572 1
+ 40625 127
= 40626 285
imp 40627 89
all 40628
imp 40629 89
imp 40630 89
imp 40624 40631
imp 40632 89
+ 40625 5
= 40634 285
imp 40635 89
all 40636
imp 40637 89
imp 40638 89
imp 38576 40639
imp 40640 89
imp 40641 1487
imp 40633 40642
* 40109 1
+ 40644 17
= 40645 292
imp 40646 89
all 40647
imp 40648 89
imp 40649 89
imp 40113 40650
imp 40651 89
= 7 40109
imp 40653 89
all 40654
imp 40655 89
+ 40644 5
= 40657 292
imp 40658 89
all 40659
imp 40660 89
imp 40661 89
imp 40656 40662
imp 40663 89
imp 40664 119
imp 40652 40665
all 40666
= 758 320
imp 40668 89
all 40669
imp 40670 89
imp 40671 89
imp 757 40672
imp 40673 89
= 466 320
imp 40675 89
all 40676
imp 40677 89
imp 40678 89
imp 464 40679
imp 40680 89
imp 40681 119
imp 40674 40682
all 40683
all 40684
spec 777 142 3262
spec 40685 479 40686
spec 40667 5 40687
spec 40643 1 40688
imp 38585 40641
* 686 1
+ 40691 5
= 40692 292
imp 40693 89
all 40694
imp 40695 89
imp 40696 89
imp 690 40697
imp 40698 89
imp 699 40699
all 40700
= 320 495
imp 40702 89
all 40703
imp 40704 89
imp 40705 89
imp 484 40706
imp 40707 89
= 486 320
imp 40709 89
all 40710
imp 40711 89
imp 40712 89
imp 484 40713
imp 40714 89
imp 40708 40715
all 40716
all 40717
spec 782 142 3262
spec 40718 127 40719
spec 40701 17 40720
spec 40690 5 40721
mp 642 40722 3262
mp 40620 40689 40723
spec 40690 1 40721
mp 317 40725 3262
mp 40612 40724 40726
intro 40727
intro 40728
gen 40729
gen 40730
gen 40731
gen 40732
gen 40733
mp 790 40604 40734
intro 40735
mp 484 3262 3262
intro 40737
intro 40738
mp 501 3262 40739
intro 40740
dne 40741
mp 484 3262 40742
mp 499 3262 3262
intro 40744
intro 40745
mp 501 3262 40746
intro 40747
dne 40748
spec 40615 1 3262
* 303 5
+ 40751 17
= 40752 1
subst 6967 142 495 3262 6976
= 40752 42
= 643 309
spec 66 480 3262
spec 40756 1 40757
refl 486
law 40759
subst 40755 485 494 40758 40760
subst 40753 495 142 40754 40761
mp 487 40750 40762
intro 40763
mp 40617 3262 40764
intro 40765
gen 40766
mp 498 40749 40767
intro 40768
dne 40769
mp 490 40743 40770
intro 40771
intro 40772
gen 40773
gen 40774
gen 40775
gen 40776
mp 783 40736 40777
intro 40778
imp 744 89
all 40780
+ 739 17
= 740 40782
= 12622 13485
= 142 127
imp 40784 40785
spec 30271 17 30272
spec 40786 739 40787
+ 14519 142
= 40789 1
* 734 1
+ 40791 127
+ 14519 127
= 40792 40793
= 280 734
imp 40795 89
all 40796
imp 40797 89
= 733 963
imp 40799 89
all 40800
imp 40801 89
+ 2741 127
= 40803 285
+ 40791 142
= 40805 285
imp 40806 219
imp 40804 40807
imp 40802 40808
= 981 965
imp 40810 89
all 40811
imp 40812 89
+ 5414 142
= 40814 292
* 963 1
+ 40816 308
= 40817 292
imp 40818 219
imp 40815 40819
imp 40813 40820
all 40821
= 964 1435
imp 40823 89
all 40824
imp 40825 89
+ 982 308
= 40827 320
* 965 1
+ 40829 17
= 40830 320
imp 40831 219
imp 40828 40832
imp 40826 40833
all 40834
all 40835
= 733 1219
imp 40837 89
all 40838
imp 40839 89
+ 3142 127
= 40841 318
* 1435 1
+ 40843 17
= 40844 318
imp 40845 219
imp 40842 40846
imp 40840 40847
all 40848
all 40849
all 40850
all 30202
spec 752 308 3262
spec 40852 142 40853
spec 40851 17 40854
spec 40836 127 40855
spec 40822 1 40856
spec 40809 5 40857
mp 40798 40858 3262
mp 744 40859 3262
mp 741 40860 3262
mp 123 23047 40861
= 40789 285
= 40792 285
imp 40864 442
imp 40863 40865
imp 32253 40866
= 964 965
imp 40868 89
all 40869
imp 40870 89
+ 5414 308
= 40872 292
+ 40816 142
= 40874 292
imp 40875 219
imp 40873 40876
imp 40871 40877
all 40878
+ 982 285
= 40880 320
imp 40881 40832
imp 32933 40882
all 40883
all 40884
spec 40851 127 40854
spec 40885 17 40886
spec 40879 5 40887
spec 40867 1 40888
mp 738 40889 3262
mp 741 40890 3262
mp 744 40891 3262
mp 219 40862 40892
subst 1696 5 1 40893 14466
subst 13905 1 5 40894 13925
refl 40782
law 40896
subst 40794 5 1 40895 40897
= 1 40803
refl 743
law 40900
subst 40899 743 308 3262 40901
subst 11507 743 40782 40898 40902
subst 40790 308 40782 40903 3262
mp 40783 40788 40904
mp 14080 3262 40905
intro 40906
gen 40907
mp 40781 3262 40908
intro 40909
dne 40910
mp 37 3262 40911
intro 40912
gen 40913
mp 761 3262 40914
intro 40915
dne 40916
intro 40917
mp 769 3262 3262
intro 40919
intro 40920
mp 771 3262 40921
intro 40922
dne 40923
mp 769 40918 40924
intro 40925
mp 464 3262 3262
intro 40927
intro 40928
mp 771 3262 40929
intro 40930
dne 40931
mp 464 40926 40932
intro 40933
mp 772 40934 3262
intro 40935
mp 762 3262 3262
intro 40937
intro 40938
mp 764 3262 40939
intro 40940
dne 40941
mp 762 40936 40942
intro 40943
intro 36724
intro 40945
mp 764 3262 40946
intro 40947
dne 40948
mp 757 40944 40949
intro 40950
mp 765 40951 3262
intro 40952
intro 40953
gen 40954
gen 40955
gen 40956
gen 40957
mp 778 40779 40958
intro 40959
s 40789
+ 40961 1
= 40962 40789
imp 40963 89
all 40964
imp 40965 89
spec 196 740 3262
+ 40803 1
= 40968 40789
imp 40969 89
all 40970
imp 40971 89
= 40962 40803
imp 40973 89
all 40974
imp 40975 89
+ 14874 308
s 40977
+ 40978 1
* 963 17
+ 40980 142
= 40979 40981
imp 40982 89
all 40983
imp 40984 89
+ 40981 1
= 40986 5
imp 40987 89
all 40988
imp 40989 89
= 40979 5
imp 40991 89
all 40992
imp 40993 89
imp 40990 40994
imp 40985 40995
* 965 142
+ 40997 285
s 40998
+ 40999 1
= 41000 17
imp 41001 89
all 41002
imp 41003 89
= 41000 5
imp 41005 89
all 41006
imp 41007 89
imp 123 41008
imp 41004 41009
all 41010
s 740
spec 140 41012 3262
spec 41011 743 41013
spec 40996 740 41014
+ 14519 734
+ 41016 1
= 41017 40803
imp 41018 89
all 41019
imp 41020 89
= 40962 41016
imp 41022 89
all 41023
imp 41024 89
+ 14874 963
= 40979 41026
imp 41027 89
all 41028
imp 41029 89
+ 41026 1
= 41031 5
imp 41032 89
all 41033
imp 41034 89
imp 41035 40994
imp 41030 41036
+ 739 732
spec 41011 41038 41013
spec 41037 743 41039
+ 14519 732
+ 41041 1
= 41042 41016
imp 41043 89
all 41044
imp 41045 89
= 40962 41041
imp 41047 89
all 41048
imp 41049 89
+ 14874 734
= 40979 41051
imp 41052 89
all 41053
imp 41054 89
+ 41051 1
= 41056 5
imp 41057 89
all 41058
imp 41059 89
imp 41060 40994
imp 41055 41061
+ 739 279
spec 41011 41063 41013
spec 41062 41038 41064
= 41012 41063
= 40961 1
imp 41067 40994
spec 125 41012 3262
spec 41068 41063 41069
= 1 41041
addS 739 127
law 41072
refl 41063
law 41074
subst 41071 41063 41012 41073 41075
mp 41066 41070 41076
mp 41050 41065 41077
+ 14519 1
= 41079 14519
imp 41080 89
all 41081
imp 41082 89
+ 14874 1
= 41084 14874
imp 41085 89
all 41086
imp 41087 89
+ 14874 5
= 41056 41089
imp 41090 89
all 41091
imp 41092 89
imp 30332 41093
imp 41088 41094
+ 40997 1
= 41096 40997
imp 41097 89
all 41098
imp 41099 89
+ 40997 17
+ 41101 1
+ 40997 5
= 41102 41103
imp 41104 89
all 41105
imp 41106 89
imp 123 41107
imp 41100 41108
all 41109
+ 15928 1
= 41111 127
imp 41112 89
all 41113
imp 41114 89
+ 15928 17
+ 41116 1
= 41117 150
imp 41118 89
all 41119
imp 41120 89
imp 123 41121
imp 41115 41122
all 41123
all 41124
spec 159 739 3262
spec 41125 739 41126
spec 41110 279 41127
spec 41095 732 41128
spec 107 739 3262
mp 41083 41129 41130
mp 738 41131 3262
mp 41046 41078 41132
mp 41025 41040 41133
+ 2741 1
= 41135 40803
imp 41136 89
all 41137
imp 41138 89
= 41017 2741
imp 41140 89
all 41141
imp 41142 89
= 41031 40980
imp 41144 89
all 41145
imp 41146 89
+ 40980 1
= 41148 5
imp 41149 89
all 41150
imp 41151 89
imp 41152 41035
imp 41147 41153
+ 40997 965
+ 41155 1
= 41156 17
imp 41157 89
all 41158
imp 41159 89
= 41156 5
imp 41161 89
all 41162
imp 41163 89
imp 123 41164
imp 41160 41165
all 41166
spec 140 41038 3262
spec 41167 742 41168
spec 41154 743 41169
* 734 183
+ 41171 1
= 41172 2741
imp 41173 89
all 41174
imp 41175 89
= 41017 41171
imp 41177 89
all 41178
imp 41179 89
* 963 279
= 41031 41181
imp 41182 89
all 41183
imp 41184 89
+ 41181 1
= 41186 5
imp 41187 89
all 41188
imp 41189 89
imp 41190 41035
imp 41185 41191
* 732 6
spec 41167 41193 41168
spec 41192 742 41194
= 41038 41193
= 41016 1
imp 41197 41035
spec 125 41038 3262
spec 41198 41193 41199
= 1 41171
mulS 732 5
law 41202
refl 41193
law 41204
subst 41201 41193 41038 41203 41205
mp 41196 41200 41206
mp 41180 41195 41207
= 41186 5414
imp 41209 89
all 41210
imp 41211 89
imp 1636 41212
imp 14873 41213
= 1449 965
imp 41215 89
all 41216
imp 41217 89
+ 7114 1
= 41219 982
imp 41220 89
all 41221
imp 41222 89
imp 123 41223
imp 41218 41224
all 41225
= 1436 127
imp 41227 89
all 41228
imp 41229 89
* 1435 17
+ 41231 1
= 41232 163
imp 41233 89
all 41234
imp 41235 89
imp 123 41236
imp 41230 41237
all 41238
all 41239
spec 172 732 3262
spec 41240 732 41241
spec 41226 6 41242
spec 41214 1 41243
mp 14869 41244 14907
mp 201 41245 3262
mp 41176 41208 41246
mp 41143 41170 41247
= 743 743
spec 41137 17 3262
mp 41249 41250 40901
intro 41251
mp 41139 41248 41252
mp 41021 41134 41253
mp 40976 41015 41254
= 743 740
= 40803 1
imp 41257 40990
spec 125 743 3262
spec 41258 740 41259
= 1 40789
refl 740
law 41262
subst 41261 740 308 3262 41263
subst 41257 308 740 41264 3262
mp 41256 41260 41265
mp 40972 41255 41266
mp 40966 40967 41267
intro 41268
imp 219 89
spec 730 1 3262
spec 729 5 41271
mp 41270 41272 3262
mp 201 41269 41273
intro 41274
dne 41275
intro 41276
intro 41277
intro 41278
gen 41279
gen 41280
gen 41281
gen 41282
gen 41283
gen 41284
mp 753 40960 41285
intro 41286
imp 13905 89
spec 225 1 3262
spec 224 5 41289
mp 219 41290 15105
imp 1487 136
spec 125 5 3262
spec 41292 1 41293
subst 13905 1 5 3262 13925
mp 119 41294 41295
mp 123 3262 41296
intro 41297
mp 41288 41291 41298
intro 41299
gen 41300
gen 41301
mp 731 41287 41302
intro 41303
+ 5 494
= 41305 142
spec 29262 494 3262
* 5 303
+ 17 41308
= 41309 1
spec 12080 494 12081
subst 41310 495 142 40754 41311
mp 41306 41307 41312
intro 41313
mp 29264 3262 41314
intro 41315
gen 41316
mp 498 40749 41317
intro 41318
dne 41319
intro 41320
gen 41321
gen 41322
gen 41323
gen 41324
mp 728 41304 41325
intro 41326
* 39197 1
* 38572 17
s 41329
= 41328 41330
imp 41331 89
all 41332
imp 41333 89
imp 1862 41334
all 41335
imp 41336 89
all 41337
imp 219 544
imp 407 41339
all 41340
* 6 285
s 41342
* 41343 1
* 287 17
s 41345
= 41344 41346
imp 41347 89
all 41348
imp 41349 89
imp 599 41350
all 41351
imp 41352 89
all 41353
imp 41354 89
imp 41341 41355
imp 536 41356
spec 616 17 3262
spec 41357 5 41358
mp 666 41359 3262
mp 673 41360 3262
+ 38577 127
= 5 41362
imp 41363 89
all 41364
imp 41365 89
imp 41366 89
imp 40624 41367
imp 41368 89
imp 856 39799
imp 841 41370
all 41371
all 41372
imp 41373 89
imp 41369 41374
imp 41375 89
imp 41376 89
all 41377
imp 41378 89
s 40751
* 302 308
+ 41381 17
* 41380 41382
+ 308 41383
= 41384 635
imp 41385 89
all 41386
imp 41387 89
imp 41388 89
imp 634 41389
imp 41390 89
* 40109 127
s 41392
* 40108 292
+ 41394 142
* 41393 41395
+ 292 41396
= 41397 692
imp 41398 89
all 41399
imp 41400 89
imp 41401 89
imp 690 41402
imp 41403 89
imp 699 41404
imp 684 41405
all 41406
all 41407
imp 41408 89
imp 41391 41409
imp 41410 89
s 485
* 479 142
+ 41413 5
* 41412 41414
+ 142 41415
spec 41377 41416 3262
= 25 302
imp 41418 89
all 41419
imp 41420 89
imp 136 15770
spec 190 5 3262
spec 41422 479 41423
= 143 302
imp 41425 89
all 41426
imp 41427 89
imp 18750 136
imp 30144 41429
spec 32966 127 32967
spec 41430 479 41431
mp 4386 41432 3262
+ 15447 1
= 41434 302
imp 41435 89
all 41436
imp 41437 89
= 143 15447
imp 41439 89
all 41440
imp 41441 89
= 5609 11688
imp 41443 89
all 41444
imp 41445 89
+ 11688 1
= 41447 5
imp 41448 89
all 41449
imp 41450 89
imp 41451 18750
imp 41446 41452
= 3176 17
imp 41454 89
all 41455
imp 41456 89
imp 123 18754
imp 41457 41458
all 41459
spec 140 127 3262
spec 41460 248 41461
spec 41453 479 41462
= 127 248
spec 31816 248 31817
= 1 15447
spec 56 127 3262
refl 248
law 41468
subst 41466 248 127 41467 41469
mp 41464 41465 41470
mp 41442 41463 41471
= 41447 739
imp 41473 89
all 41474
imp 41475 89
imp 18750 41476
imp 30104 41477
= 263 734
imp 41479 89
all 41480
imp 41481 89
+ 14605 1
= 41483 2741
imp 41484 89
all 41485
imp 41486 89
imp 123 41487
imp 41482 41488
all 41489
= 41483 163
imp 41491 89
all 41492
imp 41493 89
imp 123 41494
imp 666 41495
all 41496
all 41497
spec 172 51 3262
spec 41498 183 41499
spec 41490 127 41500
spec 41478 127 41501
spec 398 17 3262
mp 30100 41502 41503
spec 107 127 3262
mp 34401 41504 41505
mp 41438 41472 41506
mp 41428 41433 41507
mp 41421 41424 41508
mp 634 3262 41509
* 1 41414
+ 41511 142
* 41512 480
+ 41513 5
= 41416 41514
spec 41386 41512 3262
s 643
* 41517 41382
+ 308 41518
* 1 41382
+ 41520 308
* 41521 303
+ 41522 17
= 41519 41523
s 40625
* 38571 285
+ 41526 5
* 41525 41527
+ 285 41528
* 1 41527
+ 41530 285
* 41531 38572
+ 41532 5
= 41529 41533
all 41534
s 40644
* 40108 17
+ 41537 5
* 41536 41538
+ 17 41539
* 1 41538
+ 41541 17
* 41542 40109
+ 41543 5
= 41540 41544
all 41545
all 41546
spec 629 479 3262
spec 41547 142 41548
spec 41535 5 41549
spec 41524 1 41550
mp 41515 41516 41551
intro 41552
mp 41388 41510 41553
intro 41554
mp 41391 3262 41555
= 40691 41396
imp 41557 89
all 41558
imp 41559 89
* 37961 1
= 41561 5
imp 41562 89
all 41563
imp 41564 89
= 26876 37967
imp 41566 89
all 41567
imp 41568 89
imp 41569 89
imp 37965 41570
imp 41571 89
imp 41565 41572
imp 37974 41573
+ 41526 127
* 41330 41575
= 184 39450
imp 41577 89
all 41578
imp 41579 89
+ 39455 17
= 318 41581
imp 41582 89
all 41583
imp 41584 89
imp 41585 89
imp 41580 41586
imp 41587 89
* 39450 1
= 41589 5
imp 41590 89
all 41591
imp 41592 89
+ 318 5
= 41594 41581
imp 41595 89
all 41596
imp 41597 89
imp 41598 89
imp 41580 41599
imp 41600 89
imp 41593 41601
imp 41588 41602
all 41603
* 35744 1
= 41605 5
imp 41606 89
all 41607
imp 41608 89
+ 914 5
= 41610 35750
imp 41611 89
all 41612
imp 41613 89
imp 41614 89
imp 35748 41615
imp 41616 89
imp 41609 41617
imp 35757 41618
all 41619
all 41620
+ 921 5
= 41622 635
imp 41623 89
all 41624
imp 41625 89
imp 41626 89
imp 634 41627
imp 41628 89
imp 647 41629
imp 38919 41630
all 41631
all 41632
all 41633
spec 661 285 3262
spec 41634 308 41635
spec 41621 5 41636
spec 41604 1 41637
spec 41574 41576 41638
mp 699 41639 3262
= 40691 41393
imp 41641 89
all 41642
imp 41643 89
* 963 292
s 41645
* 41646 142
s 41647
= 41561 41648
imp 41649 89
all 41650
imp 41651 89
* 41648 5
= 41561 41653
imp 41654 89
all 41655
imp 41656 89
imp 41652 41657
= 41589 17
imp 41659 89
all 41660
imp 41661 89
= 41589 69
imp 41663 89
all 41664
imp 41665 89
imp 41662 41666
all 41667
spec 427 39197 3262
spec 41668 41330 41669
spec 41658 41575 41670
* 38984 1
= 41672 41648
imp 41673 89
all 41674
imp 41675 89
imp 29715 41676
spec 41677 5 3262
mp 684 41678 3262
mp 41644 41671 41679
mp 41560 41640 41680
intro 41681
intro 41682
gen 41683
gen 41684
mp 41408 41556 41685
intro 41686
mp 41411 41417 41687
intro 41688
mp 41379 3262 41689
intro 41690
gen 41691
mp 41338 41361 41692
intro 41693
dne 41694
intro 41695
intro 41696
intro 41697
gen 41698
gen 41699
gen 41700
gen 41701
mp 723 41327 41702
intro 41703
mp 634 3262 3262
intro 41705
intro 41706
mp 641 3262 41707
intro 41708
dne 41709
mp 634 3262 41710
mp 639 3262 3262
intro 41712
intro 41713
mp 641 3262 41714
intro 41715
dne 41716
= 13176 41362
imp 41718 89
all 41719
imp 41720 89
= 40625 17
imp 41722 89
all 41723
+ 292 127
+ 40114 142
= 41725 41726
imp 41727 89
all 41728
imp 41729 89
* 8 38572
+ 41731 127
= 13176 41732
spec 41728 8 3262
* 18 40109
+ 41735 142
= 13485 41736
* 5 38572
+ 41738 127
subst 5067 285 41739 3262 5069
* 17 40109
+ 41741 142
+ 41742 1
= 41743 41736
* 40109 5
= 1 41745
refl 40625
law 41747
subst 41746 40625 17 3262 41748
subst 1676 17 40625 41749 7295
+ 41742 41745
= 41751 1
* 1 12814
* 5 12814
+ 1419 127
+ 41754 41755
+ 5 41756
+ 12500 41757
+ 41753 41758
+ 1 41759
= 1 41736
= 41736 1
+ 41754 1419
+ 5 41763
+ 12500 41764
+ 41753 41765
+ 1 41766
+ 41767 127
* 5 28862
* 17 28862
+ 41770 12646
+ 17 41771
+ 1274 41772
+ 41769 41773
+ 5 41774
+ 41775 142
= 41776 1
+ 41766 127
+ 1 41778
+ 41774 142
+ 5 41780
= 41781 8
= 41780 1
+ 41765 127
+ 41753 41784
+ 41773 142
+ 41769 41786
+ 41769 1
= 41787 41788
= 41786 1
+ 41764 127
+ 12500 41791
+ 41772 142
+ 1274 41793
= 41794 12887
= 41793 1
+ 41763 127
+ 5 41797
+ 41771 142
+ 17 41799
= 41800 25
+ 41771 1
+ 41770 12920
= 41802 41803
* 285 292
* 127 41805
+ 41806 5
+ 41807 1
+ 41806 8
= 41808 41809
all 41810
spec 23 41754 3262
spec 41811 1419 41812
spec 41804 127 41813
refl 41798
law 41815
subst 41801 41797 41756 41814 41816
+ 41772 1
+ 17 41802
= 41818 41819
+ 127 8
= 174 41821
all 41822
spec 23 5 3262
spec 41823 41763 41824
spec 41820 127 41825
subst 41796 41798 41757 41817 41826
refl 41792
law 41828
subst 41795 41791 41757 41827 41829
+ 41773 1
+ 1274 41818
= 41831 41832
spec 13480 41764 13481
spec 41833 127 41834
subst 41790 41792 41758 41830 41835
refl 41785
law 41837
subst 41789 41784 41758 41836 41838
+ 41774 1
+ 41769 41831
= 41840 41841
* 17 41805
+ 41843 5
+ 41844 1
+ 41843 8
= 41845 41846
all 41847
spec 23 41753 3262
spec 41848 41765 41849
spec 41842 127 41850
subst 41783 41785 41759 41839 41851
refl 41779
law 41853
subst 41782 41778 41759 41852 41854
+ 41775 1
+ 5 41840
= 41856 41857
spec 23 1 3262
spec 22 41766 41859
spec 41858 127 41860
subst 41777 41779 41760 41855 41861
= 41736 12622
= 41735 1
+ 12814 308
+ 51 41865
* 13 41866
+ 28862 285
+ 51 41868
* 31663 41869
= 41870 1
+ 41753 12500
+ 1 41872
+ 41873 41764
+ 41769 1274
+ 5 41875
+ 41876 41772
= 41877 1
+ 41872 41764
+ 1 41879
+ 41875 41772
+ 5 41881
= 41882 8
+ 41875 1
+ 41769 12887
= 41884 41885
spec 41848 12500 41849
spec 41886 41764 41887
refl 41880
law 41889
subst 41883 41879 41766 41888 41890
+ 41876 1
+ 5 41884
= 41892 41893
spec 22 41872 41859
spec 41894 41764 41895
subst 41878 41880 41767 41891 41896
* 1 41866
* 5 41866
+ 41898 41899
* 5 41869
* 17 41869
+ 41901 41902
= 41903 1
+ 41873 41899
+ 41876 41902
= 41906 41892
= 41902 1
* 5 41865
+ 14277 41909
* 17 41868
+ 14279 41911
= 41912 1
+ 5 41909
+ 17 41911
= 41915 25
+ 28862 1
* 17 41917
+ 41770 70
= 41918 41919
spec 21428 12814 21429
spec 41920 308 41921
refl 41914
law 41923
subst 41916 41909 41763 41922 41924
+ 1 41911
= 41912 41926
refl 41910
law 41928
subst 41927 14277 5 14278 41929
subst 41913 41914 41764 41925 41930
spec 34543 41865 34544
subst 41908 41910 41764 41931 41932
refl 41905
law 41934
subst 41907 41899 41764 41933 41935
+ 1 41902
= 41903 41937
= 41901 1
* 1 41865
+ 52 41940
* 5 41868
+ 14277 41942
= 41943 1
+ 1 41940
+ 5 41942
= 41946 8
* 5 41917
+ 41769 59
= 41948 41949
spec 74 1 3262
spec 73 12814 41951
spec 41950 308 41952
refl 41945
law 41954
subst 41947 41940 41872 41953 41955
+ 1 41942
= 41943 41957
refl 41941
law 41959
subst 41958 52 1 34898 41960
subst 41944 41945 41873 41956 41961
* 5 263
+ 14277 59
= 41963 41964
spec 73 51 41951
spec 41965 41865 41966
subst 41939 41941 41873 41962 41967
refl 41900
law 41969
subst 41938 41898 41873 41968 41970
subst 41904 41905 41874 41936 41971
* 31663 1
+ 59 70
= 41973 41974
spec 80 1 3262
spec 79 5 41976
spec 41975 41866 41977
subst 41871 41900 41874 41972 41978
subst 41871 41874 41767 41897 41979
* 13 38572
* 31663 40109
= 41982 41973
= 40109 1
+ 41865 51
+ 41868 51
= 41986 1
+ 12814 24740
+ 28862 263
+ 51 41917
= 41989 41990
+ 41805 8
+ 41805 1
+ 5 41993
= 41992 41994
all 41995
spec 34 12814 3262
spec 41996 51 41997
spec 41991 308 41998
+ 12814 20936
+ 28862 2418
= 42001 41917
spec 31335 51 31336
refl 42000
law 42004
subst 42002 20936 24740 42003 42005
+ 41868 1
+ 28862 3176
= 42007 42008
+ 41805 5
+ 42010 1
= 42011 41992
all 42012
spec 23 12814 3262
spec 42013 308 42014
spec 42009 51 42015
subst 41987 42000 41988 42006 42016
subst 41987 41988 41866 41999 42017
s 41865
= 1 41986
+ 41865 0
s 42021
+ 41868 0
s 42023
= 42024 208
add0 41865
law 42026
refl 42022
law 42028
subst 42025 42021 41865 42027 42029
addS 41865 0
law 42031
subst 41987 42022 42019 42030 42032
refl 41985
law 42034
subst 42020 41985 42019 42033 42035
= 40109 208
= 40108 1
* 24738 308
* 24740 285
= 42040 1
+ 308 12814
spec 31335 12814 31336
+ 11688 12814
+ 11691 28862
+ 1 28862
= 42045 42046
refl 42044
law 42048
subst 42047 11688 308 11703 42049
* 24740 1
+ 55 1275
= 42051 42052
spec 11714 142 11715
spec 42053 308 42054
subst 42041 42044 42042 42050 42055
subst 42041 42042 41865 42043 42056
= 40108 1278
refl 38571
law 42059
subst 42058 732 24738 24799 42060
subst 42038 42039 41865 42057 42061
refl 38572
law 42063
subst 42037 38571 41865 42062 42064
subst 41984 42019 41985 42036 42065
subst 41984 41985 41866 42018 42066
refl 41981
law 42068
subst 41983 38572 41866 42067 42069
= 41735 40114
refl 41731
law 42072
subst 42071 8 13 31685 42073
subst 41864 41981 41867 42070 42074
subst 41864 41867 41767 41980 42075
refl 41732
law 42077
subst 41863 41731 41767 42076 42078
subst 41762 41768 41760 41862 42079
subst 41761 41732 41760 42080 42078
+ 41757 41873
+ 12646 142
+ 41770 42083
+ 17 42084
+ 42085 41876
= 42086 1
+ 12500 41756
+ 41753 42088
+ 1 42089
+ 5 42090
+ 1274 42084
+ 41769 42092
+ 5 42093
+ 17 42094
= 42095 1
+ 5 42089
+ 1 42097
+ 17 42093
+ 5 42099
= 42100 8
= 42099 1
+ 5 42088
+ 41753 42103
+ 17 42092
+ 41769 42105
= 42106 41788
+ 17 12887
+ 1274 25
= 42108 42109
+ 5 128
= 41821 42111
all 42112
spec 34 5 3262
spec 42113 12500 42114
spec 42110 41756 42115
refl 42104
law 42117
subst 42107 42103 41758 42116 42118
+ 17 41788
+ 41769 25
= 42120 42121
spec 42113 41753 42114
spec 42122 42088 42123
subst 42102 42104 41759 42119 42124
refl 42098
law 42126
subst 42101 42097 41759 42125 42127
spec 42113 1 42114
spec 32 42089 42129
subst 42096 42098 41760 42128 42130
+ 41756 41873
+ 5 42132
+ 42084 41876
+ 17 42134
= 42135 25
= 42134 1
+ 12500 41755
+ 41753 42138
+ 1 42139
+ 41754 42140
+ 1274 42083
+ 41769 42142
+ 5 42143
+ 41770 42144
= 42145 1
+ 41754 42139
+ 1 42147
+ 41770 42143
+ 5 42149
= 42150 8
= 42149 1
+ 41754 42138
+ 41753 42153
+ 41770 42142
+ 41769 42155
= 42156 41788
+ 41770 12887
+ 41770 1
+ 1274 42159
= 42158 42160
+ 41806 1
+ 5 42162
= 41809 42163
all 42164
spec 34 41754 3262
spec 42165 12500 42166
spec 42161 41755 42167
refl 42154
law 42169
subst 42157 42153 42088 42168 42170
+ 41770 41788
+ 41769 42159
= 42172 42173
spec 42165 41753 42166
spec 42174 42138 42175
subst 42152 42154 42089 42171 42176
refl 42148
law 42178
subst 42151 42147 42089 42177 42179
+ 41770 8
+ 5 42159
= 42181 42182
spec 42165 1 42166
spec 42183 42139 42184
subst 42146 42148 42090 42180 42185
+ 41755 41873
+ 41754 42187
+ 42083 41876
+ 41770 42189
= 42190 42159
= 42189 1
+ 41753 12568
+ 1 42193
+ 1419 42194
+ 41769 12570
+ 5 42196
+ 12646 42197
= 42198 1
+ 1419 42193
+ 1 42200
+ 12646 42196
+ 5 42202
= 42203 8
= 42202 1
+ 1419 12568
+ 41753 42206
+ 12646 12570
+ 41769 42208
= 42209 41788
+ 12646 12887
+ 1274 12920
= 42211 42212
+ 12690 1
+ 5 42214
= 13512 42215
all 42216
spec 34 1419 3262
spec 42217 12500 42218
spec 42213 127 42219
refl 42207
law 42221
subst 42210 42206 42138 42220 42222
+ 12646 41788
+ 41769 12920
= 42224 42225
spec 42217 41753 42218
spec 42226 12568 42227
subst 42205 42207 42139 42223 42228
refl 42201
law 42230
subst 42204 42200 42139 42229 42231
+ 12646 8
+ 5 12920
= 42233 42234
spec 42217 1 42218
spec 42235 42193 42236
subst 42199 42201 42140 42232 42237
+ 127 41873
+ 1419 42239
+ 142 41876
+ 12646 42241
= 42242 12920
= 42241 1
+ 127 41872
+ 1 42245
+ 142 41875
+ 5 42247
= 42248 8
= 42247 1
+ 41753 12621
+ 41769 13347
= 42252 41788
refl 42251
law 42254
subst 42253 12621 12568 12625 42255
+ 142 41788
+ 41769 143
= 42257 42258
+ 308 8
+ 5 5609
= 42260 42261
all 42262
spec 34 127 3262
spec 42263 41753 42264
spec 42259 12500 42265
subst 42250 42251 42193 42256 42266
refl 42246
law 42268
subst 42249 42245 42193 42267 42269
spec 42263 1 42264
spec 13341 41872 42271
subst 42244 42246 42194 42270 42272
refl 42240
law 42274
subst 42243 42239 42194 42273 42275
+ 42083 1
+ 12646 143
= 42277 42278
spec 13514 127 13515
spec 42279 41873 42280
subst 42192 42240 42195 42276 42281
subst 42192 42195 42140 42238 42282
refl 42188
law 42284
subst 42191 42187 42140 42283 42285
+ 42084 1
+ 41770 42277
= 42287 42288
spec 41811 41755 41812
spec 42289 41873 42290
subst 42137 42188 42141 42286 42291
subst 42137 42141 42090 42186 42292
refl 42133
law 42294
subst 42136 42132 42090 42293 42295
+ 42085 1
+ 17 42287
= 42297 42298
spec 41823 41756 41824
spec 42299 41873 42300
subst 42087 42133 42091 42296 42301
subst 42087 42091 41760 42131 42302
+ 41757 40625
+ 42085 41745
= 42305 42297
= 41745 1
* 41866 1
* 41869 5
= 42309 1
* 41865 1
+ 55 42311
* 41868 5
+ 264 42313
= 42314 1
+ 1 42311
+ 5 42313
= 42317 8
= 42313 1
+ 29039 1275
* 28862 5
+ 42321 2935
= 42322 1
+ 41753 1275
+ 41769 2935
= 42325 41788
refl 42324
law 42327
subst 42326 1275 12500 12539 42328
= 42322 13456
= 42321 1
* 142 12500
* 308 1274
= 42333 1
* 5111 308
* 1419 1
* 5 1275
= 42336 42337
spec 85 142 5105
spec 42338 308 42339
* 1800 308
* 1767 285
= 42342 1278
spec 12660 1 12661
refl 42341
law 42345
subst 42343 1800 5111 42344 42346
= 1 42342
spec 29132 1 29133
spec 9987 308 42349
subst 42348 42341 42332 42350 42346
subst 42334 42341 42335 42347 42351
subst 42334 42335 41753 42340 42352
* 308 2935
= 42354 1275
refl 29040
law 42356
subst 42355 1275 12500 12539 42357
* 28862 1
* 308 2488
= 42359 42360
spec 29132 308 29133
spec 42361 1 42362
subst 42331 29040 42332 42358 42363
subst 42331 42332 41753 42353 42364
refl 42320
law 42366
subst 42330 29039 41753 42365 42367
subst 42323 42324 41872 42329 42368
* 41868 1
+ 42359 2488
= 42370 42371
* 42010 1
* 41805 1
+ 42374 59
= 42373 42375
all 42376
spec 80 12814 3262
spec 42377 308 42378
spec 42372 1 42379
subst 42319 42320 41872 42369 42380
refl 42316
law 42382
subst 42318 42311 41872 42381 42383
+ 1 42313
= 42314 42385
spec 56 1 3262
refl 42312
law 42388
subst 42386 55 1 42387 42389
subst 42315 42316 41873 42384 42390
* 41869 1
+ 55 42370
= 42392 42393
spec 11714 41865 11715
spec 42394 1 42395
subst 42310 42312 41873 42391 42396
= 41745 64
subst 42398 38572 41866 42067 41748
subst 42307 42308 41873 42397 42399
refl 42304
law 42401
subst 42306 40625 41873 42400 42402
+ 1 41745
= 41751 42404
= 41742 1
= 41742 12622
= 41741 1
= 41741 70
refl 41738
law 42410
subst 42409 38572 41866 42067 42411
subst 42408 41899 41764 41933 42412
refl 41739
law 42414
subst 42407 41738 41764 42413 42415
subst 42406 41791 41757 41827 42416
+ 41739 40625
refl 42418
law 42419
subst 42405 41739 41757 42417 42420
subst 41752 42304 42082 42403 42421
subst 41752 42082 41760 42303 42422
subst 41752 41760 41732 42081 42423
subst 41744 40625 17 41750 42424
subst 41737 41739 285 41740 42425
mp 41733 41734 42426
intro 42427
mp 41730 3262 42428
intro 42429
gen 42430
mp 41724 3262 42431
intro 42432
dne 42433
mp 41721 3262 42434
intro 42435
gen 42436
mp 638 41717 42437
intro 42438
dne 42439
mp 652 41711 42440
intro 42441
intro 42442
intro 42443
gen 42444
gen 42445
gen 42446
gen 42447
gen 42448
mp 662 41704 42449
intro 42450
* 824 1895
+ 127 42452
= 42453 1
+ 17 2034
+ 5 42455
+ 21047 42456
+ 21724 42457
+ 21175 42458
+ 64 42459
* 5 1895
+ 42461 127
* 42462 732
+ 42463 17
= 1 42464
= 42464 1
+ 21047 42455
+ 21724 42467
+ 21175 42468
+ 64 42469
+ 42470 5
+ 127 12487
+ 21063 42472
+ 21726 42473
+ 21182 42474
+ 12732 42475
+ 42476 17
= 42477 1
+ 42469 5
+ 64 42479
+ 42475 17
+ 12732 42481
+ 12732 1
= 42482 42483
= 42481 1
+ 42468 5
+ 21175 42486
+ 42474 17
+ 21182 42488
= 42489 21284
= 42488 1
+ 42467 5
+ 21724 42492
+ 42473 17
+ 21726 42494
+ 21726 1
= 42495 42496
= 42494 1
+ 42455 5
+ 21047 42499
+ 42472 17
+ 21063 42501
+ 21063 1
= 42502 42503
= 42501 1
+ 5 2034
+ 17 42506
+ 127 25
+ 17 128
= 42508 42509
spec 13342 5 13343
spec 42510 2034 42511
+ 2034 5
+ 17 42513
+ 12487 17
+ 127 42515
= 42516 128
spec 12490 5 12491
refl 42514
law 42519
subst 42517 42513 42506 42518 42520
+ 42472 1
+ 127 12488
= 42522 42523
spec 13359 2034 13360
spec 42524 5 42525
subst 42505 42514 42507 42521 42526
subst 42505 42507 42456 42512 42527
refl 42500
law 42529
subst 42504 42499 42456 42528 42530
+ 42473 1
+ 21063 42522
= 42532 42533
+ 21080 5
+ 42535 1
+ 21080 8
= 42536 42537
all 42538
spec 23 21047 3262
spec 42539 42455 42540
spec 42534 5 42541
subst 42498 42500 42457 42531 42542
refl 42493
law 42544
subst 42497 42492 42457 42543 42545
+ 42474 1
+ 21726 42532
= 42547 42548
* 17 12814
+ 42550 5
+ 42551 1
+ 42550 8
= 42552 42553
all 42554
spec 23 21724 3262
spec 42555 42467 42556
spec 42549 5 42557
subst 42491 42493 42458 42546 42558
refl 42487
law 42560
subst 42490 42486 42458 42559 42561
+ 42475 1
+ 21182 42547
= 42563 42564
* 17 2599
+ 42566 5
+ 42567 1
+ 42566 8
= 42568 42569
all 42570
spec 23 21175 3262
spec 42571 42468 42572
spec 42565 5 42573
subst 42485 42487 42459 42562 42574
refl 42480
law 42576
subst 42484 42479 42459 42575 42577
+ 42476 1
+ 12732 42563
= 42579 42580
+ 42513 1
+ 2034 8
= 42582 42583
all 42584
spec 23 64 3262
spec 42585 42469 42586
spec 42581 5 42587
subst 42478 42480 42460 42578 42588
= 42464 42
= 42463 1
+ 21724 17
+ 64 42592
* 42593 22248
+ 21726 127
+ 12732 42595
* 42596 24738
= 42597 1
+ 64 21175
+ 42599 42468
+ 12732 21182
+ 42601 1
+ 12732 21284
= 42602 42603
spec 42585 21175 42586
spec 42604 42468 42605
* 64 22248
* 42592 22248
+ 42607 42608
* 12732 24738
* 42595 24738
+ 42610 42611
= 42612 1
+ 42599 42608
+ 42601 42611
= 42615 42602
= 42611 1
+ 21724 21047
+ 42618 42455
+ 21726 21063
+ 42620 1
+ 21726 42503
= 42621 42622
spec 42555 21047 42556
spec 42623 42455 42624
* 21724 22248
* 17 22248
+ 42626 42627
* 21726 24738
* 127 24738
+ 42629 42630
= 42631 1
+ 42618 42627
+ 42620 42630
= 42634 42621
= 42630 1
+ 14279 2034
+ 22252 12487
= 42638 12489
refl 42637
law 42640
subst 42639 14279 17 22256 42641
spec 22262 127 22263
subst 42636 42637 42455 42642 42643
refl 42633
law 42645
subst 42635 42627 42455 42644 42646
+ 1 42630
= 42631 42648
= 42629 1
* 21724 51
* 21724 127
+ 42651 42652
* 21726 51
* 21726 142
+ 42654 42655
= 42656 1
+ 21724 42652
+ 21726 42655
= 42659 42496
= 42655 1
* 2034 127
* 1 42662
* 12487 142
* 5 42664
= 42665 59
spec 21771 127 21772
refl 42663
law 42668
subst 42666 42662 21036 42667 42669
* 21726 1
* 5 21769
= 42671 42672
spec 85 2034 5105
spec 42673 127 42674
subst 42661 42663 21047 42670 42675
refl 42658
law 42677
subst 42660 42652 21047 42676 42678
+ 1 42655
= 42656 42680
spec 53 21724 3262
refl 42653
law 42683
subst 42681 42651 21724 42682 42684
subst 42657 42658 42618 42679 42685
* 21726 263
+ 42654 42671
= 42687 42688
* 42550 8
* 42550 5
* 42550 1
+ 42691 42692
= 42690 42693
all 42694
spec 74 21724 3262
spec 42695 51 42696
spec 42689 127 42697
subst 42650 42653 42618 42686 42698
refl 42628
law 42700
subst 42649 42626 42618 42699 42701
subst 42632 42633 42619 42647 42702
* 42595 1
+ 42671 416
= 42704 42705
* 42551 1
+ 42692 59
= 42707 42708
all 42709
spec 80 21724 3262
spec 42710 17 42711
spec 42706 22248 42712
subst 42617 42628 42619 42703 42713
subst 42617 42619 42468 42625 42714
refl 42614
law 42716
subst 42616 42608 42468 42715 42717
+ 1 42611
= 42612 42719
= 42610 1
* 64 51
+ 42722 21398
* 12732 51
* 12732 142
+ 42724 42725
= 42726 1
+ 64 21398
+ 12732 42725
= 42729 42483
refl 42728
law 42731
subst 42730 21398 21175 21403 42732
+ 1 42725
= 42726 42734
spec 53 64 3262
refl 42723
law 42737
subst 42735 42722 64 42736 42738
subst 42727 42728 42599 42733 42739
* 12732 263
+ 42724 21399
= 42741 42742
* 2034 8
+ 21788 12734
= 42744 42745
all 42746
spec 74 64 3262
spec 42747 51 42748
spec 42743 127 42749
subst 42721 42723 42599 42740 42750
refl 42609
law 42752
subst 42720 42607 42599 42751 42753
subst 42613 42614 42600 42718 42754
* 42596 1
+ 21399 42704
= 42756 42757
* 42513 1
+ 12734 59
= 42759 42760
all 42761
spec 80 64 3262
spec 42762 42592 42763
spec 42758 22248 42764
subst 42598 42609 42600 42755 42765
subst 42598 42600 42470 42606 42766
* 42593 279
* 42596 732
= 42769 42756
= 732 1
spec 12623 51 12624
= 1 24779
= 24779 1
s 29661
= 24784 208
refl 42775
law 42777
subst 42776 29661 127 29663 42778
addS 127 0
law 42780
subst 42774 42775 279 42779 42781
refl 20695
law 42783
subst 42773 20695 279 42782 42784
subst 42771 20695 22248 42772 42785
refl 42768
law 42787
subst 42770 279 22248 42786 42788
* 1 732
= 42463 42790
= 42462 1
+ 64 21724
+ 42793 17
+ 12732 21726
+ 42795 1
+ 12732 42496
= 42796 42797
spec 42585 21724 42586
spec 42798 17 42799
= 42462 13485
= 42461 1
* 1 42506
* 5 25
+ 12732 59
= 42804 42805
spec 73 5 41951
spec 42806 2034 42807
= 42461 59
= 1895 1
= 1895 42
refl 619
law 42812
subst 42811 525 2034 12561 42813
subst 42810 42513 42506 42518 42814
refl 622
law 42816
subst 42809 619 42506 42815 42817
subst 42802 42803 42793 42808 42818
refl 623
law 42820
subst 42801 622 42793 42819 42821
subst 42792 42794 42593 42800 42822
refl 624
law 42824
subst 42791 623 42593 42823 42825
subst 42591 42768 42594 42789 42826
subst 42591 42594 42470 42767 42827
refl 625
law 42829
subst 42590 624 42470 42828 42830
subst 42466 42471 42460 42589 42831
subst 42465 625 42460 42832 42830
+ 21047 42506
+ 21724 42834
+ 21175 42835
+ 64 42836
+ 17 42837
+ 17 12487
+ 21063 42839
+ 21726 42840
+ 21182 42841
+ 12732 42842
+ 127 42843
= 42844 1
+ 17 42836
+ 64 42846
+ 127 42842
+ 12732 42848
= 42849 42483
= 42848 1
+ 17 42835
+ 21175 42852
+ 127 42841
+ 21182 42854
= 42855 21284
= 42854 1
+ 17 42834
+ 21724 42858
+ 127 42840
+ 21726 42860
= 42861 42496
= 42860 1
+ 21047 42507
+ 127 42839
+ 21063 42865
= 42866 42503
refl 42864
law 42868
subst 42867 42507 42456 42512 42869
+ 127 42503
+ 21063 128
= 42871 42872
spec 13342 21047 13343
spec 42873 42506 42874
subst 42863 42864 42457 42870 42875
refl 42859
law 42877
subst 42862 42858 42457 42876 42878
+ 127 42496
+ 21726 128
= 42880 42881
spec 13342 21724 13343
spec 42882 42834 42883
subst 42857 42859 42458 42879 42884
refl 42853
law 42886
subst 42856 42852 42458 42885 42887
+ 127 21284
+ 21182 128
= 42889 42890
spec 13342 21175 13343
spec 42891 42835 42892
subst 42851 42853 42459 42888 42893
refl 42847
law 42895
subst 42850 42846 42459 42894 42896
+ 127 42483
+ 12732 128
= 42898 42899
spec 13342 64 13343
spec 42900 42836 42901
subst 42845 42847 42460 42897 42902
= 42453 128
= 42452 1
+ 1 2375
+ 51 42906
* 42907 42506
+ 5 5087
+ 51 42909
* 42910 42839
= 42911 1
+ 21175 42618
+ 64 42913
+ 42506 42914
+ 21182 42620
+ 12732 42916
+ 42839 42917
= 42918 1
+ 21047 2034
+ 21724 42920
+ 21175 42921
+ 64 42922
+ 5 42923
+ 21063 12487
+ 21726 42925
+ 21182 42926
+ 12732 42927
+ 17 42928
= 42929 1
+ 5 42922
+ 64 42931
+ 17 42927
+ 12732 42933
= 42934 42483
= 42933 1
+ 5 42921
+ 21175 42937
+ 17 42926
+ 21182 42939
= 42940 21284
= 42939 1
+ 5 42920
+ 21724 42943
+ 17 42925
+ 21726 42945
= 42946 42496
+ 17 42503
+ 21063 25
= 42948 42949
spec 42113 21047 42114
spec 42950 2034 42951
refl 42944
law 42953
subst 42947 42943 42834 42952 42954
+ 17 42496
+ 21726 25
= 42956 42957
spec 42113 21724 42114
spec 42958 42920 42959
subst 42942 42944 42835 42955 42960
refl 42938
law 42962
subst 42941 42937 42835 42961 42963
+ 17 21284
+ 21182 25
= 42965 42966
spec 42113 21175 42114
spec 42967 42921 42968
subst 42936 42938 42836 42964 42969
refl 42932
law 42971
subst 42935 42931 42836 42970 42972
+ 17 42483
+ 12732 25
= 42974 42975
spec 42113 64 42114
spec 42976 42922 42977
subst 42930 42932 42837 42973 42978
+ 2034 42914
+ 5 42980
+ 12487 42917
+ 17 42982
= 42983 25
= 42982 1
+ 2034 42913
+ 64 42986
+ 12487 42916
+ 12732 42988
= 42989 42483
= 42988 1
+ 2034 42618
+ 21175 42992
+ 12487 42620
+ 21182 42994
= 42995 21284
= 42994 1
+ 2034 21047
+ 21724 42998
+ 12487 21063
+ 21726 43000
= 43001 42496
spec 12490 21047 12491
refl 42999
law 43004
subst 43002 42998 42920 43003 43005
+ 12487 42496
+ 21726 12488
= 43007 43008
+ 12814 8
+ 12814 1
+ 5 43011
= 43010 43012
all 43013
spec 34 2034 3262
spec 43014 21724 43015
spec 43009 21047 43016
subst 42997 42999 42921 43006 43017
refl 42993
law 43019
subst 42996 42992 42921 43018 43020
+ 12487 21284
+ 21182 12488
= 43022 43023
spec 43014 21175 43015
spec 43024 42618 43025
subst 42991 42993 42922 43021 43026
refl 42987
law 43028
subst 42990 42986 42922 43027 43029
+ 12487 42483
+ 12732 12488
= 43031 43032
spec 43014 64 43015
spec 43033 42913 43034
subst 42985 42987 42923 43030 43035
refl 42981
law 43037
subst 42984 42980 42923 43036 43038
+ 42839 1
+ 17 12488
= 43040 43041
spec 41823 2034 41824
spec 43042 42914 43043
subst 42919 42981 42924 43039 43044
subst 42919 42924 42837 42979 43045
* 51 42506
* 42906 42506
+ 43047 43048
* 51 42839
* 42909 42839
+ 43050 43051
= 43052 1
+ 42506 43048
+ 42839 43051
= 43055 43040
= 43051 1
+ 21175 21047
+ 42793 43058
+ 21182 21063
+ 42795 43060
= 43061 1
+ 21724 43058
+ 64 43063
+ 21726 43060
+ 12732 43065
= 43066 42483
+ 21726 21284
+ 21182 42496
= 43068 43069
+ 42550 1
+ 5 43071
= 42553 43072
all 43073
spec 34 21724 3262
spec 43074 21175 43075
spec 43070 21047 43076
refl 43064
law 43078
subst 43067 43063 42913 43077 43079
spec 42798 43058 42799
subst 43062 43064 42914 43080 43081
* 2375 42506
+ 42803 43083
* 5 42839
* 5087 42839
+ 43085 43086
= 43087 1
+ 42793 43083
+ 42795 43086
= 43090 42796
= 43086 1
* 2375 2034
+ 21440 43093
* 5087 12487
+ 21443 43095
= 43096 1
+ 21175 43093
+ 21182 43095
= 43099 21284
= 43095 1
* 127 2034
* 1 43102
* 142 12487
* 5 43104
= 43105 59
= 43104 1
* 525 127
* 1894 142
= 43109 5111
refl 43108
law 43111
subst 43110 525 2034 12561 43112
= 1 43109
* 142 416
= 29079 43115
spec 9988 17 9989
spec 43116 127 43117
subst 43114 43108 43102 43118 43112
subst 43107 43108 42662 43113 43119
subst 43107 42662 21036 42667 43120
refl 43103
law 43122
subst 43106 43102 21036 43121 43123
spec 5144 2034 5145
subst 43101 43103 21047 43124 43125
refl 43098
law 43127
subst 43100 43093 21047 43126 43128
+ 1 43095
= 43096 43130
refl 43094
law 43132
subst 43131 21440 21175 21458 43133
subst 43097 43098 43058 43129 43134
* 5087 25
+ 21443 5142
= 43136 43137
spec 21499 5 21500
spec 43138 2034 43139
subst 43092 43094 43058 43135 43140
refl 43089
law 43142
subst 43091 43083 43058 43141 43143
+ 1 43086
= 43087 43145
refl 43084
law 43147
subst 43146 42803 42793 42808 43148
subst 43088 43089 43059 43144 43149
* 42909 1
+ 59 5142
= 43151 43152
spec 79 2375 41976
spec 43153 42506 43154
subst 43057 43084 43059 43150 43155
subst 43057 43059 42914 43082 43156
refl 43054
law 43158
subst 43056 43048 42914 43157 43159
+ 1 43051
= 43052 43161
= 43050 1
* 51 2034
+ 264 43164
* 51 12487
+ 14605 43166
= 43167 1
+ 5 43164
+ 17 43166
= 43170 25
spec 56 2034 3262
refl 43169
law 43173
subst 43171 43164 2034 43172 43174
+ 1 43166
= 43167 43176
spec 56 5 3262
refl 43165
law 43179
subst 43177 264 5 43178 43180
subst 43168 43169 42506 43175 43181
* 51 25
+ 14605 55
= 43183 43184
spec 22544 5 22545
spec 43185 2034 43186
subst 43163 43165 42506 43182 43187
refl 43049
law 43189
subst 43162 43047 42506 43188 43190
subst 43053 43054 42915 43160 43191
* 42910 1
+ 55 43151
= 43193 43194
spec 11714 42906 11715
spec 43195 42506 43196
subst 42912 43049 42915 43192 43197
subst 42912 42915 42837 43046 43198
* 42907 619
* 42910 1895
= 43201 43193
refl 43200
law 43203
subst 43202 619 42506 42815 43204
* 1 1895
= 42452 43206
= 824 1
+ 42906 51
+ 42909 51
= 43210 1
+ 51 2375
+ 1 43212
+ 5 263
= 43214 22441
spec 34 1 3262
spec 33 51 43216
spec 43215 2375 43217
+ 2375 51
+ 1 43219
+ 5087 51
+ 5 43221
= 43222 8
+ 1 5087
= 17914 43224
spec 15 2375 3262
spec 43225 51 43226
refl 43220
law 43228
subst 43223 43219 43212 43227 43229
+ 42909 1
+ 5 17914
= 43231 43232
spec 22 2375 41859
spec 43233 51 43234
subst 43211 43220 43213 43230 43235
subst 43211 43213 42907 43218 43236
s 42906
= 1 43210
+ 42906 0
s 43240
+ 42909 0
s 43242
= 43243 208
add0 42906
law 43245
refl 43241
law 43247
subst 43244 43240 42906 43246 43248
addS 42906 0
law 43250
subst 43211 43241 43238 43249 43251
refl 43209
law 43253
subst 43239 43209 43238 43252 43254
= 824 208
= 739 1
* 24738 5
= 43258 1
+ 264 1413
= 43260 1
+ 1 416
+ 5 1413
= 43263 8
refl 43262
law 43265
subst 43264 416 2375 5135 43266
= 43260 17904
refl 22554
law 43269
subst 43268 55 1 42387 43270
subst 43261 43262 42906 43267 43271
* 24738 1
+ 55 1800
= 43273 43274
spec 11714 127 11715
spec 43275 1 43276
subst 43259 22554 42906 43272 43277
= 739 64
refl 465
law 43280
subst 43279 279 22248 42786 43281
subst 43257 22553 42906 43278 43282
refl 618
law 43284
subst 43256 465 42906 43283 43285
subst 43208 43238 43209 43255 43286
subst 43208 43209 42907 43237 43287
refl 620
law 43289
subst 43207 618 42907 43288 43290
subst 42905 43200 42908 43205 43291
subst 42905 42908 42837 43199 43292
refl 621
law 43294
subst 42904 620 42837 43293 43295
subst 42454 42838 42460 42903 43296
subst 42454 42460 625 42833 43297
gen 43298
gen 43299
gen 43300
gen 43301
mp 630 42451 43302
intro 43303
imp 599 41334
all 43305
imp 43306 89
all 43307
imp 43308 89
imp 219 43309
all 43310
spec 43310 1 3262
mp 107 43312 34951
intro 43313
imp 464 41334
all 43315
imp 43316 89
all 43317
imp 43318 89
imp 555 43319
imp 43310 43320
all 43321
= 7 0
imp 43323 89
all 43324
imp 43325 89
imp 43326 608
all 43327
imp 43328 89
all 43329
imp 43330 89
imp 112 43331
ind 43310
s 30161
* 43334 1
* 480 0
s 43336
= 43335 43337
imp 43338 89
all 43339
imp 43340 89
imp 43326 43341
all 43342
spec 43329 0 3262
imp 112 201
imp 2525 43345
spec 16519 0 16520
spec 43346 1 43347
mp 43326 43348 3262
mp 112 43349 19957
mp 195 16498 43350
intro 43351
dne 43352
intro 43353
gen 43354
mp 43343 43344 43355
intro 43356
intro 43357
mp 43332 43333 43358
spec 33067 5 33069
mp 117 43360 33071
mp 555 43361 3262
mp 219 3262 43362
* 40109 17
s 43364
= 41344 43365
imp 43366 89
all 43367
imp 43368 89
imp 29277 43369
all 43370
imp 43371 89
all 43372
imp 43373 89
* 560 5
= 43375 41525
imp 43376 89
all 43377
imp 43378 89
imp 43379 89
all 43380
* 686 5
= 43382 41536
imp 43383 89
all 43384
imp 43385 89
imp 43386 89
all 43387
imp 43388 89
imp 1862 43389
imp 34401 43390
imp 40107 43391
imp 5605 43392
imp 30152 14392
imp 407 43394
all 43395
* 843 5
s 41561
= 43397 43398
imp 43399 89
all 43400
imp 43401 89
imp 43402 89
all 43403
imp 43404 89
imp 555 43405
imp 29264 43406
imp 43396 43407
imp 3172 43408
all 43409
imp 540 4553
imp 407 43411
all 43412
* 875 5
* 35857 1
s 43415
= 43414 43416
imp 43417 89
all 43418
imp 43419 89
imp 43420 89
all 43421
imp 43422 89
imp 555 43423
imp 551 43424
imp 43413 43425
imp 4990 43426
all 43427
all 43428
spec 576 127 3262
spec 43429 17 43430
spec 43410 17 43431
spec 43393 5 43432
mp 536 43433 3262
mp 547 43434 3262
spec 107 17 3262
mp 29166 43435 43436
mp 896 43437 3262
* 41646 17
s 43439
= 41672 43440
imp 43441 89
all 43442
imp 43443 89
imp 36708 43444
all 43445
imp 43446 89
all 43447
imp 43448 89
= 7 963
imp 43450 89
all 43451
imp 43452 89
* 40345 1
* 40376 17
s 43455
= 43454 43456
imp 43457 89
all 43458
imp 43459 89
imp 43453 43460
all 43461
imp 43462 89
all 43463
imp 43464 89
* 142 43440
+ 43466 17
* 41646 43467
s 43468
= 41672 43469
imp 43470 89
all 43471
imp 43472 89
imp 36708 43473
all 43474
* 17 41525
+ 43476 1
spec 43463 43477 3262
* 875 1
= 43479 5
imp 43480 89
all 43481
imp 43482 89
s 41745
* 41393 43484
* 127 43484
+ 43486 5
* 40109 43487
s 43488
= 1 43469
* 41646 1
s 43491
* 142 43492
+ 43493 1
* 41646 43494
s 43495
* 41648 43492
= 43496 43497
* 40376 1
s 43499
* 5 43500
+ 43501 1
* 40376 43502
s 43503
* 40376 5
s 43505
* 43506 43500
= 43504 43507
all 43508
spec 587 40109 3262
spec 43509 127 43510
spec 43498 5 43511
refl 43489
law 43513
subst 43490 43489 43485 43512 43514
* 41648 43440
= 41672 43516
imp 43517 89
all 43518
imp 43519 89
* 40376 308
s 43521
= 43479 43522
imp 43523 89
all 43524
imp 43525 89
* 43522 5
= 43479 43527
imp 43528 89
all 43529
imp 43530 89
imp 43526 43531
= 41605 17
imp 43533 89
all 43534
imp 43535 89
= 41605 69
imp 43537 89
all 43538
imp 43539 89
imp 43536 43540
all 43541
* 208 285
s 43543
spec 427 43544 3262
spec 43542 41393 43545
spec 43532 43484 43546
= 43454 43522
imp 43548 89
all 43549
imp 43550 89
imp 29715 43551
spec 43552 1 3262
spec 224 142 41289
spec 429 142 29278
mp 36708 43555 3262
mp 39616 43554 43556
mp 25341 43557 3262
mp 1903 43553 43558
mp 41676 43547 43559
mp 43520 3262 43560
intro 43561
* 40376 127
s 43563
* 43522 43564
= 43454 43565
imp 43566 89
all 43567
imp 43568 89
subst 13905 1 142 3262 13925
* 963 320
s 43571
* 43572 1
= 43573 5
imp 43574 89
all 43575
imp 43576 89
* 43484 41393
= 1 43516
* 41648 1
* 1 41648
= 43580 43581
spec 66 41393 3262
spec 43582 43484 43583
refl 43485
law 43585
subst 43579 43485 43578 43584 43586
* 39494 1
= 43588 43440
imp 43589 89
all 43590
imp 43591 89
= 43573 43564
imp 43593 89
all 43594
imp 43595 89
* 43564 5
= 43573 43597
imp 43598 89
all 43599
imp 43600 89
imp 43596 43601
* 965 318
s 43603
* 43604 1
= 43605 17
imp 43606 89
all 43607
imp 43608 89
= 43605 69
imp 43610 89
all 43611
imp 43612 89
imp 43609 43613
all 43614
spec 427 39465 3262
spec 43615 43484 43616
spec 43602 41393 43617
* 39465 17
= 43619 43484
spec 43590 17 3262
mp 43620 43621 3262
intro 43622
mp 43592 43618 43623
subst 43577 43578 43485 43587 43624
subst 43569 142 1 43570 43625
mp 43520 3262 43626
intro 43627
mp 25341 43562 43628
intro 43629
dne 43630
subst 43483 43485 43489 43515 43631
intro 43632
gen 43633
mp 43475 43478 43634
intro 43635
mp 43465 3262 43636
intro 43637
gen 43638
mp 43378 3262 43639
intro 43640
dne 43641
mp 43449 3262 43642
intro 43643
gen 43644
mp 43381 43438 43645
intro 43646
dne 43647
mp 43374 3262 43648
intro 43649
gen 43650
mp 43308 43363 43651
intro 43652
dne 43653
intro 43654
intro 43655
gen 43656
mp 43322 43359 43657
mp 43311 43314 43658
intro 43659
intro 43660
gen 43661
gen 43662
mp 617 43304 43663
intro 43664
s 163
* 17 43666
+ 43667 5
* 127 43668
s 43669
= 43670 1
* 5 4285
* 1 43672
+ 12504 12732
+ 43673 43674
+ 51 43675
s 525
* 43677 43666
= 1 43678
= 43678 1
+ 51 12732
+ 51 12504
* 43681 43682
+ 51 2034
+ 51 2372
* 43684 43685
= 43686 1
+ 43673 12732
+ 43682 43688
* 5 21036
+ 43690 2034
+ 43685 43691
= 43692 1
+ 12504 43688
+ 51 43694
+ 2372 43691
+ 51 43696
= 43697 263
+ 43690 1
+ 2372 43699
+ 43690 22836
= 43700 43701
+ 2029 8
+ 5 22910
= 43703 43704
all 43705
spec 34 12504 3262
spec 43706 43673 43707
spec 43702 12732 43708
refl 43695
law 43710
subst 43698 43694 43675 43709 43711
+ 43685 1
+ 51 22836
= 43713 43714
spec 22443 12504 22444
spec 43715 43688 43716
subst 43693 43695 43676 43712 43717
* 51 43682
* 12732 43682
+ 43719 43720
* 51 43685
* 2034 43685
+ 43722 43723
= 43724 1
+ 43682 43720
+ 43685 43723
= 43727 43713
= 43723 1
+ 12732 43673
spec 17895 43673 17896
* 12732 12504
+ 42724 43732
* 2034 51
* 2034 2372
+ 43734 43735
= 43736 1
+ 12732 43732
+ 2034 43735
= 43739 17893
= 43735 1
* 5 21839
* 17 21889
= 43743 1
* 64 4285
spec 21401 4285 21402
* 59 4285
* 69 2369
= 43748 21173
refl 43747
law 43750
subst 43749 59 64 21409 43751
= 1 43748
spec 84 4285 21414
subst 43753 43747 43742 43754 43751
subst 43744 43747 43745 43752 43755
subst 43744 43745 43673 43746 43756
* 5 22155
* 17 22157
= 43759 70
refl 43758
law 43761
subst 43760 22155 21839 22173 43762
spec 12736 12504 12737
subst 43741 43758 43742 43763 43764
subst 43741 43742 43673 43757 43765
refl 43738
law 43767
subst 43740 43732 43673 43766 43768
+ 1 43735
= 43736 43770
spec 53 12732 3262
refl 43733
law 43773
subst 43771 42724 12732 43772 43774
subst 43737 43738 43730 43769 43775
* 2034 263
+ 43734 12734
= 43777 43778
* 12487 8
+ 21744 21769
= 43780 43781
all 43782
spec 74 12732 3262
spec 43783 51 43784
spec 43779 12504 43785
subst 43729 43733 43730 43776 43786
subst 43729 43730 43688 43731 43787
refl 43726
law 43789
subst 43728 43720 43688 43788 43790
+ 1 43723
= 43724 43792
= 43722 1
* 51 12504
+ 16130 43795
* 51 2372
+ 16130 43797
= 43798 1
+ 51 43795
+ 51 43797
= 43801 263
spec 56 12504 3262
refl 43800
law 43804
subst 43802 43795 12504 43803 43805
+ 1 43797
= 43798 43807
refl 43796
law 43809
subst 43808 16130 51 16212 43810
subst 43799 43800 43682 43806 43811
spec 22540 12504 22546
subst 43794 43796 43682 43812 43813
refl 43721
law 43815
subst 43793 43719 43682 43814 43816
subst 43725 43726 43689 43791 43817
* 43684 1
+ 55 12734
= 43819 43820
spec 11714 12732 11715
spec 43821 43682 43822
subst 43687 43721 43689 43818 43823
subst 43687 43689 43676 43718 43824
* 43681 578
* 43684 43666
= 43827 43819
= 43666 1
+ 12504 51
+ 1 2372
= 22836 43831
spec 15 12504 3262
spec 43832 51 43833
s 12504
+ 2372 51
= 1 43836
= 43836 1
+ 12504 0
s 43839
+ 2372 0
s 43841
= 43842 208
add0 12504
law 43844
refl 43840
law 43846
subst 43843 43839 12504 43845 43847
addS 12504 0
law 43849
subst 43838 43840 43835 43848 43850
refl 43830
law 43852
subst 43837 43830 43835 43851 43853
= 43666 208
refl 578
law 43856
subst 43855 70 12504 12516 43857
subst 43829 43835 43830 43854 43858
subst 43829 43830 43682 43834 43859
refl 43826
law 43861
subst 43828 578 43682 43860 43862
* 1 43666
= 43678 43864
= 43677 1
+ 12732 51
spec 17895 51 17896
s 12732
+ 2034 51
= 1 43870
= 43870 1
+ 12732 0
s 43873
+ 2034 0
s 43875
= 43876 208
add0 12732
law 43878
refl 43874
law 43880
subst 43877 43873 12732 43879 43881
addS 12732 0
law 43883
subst 43872 43874 43869 43882 43884
refl 43867
law 43886
subst 43871 43867 43869 43885 43887
= 43677 208
refl 583
law 43890
subst 43889 69 12732 12742 43891
subst 43866 43869 43867 43888 43892
subst 43866 43867 43681 43868 43893
refl 584
law 43895
subst 43865 583 43681 43894 43896
subst 43680 43826 43683 43863 43897
subst 43680 43683 43676 43825 43898
subst 43679 584 43676 43899 43896
+ 43675 51
+ 2372 2034
+ 43690 43902
+ 43903 51
= 43904 1
+ 51 43674
+ 43673 43906
+ 43690 263
+ 51 43699
= 43908 43909
* 17 21042
+ 43911 8
+ 43911 1
+ 5 43913
= 43912 43914
all 43915
spec 34 43673 3262
spec 43916 51 43917
spec 43910 43674 43918
+ 43674 51
+ 43673 43920
+ 43902 51
+ 43690 43922
= 43923 43699
= 43922 1
+ 12504 43681
+ 2372 263
= 43927 43714
spec 43706 51 43707
spec 43928 12732 43929
+ 12504 43867
+ 2372 43870
= 43932 22836
refl 43931
law 43934
subst 43933 43867 43681 43868 43935
+ 43902 1
+ 2372 17893
= 43937 43938
+ 22895 1
= 43940 43703
all 43941
spec 23 12504 3262
spec 43942 12732 43943
spec 43939 51 43944
subst 43925 43931 43926 43936 43945
subst 43925 43926 43906 43930 43946
refl 43921
law 43948
subst 43924 43920 43906 43947 43949
+ 43903 1
+ 43690 43937
= 43951 43952
+ 43911 5
+ 43954 1
= 43955 43912
all 43956
spec 23 43673 3262
spec 43957 43674 43958
spec 43953 51 43959
subst 43905 43921 43907 43950 43960
subst 43905 43907 43676 43919 43961
s 43675
= 1 43904
+ 43675 0
s 43965
+ 43903 0
s 43967
= 43968 208
add0 43675
law 43970
refl 43966
law 43972
subst 43969 43965 43675 43971 43973
addS 43675 0
law 43975
subst 43905 43966 43963 43974 43976
refl 43901
law 43978
subst 43964 43901 43963 43977 43979
= 43670 208
= 43669 1
* 1 12732
+ 43983 5
+ 1 43984
* 17 43985
+ 21049 17
+ 5 43987
* 127 43988
= 43989 1
* 17 43984
+ 70 43991
* 127 43987
+ 163 43993
= 43994 1
+ 12504 43991
+ 2372 43993
= 43997 22836
= 43993 1
* 17 43983
+ 44000 69
* 127 21049
+ 44002 525
= 44003 1
+ 43673 69
+ 43690 525
= 44006 43699
refl 44005
law 44008
subst 44007 69 12732 12742 44009
= 44003 17919
= 44002 1
* 17 12732
* 1 44013
* 5 43102
= 44015 59
= 43102 1
* 12732 17
spec 12736 17 12737
* 69 17
= 43108 2375
refl 44020
law 44022
subst 44021 69 12732 12742 44023
= 1 43108
spec 12748 17 12749
subst 44025 44020 44013 44026 44023
subst 44017 44020 44018 44024 44027
subst 44017 44018 43672 44019 44028
refl 44014
law 44030
subst 44016 44013 43672 44029 44031
* 12504 12732
spec 12508 12732 12509
* 70 12732
* 163 2034
= 44036 21724
refl 44035
law 44038
subst 44037 70 12504 12516 44039
= 1 44036
spec 12523 12732 12529
subst 44041 44035 44000 44042 44039
subst 44012 44035 44033 44040 44043
subst 44012 44033 44014 44034 44044
subst 44012 44014 43673 44032 44045
refl 44001
law 44047
subst 44011 44000 43673 44046 44048
subst 44004 44005 43688 44010 44049
+ 21049 1
* 127 44051
+ 44002 416
= 44052 44053
spec 12894 43983 12895
spec 44054 5 44055
subst 43999 44001 43688 44050 44056
refl 43996
law 44058
subst 43998 43991 43688 44057 44059
+ 1 43993
= 43994 44061
refl 43992
law 44063
subst 44062 70 12504 12516 44064
subst 43995 43996 43694 44060 44065
spec 12894 1 12895
spec 21427 43984 44067
subst 43990 43992 43694 44066 44068
subst 43990 43694 43675 43709 44069
= 43669 416
= 43668 1
+ 43984 1
+ 43987 5
= 44074 1
+ 43983 13
+ 21049 8
+ 5 44051
= 44077 44078
+ 21065 8
+ 21065 1
+ 5 44081
= 44080 44082
all 44083
spec 34 43983 3262
spec 44084 1 44085
spec 44079 5 44086
+ 43983 8
+ 21049 18
= 44089 44051
refl 44088
law 44091
subst 44090 8 13 31685 44092
+ 43987 1
+ 21049 25
= 44094 44095
+ 21065 5
+ 44097 1
= 44098 44080
all 44099
spec 23 43983 3262
spec 44100 5 44101
spec 44096 1 44102
subst 44075 44088 44076 44093 44103
subst 44075 44076 43985 44087 44104
= 43668 13
= 43667 1
* 5 43682
* 17 43685
= 44109 1
+ 5 43983
spec 12080 43983 12081
* 5 12504
+ 14277 44113
+ 14279 21243
= 44115 1
+ 5 44113
+ 17 21243
= 44118 25
= 21243 1
* 64 17
spec 21401 17 21402
* 59 17
= 21251 2375
refl 44123
law 44125
subst 44124 59 64 21409 44126
= 1 21251
spec 84 17 21414
subst 44128 44123 44113 44129 44126
subst 44120 44123 44121 44127 44130
subst 44120 44121 43983 44122 44131
refl 44117
law 44133
subst 44119 44113 43983 44132 44134
+ 1 21243
= 44115 44136
refl 44114
law 44138
subst 44137 14277 5 14278 44139
subst 44116 44117 44111 44135 44140
spec 34543 12504 34544
subst 44110 44114 44111 44141 44142
subst 44110 44111 43984 44112 44143
= 43667 70
refl 579
law 44146
subst 44145 578 43682 43860 44147
subst 44107 44108 43984 44144 44148
refl 580
law 44150
subst 44106 579 43984 44149 44151
subst 44072 44073 43985 44105 44152
refl 581
law 44154
subst 44071 580 43985 44153 44155
subst 43982 43986 43675 44070 44156
refl 582
law 44158
subst 43981 581 43675 44157 44159
subst 43671 43963 43901 43980 44160
subst 43671 43901 43676 43962 44161
subst 43671 43676 584 43900 44162
gen 44163
gen 44164
gen 44165
mp 588 43665 44166
intro 44167
* 287 5
* 39465 1
s 44170
= 44169 44171
imp 44172 89
all 44173
imp 44174 89
imp 44175 89
all 44176
imp 44177 89
= 58 308
imp 44179 89
all 44180
spec 40106 208 3262
spec 398 1 3262
mp 398 44182 44183
spec 29285 127 29286
+ 208 5
= 44186 17
spec 597 5 3262
+ 6 17
= 44189 1
+ 51 13
+ 183 5
= 1 44192
= 44192 1
+ 5606 5
= 44195 1
+ 51 18
= 44197 263
refl 22441
law 44199
subst 44198 8 13 31685 44200
+ 51 25
= 34783 44202
spec 22443 5 22444
spec 44203 1 44204
subst 44196 22441 44191 44201 44205
= 44192 13
refl 7
law 44208
subst 44207 6 3173 12101 44209
subst 44194 22440 44191 44206 44210
subst 44193 7 44191 44211 44209
+ 263 5
spec 22443 1 22444
spec 22442 5 44214
= 44189 42
refl 44186
law 44217
subst 44216 208 263 34813 44218
subst 44190 44213 44191 44215 44219
subst 44190 44191 7 44212 44220
subst 44190 7 17 3262 44221
mp 44187 44188 44222
intro 44223
mp 599 44185 44224
mp 15109 44225 3262
mp 1862 44184 44226
* 35956 5
s 43588
= 44228 44229
imp 44230 89
all 44231
imp 44232 89
imp 44233 89
all 44234
imp 44235 89
* 287 1
* 286 286
* 286 44238
s 44239
= 44237 44240
imp 44241 89
all 44242
= 263 286
imp 44244 89
all 44245
imp 44246 89
spec 523 556 3262
= 263 739
imp 44249 89
all 44250
imp 44251 89
imp 407 44252
imp 30104 44253
spec 414 183 3262
spec 44254 308 44255
mp 30100 44256 41503
mp 3172 44257 3262
mp 44247 44248 44258
* 36032 5
s 43573
= 44260 44261
imp 44262 89
all 44263
imp 44264 89
imp 44265 89
all 44266
imp 44267 89
* 732 17
* 732 35955
* 44269 44270
+ 44271 5
* 35956 44272
= 44273 44229
imp 44274 89
all 44275
imp 44276 89
* 279 286
* 11559 44278
+ 44279 1
spec 44266 44280 3262
* 287 44280
* 39465 44279
s 44283
= 44282 44284
spec 44275 44279 3262
= 44273 1
* 287 44279
+ 44288 44237
* 35956 44271
+ 44290 44228
= 44291 1
+ 44288 44240
* 35955 35955
* 35955 44294
s 44295
+ 44290 44296
= 44297 1
* 685 44279
s 44299
+ 44288 44300
* 37960 44271
s 44302
+ 44290 44303
= 44304 1
+ 287 685
* 44306 44279
s 44307
+ 35956 37960
* 44309 44271
s 44310
* 1 44271
s 44312
= 44311 44313
= 1 39494
= 39494 1
+ 279 183
* 44317 285
s 44318
+ 732 279
* 44320 292
s 44321
= 44322 1
+ 286 685
s 44324
= 1 44309
+ 35956 1
+ 35955 1
s 44328
= 44327 44329
spec 11 286 3262
spec 44330 685 44331
refl 44306
law 44333
subst 44326 44306 44325 44332 44334
= 44322 208
* 44320 1
+ 742 465
= 44337 44338
+ 734 5
* 44340 1
+ 40791 59
= 44341 44342
all 44343
spec 80 279 3262
spec 44344 183 44345
spec 44339 285 44346
refl 44319
law 44348
subst 44336 44318 44324 44347 44349
subst 44323 44325 44306 44335 44350
s 5094
= 39494 44352
+ 279 17
s 44354
= 1 44320
addS 279 17
law 44357
refl 44317
law 44359
subst 44356 44317 44355 44358 44360
= 734 208
+ 732 127
= 1 44363
refl 44354
law 44365
subst 44364 44354 142 3262 44366
refl 732
law 44368
subst 44362 142 44354 44367 44369
subst 24778 44355 44317 44361 44370
refl 39465
law 44372
subst 44353 732 44317 44371 44373
subst 44316 44319 44306 44351 44374
subst 44315 39465 44306 44375 44373
refl 44308
law 44377
subst 44314 44306 39465 44376 44378
+ 44288 44299
s 44380
+ 44290 44302
s 44382
= 44383 208
= 1 44310
* 44309 1
* 35956 1
* 37960 1
+ 44387 44388
= 44386 44389
+ 36032 5
* 44391 1
* 36032 1
+ 44393 59
= 44392 44394
all 44395
spec 80 287 3262
spec 44396 685 44397
spec 44390 44279 44398
refl 44307
law 44400
subst 44385 44307 44380 44399 44401
refl 44381
law 44403
subst 44384 44380 44307 44402 44404
addS 44288 44299
law 44406
subst 44305 44381 44308 44405 44407
subst 44305 44308 44284 44379 44408
+ 44290 208
= 44297 44410
= 1 44302
= 44302 1
* 183 11559
* 285 44278
* 44414 44415
* 292 44270
* 1 44417
= 44418 44295
* 279 44269
= 1 44420
= 44420 1
* 279 30173
* 279 17
* 732 44424
= 44425 742
refl 44423
law 44427
subst 44426 30173 285 3262 44428
+ 21049 2372
+ 12732 44430
+ 5 44431
= 1 44425
= 44425 1
+ 5 12732
* 22248 44435
* 24738 42455
= 44437 1
+ 44435 44430
+ 42455 1
+ 17 17893
= 44440 44441
spec 41823 12732 41824
spec 44442 44430 44443
* 51 44435
* 127 44435
+ 44445 44446
* 51 42455
* 142 42455
+ 44448 44449
= 44450 1
+ 44435 44446
+ 42455 44449
= 44453 44440
= 44449 1
+ 2372 21049
spec 22912 21049 22913
* 127 12732
+ 163 44458
* 142 2034
+ 161 44460
= 44461 1
+ 2372 44458
+ 2029 44460
= 44464 22910
= 44460 1
* 5 525
* 17 1894
= 44468 70
refl 44467
law 44470
subst 44469 525 2034 12561 44471
* 2372 17
spec 22688 17 22689
* 163 17
* 161 127
= 44476 2375
refl 44475
law 44478
subst 44477 163 2372 21453 44479
= 1 44476
spec 22699 17 22700
subst 44481 44475 44458 44482 44479
subst 44466 44475 44473 44480 44483
subst 44466 44473 44467 44474 44484
subst 44466 44467 21049 44472 44485
refl 44463
law 44487
subst 44465 44458 21049 44486 44488
+ 1 44460
= 44461 44490
refl 44459
law 44492
subst 44491 163 2372 21453 44493
subst 44462 44463 44456 44489 44494
* 142 25
+ 161 1800
= 44496 44497
* 308 8
+ 1767 1275
= 44499 44500
all 44501
spec 74 127 3262
spec 44502 5 44503
spec 44498 12732 44504
subst 44455 44459 44456 44495 44505
subst 44455 44456 44430 44457 44506
refl 44452
law 44508
subst 44454 44446 44430 44507 44509
+ 1 44449
= 44450 44511
= 44448 1
* 51 12732
+ 264 44514
+ 14605 43164
= 44516 1
+ 5 44514
+ 17 43164
= 44519 25
spec 56 12732 3262
refl 44518
law 44522
subst 44520 44514 12732 44521 44523
+ 1 43164
= 44516 44525
refl 44515
law 44527
subst 44526 264 5 43178 44528
subst 44517 44518 44435 44524 44529
spec 43185 12732 43186
subst 44513 44515 44435 44530 44531
refl 44447
law 44533
subst 44512 44445 44435 44532 44534
subst 44451 44452 44439 44510 44535
spec 43275 44435 43276
subst 44438 44447 44439 44536 44537
subst 44438 44439 44432 44444 44538
* 22248 30173
* 24738 44424
= 44541 43273
= 44424 1
* 5606 5
* 22248 17
= 44545 1
+ 264 69
+ 14605 525
= 44548 1
+ 5 69
+ 17 525
= 44551 25
refl 44550
law 44553
subst 44552 69 12732 12742 44554
= 44548 17919
refl 44547
law 44557
subst 44556 264 5 43178 44558
subst 44549 44550 44435 44555 44559
spec 22555 5 22556
subst 44546 44547 44435 44560 44561
= 44424 12504
= 279 1
= 1 20695
= 20695 1
= 42775 208
add0 17
law 44568
refl 12088
law 44570
subst 44567 12087 17 44569 44571
addS 17 0
law 44573
subst 44566 12088 183 44572 44574
refl 2370
law 44576
subst 44565 2370 183 44575 44577
subst 44564 2370 5606 21966 44578
refl 30173
law 44580
subst 44563 183 5606 44579 44581
subst 44543 44544 44435 44562 44582
refl 44540
law 44584
subst 44542 30173 44435 44583 44585
* 1 44424
= 44425 44587
subst 44588 279 22248 42786 44428
subst 44434 44540 44436 44586 44589
subst 44434 44436 44432 44539 44590
subst 44433 44423 44432 44591 44428
+ 5 2372
* 5606 44593
+ 17 2029
* 22248 44595
= 44596 1
+ 12732 21049
+ 44593 44598
+ 2034 21065
+ 44595 44600
= 44601 1
+ 2372 44598
+ 5 44603
+ 2029 44600
+ 17 44605
= 44606 25
= 44605 1
+ 12732 44456
+ 2029 21065
+ 2034 44610
= 44611 17893
refl 44609
law 44613
subst 44612 44456 44430 44457 44614
+ 2029 17893
+ 2034 22910
= 44616 44617
+ 2599 8
+ 5 12717
= 44619 44620
all 44621
spec 34 2372 3262
spec 44622 12732 44623
spec 44618 21049 44624
subst 44608 44609 44431 44615 44625
refl 44604
law 44627
subst 44607 44603 44431 44626 44628
+ 44595 1
+ 17 22910
= 44630 44631
spec 41823 2372 41824
spec 44632 44598 44633
subst 44602 44604 44432 44629 44634
* 51 44593
* 17 44593
+ 44636 44637
* 51 44595
* 127 44595
+ 44639 44640
= 44641 1
+ 44593 44637
+ 44595 44640
= 44644 44630
= 44640 1
+ 69 21243
+ 525 21245
= 44648 1
+ 12732 21243
+ 2034 21245
= 44651 17893
refl 44650
law 44653
subst 44652 21243 21049 21261 44654
+ 1 21245
= 44648 44656
refl 44647
law 44658
subst 44657 69 12732 12742 44659
subst 44649 44650 44598 44655 44660
* 127 25
+ 525 416
= 44662 44663
spec 12894 5 12895
spec 44664 2372 44665
subst 44646 44647 44598 44661 44666
refl 44643
law 44668
subst 44645 44637 44598 44667 44669
+ 1 44640
= 44641 44671
= 44639 1
+ 264 43797
* 51 2029
+ 14605 44675
= 44676 1
+ 5 43797
+ 17 44675
= 44679 25
spec 56 2372 3262
refl 44678
law 44682
subst 44680 43797 2372 44681 44683
+ 1 44675
= 44676 44685
refl 44674
law 44687
subst 44686 264 5 43178 44688
subst 44677 44678 44593 44684 44689
spec 43185 2372 43186
subst 44673 44674 44593 44690 44691
refl 44638
law 44693
subst 44672 44636 44593 44692 44694
subst 44642 44643 44599 44670 44695
spec 22555 44593 22556
subst 44597 44638 44599 44696 44697
subst 44597 44599 44432 44635 44698
* 5606 11559
* 22248 44269
= 44701 22553
= 44269 1
* 22248 5
* 24738 17
= 44705 1
+ 264 163
+ 14605 161
= 44708 1
+ 5 163
+ 17 161
= 44711 25
refl 44710
law 44713
subst 44712 163 2372 21453 44714
+ 1 161
= 44708 44716
refl 44707
law 44718
subst 44717 264 5 43178 44719
subst 44709 44710 44593 44715 44720
spec 43275 5 43276
subst 44706 44707 44593 44721 44722
= 44269 12504
refl 11559
law 44725
subst 44724 279 22248 42786 44726
subst 44703 44704 44593 44723 44727
refl 44700
law 44729
subst 44702 11559 44593 44728 44730
* 1 44269
= 44420 44732
refl 44414
law 44734
subst 44733 183 5606 44579 44735
subst 44422 44700 44594 44731 44736
subst 44422 44594 44432 44699 44737
subst 44422 44432 44423 44592 44738
subst 44422 44423 286 44429 44739
subst 44421 44414 286 44740 44735
* 35955 1
= 44742 44295
= 1 44417
= 44417 1
* 285 279
* 44746 286
* 24724 35955
* 1 35955
= 44748 44749
spec 5095 279 5096
refl 44747
law 44752
subst 44750 44746 286 44751 44753
= 1 44748
* 24724 1
* 292 742
= 44756 44757
spec 5124 279 5125
spec 44758 286 44759
subst 44755 44747 44415 44760 44753
subst 44745 44747 44238 44754 44761
refl 44415
law 44763
subst 44744 44415 44238 44762 44764
refl 44239
law 44766
subst 44743 44238 44415 44765 44767
subst 44419 286 44414 44741 44768
* 44269 1
* 37960 44770
* 44420 3415
= 44771 44772
* 39449 59
* 739 3556
= 44774 44775
all 44776
* 14519 59
* 2741 70
= 44778 44779
all 44780
all 44781
spec 531 183 3262
spec 44782 285 44783
spec 44777 11559 44784
spec 44773 44278 44785
subst 44413 44416 44239 44769 44786
refl 44299
law 44788
subst 44412 44299 44239 44787 44789
refl 44293
law 44791
subst 44411 44239 44299 44790 44792
subst 44298 44301 44284 44409 44793
+ 44290 1
= 44291 44795
refl 44289
law 44797
subst 44796 44237 44240 3262 44798
subst 44292 44293 44284 44794 44799
+ 44271 1
* 35956 44801
+ 44290 44387
= 44802 44803
* 36032 8
+ 44260 44393
= 44805 44806
all 44807
spec 74 287 3262
spec 44808 44279 44809
spec 44804 1 44810
subst 44287 44289 44284 44800 44811
mp 44285 44286 44812
intro 44813
mp 44277 44281 44814
intro 44815
mp 44268 3262 44816
intro 44817
gen 44818
mp 44243 44259 44819
intro 44820
dne 44821
mp 44236 3262 44822
intro 44823
gen 44824
mp 44181 44227 44825
intro 44826
dne 44827
mp 44178 3262 44828
intro 44829
gen 44830
mp 554 3262 44831
intro 44832
dne 44833
intro 44834
intro 44835
intro 44836
intro 44837
gen 44838
gen 44839
gen 44840
gen 44841
mp 577 44168 44842
intro 44843
* 1894 69
= 44845 1
* 127 83
* 127 69
* 142 44848
= 44849 1
* 127 21400
* 161 163
= 1 44852
spec 22699 70 22700
refl 527
law 44855
subst 44853 527 44851 44854 44856
= 44849 1800
= 44848 1
= 1 21791
= 21791 1
= 21791 70
refl 21400
law 44863
subst 44862 70 12504 12516 44864
subst 44861 44113 43983 44132 44865
subst 44860 21400 43983 44866 44864
* 17 64
= 44458 1
* 1 69
= 44467 59
refl 44870
law 44872
subst 44871 69 12732 12742 44873
* 12504 5
spec 12508 5 12509
* 70 5
= 44475 12504
refl 44877
law 44879
subst 44878 70 12504 12516 44880
= 1 44475
spec 12523 5 12529
subst 44882 44877 44868 44883 44880
subst 44869 44877 44875 44881 44884
subst 44869 44875 44870 44876 44885
subst 44869 44870 43983 44874 44886
= 44848 416
refl 83
law 44889
subst 44888 59 64 21409 44890
subst 44859 44868 43983 44887 44891
subst 44859 43983 21400 44867 44892
refl 44847
law 44894
subst 44858 83 21400 44893 44895
subst 44850 44851 527 44857 44896
spec 43116 59 43117
subst 44846 44847 527 44897 44898
gen 44899
gen 44900
gen 44901
gen 44902
mp 532 44844 44903
intro 44904
* 17 4285
s 44906
= 30176 44907
imp 44908 89
all 44909
imp 44910 89
s 59
* 6 44912
= 44913 518
spec 44909 44912 3262
s 64
* 208 44916
* 1 2361
s 44918
= 44917 44919
* 6 5
s 44921
* 15783 44922
= 44923 1
+ 2361 44918
+ 2361 44925
+ 2361 44926
+ 1 44927
+ 1 44928
+ 1 44929
+ 51 44930
+ 51 44931
* 208 208
* 208 44933
s 44934
* 6 6
* 6 44936
s 44937
= 1 44938
= 44938 1
+ 44931 51
+ 516 517
+ 516 44942
+ 516 44943
+ 5 44944
+ 5 44945
+ 5 44946
+ 51 44947
+ 44948 51
= 44949 1
+ 44930 51
+ 51 44951
+ 44947 51
+ 51 44953
= 44954 263
= 44953 1
+ 51 44929
+ 1 44957
spec 43215 44929 43217
+ 44929 51
+ 1 44960
+ 44946 51
+ 5 44962
= 44963 8
= 44962 1
+ 51 44928
+ 1 44966
spec 43215 44928 43217
+ 44928 51
+ 1 44969
+ 44945 51
+ 5 44971
= 44972 8
= 44971 1
+ 51 44927
+ 1 44975
spec 43215 44927 43217
+ 44927 51
+ 1 44978
+ 44944 51
+ 5 44980
= 44981 8
= 44980 1
+ 51 44926
+ 2361 44984
+ 516 263
+ 516 1
+ 51 44987
= 44986 44988
+ 4285 8
+ 4285 1
+ 5 44991
= 44990 44992
all 44993
spec 34 2361 3262
spec 44994 51 44995
spec 44989 44926 44996
+ 44926 51
+ 2361 44998
+ 44943 51
+ 516 45000
= 45001 44987
= 45000 1
+ 51 44925
+ 2361 45004
spec 44989 44925 44996
+ 44925 51
+ 2361 45007
+ 44942 51
+ 516 45009
= 45010 44987
= 45009 1
+ 51 44918
+ 2361 45013
spec 44989 44918 44996
+ 44918 51
+ 2361 45016
+ 517 51
+ 516 45018
= 45019 44987
+ 517 1
+ 1 517
= 45021 45022
spec 15 44918 3262
spec 45023 51 45024
refl 45017
law 45026
subst 45020 45016 45013 45025 45027
+ 44942 1
+ 516 45021
= 45029 45030
+ 4285 5
+ 45032 1
= 45033 44990
all 45034
spec 23 2361 3262
spec 45035 44918 45036
spec 45031 51 45037
subst 45012 45017 45014 45028 45038
subst 45012 45014 45004 45015 45039
refl 45008
law 45041
subst 45011 45007 45004 45040 45042
+ 44943 1
+ 516 45029
= 45044 45045
spec 45035 44925 45036
spec 45046 51 45047
subst 45003 45008 45005 45043 45048
subst 45003 45005 44984 45006 45049
refl 44999
law 45051
subst 45002 44998 44984 45050 45052
+ 44944 1
+ 516 45044
= 45054 45055
spec 45035 44926 45036
spec 45056 51 45057
subst 44983 44999 44985 45053 45058
subst 44983 44985 44975 44997 45059
refl 44979
law 45061
subst 44982 44978 44975 45060 45062
+ 44945 1
+ 5 45054
= 45064 45065
spec 22 44927 41859
spec 45066 51 45067
subst 44974 44979 44976 45063 45068
subst 44974 44976 44966 44977 45069
refl 44970
law 45071
subst 44973 44969 44966 45070 45072
+ 44946 1
+ 5 45064
= 45074 45075
spec 22 44928 41859
spec 45076 51 45077
subst 44965 44970 44967 45073 45078
subst 44965 44967 44957 44968 45079
refl 44961
law 45081
subst 44964 44960 44957 45080 45082
+ 44947 1
+ 5 45074
= 45084 45085
spec 22 44929 41859
spec 45086 51 45087
subst 44956 44961 44958 45083 45088
subst 44956 44958 44931 44959 45089
refl 44952
law 45091
subst 44955 44951 44931 45090 45092
+ 44948 1
+ 51 45084
= 45094 45095
spec 22443 44930 22444
spec 45096 51 45097
subst 44950 44952 44932 45093 45098
s 44931
= 1 44949
+ 44931 0
s 45102
+ 44948 0
s 45104
= 45105 208
add0 44931
law 45107
refl 45103
law 45109
subst 45106 45102 44931 45108 45110
addS 44931 0
law 45112
subst 44950 45103 45100 45111 45113
refl 44941
law 45115
subst 45101 44941 45100 45114 45116
= 44938 208
= 44937 1
+ 1 2361
+ 1 45120
+ 51 45121
* 263 45122
+ 5 516
+ 5 45124
+ 51 45125
* 3173 45126
= 45127 1
+ 1 44926
+ 45122 45129
+ 5 44943
+ 45126 45131
= 45132 1
+ 45121 45129
+ 51 45134
+ 45125 45131
+ 51 45136
= 45137 263
= 45136 1
+ 45120 45129
+ 1 45140
+ 45124 45131
+ 5 45142
= 45143 8
= 45142 1
+ 2361 45129
+ 1 45146
+ 516 45131
+ 5 45148
= 45149 8
+ 516 8
+ 5 44987
= 45151 45152
spec 44994 1 44995
spec 45153 44926 45154
refl 45147
law 45156
subst 45150 45146 44928 45155 45157
+ 45124 1
= 45159 45152
spec 22 2361 41859
spec 45160 45129 45161
subst 45145 45147 44929 45158 45162
refl 45141
law 45164
subst 45144 45140 44929 45163 45165
+ 45125 1
+ 5 45159
= 45167 45168
spec 22 45120 41859
spec 45169 45129 45170
subst 45139 45141 44930 45166 45171
refl 45135
law 45173
subst 45138 45134 44930 45172 45174
+ 45126 1
+ 51 45167
= 45176 45177
spec 22443 45121 22444
spec 45178 45129 45179
subst 45133 45135 44931 45175 45180
* 51 45122
* 1 45122
+ 45182 45183
* 51 45126
* 5 45126
+ 45185 45186
= 45187 1
+ 45122 45183
+ 45126 45186
= 45190 45176
= 45186 1
* 1 45121
+ 52 45193
* 5 45125
+ 14277 45195
= 45196 1
+ 1 45193
+ 5 45195
= 45199 8
= 45195 1
* 1 45120
+ 2361 45202
* 5 45124
+ 516 45204
= 45205 44987
* 5 8
+ 516 59
= 45207 45208
spec 73 1 41951
spec 45209 2361 45210
refl 45203
law 45212
subst 45206 45202 44925 45211 45213
spec 45209 45120 45210
subst 45201 45203 44926 45214 45215
refl 45198
law 45217
subst 45200 45193 44926 45216 45218
+ 1 45195
= 45196 45220
refl 45194
law 45222
subst 45221 52 1 34898 45223
subst 45197 45198 45129 45219 45224
spec 41965 45121 41966
subst 45192 45194 45129 45225 45226
refl 45189
law 45228
subst 45191 45183 45129 45227 45229
+ 1 45186
= 45187 45231
= 45185 1
* 51 45121
+ 16130 45234
* 51 45125
+ 16130 45236
= 45237 1
+ 51 45234
+ 51 45236
= 45240 263
= 45236 1
* 51 45120
+ 55 45243
* 51 45124
+ 264 45245
= 45246 1
+ 1 45243
+ 5 45245
= 45249 8
= 45245 1
* 51 2361
+ 55 45252
* 51 516
+ 264 45254
= 45255 1
+ 1 45252
+ 5 45254
= 45258 8
spec 56 2361 3262
refl 45257
law 45261
subst 45259 45252 2361 45260 45262
+ 1 45254
= 45255 45264
refl 45253
law 45266
subst 45265 55 1 42387 45267
subst 45256 45257 45120 45263 45268
spec 22544 1 22545
spec 22543 2361 45270
subst 45251 45253 45120 45269 45271
refl 45248
law 45273
subst 45250 45243 45120 45272 45274
+ 1 45245
= 45246 45276
refl 45244
law 45278
subst 45277 55 1 42387 45279
subst 45247 45248 45121 45275 45280
spec 22543 45120 45270
subst 45242 45244 45121 45281 45282
refl 45239
law 45284
subst 45241 45234 45121 45283 45285
+ 1 45236
= 45237 45287
refl 45235
law 45289
subst 45288 16130 51 16212 45290
subst 45238 45239 45122 45286 45291
spec 22540 45121 22546
subst 45233 45235 45122 45292 45293
refl 45184
law 45295
subst 45232 45182 45122 45294 45296
subst 45188 45189 45130 45230 45297
spec 11714 1 11715
spec 11713 45122 45299
subst 45128 45184 45130 45298 45300
subst 45128 45130 44931 45181 45301
* 263 44933
* 3173 44936
= 45304 11711
= 44936 1
* 263 263
* 3173 3173
= 45308 1
+ 263 45120
spec 22442 45120 44214
* 1 263
+ 22538 45312
* 51 3173
* 5 3173
+ 45314 45315
= 45316 1
+ 263 45312
+ 3173 45315
= 45319 22440
= 45315 1
+ 52 2361
+ 14277 516
+ 1 516
= 45323 45324
refl 45322
law 45326
subst 45325 52 1 34898 45327
spec 41965 1 41966
subst 45321 45322 45120 45328 45329
refl 45318
law 45331
subst 45320 45312 45120 45330 45332
+ 1 45315
= 45316 45334
= 45314 1
+ 16130 264
= 45337 1
+ 51 55
+ 51 264
= 45340 263
refl 45339
law 45342
subst 45341 55 1 42387 45343
+ 1 264
= 45337 45345
refl 22539
law 45347
subst 45346 16130 51 16212 45348
subst 45338 45339 263 45344 45349
spec 22540 1 22546
subst 45336 22539 263 45350 45351
refl 45313
law 45353
subst 45335 22538 263 45352 45354
subst 45317 45318 45310 45333 45355
spec 11713 263 45299
subst 45309 45313 45310 45356 45357
subst 45309 45310 45122 45311 45358
* 263 208
* 3173 6
= 45361 11711
refl 45360
law 45363
subst 45362 208 263 34813 45364
* 1 6
= 44936 45366
refl 44933
law 45368
subst 45367 208 263 34813 45369
subst 45306 45360 45307 45365 45370
subst 45306 45307 45122 45359 45371
refl 45303
law 45373
subst 45305 44933 45122 45372 45374
* 1 44936
= 44937 45376
refl 44934
law 45378
subst 45377 208 263 34813 45379
subst 45119 45303 45123 45375 45380
subst 45119 45123 44931 45302 45381
refl 44935
law 45383
subst 45118 44934 44931 45382 45384
subst 44940 45100 44941 45117 45385
subst 44940 44941 44932 45099 45386
subst 44939 44935 44932 45387 45384
+ 51 263
+ 51 45120
* 45389 45390
+ 51 3173
+ 51 45124
* 45392 45393
= 45394 1
+ 1 45129
+ 51 45396
+ 45390 45397
+ 5 45131
+ 51 45399
+ 45393 45400
= 45401 1
+ 45120 45397
+ 51 45403
+ 45124 45400
+ 51 45405
= 45406 263
= 45405 1
+ 2361 45397
+ 1 45409
+ 516 45400
+ 5 45411
= 45412 8
= 45411 1
+ 2361 45396
+ 51 45415
+ 516 45399
+ 51 45417
= 45418 263
= 45417 1
spec 45153 45129 45154
subst 45420 45147 44929 45158 45421
refl 45416
law 45423
subst 45419 45415 44929 45422 45424
spec 44989 45396 44996
subst 45414 45416 44957 45425 45426
refl 45410
law 45428
subst 45413 45409 44957 45427 45429
spec 45160 45397 45161
subst 45408 45410 44958 45430 45431
subst 45408 44958 44931 44959 45432
refl 45404
law 45434
subst 45407 45403 44931 45433 45435
+ 45393 1
+ 51 45159
= 45437 45438
spec 22443 45120 22444
spec 45439 45397 45440
subst 45402 45404 44932 45436 45441
* 51 45390
* 263 45390
+ 45443 45444
* 51 45393
* 3173 45393
+ 45446 45447
= 45448 1
+ 45390 45444
+ 45393 45447
= 45451 45437
= 45447 1
+ 1 44925
+ 45390 45454
+ 5 44942
+ 45393 45456
= 45457 1
+ 45120 45454
+ 51 45459
+ 45124 45456
+ 51 45461
= 45462 263
= 45461 1
+ 2361 45454
+ 1 45465
+ 516 45456
+ 5 45467
= 45468 8
spec 45153 44925 45154
refl 45466
law 45471
subst 45469 45465 45129 45470 45472
spec 45160 45454 45161
subst 45464 45466 45396 45473 45474
refl 45460
law 45476
subst 45463 45459 45396 45475 45477
spec 45439 45454 45440
subst 45458 45460 45397 45478 45479
* 1 45390
+ 45443 45481
* 5 45393
+ 45446 45483
= 45484 1
+ 45390 45481
+ 45393 45483
= 45487 45437
= 45483 1
+ 52 45202
+ 14277 45204
= 45491 1
+ 1 45202
+ 5 45204
= 45494 8
refl 45493
law 45496
subst 45495 45202 44925 45211 45497
+ 1 45204
= 45491 45499
refl 45490
law 45501
subst 45500 52 1 34898 45502
subst 45492 45493 45454 45498 45503
spec 41965 45120 41966
subst 45489 45490 45454 45504 45505
refl 45486
law 45507
subst 45488 45481 45454 45506 45508
+ 1 45483
= 45484 45510
= 45446 1
+ 16130 45243
+ 16130 45245
= 45514 1
+ 51 45243
+ 51 45245
= 45517 263
refl 45516
law 45519
subst 45518 45243 45120 45272 45520
= 45514 45276
refl 45513
law 45523
subst 45522 16130 51 16212 45524
subst 45515 45516 45390 45521 45525
spec 22540 45120 22546
subst 45512 45513 45390 45526 45527
refl 45482
law 45529
subst 45511 45443 45390 45528 45530
subst 45485 45486 45455 45509 45531
spec 11713 45390 45299
subst 45453 45482 45455 45532 45533
subst 45453 45455 45397 45480 45534
refl 45450
law 45536
subst 45452 45444 45397 45535 45537
+ 1 45447
= 45448 45539
refl 45445
law 45541
subst 45540 45443 45390 45528 45542
subst 45449 45450 45398 45538 45543
* 45392 1
+ 55 11711
= 45545 45546
spec 11714 263 11715
spec 45547 45390 45548
subst 45395 45445 45398 45544 45549
subst 45395 45398 44932 45442 45550
* 208 1
s 45552
* 45389 45553
* 45392 44922
= 45555 45545
= 44922 1
+ 45120 51
+ 45124 51
= 45559 1
+ 51 2361
+ 1 45561
spec 43215 2361 43217
+ 2361 51
+ 1 45564
+ 516 51
+ 5 45566
= 45567 8
= 44987 45324
spec 15 2361 3262
spec 45569 51 45570
refl 45565
law 45572
subst 45568 45564 45561 45571 45573
spec 45160 51 45161
subst 45560 45565 45562 45574 45575
subst 45560 45562 45390 45563 45576
s 45120
= 1 45559
+ 45120 0
s 45580
+ 45124 0
s 45582
= 45583 208
add0 45120
law 45585
refl 45581
law 45587
subst 45584 45580 45120 45586 45588
addS 45120 0
law 45590
subst 45560 45581 45578 45589 45591
refl 45558
law 45593
subst 45579 45558 45578 45592 45594
= 44922 208
= 44921 1
* 263 1
* 3173 5
= 45599 1
+ 55 2361
+ 264 516
= 45602 45324
refl 45601
law 45604
subst 45603 55 1 42387 45605
spec 11713 1 45299
subst 45600 45601 45120 45606 45607
= 44921 64
refl 45552
law 45610
subst 45609 208 263 34813 45611
subst 45597 45598 45120 45608 45612
refl 45553
law 45614
subst 45596 45552 45120 45613 45615
subst 45557 45578 45558 45595 45616
subst 45557 45558 45390 45577 45617
refl 45554
law 45619
subst 45556 45553 45390 45618 45620
* 1 44922
= 44923 45622
s 208
= 15783 1
+ 263 51
+ 3173 51
= 45627 1
+ 51 2387
+ 51 12079
= 45630 263
refl 45629
law 45632
subst 45631 2387 263 34799 45633
spec 22442 51 44214
subst 45628 45629 45389 45634 45635
s 263
= 1 45627
+ 263 0
s 45639
+ 3173 0
s 45641
= 45642 208
add0 263
law 45644
refl 45640
law 45646
subst 45643 45639 263 45645 45647
addS 263 0
law 45649
subst 45628 45640 45637 45648 45650
refl 45626
law 45652
subst 45638 45626 45637 45651 45653
= 15783 208
refl 45624
law 45656
subst 45655 208 263 34813 45657
subst 45625 45637 45626 45654 45658
subst 45625 45626 45389 45636 45659
* 45624 45553
refl 45661
law 45662
subst 45623 45624 45389 45660 45663
subst 44924 45554 45391 45621 45664
subst 44924 45391 44932 45551 45665
subst 44924 44932 44935 45388 45666
subst 44920 208 5 36677 45667
mp 44914 44915 45668
intro 45669
mp 44911 3262 45670
intro 45671
gen 45672
mp 211 36670 45673
intro 45674
dne 45675
intro 45676
gen 45677
mp 524 44905 45678
intro 45679
spec 213 1 3262
mp 207 45681 30433
intro 45682
gen 45683
mp 515 45680 45684
intro 45685
imp 493 89
all 45687
= 40605 17
imp 45689 89
all 45690
imp 45691 89
imp 45692 89
imp 307 45693
imp 45694 89
imp 45695 89
all 45696
imp 45697 89
* 208 5
spec 477 45699 3262
spec 45698 17 45700
imp 317 89
all 45702
imp 45703 89
spec 45702 1 3262
imp 40612 317
* 557 1
+ 45707 5
= 45708 285
imp 45709 89
all 45710
imp 45711 89
imp 45712 89
imp 15289 45713
imp 45714 89
imp 45715 15298
all 45716
= 486 292
imp 45718 89
all 45719
imp 45720 89
imp 45721 89
imp 484 45722
imp 45723 89
imp 45724 35488
all 45725
all 45726
spec 506 127 3262
spec 45727 17 45728
spec 45717 5 45729
spec 45706 1 45730
mp 493 45731 3262
mp 502 45705 45732
intro 45733
mp 45704 3262 45734
intro 45735
gen 45736
mp 45688 45701 45737
intro 45738
dne 45739
gen 45740
gen 45741
gen 45742
mp 513 45686 45743
intro 45744
mp 492 3262 40739
intro 45746
dne 45747
mp 484 3262 45748
mp 490 3262 3262
intro 45750
intro 45751
mp 492 3262 45752
intro 45753
dne 45754
spec 637 1 3262
= 1 40752
subst 45757 486 142 3262 40760
subst 7275 486 495 40761 45758
mp 496 45756 45759
intro 45760
mp 639 3262 45761
intro 45762
gen 45763
mp 489 45755 45764
intro 45765
dne 45766
mp 499 45749 45767
intro 45768
intro 45769
gen 45770
gen 45771
gen 45772
gen 45773
mp 507 45745 45774
intro 45775
= 466 183
imp 45777 89
all 45778
imp 45779 89
imp 45780 89
imp 464 45781
imp 45782 89
imp 45783 89
all 45784
imp 45785 89
imp 476 45786
all 45787
= 36682 0
imp 45789 89
all 45790
imp 45791 89
imp 45792 89
imp 36681 45793
imp 45794 89
imp 45795 89
all 45796
imp 45797 89
ind 476
+ 58 0
= 45800 0
imp 45801 89
all 45802
imp 45803 89
imp 45804 89
imp 398 45805
imp 45806 89
spec 45796 0 3262
mp 398 3262 44183
* 208 0
+ 45810 0
= 45811 0
spec 45802 0 3262
* 6 0
+ 45814 0
= 45815 1
mul0 208
law 45817
add0 45810
law 45819
subst 45816 45810 0 45818 45820
mp 45812 45813 45821
intro 45822
mp 45804 45809 45823
intro 45824
mp 45807 45808 45825
intro 45826
mp 45798 45799 45827
+ 742 5
= 45829 279
imp 45830 89
all 45831
imp 45832 89
imp 45833 89
imp 29277 45834
imp 45835 89
imp 45836 89
all 45837
imp 45838 89
mp 470 3262 3262
intro 45840
intro 45841
mp 472 3262 45842
intro 45843
dne 45844
+ 40791 5
= 45846 732
imp 45847 89
all 45848
imp 45849 89
imp 45850 89
imp 36708 45851
imp 45852 89
imp 45853 89
all 45854
imp 45855 89
= 6 279
imp 45857 89
= 15487 732
imp 45859 89
all 45860
imp 45861 89
+ 742 183
= 45863 279
imp 45864 89
all 45865
imp 45866 89
imp 45867 89
imp 45862 45868
imp 45869 89
spec 45854 6 3262
imp 12058 89
= 15492 5
imp 45873 89
all 45874
imp 45875 89
imp 45872 45876
imp 1636 45877
spec 225 6 3262
spec 45878 279 45879
mp 40012 45880 3262
mp 45858 45881 3262
mp 45862 3262 45882
+ 465 6
= 45884 183
spec 45865 1 3262
+ 739 183
= 45887 1
s 466
s 40782
= 45890 208
refl 45889
law 45892
subst 45891 466 17 3262 45893
addS 465 5
law 45895
subst 45888 45889 183 45894 45896
mp 45885 45886 45897
intro 45898
mp 45867 45883 45899
intro 45900
mp 45870 45871 45901
intro 45902
mp 45856 3262 45903
intro 45904
+ 742 0
= 45906 279
imp 45907 89
all 45908
imp 45909 89
imp 45910 89
imp 30104 45911
imp 45912 89
spec 45854 0 3262
spec 398 127 3262
mp 30104 3262 45915
* 279 208
+ 45917 0
= 45918 183
spec 45908 208 3262
+ 41193 0
= 45921 1
+ 465 279
= 41038 1
+ 64 1
+ 64 183
= 45925 45926
= 1 732
= 1 183
refl 6
law 45930
subst 45929 6 279 3262 45931
refl 279
law 45933
subst 45928 279 6 45932 45934
+ 58 6
refl 45936
law 45937
subst 45927 6 279 45935 45938
subst 45924 45884 183 45897 45939
mulS 279 1
law 45941
add0 45917
law 45943
subst 45922 45917 45923 45942 45944
subst 45922 45923 183 45940 45945
mp 45919 45920 45946
intro 45947
mp 45910 45916 45948
intro 45949
mp 45913 45914 45950
intro 45951
mp 45856 3262 45952
intro 45953
mp 45858 45905 45954
intro 45955
dne 45956
mp 45856 3262 45957
intro 45958
gen 45959
mp 469 45845 45960
intro 45961
dne 45962
intro 45963
mp 472 3262 40929
intro 45965
dne 45966
mp 464 45964 45967
mp 45839 3262 45968
intro 45969
gen 45970
mp 475 3262 45971
intro 45972
dne 45973
intro 45974
gen 45975
mp 45788 45828 45976
gen 45977
mp 478 45776 45978
intro 45979
= 8 279
imp 45981 89
all 45982
imp 45983 89
imp 45984 446
imp 407 45985
all 45986
imp 45987 450
imp 45988 89
imp 45989 89
imp 407 45990
imp 45991 89
imp 45992 89
all 45993
imp 45994 89
imp 458 45995
all 45996
imp 1662 446
imp 407 45998
all 45999
imp 46000 215
imp 46001 89
imp 46002 89
imp 407 46003
imp 46004 89
imp 46005 89
all 46006
imp 46007 89
ind 458
= 59 183
imp 46010 89
all 46011
imp 46012 89
imp 1662 46013
imp 407 46014
all 46015
imp 117 89
imp 46016 46017
imp 46018 89
imp 46019 89
imp 398 46020
imp 46021 89
spec 46006 208 3262
spec 196 0 3262
spec 5018 1 5019
spec 5017 0 46025
mp 407 46026 3262
mp 1662 46027 3262
mp 7220 46024 46028
intro 46029
dne 46030
intro 46031
intro 46032
gen 46033
mp 46016 3262 46034
mp 117 46035 33071
intro 46036
mp 46019 45809 46037
intro 46038
mp 46022 46023 46039
intro 46040
mp 46008 46009 46041
= 8 732
imp 46043 89
all 46044
imp 46045 89
imp 46046 446
imp 407 46047
all 46048
imp 794 89
imp 46049 46050
imp 46051 89
imp 46052 89
imp 407 46053
imp 46054 89
imp 46055 89
all 46056
imp 46057 89
* 5 183
= 263 46059
imp 46060 89
all 46061
imp 46062 89
* 17 279
= 59 46064
imp 46065 89
all 46066
imp 46067 89
imp 45984 46068
imp 407 46069
all 46070
= 128 46059
imp 46072 89
all 46073
imp 46074 89
imp 46075 89
imp 46071 46076
imp 46077 89
imp 46078 89
imp 46063 46079
imp 46080 89
spec 46056 45366 3262
spec 414 1 3262
spec 413 6 46083
mp 407 46084 3262
spec 398 5 3262
mp 30453 46085 46086
mp 46063 3262 46087
imp 45929 89
spec 23003 183 23004
imp 540 592
imp 407 46091
spec 46092 1 3262
mp 407 46093 3262
spec 429 17 29278
spec 224 183 41289
mp 45984 46096 3262
mp 46089 46097 3262
mp 464 46095 46098
mp 442 46094 46099
mp 446 46090 46100
mp 46068 3262 46101
intro 46102
= 64 46059
spec 46066 5 3262
= 12504 46064
subst 13905 1 183 3262 13925
* 1 279
= 465 46108
spec 66 183 3262
spec 46109 5 46110
subst 46106 183 1 46107 46111
mp 46104 46105 46112
intro 46113
mp 46068 3262 46114
intro 46115
mp 46089 46103 46116
intro 46117
dne 46118
intro 46119
intro 46120
gen 46121
mp 46071 3262 46122
= 8 46059
imp 46124 89
all 46125
imp 46126 89
spec 32212 1 32213
spec 32965 45366 46128
mp 136 46129 3262
spec 437 1 3262
spec 436 6 46131
mp 30453 46132 46086
mp 46127 46130 46133
mp 46075 46123 46134
intro 46135
mp 46078 46088 46136
intro 46137
mp 46081 46082 46138
intro 46139
intro 46140
mp 136 3262 3262
intro 46142
intro 46143
mp 451 3262 46144
intro 46145
dne 46146
mp 136 46141 46147
intro 46148
mp 449 3262 3262
intro 46150
intro 46151
mp 451 3262 46152
intro 46153
dne 46154
mp 449 46149 46155
intro 46156
mp 452 3262 3262
intro 46158
intro 46159
mp 454 3262 46160
intro 46161
dne 46162
mp 452 46157 46163
intro 46164
mp 454 3262 39978
intro 46166
dne 46167
mp 407 46165 46168
intro 46169
mp 455 46170 3262
mp 46058 3262 46171
intro 46172
gen 46173
mp 457 3262 46174
intro 46175
dne 46176
intro 46177
gen 46178
mp 45997 46042 46179
gen 46180
mp 460 45980 46181
intro 46182
= 128 22252
imp 46184 89
all 46185
imp 46186 89
imp 34927 136
imp 46187 46188
spec 32966 14277 32967
spec 46189 59 46190
= 5 14277
spec 41292 14277 41293
= 1 14279
subst 46194 14277 5 14278 14301
mp 46192 46193 46195
mp 34884 46191 46196
= 34919 163
imp 46198 89
all 46199
imp 46200 89
imp 407 46201
imp 29166 46202
spec 34597 51 34607
spec 46203 1 46204
mp 29162 46205 29184
mp 407 46206 3262
mp 34937 46197 46207
intro 46208
gen 46209
gen 46210
mp 438 46183 46211
intro 46212
= 34337 12079
imp 46214 89
all 46215
imp 46216 89
= 13357 18
imp 46218 89
all 46219
imp 46220 89
imp 46221 4391
all 46222
spec 181 5 3262
spec 46223 1 46224
spec 179 51 46225
= 184 12079
imp 46227 89
all 46228
imp 46229 89
= 34337 183
imp 46231 89
all 46232
imp 46233 89
= 34350 279
imp 46235 89
all 46236
imp 46237 89
imp 1636 34354
imp 46238 46239
spec 34388 6 34389
spec 46240 2387 46241
= 12079 6
imp 12084 34354
spec 125 12079 3262
spec 46244 6 46245
subst 45929 6 3173 12101 45931
subst 12084 3173 6 46247 12082
mp 46243 46246 46248
mp 46234 46242 46249
= 7 12079
imp 46251 89
all 46252
imp 46253 89
imp 201 1636
imp 30160 46255
spec 14716 208 14717
spec 46256 2387 46257
mp 188 46258 3262
= 208 2387
spec 34795 2387 34796
subst 34800 2387 263 34799 34811
subst 34794 263 2387 46262 34813
mp 46260 46261 46263
mp 46254 46259 46264
mp 46230 46250 46265
mp 46217 46226 46266
intro 46267
gen 46268
gen 46269
mp 431 46213 46270
intro 46271
= 1800 525
imp 46273 89
all 46274
imp 46275 89
* 127 64
= 46277 69
spec 46274 64 3262
* 142 12732
= 46280 1
* 416 5
* 1413 17
= 46283 12504
refl 46282
law 46285
subst 46284 416 17 3262 46286
= 1 46283
spec 12526 5 14458
subst 46288 46282 46277 46289 46286
subst 46281 46282 69 46287 46290
mp 46278 46279 46291
intro 46292
mp 46276 3262 46293
intro 46294
gen 46295
mp 419 3262 46296
intro 46297
dne 46298
intro 46299
gen 46300
gen 46301
gen 46302
mp 428 46272 46303
intro 46304
+ 16130 1
= 46306 69
imp 46307 89
all 46308
imp 46309 89
= 263 16130
imp 46311 89
all 46312
imp 46313 89
= 46306 5
imp 46315 89
all 46316
imp 46317 89
imp 46318 407
imp 46314 46319
spec 5018 16130 5019
spec 46320 59 46321
= 51 16130
= 51 1
imp 46324 407
spec 125 51 3262
spec 46325 16130 46326
= 1 16130
refl 16130
law 46329
subst 46328 16130 51 16212 46330
mp 46323 46327 46331
mp 46314 46322 46332
= 46306 163
imp 46334 89
all 46335
imp 46336 89
imp 407 46337
imp 666 46338
= 41483 1413
imp 46340 89
all 46341
imp 46342 89
imp 123 46343
imp 536 46344
all 46345
spec 41498 5 41499
spec 46346 51 46347
spec 46339 1 46348
mp 403 46349 3262
mp 407 46350 3262
mp 46310 46333 46351
intro 46352
intro 46353
gen 46354
gen 46355
mp 415 46305 46356
intro 46357
gen 30459
mp 399 46358 46359
intro 46360
= 51 255
imp 46362 89
all 46363
imp 46364 89
imp 46365 89
imp 253 46366
imp 46367 89
= 51 294
imp 46369 89
all 46370
imp 46371 89
imp 46372 89
imp 291 46373
imp 46374 89
+ 23891 5109
s 46376
+ 46377 1
= 46378 327
imp 46379 89
all 46380
imp 46381 89
+ 332 46376
= 51 46383
imp 46384 89
all 46385
imp 46386 89
imp 46387 89
imp 46382 46388
imp 46389 89
+ 17 2722
s 46391
+ 46392 1
= 46393 346
imp 46394 89
all 46395
imp 46396 89
+ 351 46391
= 308 46398
imp 46399 89
all 46400
imp 46401 89
imp 46402 89
imp 46397 46403
imp 46404 89
imp 46405 89
imp 46390 46406
imp 46407 89
imp 317 46408
imp 46375 46409
imp 284 46410
all 46411
all 46412
all 46413
imp 46368 369
imp 46415 89
imp 46416 89
imp 46414 46417
imp 46418 89
imp 46419 89
imp 278 46420
imp 46421 89
imp 46422 89
imp 46368 46423
imp 46424 89
imp 46425 89
all 46426
imp 46427 89
imp 46428 89
all 46429
imp 46430 89
imp 46431 89
all 46432
imp 46433 89
spec 390 51 3262
* 279 51
s 46436
= 184 46437
imp 46438 89
all 46439
imp 46440 89
* 1 46437
+ 46442 17
= 51 46443
imp 46444 89
all 46445
imp 46446 89
imp 46447 89
imp 46441 46448
imp 46449 89
s 20410
+ 46451 1
* 325 51
s 46453
= 46452 46454
imp 46455 89
all 46456
imp 46457 89
* 1 46454
+ 46459 20410
= 51 46460
imp 46461 89
all 46462
imp 46463 89
imp 46464 89
imp 46458 46465
imp 46466 89
s 20346
+ 46468 1
= 46469 346
imp 46470 89
all 46471
imp 46472 89
+ 351 20346
= 308 46474
imp 46475 89
all 46476
imp 46477 89
imp 46478 89
imp 46473 46479
imp 46480 89
imp 46481 89
imp 46467 46482
imp 46483 89
imp 317 46484
imp 46450 46485
imp 284 46486
all 46487
all 46488
all 46489
imp 16144 369
imp 46491 89
imp 46492 89
imp 46490 46493
imp 46494 89
imp 46495 89
imp 278 46496
imp 46497 89
imp 46498 89
imp 16144 46499
imp 46500 89
imp 46501 89
all 46502
imp 46503 89
imp 46504 89
all 46505
imp 46506 89
spec 46432 51 3262
= 0 271
imp 46509 89
all 46510
imp 46511 89
imp 46512 89
imp 269 46513
imp 46514 89
= 0 310
imp 46516 89
all 46517
imp 46518 89
imp 46519 89
imp 307 46520
imp 46521 89
+ 12646 1767
s 46523
+ 46524 1
= 46525 46454
imp 46526 89
all 46527
imp 46528 89
+ 46459 46523
= 51 46530
imp 46531 89
all 46532
imp 46533 89
imp 46534 89
imp 46529 46535
imp 46536 89
+ 17 1274
s 46538
+ 46539 1
= 46540 346
imp 46541 89
all 46542
imp 46543 89
+ 351 46538
= 0 46545
imp 46546 89
all 46547
imp 46548 89
imp 46549 89
imp 46544 46550
imp 46551 89
imp 46552 89
imp 46537 46553
imp 46554 89
imp 46522 46555
imp 46450 46556
imp 284 46557
all 46558
all 46559
all 46560
imp 46515 89
imp 16144 46562
imp 46563 89
imp 46564 89
imp 46561 46565
imp 46566 89
imp 46567 89
imp 46515 46568
imp 46569 89
imp 46570 89
imp 16144 46571
imp 46572 89
imp 46573 89
all 46574
imp 46575 89
spec 46505 0 3262
= 263 16131
imp 46578 89
all 46579
imp 46580 89
+ 16136 0
= 0 46582
imp 46583 89
all 46584
imp 46585 89
imp 46586 89
imp 46581 46587
imp 46588 89
= 7 46437
imp 46590 89
all 46591
imp 46592 89
+ 46442 5
= 0 46594
imp 46595 89
all 46596
imp 46597 89
imp 46598 89
imp 46593 46599
imp 46600 89
s 1414
+ 46602 1
= 46603 46454
imp 46604 89
all 46605
imp 46606 89
+ 46459 1414
= 51 46608
imp 46609 89
all 46610
imp 46611 89
imp 46612 89
imp 46607 46613
imp 46614 89
s 1420
+ 46616 1
= 46617 46454
imp 46618 89
all 46619
imp 46620 89
+ 46459 1420
= 0 46622
imp 46623 89
all 46624
imp 46625 89
imp 46626 89
imp 46621 46627
imp 46628 89
imp 46629 89
imp 46615 46630
imp 46631 89
imp 46601 46632
imp 46450 46633
imp 284 46634
all 46635
all 46636
all 46637
imp 46589 89
imp 16144 46639
imp 46640 89
imp 46641 89
imp 46638 46642
imp 46643 89
imp 46644 89
imp 46589 46645
imp 46646 89
imp 46647 89
imp 16144 46648
imp 46649 89
spec 46574 51 3262
= 16192 16131
spec 46579 51 3262
mp 46652 46653 16217
intro 46654
mp 46581 3262 46655
+ 16230 0
= 0 46657
spec 46584 0 3262
= 1 46657
= 46657 1
+ 0 0
add0 0
law 46663
= 46657 15137
refl 46657
law 46666
subst 46665 16230 0 16246 46667
subst 46661 46662 0 46664 46668
subst 46660 46657 0 46669 46667
mp 46658 46659 46670
intro 46671
mp 46586 46656 46672
intro 46673
mp 46589 3262 46674
= 280 127
imp 46676 89
all 46677
imp 46678 89
spec 196 17 3262
= 733 0
imp 46681 89
all 46682
imp 46683 89
imp 112 14713
imp 46684 46685
spec 36164 0 36165
spec 46686 17 46687
mp 284 46688 3262
mp 29299 46689 29301
mp 46679 46680 46690
intro 46691
dne 46692
intro 46693
intro 46694
intro 46695
gen 46696
gen 46697
gen 46698
mp 46638 3262 46699
mp 46589 16256 46674
intro 46701
mp 46641 46700 46702
intro 46703
mp 46644 46675 46704
intro 46705
mp 46647 16256 46706
intro 46707
mp 46650 46651 46708
intro 46709
mp 46576 46577 46710
intro 46711
mp 46507 46508 46712
intro 46713
mp 46434 46435 46714
intro 46715
gen 46716
gen 46717
mp 394 46361 46718
intro 46719
imp 132 89
= 236 235
= 235 28998
imp 46723 29330
imp 15109 46724
= 28998 236
imp 46726 1486
imp 4391 46727
all 46728
spec 241 5 3262
spec 46729 17 46730
spec 46725 1 46731
imp 46050 540
spec 221 17 3262
spec 46733 5 46734
mp 46721 46735 3262
mp 551 46732 46736
* 127 6
= 1 46738
refl 235
law 46740
subst 46739 235 236 3262 46741
mp 46722 46737 46742
subst 1696 5 17 46743 14466
mp 37 3262 46744
intro 46745
= 28998 235
imp 46747 14080
imp 147 46748
* 142 208
= 46750 236
imp 46751 25573
imp 31730 46752
all 46753
spec 241 17 3262
spec 46754 5 46755
spec 46749 1 46756
mp 132 46757 3262
mp 237 46758 3262
mp 37 3262 46759
intro 46760
mp 46721 46746 46761
intro 46762
dne 46763
intro 46764
gen 46765
gen 46766
gen 46767
mp 245 46720 46768
intro 46769
= 45366 0
= 142 143
= 1 24783
refl 29661
law 46774
subst 46773 29661 127 29663 46775
subst 46772 0 1 18838 46776
subst 7557 128 17 3262 46777
intro 46778
= 45925 0
= 42483 0
imp 46781 206
spec 233 64 3262
spec 46782 1 46783
+ 12732 5
= 46785 1
= 1 46059
mulS 1 5
law 46788
refl 45366
law 46790
subst 46787 45366 45925 46789 46791
subst 46786 45366 0 3262 46792
mp 46780 46784 46793
mp 206 46779 46794
intro 46795
+ 46738 45366
+ 46738 0
= 46797 46798
+ 1 46059
= 46800 15137
= 46059 0
imp 46801 46802
+ 1 46064
= 46804 13
= 46064 5
imp 46805 46806
all 46807
spec 46 45366 3262
spec 46808 0 46809
spec 46803 46738 46810
* 142 183
+ 46812 46059
= 46813 1
* 128 6
* 13356 183
= 46816 1
* 17 6
* 127 183
= 46819 1
+ 46812 0
= 1 46821
add0 46738
law 46823
refl 46798
law 46825
subst 46822 46798 46738 46824 46826
= 1 46812
refl 46738
law 46829
subst 46828 46738 46818 3262 46830
subst 46820 46738 46798 46827 46831
* 1 183
= 46816 46833
refl 46815
law 46835
subst 46834 128 17 3262 46836
subst 46817 46818 46798 46832 46837
+ 2372 127
+ 64 46839
+ 1 46840
= 1 46816
* 13485 3173
+ 5 142
* 46844 5606
= 46845 1
+ 1 64
+ 46847 46839
+ 44435 1
+ 5 42483
= 46849 46850
spec 22 64 41859
spec 46851 46839 46852
* 1 3173
* 127 3173
+ 46854 46855
* 5 5606
* 142 5606
+ 46857 46858
= 46859 1
+ 46847 46855
+ 44435 46858
= 46862 46849
= 46858 1
+ 127 2372
spec 12623 2372 12624
+ 22252 163
+ 25764 161
= 46868 1
+ 127 163
+ 142 161
= 46871 143
refl 46870
law 46873
subst 46872 163 2372 21453 46874
= 46868 44716
spec 53 127 3262
refl 46867
law 46878
subst 46876 22252 127 46877 46879
subst 46869 46870 46865 46875 46880
* 142 263
+ 25764 1800
= 46882 46883
spec 44502 51 44503
spec 46884 5 46885
subst 46864 46867 46865 46881 46886
subst 46864 46865 46839 46866 46887
refl 46861
law 46889
subst 46863 46855 46839 46888 46890
+ 1 46858
= 46859 46892
= 46857 1
+ 52 64
+ 14277 12732
+ 1 12732
= 46896 46897
refl 46895
law 46899
subst 46898 52 1 34898 46900
spec 41965 5 41966
subst 46894 46895 46847 46901 46902
refl 46856
law 46904
subst 46893 46854 46847 46903 46905
subst 46860 46861 46848 46891 46906
* 46844 1
+ 59 1800
= 46908 46909
spec 79 127 41976
spec 46910 3173 46911
subst 46846 46856 46848 46907 46912
subst 46846 46848 46841 46853 46913
* 13485 6
* 46844 183
= 46916 46908
refl 46915
law 46918
subst 46917 6 3173 12101 46919
spec 12623 1 12624
subst 46834 128 13485 46921 46836
subst 46817 46915 46843 46920 46922
subst 46817 46843 46841 46914 46923
subst 46842 46815 46841 46924 46836
+ 46839 46847
+ 2029 142
+ 46927 44435
= 46928 1
+ 64 127
+ 1 46930
+ 2372 46931
+ 12732 142
+ 5 46933
+ 2029 46934
= 46935 1
+ 2372 46930
+ 1 46937
+ 2029 46933
+ 5 46939
= 46940 8
+ 2029 42483
+ 12732 22910
= 46942 46943
spec 44622 64 44623
spec 46944 127 46945
refl 46938
law 46947
subst 46941 46937 46840 46946 46948
spec 44622 1 44623
spec 43705 46930 46950
subst 46936 46938 46841 46949 46951
+ 127 46847
+ 2372 46953
+ 142 44435
+ 2029 46955
= 46956 22910
= 46955 1
+ 127 64
+ 1 46959
+ 142 12732
+ 5 46961
= 46962 8
spec 12623 64 12624
refl 46960
law 46965
subst 46963 46959 46930 46964 46966
spec 13341 64 42271
subst 46958 46960 46931 46967 46968
refl 46954
law 46970
subst 46957 46953 46931 46969 46971
+ 46927 1
+ 2029 143
= 46973 46974
+ 2599 5
+ 46976 1
= 46977 44619
all 46978
spec 23 2372 3262
spec 46979 127 46980
spec 46975 46847 46981
subst 46929 46954 46932 46972 46982
subst 46929 46932 46841 46952 46983
+ 46839 45366
+ 46927 46059
= 46986 46973
= 46059 1
= 46059 59
subst 46989 6 3173 12101 46791
subst 46988 46854 46847 46903 46990
refl 46985
law 46992
subst 46987 45366 46847 46991 46993
= 46813 46800
= 46812 1
= 46812 1800
subst 46997 6 3173 12101 46830
subst 46996 46855 46839 46888 46998
refl 46797
law 47000
subst 46995 46738 46839 46999 47001
subst 46814 46985 46926 46994 47002
subst 46814 46926 46841 46984 47003
subst 46814 46841 46815 46925 47004
subst 46814 46815 46798 46838 47005
mp 46799 46811 47006
mp 46771 46796 47007
mp 14080 3262 47008
intro 47009
gen 47010
mp 131 3262 47011
intro 47012
dne 47013
intro 47014
intro 47015
gen 47016
gen 47017
gen 47018
mp 242 46770 47019
intro 47020
+ 5 208
= 47022 0
= 208 0
imp 47023 47024
imp 232 47025
all 47026
= 15137 0
imp 47028 15140
ind 232
mp 47029 47030 15156
= 9 0
nz 8
law 47033
s 18
= 47035 1
+ 17 6
= 1 47037
addS 5 1
law 47039
refl 47022
law 47041
subst 47038 47022 9 47040 47042
subst 47036 47022 0 3262 47043
mp 47032 47034 47044
intro 47045
dne 47046
intro 47047
intro 47048
gen 47049
mp 47027 47031 47050
gen 47051
mp 234 47021 47052
intro 47053
spec 14716 1 14717
spec 16518 5 47055
spec 15764 1 15765
mp 123 47057 3262
mp 202 47058 3262
mp 201 47056 47059
mp 219 47060 3262
mp 16260 16261 47061
intro 47062
dne 47063
intro 47064
intro 47065
gen 47066
gen 47067
mp 230 47054 47068
intro 47069
mp 207 45681 3262
= 733 127
imp 47072 89
all 47073
imp 47074 89
spec 47073 1 3262
+ 732 5
= 47077 1
= 1 148
refl 150
law 47080
subst 47079 150 17 3262 47081
subst 1676 17 150 47082 7295
= 47077 143
+ 51 13485
+ 127 208
+ 142 6
= 1 47087
= 47087 1
+ 127 263
+ 142 3173
= 47091 1
+ 51 128
+ 51 13356
= 47094 263
refl 47093
law 47096
subst 47095 128 13485 46921 47097
+ 142 263
+ 51 143
= 47099 47100
spec 42263 51 42264
spec 47101 1 47102
subst 47092 47093 47085 47098 47103
= 47087 143
refl 47086
law 47106
subst 47105 208 263 34813 47107
subst 47089 47090 47085 47104 47108
subst 47088 47086 47085 47109 47107
+ 24738 5
= 47111 1
+ 24738 1
= 47113 47100
spec 22443 127 22444
spec 47114 1 47115
subst 47112 47093 47085 47098 47116
= 47077 13
refl 280
law 47119
subst 47118 279 22248 42786 47120
subst 47078 34833 47085 47117 47121
subst 47078 47085 47086 47110 47122
subst 47084 208 5 36677 47123
subst 47078 150 17 47083 47124
mp 16513 47076 47125
intro 47126
mp 47075 3262 47127
intro 47128
gen 47129
mp 211 47071 47130
intro 47131
dne 47132
mp 16516 3262 47133
intro 47134
= 127 128
= 1 29661
refl 12087
law 47138
subst 47137 12087 17 44569 47139
subst 47136 0 1 18838 47140
subst 14998 25 5 3262 47141
mp 37 3262 47142
intro 47143
dne 47144
mp 16516 3262 47145
intro 47146
mp 207 47135 47147
intro 47148
dne 47149
mp 16516 3262 47150
intro 47151
gen 47152
mp 122 3262 47153
intro 47154
dne 47155
intro 47156
intro 47157
gen 47158
gen 47159
mp 226 47070 47160
intro 47161
= 8 183
imp 47163 89
all 47164
imp 47165 89
imp 16671 47166
all 47167
imp 221 47168
all 47169
imp 112 89
imp 47171 1662
all 47172
ind 221
mp 112 3262 19957
intro 47175
dne 47176
intro 47177
gen 47178
mp 47173 47174 47179
spec 190 1 3262
spec 189 17 47181
spec 46733 1 3262
imp 794 30128
spec 190 17 3262
spec 47184 1 47185
mp 136 47186 3262
subst 14713 208 5 36677 47187
mp 16516 3262 47188
intro 47189
mp 450 47183 47190
mp 442 47182 47191
subst 46046 208 5 36677 47192
mp 29193 3262 47193
intro 47194
gen 47195
mp 211 47071 47196
intro 47197
dne 47198
mp 47166 3262 47199
intro 47200
spec 112 6 3262
subst 45984 0 1 18838 47202
mp 47166 3262 47203
intro 47204
mp 207 47201 47205
intro 47206
dne 47207
intro 47208
gen 47209
intro 47210
gen 47211
mp 47170 47180 47212
mp 222 47162 47213
intro 47214
imp 47024 89
= 6 208
imp 47217 89
all 47218
imp 47219 89
imp 47216 47220
imp 213 47221
all 47222
imp 15140 89
= 0 208
imp 47225 89
all 47226
imp 47227 89
imp 47224 47228
ind 213
mp 15140 3262 5036
intro 47231
dne 47232
intro 47233
mp 47229 47230 47234
= 208 208
spec 47218 1 3262
refl 208
law 47238
mp 47236 47237 47239
intro 47240
intro 47241
intro 47242
gen 47243
mp 47223 47235 47244
mp 214 47215 47245
intro 47246
mp 201 47056 3262
spec 124 5 34895
subst 1696 5 1 3262 14466
mp 13905 47249 47250
mp 219 47248 47251
mp 16260 16261 47252
intro 47253
intro 47254
gen 47255
gen 47256
mp 205 47247 47257
intro 47258
nz 1
law 47260
= 47022 12085
+ 1 6
= 47263 15137
= 6 0
imp 47264 47265
+ 1 183
= 47267 13
= 183 5
imp 47268 47269
all 47270
spec 46 208 3262
spec 47271 0 47272
spec 47266 5 47273
= 47037 1
= 1 12087
refl 12085
law 47277
subst 47276 12085 5 12091 47278
subst 44194 5 12085 47279 3262
+ 17 3173
= 47281 1
+ 17 263
= 47283 44202
spec 42113 51 42114
spec 47284 1 47285
subst 47282 22441 44191 44201 47286
= 47037 25
subst 47288 208 263 34813 47042
subst 47275 43214 44191 47287 47289
subst 47275 44191 7 44212 47290
subst 47275 7 12085 47280 47291
mp 47262 47274 47292
mp 47024 47261 47293
mp 89 3262 47294
intro 47295
gen 47296
mp 194 3262 47297
intro 47298
dne 47299
intro 47300
gen 47301
mp 197 47259 47302
intro 47303
spec 30158 1 3262
+ 279 5
= 47306 208
= 1 150
refl 25
law 47309
subst 47308 25 5 3262 47310
subst 1696 5 25 47311 14466
= 47306 1
+ 51 42
s 25
s 150
= 1 47316
= 47316 1
+ 42 51
+ 31241 51
= 47320 1
+ 1 5606
spec 43215 17 43217
+ 1 2370
+ 5 20695
= 47325 8
refl 47324
law 47327
subst 47326 2370 5606 21966 47328
+ 31241 1
= 47330 42111
spec 22 17 41859
spec 47331 51 47332
subst 47321 47324 47322 47329 47333
subst 47321 47322 47314 47323 47334
s 42
= 1 47320
+ 42 0
s 47338
+ 31241 0
s 47340
= 47341 208
add0 42
law 47343
refl 47339
law 47345
subst 47342 47338 42 47344 47346
addS 42 0
law 47348
subst 47321 47339 47336 47347 47349
refl 47319
law 47351
subst 47337 47319 47336 47350 47352
= 47316 208
refl 47315
law 47355
subst 47354 25 42 31268 47356
subst 47318 47336 47319 47353 47357
subst 47318 47319 47314 47335 47358
subst 47317 47315 47314 47359 47356
+ 22248 5
= 47361 1
+ 51 150
= 47363 263
refl 44202
law 47365
subst 47364 25 42 31268 47366
= 34833 47093
spec 22443 17 22444
spec 47368 1 47369
subst 47362 44202 47314 47367 47370
= 47306 13
refl 184
law 47373
subst 47372 183 5606 44579 47374
subst 47313 34783 47314 47371 47375
subst 47313 47314 47315 47360 47376
subst 47307 25 5 47312 47377
mp 185 47305 47378
intro 47379
mp 30160 3262 47380
intro 47381
gen 47382
mp 122 3262 47383
intro 47384
dne 47385
intro 47386
gen 47387
gen 47388
mp 191 47304 47389
intro 47390
spec 145 1 3262
+ 128 5
= 47393 18
= 13357 128
= 13356 127
imp 47395 47396
= 34409 8
= 13178 5
imp 47398 47399
all 47400
spec 40 128 3262
spec 47401 17 47402
spec 47397 5 47403
+ 13356 17
= 47405 1
+ 1 31241
+ 148 5
= 1 47408
= 47408 1
+ 2919 5
= 47411 1
+ 5 13485
spec 32 127 42129
+ 17 13356
= 47415 25
refl 42111
law 47417
subst 47416 128 13485 46921 47418
+ 2919 1
+ 17 143
= 47420 47421
spec 41823 127 41824
spec 47422 1 47423
subst 47412 42111 47413 47419 47424
subst 47412 47413 47407 47414 47425
= 47408 13
refl 174
law 47428
subst 47427 150 31241 31540 47429
subst 47410 47330 47407 47426 47430
subst 47409 174 47407 47431 47429
+ 13485 5
+ 46844 17
= 47434 1
+ 1 150
+ 5 148
= 47437 8
refl 47436
law 47439
subst 47438 150 31241 31540 47440
+ 46844 1
= 47442 13340
spec 22 127 41859
spec 47443 5 47444
subst 47435 47436 47407 47441 47445
= 47405 42
refl 47393
law 47448
subst 47447 128 13485 46921 47449
subst 47406 47433 47407 47446 47450
subst 47406 47407 174 47432 47451
subst 47406 174 18 3262 47452
mp 47394 47404 47453
mp 129 47392 47454
intro 47455
mp 147 3262 47456
intro 47457
gen 47458
mp 177 3262 47459
intro 47460
dne 47461
intro 47462
gen 47463
gen 47464
gen 47465
mp 182 47391 47466
intro 47467
+ 2243 1
= 47469 161
imp 47470 89
all 47471
imp 47472 89
+ 12451 1
= 47474 2243
imp 47475 89
all 47476
imp 47477 89
+ 2372 1800
+ 2243 47479
= 47480 161
spec 47476 47479 3262
+ 2029 64
+ 12451 47483
= 47484 2375
= 1 13176
refl 648
law 47487
subst 47486 648 142 3262 47488
subst 6967 142 648 47489 6976
* 13176 5
+ 2029 47491
+ 12451 47492
* 13176 1
= 47493 47494
= 1 13356
refl 128
law 47497
subst 47496 128 17 3262 47498
subst 1676 17 128 47499 7295
= 47493 1
+ 2372 2599
+ 12500 47502
+ 64 47503
* 648 128
* 13176 13356
= 1 47506
= 47506 1
+ 5 308
* 47509 13485
+ 17 285
* 47511 46844
= 47512 1
+ 64 2372
+ 12500 2599
+ 47514 47515
+ 12732 2029
+ 1274 12812
+ 47517 47518
= 47519 1
+ 2372 47515
+ 64 47521
+ 2029 47518
+ 12732 47523
= 47524 42483
+ 2029 12887
+ 1274 22910
= 47526 47527
spec 44622 12500 44623
spec 47528 2599 47529
refl 47522
law 47531
subst 47525 47521 47503 47530 47532
+ 47517 1
= 47534 46943
spec 42585 2372 42586
spec 47535 47515 47536
subst 47520 47522 47504 47533 47537
* 5 13485
* 308 13485
+ 47539 47540
* 17 46844
* 285 46844
+ 47542 47543
= 47544 1
+ 47514 47540
+ 47517 47543
= 47547 47534
= 47543 1
+ 1275 2243
+ 2935 12451
= 47551 1
+ 12500 2243
+ 1274 12451
= 47554 12887
spec 12537 127 12538
refl 47553
law 47557
subst 47555 2243 2599 47556 47558
+ 1 12451
= 47551 47560
refl 47550
law 47562
subst 47561 1275 12500 12539 47563
subst 47552 47553 47515 47559 47564
spec 31988 1 31989
spec 24947 127 47566
subst 47549 47550 47515 47565 47567
refl 47546
law 47569
subst 47548 47540 47515 47568 47570
+ 1 47543
= 47544 47572
= 47542 1
+ 59 2372
+ 69 2029
= 47576 22911
refl 47575
law 47578
subst 47577 59 64 21409 47579
spec 21428 1 21429
spec 72 127 47581
subst 47574 47575 47514 47580 47582
refl 47541
law 47584
subst 47573 47539 47514 47583 47585
subst 47545 47546 47516 47571 47586
* 47511 1
+ 70 2488
= 47588 47589
* 150 1
+ 416 59
= 47591 47592
all 47593
spec 80 5 3262
spec 47594 308 47595
spec 47590 13485 47596
subst 47513 47541 47516 47587 47597
subst 47513 47516 47504 47538 47598
* 47509 128
* 47511 13356
= 47601 47588
refl 47600
law 47603
subst 47602 128 13485 46921 47604
* 1 13356
= 47506 47606
spec 31335 5 31336
refl 47505
law 47609
subst 47607 648 47509 47608 47610
subst 47508 47600 47510 47605 47611
subst 47508 47510 47504 47599 47612
subst 47507 47505 47504 47613 47610
+ 12500 2372
+ 64 47615
+ 2599 47616
+ 1274 2029
+ 12732 47618
+ 12812 47619
= 47620 1
+ 2599 47615
+ 64 47622
+ 12812 47618
+ 12732 47624
= 47625 42483
= 47624 1
+ 2599 2372
+ 12500 47628
+ 12812 2029
+ 1274 47630
= 47631 12887
+ 12812 1
+ 1 12812
= 47633 47634
spec 15 2599 3262
spec 47635 2372 47636
refl 47629
law 47638
subst 47632 47628 47502 47637 47639
+ 12812 12887
+ 1274 47633
= 47641 47642
+ 15259 8
+ 15259 1
+ 5 47645
= 47644 47646
all 47647
spec 34 2599 3262
spec 47648 12500 47649
spec 47643 2372 47650
subst 47627 47629 47503 47640 47651
refl 47623
law 47653
subst 47626 47622 47503 47652 47654
+ 12812 42483
+ 12732 47633
= 47656 47657
spec 47648 64 47649
spec 47658 47615 47659
subst 47621 47623 47504 47655 47660
* 648 1
+ 2372 47662
+ 2599 47663
+ 12812 47492
= 47665 47633
= 47492 1
+ 64 12500
+ 2372 47668
+ 12732 1274
+ 2029 47670
= 47671 1
+ 2372 12500
+ 64 47673
+ 2029 1274
+ 12732 47675
= 47676 42483
spec 22912 12500 22913
refl 47674
law 47679
subst 47677 47673 47615 47678 47680
spec 46944 12500 46945
subst 47672 47674 47616 47681 47682
= 47492 22910
= 47491 1
* 47509 1
* 47511 5
= 47687 1
+ 59 1275
+ 69 2935
= 47690 1
+ 64 1275
+ 12732 2935
= 47693 42483
refl 47692
law 47695
subst 47694 1275 12500 12539 47696
= 47690 13456
refl 47689
law 47699
subst 47698 59 64 21409 47700
subst 47691 47692 47668 47697 47701
spec 47590 1 47596
subst 47688 47689 47668 47702 47703
= 47491 64
refl 47662
law 47706
subst 47705 648 47509 47608 47707
subst 47685 47686 47668 47704 47708
refl 47663
law 47710
subst 47684 47662 47668 47709 47711
subst 47667 47669 47616 47683 47712
refl 47664
law 47714
subst 47666 47663 47616 47713 47715
+ 1 47492
= 47493 47717
+ 2243 47663
refl 47719
law 47720
subst 47718 2243 2599 47556 47721
subst 47501 47664 47617 47716 47722
subst 47501 47617 47504 47661 47723
subst 47501 47504 47505 47614 47724
subst 47495 128 17 47500 47725
subst 47485 648 142 47490 47726
mp 47481 47482 47727
intro 47728
mp 47478 3262 47729
intro 47730
gen 47731
mp 131 3262 47732
intro 47733
dne 47734
mp 47473 3262 47735
intro 47736
gen 47737
mp 146 3262 47738
intro 47739
dne 47740
intro 47741
intro 47742
gen 47743
gen 47744
gen 47745
gen 47746
mp 173 47468 47747
intro 47748
+ 2954 1
= 47750 148
imp 47751 89
all 47752
imp 47753 89
+ 13076 1
= 47755 2954
imp 47756 89
all 47757
imp 47758 89
+ 2954 8
= 47760 148
spec 47757 8 3262
+ 13076 18
= 47763 13485
+ 13176 1
= 47763 47765
= 47763 1
+ 5 13292
+ 1 47768
+ 648 128
+ 13176 13356
= 1 47771
= 47771 1
+ 47509 13485
+ 47511 46844
= 47775 1
+ 1 13292
+ 5 47777
spec 32 13292 42129
+ 308 13485
+ 5 47780
+ 285 46844
+ 17 47782
= 47783 25
= 47782 1
+ 1 2954
+ 5 13076
= 47787 8
spec 31335 127 31336
refl 47786
law 47790
subst 47788 2954 13292 47789 47791
+ 292 8
+ 5 5846
= 47793 47794
all 47795
spec 34 308 3262
spec 47796 1 47797
spec 31232 127 47798
subst 47785 47786 47777 47792 47799
refl 47781
law 47801
subst 47784 47780 47777 47800 47802
+ 47511 1
+ 17 3176
= 47804 47805
spec 41823 308 41824
spec 47806 13485 47807
subst 47776 47781 47778 47803 47808
subst 47776 47778 47769 47779 47809
+ 47509 128
+ 47511 13356
= 47812 47804
refl 47811
law 47814
subst 47813 128 13485 46921 47815
+ 1 13356
= 47771 47817
refl 47770
law 47819
subst 47818 648 47509 47608 47820
subst 47773 47811 47774 47816 47821
subst 47773 47774 47769 47810 47822
subst 47772 47770 47769 47823 47820
+ 13292 13
+ 13303 31663
= 47826 1
+ 1 47509
+ 127 47828
+ 5 47511
+ 142 47830
= 47831 1
+ 127 47509
+ 1 47833
+ 142 47511
+ 5 47835
= 47836 8
+ 142 25
= 47838 47421
spec 42263 5 42264
spec 47839 308 47840
refl 47834
law 47842
subst 47837 47833 47768 47841 47843
spec 13341 47509 42271
subst 47832 47834 47769 47844 47845
+ 308 13
+ 127 47847
+ 285 31663
+ 142 47849
= 47850 143
= 47849 1
+ 1 648
+ 5 13176
= 47854 8
refl 47853
law 47856
subst 47855 648 47509 47608 47857
spec 31232 5 47798
subst 47852 47853 47828 47858 47859
refl 47848
law 47861
subst 47851 47847 47828 47860 47862
+ 13303 1
+ 142 3176
= 47864 47865
= 31722 42260
all 47867
spec 23 127 3262
spec 47868 308 47869
spec 47866 13 47870
subst 47827 47848 47829 47863 47871
subst 47827 47829 47769 47846 47872
+ 13292 8
+ 13303 18
= 47875 47864
refl 47874
law 47877
subst 47876 8 13 31685 47878
+ 1 18
= 47763 47880
refl 47760
law 47882
subst 47881 2954 13292 47789 47883
subst 47767 47874 47825 47879 47884
subst 47767 47825 47769 47873 47885
subst 47767 47769 47770 47824 47886
subst 47766 128 17 47500 47887
subst 47764 648 142 47490 47888
mp 47761 47762 47889
intro 47890
mp 47759 3262 47891
intro 47892
gen 47893
mp 131 3262 47894
intro 47895
dne 47896
mp 47754 3262 47897
intro 47898
gen 47899
mp 146 3262 47900
intro 47901
dne 47902
intro 47903
intro 47904
gen 47905
gen 47906
gen 47907
gen 47908
mp 160 47749 47909
intro 47910
= 13339 17
spec 30146 8 3262
+ 308 18
= 47914 1
= 47914 13
= 1 13178
subst 47917 13356 127 3262 39682
subst 20930 127 13356 47918 20932
+ 1 46844
+ 13178 5
= 1 47921
= 47921 1
+ 13253 5
= 47924 1
+ 5 12622
spec 32 142 42129
+ 17 648
= 47928 25
spec 12704 1 12705
refl 13340
law 47931
subst 47929 143 12622 47930 47932
+ 13253 1
+ 17 5609
= 47934 47935
spec 41823 142 41824
spec 47936 1 47937
subst 47925 13340 47926 47933 47938
subst 47925 47926 47920 47927 47939
= 47921 13
spec 12704 5 12705
refl 13357
law 47943
subst 47941 13356 46844 47942 47944
subst 47923 47442 47920 47940 47945
subst 47922 13357 47920 47946 47944
+ 142 13
+ 308 31663
= 47949 1
+ 5 13178
= 47951 8
refl 47817
law 47953
subst 47952 13356 46844 47942 47954
spec 31233 1 31234
spec 42262 5 47956
subst 47950 47817 47920 47955 47957
= 47914 5609
refl 13339
law 47960
subst 47959 8 13 31685 47961
subst 47915 47948 47920 47958 47962
subst 47915 47920 13357 47947 47963
subst 47916 13356 127 47919 47964
subst 47915 128 17 47500 47965
mp 47912 47913 47966
intro 47967
mp 30148 3262 47968
intro 47969
gen 47970
mp 131 3262 47971
intro 47972
dne 47973
mp 4391 3262 47974
intro 47975
gen 47976
mp 131 3262 47977
intro 47978
dne 47979
intro 47980
intro 47981
gen 47982
gen 47983
gen 47984
mp 141 47911 47985
intro 47986
spec 121 0 3262
= 12087 1
subst 47989 5 1 3262 12091
mp 15146 47988 47990
intro 47991
intro 47992
gen 47993
gen 47994
mp 126 47987 47995
intro 47996
= 2387 208
spec 115 51 3262
= 1 6
subst 48000 208 263 34813 47239
subst 34801 263 208 48001 34799
mp 47998 47999 48002
intro 48003
gen 48004
mp 118 47997 48005
intro 48006
spec 110 1 3262
mp 3 48008 29861
intro 48009
gen 48010
mp 113 48007 48011
intro 48012
= 15137 1
spec 105 0 3262
mp 48014 48015 15152
intro 48016
gen 48017
mp 108 48013 48018
intro 48019
= 25322 0
spec 100 0 3262
mul0 1
law 48023
mp 48021 48022 48024
intro 48025
gen 48026
mp 103 48020 48027
intro 48028
spec 95 1 3262
mp 56 48030 42387
intro 48031
gen 48032
mp 98 48029 48033
intro 48034
spec 90 51 3262
mp 53 48036 34898
intro 48037
gen 48038
mp 93 48035 48039
intro 48040
* 69 208
* 17 236
= 48042 48043
imp 84 48044
all 48045
* 59 0
* 5 25322
= 48047 48048
ind 84
* 69 0
= 48051 1
= 10990 70
= 1 14240
refl 25322
law 48055
subst 48054 25322 0 48024 48056
refl 14240
law 48058
subst 48053 0 25322 48057 48059
= 1 10990
mul0 5
law 48062
subst 48061 14240 0 48063 48059
subst 4991 14240 48048 48060 48064
mul0 59
law 48066
subst 48052 0 48048 48065 48067
mp 48049 48050 48068
* 525 6
= 48070 1
+ 82 69
+ 21021 525
= 48073 1
+ 83 69
+ 44848 525
= 48076 1
+ 59 5
* 17 48078
+ 69 17
* 127 48080
= 48081 416
= 1 46818
mulS 5 1
law 48084
refl 236
law 48086
subst 48083 236 48078 48085 48087
refl 48079
law 48089
subst 48082 48078 236 48088 48090
= 1 48081
* 127 1109
+ 44848 416
= 48093 48094
spec 12894 59 12895
spec 48095 5 48096
subst 48092 48079 48075 48097 48090
subst 48077 48079 48043 48091 48098
= 48073 17919
refl 48072
law 48101
subst 48100 82 83 3262 48102
subst 48074 48075 48043 48099 48103
mulS 69 1
law 48105
subst 48071 48072 48043 48104 48106
intro 48107
gen 48108
mp 48046 48069 48109
gen 48110
gen 48111
mp 87 48041 48112
intro 48113
* 2905 5
= 48115 1
* 1 18
* 5 2905
= 48118 1
+ 12504 64
+ 2372 12732
= 48121 1
+ 70 64
+ 163 12732
= 48124 29612
spec 66 1 3262
spec 65 5 48126
refl 48123
law 48128
subst 48125 64 59 48127 48129
= 48121 46897
spec 65 17 48126
refl 48120
law 48133
subst 48131 12504 70 48132 48134
subst 48122 48123 77 48130 48135
* 5 128
+ 2372 59
= 48137 48138
spec 73 17 41951
spec 48139 5 48140
subst 48119 48120 77 48136 48141
* 2905 1
* 1 2905
= 48143 48144
spec 66 18 3262
spec 48145 1 48146
subst 48116 48117 77 48142 48147
gen 48148
gen 48149
gen 48150
mp 81 48114 48151
intro 48152
* 17 47022
+ 69 235
= 48154 48155
imp 72 48156
all 48157
* 5 15137
+ 59 14240
= 48159 48160
ind 72
* 17 12085
= 48163 1
+ 59 0
+ 69 0
= 48166 1109
refl 48165
law 48168
subst 48167 0 14240 48064 48169
= 1 48166
add0 59
law 48172
subst 48171 48165 59 48173 48169
subst 14276 48165 48160 48170 48174
= 48163 70
refl 48159
law 48177
subst 48176 15137 1 15152 48178
subst 48164 59 48160 48175 48179
mp 48161 48162 48180
* 127 47037
= 48182 1
* 17 9
* 127 47035
= 48185 1
+ 68 17
* 127 18
+ 48188 127
= 48189 1
+ 71 17
+ 525 163
+ 48192 127
= 48193 1
+ 70 17
+ 69 48195
+ 163 127
+ 525 48197
= 48198 1863
mulS 17 1
law 48200
subst 46739 235 48195 48201 46741
refl 48196
law 48203
subst 48199 48195 235 48202 48204
+ 48192 1
+ 525 29612
= 48206 48207
+ 17852 1
+ 1894 8
= 48209 48210
all 48211
spec 23 69 3262
spec 48212 70 48213
spec 48208 17 48214
subst 48194 48196 48155 48205 48215
= 48189 13485
refl 48187
law 48218
subst 48217 68 71 3262 48219
subst 48190 48191 48155 48216 48220
mulS 17 8
law 48222
subst 48186 48187 48155 48221 48223
= 48182 416
refl 48154
law 48226
subst 48225 47022 9 47040 48227
subst 48183 48184 48155 48224 48228
intro 48229
gen 48230
mp 48158 48181 48231
gen 48232
gen 48233
mp 75 48153 48234
intro 48235
= 236 45699
imp 65 48237
all 48238
= 25322 48
ind 65
= 14240 1
subst 23097 48 0 7565 23099
subst 48242 0 48 48243 48024
mp 48240 48241 48244
= 46818 1
= 48080 1
+ 64 5
* 6 17
= 1 48249
spec 62 1 3262
spec 61 5 48251
refl 45699
law 48253
subst 48250 45699 48248 48252 48254
= 48080 42
refl 48078
law 48257
subst 48256 59 64 3262 48258
subst 48247 48248 45699 48255 48259
subst 48246 48078 45699 48260 48085
intro 48261
gen 48262
mp 48239 48245 48263
gen 48264
mp 67 48236 48265
intro 48266
* 6 208
+ 236 208
= 48268 48269
imp 61 48270
all 48271
+ 25322 0
= 45810 48273
ind 61
= 45814 1
+ 14240 0
= 1 48277
add0 25322
law 48279
refl 48273
law 48281
subst 48278 48273 25322 48280 48282
subst 4991 25322 48273 48283 48057
subst 48276 0 48273 48284 45818
mp 48274 48275 48285
* 183 6
= 48287 1
+ 30173 183
= 48289 1
+ 60 6
+ 69 5
+ 48292 183
= 48293 1
+ 60 5
s 48295
+ 48292 17
s 48297
= 48298 1
+ 48078 1
s 48300
+ 48080 5
s 48302
= 48303 1
+ 48078 208
+ 48080 6
= 48306 47263
refl 48305
law 48308
subst 48307 48078 236 48088 48309
= 1 48306
addS 48078 1
law 48312
subst 48311 48305 48301 48313 48309
subst 48304 48305 48269 48310 48314
= 48298 208
+ 48292 1
+ 1109 5
= 48317 48318
+ 619 1
+ 1863 5
= 48320 48321
all 48322
spec 29 59 3262
spec 48323 1 48324
spec 48319 5 48325
refl 48296
law 48327
subst 48316 48295 48300 48326 48328
subst 48299 48301 48269 48315 48329
addS 60 5
law 48331
subst 48294 48296 48269 48330 48332
= 48289 47267
subst 48334 58 60 3262 45938
subst 48290 48291 48269 48333 48335
mulS 6 1
law 48337
subst 48288 45936 48269 48336 48338
intro 48339
gen 48340
mp 48272 48286 48341
gen 48342
mp 63 48267 48343
intro 48344
* 51 208
= 48346 208
imp 56 48347
all 48348
* 51 0
= 48350 0
ind 56
mul0 51
law 48353
mp 48351 48352 48354
* 51 6
= 48356 1
+ 55 51
+ 264 51
= 48359 1
+ 55 0
s 48361
+ 264 0
s 48363
= 48364 1
s 55
= 265 208
refl 48366
law 48368
subst 48367 55 1 3262 48369
= 48364 208
add0 55
law 48372
refl 48362
law 48374
subst 48371 48361 55 48373 48375
subst 48365 48366 208 48370 48376
addS 55 0
law 48378
subst 48360 48362 208 48377 48379
mulS 51 1
law 48381
subst 48357 48358 208 48380 48382
intro 48383
gen 48384
mp 48349 48355 48385
mp 57 48345 48386
intro 48387
= 14277 1
+ 25322 1
+ 14240 5
= 48391 1
= 48391 13
refl 48390
law 48394
subst 48393 25322 0 48024 48395
subst 48392 2 1 29861 48396
mulS 1 0
law 48398
subst 48389 48390 1 48397 48399
gen 48400
mp 54 48388 48401
intro 48402
* 0 208
= 48404 0
imp 49 48405
all 48406
= 20891 0
ind 49
mp 48408 48409 20904
* 0 6
= 48411 1
+ 48 0
+ 7558 0
= 48414 1
add0 48
law 48416
subst 48415 48 0 3262 48417
mulS 0 1
law 48419
subst 48412 48413 0 48418 48420
intro 48421
gen 48422
mp 48407 48410 48423
mp 50 48403 48424
intro 48425
= 128 25
imp 48427 14080
= 143 8
imp 48429 25573
all 48430
spec 40 17 3262
spec 48431 5 48432
spec 48428 1 48433
= 150 1
= 31241 1
spec 14 5 34798
subst 48436 13 8 48437 3262
subst 48435 42 8 48438 31268
mp 36 48434 48439
intro 48440
gen 48441
gen 48442
gen 48443
mp 47 48426 48444
intro 48445
+ 17 208
= 48447 47022
imp 48448 37
imp 38 48449
all 48450
= 12085 15137
imp 48452 119
ind 38
subst 47989 15137 1 15152 3262
subst 1487 12085 1 48455 47279
intro 48456
mp 48453 48454 48457
= 47315 9
inj 25 8
law 48460
+ 127 6
= 48462 1
subst 48463 47022 9 47040 3262
= 1 48462
addS 17 1
law 48466
refl 48447
law 48468
subst 48465 48447 47315 48467 48469
subst 47318 48447 9 48464 48470
mp 48459 48461 48471
mp 36 3262 48472
intro 48473
intro 48474
gen 48475
mp 48451 48458 48476
gen 48477
gen 48478
mp 41 48446 48479
intro 48480
+ 127 18
= 48482 1
+ 2905 5
= 48484 1
+ 31663 1
+ 2921 1
= 48487 42509
spec 41823 17 41824
spec 48488 1 48489
= 48484 13
spec 21964 5 21965
refl 19
law 48493
subst 48491 18 31663 48492 48494
subst 48485 48486 31 48490 48495
= 1 48484
+ 2905 1
= 48498 42508
spec 13359 5 13360
spec 48499 1 48500
subst 48497 19 20 48501 48494
subst 48483 19 31 48496 48502
gen 48503
gen 48504
gen 48505
mp 35 48481 48506
intro 48507
+ 17 13
+ 150 17
= 1 48510
spec 13359 1 13360
spec 41822 5 48512
refl 26
law 48514
subst 48511 26 48509 48513 48515
= 48482 128
refl 20
law 48518
subst 48517 8 13 31685 48519
subst 48483 48509 26 48516 48520
subst 48485 20 26 48521 48501
gen 48522
gen 48523
gen 48524
mp 30 48508 48525
intro 48526
+ 18 208
+ 17 47022
= 48528 48529
imp 21 48530
all 48531
+ 8 0
+ 5 15137
= 48533 48534
ind 21
+ 18 0
= 48537 1
= 18 25
= 1 12085
refl 15137
law 48541
subst 48540 15137 1 15152 48542
refl 8
law 48544
subst 48539 1 15137 48543 48545
add0 8
law 48547
subst 48538 8 48534 48546 48548
mp 48535 48536 48549
+ 2905 6
= 48551 1
s 19
s 48484
= 48554 1
s 20
s 48482
= 48557 1
+ 17 9
+ 127 47035
= 48560 128
refl 48559
law 48562
subst 48561 9 47022 47043 48563
= 1 48560
addS 17 8
law 48566
subst 48565 48559 48556 48567 48563
subst 48558 48559 48529 48564 48568
= 48554 208
refl 48553
law 48571
subst 48570 19 20 3262 48572
subst 48555 48556 48529 48569 48573
addS 18 1
law 48575
subst 48552 48553 48529 48574 48576
intro 48577
gen 48578
mp 48532 48550 48579
gen 48580
gen 48581
mp 24 48527 48582
intro 48583
= 47022 44186
imp 14 48585
all 48586
= 15137 2
ind 14
= 1 31712
refl 2
law 48591
subst 48590 2 1 29861 48592
subst 15146 1 2 48593 15152
mp 48588 48589 48594
s 13
= 1 44189
spec 11 1 3262
spec 10 5 48598
subst 48597 44186 48596 48599 44218
= 47035 208
refl 9
law 48602
subst 48601 8 13 3262 48603
subst 47036 48596 44186 48600 48604
subst 47275 9 44186 48605 47040
intro 48606
gen 48607
mp 48587 48595 48608
gen 48609
mp 16 48584 48610
intro 48611
+ 6 208
s 47022
= 48613 48614
imp 10 48615
all 48616
+ 208 0
= 48618 34802
ind 10
+ 6 0
= 48621 1
subst 47217 1 15137 48543 47239
add0 208
law 48624
subst 48622 208 34802 48623 48625
mp 48619 48620 48626
+ 183 6
= 48628 1
s 7
s 44192
= 48631 1
s 9
s 47035
= 48634 208
refl 48633
law 48636
subst 48635 9 47022 47043 48637
= 48631 208
refl 48630
law 48640
subst 48639 7 9 3262 48641
subst 48632 48633 48614 48638 48642
addS 6 1
law 48644
subst 48629 48630 48614 48643 48645
intro 48646
gen 48647
mp 48617 48627 48648
gen 48649
mp 12 48612 48650
intro 48651
+ 0 208
= 48653 208
imp 3 48654
all 48655
= 46662 0
ind 3
mp 48657 48658 46664
+ 0 6
= 48660 1
s 2
s 31712
= 48663 208
refl 48662
law 48665
subst 48664 2 1 3262 48666
addS 0 1
law 48668
subst 48661 48662 208 48667 48669
intro 48670
gen 48671
mp 48656 48659 48672
mp 4 48652 48673"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n0 * n0) = (n1 + (Nat.succ 0))) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n12) * n9))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ ((n13 * n0) + (n1 * n14))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + ((n13 * n0) + (n1 * n14)))) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + (n14 * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + (n14 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n12 : Nat, ((((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n2) * n9))) + n4)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n12) * n9))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ ((n13 * n0) + (n1 * n14))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + ((n13 * n0) + (n1 * n14)))) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + (n14 * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + (n14 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n3) * n9))) + n6)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, ((((n5 * n5) * n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((n5 * n8) = n3) → False)) → False)))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n0 * n0) = (n1 + (Nat.succ 0))) → ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n12) * n9))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ ((n13 * n0) + (n1 * n14))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + ((n13 * n0) + (n1 * n14)))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + (n14 * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + (n14 * n0))))))))))))) ∧ (((∃ n12 : Nat, (((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n2) * n9))) + n4)))) ∧ ((∃ n12 : Nat, (((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n5)))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n12) * n9))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ ((n13 * n0) + (n1 * n14))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + ((n13 * n0) + (n1 * n14)))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + (n14 * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + (n14 * n0))))))))))))) ∧ (((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n3) * n9))) + n6)))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n7)))))))))))) → ((∃ n8 : Nat, (((n5 * n5) * n8) = n7)) → (∃ n8 : Nat, ((n5 * n8) = n3)))))))))))))))) :=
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
