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
+ 3 1
= 31 204
* 31 31
+ 24 1
= 206 207
v n13
* 31 209
* 85 24
+ 210 211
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
* 24 209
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
imp 47 247
all 248
all 249
all 250
imp 251 174
imp 252 9
imp 253 9
imp 40 254
imp 255 9
imp 256 9
imp 22 257
imp 258 9
imp 259 9
all 260
imp 261 9
imp 262 9
all 263
imp 264 9
imp 265 9
all 266
imp 267 9
imp 268 9
all 269
imp 270 9
* 75 24
+ 5 272
* 75 3
+ 1 274
= 273 275
imp 276 9
all 277
imp 278 9
imp 279 9
all 280
imp 281 9
+ 31 272
+ 13 274
= 283 284
imp 285 9
all 286
imp 287 9
imp 288 9
all 289
imp 290 9
imp 291 9
imp 282 292
imp 293 9
imp 271 294
all 295
all 296
all 297
imp 208 298
imp 205 299
all 300
all 301
all 302
* 24 24
= 304 204
* 2 24
+ 31 306
* 2 3
+ 13 308
= 307 309
imp 310 9
all 311
imp 312 9
imp 313 9
all 314
imp 315 9
imp 194 316
all 317
all 318
all 319
imp 305 320
all 321
all 322
* 13 13
+ 5 1
= 324 325
* 31 24
+ 50 327
* 31 3
+ 13 329
= 328 330
imp 331 9
all 332
imp 333 9
imp 334 9
all 335
imp 336 9
= 42 85
imp 338 9
all 339
imp 340 9
v n17
* 31 342
v n16
* 344 24
+ 343 345
s 346
+ 347 3
= 348 94
imp 349 9
all 350
imp 351 9
+ 99 346
= 57 353
imp 354 9
all 355
imp 356 9
imp 357 9
imp 352 358
imp 359 9
* 24 342
+ 31 361
s 362
+ 363 3
= 364 113
imp 365 9
all 366
imp 367 9
+ 118 362
= 75 369
imp 370 9
all 371
imp 372 9
imp 373 9
imp 368 374
imp 375 9
imp 376 9
imp 360 377
imp 378 9
imp 84 379
imp 66 380
imp 341 381
all 382
all 383
all 384
v n8
s 386
+ 387 3
v n9
s 389
* 390 5
s 391
= 388 392
imp 393 9
all 394
imp 395 9
* 3 392
+ 397 386
= 13 398
imp 399 9
all 400
imp 401 9
imp 402 9
imp 396 403
imp 404 9
+ 138 3
* 390 24
s 407
= 406 408
imp 409 9
all 410
imp 411 9
* 3 408
+ 413 57
= 31 414
imp 415 9
all 416
imp 417 9
imp 418 9
imp 412 419
imp 420 9
imp 421 9
imp 405 422
imp 423 9
imp 424 9
imp 385 425
imp 426 9
imp 427 9
imp 40 428
imp 429 9
imp 430 9
imp 22 431
imp 432 9
imp 433 9
all 434
imp 435 9
imp 436 9
all 437
imp 438 9
imp 439 9
all 440
imp 441 9
imp 442 9
all 443
imp 444 9
v n15
* 31 446
v n14
* 448 24
+ 447 449
s 450
+ 451 3
= 452 94
imp 453 9
all 454
imp 455 9
+ 99 450
= 57 457
imp 458 9
all 459
imp 460 9
imp 461 9
imp 456 462
imp 463 9
* 24 446
+ 31 465
s 466
+ 467 3
= 468 113
imp 469 9
all 470
imp 471 9
+ 118 466
= 75 473
imp 474 9
all 475
imp 476 9
imp 477 9
imp 472 478
imp 479 9
imp 480 9
imp 464 481
imp 482 9
imp 84 483
imp 66 484
imp 341 485
all 486
all 487
all 488
= 137 392
imp 490 9
all 491
imp 492 9
+ 397 50
= 13 494
imp 495 9
all 496
imp 497 9
imp 498 9
imp 493 499
imp 500 9
= 155 408
imp 502 9
all 503
imp 504 9
+ 413 75
= 31 506
imp 507 9
all 508
imp 509 9
imp 510 9
imp 505 511
imp 512 9
imp 513 9
imp 501 514
imp 515 9
imp 516 9
imp 489 517
imp 518 9
imp 519 9
imp 40 520
imp 521 9
imp 522 9
imp 22 523
imp 524 9
imp 525 9
all 526
imp 527 9
imp 528 9
all 529
imp 530 9
imp 531 9
all 532
imp 533 9
imp 534 9
all 535
imp 536 9
* 57 24
+ 75 538
* 57 3
+ 5 540
= 539 541
imp 542 9
all 543
imp 544 9
imp 545 9
all 546
imp 547 9
+ 13 538
+ 31 540
= 549 550
imp 551 9
all 552
imp 553 9
imp 554 9
all 555
imp 556 9
imp 557 9
imp 548 558
imp 559 9
imp 537 560
imp 445 561
all 562
all 563
all 564
all 565
all 566
imp 337 567
imp 208 568
imp 326 569
all 570
all 571
all 572
all 573
all 574
imp 575 9
imp 323 576
imp 577 9
imp 578 9
imp 303 579
imp 580 9
imp 581 9
imp 203 582
imp 583 9"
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
+ 17 148
+ 17 386
= 1177 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
all 1185
all 1186
= 934 1007
imp 1188 89
all 1189
imp 1190 89
+ 1012 255
= 127 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1191 1197
imp 1198 89
= 951 1026
imp 1200 89
all 1201
imp 1202 89
+ 1031 278
= 17 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
imp 1203 1209
imp 1210 89
imp 1211 89
imp 1199 1212
imp 1213 89
imp 1214 89
imp 999 1215
imp 1216 89
imp 1217 89
imp 248 1218
imp 1219 89
imp 1220 89
imp 232 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
= 250 889
imp 1236 89
all 1237
imp 1238 89
v n14
* 17 1240
v n13
* 1242 5
+ 1241 1243
s 1244
+ 1245 1
= 1246 297
imp 1247 89
all 1248
imp 1249 89
+ 302 1244
= 262 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 1250 1256
imp 1257 89
* 5 1240
+ 17 1259
s 1260
+ 1261 1
= 1262 316
imp 1263 89
all 1264
imp 1265 89
+ 321 1260
= 278 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1266 1272
imp 1273 89
imp 1274 89
imp 1258 1275
imp 1276 89
imp 287 1277
imp 271 1278
imp 1239 1279
all 1280
all 1281
all 1282
s 288
* 1284 112
s 1285
= 934 1286
imp 1287 89
all 1288
imp 1289 89
* 1 1286
+ 1291 255
= 127 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1290 1297
imp 1298 89
* 1284 5
s 1300
= 951 1301
imp 1302 89
all 1303
imp 1304 89
* 1 1301
+ 1306 278
= 17 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1305 1312
imp 1313 89
imp 1314 89
imp 1299 1315
imp 1316 89
imp 1317 89
imp 1283 1318
imp 1319 89
imp 1320 89
imp 248 1321
imp 1322 89
imp 1323 89
imp 232 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
* 5 255
* 278 1
+ 1339 1340
= 112 1341
* 1 255
+ 5 1343
= 17 1344
imp 1345 89
imp 1342 1346
imp 1347 89
imp 1348 89
imp 1338 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1235 1357
all 1358
all 1359
all 1360
all 1361
all 1362
* 278 5
+ 127 1364
+ 112 1340
= 1365 1366
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
+ 112 1364
+ 17 1340
= 1374 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
= 1365 1375
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1382 1389
imp 1373 1390
all 1391
all 1392
all 1393
all 1394
+ 133 1364
+ 112 17
+ 1397 1340
= 1396 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1373 1405
all 1406
all 1407
all 1408
all 1409
+ 17 127
+ 1411 1364
+ 17 112
+ 1413 1340
= 1412 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1373 1421
all 1422
all 1423
all 1424
all 1425
* 255 5
+ 278 1427
* 255 1
+ 127 1429
= 1428 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
+ 112 1427
+ 17 1429
= 1438 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
+ 278 112
+ 1447 1427
+ 133 1429
= 1448 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1446 1456
imp 1437 1457
all 1458
all 1459
all 1460
all 1461
all 1462
+ 146 1364
+ 495 1340
= 1464 1465
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1373 1472
all 1473
all 1474
all 1475
all 1476
* 17 127
+ 1478 1364
* 17 112
+ 1480 1340
= 1479 1481
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1373 1488
all 1489
all 1490
all 1491
all 1492
* 278 112
+ 1494 1427
+ 146 1429
= 1495 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1446 1503
imp 1437 1504
all 1505
all 1506
all 1507
all 1508
all 1509
* 127 112
+ 1511 17
* 127 5
+ 1512 1513
* 127 1
+ 17 1515
= 1514 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
all 1523
all 1524
all 1525
imp 1405 1373
all 1527
all 1528
all 1529
all 1530
+ 1 51
= 17 1532
* 17 17
+ 5 51
= 1534 1535
* 17 1242
* 889 5
+ 1537 1538
s 1539
+ 1540 1
= 1541 297
imp 1542 89
all 1543
imp 1544 89
+ 302 1539
= 262 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1545 1551
imp 1552 89
* 5 1242
+ 17 1554
s 1555
+ 1556 1
= 1557 316
imp 1558 89
all 1559
imp 1560 89
+ 321 1555
= 278 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1561 1567
imp 1568 89
imp 1569 89
imp 1553 1570
imp 1571 89
imp 287 1572
imp 271 1573
imp 888 1574
all 1575
all 1576
all 1577
imp 1578 970
imp 1579 89
imp 1580 89
imp 248 1581
imp 1582 89
imp 1583 89
imp 232 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
+ 51 1340
= 1374 1599
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
+ 17 1364
+ 127 1340
= 1607 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1606 1616
imp 1617 89
imp 1598 1618
all 1619
all 1620
all 1621
imp 1536 1622
imp 1533 1623
all 1624
all 1625
all 1626
s 290
+ 1628 1
= 1629 1286
imp 1630 89
all 1631
imp 1632 89
+ 1291 290
= 127 1634
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
imp 1633 1639
imp 1640 89
+ 935 1
= 1642 1301
imp 1643 89
all 1644
imp 1645 89
+ 1306 262
= 17 1647
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 1646 1652
imp 1653 89
imp 1654 89
imp 1641 1655
imp 1656 89
imp 1657 89
imp 1283 1658
imp 1659 89
imp 1660 89
imp 248 1661
imp 1662 89
imp 1663 89
imp 232 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
= 112 5
= 17 1
imp 1680 89
imp 1679 1681
imp 1682 89
imp 1338 1683
imp 1678 1684
all 1685
all 1686
all 1687
all 1688
all 1689
all 1690
all 1691
s 889
= 250 1693
imp 1694 89
all 1695
imp 1696 89
imp 1697 1279
all 1698
all 1699
all 1700
s 1284
* 1702 112
s 1703
= 934 1704
imp 1705 89
all 1706
imp 1707 89
* 1 1704
+ 1709 255
= 127 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1708 1715
imp 1716 89
* 1702 5
s 1718
= 951 1719
imp 1720 89
all 1721
imp 1722 89
* 1 1719
+ 1724 278
= 17 1725
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
imp 1723 1730
imp 1731 89
imp 1732 89
imp 1717 1733
imp 1734 89
imp 1735 89
imp 1701 1736
imp 1737 89
imp 1738 89
imp 248 1739
imp 1740 89
imp 1741 89
imp 232 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
* 112 255
* 278 17
+ 1757 1758
= 5 1759
* 17 255
+ 112 1761
= 1 1762
imp 1763 89
imp 1760 1764
imp 1765 89
imp 1756 1766
imp 1678 1767
all 1768
all 1769
all 1770
all 1771
all 1772
all 1773
all 1774
+ 112 1513
= 1776 1516
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
+ 17 1513
+ 112 1515
= 1784 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1783 1792
all 1793
all 1794
all 1795
imp 1456 1437
imp 1446 1797
all 1798
all 1799
all 1800
all 1801
all 1802
* 290 290
+ 262 51
= 1804 1805
= 250 1240
imp 1807 89
all 1808
imp 1809 89
v n16
* 17 1811
v n15
* 1813 5
+ 1812 1814
s 1815
+ 1816 1
= 1817 297
imp 1818 89
all 1819
imp 1820 89
+ 302 1815
= 262 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 1821 1827
imp 1828 89
* 5 1811
+ 17 1830
s 1831
+ 1832 1
= 1833 316
imp 1834 89
all 1835
imp 1836 89
+ 321 1831
= 278 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1837 1843
imp 1844 89
imp 1845 89
imp 1829 1846
imp 1847 89
imp 287 1848
imp 271 1849
imp 1810 1850
all 1851
all 1852
all 1853
+ 991 1
s 891
* 1856 112
s 1857
= 1855 1858
imp 1859 89
all 1860
imp 1861 89
* 1 1858
+ 1863 884
= 127 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
imp 1862 1869
imp 1870 89
+ 1284 1
* 1856 5
s 1873
= 1872 1874
imp 1875 89
all 1876
imp 1877 89
* 1 1874
+ 1879 288
= 17 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1878 1885
imp 1886 89
imp 1887 89
imp 1871 1888
imp 1889 89
imp 1890 89
imp 1854 1891
imp 1892 89
imp 1893 89
imp 248 1894
imp 1895 89
imp 1896 89
imp 232 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
s 1240
= 250 1912
imp 1913 89
all 1914
imp 1915 89
imp 1916 1850
all 1917
all 1918
all 1919
s 1856
* 1921 112
s 1922
= 1629 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 290
= 127 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
* 1921 5
s 1937
= 1642 1938
imp 1939 89
all 1940
imp 1941 89
* 1 1938
+ 1943 262
= 17 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1942 1949
imp 1950 89
imp 1951 89
imp 1936 1952
imp 1953 89
imp 1954 89
imp 1920 1955
imp 1956 89
imp 1957 89
imp 248 1958
imp 1959 89
imp 1960 89
imp 232 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
s 1912
= 250 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 1850
all 1981
all 1982
all 1983
s 1921
* 1985 112
s 1986
= 934 1987
imp 1988 89
all 1989
imp 1990 89
* 1 1987
+ 1992 255
= 127 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1991 1998
imp 1999 89
* 1985 5
s 2001
= 951 2002
imp 2003 89
all 2004
imp 2005 89
* 1 2002
+ 2007 278
= 17 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2006 2013
imp 2014 89
imp 2015 89
imp 2000 2016
imp 2017 89
imp 2018 89
imp 1984 2019
imp 2020 89
imp 2021 89
imp 248 2022
imp 2023 89
imp 2024 89
imp 232 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
+ 5 278
* 216 290
* 2041 112
= 2040 2042
+ 1 127
* 2041 17
= 2044 2045
imp 2046 89
imp 2043 2047
imp 2048 89
imp 2039 2049
imp 1975 2050
imp 1911 2051
imp 1806 2052
all 2053
all 2054
all 2055
all 2056
all 2057
all 2058
all 2059
all 2060
all 2061
= 70 5
imp 2063 89
all 2064
imp 2065 89
+ 0 386
= 1177 2067
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2066 2074
all 2075
all 2076
+ 0 148
= 2078 1178
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2066 2085
all 2086
all 2087
= 486 1532
* 216 5
+ 17 2090
* 216 1
+ 127 2092
= 2091 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 990 2100
all 2101
all 2102
+ 702 2092
= 2091 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 1235 2111
all 2112
all 2113
imp 2114 89
imp 2103 2115
imp 2116 89
all 2117
imp 2089 2118
all 2119
all 2120
all 2103
imp 2089 2122
all 2123
all 2124
* 127 127
+ 112 51
= 2126 2127
+ 255 69
+ 127 70
= 2129 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
v n17
* 17 2138
* 1811 5
+ 2139 2140
s 2141
+ 2142 1
= 2143 297
imp 2144 89
all 2145
imp 2146 89
+ 302 2141
= 262 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2147 2153
imp 2154 89
* 5 2138
+ 17 2156
s 2157
+ 2158 1
= 2159 316
imp 2160 89
all 2161
imp 2162 89
+ 321 2157
= 278 2164
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 2163 2169
imp 2170 89
imp 2171 89
imp 2155 2172
imp 2173 89
imp 287 2174
imp 271 2175
imp 1239 2176
all 2177
all 2178
all 2179
imp 2180 1658
imp 2181 89
imp 2182 89
imp 248 2183
imp 2184 89
imp 2185 89
imp 232 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
* 17 1813
* 1240 5
+ 2201 2202
s 2203
+ 2204 1
= 2205 297
imp 2206 89
all 2207
imp 2208 89
+ 302 2203
= 262 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2209 2215
imp 2216 89
* 5 1813
+ 17 2218
s 2219
+ 2220 1
= 2221 316
imp 2222 89
all 2223
imp 2224 89
+ 321 2219
= 278 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 2225 2231
imp 2232 89
imp 2233 89
imp 2217 2234
imp 2235 89
imp 287 2236
imp 271 2237
imp 1239 2238
all 2239
all 2240
all 2241
imp 2242 1318
imp 2243 89
imp 2244 89
imp 248 2245
imp 2246 89
imp 2247 89
imp 232 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
* 262 5
+ 278 2263
* 262 1
+ 112 2265
= 2264 2266
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
+ 127 2263
+ 17 2265
= 2274 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2273 2283
imp 2284 89
imp 2262 2285
imp 2200 2286
all 2287
all 2288
all 2289
all 2290
all 2291
imp 2137 2292
imp 1536 2293
imp 2128 2294
all 2295
all 2296
all 2297
all 2298
all 2299
imp 2300 89
imp 2125 2301
imp 2302 89
imp 2303 89
imp 1627 2304
imp 2305 89
hyp
mp 1078 2307 2307
mp 1627 2307 2307
mp 2125 2307 2307
mp 2300 2310 2307
intro 2311
mp 2303 2309 2312
intro 2313
mp 2306 2308 2314
intro 2315
intro 2316
imp 1697 2176
all 2318
all 2319
all 2320
= 1629 1704
imp 2322 89
all 2323
imp 2324 89
+ 1709 290
= 127 2326
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
imp 2325 2331
imp 2332 89
= 1642 1719
imp 2334 89
all 2335
imp 2336 89
+ 1724 262
= 17 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2337 2343
imp 2344 89
imp 2345 89
imp 2333 2346
imp 2347 89
imp 2348 89
imp 2321 2349
imp 2350 89
imp 2351 89
imp 248 2352
imp 2353 89
imp 2354 89
imp 232 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 1697 2238
all 2370
all 2371
all 2372
imp 2373 1736
imp 2374 89
imp 2375 89
imp 248 2376
imp 2377 89
imp 2378 89
imp 232 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 2285
imp 2369 2394
all 2395
all 2396
all 2397
all 2398
imp 2291 2399
all 2400
imp 254 1850
all 2402
all 2403
all 2404
= 1629 219
imp 2406 89
all 2407
imp 2408 89
+ 224 290
= 127 2410
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 2409 2415
imp 2416 89
= 1642 235
imp 2418 89
all 2419
imp 2420 89
+ 240 262
= 17 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2421 2427
imp 2428 89
imp 2429 89
imp 2417 2430
imp 2431 89
imp 2432 89
imp 2405 2433
imp 2434 89
imp 2435 89
imp 248 2436
imp 2437 89
imp 2438 89
imp 232 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 254 1279
all 2454
all 2455
all 2456
imp 2457 1148
imp 2458 89
imp 2459 89
imp 248 2460
imp 2461 89
imp 2462 89
imp 232 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
+ 112 1429
= 1428 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
+ 127 1427
= 2486 1439
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 2485 2494
imp 2495 89
imp 2477 2496
imp 2453 2497
all 2498
all 2499
all 2500
all 2501
ind 2291
+ 51 1427
= 2504 2478
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
+ 51 1429
= 1428 2512
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
+ 255 2263
+ 51 2265
= 2520 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
+ 51 2263
= 2529 2275
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
= 2520 2275
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2536 2543
imp 2528 2544
+ 262 291
* 290 1
+ 112 2547
= 2546 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
+ 112 291
+ 17 2547
= 2556 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
= 2546 2557
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2564 2571
imp 2555 2572
all 2573
* 288 5
+ 127 2575
* 288 1
+ 112 2577
= 2576 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
+ 112 2575
+ 17 2577
= 2586 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
= 2576 2587
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2594 2601
imp 2585 2602
all 2603
all 2604
spec 1394 127 2307
spec 2605 112 2606
spec 2574 51 2607
spec 2545 5 2608
= 112 51
= 17 0
imp 2611 89
imp 2610 2612
imp 254 2176
all 2614
all 2615
all 2616
= 1872 219
imp 2618 89
all 2619
imp 2620 89
+ 224 288
= 127 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2621 2627
imp 2628 89
imp 2629 1145
imp 2630 89
imp 2631 89
imp 2617 2632
imp 2633 89
imp 2634 89
imp 248 2635
imp 2636 89
imp 2637 89
imp 232 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
= 127 51
imp 2653 192
imp 2654 89
imp 2652 2655
v n18
* 17 2657
* 2138 5
+ 2658 2659
s 2660
+ 2661 1
= 2662 297
imp 2663 89
all 2664
imp 2665 89
+ 302 2660
= 262 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 2666 2672
imp 2673 89
* 5 2657
+ 17 2675
s 2676
+ 2677 1
= 2678 316
imp 2679 89
all 2680
imp 2681 89
+ 321 2676
= 278 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2682 2688
imp 2689 89
imp 2690 89
imp 2674 2691
imp 2692 89
imp 287 2693
imp 271 2694
imp 254 2695
all 2696
all 2697
all 2698
imp 2699 1148
imp 2700 89
imp 2701 89
imp 248 2702
imp 2703 89
imp 2704 89
imp 232 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 1171
all 2720
v n19
* 17 2722
+ 2723 1080
s 2724
+ 2725 1
= 2726 297
imp 2727 89
all 2728
imp 2729 89
+ 302 2724
= 262 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2730 2736
imp 2737 89
* 5 2722
+ 17 2739
s 2740
+ 2741 1
= 2742 316
imp 2743 89
all 2744
imp 2745 89
+ 321 2740
= 278 2747
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
imp 2746 2752
imp 2753 89
imp 2754 89
imp 2738 2755
imp 2756 89
imp 287 2757
imp 271 2758
imp 254 2759
all 2760
all 2761
all 2762
imp 2763 1148
imp 2764 89
imp 2765 89
imp 248 2766
imp 2767 89
imp 2768 89
imp 232 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 1171
all 2784
all 2785
spec 1175 290 2307
spec 2786 262 2787
spec 2721 112 2788
spec 2656 17 2789
mp 2453 2790 2307
mp 2610 2307 2307
intro 2792
intro 2793
mp 2613 2791 2794
intro 2795
dne 2796
+ 17 2263
= 2798 2275
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
spec 1186 127 2307
spec 2805 112 2806
subst 2543 112 51 2797 2807
mp 2519 2609 2808
= 1 17
imp 254 2238
all 2811
all 2812
all 2813
= 1642 219
imp 2815 89
all 2816
imp 2817 89
+ 224 262
= 127 2819
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 2818 2824
imp 2825 89
imp 2826 1145
imp 2827 89
imp 2828 89
imp 2814 2829
imp 2830 89
imp 2831 89
imp 248 2832
imp 2833 89
imp 2834 89
imp 232 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
= 17 51
imp 2850 192
imp 2851 89
imp 2849 2852
imp 2405 1148
imp 2854 89
imp 2855 89
imp 248 2856
imp 2857 89
imp 2858 89
imp 232 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 1171
all 2874
+ 2139 1080
s 2876
+ 2877 1
= 2878 297
imp 2879 89
all 2880
imp 2881 89
+ 302 2876
= 262 2883
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 2882 2888
imp 2889 89
imp 2890 2172
imp 2891 89
imp 287 2892
imp 271 2893
imp 254 2894
all 2895
all 2896
all 2897
imp 2898 1148
imp 2899 89
imp 2900 89
imp 248 2901
imp 2902 89
imp 2903 89
imp 232 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 1171
all 2919
all 2920
spec 1175 255 2307
spec 2921 278 2922
spec 2875 5 2923
spec 2853 1 2924
mp 2477 2925 2307
mp 1169 2307 2307
intro 2927
intro 2928
mp 1170 2926 2929
intro 2930
dne 2931
refl 5
law 2933
subst 2810 5 51 2932 2934
spec 2805 51 2806
subst 2536 51 5 2935 2936
mp 2511 2809 2937
mp 2485 2307 2938
+ 0 1427
= 2940 1439
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
+ 0 1429
= 2486 2948
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
+ 0 2265
= 2264 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
+ 0 2263
= 2964 2275
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
= 2264 2275
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2971 2978
imp 2963 2979
+ 255 291
= 2981 2548
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
= 2981 2557
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2564 2995
imp 2988 2996
all 2997
spec 2605 17 2606
spec 2998 0 2999
spec 2980 1 3000
mp 2611 2307 2307
intro 3002
intro 3003
mp 2613 2791 3004
intro 3005
dne 3006
spec 2805 17 2806
subst 2978 17 0 3007 3008
mp 2955 3001 3009
= 1 5
mp 191 2307 2307
intro 3012
intro 3013
mp 1170 2926 3014
intro 3015
dne 3016
refl 1
law 3018
subst 3011 1 0 3017 3019
spec 2805 0 2806
subst 2971 0 1 3020 3021
mp 2947 3010 3022
mp 2493 2939 3023
intro 3024
intro 3025
intro 3026
gen 3027
gen 3028
gen 3029
gen 3030
mp 2502 2503 3031
* 2657 5
+ 2723 3033
s 3034
+ 3035 1
= 3036 297
imp 3037 89
all 3038
imp 3039 89
+ 302 3034
= 262 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
imp 3040 3046
imp 3047 89
imp 3048 2755
imp 3049 89
imp 287 3050
imp 271 3051
imp 1810 3052
all 3053
all 3054
all 3055
= 934 1858
imp 3057 89
all 3058
imp 3059 89
+ 1863 255
= 127 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3060 3066
imp 3067 89
= 951 1874
imp 3069 89
all 3070
imp 3071 89
+ 1879 278
= 17 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
imp 3072 3078
imp 3079 89
imp 3080 89
imp 3068 3081
imp 3082 89
imp 3083 89
imp 3056 3084
imp 3085 89
imp 3086 89
imp 248 3087
imp 3088 89
imp 3089 89
imp 232 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
* 884 1
+ 1096 3105
= 278 3106
* 1 891
+ 5 3108
= 127 3109
imp 3110 89
imp 3107 3111
imp 3112 89
imp 3113 89
imp 3104 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
s 1242
= 250 3122
imp 3123 89
all 3124
imp 3125 89
imp 3126 2695
all 3127
all 3128
all 3129
s 991
* 3131 112
s 3132
= 1872 3133
imp 3134 89
all 3135
imp 3136 89
* 1 3133
+ 3138 288
= 127 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 3137 3144
imp 3145 89
* 3131 5
s 3147
= 951 3148
imp 3149 89
all 3150
imp 3151 89
* 1 3148
+ 3153 278
= 17 3154
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 3152 3159
imp 3160 89
imp 3161 89
imp 3146 3162
imp 3163 89
imp 3164 89
imp 3130 3165
imp 3166 89
imp 3167 89
imp 248 3168
imp 3169 89
imp 3170 89
imp 232 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
= 250 1813
imp 3186 89
all 3187
imp 3188 89
v n20
* 17 3190
* 2722 5
+ 3191 3192
s 3193
+ 3194 1
= 3195 297
imp 3196 89
all 3197
imp 3198 89
+ 302 3193
= 262 3200
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 3199 3205
imp 3206 89
* 5 3190
+ 17 3208
s 3209
+ 3210 1
= 3211 316
imp 3212 89
all 3213
imp 3214 89
+ 321 3209
= 278 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
imp 3215 3221
imp 3222 89
imp 3223 89
imp 3207 3224
imp 3225 89
imp 287 3226
imp 271 3227
imp 3189 3228
all 3229
all 3230
all 3231
* 1693 112
s 3233
= 934 3234
imp 3235 89
all 3236
imp 3237 89
* 1 3234
+ 3239 255
= 127 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3238 3245
imp 3246 89
* 1693 5
s 3248
= 951 3249
imp 3250 89
all 3251
imp 3252 89
* 1 3249
+ 3254 278
= 17 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3253 3260
imp 3261 89
imp 3262 89
imp 3247 3263
imp 3264 89
imp 3265 89
imp 3232 3266
imp 3267 89
imp 3268 89
imp 248 3269
imp 3270 89
imp 3271 89
imp 232 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
* 891 1
+ 908 3287
= 255 3288
* 1 889
+ 5 3290
= 17 3291
imp 3292 89
imp 3289 3293
imp 3294 89
imp 3295 89
imp 3286 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3185 3304
imp 1916 3052
all 3306
all 3307
all 3308
= 934 1923
imp 3310 89
all 3311
imp 3312 89
+ 1928 255
= 127 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3313 3319
imp 3320 89
= 951 1938
imp 3322 89
all 3323
imp 3324 89
+ 1943 278
= 17 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3325 3331
imp 3332 89
imp 3333 89
imp 3321 3334
imp 3335 89
imp 3336 89
imp 3309 3337
imp 3338 89
imp 3339 89
imp 248 3340
imp 3341 89
imp 3342 89
imp 232 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
= 250 1811
imp 3358 89
all 3359
imp 3360 89
v n21
* 17 3362
* 3190 5
+ 3363 3364
s 3365
+ 3366 1
= 3367 297
imp 3368 89
all 3369
imp 3370 89
+ 302 3365
= 262 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 3371 3377
imp 3378 89
* 5 3362
+ 17 3380
s 3381
+ 3382 1
= 3383 316
imp 3384 89
all 3385
imp 3386 89
+ 321 3381
= 278 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3387 3393
imp 3394 89
imp 3395 89
imp 3379 3396
imp 3397 89
imp 287 3398
imp 271 3399
imp 3361 3400
all 3401
all 3402
all 3403
* 3122 112
s 3405
= 934 3406
imp 3407 89
all 3408
imp 3409 89
* 1 3406
+ 3411 255
= 127 3412
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 3410 3417
imp 3418 89
* 3122 5
s 3420
= 951 3421
imp 3422 89
all 3423
imp 3424 89
* 1 3421
+ 3426 278
= 17 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3425 3432
imp 3433 89
imp 3434 89
imp 3419 3435
imp 3436 89
imp 3437 89
imp 3404 3438
imp 3439 89
imp 3440 89
imp 248 3441
imp 3442 89
imp 3443 89
imp 232 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
* 889 1
+ 1554 3459
= 112 3460
* 1 1242
+ 5 3462
= 17 3463
imp 3464 89
imp 3461 3465
imp 3466 89
imp 3467 89
imp 3458 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3357 3476
all 3477
imp 995 3228
all 3479
all 3480
all 3481
imp 3482 1215
imp 3483 89
imp 3484 89
imp 248 3485
imp 3486 89
imp 3487 89
imp 232 3488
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
imp 3499 89
all 3500
imp 3501 89
v n22
* 17 3503
* 3362 5
+ 3504 3505
s 3506
+ 3507 1
= 3508 297
imp 3509 89
all 3510
imp 3511 89
+ 302 3506
= 262 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3512 3518
imp 3519 89
* 5 3503
+ 17 3521
s 3522
+ 3523 1
= 3524 316
imp 3525 89
all 3526
imp 3527 89
+ 321 3522
= 278 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3528 3534
imp 3535 89
imp 3536 89
imp 3520 3537
imp 3538 89
imp 287 3539
imp 271 3540
imp 1239 3541
all 3542
all 3543
all 3544
imp 3545 1318
imp 3546 89
imp 3547 89
imp 248 3548
imp 3549 89
imp 3550 89
imp 232 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
* 1242 1
+ 1259 3566
= 112 3567
* 1 1240
+ 5 3569
= 17 3570
imp 3571 89
imp 3568 3572
imp 3573 89
imp 3574 89
imp 3565 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3502 3583
all 3584
all 3585
+ 3363 892
s 3587
+ 3588 1
= 3589 297
imp 3590 89
all 3591
imp 3592 89
+ 302 3587
= 262 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3593 3599
imp 3600 89
imp 3601 3396
imp 3602 89
imp 287 3603
imp 271 3604
imp 995 3605
all 3606
all 3607
all 3608
imp 3609 1215
imp 3610 89
imp 3611 89
imp 248 3612
imp 3613 89
imp 3614 89
imp 232 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
v n23
* 17 3630
+ 3631 1243
s 3632
+ 3633 1
= 3634 297
imp 3635 89
all 3636
imp 3637 89
+ 302 3632
= 262 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
imp 3638 3644
imp 3645 89
* 5 3630
+ 17 3647
s 3648
+ 3649 1
= 3650 316
imp 3651 89
all 3652
imp 3653 89
+ 321 3648
= 278 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3654 3660
imp 3661 89
imp 3662 89
imp 3646 3663
imp 3664 89
imp 287 3665
imp 271 3666
imp 1239 3667
all 3668
all 3669
all 3670
imp 3671 1318
imp 3672 89
imp 3673 89
imp 248 3674
imp 3675 89
imp 3676 89
imp 232 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
+ 2218 1340
= 112 3692
* 1 1813
+ 5 3694
= 17 3695
imp 3696 89
imp 3693 3697
imp 3698 89
imp 3699 89
imp 3691 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3629 3708
all 3709
all 3710
all 3711
spec 1362 288 2307
spec 3712 290 3713
spec 3586 127 3714
spec 3478 112 3715
spec 3305 17 3716
mp 2369 3717 2307
+ 127 2547
= 2981 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
+ 278 291
= 3727 2548
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
imp 3726 3735
imp 3736 89
+ 262 2575
+ 278 2577
= 3738 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
+ 255 2575
+ 127 2577
= 3747 3748
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3746 3756
imp 3757 89
imp 3361 3052
all 3759
all 3760
all 3761
imp 3762 3438
imp 3763 89
imp 3764 89
imp 248 3765
imp 3766 89
imp 3767 89
imp 232 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 3114
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 1916 2176
all 3790
all 3791
all 3792
imp 3793 1955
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
s 1813
= 250 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 2695
all 3819
all 3820
all 3821
s 1693
* 3823 112
s 3824
= 1872 3825
imp 3826 89
all 3827
imp 3828 89
* 1 3825
+ 3830 288
= 127 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 3829 3836
imp 3837 89
* 3823 5
s 3839
= 951 3840
imp 3841 89
all 3842
imp 3843 89
* 1 3840
+ 3845 278
= 17 3846
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 3844 3851
imp 3852 89
imp 3853 89
imp 3838 3854
imp 3855 89
imp 3856 89
imp 3822 3857
imp 3858 89
imp 3859 89
imp 248 3860
imp 3861 89
imp 3862 89
imp 232 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
= 250 2138
imp 3878 89
all 3879
imp 3880 89
imp 3881 3228
all 3882
all 3883
all 3884
* 1912 112
s 3886
= 934 3887
imp 3888 89
all 3889
imp 3890 89
* 1 3887
+ 3892 255
= 127 3893
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
imp 3891 3898
imp 3899 89
* 1912 5
s 3901
= 951 3902
imp 3903 89
all 3904
imp 3905 89
* 1 3902
+ 3907 278
= 17 3908
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
imp 3906 3913
imp 3914 89
imp 3915 89
imp 3900 3916
imp 3917 89
imp 3918 89
imp 3885 3919
imp 3920 89
imp 3921 89
imp 248 3922
imp 3923 89
imp 3924 89
imp 232 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 3296
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3877 3947
s 1811
= 250 3949
imp 3950 89
all 3951
imp 3952 89
imp 3953 3052
all 3954
all 3955
all 3956
s 3122
* 3958 112
s 3959
= 934 3960
imp 3961 89
all 3962
imp 3963 89
* 1 3960
+ 3965 255
= 127 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 3964 3971
imp 3972 89
* 3958 5
s 3974
= 951 3975
imp 3976 89
all 3977
imp 3978 89
* 1 3975
+ 3980 278
= 17 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3979 3986
imp 3987 89
imp 3988 89
imp 3973 3989
imp 3990 89
imp 3991 89
imp 3957 3992
imp 3993 89
imp 3994 89
imp 248 3995
imp 3996 89
imp 3997 89
imp 232 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
= 250 2657
imp 4013 89
all 4014
imp 4015 89
imp 4016 3400
all 4017
all 4018
all 4019
* 3814 112
s 4021
= 934 4022
imp 4023 89
all 4024
imp 4025 89
* 1 4022
+ 4027 255
= 127 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4026 4033
imp 4034 89
* 3814 5
s 4036
= 951 4037
imp 4038 89
all 4039
imp 4040 89
* 1 4037
+ 4042 278
= 17 4043
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 4041 4048
imp 4049 89
imp 4050 89
imp 4035 4051
imp 4052 89
imp 4053 89
imp 4020 4054
imp 4055 89
imp 4056 89
imp 248 4057
imp 4058 89
imp 4059 89
imp 232 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 3468
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4012 4082
all 4083
spec 3586 255 3714
spec 4084 112 4085
spec 3948 17 4086
mp 3813 4087 2307
+ 290 1080
+ 255 3105
= 4089 4090
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
+ 262 1080
+ 278 3105
= 4098 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 4097 4107
imp 4108 89
+ 288 892
+ 262 3287
= 4110 4111
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
+ 290 892
+ 255 3287
= 4119 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
imp 4118 4128
imp 4129 89
+ 884 1538
+ 17 3459
= 4131 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
= 1 255
refl 278
law 4141
subst 4140 278 3106 2307 4142
+ 17 1538
* 127 1240
* 1242 112
+ 4145 4146
+ 4147 3459
= 4144 4148
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
* 112 1242
* 889 17
+ 4156 4157
= 1 290
refl 262
law 4160
subst 4159 262 4158 2307 4161
* 1240 127
+ 4163 892
+ 4157 3287
= 4164 4165
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
* 278 1813
+ 4173 892
+ 4156 3287
= 4174 4175
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
* 255 1811
+ 4183 1538
+ 4145 3459
= 4184 4185
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
* 1813 278
+ 4193 1538
= 4194 4132
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
+ 4183 4193
+ 4202 1538
+ 4145 17
+ 4204 3459
= 4203 4205
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4201 4212
imp 4192 4213
* 262 2138
+ 4215 1243
+ 4173 3566
= 4216 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
+ 112 1243
+ 17 3566
= 4225 4226
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
+ 4215 112
+ 4234 1243
+ 4173 17
+ 4236 3566
= 4235 4237
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4233 4244
imp 4224 4245
all 4246
* 290 2657
+ 4248 2202
* 1240 1
+ 127 4250
= 4249 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
+ 112 2202
+ 17 4250
= 4259 4260
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
+ 4248 112
+ 4268 2202
+ 133 4250
= 4269 4270
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4267 4277
imp 4258 4278
all 4279
all 4280
+ 278 1814
* 1813 1
+ 127 4283
= 4282 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
+ 112 1814
+ 17 4283
= 4292 4293
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
+ 1447 1814
+ 133 4283
= 4301 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4300 4309
imp 4291 4310
all 4311
all 4312
all 4313
spec 1462 288 2307
spec 4314 4156 4315
spec 4281 1096 4316
spec 4247 4157 4317
spec 4214 3105 4318
+ 1813 892
+ 1242 3287
= 4320 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
+ 278 892
+ 112 3287
= 4329 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
+ 255 1538
+ 127 3459
= 4338 4339
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
+ 1811 1538
= 4347 4132
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
+ 146 3459
= 4184 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4354 4362
imp 4346 4363
+ 262 1243
+ 278 3566
= 4365 4366
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
* 262 112
+ 4374 1243
+ 1758 3566
= 4375 4376
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4233 4383
imp 4373 4384
all 4385
+ 290 2202
= 4387 4251
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
* 290 112
+ 4395 2202
+ 146 4250
= 4396 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4267 4404
imp 4394 4405
all 4406
all 4407
+ 1494 1814
+ 146 4283
= 4409 4410
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4300 4417
imp 4291 4418
all 4419
all 4420
all 4421
spec 1509 288 2307
spec 4422 112 4423
spec 4408 5 4424
spec 4386 1242 4425
spec 4364 891 4426
+ 127 892
+ 17 3287
= 4428 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 4337 4437
= 1629 3406
imp 4439 89
all 4440
imp 4441 89
+ 3411 290
= 127 4443
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
imp 4442 4448
imp 4449 89
= 1642 3421
imp 4451 89
all 4452
imp 4453 89
+ 3426 262
= 17 4455
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 4454 4460
imp 4461 89
imp 4462 89
imp 4450 4463
imp 4464 89
imp 4465 89
imp 3404 4466
imp 4467 89
imp 4468 89
imp 248 4469
imp 4470 89
imp 4471 89
imp 232 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 3881 3541
all 4487
all 4488
all 4489
= 1872 3887
imp 4491 89
all 4492
imp 4493 89
+ 3892 288
= 127 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 4494 4500
imp 4501 89
= 1629 3902
imp 4503 89
all 4504
imp 4505 89
+ 3907 290
= 17 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 4506 4512
imp 4513 89
imp 4514 89
imp 4502 4515
imp 4516 89
imp 4517 89
imp 4490 4518
imp 4519 89
imp 4520 89
imp 248 4521
imp 4522 89
imp 4523 89
imp 232 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
= 1642 3887
imp 4539 89
all 4540
imp 4541 89
+ 3892 262
= 127 4543
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 4542 4548
imp 4549 89
imp 4550 3916
imp 4551 89
imp 4552 89
imp 3885 4553
imp 4554 89
imp 4555 89
imp 248 4556
imp 4557 89
imp 4558 89
imp 232 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
+ 278 1538
= 4574 4132
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 4346 4582
imp 4583 89
imp 4573 4584
imp 4538 4585
* 3503 5
+ 3631 4587
s 4588
+ 4589 1
= 4590 297
imp 4591 89
all 4592
imp 4593 89
+ 302 4588
= 262 4595
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 4594 4600
imp 4601 89
imp 4602 3663
imp 4603 89
imp 287 4604
imp 271 4605
imp 4016 4606
all 4607
all 4608
all 4609
= 1855 4022
imp 4611 89
all 4612
imp 4613 89
+ 4027 884
= 127 4615
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
imp 4614 4620
imp 4621 89
= 1872 4037
imp 4623 89
all 4624
imp 4625 89
+ 4042 288
= 17 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4626 4632
imp 4633 89
imp 4634 89
imp 4622 4635
imp 4636 89
imp 4637 89
imp 4610 4638
imp 4639 89
imp 4640 89
imp 248 4641
imp 4642 89
imp 4643 89
imp 232 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
+ 112 3566
= 4365 4659
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
+ 255 1243
= 4667 4226
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4666 4675
imp 4676 89
imp 4074 4677
imp 4658 4678
all 4679
= 250 2722
imp 4681 89
all 4682
imp 4683 89
v n24
* 17 4685
* 3630 5
+ 4686 4687
s 4688
+ 4689 1
= 4690 297
imp 4691 89
all 4692
imp 4693 89
+ 302 4688
= 262 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 4694 4700
imp 4701 89
* 5 4685
+ 17 4703
s 4704
+ 4705 1
= 4706 316
imp 4707 89
all 4708
imp 4709 89
+ 321 4704
= 278 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
imp 4710 4716
imp 4717 89
imp 4718 89
imp 4702 4719
imp 4720 89
imp 287 4721
imp 271 4722
imp 4684 4723
all 4724
all 4725
all 4726
+ 1856 1
* 3949 112
s 4729
= 4728 4730
imp 4731 89
all 4732
imp 4733 89
* 1 4730
+ 4735 891
= 127 4736
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
imp 4734 4741
imp 4742 89
* 3949 5
s 4744
= 1642 4745
imp 4746 89
all 4747
imp 4748 89
* 1 4745
+ 4750 262
= 17 4751
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
imp 4749 4756
imp 4757 89
imp 4758 89
imp 4743 4759
imp 4760 89
imp 4761 89
imp 4727 4762
imp 4763 89
imp 4764 89
imp 248 4765
imp 4766 89
imp 4767 89
imp 232 4768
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
imp 4779 89
all 4780
imp 4781 89
imp 4684 3541
all 4783
all 4784
all 4785
= 934 4730
imp 4787 89
all 4788
imp 4789 89
+ 4735 255
= 127 4791
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
imp 4790 4796
imp 4797 89
= 951 4745
imp 4799 89
all 4800
imp 4801 89
+ 4750 278
= 17 4803
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
imp 4802 4808
imp 4809 89
imp 4810 89
imp 4798 4811
imp 4812 89
imp 4813 89
imp 4786 4814
imp 4815 89
imp 4816 89
imp 248 4817
imp 4818 89
imp 4819 89
imp 232 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
+ 112 4250
= 4387 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
+ 127 2202
= 4843 4260
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
imp 4842 4851
imp 4852 89
imp 4834 4853
imp 4782 4854
all 4855
all 4856
= 250 3190
imp 4858 89
all 4859
imp 4860 89
v n25
* 17 4862
* 4685 5
+ 4863 4864
s 4865
+ 4866 1
= 4867 297
imp 4868 89
all 4869
imp 4870 89
+ 302 4865
= 262 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4871 4877
imp 4878 89
* 5 4862
+ 17 4880
s 4881
+ 4882 1
= 4883 316
imp 4884 89
all 4885
imp 4886 89
+ 321 4881
= 278 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 4887 4893
imp 4894 89
imp 4895 89
imp 4879 4896
imp 4897 89
imp 287 4898
imp 271 4899
imp 4861 4900
all 4901
all 4902
all 4903
s 2138
* 4905 112
s 4906
= 1629 4907
imp 4908 89
all 4909
imp 4910 89
* 1 4907
+ 4912 290
= 127 4913
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 4911 4918
imp 4919 89
* 4905 5
s 4921
= 1642 4922
imp 4923 89
all 4924
imp 4925 89
* 1 4922
+ 4927 262
= 17 4928
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 4926 4933
imp 4934 89
imp 4935 89
imp 4920 4936
imp 4937 89
imp 4938 89
imp 4904 4939
imp 4940 89
imp 4941 89
imp 248 4942
imp 4943 89
imp 4944 89
imp 232 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4861 4606
all 4960
all 4961
all 4962
= 934 4907
imp 4964 89
all 4965
imp 4966 89
+ 4912 255
= 127 4968
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
imp 4967 4973
imp 4974 89
= 951 4922
imp 4976 89
all 4977
imp 4978 89
+ 4927 278
= 17 4980
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 4979 4985
imp 4986 89
imp 4987 89
imp 4975 4988
imp 4989 89
imp 4990 89
imp 4963 4991
imp 4992 89
imp 4993 89
imp 248 4994
imp 4995 89
imp 4996 89
imp 232 4997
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
imp 5008 89
all 5009
imp 5010 89
+ 112 4283
= 4282 5012
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
+ 127 1814
= 5020 4293
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
imp 5019 5028
imp 5029 89
imp 5011 5030
imp 4959 5031
all 5032
all 5033
all 5034
spec 5035 112 2307
spec 4857 17 5036
spec 4680 5 5037
spec 4586 1 5038
mp 4486 5039 2307
mp 3782 5040 2307
mp 4337 2307 2307
intro 5042
intro 5043
mp 4438 5041 5044
intro 5045
dne 5046
mp 4337 4427 5047
mp 4328 5048 2307
mp 4182 4319 5049
+ 1240 892
+ 889 3287
= 5051 5052
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
+ 1813 1538
+ 1242 3459
= 5060 5061
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
* 1242 17
+ 5069 3459
= 4194 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 4581 5077
imp 5068 5078
+ 1811 1243
+ 1240 3566
= 5080 5081
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
* 1811 112
+ 5089 1243
* 1240 17
+ 5091 3566
= 5090 5092
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 4233 5099
imp 5088 5100
all 5101
+ 2138 2202
= 5103 4251
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
* 2138 112
+ 5111 2202
= 5112 4397
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 4267 5119
imp 5110 5120
all 5121
all 5122
spec 4422 889 4423
spec 5123 884 5124
spec 5102 17 5125
spec 5079 1 5126
+ 1240 51
+ 5128 892
+ 889 51
+ 5130 3287
= 5129 5131
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
+ 1813 17
+ 5139 1538
+ 1242 17
+ 5141 3459
= 5140 5142
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 5068
+ 1811 17
+ 5151 1243
+ 1397 3566
= 5152 5153
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
= 5080 4659
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5160 5167
all 5168
+ 133 2202
+ 1397 4250
= 5170 5171
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
= 4843 4835
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5178 5185
all 5186
all 5187
spec 1530 288 2307
spec 5188 889 5189
spec 5169 884 5190
spec 5150 51 5191
+ 1813 51
+ 5193 1538
= 5194 4132
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
* 891 891
+ 884 51
* 1240 1240
+ 5204 3459
= 4144 5205
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
* 1242 1242
+ 1240 3459
= 4347 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
* 1811 1811
+ 5222 1538
+ 5091 3459
= 5223 5224
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 4354 5231
imp 5221 5232
+ 2138 1243
+ 1813 3566
= 5234 5235
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
+ 5111 1243
* 1813 17
+ 5244 3566
= 5243 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 4233 5252
imp 5242 5253
all 5254
+ 2657 2202
= 5256 4251
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
* 2657 112
+ 5264 2202
= 5265 4397
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 4267 5272
imp 5263 5273
all 5274
all 5275
spec 4422 1242 4423
spec 5276 891 5277
spec 5255 1242 5278
spec 5233 891 5279
mp 4328 5280 2307
mp 4328 5281 2307
subst 5212 5213 5130 2307 5282
subst 5201 5202 5203 2307 5283
mp 5138 5192 5284
mp 5059 5127 5285
mp 4436 2307 2307
intro 5287
intro 5288
mp 4438 5041 5289
intro 5290
dne 5291
mp 4436 5286 5292
mp 4172 5050 5293
subst 4155 4158 262 4162 5294
subst 4139 3106 278 4143 5295
mp 4118 2307 5296
+ 288 1538
= 5298 4132
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
= 1 278
refl 127
law 5307
subst 5306 127 3109 2307 5308
* 112 1240
+ 127 5310
+ 5311 3459
= 4144 5312
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
+ 112 1537
= 1 262
refl 255
law 5322
subst 5321 255 5320 2307 5323
* 127 1813
+ 5325 892
+ 1537 3287
= 5326 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
* 278 1811
+ 5335 1538
= 5336 4132
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
+ 255 5335
+ 5344 1538
+ 133 3459
= 5345 5346
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5343 5353
imp 4346 5354
+ 262 112
+ 5356 1243
+ 278 17
+ 5358 3566
= 5357 5359
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 4233 5366
imp 4373 5367
all 5368
+ 290 112
+ 5370 2202
= 5371 4270
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 4267 5378
imp 4394 5379
all 5380
all 5381
spec 4314 112 4315
spec 5382 5 5383
spec 5369 1537 5384
spec 5355 3108 5385
mp 4337 5386 5047
+ 112 3459
= 4574 5388
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
+ 495 3459
= 5336 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 4354 5403
imp 5395 5404
+ 127 3566
= 4667 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
* 255 112
+ 5414 1243
+ 146 3566
= 5415 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 4233 5423
imp 5413 5424
all 5425
+ 262 2202
= 5427 4251
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
+ 4374 2202
= 5435 4397
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 4267 5442
imp 5434 5443
all 5444
all 5445
spec 4422 17 4423
spec 5446 1 5447
spec 5426 1242 5448
spec 5405 891 5449
mp 4436 5450 5292
mp 4328 5451 2307
mp 5334 5387 5452
subst 5319 5320 255 5324 5453
subst 5305 3109 127 5309 5454
mp 4127 5297 5455
intro 5456
intro 5457
mp 3110 2307 2307
intro 5459
intro 5460
mp 3112 2307 5461
intro 5462
dne 5463
mp 3110 5458 5464
intro 5465
mp 3107 2307 2307
intro 5467
intro 5468
mp 3112 2307 5469
intro 5470
dne 5471
mp 3107 5466 5472
intro 5473
mp 3113 2307 2307
intro 5475
intro 5476
mp 3783 2307 5477
intro 5478
dne 5479
mp 3113 5474 5480
intro 5481
mp 3782 2307 2307
intro 5483
intro 5484
mp 3783 2307 5485
intro 5486
dne 5487
mp 3782 5482 5488
intro 5489
mp 3784 5490 2307
mp 4130 2307 5491
intro 5492
gen 5493
mp 3786 2307 5494
intro 5495
dne 5496
mp 4109 2307 5497
intro 5498
gen 5499
mp 3789 4088 5500
intro 5501
dne 5502
intro 5503
mp 3110 5504 5464
intro 5505
mp 3107 5506 5472
intro 5507
mp 3115 2307 5477
intro 5509
dne 5510
mp 3113 5508 5511
intro 5512
mp 3104 2307 2307
intro 5514
intro 5515
mp 3115 2307 5516
intro 5517
dne 5518
mp 3104 5513 5519
intro 5520
mp 3116 5521 2307
mp 3758 2307 5522
intro 5523
gen 5524
mp 3118 2307 5525
intro 5526
dne 5527
mp 3737 2307 5528
intro 5529
gen 5530
mp 3121 3718 5531
intro 5532
dne 5533
intro 5534
intro 5535
gen 5536
gen 5537
gen 5538
gen 5539
intro 5540
gen 5541
mp 2401 3032 5542
intro 5543
intro 5544
intro 5545
gen 5546
gen 5547
gen 5548
gen 5549
gen 5550
mp 2300 2317 5551
intro 5552
imp 1598 2100
all 5554
all 5555
imp 995 1574
all 5557
all 5558
all 5559
imp 5560 1215
imp 5561 89
imp 5562 89
imp 248 5563
imp 5564 89
imp 5565 89
imp 232 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 2111
all 5581
all 5582
imp 5583 89
imp 5556 5584
imp 5585 89
* 112 112
= 5587 1532
+ 1241 892
s 5589
+ 5590 1
= 5591 297
imp 5592 89
all 5593
imp 5594 89
+ 302 5589
= 262 5596
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 5595 5601
imp 5602 89
imp 5603 1275
imp 5604 89
imp 287 5605
imp 271 5606
imp 888 5607
all 5608
all 5609
all 5610
imp 5611 970
imp 5612 89
imp 5613 89
imp 248 5614
imp 5615 89
imp 5616 89
imp 232 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 2100
all 5632
all 5633
imp 995 5607
all 5635
all 5636
all 5637
imp 5638 1215
imp 5639 89
imp 5640 89
imp 248 5641
imp 5642 89
imp 5643 89
imp 232 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 2111
all 5659
all 5660
imp 5661 89
imp 5634 5662
imp 5663 89
all 5664
imp 5588 5665
spec 2120 17 2307
spec 5666 5 5667
mp 1536 5668 2307
spec 5586 1 5669
mp 2103 2307 2307
intro 5671
intro 5672
mp 2116 5670 5673
intro 5674
dne 5675
gen 5676
intro 5677
gen 5678
gen 5679
mp 2125 5553 5680
intro 5681
= 250 3131
imp 5683 89
all 5684
imp 5685 89
imp 5686 928
all 5687
all 5688
all 5689
s 1005
* 5691 112
s 5692
= 934 5693
imp 5694 89
all 5695
imp 5696 89
* 1 5693
+ 5698 255
= 127 5699
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
imp 5697 5704
imp 5705 89
* 5691 5
s 5707
= 951 5708
imp 5709 89
all 5710
imp 5711 89
* 1 5708
+ 5713 278
= 17 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 5712 5719
imp 5720 89
imp 5721 89
imp 5706 5722
imp 5723 89
imp 5724 89
imp 5690 5725
imp 5726 89
imp 5727 89
imp 248 5728
imp 5729 89
imp 5730 89
imp 232 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
s 702
+ 5746 2092
= 2091 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5745 5754
all 5755
all 5756
imp 5757 89
imp 2114 5758
imp 5759 89
imp 2117 5760
all 5761
+ 0 2092
= 2091 5763
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 1168 5770
all 5771
all 5772
= 250 51
imp 5774 89
all 5775
imp 5776 89
imp 5777 1116
all 5778
all 5779
all 5780
* 216 112
s 5782
= 934 5783
imp 5784 89
all 5785
imp 5786 89
* 1 5783
+ 5788 255
= 127 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5787 5794
imp 5795 89
s 2090
= 951 5797
imp 5798 89
all 5799
imp 5800 89
* 1 5797
+ 5802 278
= 17 5803
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
imp 5801 5808
imp 5809 89
imp 5810 89
imp 5796 5811
imp 5812 89
imp 5813 89
imp 5781 5814
imp 5815 89
imp 5816 89
imp 248 5817
imp 5818 89
imp 5819 89
imp 232 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
+ 51 2092
= 2091 5835
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5834 5842
all 5843
all 5844
imp 5845 89
imp 5773 5846
imp 5847 89
ind 2117
+ 112 2090
+ 17 2092
= 5850 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 254 928
all 5859
all 5860
all 5861
imp 5862 2829
imp 5863 89
imp 5864 89
imp 248 5865
imp 5866 89
imp 5867 89
imp 232 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 2852
imp 254 1574
all 5884
all 5885
all 5886
imp 5887 1148
imp 5888 89
imp 5889 89
imp 248 5890
imp 5891 89
imp 5892 89
imp 232 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5907 1171
all 5908
+ 1241 1080
s 5910
+ 5911 1
= 5912 297
imp 5913 89
all 5914
imp 5915 89
+ 302 5910
= 262 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 5916 5922
imp 5923 89
imp 5924 1275
imp 5925 89
imp 287 5926
imp 271 5927
imp 254 5928
all 5929
all 5930
all 5931
imp 5932 1148
imp 5933 89
imp 5934 89
imp 248 5935
imp 5936 89
imp 5937 89
imp 232 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 1171
all 5953
all 5954
spec 1175 112 2307
spec 5955 17 5956
spec 5909 5 5957
spec 5883 1 5958
mp 1168 5959 2307
mp 1170 5960 3014
intro 5961
dne 5962
= 2091 5851
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
spec 1186 216 2307
spec 5970 1 5971
subst 5858 1 0 5963 5972
intro 5973
gen 5974
gen 5975
mp 5773 2307 5976
* 0 112
+ 51 5978
* 0 127
+ 51 5980
= 5981 1
+ 51 0
add0 51
law 5984
= 5981 233
spec 49 112 2307
refl 5979
law 5988
subst 5986 5978 0 5987 5989
subst 5982 5983 51 5985 5990
* 17 0
+ 218 5992
= 5 5993
= 1 5979
imp 5995 89
imp 5994 5996
imp 1120 342
imp 5998 89
imp 5999 89
imp 248 6000
imp 6001 89
imp 6002 89
imp 232 6003
imp 6004 89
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
imp 5862 342
imp 6018 89
imp 6019 89
imp 248 6020
imp 6021 89
imp 6022 89
imp 232 6023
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
imp 6034 89
all 6035
imp 6036 89
imp 5777 928
all 6038
all 6039
all 6040
= 1642 5783
imp 6042 89
all 6043
imp 6044 89
+ 5788 262
= 127 6046
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
imp 6045 6051
imp 6052 89
imp 6053 5811
imp 6054 89
imp 6055 89
imp 6041 6056
imp 6057 89
imp 6058 89
imp 248 6059
imp 6060 89
imp 6061 89
imp 232 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
* 51 127
* 112 0
+ 6077 6078
= 17 6079
= 1 5981
imp 6081 89
imp 6080 6082
imp 6083 89
imp 6076 6084
imp 6037 6085
imp 5887 342
imp 6087 89
imp 6088 89
imp 248 6089
imp 6090 89
imp 6091 89
imp 232 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 5777 1574
all 6107
all 6108
all 6109
imp 6110 5814
imp 6111 89
imp 6112 89
imp 248 6113
imp 6114 89
imp 6115 89
imp 232 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
* 51 278
* 127 0
+ 6131 6132
= 5 6133
* 0 278
+ 51 6135
= 1 6136
imp 6137 89
imp 6134 6138
imp 6139 89
imp 6130 6140
imp 6106 6141
all 6142
imp 232 2430
imp 6144 89
imp 6145 89
imp 2457 6146
imp 6147 89
imp 6148 89
imp 248 6149
imp 6150 89
imp 6151 89
imp 232 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 5777 1279
all 6167
all 6168
all 6169
imp 6170 5814
imp 6171 89
imp 6172 89
imp 248 6173
imp 6174 89
imp 6175 89
imp 232 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
* 51 255
+ 6191 1758
= 5 6192
+ 51 1761
= 1 6194
imp 6195 89
imp 6193 6196
imp 6197 89
imp 6190 6198
imp 6166 6199
all 6200
all 6201
imp 2814 2433
imp 6203 89
imp 6204 89
imp 248 6205
imp 6206 89
imp 6207 89
imp 232 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 5777 2238
all 6223
all 6224
all 6225
imp 6226 5814
imp 6227 89
imp 6228 89
imp 248 6229
imp 6230 89
imp 6231 89
imp 232 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
* 112 262
* 255 17
+ 6247 6248
= 5 6249
* 17 262
+ 112 6251
= 1 6252
imp 6253 89
imp 6250 6254
imp 6255 89
imp 6246 6256
imp 6222 6257
all 6258
all 6259
all 6260
imp 1239 1850
all 6262
all 6263
all 6264
imp 6265 1658
imp 6266 89
imp 6267 89
imp 248 6268
imp 6269 89
imp 6270 89
imp 232 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 1697 1850
all 6286
all 6287
all 6288
imp 6289 1736
imp 6290 89
imp 6291 89
imp 248 6292
imp 6293 89
imp 6294 89
imp 232 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
* 112 290
* 262 17
+ 6310 6311
= 5 6312
* 17 290
+ 112 6314
= 1 6315
imp 6316 89
imp 6313 6317
imp 6318 89
imp 6309 6319
imp 6285 6320
all 6321
all 6322
all 6323
all 6324
+ 2139 1243
s 6326
+ 6327 1
= 6328 297
imp 6329 89
all 6330
imp 6331 89
+ 302 6326
= 262 6333
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 6332 6338
imp 6339 89
imp 6340 2172
imp 6341 89
imp 287 6342
imp 271 6343
imp 1239 6344
all 6345
all 6346
all 6347
imp 6348 1658
imp 6349 89
imp 6350 89
imp 248 6351
imp 6352 89
imp 6353 89
imp 232 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 1697 6344
all 6369
all 6370
all 6371
imp 6372 1736
imp 6373 89
imp 6374 89
imp 248 6375
imp 6376 89
imp 6377 89
imp 232 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
* 112 288
+ 6393 1758
= 5 6394
+ 112 289
= 1 6396
imp 6397 89
imp 6395 6398
imp 6399 89
imp 6392 6400
imp 6368 6401
all 6402
all 6403
all 6404
all 6405
all 6406
spec 1774 112 2307
spec 6407 17 6408
spec 6325 0 6409
spec 6261 51 6410
spec 6202 0 6411
spec 6143 5 6412
spec 6086 1 6413
+ 890 291
s 6415
+ 6416 1
= 6417 297
imp 6418 89
all 6419
imp 6420 89
+ 302 6415
= 262 6422
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 6421 6427
imp 6428 89
imp 6429 924
imp 6430 89
imp 287 6431
imp 271 6432
imp 254 6433
all 6434
all 6435
all 6436
imp 6437 342
imp 6438 89
imp 6439 89
imp 248 6440
imp 6441 89
imp 6442 89
imp 232 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
spec 363 112 2307
spec 6457 17 6458
mp 6017 6414 6459
mp 5834 6460 2307
mp 5995 2307 2307
intro 6462
intro 6463
mp 5997 6461 6464
intro 6465
dne 6466
subst 104 5979 51 5991 6467
subst 5858 1 51 6468 5972
intro 6469
gen 6470
gen 6471
mp 5845 5977 6472
intro 6473
mp 5848 5849 6474
mp 2114 2307 2307
intro 6476
intro 6477
mp 2116 2307 6478
intro 6479
dne 6480
mp 2114 2307 6481
imp 1756 1349
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
= 250 1921
imp 6490 89
all 6491
imp 6492 89
imp 6493 1574
all 6494
all 6495
all 6496
s 1628
s 6498
* 6499 112
s 6500
= 1642 6501
imp 6502 89
all 6503
imp 6504 89
* 1 6501
+ 6506 262
= 127 6507
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 6505 6512
imp 6513 89
* 6499 5
s 6515
= 951 6516
imp 6517 89
all 6518
imp 6519 89
* 1 6516
+ 6521 278
= 17 6522
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
imp 6520 6527
imp 6528 89
imp 6529 89
imp 6514 6530
imp 6531 89
imp 6532 89
imp 6497 6533
imp 6534 89
imp 6535 89
imp 248 6536
imp 6537 89
imp 6538 89
imp 232 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 3126 2238
all 6554
all 6555
all 6556
= 934 3133
imp 6558 89
all 6559
imp 6560 89
+ 3138 255
= 127 6562
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 6561 6567
imp 6568 89
imp 6569 3162
imp 6570 89
imp 6571 89
imp 6557 6572
imp 6573 89
imp 6574 89
imp 248 6575
imp 6576 89
imp 6577 89
imp 232 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
* 5 262
+ 6593 1429
= 127 6594
* 1 262
+ 5 6596
= 17 6597
imp 6598 89
imp 6595 6599
imp 6600 89
imp 6601 89
imp 6592 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 6553 6610
= 250 3823
imp 6612 89
all 6613
imp 6614 89
imp 6615 1279
all 6616
all 6617
all 6618
s 1702
* 6620 112
s 6621
= 934 6622
imp 6623 89
all 6624
imp 6625 89
* 1 6622
+ 6627 255
= 127 6628
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 6626 6633
imp 6634 89
* 6620 5
s 6636
= 951 6637
imp 6638 89
all 6639
imp 6640 89
* 1 6637
+ 6642 278
= 17 6643
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 6641 6648
imp 6649 89
imp 6650 89
imp 6635 6651
imp 6652 89
imp 6653 89
imp 6619 6654
imp 6655 89
imp 6656 89
imp 248 6657
imp 6658 89
imp 6659 89
imp 232 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 1920 3337
imp 6675 89
imp 6676 89
imp 248 6677
imp 6678 89
imp 6679 89
imp 232 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
* 5 290
+ 6695 2265
= 112 6696
* 1 290
+ 5 6698
= 17 6699
imp 6700 89
imp 6697 6701
imp 6702 89
imp 6703 89
imp 6694 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6674 6712
all 6713
imp 995 2238
all 6715
all 6716
all 6717
imp 6718 1215
imp 6719 89
imp 6720 89
imp 248 6721
imp 6722 89
imp 6723 89
imp 232 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 2180 1318
imp 6739 89
imp 6740 89
imp 248 6741
imp 6742 89
imp 6743 89
imp 232 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
+ 311 2547
= 112 6759
* 1 288
+ 5 6761
= 17 6762
imp 6763 89
imp 6760 6764
imp 6765 89
imp 6766 89
imp 6758 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 6738 6775
all 6776
all 6777
+ 1812 892
s 6779
+ 6780 1
= 6781 297
imp 6782 89
all 6783
imp 6784 89
+ 302 6779
= 262 6786
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
imp 6785 6791
imp 6792 89
imp 6793 1846
imp 6794 89
imp 287 6795
imp 271 6796
imp 995 6797
all 6798
all 6799
all 6800
imp 6801 1215
imp 6802 89
imp 6803 89
imp 248 6804
imp 6805 89
imp 6806 89
imp 232 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
+ 2658 1243
s 6822
+ 6823 1
= 6824 297
imp 6825 89
all 6826
imp 6827 89
+ 302 6822
= 262 6829
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
imp 6828 6834
imp 6835 89
imp 6836 2691
imp 6837 89
imp 287 6838
imp 271 6839
imp 1239 6840
all 6841
all 6842
all 6843
imp 6844 1318
imp 6845 89
imp 6846 89
imp 248 6847
imp 6848 89
imp 6849 89
imp 232 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
* 5 884
+ 6865 1340
= 112 6866
* 1 884
+ 5 6868
= 17 6869
imp 6870 89
imp 6867 6871
imp 6872 89
imp 6873 89
imp 6864 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6821 6882
all 6883
all 6884
all 6885
spec 1362 127 2307
spec 6886 112 6887
spec 6778 168 6888
spec 6714 5 6889
spec 6611 1 6890
mp 5745 6891 2307
s 704
+ 6893 2092
= 5850 6894
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
+ 127 2090
s 933
+ 6903 2092
= 6902 6904
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
imp 1854 3084
imp 6912 89
imp 6913 89
imp 248 6914
imp 6915 89
imp 6916 89
imp 232 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6931 6704
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
all 6937
= 1642 3133
imp 6939 89
all 6940
imp 6941 89
+ 3138 262
= 127 6943
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 6942 6948
imp 6949 89
imp 6950 3162
imp 6951 89
imp 6952 89
imp 6557 6953
imp 6954 89
imp 6955 89
imp 248 6956
imp 6957 89
imp 6958 89
imp 232 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 3189 2176
all 6974
all 6975
all 6976
imp 6977 3266
imp 6978 89
imp 6979 89
imp 248 6980
imp 6981 89
imp 6982 89
imp 232 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
= 127 6759
imp 6998 6764
imp 6999 89
imp 7000 89
imp 6997 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 6973 7009
imp 3361 2695
all 7011
all 7012
all 7013
imp 7014 3438
imp 7015 89
imp 7016 89
imp 248 7017
imp 7018 89
imp 7019 89
imp 232 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
+ 6865 2577
= 112 7035
imp 7036 6871
imp 7037 89
imp 7038 89
imp 7034 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 6694 7047
all 7048
imp 995 2176
all 7050
all 7051
all 7052
imp 7053 1215
imp 7054 89
imp 7055 89
imp 248 7056
imp 7057 89
imp 7058 89
imp 232 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 1239 3052
all 7074
all 7075
all 7076
imp 7077 1318
imp 7078 89
imp 7079 89
imp 248 7080
imp 7081 89
imp 7082 89
imp 232 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
= 112 3106
= 17 3109
imp 7099 89
imp 7098 7100
imp 7101 89
imp 7102 89
imp 7097 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7073 7111
all 7112
all 7113
+ 2658 892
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
imp 7129 2691
imp 7130 89
imp 287 7131
imp 271 7132
imp 995 7133
all 7134
all 7135
all 7136
imp 7137 1215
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
+ 3191 1243
s 7158
+ 7159 1
= 7160 297
imp 7161 89
all 7162
imp 7163 89
+ 302 7158
= 262 7165
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 7164 7170
imp 7171 89
imp 7172 3224
imp 7173 89
imp 287 7174
imp 271 7175
imp 1239 7176
all 7177
all 7178
all 7179
imp 7180 1318
imp 7181 89
imp 7182 89
imp 248 7183
imp 7184 89
imp 7185 89
imp 232 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
+ 908 1340
= 112 7201
imp 7202 3293
imp 7203 89
imp 7204 89
imp 7200 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7157 7213
all 7214
all 7215
all 7216
spec 1362 255 2307
spec 7217 278 7218
spec 7114 127 7219
spec 7049 5 7220
spec 7010 1 7221
mp 1756 7222 2307
+ 278 2090
+ 1005 2092
= 7224 7225
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
+ 255 2090
+ 6498 2092
= 7233 7234
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
+ 255 17
+ 7242 2090
+ 6498 290
+ 7244 2092
= 7243 7245
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
+ 290 2092
= 2091 7253
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
+ 5356 2090
+ 1702 17
+ 7262 2092
= 7261 7263
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
+ 262 2090
+ 1702 2092
= 7271 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 7270 7279
imp 5858 7280
+ 5370 2090
+ 3131 17
+ 7283 2092
= 7282 7284
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
+ 290 2090
+ 3131 2092
= 7292 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7291 7300
imp 5858 7301
all 7302
+ 288 112
+ 7304 2090
+ 133 2092
= 7305 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
+ 288 2090
= 7314 2093
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7313 7321
imp 5858 7322
all 7323
all 7324
+ 1447 2090
= 7326 7306
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
= 7224 2093
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7333 7340
imp 5858 7341
all 7342
all 7343
all 7344
spec 1802 216 2307
spec 7345 127 7346
spec 7325 6903 7347
spec 7303 1 7348
spec 7281 255 7349
= 1642 3234
imp 7351 89
all 7352
imp 7353 89
+ 3239 262
= 127 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7354 7360
imp 7361 89
imp 7362 3263
imp 7363 89
imp 7364 89
imp 6977 7365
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
+ 288 2092
= 2091 7386
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7385 7393
+ 884 2092
= 2091 7395
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7034 7402
all 7403
all 7404
imp 3953 2695
all 7406
all 7407
all 7408
imp 7409 3992
imp 7410 89
imp 7411 89
imp 248 7412
imp 7413 89
imp 7414 89
imp 232 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
+ 991 2092
= 2091 7430
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
imp 7429 7437
all 7438
all 7439
imp 7440 89
imp 7405 7441
mp 7405 2307 2307
intro 7443
intro 7444
mp 7442 2307 7445
intro 7446
dne 7447
spec 7404 5 7448
spec 7394 1 7449
mp 6931 7450 2307
mp 7260 7350 7451
+ 0 2090
= 7453 7245
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
= 7243 5763
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
= 7261 5763
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
= 7453 5851
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
= 7261 5851
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 7481 7488
imp 7474 7489
+ 6903 255
+ 290 127
+ 7492 2090
+ 112 2092
= 7493 7494
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
= 7493 5851
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 5858 7508
imp 7501 7509
all 7510
= 6902 7494
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
= 6902 5851
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 5858 7525
imp 7518 7526
all 7527
all 7528
spec 1394 216 2307
spec 7529 128 7530
spec 7511 0 7531
spec 7490 7491 7532
= 1 618
= 618 2042
= 128 2045
imp 7536 89
imp 7535 7537
= 1855 1987
imp 7539 89
all 7540
imp 7541 89
+ 1992 884
= 127 7543
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
imp 7542 7548
imp 7549 89
= 1872 2002
imp 7551 89
all 7552
imp 7553 89
+ 2007 288
= 17 7555
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
imp 7554 7560
imp 7561 89
imp 7562 89
imp 7550 7563
imp 7564 89
imp 7565 89
imp 1984 7566
imp 7567 89
imp 7568 89
imp 248 7569
imp 7570 89
imp 7571 89
imp 232 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
* 288 288
+ 290 51
= 7587 7588
= 934 3249
imp 7590 89
all 7591
imp 7592 89
+ 3254 255
= 17 7594
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 7593 7599
imp 7600 89
imp 7601 89
imp 7362 7602
imp 7603 89
imp 7604 89
imp 6977 7605
imp 7606 89
imp 7607 89
imp 248 7608
imp 7609 89
imp 7610 89
imp 232 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 3818 2176
all 7626
all 7627
all 7628
= 1629 3840
imp 7630 89
all 7631
imp 7632 89
+ 3845 290
= 17 7634
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 7633 7639
imp 7640 89
imp 7641 89
imp 3838 7642
imp 7643 89
imp 7644 89
imp 7629 7645
imp 7646 89
imp 7647 89
imp 248 7648
imp 7649 89
imp 7650 89
imp 232 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
s 3814
= 250 7666
imp 7667 89
all 7668
imp 7669 89
imp 7670 2176
all 7671
all 7672
all 7673
s 3823
* 7675 112
s 7676
= 4728 7677
imp 7678 89
all 7679
imp 7680 89
* 1 7677
+ 7682 891
= 127 7683
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 7681 7688
imp 7689 89
* 7675 5
s 7691
= 951 7692
imp 7693 89
all 7694
imp 7695 89
* 1 7692
+ 7697 278
= 17 7698
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
imp 7696 7703
imp 7704 89
imp 7705 89
imp 7690 7706
imp 7707 89
imp 7708 89
imp 7674 7709
imp 7710 89
imp 7711 89
imp 248 7712
imp 7713 89
imp 7714 89
imp 232 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
* 216 288
* 7730 127
= 7242 7731
* 7730 112
= 13 7733
imp 7734 89
imp 7732 7735
imp 7736 89
imp 7729 7737
imp 7665 7738
imp 7625 7739
imp 7589 7740
* 884 884
+ 288 51
= 7742 7743
imp 7014 4466
imp 7745 89
imp 7746 89
imp 248 7747
imp 7748 89
imp 7749 89
imp 232 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
= 1855 3960
imp 7765 89
all 7766
imp 7767 89
+ 3965 884
= 127 7769
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 7768 7774
imp 7775 89
= 1872 3975
imp 7777 89
all 7778
imp 7779 89
+ 3980 288
= 17 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7780 7786
imp 7787 89
imp 7788 89
imp 7776 7789
imp 7790 89
imp 7791 89
imp 7409 7792
imp 7793 89
imp 7794 89
imp 248 7795
imp 7796 89
imp 7797 89
imp 232 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
s 3949
= 250 7813
imp 7814 89
all 7815
imp 7816 89
imp 7817 2695
all 7818
all 7819
all 7820
s 3958
* 7822 112
s 7823
= 934 7824
imp 7825 89
all 7826
imp 7827 89
* 1 7824
+ 7829 255
= 127 7830
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
imp 7828 7835
imp 7836 89
* 7822 5
s 7838
= 951 7839
imp 7840 89
all 7841
imp 7842 89
* 1 7839
+ 7844 278
= 17 7845
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
imp 7843 7850
imp 7851 89
imp 7852 89
imp 7837 7853
imp 7854 89
imp 7855 89
imp 7821 7856
imp 7857 89
imp 7858 89
imp 248 7859
imp 7860 89
imp 7861 89
imp 232 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
+ 5 112
* 216 884
* 7878 278
= 7877 7879
* 7878 127
= 42 7881
imp 7882 89
imp 7880 7883
imp 7884 89
imp 7876 7885
imp 7812 7886
imp 7764 7887
imp 7744 7888
all 7889
= 5202 5203
imp 3881 3052
all 7892
all 7893
all 7894
imp 7895 4518
imp 7896 89
imp 7897 89
imp 248 7898
imp 7899 89
imp 7900 89
imp 232 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
= 250 4905
imp 7916 89
all 7917
imp 7918 89
imp 7919 3052
all 7920
all 7921
all 7922
* 1976 112
s 7924
= 4728 7925
imp 7926 89
all 7927
imp 7928 89
* 1 7925
+ 7930 891
= 127 7931
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 7929 7936
imp 7937 89
* 1976 5
s 7939
= 1642 7940
imp 7941 89
all 7942
imp 7943 89
* 1 7940
+ 7945 262
= 17 7946
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
imp 7944 7951
imp 7952 89
imp 7953 89
imp 7938 7954
imp 7955 89
imp 7956 89
imp 7923 7957
imp 7958 89
imp 7959 89
imp 248 7960
imp 7961 89
imp 7962 89
imp 232 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
s 4905
= 250 7978
imp 7979 89
all 7980
imp 7981 89
imp 7982 3052
all 7983
all 7984
all 7985
s 1976
* 7987 112
s 7988
= 934 7989
imp 7990 89
all 7991
imp 7992 89
* 1 7989
+ 7994 255
= 127 7995
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
imp 7993 8000
imp 8001 89
* 7987 5
s 8003
= 951 8004
imp 8005 89
all 8006
imp 8007 89
* 1 8004
+ 8009 278
= 17 8010
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 8008 8015
imp 8016 89
imp 8017 89
imp 8002 8018
imp 8019 89
imp 8020 89
imp 7986 8021
imp 8022 89
imp 8023 89
imp 248 8024
imp 8025 89
imp 8026 89
imp 232 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
+ 5 127
* 216 891
* 8043 255
= 8042 8044
+ 1 112
* 8043 17
= 8046 8047
imp 8048 89
imp 8045 8049
imp 8050 89
imp 8041 8051
imp 7977 8052
imp 7915 8053
imp 7891 8054
all 8055
all 8056
* 889 889
+ 891 51
= 8058 8059
imp 4016 3228
all 8061
all 8062
all 8063
imp 8064 4638
imp 8065 89
imp 8066 89
imp 248 8067
imp 8068 89
imp 8069 89
imp 232 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
s 2657
= 250 8085
imp 8086 89
all 8087
imp 8088 89
imp 8089 3228
all 8090
all 8091
all 8092
* 7666 112
s 8094
= 1629 8095
imp 8096 89
all 8097
imp 8098 89
* 1 8095
+ 8100 290
= 127 8101
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 8099 8106
imp 8107 89
* 7666 5
s 8109
= 1642 8110
imp 8111 89
all 8112
imp 8113 89
* 1 8110
+ 8115 262
= 17 8116
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
imp 8114 8121
imp 8122 89
imp 8123 89
imp 8108 8124
imp 8125 89
imp 8126 89
imp 8093 8127
imp 8128 89
imp 8129 89
imp 248 8130
imp 8131 89
imp 8132 89
imp 232 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
s 8085
= 250 8148
imp 8149 89
all 8150
imp 8151 89
imp 8152 3228
all 8153
all 8154
all 8155
s 7666
* 8157 112
s 8158
= 934 8159
imp 8160 89
all 8161
imp 8162 89
* 1 8159
+ 8164 255
= 127 8165
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
imp 8163 8170
imp 8171 89
* 8157 5
s 8173
= 951 8174
imp 8175 89
all 8176
imp 8177 89
* 1 8174
+ 8179 278
= 17 8180
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
imp 8178 8185
imp 8186 89
imp 8187 89
imp 8172 8188
imp 8189 89
imp 8190 89
imp 8156 8191
imp 8192 89
imp 8193 89
imp 248 8194
imp 8195 89
imp 8196 89
imp 232 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
* 216 889
* 8212 112
= 2040 8213
* 8212 17
= 2044 8215
imp 8216 89
imp 8214 8217
imp 8218 89
imp 8211 8219
imp 8147 8220
imp 8084 8221
imp 8060 8222
all 8223
all 8224
all 8225
= 5213 5130
imp 4684 3400
all 8228
all 8229
all 8230
= 1872 4745
imp 8232 89
all 8233
imp 8234 89
+ 4750 288
= 17 8236
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
imp 8235 8241
imp 8242 89
imp 8243 89
imp 4743 8244
imp 8245 89
imp 8246 89
imp 8231 8247
imp 8248 89
imp 8249 89
imp 248 8250
imp 8251 89
imp 8252 89
imp 232 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
s 2722
= 250 8268
imp 8269 89
all 8270
imp 8271 89
imp 8272 3400
all 8273
all 8274
all 8275
* 7813 112
s 8277
= 1629 8278
imp 8279 89
all 8280
imp 8281 89
* 1 8278
+ 8283 290
= 127 8284
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
imp 8282 8289
imp 8290 89
* 7813 5
s 8292
= 1642 8293
imp 8294 89
all 8295
imp 8296 89
* 1 8293
+ 8298 262
= 17 8299
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
imp 8297 8304
imp 8305 89
imp 8306 89
imp 8291 8307
imp 8308 89
imp 8309 89
imp 8276 8310
imp 8311 89
imp 8312 89
imp 248 8313
imp 8314 89
imp 8315 89
imp 232 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
s 8268
= 250 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 3400
all 8336
all 8337
all 8338
s 7813
* 8340 112
s 8341
= 934 8342
imp 8343 89
all 8344
imp 8345 89
* 1 8342
+ 8347 255
= 127 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8346 8353
imp 8354 89
* 8340 5
s 8356
= 951 8357
imp 8358 89
all 8359
imp 8360 89
* 1 8357
+ 8362 278
= 17 8363
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
imp 8361 8368
imp 8369 89
imp 8370 89
imp 8355 8371
imp 8372 89
imp 8373 89
imp 8339 8374
imp 8375 89
imp 8376 89
imp 248 8377
imp 8378 89
imp 8379 89
imp 232 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
+ 5 255
* 216 1242
* 8396 112
= 8395 8397
* 8396 17
= 2044 8399
imp 8400 89
imp 8398 8401
imp 8402 89
imp 8394 8403
imp 8330 8404
imp 8267 8405
imp 8227 8406
all 8407
all 8408
all 8409
all 8410
+ 1242 51
= 5204 8412
imp 4861 3541
all 8414
all 8415
all 8416
= 1855 4907
imp 8418 89
all 8419
imp 8420 89
+ 4912 884
= 127 8422
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
imp 8421 8427
imp 8428 89
= 1872 4922
imp 8430 89
all 8431
imp 8432 89
+ 4927 288
= 17 8434
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 8433 8439
imp 8440 89
imp 8441 89
imp 8429 8442
imp 8443 89
imp 8444 89
imp 8417 8445
imp 8446 89
imp 8447 89
imp 248 8448
imp 8449 89
imp 8450 89
imp 232 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
s 3190
= 250 8466
imp 8467 89
all 8468
imp 8469 89
imp 8470 3541
all 8471
all 8472
all 8473
* 7978 112
s 8475
= 1629 8476
imp 8477 89
all 8478
imp 8479 89
* 1 8476
+ 8481 290
= 127 8482
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
imp 8480 8487
imp 8488 89
* 7978 5
s 8490
= 1642 8491
imp 8492 89
all 8493
imp 8494 89
* 1 8491
+ 8496 262
= 17 8497
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
imp 8495 8502
imp 8503 89
imp 8504 89
imp 8489 8505
imp 8506 89
imp 8507 89
imp 8474 8508
imp 8509 89
imp 8510 89
imp 248 8511
imp 8512 89
imp 8513 89
imp 232 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
s 8466
= 250 8529
imp 8530 89
all 8531
imp 8532 89
imp 8533 3541
all 8534
all 8535
all 8536
s 7978
* 8538 112
s 8539
= 934 8540
imp 8541 89
all 8542
imp 8543 89
* 1 8540
+ 8545 255
= 127 8546
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
imp 8544 8551
imp 8552 89
* 8538 5
s 8554
= 951 8555
imp 8556 89
all 8557
imp 8558 89
* 1 8555
+ 8560 278
= 17 8561
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
imp 8559 8566
imp 8567 89
imp 8568 89
imp 8553 8569
imp 8570 89
imp 8571 89
imp 8537 8572
imp 8573 89
imp 8574 89
imp 248 8575
imp 8576 89
imp 8577 89
imp 232 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
* 216 1240
* 8593 112
= 2040 8594
* 8593 17
= 2044 8596
imp 8597 89
imp 8595 8598
imp 8599 89
imp 8592 8600
imp 8528 8601
imp 8465 8602
imp 8413 8603
all 8604
all 8605
all 8606
all 8607
all 8608
* 1813 1813
= 8610 5128
imp 1810 4606
all 8612
all 8613
all 8614
imp 8615 1891
imp 8616 89
imp 8617 89
imp 248 8618
imp 8619 89
imp 8620 89
imp 232 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
imp 1916 4606
all 8636
all 8637
all 8638
imp 8639 1955
imp 8640 89
imp 8641 89
imp 248 8642
imp 8643 89
imp 8644 89
imp 232 8645
imp 8646 89
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
imp 1980 4606
all 8660
all 8661
all 8662
imp 8663 2019
imp 8664 89
imp 8665 89
imp 248 8666
imp 8667 89
imp 8668 89
imp 232 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
* 216 1813
* 8684 112
= 2040 8685
* 8684 17
= 2044 8687
imp 8688 89
imp 8686 8689
imp 8690 89
imp 8683 8691
imp 8659 8692
imp 8635 8693
imp 8611 8694
all 8695
all 8696
all 8697
all 8698
all 8699
all 8700
= 5222 1805
+ 4686 1814
s 8703
+ 8704 1
= 8705 297
imp 8706 89
all 8707
imp 8708 89
+ 302 8703
= 262 8710
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
imp 8709 8715
imp 8716 89
imp 8717 4719
imp 8718 89
imp 287 8719
imp 271 8720
imp 1810 8721
all 8722
all 8723
all 8724
imp 8725 1891
imp 8726 89
imp 8727 89
imp 248 8728
imp 8729 89
imp 8730 89
imp 232 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
imp 1916 8721
all 8746
all 8747
all 8748
imp 8749 1955
imp 8750 89
imp 8751 89
imp 248 8752
imp 8753 89
imp 8754 89
imp 232 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
all 8767
imp 8768 89
imp 1980 8721
all 8770
all 8771
all 8772
imp 8773 2019
imp 8774 89
imp 8775 89
imp 248 8776
imp 8777 89
imp 8778 89
imp 232 8779
imp 8780 89
imp 8781 89
all 8782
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
* 216 1811
* 8794 112
= 2040 8795
* 8794 17
= 2044 8797
imp 8798 89
imp 8796 8799
imp 8800 89
imp 8793 8801
imp 8769 8802
imp 8745 8803
imp 8702 8804
all 8805
all 8806
all 8807
all 8808
all 8809
all 8810
all 8811
spec 2061 290 2307
spec 8812 262 8813
spec 8701 255 8814
spec 8609 5 8815
spec 8411 1 8816
spec 8226 112 8817
spec 8057 17 8818
spec 7890 278 8819
spec 7741 127 8820
mp 1806 8821 2307
mp 6931 8822 2307
mp 1975 8823 2307
mp 7586 8824 2307
mp 7536 2307 2307
intro 8826
intro 8827
mp 7538 8825 8828
intro 8829
dne 8830
refl 128
law 8832
subst 7534 128 2045 8831 8833
= 2092 7733
imp 8835 89
all 8836
imp 8837 89
= 2092 5
imp 8839 89
all 8840
imp 8841 89
imp 8842 5770
spec 2076 216 2307
spec 8843 2045 8844
* 290 17
* 216 8846
= 8847 2045
spec 8836 8846 2307
* 288 112
* 216 8850
= 8851 1
+ 6314 6314
= 1 7733
= 7733 1
+ 290 290
* 8856 17
+ 288 288
* 8858 112
= 8859 1
+ 8846 8846
+ 8850 8850
= 8862 1
+ 6314 8846
+ 6393 8850
+ 6393 1
= 8865 8866
= 2577 6761
spec 66 290 2307
spec 8868 17 8869
refl 8864
law 8871
subst 8867 8846 6314 8870 8872
+ 1 8850
= 8862 8874
refl 8861
law 8876
subst 8875 8846 6314 8870 8877
subst 8863 8864 8853 8873 8878
* 8858 1
+ 2577 2577
= 8880 8881
+ 884 5
* 8883 1
+ 3105 59
= 8884 8885
all 8886
spec 80 290 2307
spec 8887 290 8888
spec 8882 17 8889
subst 8860 8861 8853 8879 8890
* 1 112
= 7733 8892
= 7730 1
+ 51 51
* 8895 290
* 8895 288
= 8897 1
* 51 290
+ 8899 8899
* 51 288
+ 8901 8901
= 8902 1
+ 290 8899
+ 288 8901
+ 288 1
= 8905 8906
spec 56 290 2307
refl 8904
law 8909
subst 8907 8899 290 8908 8910
+ 1 8901
= 8902 8912
refl 8900
law 8914
subst 8913 8899 290 8908 8915
subst 8903 8904 8856 8911 8916
* 8895 1
+ 55 55
= 8918 8919
+ 51 5
* 8921 1
+ 55 59
= 8922 8923
all 8924
spec 80 51 2307
spec 8925 51 8926
spec 8920 290 8927
subst 8898 8900 8856 8917 8928
= 7730 6761
= 1 8895
= 8895 1
s 5983
= 8933 193
refl 8933
law 8935
subst 8934 5983 51 5985 8936
addS 51 0
law 8938
subst 8932 8933 216 8937 8939
refl 8895
law 8941
subst 8931 8895 216 8940 8942
refl 2041
law 8944
subst 8930 216 8895 8943 8945
subst 8894 8896 8856 8929 8946
refl 2045
law 8948
subst 8893 2041 8856 8947 8949
subst 8855 8857 8853 8891 8950
subst 8854 2045 8853 8951 8949
* 8895 6314
* 8895 6393
= 8954 1
* 51 6314
+ 8956 8956
* 51 6393
+ 8958 8958
= 8959 1
+ 6314 8956
+ 6393 8958
= 8962 8866
spec 56 6314 2307
refl 8961
law 8965
subst 8963 8956 6314 8964 8966
+ 1 8958
= 8959 8968
refl 8957
law 8970
subst 8969 8956 6314 8964 8971
subst 8960 8961 8853 8967 8972
spec 8920 6314 8927
subst 8955 8957 8853 8973 8974
* 8895 8846
* 8895 8850
= 8977 8918
refl 8976
law 8979
subst 8978 8846 6314 8870 8980
* 1 8850
= 8851 8982
refl 8847
law 8984
subst 8983 216 8895 8943 8985
subst 8852 8976 8953 8981 8986
subst 8852 8953 8853 8975 8987
subst 8852 8853 2045 8952 8988
mp 8848 8849 8989
intro 8990
mp 8838 8845 8991
subst 5770 2045 128 8834 8992
mp 7467 7533 8993
+ 1005 262
= 2092 8995
imp 8996 89
all 8997
imp 8998 89
imp 8842 7481
spec 2087 216 2307
spec 9000 7491 9001
* 216 933
= 9003 7491
spec 8997 933 2307
* 216 935
= 9006 1
+ 255 255
+ 51 9008
+ 51 9009
= 1 8995
= 8995 1
+ 51 255
+ 51 9013
+ 9014 255
+ 51 262
+ 51 9016
+ 9017 262
= 9018 1
+ 9013 255
+ 51 9020
+ 9016 262
+ 51 9022
= 9023 233
+ 9016 1
+ 262 1
+ 51 9026
= 9025 9027
+ 8921 1
+ 51 8
= 9029 9030
all 9031
spec 23 51 2307
spec 9032 255 9033
spec 9028 255 9034
refl 9021
law 9036
subst 9024 9020 9009 9035 9037
+ 9017 1
+ 51 9025
= 9039 9040
spec 9032 9013 9033
spec 9041 255 9042
subst 9019 9021 9010 9038 9043
+ 1 262
= 8995 9045
= 1005 1
+ 9013 51
+ 9016 51
= 9049 1
+ 255 51
+ 51 9051
+ 51 1805
= 9053 233
= 9026 9045
spec 15 255 2307
spec 9055 51 9056
refl 9052
law 9058
subst 9054 9051 9013 9057 9059
spec 9028 51 9034
subst 9050 9052 9014 9060 9061
s 9013
= 1 9049
+ 9013 0
s 9065
+ 9016 0
s 9067
= 9068 193
add0 9013
law 9070
refl 9066
law 9072
subst 9069 9065 9013 9071 9073
addS 9013 0
law 9075
subst 9050 9066 9063 9074 9076
refl 9048
law 9078
subst 9064 9048 9063 9077 9079
= 1005 193
= 935 1
= 1 1805
= 1805 1
+ 255 0
s 9085
+ 262 0
s 9087
= 9088 193
add0 255
law 9090
refl 9086
law 9092
subst 9089 9085 255 9091 9093
addS 255 0
law 9095
subst 9084 9086 933 9094 9096
refl 9051
law 9098
subst 9083 9051 933 9097 9099
subst 9082 9051 9013 9057 9100
refl 6903
law 9102
subst 9081 933 9013 9101 9103
subst 9047 9063 9048 9080 9104
subst 9047 9048 9014 9062 9105
refl 7491
law 9107
subst 9046 6903 9014 9106 9108
subst 9012 9015 9010 9044 9109
subst 9011 7491 9010 9110 9108
* 8895 9013
* 8895 9016
= 9113 1
+ 9013 9013
+ 9016 9016
= 9116 1
+ 255 9013
+ 51 9118
+ 262 9016
+ 51 9120
= 9121 233
+ 262 233
= 9123 9027
+ 290 8
+ 290 1
+ 5 9126
= 9125 9127
all 9128
spec 34 255 2307
spec 9129 51 9130
spec 9124 255 9131
refl 9119
law 9133
subst 9122 9118 9009 9132 9134
spec 9028 9013 9034
subst 9117 9119 9010 9135 9136
* 51 9013
+ 9138 9138
* 51 9016
+ 9140 9140
= 9141 1
+ 9013 9138
+ 9016 9140
= 9144 9025
= 9140 1
* 51 51
+ 9147 6191
* 51 262
+ 9147 9149
= 9150 1
+ 51 6191
+ 51 9149
= 9153 233
spec 56 255 2307
refl 9152
law 9156
subst 9154 6191 255 9155 9157
+ 1 9149
= 9150 9159
spec 56 51 2307
refl 9148
law 9162
subst 9160 9147 51 9161 9163
subst 9151 9152 9013 9158 9164
* 51 233
+ 9147 55
= 9166 9167
* 51 8
+ 234 55
= 9169 9170
all 9171
spec 74 51 2307
spec 9172 51 9173
spec 9168 255 9174
subst 9146 9148 9013 9165 9175
refl 9143
law 9177
subst 9145 9138 9013 9176 9178
+ 1 9140
= 9141 9180
refl 9139
law 9182
subst 9181 9138 9013 9176 9183
subst 9142 9143 9115 9179 9184
spec 8920 9013 8927
subst 9114 9139 9115 9185 9186
subst 9114 9115 9010 9137 9187
* 8895 933
* 8895 935
= 9190 8918
refl 9189
law 9192
subst 9191 933 9013 9101 9193
* 1 935
= 9006 9195
refl 9003
law 9197
subst 9196 216 8895 8943 9198
subst 9007 9189 9112 9194 9199
subst 9007 9112 9010 9188 9200
subst 9007 9010 7491 9111 9201
mp 9004 9005 9202
intro 9203
mp 8999 9002 9204
mp 7460 8994 9205
mp 7252 7452 9206
intro 9207
mp 6700 2307 2307
intro 9209
intro 9210
mp 6702 2307 9211
intro 9212
dne 9213
mp 6700 9208 9214
intro 9215
mp 6697 2307 2307
intro 9217
intro 9218
mp 6702 2307 9219
intro 9220
dne 9221
mp 6697 9216 9222
intro 9223
mp 6703 2307 2307
intro 9225
intro 9226
mp 6932 2307 9227
intro 9228
dne 9229
mp 6703 9224 9230
intro 9231
mp 6931 2307 2307
intro 9233
intro 9234
mp 6932 2307 9235
intro 9236
dne 9237
mp 6931 9232 9238
intro 9239
mp 6933 9240 2307
mp 7241 2307 9241
intro 9242
gen 9243
mp 6935 2307 9244
intro 9245
dne 9246
mp 7232 2307 9247
intro 9248
gen 9249
mp 6938 7223 9250
intro 9251
dne 9252
intro 9253
mp 1345 2307 2307
intro 9255
intro 9256
mp 1347 2307 9257
intro 9258
dne 9259
mp 1345 9254 9260
intro 9261
mp 1342 2307 2307
intro 9263
intro 9264
mp 1347 2307 9265
intro 9266
dne 9267
mp 1342 9262 9268
intro 9269
mp 1348 2307 2307
intro 9271
intro 9272
mp 6483 2307 9273
intro 9274
dne 9275
mp 1348 9270 9276
intro 9277
mp 1756 2307 2307
intro 9279
intro 9280
mp 6483 2307 9281
intro 9282
dne 9283
mp 1756 9278 9284
intro 9285
mp 6484 9286 2307
mp 6911 2307 9287
intro 9288
gen 9289
mp 6486 2307 9290
intro 9291
dne 9292
mp 6901 2307 9293
intro 9294
gen 9295
mp 6489 6892 9296
intro 9297
dne 9298
intro 9299
gen 9300
gen 9301
mp 5757 6482 9302
intro 9303
intro 9304
gen 9305
mp 5762 6475 9306
intro 9307
gen 9308
gen 9309
mp 2121 5682 9310
intro 9311
= 1607 1366
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
imp 1382 9319
all 9320
spec 1795 5 2307
spec 9321 1 9322
spec 1793 0 9323
= 386 5
imp 9325 89
all 9326
imp 9327 89
+ 0 1515
= 1784 9329
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 9328 9336
spec 2076 5 2307
spec 9337 1 9338
mp 2066 9339 2307
mp 2074 9324 9340
intro 9341
gen 9342
gen 9343
mp 2088 9312 9344
intro 9345
= 1776 9329
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
all 9351
imp 9352 89
+ 17 6078
= 9354 2067
imp 9355 89
all 9356
imp 9357 89
spec 9351 0 2307
+ 5 5992
+ 0 70
= 9360 9361
spec 9356 1 2307
= 9354 1
= 148 1
* 1 17
= 1 2078
= 2078 1
+ 0 9366
spec 3 9366 2307
= 2078 2
= 386 8892
spec 66 17 2307
spec 9372 1 9373
refl 9361
law 9375
subst 9371 70 9366 9374 9376
subst 9368 9369 9366 9370 9377
subst 9367 9361 9366 9378 9376
subst 9365 9366 9361 9379 9374
= 1 148
refl 70
law 9382
subst 9381 70 5 2307 9383
subst 1680 70 9361 9380 9384
+ 5 0
add0 5
law 9387
= 9354 25
mul0 17
law 9390
refl 9360
law 9392
subst 9389 5992 0 9391 9393
subst 9364 9386 5 9388 9394
subst 9364 5 9361 9385 9395
mp 9362 9363 9396
intro 9397
mp 9358 9359 9398
intro 9399
mp 9353 2307 9400
intro 9401
gen 9402
mp 2065 2307 9403
intro 9404
dne 9405
intro 9406
gen 9407
gen 9408
mp 2077 9346 9409
intro 9410
+ 1 255
= 9412 7731
= 1642 7677
imp 9414 89
all 9415
imp 9416 89
+ 7682 262
= 127 9418
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
imp 9417 9423
imp 9424 89
imp 9425 7706
imp 9426 89
imp 9427 89
imp 7674 9428
imp 9429 89
imp 9430 89
imp 248 9431
imp 9432 89
imp 9433 89
imp 232 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
* 127 288
+ 9449 4395
= 17 9450
+ 127 6393
= 1 9452
imp 9453 89
imp 9451 9454
imp 9455 89
imp 9448 9456
imp 7665 9457
* 278 884
* 288 127
+ 9459 9460
= 5 9461
* 127 884
+ 278 9463
= 1 9464
imp 9465 89
imp 9462 9466
imp 9467 89
imp 7876 9468
imp 7812 9469
all 9470
* 255 891
* 884 17
+ 9472 9473
= 5 9474
+ 255 1079
= 1 9476
imp 9477 89
imp 9475 9478
imp 9479 89
imp 8041 9480
imp 7977 9481
all 9482
all 9483
* 112 889
* 891 17
+ 9485 9486
= 5 9487
+ 112 890
= 1 9489
imp 9490 89
imp 9488 9491
imp 9492 89
imp 8211 9493
imp 8147 9494
all 9495
all 9496
all 9497
imp 1239 3400
all 9499
all 9500
all 9501
imp 9502 1658
imp 9503 89
imp 9504 89
imp 248 9505
imp 9506 89
imp 9507 89
imp 232 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
imp 1697 3400
all 9523
all 9524
all 9525
imp 9526 1736
imp 9527 89
imp 9528 89
imp 248 9529
imp 9530 89
imp 9531 89
imp 232 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
= 5 4158
= 1 5320
imp 9548 89
imp 9547 9549
imp 9550 89
imp 9546 9551
imp 9522 9552
all 9553
all 9554
all 9555
all 9556
+ 3504 1243
s 9558
+ 9559 1
= 9560 297
imp 9561 89
all 9562
imp 9563 89
+ 302 9558
= 262 9565
imp 9566 89
all 9567
imp 9568 89
imp 9569 89
imp 9564 9570
imp 9571 89
imp 9572 3537
imp 9573 89
imp 287 9574
imp 271 9575
imp 1239 9576
all 9577
all 9578
all 9579
imp 9580 1658
imp 9581 89
imp 9582 89
imp 248 9583
imp 9584 89
imp 9585 89
imp 232 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
all 9598
imp 9599 89
imp 1697 9576
all 9601
all 9602
all 9603
imp 9604 1736
imp 9605 89
imp 9606 89
imp 248 9607
imp 9608 89
imp 9609 89
imp 232 9610
imp 9611 89
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
+ 5310 1758
= 5 9625
+ 112 1241
= 1 9627
imp 9628 89
imp 9626 9629
imp 9630 89
imp 9624 9631
imp 9600 9632
all 9633
all 9634
all 9635
all 9636
all 9637
spec 1774 290 2307
spec 9638 262 9639
spec 9557 933 9640
spec 9498 112 9641
spec 9484 17 9642
spec 9471 5 9643
spec 9458 1 9644
mp 1975 9645 2307
mp 2039 9646 2307
mp 6313 2307 2307
intro 9648
intro 9649
mp 6318 9647 9650
intro 9651
dne 9652
subst 2810 5 6312 9653 2934
+ 6761 4395
+ 9655 255
* 7730 1
= 9656 9657
* 278 290
* 262 127
+ 9659 9660
= 1 127
= 112 9661
* 127 290
+ 278 9664
= 17 9665
imp 9666 89
imp 9663 9667
= 4728 3234
imp 9669 89
all 9670
imp 9671 89
+ 3239 891
= 127 9673
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
imp 9672 9678
imp 9679 89
= 1855 3249
imp 9681 89
all 9682
imp 9683 89
+ 3254 884
= 17 9685
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 9684 9690
imp 9691 89
imp 9692 89
imp 9680 9693
imp 9694 89
imp 9695 89
imp 6977 9696
imp 9697 89
imp 9698 89
imp 248 9699
imp 9700 89
imp 9701 89
imp 232 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
all 9708
imp 9709 89
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
imp 7629 3857
imp 9717 89
imp 9718 89
imp 248 9719
imp 9720 89
imp 9721 89
imp 232 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
= 127 1002
= 1 1022
imp 9738 89
imp 9737 9739
imp 9740 89
imp 9736 9741
imp 9716 9742
+ 1693 1
= 9744 3406
imp 9745 89
all 9746
imp 9747 89
+ 3411 889
= 127 9749
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
imp 9748 9754
imp 9755 89
= 4728 3421
imp 9757 89
all 9758
imp 9759 89
+ 3426 891
= 17 9761
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
imp 9760 9766
imp 9767 89
imp 9768 89
imp 9756 9769
imp 9770 89
imp 9771 89
imp 7014 9772
imp 9773 89
imp 9774 89
imp 248 9775
imp 9776 89
imp 9777 89
imp 232 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
all 9790
imp 9791 89
* 262 884
* 288 255
+ 9793 9794
= 5 9795
* 255 884
+ 262 9797
= 1 9798
imp 9799 89
imp 9796 9800
imp 9801 89
imp 7429 9802
imp 9792 9803
all 9804
+ 3122 1
= 9806 3887
imp 9807 89
all 9808
imp 9809 89
+ 3892 1242
= 127 9811
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
imp 9810 9816
imp 9817 89
= 1642 3902
imp 9819 89
all 9820
imp 9821 89
+ 3907 262
= 17 9823
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
imp 9822 9828
imp 9829 89
imp 9830 89
imp 9818 9831
imp 9832 89
imp 9833 89
imp 7895 9834
imp 9835 89
imp 9836 89
imp 248 9837
imp 9838 89
imp 9839 89
imp 232 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
= 934 7925
imp 9855 89
all 9856
imp 9857 89
+ 7930 255
= 127 9859
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
imp 9858 9864
imp 9865 89
= 951 7940
imp 9867 89
all 9868
imp 9869 89
+ 7945 278
= 17 9871
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 9870 9876
imp 9877 89
imp 9878 89
imp 9866 9879
imp 9880 89
imp 9881 89
imp 7923 9882
imp 9883 89
imp 9884 89
imp 248 9885
imp 9886 89
imp 9887 89
imp 232 9888
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
* 290 891
+ 9903 9473
= 5 9904
+ 290 1079
= 1 9906
imp 9907 89
imp 9905 9908
imp 9909 89
imp 9902 9910
imp 9854 9911
all 9912
all 9913
= 1629 4022
imp 9915 89
all 9916
imp 9917 89
+ 4027 290
= 127 9919
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
imp 9918 9924
imp 9925 89
= 1642 4037
imp 9927 89
all 9928
imp 9929 89
+ 4042 262
= 17 9931
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
imp 9930 9936
imp 9937 89
imp 9938 89
imp 9926 9939
imp 9940 89
imp 9941 89
imp 8064 9942
imp 9943 89
imp 9944 89
imp 248 9945
imp 9946 89
imp 9947 89
imp 232 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
= 934 8095
imp 9963 89
all 9964
imp 9965 89
+ 8100 255
= 127 9967
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
imp 9966 9972
imp 9973 89
= 951 8110
imp 9975 89
all 9976
imp 9977 89
+ 8115 278
= 17 9979
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 9978 9984
imp 9985 89
imp 9986 89
imp 9974 9987
imp 9988 89
imp 9989 89
imp 8093 9990
imp 9991 89
imp 9992 89
imp 248 9993
imp 9994 89
imp 9995 89
imp 232 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
imp 10010 9493
imp 9962 10011
all 10012
all 10013
all 10014
spec 9557 255 9640
spec 10015 278 10016
spec 9914 127 10017
spec 9805 112 10018
spec 9743 17 10019
mp 1911 10020 2307
mp 1975 10021 2307
mp 9663 2307 2307
intro 10023
intro 10024
mp 9668 10022 10025
intro 10026
dne 10027
refl 112
law 10029
subst 9662 112 9661 10028 10030
* 1002 288
+ 10032 2547
+ 10033 255
* 7730 1002
= 10034 10035
= 1 112
mp 9666 2307 2307
intro 10038
intro 10039
mp 9668 10022 10040
intro 10041
dne 10042
refl 17
law 10044
subst 10037 17 9665 10043 10045
* 290 1022
+ 10032 10047
+ 10048 255
= 10049 1
* 278 1804
* 9660 290
+ 10051 10052
+ 10053 10052
* 262 278
+ 10055 278
+ 10054 10056
* 2041 9661
* 255 7587
* 1001 288
+ 10059 10060
+ 10061 10060
* 290 255
+ 10063 255
+ 10062 10064
= 10065 1
* 216 278
* 10067 1804
* 2041 262
* 10069 127
+ 10068 10070
* 216 255
* 10072 7587
* 7730 290
* 10074 278
+ 10073 10075
= 10076 1
* 262 290
* 127 10078
+ 10051 10051
+ 10079 10080
+ 10079 10081
= 1 10035
= 10035 1
* 127 262
+ 10085 9659
* 8856 10086
+ 9659 1000
* 8858 10088
= 10089 1
+ 10079 10051
+ 10091 10091
* 290 288
* 278 10093
+ 10094 10059
+ 10095 10095
= 10096 1
+ 10051 10091
+ 10079 10098
+ 10059 10095
+ 10094 10100
+ 10094 1
= 10101 10102
+ 10059 10102
+ 10059 1
+ 10094 10105
= 10104 10106
* 262 7742
+ 10108 8
+ 10108 1
+ 5 10110
= 10109 10111
all 10112
spec 34 10051 2307
spec 10113 10079 10114
spec 10107 10051 10115
refl 10099
law 10117
subst 10103 10098 10081 10116 10118
+ 10095 1
= 10120 10106
* 288 884
* 255 10122
+ 10123 5
+ 10124 1
+ 10123 8
= 10125 10126
all 10127
spec 23 10079 2307
spec 10128 10051 10129
spec 10121 10091 10130
subst 10097 10099 10082 10119 10131
* 290 10086
+ 10133 10133
* 288 10088
+ 10135 10135
= 10136 1
+ 10091 10133
+ 10095 10135
= 10139 10120
= 10135 1
* 290 10085
* 290 9659
+ 10142 10143
* 288 9659
* 288 1000
+ 10145 10146
= 10147 1
+ 10079 10143
+ 10094 10146
= 10150 10102
= 10146 1
* 9659 290
* 1000 1
* 255 2577
= 10154 10155
* 2263 1
* 262 59
= 10157 10158
all 10159
spec 86 278 2307
spec 10160 290 10161
spec 10156 290 10162
* 1001 290
* 9794 288
= 10165 6761
spec 8868 278 8869
refl 10164
law 10168
subst 10166 1001 9659 10167 10169
= 1 10165
* 9794 1
* 288 1429
= 10172 10173
* 1080 1
* 884 59
= 10175 10176
all 10177
spec 86 290 2307
spec 10178 278 10179
spec 10174 290 10180
subst 10171 10164 10143 10181 10169
subst 10152 10164 10153 10170 10182
subst 10152 10153 10051 10163 10183
refl 10149
law 10185
subst 10151 10143 10051 10184 10186
+ 1 10146
= 10147 10188
= 10145 1
* 290 262
* 127 10191
* 288 290
* 278 10193
= 10194 1340
spec 8868 262 8869
refl 10192
law 10197
subst 10195 10191 10078 10196 10198
* 9664 262
* 1021 1
* 278 2577
= 10201 10202
* 1427 1
* 255 59
= 10204 10205
all 10206
spec 86 127 2307
spec 10207 290 10208
spec 10203 262 10209
* 290 127
* 10211 262
* 288 278
* 10213 290
= 10214 6698
spec 8868 127 8869
refl 10212
law 10217
subst 10215 10211 9664 10216 10218
= 1 10214
* 10213 1
* 288 1340
= 10221 10222
spec 10178 127 10179
spec 10223 262 10224
subst 10220 10212 10142 10225 10218
subst 10190 10212 10200 10219 10226
subst 10190 10200 10192 10210 10227
subst 10190 10192 10079 10199 10228
refl 10144
law 10230
subst 10189 10142 10079 10229 10231
subst 10148 10149 10091 10187 10232
+ 9659 1
* 288 10234
+ 10145 2577
= 10235 10236
* 884 8
+ 1080 3105
= 10238 10239
all 10240
spec 74 290 2307
spec 10241 10085 10242
spec 10237 9659 10243
subst 10141 10144 10091 10233 10244
refl 10138
law 10246
subst 10140 10133 10091 10245 10247
+ 1 10135
= 10136 10249
refl 10134
law 10251
subst 10250 10133 10091 10245 10252
subst 10137 10138 10092 10248 10253
spec 8882 10086 8889
subst 10090 10134 10092 10254 10255
subst 10090 10092 10082 10132 10256
* 8856 9661
* 8858 1002
= 10259 8880
= 1002 1
+ 9659 10085
+ 1000 1
+ 1 1000
= 10263 10264
spec 15 9659 2307
spec 10265 10085 10266
= 1002 10263
= 2547 6698
spec 66 262 2307
spec 10269 127 10270
refl 9661
law 10272
subst 10268 9660 10085 10271 10273
subst 10261 10262 10086 10267 10274
refl 10258
law 10276
subst 10260 9661 10086 10275 10277
* 1 1002
= 10035 10279
refl 10058
law 10281
subst 10280 2041 8856 8947 10282
subst 10084 10258 10087 10278 10283
subst 10084 10087 10082 10257 10284
subst 10083 10058 10082 10285 10282
+ 10079 10079
+ 10080 10287
+ 10059 10059
+ 10094 10094
+ 10289 10290
= 10291 1
+ 10079 10091
+ 10051 10293
+ 10094 10095
+ 10059 10295
= 10296 1
spec 10107 10091 10115
subst 10297 10099 10082 10119 10298
+ 10051 10287
+ 10051 10300
+ 10059 10290
+ 10059 10302
= 10303 10105
= 10302 1
+ 10051 10079
+ 10079 10306
+ 10059 10094
+ 10094 10308
= 10309 10102
+ 1 10059
= 10105 10311
spec 15 10051 2307
spec 10312 10079 10313
refl 10307
law 10315
subst 10310 10306 10091 10314 10316
spec 10107 10079 10115
subst 10305 10307 10293 10317 10318
refl 10301
law 10320
subst 10304 10300 10293 10319 10321
+ 10289 1
+ 10059 10105
= 10323 10324
+ 10108 5
+ 10326 1
= 10327 10109
all 10328
spec 23 10051 2307
spec 10329 10051 10330
spec 10325 10287 10331
subst 10292 10301 10294 10322 10332
subst 10292 10294 10082 10299 10333
+ 10080 10070
+ 10289 10075
= 10336 10323
= 10075 1
+ 10078 10078
* 10339 127
+ 10093 10093
* 10341 278
= 10342 1
* 10078 127
+ 10344 10344
* 10093 278
+ 10346 10346
= 10347 1
+ 10079 10344
+ 10094 10346
= 10350 10102
= 10346 1
* 262 9664
* 290 1021
= 10354 1
* 10085 290
* 9659 1
* 278 2547
= 10357 10358
spec 10207 262 10208
spec 10359 290 10360
= 10060 6761
refl 10052
law 10363
subst 10362 9660 10085 10271 10364
= 1 10060
* 1001 1
* 290 1340
= 10367 10368
* 2575 1
* 288 59
= 10370 10371
all 10372
spec 86 262 2307
spec 10373 127 10374
spec 10369 290 10375
subst 10366 10052 10353 10376 10364
subst 10355 10052 10356 10365 10377
subst 10355 10356 10079 10361 10378
* 262 10211
* 290 10213
= 10381 2547
refl 10380
law 10383
subst 10382 10211 9664 10216 10384
* 10093 1
* 290 2577
= 10386 10387
spec 10373 290 10374
spec 10388 127 10389
subst 10352 10380 10353 10385 10390
subst 10352 10353 10079 10379 10391
refl 10349
law 10393
subst 10351 10344 10079 10392 10394
+ 1 10346
= 10347 10396
refl 10345
law 10398
subst 10397 10344 10079 10392 10399
subst 10348 10349 10287 10395 10400
* 10341 1
+ 10386 10386
= 10402 10403
+ 10122 5
* 10405 1
* 10122 1
+ 10407 59
= 10406 10408
all 10409
spec 80 10078 2307
spec 10410 10078 10411
spec 10404 127 10412
subst 10343 10345 10287 10401 10413
* 1 278
= 10075 10415
= 10074 1
* 8856 262
* 8858 290
= 10419 1
+ 10191 10191
+ 10193 10193
= 10422 1
+ 10078 10191
+ 10093 10193
+ 10093 1
= 10425 10426
refl 10424
law 10428
subst 10427 10191 10078 10196 10429
+ 1 10193
= 10422 10431
refl 10421
law 10433
subst 10432 10191 10078 10196 10434
subst 10423 10424 10339 10430 10435
spec 8882 262 8889
subst 10420 10421 10339 10436 10437
= 10074 6698
refl 10069
law 10440
subst 10439 2041 8856 8947 10441
subst 10417 10418 10339 10438 10442
refl 10070
law 10444
subst 10416 10069 10339 10443 10445
subst 10338 10340 10287 10414 10446
refl 10335
law 10448
subst 10337 10070 10287 10447 10449
+ 1 10075
= 10076 10451
= 10073 1
+ 278 278
* 10454 1804
* 9008 1
+ 1429 1429
= 10456 10457
+ 262 5
* 10459 1
+ 2265 59
= 10460 10461
all 10462
spec 80 278 2307
spec 10463 278 10464
spec 10458 1804 10465
* 1 7587
= 10073 10467
= 10072 1
* 8895 278
* 8895 255
= 10471 1
+ 6131 6131
+ 6191 6191
= 10474 1
+ 278 6131
+ 255 6191
+ 255 1
= 10477 10478
spec 56 278 2307
refl 10476
law 10481
subst 10479 6131 278 10480 10482
+ 1 6191
= 10474 10484
refl 10473
law 10486
subst 10485 6131 278 10480 10487
subst 10475 10476 10454 10483 10488
spec 8920 278 8927
subst 10472 10473 10454 10489 10490
= 10072 1343
refl 10067
law 10493
subst 10492 216 8895 8943 10494
subst 10469 10470 10454 10491 10495
refl 10068
law 10497
subst 10468 10067 10454 10496 10498
subst 10453 10455 10080 10466 10499
refl 10071
law 10501
subst 10452 10068 10080 10500 10502
subst 10077 10335 10288 10450 10503
subst 10077 10288 10082 10334 10504
subst 10077 10082 10058 10286 10505
+ 1429 10060
+ 10507 10060
+ 10508 10064
* 10072 1
+ 10510 10075
= 10509 10511
= 1 7587
refl 1804
law 10514
subst 10513 1804 1805 2307 10515
* 255 7588
+ 10517 10060
+ 10518 10060
+ 10519 10064
= 10520 1
* 278 262
+ 10522 10522
+ 278 10523
+ 278 10524
+ 10079 10525
+ 10079 10526
* 10067 1805
+ 10528 10070
* 10072 7588
+ 10530 10075
= 1 10531
= 10531 1
+ 10525 10287
* 255 290
+ 10535 10535
+ 255 10536
+ 255 10537
+ 10538 10290
= 10539 1
+ 10079 10524
+ 10079 10541
+ 278 10542
+ 10094 10537
+ 10094 10544
+ 255 10545
= 10546 1
+ 278 10541
+ 10079 10548
+ 255 10544
+ 10094 10550
= 10551 10102
+ 255 10102
+ 10094 10478
= 10553 10554
+ 262 8
+ 5 9026
= 10556 10557
all 10558
spec 34 278 2307
spec 10559 10079 10560
spec 10555 10524 10561
refl 10549
law 10563
subst 10552 10548 10526 10562 10564
spec 10555 10541 10561
subst 10547 10549 10527 10565 10566
+ 10524 10287
+ 278 10568
+ 10537 10290
+ 255 10570
= 10571 10478
= 10570 1
+ 10079 10523
+ 10079 10574
+ 278 10575
+ 10094 10536
+ 10094 10577
+ 255 10578
= 10579 1
+ 278 10574
+ 10079 10581
+ 255 10577
+ 10094 10583
= 10584 10102
spec 10555 10523 10561
refl 10582
law 10587
subst 10585 10581 10541 10586 10588
spec 10555 10574 10561
subst 10580 10582 10542 10589 10590
+ 10523 10287
+ 278 10592
+ 10536 10290
+ 255 10594
= 10595 10478
= 10594 1
+ 10079 10522
+ 10079 10598
+ 10522 10599
+ 10094 10535
+ 10094 10601
+ 10535 10602
= 10603 1
+ 10522 10598
+ 10079 10605
+ 10535 10601
+ 10094 10607
= 10608 10102
+ 10535 10102
+ 10535 1
+ 10094 10611
= 10610 10612
* 262 288
+ 10614 8
+ 10614 1
+ 5 10616
= 10615 10617
all 10618
spec 34 10522 2307
spec 10619 10079 10620
spec 10613 10522 10621
refl 10606
law 10623
subst 10609 10605 10574 10622 10624
spec 10613 10598 10621
subst 10604 10606 10575 10625 10626
+ 10522 10287
+ 10522 10628
+ 10535 10290
+ 10535 10630
= 10631 10611
= 10630 1
+ 10522 10079
+ 10079 10634
+ 10535 10094
+ 10094 10636
= 10637 10102
+ 1 10535
= 10611 10639
spec 15 10522 2307
spec 10640 10079 10641
refl 10635
law 10643
subst 10638 10634 10598 10642 10644
spec 10613 10079 10621
subst 10633 10635 10599 10645 10646
refl 10629
law 10648
subst 10632 10628 10599 10647 10649
+ 10536 1
+ 10535 10611
= 10651 10652
+ 10614 5
+ 10654 1
= 10655 10615
all 10656
spec 23 10522 2307
spec 10657 10522 10658
spec 10653 10287 10659
subst 10597 10629 10600 10650 10660
subst 10597 10600 10575 10627 10661
refl 10593
law 10663
subst 10596 10592 10575 10662 10664
+ 10537 1
+ 255 10651
= 10666 10667
+ 10459 1
= 10669 10556
all 10670
spec 23 278 2307
spec 10671 10523 10672
spec 10668 10287 10673
subst 10573 10593 10576 10665 10674
subst 10573 10576 10542 10591 10675
refl 10569
law 10677
subst 10572 10568 10542 10676 10678
+ 10538 1
+ 255 10666
= 10680 10681
spec 10671 10524 10672
spec 10682 10287 10683
subst 10540 10569 10543 10679 10684
subst 10540 10543 10527 10567 10685
+ 10525 10070
+ 10538 10075
= 10688 10680
refl 10687
law 10690
subst 10689 10070 10287 10447 10691
= 10531 10451
= 10530 1
* 10454 9016
+ 51 290
* 9008 10696
= 10697 1
+ 278 10522
+ 10699 10699
+ 255 10535
+ 10701 10701
= 10702 1
+ 10522 10699
+ 278 10704
+ 10535 10701
+ 255 10706
= 10707 10478
+ 10535 10478
+ 255 10611
= 10709 10710
spec 10619 278 10620
spec 10711 10522 10712
refl 10705
law 10714
subst 10708 10704 10524 10713 10715
+ 10701 1
= 10717 10710
spec 10671 10522 10672
spec 10718 10699 10719
subst 10703 10705 10525 10716 10720
* 278 9016
+ 10722 10722
* 255 10696
+ 10724 10724
= 10725 1
+ 10699 10722
+ 10701 10724
= 10728 10717
= 10724 1
* 278 51
+ 10731 10522
* 255 51
+ 10733 10535
= 10734 10639
spec 53 278 2307
refl 10732
law 10737
subst 10735 10731 278 10736 10738
* 255 233
+ 10733 1429
= 10740 10741
* 262 8
+ 2263 2265
= 10743 10744
all 10745
spec 74 278 2307
spec 10746 51 10747
spec 10742 262 10748
subst 10730 10732 10699 10739 10749
refl 10727
law 10751
subst 10729 10722 10699 10750 10752
+ 1 10724
= 10725 10754
refl 10723
law 10756
subst 10755 10722 10699 10750 10757
subst 10726 10727 10700 10753 10758
spec 10458 9016 10465
subst 10698 10723 10700 10759 10760
subst 10698 10700 10525 10721 10761
* 10454 1805
* 9008 7588
= 10764 10456
+ 1 290
= 9126 10766
spec 15 262 2307
spec 10767 51 10768
refl 10763
law 10770
subst 10765 1805 9016 10769 10771
* 1 7588
= 10530 10773
refl 10528
law 10775
subst 10774 10067 10454 10496 10776
subst 10694 10763 10695 10772 10777
subst 10694 10695 10525 10762 10778
refl 10529
law 10780
subst 10693 10528 10525 10779 10781
subst 10533 10687 10534 10692 10782
subst 10533 10534 10527 10686 10783
subst 10532 10529 10527 10784 10781
+ 10079 10699
+ 10079 10786
+ 10787 10699
+ 10094 10701
+ 10094 10789
+ 10790 10701
= 10791 1
+ 10786 10699
+ 10079 10793
+ 10789 10701
+ 10094 10795
= 10796 10102
= 10795 1
+ 10079 10700
+ 10094 10702
= 10800 10102
refl 10799
law 10802
subst 10801 10700 10525 10721 10803
+ 10789 1
+ 10094 10717
= 10805 10806
spec 10128 10699 10129
spec 10807 10699 10808
subst 10798 10799 10526 10804 10809
refl 10794
law 10811
subst 10797 10793 10526 10810 10812
+ 10790 1
+ 10094 10805
= 10814 10815
spec 10128 10786 10129
spec 10816 10699 10817
subst 10792 10794 10527 10813 10818
+ 10787 10056
+ 10790 10064
= 10821 10814
= 10064 1
+ 10522 278
spec 10640 278 10641
= 10064 9412
spec 10269 278 10270
refl 10056
law 10828
subst 10826 10055 10522 10827 10829
subst 10823 10824 10699 10825 10830
refl 10820
law 10832
subst 10822 10056 10699 10831 10833
+ 1 10064
= 10520 10835
* 278 1805
+ 10837 10052
+ 10838 10052
= 10519 1
+ 10786 10079
+ 10789 10094
= 10842 1
+ 10699 10079
+ 10079 10844
+ 10701 10094
+ 10094 10846
= 10847 10102
= 10846 1
+ 278 10598
spec 10555 10522 10561
+ 278 10634
+ 255 10636
= 10853 10478
refl 10852
law 10855
subst 10854 10634 10598 10642 10856
spec 10718 10079 10719
subst 10849 10852 10850 10857 10858
subst 10849 10850 10786 10851 10859
refl 10845
law 10861
subst 10848 10844 10786 10860 10862
spec 10807 10079 10808
subst 10843 10845 10787 10863 10864
+ 10786 10052
+ 10789 10060
= 10867 10805
= 10060 1
subst 10869 10356 10079 10361 10365
refl 10866
law 10871
subst 10868 10052 10079 10870 10872
+ 1 10060
= 10519 10874
= 10518 1
+ 10699 10052
+ 10701 10060
= 10878 10717
refl 10877
law 10880
subst 10879 10052 10079 10870 10881
= 10518 10874
= 10517 1
= 10517 1429
refl 10837
law 10886
subst 10885 1805 9016 10769 10887
subst 10884 10722 10699 10750 10888
refl 10838
law 10890
subst 10883 10837 10699 10889 10891
subst 10876 10877 10844 10882 10892
subst 10876 10844 10786 10860 10893
refl 10839
law 10895
subst 10875 10838 10786 10894 10896
subst 10840 10866 10841 10873 10897
subst 10840 10841 10787 10865 10898
+ 10839 10056
refl 10900
law 10901
subst 10836 10839 10787 10899 10902
subst 10521 10820 10788 10834 10903
subst 10521 10788 10527 10819 10904
subst 10521 10527 10529 10785 10905
subst 10512 1805 1804 10516 10906
subst 10066 10071 10058 10506 10907
+ 10522 10051
+ 278 10909
+ 10079 10910
+ 10079 10911
= 1 10065
+ 10293 10699
+ 10295 10701
= 10915 1
+ 10091 10699
+ 10079 10917
+ 10095 10701
+ 10094 10919
= 10920 10102
= 10919 1
+ 10051 10699
+ 10079 10923
+ 10059 10701
+ 10094 10925
= 10926 10102
= 10925 1
+ 10051 10522
+ 278 10929
+ 10059 10535
+ 255 10931
= 10932 10478
spec 10312 10522 10313
refl 10930
law 10935
subst 10933 10929 10909 10934 10936
+ 10059 10478
+ 255 10105
= 10938 10939
spec 10113 278 10114
spec 10940 10522 10941
subst 10928 10930 10910 10937 10942
refl 10924
law 10944
subst 10927 10923 10910 10943 10945
spec 10121 10699 10130
subst 10922 10924 10911 10946 10947
refl 10918
law 10949
subst 10921 10917 10911 10948 10950
+ 10295 1
+ 10094 10120
= 10952 10953
spec 10128 10091 10129
spec 10954 10699 10955
subst 10916 10918 10912 10951 10956
+ 10293 10056
+ 10295 10064
= 10959 10952
refl 10958
law 10961
subst 10960 10056 10699 10831 10962
= 10065 10835
= 10062 1
+ 10091 10079
+ 10095 10094
= 10967 1
spec 10121 10079 10130
subst 10968 10307 10293 10317 10969
+ 10091 10052
+ 10095 10060
= 10972 10120
refl 10971
law 10974
subst 10973 10052 10079 10870 10975
= 10062 10874
= 10061 1
= 10061 10105
refl 10053
law 10980
subst 10979 10052 10079 10870 10981
subst 10978 10306 10091 10314 10982
refl 10054
law 10984
subst 10977 10053 10091 10983 10985
subst 10965 10971 10966 10976 10986
subst 10965 10966 10293 10970 10987
refl 10057
law 10989
subst 10964 10054 10293 10988 10990
subst 10066 10958 10914 10963 10991
subst 10066 10914 10912 10957 10992
subst 10913 10057 10912 10993 10990
+ 10079 10909
+ 10079 10995
+ 10996 278
+ 10535 10059
+ 10094 10998
+ 10094 10999
+ 11000 255
= 11001 1
+ 10995 278
+ 10079 11003
+ 10999 255
+ 10094 11005
= 11006 10102
= 11005 1
+ 10909 278
+ 10079 11009
+ 10998 255
+ 10094 11011
= 11012 10102
= 11011 1
+ 278 10051
+ 10522 11015
spec 10711 10051 10712
+ 10051 278
+ 10522 11018
+ 10059 255
+ 10535 11020
= 11021 10611
spec 10312 278 10313
refl 11019
law 11024
subst 11022 11018 11015 11023 11025
+ 10998 1
+ 10535 10105
= 11027 11028
spec 10657 10051 10658
spec 11029 278 11030
subst 11014 11019 11016 11026 11031
subst 11014 11016 10910 11017 11032
refl 11010
law 11034
subst 11013 11009 10910 11033 11035
+ 10999 1
+ 10094 11027
= 11037 11038
spec 10128 10909 10129
spec 11039 278 11040
subst 11008 11010 10911 11036 11041
refl 11004
law 11043
subst 11007 11003 10911 11042 11044
+ 11000 1
+ 10094 11037
= 11046 11047
spec 10128 10995 10129
spec 11048 278 11049
subst 11002 11004 10912 11045 11050
= 10049 9412
* 9661 290
* 262 9665
+ 11053 11054
= 10048 1
+ 10091 10598
+ 10095 10601
= 11058 1
+ 10051 10598
+ 10079 11060
+ 10059 10601
+ 10094 11062
= 11063 10102
= 11062 1
+ 10079 10929
+ 10094 10931
= 11067 10102
refl 11066
law 11069
subst 11068 10929 10909 10934 11070
spec 10107 10522 10115
subst 11065 11066 10995 11071 11072
refl 11061
law 11074
subst 11064 11060 10995 11073 11075
spec 10121 10598 10130
subst 11059 11061 10996 11076 11077
+ 10091 11054
+ 10095 10047
= 11080 10120
= 10047 1
+ 9664 278
* 262 11083
+ 1021 255
* 290 11085
= 11086 1
+ 10353 10055
+ 10354 10063
= 11089 1
+ 10079 10055
+ 10094 10063
= 11092 10102
refl 11091
law 11094
subst 11093 10055 10522 10827 11095
+ 1 10063
= 11089 11097
refl 11088
law 11099
subst 11098 10353 10079 10379 11100
subst 11090 11091 10598 11096 11101
+ 1021 1
* 290 11103
+ 10354 2547
= 11104 11105
* 288 8
+ 2575 2577
= 11107 11108
all 11109
spec 74 262 2307
spec 11110 9664 11111
spec 11106 278 11112
subst 11087 11088 10598 11102 11113
= 10047 2547
= 10478 9412
spec 15 278 2307
spec 11116 9664 11117
refl 11054
law 11119
subst 11115 9665 11083 11118 11120
subst 11082 11084 10598 11114 11121
refl 11079
law 11123
subst 11081 11054 10598 11122 11124
+ 1 10047
= 10048 11126
= 10032 1
* 10086 290
* 10088 288
= 11130 1
+ 10356 10153
* 9659 288
* 1000 288
+ 11133 11134
= 11135 1
+ 10079 10153
+ 10094 11134
= 11138 10102
refl 11137
law 11140
subst 11139 10153 10051 10163 11141
+ 1 11134
= 11135 11143
refl 11132
law 11145
subst 11144 10356 10079 10361 11146
subst 11136 11137 10091 11142 11147
* 10088 1
+ 10357 10154
= 11149 11150
+ 1000 5
* 11152 1
+ 10154 59
= 11153 11154
all 11155
spec 80 10085 2307
spec 11156 9659 11157
spec 11151 290 11158
subst 11131 11132 10091 11148 11159
= 10032 6761
refl 11053
law 11162
subst 11161 9661 10086 10275 11163
subst 11128 11129 10091 11160 11164
refl 11055
law 11166
subst 11127 11053 10091 11165 11167
subst 11056 11079 11057 11125 11168
subst 11056 11057 10996 11078 11169
+ 11055 278
refl 11171
law 11172
subst 11052 11055 10996 11170 11173
subst 10050 10997 10912 11051 11174
subst 10050 10912 10057 10994 11175
subst 10050 10057 10058 10908 11176
subst 10036 9665 17 10046 11177
subst 9658 9661 112 10031 11178
subst 9413 6312 5 9654 11179
mp 2043 2307 11180
+ 1 278
= 11182 7733
mp 6316 2307 2307
intro 11184
intro 11185
mp 6318 9647 11186
intro 11187
dne 11188
subst 3011 1 6315 11189 3019
+ 1 6393
+ 11191 278
= 11192 7733
+ 1002 6761
+ 11194 278
= 11195 9657
* 1022 288
+ 1002 11197
+ 11198 278
= 11199 1
* 10067 290
+ 11201 9660
* 127 1804
+ 11203 127
+ 11202 11204
* 2041 9665
* 10072 288
+ 11207 1001
* 278 7587
+ 11209 278
+ 11208 11210
= 11211 1
* 216 127
* 11213 1804
+ 11201 11214
* 10067 7587
+ 11207 11216
= 11217 1
+ 9659 9659
+ 11203 11219
+ 11203 11220
* 7730 1022
= 1 11222
= 11222 1
* 8856 11083
* 8858 11085
= 11226 1
+ 11203 9659
+ 11228 11228
+ 11209 1000
+ 11230 11230
= 11231 1
+ 9659 11228
+ 11203 11233
+ 1000 11230
+ 11209 11235
+ 11209 1
= 11236 11237
+ 1000 11237
+ 11209 10263
= 11239 11240
+ 9793 8
+ 9793 1
+ 5 11243
= 11242 11244
all 11245
spec 34 9659 2307
spec 11246 11203 11247
spec 11241 9659 11248
refl 11234
law 11250
subst 11238 11233 11220 11249 11251
+ 11230 1
= 11253 11240
* 255 7742
+ 11255 5
+ 11256 1
+ 11255 8
= 11257 11258
all 11259
spec 23 11203 2307
spec 11260 9659 11261
spec 11254 11228 11262
subst 11232 11234 11221 11252 11263
* 290 11083
+ 11265 11265
* 288 11085
+ 11267 11267
= 11268 1
+ 11228 11265
+ 11230 11267
= 11271 11253
= 11267 1
* 290 9664
+ 11274 1001
* 288 1021
+ 11276 9794
= 11277 1
+ 11203 1001
+ 11209 9794
= 11280 11237
refl 11279
law 11282
subst 11281 1001 9659 10167 11283
+ 1 9794
= 11277 11285
= 11276 1
* 9664 290
spec 10203 290 10209
* 10211 290
* 10213 288
= 11291 6761
refl 11290
law 11293
subst 11292 10211 9664 10216 11294
= 1 11291
spec 10223 290 10224
subst 11296 11290 11274 11297 11294
subst 11287 11290 11288 11295 11298
subst 11287 11288 11203 11289 11299
refl 11275
law 11301
subst 11286 11274 11203 11300 11302
subst 11278 11279 11228 11284 11303
* 288 11103
+ 11276 2577
= 11305 11306
spec 10241 9664 10242
spec 11307 278 11308
subst 11273 11275 11228 11304 11309
refl 11270
law 11311
subst 11272 11265 11228 11310 11312
+ 1 11267
= 11268 11314
refl 11266
law 11316
subst 11315 11265 11228 11310 11317
subst 11269 11270 11229 11313 11318
spec 8882 11083 8889
subst 11227 11266 11229 11319 11320
subst 11227 11229 11221 11264 11321
* 8856 9665
* 8858 1022
= 11324 8880
refl 11323
law 11326
subst 11325 9665 11083 11118 11327
* 1 1022
= 11222 11329
refl 11206
law 11331
subst 11330 2041 8856 8947 11332
subst 11224 11323 11225 11328 11333
subst 11224 11225 11221 11322 11334
subst 11223 11206 11221 11335 11332
+ 11203 11203
+ 11219 11337
+ 1000 1000
+ 11209 11209
+ 11339 11340
= 11341 1
+ 11203 11228
+ 9659 11343
+ 11209 11230
+ 1000 11345
= 11346 1
spec 11241 11228 11248
subst 11347 11234 11221 11252 11348
+ 9659 11337
+ 9659 11350
+ 1000 11340
+ 1000 11352
= 11353 10263
= 11352 1
+ 9659 11203
+ 11203 11356
+ 1000 11209
+ 11209 11358
= 11359 11237
spec 10265 11203 10266
refl 11357
law 11362
subst 11360 11356 11228 11361 11363
spec 11241 11203 11248
subst 11355 11357 11343 11364 11365
refl 11351
law 11367
subst 11354 11350 11343 11366 11368
+ 11339 1
+ 1000 10263
= 11370 11371
+ 9793 5
+ 11373 1
= 11374 11242
all 11375
spec 23 9659 2307
spec 11376 9659 11377
spec 11372 11337 11378
subst 11342 11351 11344 11369 11379
subst 11342 11344 11221 11349 11380
+ 11219 11214
+ 11339 11216
= 11383 11370
= 11216 1
+ 127 127
* 11386 1804
* 10454 1
+ 1340 1340
= 11388 11389
+ 255 5
* 11391 1
+ 1429 59
= 11392 11393
all 11394
spec 80 127 2307
spec 11395 127 11396
spec 11390 1804 11397
= 11216 10467
= 10067 1
* 8895 127
= 10470 1
+ 6077 6077
= 10473 1
+ 127 6077
+ 278 1
= 10476 11406
spec 56 127 2307
refl 11405
law 11409
subst 11407 6077 127 11408 11410
+ 1 6131
= 10473 11412
refl 11403
law 11414
subst 11413 6077 127 11408 11415
subst 11404 11405 11386 11411 11416
spec 8920 127 8927
subst 11402 11403 11386 11417 11418
= 10067 10415
refl 11213
law 11421
subst 11420 216 8895 8943 11422
subst 11400 11401 11386 11419 11423
refl 11214
law 11425
subst 11399 11213 11386 11424 11426
subst 11385 11387 11337 11398 11427
refl 11382
law 11429
subst 11384 11214 11337 11428 11430
+ 1 11216
= 11217 11432
= 11207 1
* 10454 290
spec 10458 290 10465
= 11207 6761
refl 11201
law 11438
subst 11437 10067 10454 10496 11439
subst 11434 11435 11219 11436 11440
refl 11215
law 11442
subst 11433 11201 11219 11441 11443
subst 11218 11382 11338 11431 11444
subst 11218 11338 11221 11381 11445
subst 11218 11221 11206 11336 11446
+ 1340 278
+ 11208 11448
* 10067 1
+ 11207 11450
= 11449 11451
* 278 7588
+ 11453 278
+ 11208 11454
= 11455 1
+ 10085 11219
+ 10085 11457
+ 127 11458
+ 127 11459
* 11213 1805
+ 11201 11461
* 10067 7588
+ 11207 11463
= 1 11464
= 11464 1
+ 10085 10085
+ 127 11467
+ 127 11468
+ 11219 11469
+ 278 11219
+ 278 11471
+ 11339 11472
= 11473 1
+ 10085 10086
+ 127 11475
+ 127 11476
+ 9659 11477
+ 9659 10088
+ 278 11479
+ 278 11480
+ 1000 11481
= 11482 1
+ 9659 11476
+ 127 11484
+ 1000 11480
+ 278 11486
= 11487 11406
= 11486 1
+ 9659 11475
+ 127 11490
+ 1000 11479
+ 278 11492
= 11493 11406
= 11492 1
+ 9659 10086
+ 10085 11496
+ 1000 10088
+ 9659 11498
= 11499 10234
+ 1000 10234
+ 9659 10263
= 11501 11502
spec 11246 10085 11247
spec 11503 9659 11504
refl 11497
law 11506
subst 11500 11496 11457 11505 11507
spec 11503 10086 11504
subst 11495 11497 11458 11508 11509
refl 11491
law 11511
subst 11494 11490 11458 11510 11512
+ 1000 11406
+ 278 10263
= 11514 11515
spec 11246 127 11247
spec 11516 11475 11517
subst 11489 11491 11459 11513 11518
refl 11485
law 11520
subst 11488 11484 11459 11519 11521
spec 11516 11476 11517
subst 11483 11485 11460 11522 11523
+ 9659 11469
+ 9659 11525
+ 1000 11472
+ 1000 11527
= 11528 10263
= 11527 1
+ 9659 11468
+ 127 11531
+ 1000 11471
+ 278 11533
= 11534 11406
= 11533 1
+ 9659 11467
+ 127 11537
+ 1000 11219
+ 278 11539
= 11540 11406
= 11539 1
+ 10085 10262
+ 1000 9659
+ 9659 11544
= 11545 10234
refl 11543
law 11547
subst 11546 10262 10086 10267 11548
spec 11503 10085 11504
subst 11542 11543 11475 11549 11550
refl 11538
law 11552
subst 11541 11537 11475 11551 11553
spec 11516 11467 11517
subst 11536 11538 11476 11554 11555
refl 11532
law 11557
subst 11535 11531 11476 11556 11558
spec 11516 11468 11517
subst 11530 11532 11477 11559 11560
refl 11526
law 11562
subst 11529 11525 11477 11561 11563
spec 11372 11469 11378
subst 11474 11526 11478 11564 11565
subst 11474 11478 11460 11524 11566
+ 11219 11461
+ 11339 11463
= 11569 11370
= 11463 1
* 11386 9016
* 10454 10696
= 11573 1
+ 127 10085
+ 11575 11575
+ 278 9659
+ 11577 11577
= 11578 1
+ 10085 11575
+ 127 11580
+ 9659 11577
+ 278 11582
= 11583 11406
+ 9659 11406
+ 278 10234
= 11585 11586
+ 1000 8
+ 5 10263
= 11588 11589
all 11590
spec 34 10085 2307
spec 11591 127 11592
spec 11587 10085 11593
refl 11581
law 11595
subst 11584 11580 11468 11594 11596
+ 11577 1
= 11598 11586
+ 11391 1
+ 255 8
= 11600 11601
all 11602
spec 23 127 2307
spec 11603 10085 11604
spec 11599 11575 11605
subst 11579 11581 11469 11597 11606
* 127 9016
+ 11608 11608
* 278 10696
+ 11610 11610
= 11611 1
+ 11575 11608
+ 11577 11610
= 11614 11598
= 11610 1
* 127 51
+ 11617 10085
+ 10731 9659
+ 1 9659
= 11619 11620
spec 53 127 2307
refl 11618
law 11623
subst 11621 11617 127 11622 11624
* 278 233
+ 10731 1340
= 11626 11627
* 255 8
+ 1427 1429
= 11629 11630
all 11631
spec 74 127 2307
spec 11632 51 11633
spec 11628 262 11634
subst 11616 11618 11575 11625 11635
refl 11613
law 11637
subst 11615 11608 11575 11636 11638
+ 1 11610
= 11611 11640
refl 11609
law 11642
subst 11641 11608 11575 11636 11643
subst 11612 11613 11576 11639 11644
spec 11390 9016 11397
subst 11574 11609 11576 11645 11646
subst 11574 11576 11469 11607 11647
* 11386 1805
* 10454 7588
= 11650 11388
refl 11649
law 11652
subst 11651 1805 9016 10769 11653
= 11463 10773
refl 11461
law 11656
subst 11655 11213 11386 11424 11657
subst 11571 11649 11572 11654 11658
subst 11571 11572 11469 11648 11659
refl 11568
law 11661
subst 11570 11461 11469 11660 11662
+ 1 11463
= 11464 11664
refl 11462
law 11666
subst 11665 11201 11219 11441 11667
subst 11466 11568 11470 11663 11668
subst 11466 11470 11460 11567 11669
subst 11465 11462 11460 11670 11667
+ 127 11575
+ 11457 11672
+ 9659 11339
+ 278 11577
+ 11674 11675
= 11676 1
+ 127 11457
+ 127 11678
+ 10085 11679
+ 278 11674
+ 278 11681
+ 9659 11682
= 11683 1
+ 10085 11678
+ 127 11685
+ 9659 11681
+ 278 11687
= 11688 11406
spec 11587 11457 11593
refl 11686
law 11691
subst 11689 11685 11459 11690 11692
spec 11587 11678 11593
subst 11684 11686 11460 11693 11694
+ 11219 11672
+ 10085 11696
+ 11339 11675
+ 9659 11698
= 11699 10234
= 11698 1
+ 127 10086
+ 127 11702
+ 9659 11703
+ 278 10088
+ 278 11705
+ 1000 11706
= 11707 1
+ 9659 11702
+ 127 11709
+ 1000 11705
+ 278 11711
= 11712 11406
= 11711 1
+ 127 11496
+ 278 11498
= 11716 11406
refl 11715
law 11718
subst 11717 11496 11457 11505 11719
spec 11516 10086 11517
subst 11714 11715 11678 11720 11721
refl 11710
law 11723
subst 11713 11709 11678 11722 11724
spec 11516 11702 11517
subst 11708 11710 11679 11725 11726
+ 9659 11672
+ 9659 11728
+ 1000 11675
+ 1000 11730
= 11731 10263
= 11730 1
+ 9659 11575
+ 127 11734
+ 1000 11577
+ 278 11736
= 11737 11406
= 11736 1
+ 127 10262
+ 278 11544
= 11741 11406
refl 11740
law 11743
subst 11742 10262 10086 10267 11744
spec 11516 10085 11517
subst 11739 11740 11702 11745 11746
refl 11735
law 11748
subst 11738 11734 11702 11747 11749
spec 11516 11575 11517
subst 11733 11735 11703 11750 11751
refl 11729
law 11753
subst 11732 11728 11703 11752 11754
spec 11372 11672 11378
subst 11701 11729 11704 11755 11756
subst 11701 11704 11679 11727 11757
refl 11697
law 11759
subst 11700 11696 11679 11758 11760
+ 11674 1
+ 9659 11370
= 11762 11763
+ 11152 1
= 11765 11588
all 11766
spec 23 10085 2307
spec 11767 11219 11768
spec 11764 11672 11769
subst 11677 11697 11680 11761 11770
subst 11677 11680 11460 11695 11771
* 127 1805
+ 11773 127
+ 11457 11774
+ 11674 11454
= 11776 11762
= 11454 1
+ 11575 127
+ 11577 278
= 11780 1
+ 10085 127
+ 127 11782
+ 9659 278
+ 278 11784
= 11785 11406
= 10234 11620
spec 15 10085 2307
spec 11787 127 11788
refl 11783
law 11790
subst 11786 11782 11575 11789 11791
spec 11599 127 11605
subst 11781 11783 11672 11792 11793
= 11454 11182
= 11453 1
= 11453 1340
refl 11773
law 11798
subst 11797 1805 9016 10769 11799
subst 11796 11608 11575 11636 11800
refl 11774
law 11802
subst 11795 11773 11575 11801 11803
subst 11778 11779 11672 11794 11804
refl 11775
law 11806
subst 11777 11774 11672 11805 11807
+ 1 11454
= 11455 11809
= 11208 1
+ 11219 10085
+ 11339 9659
= 11813 1
+ 9659 10262
+ 1000 11544
= 11816 10263
refl 11815
law 11818
subst 11817 10262 10086 10267 11819
spec 11372 10085 11378
subst 11814 11815 11496 11820 11821
subst 11814 11496 11457 11505 11822
+ 11219 9660
+ 11339 1001
= 11825 11370
refl 11824
law 11827
subst 11826 9660 10085 10271 11828
+ 1 1001
= 11208 11830
refl 11202
law 11832
subst 11831 11201 11219 11441 11833
subst 11811 11824 11812 11829 11834
subst 11811 11812 11457 11823 11835
+ 11202 11774
refl 11837
law 11838
subst 11810 11202 11457 11836 11839
subst 11456 11775 11673 11808 11840
subst 11456 11673 11460 11772 11841
subst 11456 11460 11462 11671 11842
subst 11452 1805 1804 10516 11843
subst 11212 11215 11206 11447 11844
+ 10085 11220
+ 127 11846
= 1 11211
+ 127 11203
+ 11457 11849
+ 278 11209
+ 11674 11851
= 11852 1
+ 127 11220
+ 10085 11854
spec 11587 11220 11593
+ 11219 11849
+ 10085 11857
+ 11339 11851
+ 9659 11859
= 11860 10234
= 11859 1
+ 127 11228
+ 9659 11863
+ 278 11230
+ 1000 11865
= 11866 1
+ 127 11233
+ 278 11235
= 11869 11406
refl 11868
law 11871
subst 11870 11233 11220 11249 11872
spec 11516 11228 11517
subst 11867 11868 11854 11873 11874
+ 9659 11849
+ 9659 11876
+ 1000 11851
+ 1000 11878
= 11879 10263
= 11878 1
+ 127 11356
+ 278 11358
= 11883 11406
refl 11882
law 11885
subst 11884 11356 11228 11361 11886
spec 11516 11203 11517
subst 11881 11882 11863 11887 11888
refl 11877
law 11890
subst 11880 11876 11863 11889 11891
spec 11372 11849 11378
subst 11862 11877 11864 11892 11893
subst 11862 11864 11854 11875 11894
refl 11858
law 11896
subst 11861 11857 11854 11895 11897
spec 11764 11849 11769
subst 11853 11858 11855 11898 11899
subst 11853 11855 11847 11856 11900
+ 11457 11204
+ 11674 11210
= 11903 11762
+ 1 11209
= 11237 11905
spec 15 11203 2307
spec 11906 127 11907
refl 11902
law 11909
subst 11904 11204 11849 11908 11910
+ 1 11210
= 11211 11912
refl 11205
law 11914
subst 11913 11202 11457 11836 11915
subst 11212 11902 11850 11911 11916
subst 11212 11850 11847 11901 11917
subst 11848 11205 11847 11918 11915
+ 11846 127
+ 11209 11339
+ 9659 11921
+ 11922 278
= 11923 1
+ 11220 127
+ 10085 11925
+ 11921 278
+ 9659 11927
= 11928 10234
= 11927 1
+ 127 11219
+ 11203 11931
+ 11209 11406
+ 278 11237
= 11933 11934
+ 11255 1
+ 5 11936
= 11258 11937
all 11938
spec 34 11203 2307
spec 11939 127 11940
spec 11935 11219 11941
+ 11219 127
+ 11203 11943
+ 11339 278
+ 11209 11945
= 11946 11237
= 11945 1
+ 127 9659
+ 9659 11949
spec 11516 9659 11517
+ 9659 127
+ 9659 11952
+ 1000 278
+ 1000 11954
= 11955 10263
spec 10265 127 10266
refl 11953
law 11958
subst 11956 11952 11949 11957 11959
spec 11372 127 11378
subst 11948 11953 11950 11960 11961
subst 11948 11950 11931 11951 11962
refl 11944
law 11964
subst 11947 11943 11931 11963 11965
+ 11921 1
+ 11209 11370
= 11967 11968
spec 11260 11219 11261
spec 11969 127 11970
subst 11930 11944 11932 11966 11971
subst 11930 11932 11854 11942 11972
refl 11926
law 11974
subst 11929 11925 11854 11973 11975
+ 11922 1
+ 9659 11967
= 11977 11978
spec 11767 11220 11768
spec 11979 127 11980
subst 11924 11926 11855 11976 11981
subst 11924 11855 11847 11856 11982
= 11199 11182
* 9665 290
+ 9661 11985
= 11198 1
+ 10086 11228
+ 10088 11230
= 11989 1
+ 10085 11233
+ 9659 11235
= 11992 10234
refl 11991
law 11994
subst 11993 11233 11220 11249 11995
+ 10088 1
= 11997 11502
spec 11767 9659 11768
spec 11998 11228 11999
subst 11990 11991 11846 11996 12000
+ 10086 11985
+ 10088 11197
= 12003 11997
= 11197 1
* 11083 290
* 11085 288
= 12007 1
+ 11288 9659
* 1021 288
+ 12010 1000
= 12011 10264
refl 12009
law 12013
subst 12012 11288 11203 11289 12014
* 11085 1
+ 10201 1429
= 12016 12017
+ 9797 5
* 12019 1
* 9797 1
+ 12021 59
= 12020 12022
all 12023
spec 80 9664 2307
spec 12024 278 12025
spec 12018 290 12026
subst 12008 12009 11228 12015 12027
= 11197 6761
refl 11985
law 12030
subst 12029 9665 11083 11118 12031
subst 12005 12006 11228 12028 12032
refl 12002
law 12034
subst 12004 11985 11228 12033 12035
+ 1 11197
= 11198 12037
refl 11986
law 12039
subst 12038 9661 10086 10275 12040
subst 11987 12002 11988 12036 12041
subst 11987 11988 11846 12001 12042
+ 11986 127
refl 12044
law 12045
subst 11984 11986 11846 12043 12046
subst 11200 11920 11847 11983 12047
subst 11200 11847 11205 11919 12048
subst 11200 11205 11206 11845 12049
subst 11196 9665 17 10046 12050
subst 11193 9661 112 10031 12051
subst 11183 6315 1 11190 12052
mp 2046 11181 12053
intro 12054
intro 12055
intro 12056
intro 12057
intro 12058
gen 12059
gen 12060
gen 12061
gen 12062
gen 12063
gen 12064
gen 12065
gen 12066
gen 12067
mp 2062 9411 12068
intro 12069
+ 5358 1427
= 12071 1449
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
all 12076
imp 12077 89
+ 7242 2263
+ 5358 2265
= 12079 12080
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
+ 278 2265
= 2520 12088
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
imp 12087 12095
+ 262 17
+ 12097 291
+ 1397 2547
= 12098 12099
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
all 12104
imp 12105 89
imp 12106 2555
all 12107
+ 133 2575
+ 1397 2577
= 12109 12110
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
all 12115
imp 12116 89
imp 12117 2585
all 12118
all 12119
spec 1530 127 2307
spec 12120 112 12121
spec 12108 17 12122
spec 12096 1 12123
+ 1447 1429
= 12071 12125
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
all 12130
imp 12131 89
+ 255 112
+ 12133 2263
+ 255 127
+ 12135 2265
= 12134 12136
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
all 12141
imp 12142 89
+ 12135 2263
= 12144 2275
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
= 12134 2275
imp 12152 89
all 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 12151 12158
imp 12143 12159
+ 262 127
+ 12161 291
= 12162 2548
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
all 12167
imp 12168 89
= 12162 2557
imp 12170 89
all 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
imp 2564 12176
imp 12169 12177
all 12178
spec 2605 113 2606
spec 12179 135 12180
spec 12160 25 12181
+ 17 1427
= 12183 2478
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
+ 112 2263
+ 127 2265
= 12191 12192
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
+ 1413 2263
+ 1411 2265
= 12200 12201
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
imp 12199 12208
+ 127 291
= 12210 2548
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
+ 1411 291
+ 1413 2547
= 12218 12219
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
all 12224
imp 12225 89
imp 12217 12226
all 12227
+ 1411 2575
+ 1413 2577
= 12229 12230
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
all 12235
imp 12236 89
imp 2585 12237
all 12238
all 12239
spec 1425 127 2307
spec 12240 1 12241
spec 12228 5 12242
spec 12209 112 12243
= 2798 12192
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 2282 12251
+ 17 291
= 12253 2548
imp 12254 89
all 12255
imp 12256 89
imp 12257 89
all 12258
imp 12259 89
imp 2564 12260
all 12261
spec 1795 127 2307
spec 12262 5 12263
spec 12252 1 12264
mp 1446 12265 2307
mp 12190 12244 12266
mp 12132 12182 12267
mp 1456 12268 2307
mp 12078 12124 12269
intro 12270
intro 12271
gen 12272
gen 12273
gen 12274
gen 12275
gen 12276
mp 1803 12070 12277
intro 12278
= 1374 1608
imp 12280 89
all 12281
imp 12282 89
imp 12283 89
all 12284
imp 12285 89
+ 278 1429
= 2486 12287
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
all 12292
imp 12293 89
spec 12292 1 2307
= 1516 1776
spec 12281 5 2307
+ 127 1758
= 1 12298
refl 1776
law 12300
subst 12299 1776 1516 2307 12301
mp 12296 12297 12302
intro 12303
mp 12283 12295 12304
intro 12305
mp 12294 2307 12306
intro 12307
gen 12308
mp 1779 2307 12309
intro 12310
dne 12311
mp 12286 2307 12312
intro 12313
gen 12314
mp 1782 2307 12315
intro 12316
dne 12317
intro 12318
gen 12319
gen 12320
gen 12321
mp 1796 12279 12322
intro 12323
+ 10085 5414
= 17 12325
+ 127 6247
= 5 12327
imp 12328 89
imp 12326 12329
imp 12330 89
imp 9668 89
= 127 1
+ 6761 291
= 12334 1002
= 5 278
imp 9662 89
imp 12336 12337
imp 9680 3263
imp 12339 89
imp 12340 89
imp 6977 12341
imp 12342 89
imp 12343 89
imp 248 12344
imp 12345 89
imp 12346 89
imp 232 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
all 12353
imp 12354 89
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
all 12359
imp 12360 89
= 17 255
imp 12362 187
imp 12363 89
imp 12361 12364
imp 7625 12365
imp 7034 1683
imp 7764 12367
all 12368
imp 4502 9831
imp 12370 89
imp 12371 89
imp 7895 12372
imp 12373 89
imp 12374 89
imp 248 12375
imp 12376 89
imp 12377 89
imp 232 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
imp 12389 89
all 12390
imp 12391 89
imp 7895 3919
imp 12393 89
imp 12394 89
imp 248 12395
imp 12396 89
imp 12397 89
imp 232 12398
imp 12399 89
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
= 127 5
imp 12413 1681
imp 12414 89
imp 12412 12415
imp 12392 12416
all 12417
all 12418
imp 8064 4054
imp 12420 89
imp 12421 89
imp 248 12422
imp 12423 89
imp 12424 89
imp 232 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12439 1683
imp 9962 12440
all 12441
all 12442
all 12443
imp 9502 1318
imp 12445 89
imp 12446 89
imp 248 12447
imp 12448 89
imp 12449 89
imp 232 12450
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
all 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
all 12462
imp 12463 89
imp 12464 1683
imp 9522 12465
all 12466
all 12467
all 12468
all 12469
imp 9580 1318
imp 12471 89
imp 12472 89
imp 248 12473
imp 12474 89
imp 12475 89
imp 232 12476
imp 12477 89
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
all 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
imp 12490 1683
imp 9600 12491
all 12492
all 12493
all 12494
all 12495
all 12496
spec 1691 290 2307
spec 12497 262 12498
spec 12470 255 12499
spec 12444 5 12500
spec 12419 1 12501
spec 12369 278 12502
spec 12366 127 12503
mp 6931 12504 2307
mp 1911 12505 2307
mp 12336 2307 2307
intro 12507
intro 12508
mp 12338 12506 12509
intro 12510
dne 12511
subst 2810 5 278 12512 2934
+ 1000 2547
= 12514 1002
mp 9662 2307 2307
intro 12516
intro 12517
mp 12338 12506 12518
intro 12519
dne 12520
subst 3011 1 127 12521 3019
subst 12515 127 1 12522 10273
subst 12335 278 5 12513 12523
subst 12333 6696 9661 12524 2307
mp 9663 2307 12525
= 112 1
+ 1 311
= 12528 1022
+ 255 6761
= 12530 1022
refl 9665
law 12532
subst 12531 127 1 12522 12533
subst 12529 278 5 12513 12534
subst 12527 6699 9665 12535 2307
mp 9666 12526 12536
intro 12537
intro 12538
mp 6700 12539 9214
intro 12540
mp 6697 12541 9222
intro 12542
mp 6703 12543 9230
intro 12544
mp 6931 12545 9238
intro 12546
mp 6933 12547 2307
mp 12332 2307 12548
intro 12549
gen 12550
mp 6935 2307 12551
intro 12552
dne 12553
mp 12331 2307 12554
intro 12555
gen 12556
mp 6938 7223 12557
intro 12558
dne 12559
intro 12560
intro 12561
gen 12562
gen 12563
gen 12564
gen 12565
gen 12566
gen 12567
gen 12568
mp 1775 12324 12569
intro 12570
imp 1701 2349
imp 12572 89
imp 12573 89
imp 248 12574
imp 12575 89
imp 12576 89
imp 232 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
all 12583
imp 12584 89
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
all 12589
imp 12590 89
imp 1756 1683
imp 12591 12592
all 12593
all 12594
all 12595
all 12596
imp 1689 12597
all 12598
imp 5887 2433
imp 12600 89
imp 12601 89
imp 248 12602
imp 12603 89
imp 12604 89
imp 232 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
all 12611
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
imp 5907 1683
imp 12619 12620
all 12621
all 12622
all 12623
all 12624
ind 1689
imp 2457 2829
imp 12627 89
imp 12628 89
imp 248 12629
imp 12630 89
imp 12631 89
imp 232 12632
imp 12633 89
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
all 12641
imp 12642 89
imp 12643 89
all 12644
imp 12645 89
imp 12646 2852
imp 2814 1148
imp 12648 89
imp 12649 89
imp 248 12650
imp 12651 89
imp 12652 89
imp 232 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
imp 12658 89
all 12659
imp 12660 89
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
all 12665
imp 12666 89
imp 12667 1171
all 12668
+ 1812 1080
s 12670
+ 12671 1
= 12672 297
imp 12673 89
all 12674
imp 12675 89
+ 302 12670
= 262 12677
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
imp 12676 12682
imp 12683 89
imp 12684 1846
imp 12685 89
imp 287 12686
imp 271 12687
imp 254 12688
all 12689
all 12690
all 12691
imp 12692 1148
imp 12693 89
imp 12694 89
imp 248 12695
imp 12696 89
imp 12697 89
imp 232 12698
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
imp 12712 1171
all 12713
all 12714
spec 1175 278 2307
spec 12715 127 12716
spec 12669 5 12717
spec 12647 1 12718
mp 5907 12719 2307
mp 1170 12720 2929
intro 12721
dne 12722
subst 2810 5 51 12723 2934
imp 2457 2632
imp 12725 89
imp 12726 89
imp 248 12727
imp 12728 89
imp 12729 89
imp 232 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
all 12742
imp 12743 89
imp 12744 2655
spec 12669 112 12717
spec 12745 17 12746
mp 12619 12747 2307
mp 2613 12748 2794
intro 12749
dne 12750
subst 12333 51 5 12724 12751
mp 1679 2307 12752
mp 1170 12720 3014
intro 12754
dne 12755
subst 3011 1 0 12756 3019
mp 2613 12748 3004
intro 12758
dne 12759
subst 12527 0 1 12757 12760
mp 1680 12753 12761
intro 12762
intro 12763
intro 12764
gen 12765
gen 12766
gen 12767
gen 12768
mp 12625 12626 12769
= 278 6696
= 127 6699
imp 12772 89
imp 12771 12773
imp 12774 89
imp 12775 89
imp 6931 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
all 12782
imp 6557 3165
imp 12784 89
imp 12785 89
imp 248 12786
imp 12787 89
imp 12788 89
imp 232 12789
imp 12790 89
imp 12791 89
all 12792
imp 12793 89
imp 12794 89
all 12795
imp 12796 89
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
= 255 6759
imp 12804 6764
imp 12805 89
imp 12806 89
imp 6997 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
imp 12803 12815
spec 7049 112 7220
spec 12816 17 12817
mp 12591 12818 2307
= 127 17
imp 1679 89
imp 12820 12821
imp 12822 89
= 278 112
imp 12820 89
imp 12824 12825
imp 12826 89
= 278 7035
= 127 6869
imp 12829 89
imp 12828 12830
imp 12831 89
imp 12832 89
imp 7034 12833
imp 12834 89
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
all 12839
= 255 3106
imp 12841 7100
imp 12842 89
imp 12843 89
imp 12412 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 12849 89
all 12850
imp 12851 89
imp 9736 12852
= 112 3288
imp 12854 3293
imp 12855 89
imp 12856 89
imp 12439 12857
imp 12858 89
imp 12859 89
all 12860
imp 12861 89
imp 12862 89
all 12863
imp 12864 89
imp 7429 12865
all 12866
imp 995 3052
all 12868
all 12869
all 12870
imp 12871 1215
imp 12872 89
imp 12873 89
imp 248 12874
imp 12875 89
imp 12876 89
imp 232 12877
imp 12878 89
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 12464 3468
imp 12892 89
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
imp 12891 12899
all 12900
all 12901
+ 3191 892
s 12903
+ 12904 1
= 12905 297
imp 12906 89
all 12907
imp 12908 89
+ 302 12903
= 262 12910
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
imp 12909 12915
imp 12916 89
imp 12917 3224
imp 12918 89
imp 287 12919
imp 271 12920
imp 995 12921
all 12922
all 12923
all 12924
imp 12925 1215
imp 12926 89
imp 12927 89
imp 248 12928
imp 12929 89
imp 12930 89
imp 232 12931
imp 12932 89
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
all 12943
imp 12944 89
+ 1259 1340
= 112 12946
imp 12947 3572
imp 12948 89
imp 12949 89
imp 12490 12950
imp 12951 89
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
all 12956
imp 12957 89
imp 12945 12958
all 12959
all 12960
all 12961
spec 1362 290 2307
spec 12962 262 12963
spec 12902 255 12964
spec 12867 112 12965
spec 12853 17 12966
mp 1975 12967 2307
= 255 127
imp 12824 89
imp 12969 12970
imp 12971 89
= 262 278
imp 12969 89
imp 12973 12974
imp 12975 89
= 290 1
* 112 884
* 288 17
+ 12978 12979
* 127 891
* 884 112
+ 12981 12982
= 12983 1
subst 4140 278 7035 2307 4142
+ 3108 12982
= 12986 1081
imp 7895 4553
imp 12988 89
imp 12989 89
imp 248 12990
imp 12991 89
imp 12992 89
imp 232 12993
imp 12994 89
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
imp 12527 89
imp 12820 13008
imp 13009 89
imp 13007 13010
imp 7915 13011
= 278 5
imp 12333 89
imp 13013 13014
imp 13015 89
imp 12439 13016
imp 8084 13017
all 13018
imp 8231 4762
imp 13020 89
imp 13021 89
imp 248 13022
imp 13023 89
imp 13024 89
imp 232 13025
imp 13026 89
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
imp 8231 4814
imp 13040 89
imp 13041 89
imp 248 13042
imp 13043 89
imp 13044 89
imp 232 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
all 13054
imp 13055 89
imp 13056 89
all 13057
imp 13058 89
= 255 5
imp 13060 1681
imp 13061 89
imp 13059 13062
imp 13039 13063
all 13064
all 13065
imp 8417 4939
imp 13067 89
imp 13068 89
imp 248 13069
imp 13070 89
imp 13071 89
imp 232 13072
imp 13073 89
imp 13074 89
all 13075
imp 13076 89
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
all 13081
imp 13082 89
imp 13083 89
all 13084
imp 13085 89
imp 8417 4991
imp 13087 89
imp 13088 89
imp 248 13089
imp 13090 89
imp 13091 89
imp 232 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
imp 13097 89
all 13098
imp 13099 89
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
all 13104
imp 13105 89
imp 13106 1683
imp 13086 13107
all 13108
all 13109
all 13110
spec 13111 112 2307
spec 13066 17 13112
spec 13019 5 13113
spec 13012 1 13114
mp 7764 13115 2307
mp 7034 13116 2307
mp 1679 2307 2307
intro 13118
intro 13119
mp 1682 13117 13120
intro 13121
dne 13122
subst 9662 112 5 13123 10030
+ 1079 3105
= 13125 1081
mp 1680 2307 2307
intro 13127
intro 13128
mp 1682 13117 13129
intro 13130
dne 13131
subst 10037 17 1 13132 10045
refl 7035
law 13134
subst 13126 1 17 13133 13135
subst 12987 5 112 13124 13136
subst 12984 7035 278 12985 13137
subst 12977 12980 278 13138 2307
mp 12973 2307 13139
= 262 1
* 17 884
+ 112 13142
* 112 891
+ 127 13144
= 13145 1
subst 5306 127 6869 2307 5308
+ 1 13144
= 13148 1097
+ 17 3108
= 13150 1097
refl 6869
law 13152
subst 13151 1 17 13133 13153
subst 13149 5 112 13124 13154
subst 13146 6869 127 13147 13155
subst 13141 13143 127 13156 2307
mp 12969 13140 13157
intro 13158
intro 13159
mp 12829 2307 2307
intro 13161
intro 13162
mp 12831 2307 13163
intro 13164
dne 13165
mp 12829 13160 13166
intro 13167
mp 12828 2307 2307
intro 13169
intro 13170
mp 12831 2307 13171
intro 13172
dne 13173
mp 12828 13168 13174
intro 13175
mp 12832 2307 2307
intro 13177
intro 13178
mp 12834 2307 13179
intro 13180
dne 13181
mp 12832 13176 13182
intro 13183
mp 7034 2307 2307
intro 13185
intro 13186
mp 12834 2307 13187
intro 13188
dne 13189
mp 7034 13184 13190
intro 13191
mp 12835 13192 2307
mp 12976 2307 13193
intro 13194
gen 13195
mp 12837 2307 13196
intro 13197
dne 13198
mp 12972 2307 13199
intro 13200
gen 13201
mp 12840 12968 13202
intro 13203
dne 13204
intro 13205
mp 12772 2307 2307
intro 13207
intro 13208
mp 12774 2307 13209
intro 13210
dne 13211
mp 12772 13206 13212
intro 13213
mp 12771 2307 2307
intro 13215
intro 13216
mp 12774 2307 13217
intro 13218
dne 13219
mp 12771 13214 13220
intro 13221
mp 12775 2307 2307
intro 13223
intro 13224
mp 12777 2307 13225
intro 13226
dne 13227
mp 12775 13222 13228
intro 13229
mp 12777 2307 9235
intro 13231
dne 13232
mp 6931 13230 13233
intro 13234
mp 12778 13235 2307
mp 12827 2307 13236
intro 13237
gen 13238
mp 12780 2307 13239
intro 13240
dne 13241
mp 12823 2307 13242
intro 13243
gen 13244
mp 12783 12819 13245
intro 13246
dne 13247
intro 13248
intro 13249
gen 13250
gen 13251
gen 13252
gen 13253
intro 13254
gen 13255
mp 12599 12770 13256
gen 13257
gen 13258
mp 1692 12571 13259
intro 13260
+ 702 1340
= 1607 13262
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
imp 1606 13270
imp 13271 89
imp 5580 13272
all 13273
all 13274
imp 1621 13275
all 13276
imp 5862 1148
imp 13278 89
imp 13279 89
imp 248 13280
imp 13281 89
imp 13282 89
imp 232 13283
imp 13284 89
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
+ 51 1515
= 1776 13298
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
imp 9336 89
imp 13305 13306
imp 13307 89
imp 13297 13308
all 13309
all 13310
ind 1621
imp 5887 2829
imp 13313 89
imp 13314 89
imp 248 13315
imp 13316 89
imp 13317 89
imp 232 13318
imp 13319 89
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
imp 13332 2852
imp 2477 1171
all 13334
+ 2201 1080
s 13336
+ 13337 1
= 13338 297
imp 13339 89
all 13340
imp 13341 89
+ 302 13336
= 262 13343
imp 13344 89
all 13345
imp 13346 89
imp 13347 89
imp 13342 13348
imp 13349 89
imp 13350 2234
imp 13351 89
imp 287 13352
imp 271 13353
imp 254 13354
all 13355
all 13356
all 13357
imp 13358 1148
imp 13359 89
imp 13360 89
imp 248 13361
imp 13362 89
imp 13363 89
imp 232 13364
imp 13365 89
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
all 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
imp 13378 1171
all 13379
all 13380
spec 1175 127 2307
spec 13381 112 13382
spec 13335 5 13383
spec 13333 1 13384
mp 13297 13385 2307
mp 1170 13386 2929
intro 13387
dne 13388
= 1607 1375
imp 13390 89
all 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
spec 1186 17 2307
spec 13396 5 13397
subst 1389 5 51 13389 13398
mp 13305 2307 13399
mp 1170 13386 3014
intro 13401
dne 13402
spec 13396 1 13397
subst 1382 1 0 13403 13404
mp 9336 13400 13405
intro 13406
intro 13407
gen 13408
gen 13409
mp 13311 13312 13410
= 112 6594
imp 13412 6599
imp 13413 89
imp 13414 89
imp 2262 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
all 13421
= 250 1856
imp 13423 89
all 13424
imp 13425 89
imp 13426 1279
all 13427
all 13428
all 13429
* 6498 112
s 13431
= 1642 13432
imp 13433 89
all 13434
imp 13435 89
* 1 13432
+ 13437 262
= 127 13438
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
imp 13436 13443
imp 13444 89
* 6498 5
s 13446
= 951 13447
imp 13448 89
all 13449
imp 13450 89
* 1 13447
+ 13452 278
= 17 13453
imp 13454 89
all 13455
imp 13456 89
imp 13457 89
imp 13451 13458
imp 13459 89
imp 13460 89
imp 13445 13461
imp 13462 89
imp 13463 89
imp 13430 13464
imp 13465 89
imp 13466 89
imp 248 13467
imp 13468 89
imp 13469 89
imp 232 13470
imp 13471 89
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
all 13479
imp 13480 89
imp 13481 89
all 13482
imp 13483 89
= 250 1242
imp 13485 89
all 13486
imp 13487 89
imp 13488 1850
all 13489
all 13490
all 13491
* 991 112
s 13493
= 934 13494
imp 13495 89
all 13496
imp 13497 89
* 1 13494
+ 13499 255
= 127 13500
imp 13501 89
all 13502
imp 13503 89
imp 13504 89
imp 13498 13505
imp 13506 89
* 991 5
s 13508
= 951 13509
imp 13510 89
all 13511
imp 13512 89
* 1 13509
+ 13514 278
= 17 13515
imp 13516 89
all 13517
imp 13518 89
imp 13519 89
imp 13513 13520
imp 13521 89
imp 13522 89
imp 13507 13523
imp 13524 89
imp 13525 89
imp 13492 13526
imp 13527 89
imp 13528 89
imp 248 13529
imp 13530 89
imp 13531 89
imp 232 13532
imp 13533 89
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
all 13544
imp 13545 89
= 127 6696
imp 13547 6701
imp 13548 89
imp 13549 89
imp 13546 13550
imp 13551 89
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
all 13556
imp 13557 89
imp 13484 13558
imp 1810 2176
all 13560
all 13561
all 13562
imp 13563 3084
imp 13564 89
imp 13565 89
imp 248 13566
imp 13567 89
imp 13568 89
imp 232 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
all 13575
imp 13576 89
imp 13577 89
all 13578
imp 13579 89
imp 13580 89
all 13581
imp 13582 89
imp 13583 6767
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
imp 2393 13591
all 13592
imp 995 1850
all 13594
all 13595
all 13596
imp 13597 1215
imp 13598 89
imp 13599 89
imp 248 13600
imp 13601 89
imp 13602 89
imp 232 13603
imp 13604 89
imp 13605 89
all 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
imp 13614 89
all 13615
imp 13616 89
imp 1239 2695
all 13618
all 13619
all 13620
imp 13621 1318
imp 13622 89
imp 13623 89
imp 248 13624
imp 13625 89
imp 13626 89
imp 232 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
all 13639
imp 13640 89
imp 13641 7039
imp 13642 89
imp 13643 89
all 13644
imp 13645 89
imp 13646 89
all 13647
imp 13648 89
imp 13617 13649
all 13650
all 13651
+ 2139 892
s 13653
+ 13654 1
= 13655 297
imp 13656 89
all 13657
imp 13658 89
+ 302 13653
= 262 13660
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
imp 13659 13665
imp 13666 89
imp 13667 2172
imp 13668 89
imp 287 13669
imp 271 13670
imp 995 13671
all 13672
all 13673
all 13674
imp 13675 1215
imp 13676 89
imp 13677 89
imp 248 13678
imp 13679 89
imp 13680 89
imp 232 13681
imp 13682 89
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
imp 13692 89
all 13693
imp 13694 89
+ 2723 1243
s 13696
+ 13697 1
= 13698 297
imp 13699 89
all 13700
imp 13701 89
+ 302 13696
= 262 13703
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
imp 13702 13708
imp 13709 89
imp 13710 2755
imp 13711 89
imp 287 13712
imp 271 13713
imp 1239 13714
all 13715
all 13716
all 13717
imp 13718 1318
imp 13719 89
imp 13720 89
imp 248 13721
imp 13722 89
imp 13723 89
imp 232 13724
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
all 13736
imp 13737 89
+ 1096 1340
= 112 13739
imp 13740 7100
imp 13741 89
imp 13742 89
imp 13738 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 13695 13751
all 13752
all 13753
all 13754
spec 1362 278 2307
spec 13755 127 13756
spec 13652 17 13757
spec 13593 5 13758
spec 13559 1 13759
mp 5580 13760 2307
= 2486 2512
imp 13762 89
all 13763
imp 13764 89
imp 13765 89
all 13766
imp 13767 89
+ 704 1429
= 1438 13769
imp 13770 89
all 13771
imp 13772 89
imp 13773 89
all 13774
imp 13775 89
imp 13776 89
imp 13768 13777
imp 13778 89
= 2264 2521
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
all 13784
imp 13785 89
+ 933 2265
= 2274 13787
imp 13788 89
all 13789
imp 13790 89
imp 13791 89
all 13792
imp 13793 89
imp 13794 89
imp 13786 13795
imp 13796 89
+ 9147 48
* 0 5
+ 9147 13799
= 13800 1
+ 51 48
+ 51 13799
= 13803 233
spec 49 1 2307
refl 13802
law 13806
subst 13804 48 0 13805 13807
+ 1 13799
= 13800 13809
refl 13798
law 13811
subst 13810 9147 51 9161 13812
subst 13801 13802 5983 13808 13813
subst 13801 5983 51 5985 13814
+ 9147 5978
+ 13816 2547
= 12253 13817
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
all 13822
imp 13823 89
subst 9662 112 6594 2307 10030
+ 8846 2263
* 0 17
+ 13827 2265
= 13826 13828
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
all 13833
imp 13834 89
+ 6393 2263
+ 9147 2265
= 13836 13837
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
+ 9463 291
+ 9147 2547
= 13845 13846
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
+ 8850 291
= 13854 2557
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
all 13859
imp 13860 89
+ 9463 8850
+ 13862 291
+ 9147 17
+ 13864 2547
= 13863 13865
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
all 13870
imp 13871 89
imp 13861 13872
imp 13853 13873
* 278 891
+ 13875 2575
+ 9147 2577
= 13876 13877
imp 13878 89
all 13879
imp 13880 89
imp 13881 89
all 13882
imp 13883 89
+ 13875 112
+ 13885 2575
+ 13864 2577
= 13886 13887
imp 13888 89
all 13889
imp 13890 89
imp 13891 89
all 13892
imp 13893 89
imp 2594 13894
imp 13884 13895
all 13896
* 255 889
+ 13898 1080
+ 127 3105
= 13899 13900
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
+ 112 1080
+ 17 3105
= 13908 13909
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
+ 13898 112
+ 13917 1080
+ 133 3105
= 13918 13919
imp 13920 89
all 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 13916 13926
imp 13907 13927
all 13928
all 13929
+ 127 3287
= 4329 13931
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
all 13936
imp 13937 89
+ 112 892
= 13939 4429
imp 13940 89
all 13941
imp 13942 89
imp 13943 89
all 13944
imp 13945 89
+ 1447 892
+ 133 3287
= 13947 13948
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
imp 13946 13955
imp 13938 13956
all 13957
all 13958
all 13959
spec 1462 278 2307
spec 13960 6593 13961
spec 13930 9147 13962
spec 13897 1429 13963
spec 13874 48 13964
+ 288 2263
= 13966 2521
imp 13967 89
all 13968
imp 13969 89
imp 13970 89
all 13971
imp 13972 89
= 12191 2521
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
all 13978
imp 13979 89
+ 51 2547
= 12210 13981
imp 13982 89
all 13983
imp 13984 89
imp 13985 89
all 13986
imp 13987 89
+ 884 291
= 13989 2557
imp 13990 89
all 13991
imp 13992 89
imp 13993 89
all 13994
imp 13995 89
* 51 17
+ 13997 2547
= 13845 13998
imp 13999 89
all 14000
imp 14001 89
imp 14002 89
all 14003
imp 14004 89
imp 13996 14005
imp 13988 14006
+ 278 2575
+ 51 2577
= 14008 14009
imp 14010 89
all 14011
imp 14012 89
imp 14013 89
all 14014
imp 14015 89
+ 1494 2575
+ 13997 2577
= 14017 14018
imp 14019 89
all 14020
imp 14021 89
imp 14022 89
all 14023
imp 14024 89
imp 2594 14025
imp 14016 14026
all 14027
+ 255 1080
= 14029 13900
imp 14030 89
all 14031
imp 14032 89
imp 14033 89
all 14034
imp 14035 89
+ 5414 1080
+ 146 3105
= 14037 14038
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
all 14043
imp 14044 89
imp 13916 14045
imp 14036 14046
all 14047
all 14048
+ 1494 892
+ 146 3287
= 14050 14051
imp 14052 89
all 14053
imp 14054 89
imp 14055 89
all 14056
imp 14057 89
imp 13946 14058
imp 13938 14059
all 14060
all 14061
all 14062
spec 1509 278 2307
spec 14063 5 14064
spec 14049 51 14065
spec 14028 262 14066
spec 14007 51 14067
+ 255 2265
= 2798 14069
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
all 14074
imp 14075 89
imp 14076 89
imp 13980 14077
= 1642 13494
imp 14079 89
all 14080
imp 14081 89
+ 13499 262
= 127 14083
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
imp 14082 14088
imp 14089 89
imp 14090 13523
imp 14091 89
imp 14092 89
imp 13492 14093
imp 14094 89
imp 14095 89
imp 248 14096
imp 14097 89
imp 14098 89
imp 232 14099
imp 14100 89
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
+ 262 2547
= 12253 14114
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
imp 13988 14122
imp 14123 89
imp 14113 14124
= 2586 14009
imp 14126 89
all 14127
imp 14128 89
imp 14129 89
all 14130
imp 14131 89
+ 17 2575
+ 290 2577
= 14133 14134
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
imp 14132 14142
imp 14143 89
imp 13583 14144
all 14145
spec 14146 5 2307
spec 14125 1 14147
mp 2262 14148 2307
mp 13980 2307 2307
intro 14150
intro 14151
mp 14078 14149 14152
intro 14153
dne 14154
mp 13980 14068 14155
= 12253 13981
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
all 14161
imp 14162 89
+ 10731 51
+ 10733 51
= 14165 1
+ 278 51
subst 4159 262 14167 2307 4161
+ 51 278
= 1 9051
spec 11116 51 11117
refl 14167
law 14172
subst 14170 14167 14169 14171 14173
= 14165 1532
refl 14164
law 14176
subst 14175 10731 278 10736 14177
subst 14166 14167 14169 14171 14178
subst 14166 14169 14167 14174 14179
subst 14166 14167 262 14168 14180
* 290 51
+ 14182 17
+ 14183 291
= 14184 2557
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
+ 8850 17
+ 14192 2575
= 14193 2587
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
all 14198
imp 14199 89
all 14200
spec 1525 278 2307
spec 14201 51 14202
spec 14191 51 14203
subst 14163 14164 262 14181 14204
mp 13973 14156 14205
mp 13844 13965 14206
+ 290 2263
= 14208 2956
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
all 14213
imp 14214 89
+ 288 291
+ 0 2547
= 14216 14217
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
+ 13827 2547
= 13854 14225
imp 14226 89
all 14227
imp 14228 89
imp 14229 89
all 14230
imp 14231 89
imp 2564 14232
imp 14224 14233
+ 884 2575
+ 0 2577
= 14235 14236
imp 14237 89
all 14238
imp 14239 89
imp 14240 89
all 14241
imp 14242 89
+ 12982 2575
+ 13827 2577
= 14244 14245
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
all 14250
imp 14251 89
imp 2594 14252
imp 14243 14253
all 14254
+ 891 1080
= 14256 13900
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
all 14261
imp 14262 89
* 891 112
+ 14264 1080
= 14265 14038
imp 14266 89
all 14267
imp 14268 89
imp 14269 89
all 14270
imp 14271 89
imp 13916 14272
imp 14263 14273
all 14274
all 14275
spec 14063 255 14064
spec 14276 0 14277
spec 14255 1 14278
spec 14234 1 14279
+ 7588 2263
+ 0 51
+ 14282 2265
= 14281 14283
imp 14284 89
all 14285
imp 14286 89
imp 14287 89
all 14288
imp 14289 89
+ 288 17
+ 14291 291
+ 0 17
+ 14293 2547
= 14292 14294
imp 14295 89
all 14296
imp 14297 89
imp 14298 89
all 14299
imp 14300 89
imp 14301 14224
+ 884 17
+ 14303 2575
= 14304 12110
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
all 14309
imp 14310 89
= 14235 2578
imp 14312 89
all 14313
imp 14314 89
imp 14315 89
all 14316
imp 14317 89
imp 14311 14318
all 14319
+ 133 1080
+ 1397 3105
= 14321 14322
imp 14323 89
all 14324
imp 14325 89
imp 14326 89
all 14327
imp 14328 89
+ 127 1080
+ 112 3105
= 14330 14331
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
all 14336
imp 14337 89
imp 14329 14338
all 14339
all 14340
spec 1530 278 2307
spec 14341 255 14342
spec 14320 0 14343
spec 14302 51 14344
+ 7743 291
= 14346 2557
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
all 14351
imp 14352 89
= 9147 1
= 1 14282
spec 3 51 2307
refl 14282
law 14357
subst 14355 14282 51 14356 14358
subst 14354 51 14282 14359 9161
= 12253 13846
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
* 262 262
= 13989 13981
imp 14369 89
all 14370
imp 14371 89
imp 14372 89
all 14373
imp 14374 89
+ 7742 291
= 14376 13998
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
all 14381
imp 14382 89
imp 13996 14383
imp 14375 14384
+ 891 2575
= 14386 14009
imp 14387 89
all 14388
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
+ 14264 2575
= 14394 14018
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
all 14399
imp 14400 89
imp 2594 14401
imp 14393 14402
all 14403
+ 889 1080
= 14405 13900
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
* 889 112
+ 14413 1080
= 14414 14038
imp 14415 89
all 14416
imp 14417 89
imp 14418 89
all 14419
imp 14420 89
imp 13916 14421
imp 14412 14422
all 14423
all 14424
spec 14063 262 14064
spec 14425 51 14426
spec 14404 262 14427
spec 14385 51 14428
mp 13973 14429 14205
mp 13973 14430 14205
subst 14367 14368 9051 2307 14431
subst 14353 9147 14282 14360 14432
mp 14290 14345 14433
mp 14215 14280 14434
= 12253 2557
imp 14436 89
all 14437
imp 14438 89
imp 14439 89
all 14440
imp 14441 89
spec 1186 278 2307
spec 14442 1 14443
mp 2805 14435 14444
mp 13835 14207 14445
subst 13824 6594 112 13825 14446
subst 2995 13798 51 13815 14447
mp 13786 2307 14448
= 3727 2557
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
all 14454
imp 14455 89
+ 51 11617
+ 51 10731
= 14458 1
+ 51 127
= 1 704
= 704 1
+ 127 51
= 11406 11182
spec 15 127 2307
spec 14464 51 14465
= 1 14167
= 14167 1
+ 127 0
s 14469
+ 278 0
s 14471
= 14472 193
add0 127
law 14474
refl 14470
law 14476
subst 14473 14469 127 14475 14477
addS 127 0
law 14479
subst 14468 14470 702 14478 14480
refl 14463
law 14482
subst 14467 14463 702 14481 14483
subst 14462 14463 14460 14466 14484
refl 702
law 14486
subst 14461 702 14460 14485 14487
= 14458 233
refl 14457
law 14490
subst 14489 11617 127 11622 14491
subst 14459 14460 702 14488 14492
* 262 51
+ 51 14494
+ 14495 2547
= 12253 14496
imp 14497 89
all 14498
imp 14499 89
imp 14500 89
all 14501
imp 14502 89
subst 10037 17 6597 2307 10045
+ 289 2263
+ 10733 2265
= 14505 14506
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
+ 12978 291
= 14514 2557
imp 14515 89
all 14516
imp 14517 89
imp 14518 89
all 14519
imp 14520 89
+ 127 12978
+ 14522 291
+ 51 17
+ 14524 2547
= 14523 14525
imp 14526 89
all 14527
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
imp 14521 14532
imp 13988 14533
+ 1447 2575
+ 14524 2577
= 14535 14536
imp 14537 89
all 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
imp 2594 14543
imp 14016 14544
all 14545
+ 12133 1080
= 14547 13919
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
all 14552
imp 14553 89
imp 13916 14554
imp 14036 14555
all 14556
all 14557
spec 13960 5 13961
spec 14558 51 14559
spec 14546 6596 14560
spec 14534 11617 14561
mp 13980 14562 14155
= 2556 14114
imp 14564 89
all 14565
imp 14566 89
imp 14567 89
all 14568
imp 14569 89
+ 6311 2547
= 14514 14571
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
imp 13996 14578
imp 14570 14579
= 2576 14134
imp 14581 89
all 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
+ 1511 2575
+ 8846 2577
= 14588 14589
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
imp 2594 14596
imp 14587 14597
all 14598
+ 278 1080
= 14600 13900
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
all 14605
imp 14606 89
+ 1494 1080
= 14608 14038
imp 14609 89
all 14610
imp 14611 89
imp 14612 89
all 14613
imp 14614 89
imp 13916 14615
imp 14607 14616
all 14617
all 14618
spec 14063 1 14064
spec 14619 127 14620
spec 14599 262 14621
spec 14580 51 14622
mp 14076 2307 2307
intro 14624
intro 14625
mp 14078 14149 14626
intro 14627
dne 14628
mp 14076 14623 14629
mp 13973 14630 14205
mp 14513 14563 14631
subst 14503 6597 17 14504 14632
subst 14456 14457 702 14493 14633
mp 13794 14449 14634
intro 14635
intro 14636
mp 6598 2307 2307
intro 14638
intro 14639
mp 13413 2307 14640
intro 14641
dne 14642
mp 6598 14637 14643
intro 14644
mp 13412 2307 2307
intro 14646
intro 14647
mp 13413 2307 14648
intro 14649
dne 14650
mp 13412 14645 14651
intro 14652
mp 13414 2307 2307
intro 14654
intro 14655
mp 13416 2307 14656
intro 14657
dne 14658
mp 13414 14653 14659
intro 14660
mp 2262 2307 2307
intro 14662
intro 14663
mp 13416 2307 14664
intro 14665
dne 14666
mp 2262 14661 14667
intro 14668
mp 13417 14669 2307
mp 13797 2307 14670
intro 14671
gen 14672
mp 13419 2307 14673
intro 14674
dne 14675
mp 13779 2307 14676
intro 14677
gen 14678
mp 13422 13761 14679
intro 14680
dne 14681
intro 14682
gen 14683
gen 14684
intro 14685
gen 14686
mp 13277 13411 14687
intro 14688
intro 14689
gen 14690
gen 14691
gen 14692
mp 1627 13261 14693
intro 14694
+ 278 6248
= 14696 1430
imp 14697 89
all 14698
imp 14699 89
spec 12093 5 2307
spec 14698 1 2307
+ 17 1365
+ 17 1366
= 14703 14704
+ 1 14696
+ 1 2486
= 14706 14707
= 14696 2486
imp 14708 14709
+ 255 4374
+ 1 14711
= 14712 13
= 14711 5
imp 14713 14714
all 14715
spec 46 1365 2307
spec 14716 1366 14717
spec 14710 17 14718
+ 112 14696
= 14720 1
+ 1447 6248
= 14722 1
+ 127 112
+ 14724 1427
= 14725 1
+ 10415 1413
+ 112 2486
= 1 14728
= 14728 1
+ 10415 112
+ 17 14731
+ 1339 1
+ 112 14733
+ 1339 113
= 14734 14735
+ 127 8
+ 5 128
= 14737 14738
all 14739
spec 34 17 2307
spec 14740 10415 14741
spec 14736 112 14742
= 14728 113
= 2486 1
+ 112 10415
= 128 2044
spec 15 112 2307
spec 14747 10415 14748
= 2486 128
= 1429 1343
spec 66 278 2307
spec 14751 1 14752
refl 1366
law 14754
subst 14750 1340 10415 14753 14755
subst 14745 14746 14731 14749 14756
refl 14704
law 14758
subst 14744 1366 14731 14757 14759
subst 14730 14732 14727 14743 14760
subst 14729 14704 14727 14761 14759
+ 1413 10415
+ 112 127
+ 14764 1339
= 14765 1
+ 17 14746
+ 127 1339
+ 112 14768
= 14769 113
refl 14767
law 14771
subst 14770 14746 14731 14749 14772
+ 14764 1
+ 112 128
= 14774 14775
+ 127 5
+ 14777 1
= 14778 14737
all 14779
spec 23 17 2307
spec 14780 112 14781
spec 14776 10415 14782
subst 14766 14767 14732 14773 14783
subst 14766 14732 14727 14743 14784
+ 14764 1427
= 14786 14774
refl 1414
law 14788
subst 14787 1340 10415 14753 14789
+ 1 1427
= 14725 14791
spec 14747 17 14748
refl 1398
law 14794
subst 14792 1397 1413 14793 14795
subst 14726 1414 14763 14790 14796
subst 14726 14763 14727 14785 14797
subst 14726 14727 14704 14762 14798
subst 14723 1398 14704 14799 2307
* 5 278
+ 14801 1411
= 1 14722
+ 1411 14801
+ 112 278
+ 14805 1761
= 14806 1
+ 14801 127
+ 17 14808
+ 1761 1
+ 112 14810
+ 1761 113
= 14811 14812
spec 14740 14801 14741
spec 14813 127 14814
+ 127 14801
+ 17 14816
+ 278 1761
+ 112 14818
= 14819 113
spec 14464 14801 14465
refl 14817
law 14822
subst 14820 14816 14808 14821 14823
+ 14805 1
+ 112 11406
= 14825 14826
spec 14780 127 14781
spec 14827 14801 14828
subst 14807 14817 14809 14824 14829
subst 14807 14809 14802 14815 14830
+ 14805 6248
= 14832 14825
spec 14751 5 14752
refl 1412
law 14835
subst 14833 1364 14801 14834 14836
+ 1 6248
= 14722 14838
spec 14464 17 14465
refl 1396
law 14841
subst 14839 133 1411 14840 14842
subst 14723 1412 14804 14837 14843
subst 14723 14804 14802 14831 14844
subst 14803 1396 14802 14845 14842
= 14720 113
= 14696 1
= 14696 11406
refl 1365
law 14850
subst 14849 1364 14801 14834 14851
subst 14848 14816 14808 14821 14852
refl 14703
law 14854
subst 14847 1365 14808 14853 14855
subst 14721 14809 14802 14815 14856
subst 14721 14802 1396 14846 14857
subst 14721 1396 14704 14800 14858
mp 14705 14719 14859
mp 1367 14702 14860
intro 14861
mp 14700 14701 14862
intro 14863
mp 12095 2307 14864
intro 14865
gen 14866
mp 1401 2307 14867
intro 14868
dne 14869
mp 1437 2307 14870
intro 14871
gen 14872
mp 1404 2307 14873
intro 14874
dne 14875
intro 14876
gen 14877
gen 14878
gen 14879
gen 14880
mp 1531 14695 14881
intro 14882
+ 589 6078
+ 5 386
= 14884 14885
imp 14886 89
all 14887
imp 14888 89
spec 1521 0 2307
+ 69 1
+ 14891 5992
+ 1 69
= 14892 14893
spec 14887 5 2307
= 14884 1
* 5 17
+ 1 14897
+ 5 495
= 1 14899
= 14899 8
spec 9372 5 9373
refl 14893
law 14903
subst 14901 69 14897 14902 14904
subst 14900 14893 14898 14905 14904
+ 14898 0
add0 14898
law 14908
+ 14898 5992
+ 5 1480
+ 14911 6078
+ 14911 1
= 14912 14913
refl 14910
law 14915
subst 14914 5992 0 9391 14916
+ 1 6078
= 14884 14918
= 589 1
+ 14897 1
+ 1480 1
+ 1 1480
= 14922 14923
spec 15 14897 2307
spec 14924 1 14925
= 589 13
refl 14891
law 14928
subst 14927 69 14897 14902 14929
subst 14920 14921 14898 14926 14930
refl 14892
law 14932
subst 14919 14891 14898 14931 14933
subst 14896 14910 14907 14917 14934
subst 14896 14907 14898 14909 14935
subst 14896 14898 14893 14906 14936
mp 14894 14895 14937
intro 14938
mp 14889 14890 14939
intro 14940
gen 14941
gen 14942
gen 14943
mp 1526 14883 14944
intro 14945
+ 1511 1427
= 14947 1496
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
+ 1511 1429
= 1495 14955
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
all 14960
imp 14961 89
* 255 127
+ 14963 2263
* 278 127
+ 14965 2265
= 14964 14966
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
all 14971
imp 14972 89
+ 14965 2263
= 14974 2275
imp 14975 89
all 14976
imp 14977 89
imp 14978 89
all 14979
imp 14980 89
= 14964 2275
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
all 14986
imp 14987 89
imp 14981 14988
imp 14973 14989
+ 10055 291
= 14991 2548
imp 14992 89
all 14993
imp 14994 89
imp 14995 89
all 14996
imp 14997 89
= 14991 2557
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
all 15003
imp 15004 89
imp 2564 15005
imp 14998 15006
all 15007
spec 2605 148 2606
spec 15008 69 15009
spec 14990 70 15010
+ 6248 2263
+ 1758 2265
= 15012 15013
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
all 15018
imp 15019 89
imp 12095 15020
+ 6311 291
+ 495 2547
= 15022 15023
imp 15024 89
all 15025
imp 15026 89
imp 15027 89
all 15028
imp 15029 89
imp 2555 15030
all 15031
+ 146 2575
+ 495 2577
= 15033 15034
imp 15035 89
all 15036
imp 15037 89
imp 15038 89
all 15039
imp 15040 89
imp 2585 15041
all 15042
all 15043
spec 1476 127 2307
spec 15044 112 15045
spec 15032 17 15046
spec 15021 5 15047
mp 1437 15048 2307
mp 14962 15011 15049
= 2274 2266
imp 15051 89
all 15052
imp 15053 89
imp 15054 89
all 15055
imp 15056 89
+ 1478 2263
+ 1480 2265
= 15058 15059
imp 15060 89
all 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
imp 15057 15066
* 17 278
+ 15068 291
+ 1480 2547
= 15069 15070
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
imp 3734 15077
all 15078
+ 1478 2575
+ 1480 2577
= 15080 15081
imp 15082 89
all 15083
imp 15084 89
imp 15085 89
all 15086
imp 15087 89
imp 2585 15088
all 15089
all 15090
spec 1492 127 2307
spec 15091 5 15092
spec 15079 1 15093
spec 15067 17 15094
mp 1446 15095 2307
mp 14954 15050 15096
intro 15097
intro 15098
gen 15099
gen 15100
gen 15101
gen 15102
gen 15103
mp 1510 14946 15104
intro 15105
* 112 278
+ 15107 1427
* 112 127
+ 15109 1429
= 15108 15110
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
all 15115
imp 15116 89
* 127 255
+ 15118 2263
* 127 278
+ 15120 2265
= 15119 15121
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
all 15126
imp 15127 89
* 255 495
+ 15107 15129
= 15130 15110
imp 15131 89
all 15132
imp 15133 89
spec 15126 69 2307
* 278 69
+ 1478 15136
* 278 70
+ 1480 15138
= 15137 15139
spec 15132 70 2307
= 15130 1
* 17 1365
* 112 14696
= 15144 1
* 17 1366
* 112 2486
= 15147 1
* 1 15068
+ 15149 1480
* 255 148
+ 15109 15151
= 1 15152
= 15152 1
+ 1480 15149
+ 15109 1
+ 1 15109
= 15156 15157
spec 15 1480 2307
spec 15158 15149 15159
= 15152 15156
= 15151 1
* 278 9366
* 5 112
* 255 15164
= 15165 1
* 1 1758
* 5 5414
= 15168 59
spec 14751 17 14752
refl 15167
law 15171
subst 15169 1758 15068 15170 15172
* 10415 17
* 1339 1
* 5 1429
= 15175 15176
spec 86 1 2307
spec 85 278 15178
spec 15177 17 15179
* 1340 17
* 1427 112
= 15182 8892
refl 15181
law 15184
subst 15183 1340 10415 14753 15185
= 1 15182
spec 10160 1 10161
spec 10206 17 15188
subst 15187 15181 15163 15189 15185
subst 15166 15181 15174 15186 15190
subst 15166 15174 15167 15180 15191
subst 15166 15167 15149 15173 15192
= 15151 1429
refl 15138
law 15195
subst 15194 70 9366 9374 15196
subst 15162 15163 15149 15193 15197
refl 15139
law 15199
subst 15161 15138 15149 15198 15200
subst 15154 15155 15150 15160 15201
subst 15153 15139 15150 15202 15200
* 17 14731
+ 1339 127
* 112 15205
= 15206 1
* 17 10415
+ 15208 1480
* 112 1339
+ 15210 15109
= 15211 15157
= 15210 1
* 9366 278
* 15164 1
* 5 386
= 15215 15216
spec 85 17 15178
spec 15217 278 15218
* 70 278
* 148 255
= 15221 1343
refl 15220
law 15223
subst 15222 70 9366 9374 15224
= 1 15221
* 148 1
* 112 59
= 15227 15228
* 1513 1
* 127 59
= 15230 15231
all 15232
spec 86 17 2307
spec 15233 1 15234
spec 15229 278 15235
subst 15226 15220 15208 15236 15224
subst 15213 15220 15214 15225 15237
subst 15213 15214 15149 15219 15238
refl 15209
law 15240
subst 15212 15208 15149 15239 15241
* 112 14733
+ 15210 386
= 15243 15244
* 127 8
+ 1513 1515
= 15246 15247
all 15248
spec 74 17 2307
spec 15249 10415 15250
spec 15245 112 15251
subst 15207 15209 15150 15242 15252
= 15147 386
refl 15146
law 15255
subst 15254 1366 14731 14757 15256
subst 15148 15204 15150 15253 15257
subst 15148 15150 15139 15203 15258
= 15144 386
refl 15143
law 15261
subst 15260 1365 1366 2307 15262
subst 15145 15146 15139 15259 15263
* 5 15068
+ 15265 1478
= 1 15144
* 17 14808
+ 1761 278
* 112 15269
= 15270 1
* 17 14801
+ 15272 1478
* 112 1761
+ 15274 15107
+ 1 15107
= 15275 15276
= 15274 1
* 14897 278
* 1480 1
* 17 386
= 15280 15281
all 15229
spec 86 5 2307
spec 15283 17 15284
spec 15282 278 15285
* 69 278
* 495 255
= 15288 1343
refl 15287
law 15290
subst 15289 69 14897 14902 15291
= 1 15288
* 495 1
* 112 70
= 15294 15295
spec 15233 5 15234
spec 15296 278 15297
subst 15293 15287 15272 15298 15291
subst 15278 15287 15279 15292 15299
subst 15278 15279 15265 15286 15300
refl 15273
law 15302
subst 15277 15272 15265 15301 15303
* 112 14810
+ 15274 386
= 15305 15306
spec 15249 14801 15250
spec 15307 127 15308
subst 15271 15273 15266 15304 15309
subst 15260 1365 14808 14853 15262
subst 15145 15268 15266 15310 15311
subst 15267 15143 15266 15312 15262
+ 1478 15265
+ 15107 1
= 15315 15276
spec 15 1478 2307
spec 15316 15265 15317
= 15130 15315
= 15129 1
* 278 14897
* 255 1480
= 15322 1
* 5 1758
* 17 5414
= 15325 70
refl 15324
law 15327
subst 15326 1758 15068 15170 15328
* 14801 17
* 1761 1
* 17 1429
= 15331 15332
spec 15283 278 15284
spec 15333 17 15334
* 1364 17
* 6248 112
= 15337 8892
refl 15336
law 15339
subst 15338 1364 14801 14834 15340
= 1 15337
* 6248 1
* 255 70
= 15343 15344
spec 10160 5 10161
spec 15345 17 15346
subst 15342 15336 15321 15347 15340
subst 15323 15336 15330 15341 15348
subst 15323 15330 15324 15335 15349
subst 15323 15324 15265 15329 15350
= 15129 1429
refl 15136
law 15353
subst 15352 69 14897 14902 15354
subst 15320 15321 15265 15351 15355
refl 15137
law 15357
subst 15319 15136 15265 15356 15358
subst 15142 15314 15266 15318 15359
subst 15142 15266 15143 15313 15360
subst 15142 15143 15139 15264 15361
mp 15140 15141 15362
intro 15363
mp 15134 15135 15364
intro 15365
mp 15128 2307 15366
intro 15367
gen 15368
mp 1369 2307 15369
intro 15370
dne 15371
mp 15117 2307 15372
intro 15373
gen 15374
mp 1372 2307 15375
intro 15376
dne 15377
intro 15378
gen 15379
gen 15380
gen 15381
gen 15382
mp 1493 15106 15383
intro 15384
+ 1494 15129
= 15386 14955
imp 15387 89
all 15388
imp 15389 89
spec 14971 69 2307
+ 146 15136
+ 495 15138
= 15392 15393
spec 15388 70 2307
= 15386 1
* 1365 17
* 14696 112
= 15398 1
* 1366 17
* 2486 112
= 15401 1
+ 1511 15151
= 1 15403
= 15403 1
+ 1 15151
= 15403 15406
* 1 127
= 1515 15408
spec 66 112 2307
spec 15409 17 15410
refl 15393
law 15412
subst 15407 495 1480 15411 15413
subst 15405 15139 15155 15201 15414
subst 15405 15155 15150 15160 15415
subst 15404 15393 15150 15416 15413
* 14731 17
* 15205 112
= 15419 1
+ 15174 495
* 1339 112
+ 15422 1511
= 15423 1
+ 15149 495
* 5 1757
+ 15426 1511
+ 15426 1
= 15427 15428
refl 15425
law 15430
subst 15429 495 1480 15411 15431
+ 1 1511
= 15423 15433
= 15422 1
subst 15435 15167 15149 15173 15180
refl 15421
law 15437
subst 15434 15174 15149 15436 15438
subst 15424 15425 15150 15432 15439
* 15205 1
+ 15175 1515
= 15441 15442
+ 6251 5
* 15444 1
* 6251 1
+ 15446 59
= 15445 15447
all 15448
spec 80 10415 2307
spec 15449 112 15450
spec 15443 17 15451
subst 15420 15421 15150 15440 15452
= 15401 8892
refl 15400
law 15455
subst 15454 1366 14731 14757 15456
subst 15402 15418 15150 15453 15457
subst 15402 15150 15393 15417 15458
= 15398 8892
refl 15397
law 15461
subst 15460 1365 1366 2307 15462
subst 15399 15400 15393 15459 15463
= 1 15398
* 14808 17
* 15269 112
= 15467 1
+ 15330 146
* 1761 112
+ 15470 1494
= 15471 1
+ 15265 146
* 17 1757
+ 15474 1494
+ 15474 1
= 15475 15476
= 1340 10415
spec 66 127 2307
spec 15478 17 15479
refl 15473
law 15481
subst 15477 146 1478 15480 15482
+ 1 1494
= 15471 15484
= 15470 1
subst 15486 15324 15265 15329 15335
refl 15469
law 15488
subst 15485 15330 15265 15487 15489
subst 15472 15473 15266 15483 15490
* 15269 1
+ 15331 1340
= 15492 15493
+ 6247 5
* 15495 1
* 6247 1
+ 15497 59
= 15496 15498
all 15499
spec 80 14801 2307
spec 15500 127 15501
spec 15494 17 15502
subst 15468 15469 15266 15491 15503
subst 15460 1365 14808 14853 15462
subst 15399 15466 15266 15504 15505
subst 15465 15397 15266 15506 15462
+ 1 15129
= 15386 15508
refl 15392
law 15510
subst 15509 146 1478 15480 15511
subst 15396 15137 15314 15359 15512
subst 15396 15314 15266 15318 15513
subst 15396 15266 15397 15507 15514
subst 15396 15397 15393 15464 15515
mp 15394 15395 15516
intro 15517
mp 15390 15391 15518
intro 15519
mp 14973 2307 15520
intro 15521
gen 15522
mp 1369 2307 15523
intro 15524
dne 15525
mp 14962 2307 15526
intro 15527
gen 15528
mp 1372 2307 15529
intro 15530
dne 15531
intro 15532
gen 15533
gen 15534
gen 15535
gen 15536
mp 1477 15385 15537
intro 15538
= 14725 1449
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
+ 14724 1429
= 1448 15547
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
all 15552
imp 15553 89
+ 278 127
+ 15555 2265
= 12144 15556
imp 15557 89
all 15558
imp 15559 89
imp 15560 89
all 15561
imp 15562 89
+ 15555 2263
= 15564 2275
imp 15565 89
all 15566
imp 15567 89
imp 15568 89
all 15569
imp 15570 89
imp 15571 12151
imp 15563 15572
+ 262 278
+ 15574 291
= 15575 2548
imp 15576 89
all 15577
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
= 15575 2557
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
imp 2564 15589
imp 15582 15590
all 15591
spec 2605 135 2606
spec 15592 18 15593
spec 15573 25 15594
imp 12095 12087
imp 2555 12106
all 15597
imp 2585 12117
all 15599
all 15600
spec 1409 127 2307
spec 15601 112 15602
spec 15598 17 15603
spec 15596 5 15604
mp 1437 15605 2307
mp 15554 15595 15606
+ 1411 2263
+ 1413 2265
= 15608 15609
imp 15610 89
all 15611
imp 15612 89
imp 15613 89
all 15614
imp 15615 89
imp 15057 15616
+ 17 278
+ 15618 291
= 15619 12219
imp 15620 89
all 15621
imp 15622 89
imp 15623 89
all 15624
imp 15625 89
imp 3734 15626
all 15627
spec 12240 5 12241
spec 15628 1 15629
spec 15617 17 15630
mp 1446 15631 2307
mp 15546 15607 15632
intro 15633
intro 15634
gen 15635
gen 15636
gen 15637
gen 15638
gen 15639
mp 1463 15539 15640
intro 15641
+ 14805 1427
+ 14764 1429
= 15643 15644
imp 15645 89
all 15646
imp 15647 89
imp 15648 89
all 15649
imp 15650 89
+ 127 255
+ 15652 2263
+ 127 278
+ 15654 2265
= 15653 15655
imp 15656 89
all 15657
imp 15658 89
imp 15659 89
all 15660
imp 15661 89
= 14832 15644
imp 15663 89
all 15664
imp 15665 89
spec 15660 5 2307
spec 15664 1 2307
= 14832 1
= 1 14786
= 14786 1
subst 15671 14763 14727 14785 14790
subst 15670 1414 14727 15672 14789
subst 14730 14727 1414 15673 14761
subst 14847 1365 1366 2307 14855
subst 14721 14704 1414 15674 15675
= 1 14720
subst 15677 14703 14802 14857 14855
subst 15669 14804 14802 14831 14837
subst 15669 14802 14703 15678 15679
subst 15669 14703 1414 15676 15680
mp 1415 15668 15681
intro 15682
mp 15666 15667 15683
intro 15684
mp 15662 2307 15685
intro 15686
gen 15687
mp 1369 2307 15688
intro 15689
dne 15690
mp 15651 2307 15691
intro 15692
gen 15693
mp 1372 2307 15694
intro 15695
dne 15696
intro 15697
gen 15698
gen 15699
gen 15700
gen 15701
mp 1426 15642 15702
intro 15703
= 14722 15547
imp 15705 89
all 15706
imp 15707 89
spec 15561 5 2307
spec 15706 1 2307
+ 1365 17
+ 14696 112
= 15712 1
+ 1366 17
+ 2486 112
= 15715 1
= 1 14725
subst 15717 1398 14727 14798 14795
+ 14731 17
+ 15205 112
= 15720 1
+ 10415 1397
+ 1339 14724
= 15723 14733
refl 15722
law 15725
subst 15724 1397 1413 14793 15726
+ 15205 1
+ 1339 128
= 15728 15729
+ 15444 1
+ 6251 8
= 15731 15732
all 15733
spec 23 10415 2307
spec 15734 112 15735
spec 15730 17 15736
subst 15721 15722 14727 15727 15737
= 15715 8046
refl 15714
law 15740
subst 15739 1366 14731 14757 15741
subst 15716 15719 14727 15738 15742
subst 15716 14727 1398 15718 15743
= 15712 8046
refl 15711
law 15746
subst 15745 1365 1366 2307 15747
subst 15713 15714 1398 15744 15748
= 1 15712
+ 14808 17
+ 15269 112
= 15752 1
+ 14801 133
+ 1761 1447
= 15755 14810
refl 15754
law 15757
subst 15756 133 1411 14840 15758
+ 15269 1
+ 1761 11406
= 15760 15761
+ 15495 1
+ 6247 8
= 15763 15764
all 15765
spec 23 14801 2307
spec 15766 127 15767
spec 15762 17 15768
subst 15753 15754 14802 15759 15769
subst 15745 1365 14808 14853 15747
subst 15713 15751 14802 15770 15771
subst 15750 15711 14802 15772 15747
subst 14723 14802 15711 15773 14845
subst 14723 15711 1398 15749 15774
mp 1399 15710 15775
intro 15776
mp 15708 15709 15777
intro 15778
mp 15563 2307 15779
intro 15780
gen 15781
mp 1369 2307 15782
intro 15783
dne 15784
mp 15554 2307 15785
intro 15786
gen 15787
mp 1372 2307 15788
intro 15789
dne 15790
intro 15791
gen 15792
gen 15793
gen 15794
gen 15795
mp 1410 15704 15796
intro 15797
= 2520 12192
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
all 15803
imp 15804 89
= 2264 12192
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
all 15810
+ 278 2547
= 2546 15812
imp 15813 89
all 15814
imp 15815 89
imp 15816 89
all 15817
imp 15818 89
+ 290 2575
+ 255 2577
= 15820 15821
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
* 290 133
+ 262 15829
= 15830 15812
imp 15831 89
all 15832
imp 15833 89
spec 15826 135 2307
* 262 135
+ 255 15836
* 262 25
+ 127 15838
= 15837 15839
spec 15832 25 2307
= 15830 1
+ 14711 2263
+ 262 10211
+ 15844 8846
= 15845 1
+ 278 6311
+ 15847 2263
+ 255 4395
+ 15849 8846
= 15850 1
+ 2264 6311
+ 255 8846
+ 15853 4395
= 15854 1
+ 12192 6311
+ 3727 4395
= 15857 1
+ 6251 127
+ 6596 15859
* 290 135
+ 278 15861
= 1 15862
= 15862 1
+ 6596 6251
+ 127 15865
+ 6695 6310
+ 278 15867
= 15868 1
+ 127 6251
+ 6596 15870
+ 278 6310
+ 6695 15872
+ 6695 1
= 15873 15874
spec 14464 6251 14465
refl 15871
law 15877
subst 15875 15870 15859 15876 15878
+ 278 15874
+ 6695 11406
= 15880 15881
+ 5 10478
= 11601 15883
all 15884
spec 34 127 2307
spec 15885 6596 15886
spec 15882 6251 15887
subst 15869 15871 15860 15879 15888
= 15862 11406
= 15861 1
* 262 42
* 290 7877
= 15893 1
+ 2265 6311
+ 291 4395
= 15896 1
+ 6596 6311
+ 6695 4395
= 15899 15874
spec 10269 17 10270
refl 15898
law 15902
subst 15900 6311 6251 15901 15903
+ 1 4395
= 15896 15905
spec 10269 1 10270
refl 15895
law 15908
subst 15906 2265 6596 15907 15909
subst 15897 15898 15865 15904 15910
* 290 8
+ 291 2547
= 15912 15913
spec 11110 1 11111
spec 15914 17 15915
subst 15894 15895 15865 15911 15916
= 15861 2547
= 113 8046
spec 15 17 2307
spec 15919 1 15920
refl 15838
law 15922
subst 15918 25 42 15921 15923
subst 15891 15892 15865 15917 15924
refl 15839
law 15926
subst 15890 15838 15865 15925 15927
subst 15864 15866 15860 15889 15928
subst 15863 15839 15860 15929 15927
+ 6596 127
+ 15931 6251
+ 6695 278
+ 15933 6310
= 15934 1
+ 15933 1
= 15936 15881
+ 289 5
+ 15938 1
+ 289 8
= 15939 15940
all 15941
spec 23 6596 2307
spec 15942 127 15943
spec 15937 6251 15944
subst 15935 15871 15860 15879 15945
+ 15931 6311
+ 15933 4395
= 15948 15936
refl 15947
law 15950
subst 15949 6311 6251 15901 15951
= 15857 15905
= 3727 1
+ 127 6596
spec 14464 6596 14465
= 3727 11406
refl 12192
law 15958
subst 15957 2265 6596 15907 15959
subst 15954 15955 15931 15956 15960
refl 15856
law 15962
subst 15953 12192 15931 15961 15963
subst 15858 15947 15932 15952 15964
subst 15858 15932 15860 15946 15965
subst 15858 15860 15839 15930 15966
= 15854 15905
refl 15852
law 15969
subst 15968 2264 12192 2307 15970
subst 15855 15856 15839 15967 15971
+ 6251 278
+ 6593 15973
= 1 15854
+ 6593 278
+ 15976 6251
+ 6314 255
+ 15978 6310
= 15979 1
+ 278 6251
+ 6593 15981
+ 255 6310
+ 6314 15983
+ 6314 1
= 15984 15985
spec 11116 6251 11117
refl 15982
law 15988
subst 15986 15981 15973 15987 15989
+ 15978 1
+ 6314 10478
= 15991 15992
+ 6393 5
+ 15994 1
+ 6393 8
= 15995 15996
all 15997
spec 23 6593 2307
spec 15998 278 15999
spec 15993 6251 16000
subst 15980 15982 15974 15990 16001
+ 15976 6311
+ 15978 4395
= 16004 15991
refl 16003
law 16006
subst 16005 6311 6251 15901 16007
= 15853 1
+ 278 6593
spec 11116 6593 11117
= 15853 10478
spec 10269 5 10270
refl 2264
law 16014
subst 16012 2263 6593 16013 16015
subst 16009 16010 15976 16011 16016
subst 15968 2264 15976 16017 15970
subst 15855 16003 15977 16008 16018
subst 15855 15977 15974 16002 16019
subst 15975 15852 15974 16020 15970
+ 15973 6593
+ 6310 255
+ 16023 6314
= 16024 1
+ 6251 15976
+ 6310 15985
+ 6310 1
+ 6314 16028
= 16027 16029
+ 9449 8
+ 9449 1
+ 5 16032
= 16031 16033
all 16034
spec 34 6251 2307
spec 16035 6593 16036
spec 16030 278 16037
+ 6251 16010
+ 255 6314
+ 6310 16040
= 16041 16028
refl 16039
law 16043
subst 16042 16010 15976 16011 16044
+ 16023 1
+ 6310 10478
= 16046 16047
+ 9449 5
+ 16049 1
= 16050 16031
all 16051
spec 23 6251 2307
spec 16052 278 16053
spec 16048 6593 16054
subst 16025 16039 16026 16045 16055
subst 16025 16026 15974 16038 16056
+ 15973 2263
+ 16023 8846
= 16059 16046
refl 16058
law 16061
subst 16060 2263 6593 16013 16062
+ 1 8846
= 15850 16064
= 15849 1
= 15849 10478
refl 15847
law 16068
subst 16067 6311 6251 15901 16069
subst 16066 15981 15973 15987 16070
refl 15848
law 16072
subst 16065 15847 15973 16071 16073
subst 15851 16058 16022 16063 16074
subst 15851 16022 15974 16057 16075
subst 15851 15974 15852 16021 16076
subst 15851 15852 15839 15972 16077
= 15845 16064
refl 15843
law 16080
subst 16079 14711 15847 2307 16081
subst 15846 15848 15839 16078 16082
+ 6247 255
+ 6593 16084
= 1 15845
+ 16084 6593
+ 9664 262
+ 16088 6314
= 16089 1
+ 6593 255
+ 6247 16091
+ 9664 15985
+ 9664 1
+ 6314 16094
= 16093 16095
+ 1021 8
+ 5 11103
= 16097 16098
all 16099
spec 34 6247 2307
spec 16100 6593 16101
spec 16096 255 16102
+ 255 6593
+ 6247 16104
+ 262 6314
+ 9664 16106
= 16107 16094
spec 9055 6593 9056
refl 16105
law 16110
subst 16108 16104 16091 16109 16111
+ 16088 1
+ 9664 9026
= 16113 16114
+ 1021 5
+ 16116 1
= 16117 16097
all 16118
spec 23 6247 2307
spec 16119 255 16120
spec 16115 6593 16121
subst 16090 16105 16092 16112 16122
subst 16090 16092 16085 16103 16123
+ 16084 2263
+ 16088 8846
= 16126 16113
refl 16125
law 16128
subst 16127 2263 6593 16013 16129
= 15844 1
+ 255 6247
spec 9055 6247 9056
= 15844 9026
spec 10269 112 10270
refl 14711
law 16136
subst 16134 4374 6247 16135 16137
subst 16131 16132 16084 16133 16138
subst 16079 14711 16084 16139 16081
subst 15846 16125 16087 16130 16140
subst 15846 16087 16085 16124 16141
subst 16086 15843 16085 16142 16081
+ 6593 6247
+ 255 16144
+ 6314 9664
+ 262 16146
= 16147 1
+ 6593 16132
+ 262 9664
+ 6314 16150
= 16151 15985
refl 16149
law 16153
subst 16152 16132 16084 16133 16154
+ 262 15985
+ 6314 9026
= 16156 16157
spec 9129 6593 9130
spec 16158 6247 16159
subst 16148 16149 16085 16155 16160
= 15830 9026
= 15829 1
* 262 7877
* 290 1411
= 16165 1
+ 2263 4374
+ 8846 10211
= 16168 1
+ 6593 4374
+ 6314 10211
= 16171 15985
refl 16170
law 16173
subst 16172 4374 6247 16135 16174
+ 1 10211
= 16168 16176
refl 16167
law 16178
subst 16177 2263 6593 16013 16179
subst 16169 16170 16144 16175 16180
* 290 25
+ 8846 2547
= 16182 16183
spec 11110 5 11111
spec 16184 112 16185
subst 16166 16167 16144 16181 16186
= 15829 2547
spec 14747 5 14748
refl 15836
law 16190
subst 16188 135 7877 16189 16191
subst 16163 16164 16144 16187 16192
refl 15837
law 16194
subst 16162 15836 16144 16193 16195
subst 15842 16145 16085 16161 16196
subst 15842 16085 15843 16143 16197
subst 15842 15843 15839 16083 16198
mp 15840 15841 16199
intro 16200
mp 15834 15835 16201
intro 16202
mp 15828 2307 16203
intro 16204
gen 16205
mp 15808 2307 16206
intro 16207
dne 16208
mp 15819 2307 16209
intro 16210
gen 16211
mp 15811 2307 16212
intro 16213
dne 16214
mp 15805 2307 16215
intro 16216
gen 16217
mp 1369 2307 16218
intro 16219
dne 16220
mp 2485 2307 16221
intro 16222
gen 16223
mp 1372 2307 16224
intro 16225
dne 16226
intro 16227
intro 16228
gen 16229
gen 16230
gen 16231
gen 16232
mp 1395 15798 16233
intro 16234
imp 13488 2238
all 16236
all 16237
all 16238
imp 16239 13526
imp 16240 89
imp 16241 89
imp 248 16242
imp 16243 89
imp 16244 89
imp 232 16245
imp 16246 89
imp 16247 89
all 16248
imp 16249 89
imp 16250 89
all 16251
imp 16252 89
imp 16253 89
all 16254
imp 16255 89
imp 16256 89
all 16257
imp 16258 89
= 112 6597
imp 16260 89
imp 6595 16261
imp 16262 89
imp 16263 89
imp 16259 16264
imp 16265 89
imp 16266 89
all 16267
imp 16268 89
imp 16269 89
all 16270
imp 16271 89
imp 12783 89
= 278 6762
imp 16274 89
imp 12804 16275
imp 16276 89
imp 16277 89
imp 6997 16278
imp 16279 89
imp 16280 89
all 16281
imp 16282 89
imp 16283 89
all 16284
imp 16285 89
= 262 7035
= 255 6869
imp 16288 89
imp 16287 16289
imp 16290 89
imp 16291 89
imp 7034 16292
imp 16293 89
imp 16294 89
all 16295
imp 16296 89
imp 16297 89
all 16298
imp 16299 89
* 1628 127
s 16301
= 7 16302
imp 16303 89
all 16304
imp 16305 89
* 1 16302
+ 16307 5
= 278 16308
imp 16309 89
all 16310
imp 16311 89
imp 16312 89
imp 16306 16313
imp 16314 89
imp 16315 89
all 16316
= 7 527
imp 16318 89
all 16319
imp 16320 89
* 1 527
+ 16322 5
= 255 16323
imp 16324 89
all 16325
imp 16326 89
imp 16327 89
imp 16321 16328
imp 16329 89
imp 16330 89
all 16331
imp 16332 89
= 262 465
imp 16334 89
all 16335
imp 16336 89
imp 16337 89
imp 454 16338
imp 16339 89
imp 16340 89
all 16341
imp 16342 89
all 16343
spec 482 112 2307
spec 16344 17 16345
spec 16333 255 16346
= 290 3106
= 262 3109
imp 16349 89
imp 16348 16350
imp 16351 89
imp 16352 89
imp 12412 16353
imp 16354 89
imp 16355 89
all 16356
imp 16357 89
imp 16358 89
all 16359
imp 16360 89
= 7 1286
imp 16362 89
all 16363
imp 16364 89
+ 1291 5
= 127 16366
imp 16367 89
all 16368
imp 16369 89
imp 16370 89
imp 16365 16371
imp 16372 89
imp 16373 89
all 16374
imp 873 89
all 16376
imp 16377 89
= 255 465
imp 16379 89
all 16380
imp 16381 89
imp 16382 89
imp 454 16383
imp 16384 89
imp 16385 89
all 16386
imp 16387 89
all 16388
spec 482 17 2307
spec 16389 5 16390
spec 16378 262 16391
= 288 3288
= 290 3291
imp 16394 89
imp 16393 16395
imp 16396 89
imp 16397 89
imp 12439 16398
imp 16399 89
imp 16400 89
all 16401
imp 16402 89
imp 16403 89
all 16404
imp 16405 89
= 290 13125
= 262 13150
imp 16408 89
imp 16407 16409
imp 16410 89
imp 16411 89
imp 13007 16412
imp 16413 89
imp 16414 89
all 16415
imp 16416 89
spec 16404 5 2307
spec 16415 1 2307
= 288 225
imp 16420 89
all 16421
imp 16422 89
imp 16423 89
imp 223 16424
imp 16425 89
= 889 264
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
imp 261 16431
imp 16432 89
= 889 2148
imp 16434 89
all 16435
imp 16436 89
imp 16437 89
imp 2147 16438
imp 16439 89
imp 16440 2172
imp 16441 89
imp 287 16442
imp 16433 16443
imp 3189 16444
all 16445
all 16446
all 16447
= 951 3234
imp 16449 89
all 16450
imp 16451 89
+ 3239 278
= 288 16453
imp 16454 89
all 16455
imp 16456 89
imp 16457 89
imp 16452 16458
imp 16459 89
= 703 3249
imp 16461 89
all 16462
imp 16463 89
+ 3254 127
= 17 16465
imp 16466 89
all 16467
imp 16468 89
imp 16469 89
imp 16464 16470
imp 16471 89
imp 16472 89
imp 16460 16473
imp 16474 89
imp 16475 89
imp 16448 16476
imp 16477 89
imp 16478 89
imp 248 16479
imp 16480 89
imp 16481 89
imp 16426 16482
imp 16483 89
imp 16484 89
all 16485
imp 16486 89
imp 16487 89
all 16488
imp 16489 89
imp 16490 89
all 16491
imp 16492 89
spec 7032 278 2307
s 9149
= 217 16495
imp 16496 89
all 16497
imp 16498 89
* 1 16495
+ 16500 51
= 290 16501
imp 16502 89
all 16503
imp 16504 89
imp 16505 89
imp 16499 16506
imp 16507 89
* 249 884
s 16509
= 169 16510
imp 16511 89
all 16512
imp 16513 89
* 1 16510
+ 16515 17
= 891 16516
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
imp 16514 16521
imp 16522 89
* 295 884
s 16524
= 1817 16525
imp 16526 89
all 16527
imp 16528 89
* 1 16525
+ 16530 1815
= 891 16531
imp 16532 89
all 16533
imp 16534 89
imp 16535 89
imp 16529 16536
imp 16537 89
imp 16538 1846
imp 16539 89
imp 287 16540
imp 16523 16541
imp 1810 16542
all 16543
all 16544
all 16545
* 1856 262
s 16547
= 703 16548
imp 16549 89
all 16550
imp 16551 89
* 1 16548
+ 16553 127
= 290 16554
imp 16555 89
all 16556
imp 16557 89
imp 16558 89
imp 16552 16559
imp 16560 89
= 250 1874
imp 16562 89
all 16563
imp 16564 89
+ 1879 112
= 17 16566
imp 16567 89
all 16568
imp 16569 89
imp 16570 89
imp 16565 16571
imp 16572 89
imp 16573 89
imp 16561 16574
imp 16575 89
imp 16576 89
imp 16546 16577
imp 16578 89
imp 16579 89
imp 248 16580
imp 16581 89
imp 16582 89
imp 16508 16583
imp 16584 89
imp 16585 89
all 16586
imp 16587 89
imp 16588 89
all 16589
imp 16590 89
spec 16491 127 2307
s 6191
= 217 16593
imp 16594 89
all 16595
imp 16596 89
* 1 16593
+ 16598 51
= 262 16599
imp 16600 89
all 16601
imp 16602 89
imp 16603 89
imp 16597 16604
imp 16605 89
= 278 241
imp 16607 89
all 16608
imp 16609 89
imp 16610 89
imp 239 16611
imp 16612 89
* 249 288
s 16614
= 169 16615
imp 16616 89
all 16617
imp 16618 89
* 1 16615
+ 16620 17
= 884 16621
imp 16622 89
all 16623
imp 16624 89
imp 16625 89
imp 16619 16626
imp 16627 89
= 290 280
imp 16629 89
all 16630
imp 16631 89
imp 16632 89
imp 277 16633
imp 16634 89
* 295 288
s 16636
= 2205 16637
imp 16638 89
all 16639
imp 16640 89
* 1 16637
+ 16642 2203
= 884 16643
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
imp 16641 16648
imp 16649 89
= 290 2226
imp 16651 89
all 16652
imp 16653 89
imp 16654 89
imp 2225 16655
imp 16656 89
imp 16657 89
imp 16650 16658
imp 16659 89
imp 16635 16660
imp 16628 16661
imp 13488 16662
all 16663
all 16664
all 16665
* 991 255
s 16667
= 250 16668
imp 16669 89
all 16670
imp 16671 89
* 1 16668
+ 16673 112
= 262 16674
imp 16675 89
all 16676
imp 16677 89
imp 16678 89
imp 16672 16679
imp 16680 89
= 169 13509
imp 16682 89
all 16683
imp 16684 89
+ 13514 17
= 278 16686
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
imp 16685 16691
imp 16692 89
imp 16693 89
imp 16681 16694
imp 16695 89
imp 16696 89
imp 16666 16697
imp 16698 89
imp 16699 89
imp 16613 16700
imp 16701 89
imp 16702 89
imp 16606 16703
imp 16704 89
imp 16705 89
all 16706
imp 16707 89
spec 16589 112 2307
s 6131
= 217 16710
imp 16711 89
all 16712
imp 16713 89
* 1 16710
+ 16715 51
= 255 16716
imp 16717 89
all 16718
imp 16719 89
imp 16720 89
imp 16714 16721
imp 16722 89
= 233 219
imp 16724 89
all 16725
imp 16726 89
+ 224 0
= 127 16728
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
imp 16727 16733
imp 16734 89
* 249 290
s 16736
= 169 16737
imp 16738 89
all 16739
imp 16740 89
* 1 16737
+ 16742 17
= 288 16743
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
imp 16741 16748
imp 16749 89
= 7 257
imp 16751 89
all 16752
imp 16753 89
+ 263 5
= 262 16755
imp 16756 89
all 16757
imp 16758 89
imp 16759 89
imp 16754 16760
imp 16761 89
* 295 290
s 16763
= 1246 16764
imp 16765 89
all 16766
imp 16767 89
* 1 16764
+ 16769 1244
= 288 16770
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
imp 16768 16775
imp 16776 89
= 1262 297
imp 16778 89
all 16779
imp 16780 89
+ 302 1260
= 262 16782
imp 16783 89
all 16784
imp 16785 89
imp 16786 89
imp 16781 16787
imp 16788 89
imp 16789 89
imp 16777 16790
imp 16791 89
imp 16762 16792
imp 16750 16793
imp 1239 16794
all 16795
all 16796
all 16797
* 1284 278
s 16799
= 169 16800
imp 16801 89
all 16802
imp 16803 89
* 1 16800
+ 16805 17
= 255 16806
imp 16807 89
all 16808
imp 16809 89
imp 16810 89
imp 16804 16811
imp 16812 89
imp 16813 16374
imp 16814 89
imp 16815 89
imp 16798 16816
imp 16817 89
imp 16818 89
imp 16735 16819
imp 16820 89
imp 16821 89
imp 16723 16822
imp 16823 89
spec 16706 17 2307
mp 16723 2307 2307
mp 16735 2307 2307
= 703 3122
imp 16828 89
all 16829
imp 16830 89
* 702 288
s 16832
= 250 16833
imp 16834 89
all 16835
imp 16836 89
* 1 16833
+ 16838 112
= 884 16839
imp 16840 89
all 16841
imp 16842 89
imp 16843 89
imp 16837 16844
imp 16845 89
* 702 262
s 16847
= 7 16848
imp 16849 89
all 16850
imp 16851 89
* 1 16848
+ 16853 5
= 290 16854
imp 16855 89
all 16856
imp 16857 89
imp 16858 89
imp 16852 16859
imp 16860 89
* 112 1813
+ 16862 2202
s 16863
+ 16864 1
* 5746 288
s 16866
= 16865 16867
imp 16868 89
all 16869
imp 16870 89
* 1 16867
+ 16872 16863
= 884 16873
imp 16874 89
all 16875
imp 16876 89
imp 16877 89
imp 16871 16878
imp 16879 89
+ 112 2218
s 16881
+ 16882 1
* 5746 262
s 16884
= 16883 16885
imp 16886 89
all 16887
imp 16888 89
* 1 16885
+ 16890 16881
= 290 16891
imp 16892 89
all 16893
imp 16894 89
imp 16895 89
imp 16889 16896
imp 16897 89
imp 16898 89
imp 16880 16899
imp 16900 89
imp 16861 16901
imp 16846 16902
imp 16831 16903
= 951 1912
imp 16905 89
all 16906
imp 16907 89
* 704 884
s 16909
= 169 16910
imp 16911 89
all 16912
imp 16913 89
* 1 16910
+ 16915 17
= 891 16916
imp 16917 89
all 16918
imp 16919 89
imp 16920 89
imp 16914 16921
imp 16922 89
* 704 290
s 16924
= 7 16925
imp 16926 89
all 16927
imp 16928 89
* 1 16925
+ 16930 5
= 288 16931
imp 16932 89
all 16933
imp 16934 89
imp 16935 89
imp 16929 16936
imp 16937 89
* 6893 884
s 16939
= 1817 16940
imp 16941 89
all 16942
imp 16943 89
* 1 16940
+ 16945 1815
= 891 16946
imp 16947 89
all 16948
imp 16949 89
imp 16950 89
imp 16944 16951
imp 16952 89
* 6893 290
s 16954
= 1833 16955
imp 16956 89
all 16957
imp 16958 89
* 1 16955
+ 16960 1831
= 288 16961
imp 16962 89
all 16963
imp 16964 89
imp 16965 89
imp 16959 16966
imp 16967 89
imp 16968 89
imp 16953 16969
imp 16970 89
imp 16938 16971
imp 16923 16972
imp 16908 16973
all 16974
* 249 891
s 16976
= 169 16977
imp 16978 89
all 16979
imp 16980 89
* 1 16977
+ 16982 17
= 889 16983
imp 16984 89
all 16985
imp 16986 89
imp 16987 89
imp 16981 16988
imp 16989 89
= 7 16615
imp 16991 89
all 16992
imp 16993 89
+ 16620 5
= 884 16995
imp 16996 89
all 16997
imp 16998 89
imp 16999 89
imp 16994 17000
imp 17001 89
* 295 891
s 17003
= 2143 17004
imp 17005 89
all 17006
imp 17007 89
* 1 17004
+ 17009 2141
= 889 17010
imp 17011 89
all 17012
imp 17013 89
imp 17014 89
imp 17008 17015
imp 17016 89
= 2159 16637
imp 17018 89
all 17019
imp 17020 89
+ 16642 2157
= 884 17022
imp 17023 89
all 17024
imp 17025 89
imp 17026 89
imp 17021 17027
imp 17028 89
imp 17029 89
imp 17017 17030
imp 17031 89
imp 17002 17032
imp 16990 17033
imp 3818 17034
all 17035
all 17036
spec 17037 17 2307
spec 16975 5 17038
spec 16904 1 17039
+ 889 1
= 17041 1693
imp 17042 89
all 17043
imp 17044 89
= 703 1242
imp 17046 89
all 17047
imp 17048 89
+ 1242 1
= 17050 5
imp 17051 89
all 17052
imp 17053 89
= 703 5
imp 17055 89
all 17056
imp 17057 89
imp 17054 17058
imp 17049 17059
= 951 17
imp 17061 89
all 17062
imp 17063 89
= 951 5
imp 17065 89
all 17066
imp 17067 89
imp 108 17068
imp 17064 17069
all 17070
spec 125 168 2307
spec 17071 891 17072
spec 17060 1856 17073
mp 1239 17074 2307
spec 102 891 2307
mp 17045 17075 17076
mp 1697 17040 17077
mp 16750 17078 2307
mp 16762 17079 2307
intro 17080
intro 17081
intro 17082
gen 17083
gen 17084
gen 17085
mp 16798 2307 17086
mp 16813 2307 2307
mp 16373 17088 2307
intro 17089
mp 16815 17087 17090
intro 17091
mp 16818 16827 17092
intro 17093
mp 16821 16826 17094
intro 17095
mp 16824 16825 17096
intro 17097
mp 16708 16709 17098
intro 17099
mp 16591 16592 17100
intro 17101
mp 16493 16494 17102
intro 17103
mp 7034 2307 17104
* 1702 278
s 17106
= 1083 17107
imp 17108 89
all 17109
imp 17110 89
* 1 17107
+ 17112 1081
= 255 17113
imp 17114 89
all 17115
imp 17116 89
imp 17117 89
imp 17111 17118
imp 17119 89
= 1629 17107
imp 17121 89
all 17122
imp 17123 89
+ 17112 290
= 255 17125
imp 17126 89
all 17127
imp 17128 89
imp 17129 89
imp 17124 17130
imp 17131 89
* 3131 255
s 17133
= 1872 17134
imp 17135 89
all 17136
imp 17137 89
* 1 17134
+ 17139 288
= 262 17140
imp 17141 89
all 17142
imp 17143 89
imp 17144 89
imp 17138 17145
imp 17146 89
= 7 17134
imp 17148 89
all 17149
imp 17150 89
+ 17139 5
= 262 17152
imp 17153 89
all 17154
imp 17155 89
imp 17156 89
imp 17151 17157
imp 17158 89
imp 17159 12977
imp 17147 17160
* 1921 262
s 17162
= 169 17163
imp 17164 89
all 17165
imp 17166 89
* 1 17163
+ 17168 17
= 290 17169
imp 17170 89
all 17171
imp 17172 89
imp 17173 89
imp 17167 17174
imp 17175 89
= 7 17163
imp 17177 89
all 17178
imp 17179 89
+ 17168 5
= 290 17181
imp 17182 89
all 17183
imp 17184 89
imp 17185 89
imp 17180 17186
imp 17187 89
imp 17188 104
imp 17176 17189
all 17190
= 7 16737
imp 17192 89
all 17193
imp 17194 89
+ 16742 5
= 288 17196
imp 17197 89
all 17198
imp 17199 89
imp 17200 89
imp 17195 17201
imp 17202 89
imp 17203 104
imp 16750 17204
all 17205
all 17206
= 884 605
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
imp 604 17212
imp 17213 89
= 884 280
imp 17215 89
all 17216
imp 17217 89
imp 17218 89
imp 277 17219
imp 17220 89
imp 17221 104
imp 17214 17222
all 17223
all 17224
all 17225
spec 759 278 2307
spec 17226 127 17227
spec 17207 1628 17228
spec 17191 262 17229
spec 17161 7035 17230
mp 17132 17231 2307
= 1099 1704
imp 17233 89
all 17234
imp 17235 89
+ 1709 1097
= 127 17237
imp 17238 89
all 17239
imp 17240 89
imp 17241 89
imp 17236 17242
imp 17243 89
imp 17244 89
imp 17120 17245
= 1872 1284
imp 17247 89
all 17248
imp 17249 89
= 1855 991
imp 17251 89
all 17252
imp 17253 89
* 991 127
s 17255
= 7 17256
imp 17257 89
all 17258
imp 17259 89
* 1 17256
+ 17261 5
= 278 17262
imp 17263 89
all 17264
imp 17265 89
imp 17266 89
imp 17260 17267
imp 17268 89
+ 9485 892
s 17270
+ 17271 1
= 17272 17134
imp 17273 89
all 17274
imp 17275 89
+ 17139 17270
= 262 17277
imp 17278 89
all 17279
imp 17280 89
imp 17281 89
imp 17276 17282
imp 17283 89
+ 112 908
s 17285
+ 17286 1
* 3131 127
s 17288
= 17287 17289
imp 17290 89
all 17291
imp 17292 89
* 1 17289
+ 17294 17285
= 278 17295
imp 17296 89
all 17297
imp 17298 89
imp 17299 89
imp 17293 17300
imp 17301 89
imp 17302 89
imp 17284 17303
imp 17304 89
imp 17269 17305
imp 16681 17306
imp 17254 17307
= 4728 1856
imp 17309 89
all 17310
imp 17311 89
= 169 16548
imp 17313 89
all 17314
imp 17315 89
+ 16553 17
= 290 17317
imp 17318 89
all 17319
imp 17320 89
imp 17321 89
imp 17316 17322
imp 17323 89
* 1856 278
s 17325
= 7 17326
imp 17327 89
all 17328
imp 17329 89
* 1 17326
+ 17331 5
= 255 17332
imp 17333 89
all 17334
imp 17335 89
imp 17336 89
imp 17330 17337
imp 17338 89
= 1541 17163
imp 17340 89
all 17341
imp 17342 89
+ 17168 1539
= 290 17344
imp 17345 89
all 17346
imp 17347 89
imp 17348 89
imp 17343 17349
imp 17350 89
* 1921 278
s 17352
= 1557 17353
imp 17354 89
all 17355
imp 17356 89
* 1 17353
+ 17358 1555
= 255 17359
imp 17360 89
all 17361
imp 17362 89
imp 17363 89
imp 17357 17364
imp 17365 89
imp 17366 89
imp 17351 17367
imp 17368 89
imp 17339 17369
imp 17324 17370
imp 17312 17371
all 17372
imp 1697 16794
all 17374
all 17375
spec 17376 290 2307
spec 17373 5 17377
spec 17308 1 17378
spec 92 1628 2307
mp 17250 17379 17380
mp 16813 17381 2307
mp 16373 17382 2307
mp 17120 2307 2307
intro 17384
intro 17385
mp 17246 17383 17386
intro 17387
dne 17388
mp 17120 17232 17389
mp 16287 2307 17390
= 1642 1704
imp 17392 89
all 17393
imp 17394 89
+ 1709 262
= 127 17396
imp 17397 89
all 17398
imp 17399 89
imp 17400 89
imp 17395 17401
imp 17402 89
= 1629 17289
imp 17404 89
all 17405
imp 17406 89
+ 17294 290
= 278 17408
imp 17409 89
all 17410
imp 17411 89
imp 17412 89
imp 17407 17413
imp 17414 89
= 7 17289
imp 17416 89
all 17417
imp 17418 89
+ 17294 5
= 278 17420
imp 17421 89
all 17422
imp 17423 89
imp 17424 89
imp 17419 17425
imp 17426 89
imp 17427 13141
imp 17415 17428
= 169 17353
imp 17430 89
all 17431
imp 17432 89
+ 17358 17
= 255 17434
imp 17435 89
all 17436
imp 17437 89
imp 17438 89
imp 17433 17439
imp 17440 89
= 7 17353
imp 17442 89
all 17443
imp 17444 89
+ 17358 5
= 255 17446
imp 17447 89
all 17448
imp 17449 89
imp 17450 89
imp 17445 17451
imp 17452 89
imp 17453 104
imp 17441 17454
all 17455
imp 16762 104
imp 271 17457
all 17458
all 17459
= 290 605
imp 17461 89
all 17462
imp 17463 89
imp 17464 89
imp 604 17465
imp 17466 89
imp 16635 104
imp 17467 17468
all 17469
all 17470
all 17471
spec 759 112 2307
spec 17472 17 17473
spec 17460 1628 17474
spec 17456 255 17475
spec 17429 6869 17476
mp 17403 17477 2307
mp 17244 2307 2307
intro 17479
intro 17480
mp 17246 17383 17481
intro 17482
dne 17483
mp 17244 17478 17484
mp 16288 17391 17485
intro 17486
mp 16291 17105 17487
intro 17488
mp 16294 16419 17489
intro 17490
mp 16417 16418 17491
intro 17492
mp 16406 2307 17493
intro 17494
gen 17495
mp 16375 16392 17496
intro 17497
dne 17498
mp 16361 2307 17499
intro 17500
gen 17501
mp 16317 16347 17502
intro 17503
dne 17504
intro 17505
mp 1211 2307 2307
intro 17507
intro 17508
mp 1213 2307 17509
intro 17510
dne 17511
mp 1211 17506 17512
intro 17513
mp 1199 2307 2307
intro 17515
intro 17516
mp 1213 2307 17517
intro 17518
dne 17519
mp 1199 17514 17520
intro 17521
mp 1214 2307 2307
intro 17523
intro 17524
mp 1216 2307 17525
intro 17526
dne 17527
mp 1214 17522 17528
intro 17529
mp 999 2307 2307
intro 17531
intro 17532
mp 1216 2307 17533
intro 17534
dne 17535
mp 999 17530 17536
intro 17537
mp 1217 2307 2307
intro 17539
intro 17540
mp 1219 2307 17541
intro 17542
dne 17543
mp 1217 17538 17544
intro 17545
mp 248 2307 2307
intro 17547
intro 17548
mp 1219 2307 17549
intro 17550
dne 17551
mp 248 17546 17552
intro 17553
mp 1220 2307 2307
intro 17555
intro 17556
mp 1222 2307 17557
intro 17558
dne 17559
mp 1220 17554 17560
intro 17561
mp 232 2307 2307
intro 17563
intro 17564
mp 1222 2307 17565
intro 17566
dne 17567
mp 232 17562 17568
intro 17569
mp 1223 17570 2307
mp 16300 2307 17571
intro 17572
gen 17573
mp 1225 2307 17574
intro 17575
dne 17576
mp 16286 2307 17577
intro 17578
gen 17579
mp 1228 2307 17580
intro 17581
dne 17582
mp 16273 2307 17583
intro 17584
gen 17585
mp 1231 2307 17586
intro 17587
dne 17588
mp 16272 2307 17589
intro 17590
gen 17591
mp 1234 2307 17592
intro 17593
dne 17594
intro 17595
gen 17596
gen 17597
gen 17598
gen 17599
gen 17600
mp 1363 16235 17601
intro 17602
+ 5 70
= 9360 17604
imp 17605 89
all 17606
imp 17607 89
spec 1183 0 2307
* 5 0
+ 1 17610
= 17611 17611
spec 17606 0 2307
refl 17611
law 17614
mp 17612 17613 17615
intro 17616
mp 17608 17609 17617
intro 17618
gen 17619
gen 17620
mp 1187 17603 17621
intro 17622
= 5 0
imp 17624 89
imp 2850 17625
imp 17626 89
imp 2613 89
= 112 0
imp 17629 89
imp 2653 17630
imp 17631 89
= 278 51
= 127 0
imp 17634 89
imp 17633 17635
imp 17636 89
s 6077
= 1642 17638
imp 17639 89
all 17640
imp 17641 89
* 1 17638
+ 17643 262
= 278 17644
imp 17645 89
all 17646
imp 17647 89
imp 17648 89
imp 17642 17649
imp 17650 89
= 7 17638
imp 17652 89
all 17653
imp 17654 89
+ 17643 5
= 278 17656
imp 17657 89
all 17658
imp 17659 89
imp 17660 89
imp 17655 17661
imp 17662 89
= 255 1
imp 17663 17664
imp 17651 17665
= 169 16710
imp 17667 89
all 17668
imp 17669 89
+ 16715 17
= 255 17671
imp 17672 89
all 17673
imp 17674 89
imp 17675 89
imp 17670 17676
imp 17677 89
= 7 16710
imp 17679 89
all 17680
imp 17681 89
+ 16715 5
= 255 17683
imp 17684 89
all 17685
imp 17686 89
imp 17687 89
imp 17682 17688
imp 17689 89
imp 17690 104
imp 17678 17691
all 17692
spec 17460 0 17474
spec 17693 278 17694
spec 17666 51 17695
mp 1132 17696 2307
mp 232 17697 2307
mp 17633 2307 17698
s 13997
= 934 17700
imp 17701 89
all 17702
imp 17703 89
* 1 17700
+ 17705 255
= 112 17706
imp 17707 89
all 17708
imp 17709 89
imp 17710 89
imp 17704 17711
imp 17712 89
= 7 17700
imp 17714 89
all 17715
imp 17716 89
+ 17705 5
= 112 17718
imp 17719 89
all 17720
imp 17721 89
imp 17722 89
imp 17717 17723
imp 17724 89
= 278 1
imp 17725 17726
imp 17713 17727
= 169 219
imp 17729 89
all 17730
imp 17731 89
+ 224 17
= 127 17733
imp 17734 89
all 17735
imp 17736 89
imp 17737 89
imp 17732 17738
imp 17739 89
= 7 219
imp 17741 89
all 17742
imp 17743 89
+ 224 5
= 127 17745
imp 17746 89
all 17747
imp 17748 89
imp 17749 89
imp 17744 17750
imp 17751 89
imp 17752 104
imp 17740 17753
all 17754
= 255 605
imp 17756 89
all 17757
imp 17758 89
imp 17759 89
imp 604 17760
imp 17761 89
= 255 280
imp 17763 89
all 17764
imp 17765 89
imp 17766 89
imp 277 17767
imp 17768 89
imp 17769 104
imp 17762 17770
all 17771
all 17772
all 17773
spec 759 5 2307
spec 17774 1 17775
spec 757 0 17776
spec 17755 127 17777
spec 17728 0 17778
mp 1144 17779 2307
mp 248 17780 2307
mp 17634 17699 17781
intro 17782
intro 17783
mp 1144 2307 2307
intro 17785
intro 17786
mp 1146 2307 17787
intro 17788
dne 17789
mp 1144 17784 17790
intro 17791
mp 1132 2307 2307
intro 17793
intro 17794
mp 1146 2307 17795
intro 17796
dne 17797
mp 1132 17792 17798
intro 17799
mp 1147 2307 2307
intro 17801
intro 17802
mp 1149 2307 17803
intro 17804
dne 17805
mp 1147 17800 17806
intro 17807
mp 1120 2307 2307
intro 17809
intro 17810
mp 1149 2307 17811
intro 17812
dne 17813
mp 1120 17808 17814
intro 17815
mp 1150 2307 2307
intro 17817
intro 17818
mp 1152 2307 17819
intro 17820
dne 17821
mp 1150 17816 17822
intro 17823
mp 1152 2307 17549
intro 17825
dne 17826
mp 248 17824 17827
intro 17828
mp 1153 2307 2307
intro 17830
intro 17831
mp 1155 2307 17832
intro 17833
dne 17834
mp 1153 17829 17835
intro 17836
mp 1155 2307 17565
intro 17838
dne 17839
mp 232 17837 17840
intro 17841
mp 1156 17842 2307
mp 17637 2307 17843
intro 17844
gen 17845
mp 1158 2307 17846
intro 17847
dne 17848
mp 17632 2307 17849
intro 17850
gen 17851
mp 1161 2307 17852
intro 17853
dne 17854
mp 17628 2307 17855
intro 17856
gen 17857
mp 1164 2307 17858
intro 17859
dne 17860
mp 17627 2307 17861
intro 17862
gen 17863
mp 1167 2307 17864
intro 17865
dne 17866
intro 17867
gen 17868
gen 17869
gen 17870
gen 17871
mp 1176 17623 17872
intro 17873
imp 1235 89
all 17875
imp 17876 89
imp 17877 89
all 17878
imp 17879 89
imp 1075 17880
all 17881
imp 1168 89
all 17883
imp 17884 89
imp 17885 89
all 17886
imp 17887 89
ind 1075
+ 13142 2575
s 17890
+ 17891 1
= 17892 297
imp 17893 89
all 17894
imp 17895 89
+ 302 17890
= 262 17897
imp 17898 89
all 17899
imp 17900 89
imp 17901 89
imp 17896 17902
imp 17903 89
+ 17 6865
s 17905
+ 17906 1
= 17907 316
imp 17908 89
all 17909
imp 17910 89
+ 321 17905
= 278 17912
imp 17913 89
all 17914
imp 17915 89
imp 17916 89
imp 17911 17917
imp 17918 89
imp 17919 89
imp 17904 17920
imp 17921 89
imp 287 17922
imp 271 17923
imp 254 17924
all 17925
all 17926
all 17927
imp 232 1145
imp 17929 89
imp 17930 89
imp 17928 17931
imp 17932 89
imp 17933 89
imp 248 17934
imp 17935 89
imp 17936 89
imp 232 17937
imp 17938 89
imp 17939 89
all 17940
imp 17941 89
imp 17942 89
all 17943
imp 17944 89
imp 17945 89
all 17946
imp 17947 89
imp 17948 89
all 17949
imp 17950 89
imp 17951 89
all 17952
imp 17953 89
spec 17886 51 2307
spec 17952 0 2307
+ 13142 291
s 17957
+ 17958 1
= 17959 297
imp 17960 89
all 17961
imp 17962 89
+ 302 17957
= 262 17964
imp 17965 89
all 17966
imp 17967 89
imp 17968 89
imp 17963 17969
imp 17970 89
imp 17971 17920
imp 17972 89
imp 287 17973
imp 271 17974
imp 254 17975
all 17976
all 17977
all 17978
imp 17979 342
imp 17980 89
imp 17981 89
imp 248 17982
imp 17983 89
imp 17984 89
imp 232 17985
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
imp 17996 89
all 17997
imp 17998 89
spec 363 5 2307
spec 17999 1 18000
mp 362 17956 18001
intro 18002
mp 17954 17955 18003
intro 18004
mp 17888 17889 18005
imp 13426 1574
all 18007
all 18008
all 18009
= 934 13432
imp 18011 89
all 18012
imp 18013 89
+ 13437 255
= 127 18015
imp 18016 89
all 18017
imp 18018 89
imp 18019 89
imp 18014 18020
imp 18021 89
imp 18022 13461
imp 18023 89
imp 18024 89
imp 18010 18025
imp 18026 89
imp 18027 89
imp 248 18028
imp 18029 89
imp 18030 89
imp 232 18031
imp 18032 89
imp 18033 89
all 18034
imp 18035 89
imp 18036 89
all 18037
imp 18038 89
imp 18039 89
all 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
all 18049
imp 18050 89
imp 1756 89
all 18052
imp 18053 89
imp 18054 89
all 18055
imp 18056 89
s 9795
+ 18058 1
= 18059 13432
imp 18060 89
all 18061
imp 18062 89
+ 13437 9795
= 127 18064
imp 18065 89
all 18066
imp 18067 89
imp 18068 89
imp 18063 18069
imp 18070 89
imp 18071 13461
imp 18072 89
imp 18073 89
imp 18010 18074
imp 18075 89
imp 18076 89
imp 248 18077
imp 18078 89
imp 18079 89
imp 232 18080
imp 18081 89
imp 18082 89
all 18083
imp 18084 89
imp 18085 89
all 18086
imp 18087 89
imp 18088 89
all 18089
imp 18090 89
imp 18091 89
all 18092
imp 18093 89
imp 18094 89
all 18095
imp 18096 89
* 5 127
+ 18098 386
spec 18055 18099 2307
+ 5 15408
spec 18095 18101 2307
= 250 891
imp 18103 89
all 18104
imp 18105 89
imp 18106 1574
all 18107
all 18108
all 18109
* 1628 112
s 18111
= 1642 18112
imp 18113 89
all 18114
imp 18115 89
* 1 18112
+ 18117 262
= 127 18118
imp 18119 89
all 18120
imp 18121 89
imp 18122 89
imp 18116 18123
imp 18124 89
* 1628 5
s 18126
= 951 18127
imp 18128 89
all 18129
imp 18130 89
* 1 18127
+ 18132 278
= 17 18133
imp 18134 89
all 18135
imp 18136 89
imp 18137 89
imp 18131 18138
imp 18139 89
imp 18140 89
imp 18125 18141
imp 18142 89
imp 18143 89
imp 18110 18144
imp 18145 89
imp 18146 89
imp 248 18147
imp 18148 89
imp 18149 89
imp 232 18150
imp 18151 89
imp 18152 89
all 18153
imp 18154 89
imp 18155 89
all 18156
imp 18157 89
imp 18158 89
all 18159
imp 18160 89
imp 18161 89
all 18162
imp 18163 89
+ 9793 10213
s 18165
+ 18166 1
= 18167 13432
imp 18168 89
all 18169
imp 18170 89
+ 13437 18165
= 127 18172
imp 18173 89
all 18174
imp 18175 89
imp 18176 89
imp 18171 18177
imp 18178 89
+ 262 9459
s 18180
+ 18181 1
= 18182 13447
imp 18183 89
all 18184
imp 18185 89
+ 13452 18180
= 17 18187
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
imp 18186 18192
imp 18193 89
imp 18194 89
imp 18179 18195
imp 18196 89
imp 18197 89
imp 18010 18198
imp 18199 89
imp 18200 89
imp 248 18201
imp 18202 89
imp 18203 89
imp 232 18204
imp 18205 89
imp 18206 89
all 18207
imp 18208 89
imp 18209 89
all 18210
imp 18211 89
imp 18212 89
all 18213
imp 18214 89
imp 18215 89
all 18216
imp 18217 89
imp 18164 18218
* 884 278
+ 9472 18220
s 18221
+ 18222 1
= 18223 1704
imp 18224 89
all 18225
imp 18226 89
+ 1709 18221
= 127 18228
imp 18229 89
all 18230
imp 18231 89
imp 18232 89
imp 18227 18233
imp 18234 89
+ 255 13875
s 18236
+ 18237 1
= 18238 1719
imp 18239 89
all 18240
imp 18241 89
+ 1724 18236
= 17 18243
imp 18244 89
all 18245
imp 18246 89
imp 18247 89
imp 18242 18248
imp 18249 89
imp 18250 89
imp 18235 18251
imp 18252 89
imp 18253 89
imp 1701 18254
imp 18255 89
imp 18256 89
imp 248 18257
imp 18258 89
imp 18259 89
imp 232 18260
imp 18261 89
imp 18262 89
all 18263
imp 18264 89
imp 18265 89
all 18266
imp 18267 89
imp 18268 89
all 18269
imp 18270 89
imp 18271 89
all 18272
imp 18273 89
imp 1338 18274
all 18275
imp 888 2238
all 18277
all 18278
all 18279
imp 18280 970
imp 18281 89
imp 18282 89
imp 248 18283
imp 18284 89
imp 18285 89
imp 232 18286
imp 18287 89
imp 18288 89
all 18289
imp 18290 89
imp 18291 89
all 18292
imp 18293 89
imp 18294 89
all 18295
imp 18296 89
imp 18297 89
all 18298
imp 18299 89
* 891 278
+ 13898 18301
s 18302
+ 18303 1
= 18304 1007
imp 18305 89
all 18306
imp 18307 89
+ 1012 18302
= 127 18309
imp 18310 89
all 18311
imp 18312 89
imp 18313 89
imp 18308 18314
imp 18315 89
* 278 889
+ 255 18317
s 18318
+ 18319 1
= 18320 1026
imp 18321 89
all 18322
imp 18323 89
+ 1031 18318
= 17 18325
imp 18326 89
all 18327
imp 18328 89
imp 18329 89
imp 18324 18330
imp 18331 89
imp 18332 89
imp 18316 18333
imp 18334 89
imp 18335 89
imp 6718 18336
imp 18337 89
imp 18338 89
imp 248 18339
imp 18340 89
imp 18341 89
imp 232 18342
imp 18343 89
imp 18344 89
all 18345
imp 18346 89
imp 18347 89
all 18348
imp 18349 89
imp 18350 89
all 18351
imp 18352 89
imp 18353 89
all 18354
imp 18355 89
imp 18300 18356
all 18357
all 18358
imp 888 6797
all 18360
all 18361
all 18362
imp 18363 970
imp 18364 89
imp 18365 89
imp 248 18366
imp 18367 89
imp 18368 89
imp 232 18369
imp 18370 89
imp 18371 89
all 18372
imp 18373 89
imp 18374 89
all 18375
imp 18376 89
imp 18377 89
all 18378
imp 18379 89
imp 18380 89
all 18381
imp 18382 89
* 255 1242
+ 18384 1001
s 18385
+ 18386 1
= 18387 1007
imp 18388 89
all 18389
imp 18390 89
+ 1012 18385
= 127 18392
imp 18393 89
all 18394
imp 18395 89
imp 18396 89
imp 18391 18397
imp 18398 89
* 278 1242
+ 255 18400
s 18401
+ 18402 1
= 18403 1026
imp 18404 89
all 18405
imp 18406 89
+ 1031 18401
= 17 18408
imp 18409 89
all 18410
imp 18411 89
imp 18412 89
imp 18407 18413
imp 18414 89
imp 18415 89
imp 18399 18416
imp 18417 89
imp 18418 89
imp 6801 18419
imp 18420 89
imp 18421 89
imp 248 18422
imp 18423 89
imp 18424 89
imp 232 18425
imp 18426 89
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
all 18431
imp 18432 89
imp 18433 89
all 18434
imp 18435 89
imp 18436 89
all 18437
imp 18438 89
imp 18383 18439
all 18440
all 18441
all 18442
spec 1068 127 2307
spec 18443 112 18444
spec 18359 17 18445
spec 18276 5 18446
spec 18219 1 18447
mp 990 18448 2307
mp 1063 18102 18449
intro 18450
mp 18097 18100 18451
intro 18452
mp 18057 2307 18453
intro 18454
gen 18455
mp 1071 2307 18456
intro 18457
dne 18458
mp 18051 2307 18459
intro 18460
gen 18461
mp 1074 2307 18462
intro 18463
dne 18464
intro 18465
gen 18466
mp 17882 18006 18467
gen 18468
gen 18469
mp 1078 17874 18470
intro 18471
s 9798
+ 18473 1
= 18474 13447
imp 18475 89
all 18476
imp 18477 89
+ 13452 9798
= 17 18479
imp 18480 89
all 18481
imp 18482 89
imp 18483 89
imp 18478 18484
imp 18485 89
imp 18486 89
imp 18071 18487
imp 18488 89
imp 18489 89
imp 18010 18490
imp 18491 89
imp 18492 89
imp 248 18493
imp 18494 89
imp 18495 89
imp 232 18496
imp 18497 89
imp 18498 89
all 18499
imp 18500 89
imp 18501 89
all 18502
imp 18503 89
imp 18504 89
all 18505
imp 18506 89
imp 18507 89
all 18508
imp 18509 89
* 884 262
+ 9903 18511
s 18512
+ 18513 1
= 18514 1704
imp 18515 89
all 18516
imp 18517 89
+ 1709 18512
= 127 18519
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
imp 18518 18524
imp 18525 89
* 262 891
+ 290 18527
s 18528
+ 18529 1
= 18530 1719
imp 18531 89
all 18532
imp 18533 89
+ 1724 18528
= 17 18535
imp 18536 89
all 18537
imp 18538 89
imp 18539 89
imp 18534 18540
imp 18541 89
imp 18542 89
imp 18526 18543
imp 18544 89
imp 18545 89
imp 1701 18546
imp 18547 89
imp 18548 89
imp 248 18549
imp 18550 89
imp 18551 89
imp 232 18552
imp 18553 89
imp 18554 89
all 18555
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
* 288 889
* 891 290
+ 18567 18568
s 18569
+ 18570 1
= 18571 3133
imp 18572 89
all 18573
imp 18574 89
+ 3138 18569
= 127 18576
imp 18577 89
all 18578
imp 18579 89
imp 18580 89
imp 18575 18581
imp 18582 89
* 290 889
+ 288 18584
s 18585
+ 18586 1
= 18587 3148
imp 18588 89
all 18589
imp 18590 89
+ 3153 18585
= 17 18592
imp 18593 89
all 18594
imp 18595 89
imp 18596 89
imp 18591 18597
imp 18598 89
imp 18599 89
imp 18583 18600
imp 18601 89
imp 18602 89
imp 6557 18603
imp 18604 89
imp 18605 89
imp 248 18606
imp 18607 89
imp 18608 89
imp 232 18609
imp 18610 89
imp 18611 89
all 18612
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
* 884 1242
* 889 288
+ 18624 18625
s 18626
+ 18627 1
= 18628 1923
imp 18629 89
all 18630
imp 18631 89
+ 1928 18626
= 127 18633
imp 18634 89
all 18635
imp 18636 89
imp 18637 89
imp 18632 18638
imp 18639 89
* 288 1242
+ 884 18641
s 18642
+ 18643 1
= 18644 1938
imp 18645 89
all 18646
imp 18647 89
+ 1943 18642
= 17 18649
imp 18650 89
all 18651
imp 18652 89
imp 18653 89
imp 18648 18654
imp 18655 89
imp 18656 89
imp 18640 18657
imp 18658 89
imp 18659 89
imp 1920 18660
imp 18661 89
imp 18662 89
imp 248 18663
imp 18664 89
imp 18665 89
imp 232 18666
imp 18667 89
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
all 18672
imp 18673 89
imp 18674 89
all 18675
imp 18676 89
imp 18677 89
all 18678
imp 18679 89
= 18514 1719
imp 18681 89
all 18682
imp 18683 89
+ 1724 18512
= 17 18685
imp 18686 89
all 18687
imp 18688 89
imp 18689 89
imp 18684 18690
imp 18691 89
= 169 1856
imp 18693 89
all 18694
imp 18695 89
imp 18696 827
all 18697
all 18698
imp 18699 89
imp 18692 18700
imp 18701 89
imp 18702 89
all 18703
imp 18704 89
imp 18705 89
all 18706
= 250 3148
imp 18708 89
all 18709
imp 18710 89
+ 3153 112
= 17 18712
imp 18713 89
all 18714
imp 18715 89
imp 18716 89
imp 18711 18717
imp 18718 89
= 169 1693
imp 18720 89
all 18721
imp 18722 89
imp 858 472
imp 18723 18724
all 18725
all 18726
imp 18727 89
imp 18719 18728
imp 18729 89
imp 18730 89
all 18731
imp 18732 89
imp 18733 89
all 18734
imp 18735 89
* 168 288
s 18737
= 7 18738
imp 18739 89
all 18740
imp 18741 89
* 1 18738
+ 18743 5
= 884 18744
imp 18745 89
all 18746
imp 18747 89
imp 18748 89
imp 18742 18749
imp 18750 89
imp 18751 472
imp 811 18752
all 18753
all 18754
imp 18755 89
imp 807 18756
imp 18757 89
imp 18758 89
all 18759
imp 18760 89
imp 18761 89
all 18762
imp 18763 89
all 18764
= 891 819
imp 18766 89
all 18767
imp 18768 89
imp 18769 89
imp 817 18770
imp 18771 89
imp 18772 472
imp 811 18773
all 18774
all 18775
imp 18776 89
imp 807 18777
imp 18778 89
imp 18779 89
all 18780
imp 18781 89
imp 18782 89
all 18783
imp 18784 89
all 18785
all 18786
spec 842 112 2307
spec 18787 17 18788
spec 18765 933 18789
spec 18736 9661 18790
* 891 1240
* 1242 884
+ 18792 18793
s 18794
+ 18795 1
= 18796 3825
imp 18797 89
all 18798
imp 18799 89
+ 3830 18794
= 127 18801
imp 18802 89
all 18803
imp 18804 89
imp 18805 89
imp 18800 18806
imp 18807 89
* 884 1240
+ 891 18809
s 18810
+ 18811 1
= 18812 3840
imp 18813 89
all 18814
imp 18815 89
+ 3845 18810
= 17 18817
imp 18818 89
all 18819
imp 18820 89
imp 18821 89
imp 18816 18822
imp 18823 89
imp 18824 89
imp 18808 18825
imp 18826 89
imp 18827 89
imp 7629 18828
imp 18829 89
imp 18830 89
imp 248 18831
imp 18832 89
imp 18833 89
imp 232 18834
imp 18835 89
imp 18836 89
all 18837
imp 18838 89
imp 18839 89
all 18840
imp 18841 89
imp 18842 89
all 18843
imp 18844 89
imp 18845 89
all 18846
imp 18847 89
* 889 1813
* 1240 891
+ 18849 18850
s 18851
+ 18852 1
= 18853 3960
imp 18854 89
all 18855
imp 18856 89
+ 3965 18851
= 127 18858
imp 18859 89
all 18860
imp 18861 89
imp 18862 89
imp 18857 18863
imp 18864 89
* 891 1813
+ 889 18866
s 18867
+ 18868 1
= 18869 3975
imp 18870 89
all 18871
imp 18872 89
+ 3980 18867
= 17 18874
imp 18875 89
all 18876
imp 18877 89
imp 18878 89
imp 18873 18879
imp 18880 89
imp 18881 89
imp 18865 18882
imp 18883 89
imp 18884 89
imp 7409 18885
imp 18886 89
imp 18887 89
imp 248 18888
imp 18889 89
imp 18890 89
imp 232 18891
imp 18892 89
imp 18893 89
all 18894
imp 18895 89
imp 18896 89
all 18897
imp 18898 89
imp 18899 89
all 18900
imp 18901 89
imp 18902 89
all 18903
imp 18904 89
= 169 3122
imp 18906 89
all 18907
imp 18908 89
imp 18909 827
all 18910
all 18911
imp 18912 89
imp 18656 18913
imp 18914 89
imp 18915 89
all 18916
imp 18917 89
imp 18918 89
all 18919
= 250 3840
imp 18921 89
all 18922
imp 18923 89
+ 3845 112
= 17 18925
imp 18926 89
all 18927
imp 18928 89
imp 18929 89
imp 18924 18930
imp 18931 89
= 169 1912
imp 18933 89
all 18934
imp 18935 89
imp 18936 18724
all 18937
all 18938
imp 18939 89
imp 18932 18940
imp 18941 89
imp 18942 89
all 18943
imp 18944 89
imp 18945 89
all 18946
imp 18947 89
spec 18765 1628 18789
spec 18948 9798 18949
* 1242 1811
* 1813 889
+ 18951 18952
s 18953
+ 18954 1
= 18955 7925
imp 18956 89
all 18957
imp 18958 89
+ 7930 18953
= 127 18960
imp 18961 89
all 18962
imp 18963 89
imp 18964 89
imp 18959 18965
imp 18966 89
* 889 1811
+ 1242 18968
s 18969
+ 18970 1
= 18971 7940
imp 18972 89
all 18973
imp 18974 89
+ 7945 18969
= 17 18976
imp 18977 89
all 18978
imp 18979 89
imp 18980 89
imp 18975 18981
imp 18982 89
imp 18983 89
imp 18967 18984
imp 18985 89
imp 18986 89
imp 7923 18987
imp 18988 89
imp 18989 89
imp 248 18990
imp 18991 89
imp 18992 89
imp 232 18993
imp 18994 89
imp 18995 89
all 18996
imp 18997 89
imp 18998 89
all 18999
imp 19000 89
imp 19001 89
all 19002
imp 19003 89
imp 19004 89
all 19005
imp 19006 89
* 1240 2138
* 1811 1242
+ 19008 19009
s 19010
+ 19011 1
= 19012 8095
imp 19013 89
all 19014
imp 19015 89
+ 8100 19010
= 127 19017
imp 19018 89
all 19019
imp 19020 89
imp 19021 89
imp 19016 19022
imp 19023 89
* 1242 2138
+ 1240 19025
s 19026
+ 19027 1
= 19028 8110
imp 19029 89
all 19030
imp 19031 89
+ 8115 19026
= 17 19033
imp 19034 89
all 19035
imp 19036 89
imp 19037 89
imp 19032 19038
imp 19039 89
imp 19040 89
imp 19024 19041
imp 19042 89
imp 19043 89
imp 8093 19044
imp 19045 89
imp 19046 89
imp 248 19047
imp 19048 89
imp 19049 89
imp 232 19050
imp 19051 89
imp 19052 89
all 19053
imp 19054 89
imp 19055 89
all 19056
imp 19057 89
imp 19058 89
all 19059
imp 19060 89
imp 19061 89
all 19062
imp 19063 89
= 262 225
imp 19065 89
all 19066
imp 19067 89
imp 19068 89
imp 223 19069
imp 19070 89
= 884 264
imp 19072 89
all 19073
imp 19074 89
imp 19075 89
imp 261 19076
imp 19077 89
= 884 3041
imp 19079 89
all 19080
imp 19081 89
imp 19082 89
imp 3040 19083
imp 19084 89
imp 19085 2755
imp 19086 89
imp 287 19087
imp 19078 19088
imp 7919 19089
all 19090
all 19091
all 19092
= 262 18960
imp 19094 89
all 19095
imp 19096 89
imp 19097 89
imp 18959 19098
imp 19099 89
imp 19100 18984
imp 19101 89
imp 19102 89
imp 19093 19103
imp 19104 89
imp 19105 89
imp 248 19106
imp 19107 89
imp 19108 89
imp 19071 19109
imp 19110 89
imp 19111 89
all 19112
imp 19113 89
imp 19114 89
all 19115
imp 19116 89
imp 19117 89
all 19118
imp 19119 89
spec 19062 112 2307
= 2662 16764
imp 19122 89
all 19123
imp 19124 89
+ 16769 2660
= 288 19126
imp 19127 89
all 19128
imp 19129 89
imp 19130 89
imp 19125 19131
imp 19132 89
imp 19133 2691
imp 19134 89
imp 287 19135
imp 16750 19136
imp 3953 19137
all 19138
all 19139
all 19140
* 3958 278
s 19142
= 18853 19143
imp 19144 89
all 19145
imp 19146 89
* 1 19143
+ 19148 18851
= 255 19149
imp 19150 89
all 19151
imp 19152 89
imp 19153 89
imp 19147 19154
imp 19155 89
imp 19156 18882
imp 19157 89
imp 19158 89
imp 19141 19159
imp 19160 89
imp 19161 89
imp 248 19162
imp 19163 89
imp 19164 89
imp 16723 19165
imp 19166 89
imp 19167 89
all 19168
imp 19169 89
imp 19170 89
all 19171
imp 19172 89
spec 19118 17 2307
= 217 17638
imp 19175 89
all 19176
imp 19177 89
+ 17643 51
= 278 19179
imp 19180 89
all 19181
imp 19182 89
imp 19183 89
imp 19178 19184
imp 19185 89
= 112 241
imp 19187 89
all 19188
imp 19189 89
imp 19190 89
imp 239 19191
imp 19192 89
* 249 262
s 19194
= 169 19195
imp 19196 89
all 19197
imp 19198 89
* 1 19195
+ 19200 17
= 290 19201
imp 19202 89
all 19203
imp 19204 89
imp 19205 89
imp 19199 19206
imp 19207 89
* 295 262
s 19209
= 2143 19210
imp 19211 89
all 19212
imp 19213 89
* 1 19210
+ 19215 2141
= 290 19216
imp 19217 89
all 19218
imp 19219 89
imp 19220 89
imp 19214 19221
imp 19222 89
= 255 2164
imp 19224 89
all 19225
imp 19226 89
imp 19227 89
imp 2163 19228
imp 19229 89
imp 19230 89
imp 19223 19231
imp 19232 89
imp 17769 19233
imp 19208 19234
imp 3818 19235
all 19236
all 19237
all 19238
* 3823 127
s 19240
= 18796 19241
imp 19242 89
all 19243
imp 19244 89
* 1 19241
+ 19246 18794
= 278 19247
imp 19248 89
all 19249
imp 19250 89
imp 19251 89
imp 19245 19252
imp 19253 89
= 112 18817
imp 19255 89
all 19256
imp 19257 89
imp 19258 89
imp 18816 19259
imp 19260 89
imp 19261 89
imp 19254 19262
imp 19263 89
imp 19264 89
imp 19239 19265
imp 19266 89
imp 19267 89
imp 19193 19268
imp 19269 89
imp 19270 89
imp 19186 19271
imp 19272 89
imp 19273 89
all 19274
imp 19275 89
spec 19171 5 2307
spec 19274 1 2307
= 233 1856
imp 19279 89
all 19280
imp 19281 89
= 233 1693
imp 19283 89
all 19284
imp 19285 89
s 8899
= 7 19287
imp 19288 89
all 19289
imp 19290 89
* 1 19287
+ 19292 5
= 288 19293
imp 19294 89
all 19295
imp 19296 89
imp 19297 89
imp 19291 19298
imp 19299 89
imp 19300 17663
imp 19286 19301
imp 18751 16330
imp 18909 19303
all 19304
spec 19305 0 2307
spec 19302 51 19306
spec 368 884 2307
mp 19282 19307 19308
mp 16508 19309 2307
mp 232 2307 19310
= 233 16710
imp 19312 89
all 19313
imp 19314 89
+ 16715 0
= 255 19316
imp 19317 89
all 19318
imp 19319 89
imp 19320 89
imp 19315 19321
imp 19322 89
= 7 16593
imp 19324 89
all 19325
imp 19326 89
+ 16598 5
= 262 19328
imp 19329 89
all 19330
imp 19331 89
imp 19332 89
imp 19327 19333
imp 19334 89
imp 19335 17725
imp 19286 19336
spec 18911 0 2307
spec 19337 0 19338
mp 19282 19339 19308
mp 19323 19340 2307
mp 248 2307 19341
= 17 1242
imp 19343 89
+ 295 1
= 19345 1912
imp 19346 89
all 19347
imp 19348 89
+ 5746 1
= 19350 3814
imp 19351 89
all 19352
imp 19353 89
* 5746 891
s 19355
= 7 19356
imp 19357 89
all 19358
imp 19359 89
* 1 19356
+ 19361 5
= 889 19362
imp 19363 89
all 19364
imp 19365 89
imp 19366 89
imp 19360 19367
imp 19368 89
= 7 16885
imp 19370 89
all 19371
imp 19372 89
+ 16890 5
= 290 19374
imp 19375 89
all 19376
imp 19377 89
imp 19378 89
imp 19373 19379
imp 19380 89
imp 19369 19381
imp 19354 19382
+ 2218 4250
= 169 3949
imp 19385 89
all 19386
imp 19387 89
* 168 889
s 19389
= 7 19390
imp 19391 89
all 19392
imp 19393 89
* 1 19390
+ 19395 5
= 1242 19396
imp 19397 89
all 19398
imp 19399 89
imp 19400 89
imp 19394 19401
imp 19402 89
imp 19403 858
imp 19388 19404
all 19405
spec 19406 168 2307
spec 19383 19384 19407
= 19350 6
imp 19409 89
all 19410
imp 19411 89
imp 17058 19412
spec 175 168 2307
spec 19413 1242 19414
mp 1810 19415 2307
mp 19349 19408 19416
= 1833 16764
imp 19418 89
all 19419
imp 19420 89
+ 16769 1831
= 288 19422
imp 19423 89
all 19424
imp 19425 89
imp 19426 89
imp 19421 19427
imp 19428 89
imp 19429 89
imp 16538 19430
= 703 1813
imp 19432 89
all 19433
imp 19434 89
* 702 891
s 19436
= 250 19437
imp 19438 89
all 19439
imp 19440 89
* 1 19437
+ 19442 112
= 889 19443
imp 19444 89
all 19445
imp 19446 89
imp 19447 89
imp 19441 19448
imp 19449 89
= 7 16833
imp 19451 89
all 19452
imp 19453 89
+ 16838 5
= 884 19455
imp 19456 89
all 19457
imp 19458 89
imp 19459 89
imp 19454 19460
imp 19461 89
* 112 2138
+ 19463 2140
s 19464
+ 19465 1
= 19466 19356
imp 19467 89
all 19468
imp 19469 89
+ 19361 19464
= 889 19471
imp 19472 89
all 19473
imp 19474 89
imp 19475 89
imp 19470 19476
imp 19477 89
+ 112 2156
s 19479
+ 19480 1
= 19481 16867
imp 19482 89
all 19483
imp 19484 89
+ 16872 19479
= 884 19486
imp 19487 89
all 19488
imp 19489 89
imp 19490 89
imp 19485 19491
imp 19492 89
imp 19493 89
imp 19478 19494
imp 19495 89
imp 19462 19496
imp 19450 19497
imp 19435 19498
= 951 1811
imp 19500 89
all 19501
imp 19502 89
* 704 889
s 19504
= 169 19505
imp 19506 89
all 19507
imp 19508 89
* 1 19505
+ 19510 17
= 1242 19511
imp 19512 89
all 19513
imp 19514 89
imp 19515 89
imp 19509 19516
imp 19517 89
= 7 16910
imp 19519 89
all 19520
imp 19521 89
+ 16915 5
= 891 19523
imp 19524 89
all 19525
imp 19526 89
imp 19527 89
imp 19522 19528
imp 19529 89
* 6893 889
s 19531
= 2662 19532
imp 19533 89
all 19534
imp 19535 89
* 1 19532
+ 19537 2660
= 1242 19538
imp 19539 89
all 19540
imp 19541 89
imp 19542 89
imp 19536 19543
imp 19544 89
= 2678 16940
imp 19546 89
all 19547
imp 19548 89
+ 16945 2676
= 891 19550
imp 19551 89
all 19552
imp 19553 89
imp 19554 89
imp 19549 19555
imp 19556 89
imp 19557 89
imp 19545 19558
imp 19559 89
imp 19530 19560
imp 19518 19561
imp 19503 19562
all 19563
* 249 1242
s 19565
= 169 19566
imp 19567 89
all 19568
imp 19569 89
* 1 19566
+ 19571 17
= 1240 19572
imp 19573 89
all 19574
imp 19575 89
imp 19576 89
imp 19570 19577
imp 19578 89
= 7 16977
imp 19580 89
all 19581
imp 19582 89
+ 16982 5
= 889 19584
imp 19585 89
all 19586
imp 19587 89
imp 19588 89
imp 19583 19589
imp 19590 89
* 295 1242
s 19592
= 3036 19593
imp 19594 89
all 19595
imp 19596 89
* 1 19593
+ 19598 3034
= 1240 19599
imp 19600 89
all 19601
imp 19602 89
imp 19603 89
imp 19597 19604
imp 19605 89
= 2742 17004
imp 19607 89
all 19608
imp 19609 89
+ 17009 2740
= 889 19611
imp 19612 89
all 19613
imp 19614 89
imp 19615 89
imp 19610 19616
imp 19617 89
imp 19618 89
imp 19606 19619
imp 19620 89
imp 19591 19621
imp 19579 19622
imp 3881 19623
all 19624
all 19625
spec 19626 17 2307
spec 19564 5 19627
spec 19499 1 19628
mp 1810 19629 2307
all 19406
= 169 4905
imp 19632 89
all 19633
imp 19634 89
* 168 1242
s 19636
= 7 19637
imp 19638 89
all 19639
imp 19640 89
* 1 19637
+ 19642 5
= 1240 19643
imp 19644 89
all 19645
imp 19646 89
imp 19647 89
imp 19641 19648
imp 19649 89
imp 19650 18751
imp 19635 19651
all 19652
all 19653
= 703 3814
imp 19655 89
all 19656
imp 19657 89
= 7 19437
imp 19659 89
all 19660
imp 19661 89
+ 19442 5
= 889 19663
imp 19664 89
all 19665
imp 19666 89
imp 19667 89
imp 19662 19668
imp 19669 89
imp 16861 19670
imp 19658 19671
imp 19654 19672
= 169 8085
imp 19674 89
all 19675
imp 19676 89
* 168 1240
s 19678
= 7 19679
imp 19680 89
all 19681
imp 19682 89
* 1 19679
+ 19684 5
= 1813 19685
imp 19686 89
all 19687
imp 19688 89
imp 19689 89
imp 19683 19690
imp 19691 89
* 168 884
s 19693
= 7 19694
imp 19695 89
all 19696
imp 19697 89
* 1 19694
+ 19699 5
= 891 19700
imp 19701 89
all 19702
imp 19703 89
imp 19704 89
imp 19698 19705
imp 19706 89
imp 19692 19707
imp 19677 19708
all 19709
all 19710
imp 858 19403
imp 19388 19712
imp 19711 19713
all 19714
* 168 1813
s 19716
= 7 19717
imp 19718 89
all 19719
imp 19720 89
* 1 19717
+ 19722 5
= 1811 19723
imp 19724 89
all 19725
imp 19726 89
imp 19727 89
imp 19721 19728
imp 19729 89
* 168 891
s 19731
= 7 19732
imp 19733 89
all 19734
imp 19735 89
* 1 19732
+ 19737 5
= 889 19738
imp 19739 89
all 19740
imp 19741 89
imp 19742 89
imp 19736 19743
imp 19744 89
imp 19730 19745
imp 654 19746
all 19747
all 19748
imp 18751 19650
imp 866 19750
imp 19749 19751
all 19752
all 19753
* 168 1811
s 19755
= 7 19756
imp 19757 89
all 19758
imp 19759 89
* 1 19756
+ 19761 5
= 2138 19762
imp 19763 89
all 19764
imp 19765 89
imp 19766 89
imp 19760 19767
imp 19768 89
= 1242 662
imp 19770 89
all 19771
imp 19772 89
imp 19773 89
imp 660 19774
imp 19775 89
imp 19769 19776
imp 654 19777
all 19778
all 19779
= 891 772
imp 19781 89
all 19782
imp 19783 89
imp 19784 89
imp 770 19785
imp 19786 89
imp 19787 19692
imp 866 19788
imp 19780 19789
all 19790
all 19791
all 19792
* 168 2138
s 19794
= 7 19795
imp 19796 89
all 19797
imp 19798 89
* 1 19795
+ 19800 5
= 2657 19801
imp 19802 89
all 19803
imp 19804 89
imp 19805 89
imp 19799 19806
imp 19807 89
imp 19808 669
imp 654 19809
all 19810
all 19811
imp 873 19730
imp 866 19813
imp 19812 19814
all 19815
all 19816
all 19817
all 19818
= 2722 851
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
imp 849 19824
imp 19825 89
imp 19826 669
imp 654 19827
all 19828
all 19829
= 2138 662
imp 19831 89
all 19832
imp 19833 89
imp 19834 89
imp 660 19835
imp 19836 89
imp 873 19837
imp 866 19838
imp 19830 19839
all 19840
all 19841
all 19842
all 19843
all 19844
spec 882 884 2307
spec 19845 288 19846
spec 19819 255 19847
spec 19793 278 19848
spec 19754 3122 19849
spec 19715 17 19850
spec 19673 5 19851
mp 19631 19852 2307
mp 1916 19853 2307
mp 271 19854 2307
mp 16523 19630 19855
imp 19707 669
imp 19388 19857
all 19858
all 19859
imp 19745 826
imp 19635 19861
all 19862
all 19863
* 702 278
s 19865
= 7 19866
imp 19867 89
all 19868
imp 19869 89
* 1 19866
+ 19871 5
= 255 19872
imp 19873 89
all 19874
imp 19875 89
imp 19876 89
imp 19870 19877
imp 19878 89
imp 19879 19462
imp 19658 19880
imp 19864 19881
imp 19677 19404
all 19883
all 19884
imp 669 19707
imp 19388 19886
imp 19885 19887
all 19888
imp 654 19651
all 19890
all 19891
imp 826 19745
imp 866 19893
imp 19892 19894
all 19895
all 19896
= 891 662
imp 19898 89
all 19899
imp 19900 89
imp 19901 89
imp 660 19902
imp 19903 89
imp 19692 19904
imp 654 19905
all 19906
all 19907
= 288 772
imp 19909 89
all 19910
imp 19911 89
imp 19912 89
imp 770 19913
imp 19914 89
imp 19915 19403
imp 866 19916
imp 19908 19917
all 19918
all 19919
all 19920
imp 19730 669
imp 654 19922
all 19923
all 19924
imp 873 19650
imp 866 19926
imp 19925 19927
all 19928
all 19929
all 19930
all 19931
= 2138 851
imp 19933 89
all 19934
imp 19935 89
imp 19936 89
imp 849 19937
imp 19938 89
imp 19939 669
imp 654 19940
all 19941
all 19942
= 1813 662
imp 19944 89
all 19945
imp 19946 89
imp 19947 89
imp 660 19948
imp 19949 89
imp 873 19950
imp 866 19951
imp 19943 19952
all 19953
all 19954
all 19955
all 19956
all 19957
spec 882 290 2307
spec 19958 262 19959
spec 19932 127 19960
spec 19921 112 19961
spec 19897 3122 19962
spec 19889 17 19963
spec 19882 1 19964
mp 19860 19965 2307
mp 1916 19966 2307
mp 287 19967 2307
mp 17203 19856 19968
mp 16538 2307 2307
intro 19970
intro 19971
mp 19431 19969 19972
intro 19973
dne 19974
mp 16538 19417 19975
mp 1829 2307 19976
= 7 16867
imp 19978 89
all 19979
imp 19980 89
+ 16872 5
= 884 19982
imp 19983 89
all 19984
imp 19985 89
imp 19986 89
imp 19981 19987
imp 19988 89
* 5746 278
s 19990
= 7 19991
imp 19992 89
all 19993
imp 19994 89
* 1 19991
+ 19996 5
= 255 19997
imp 19998 89
all 19999
imp 20000 89
imp 20001 89
imp 19995 20002
imp 20003 89
imp 19989 20004
imp 19354 20005
spec 19859 168 2307
spec 20006 3695 20007
mp 19349 20008 19416
mp 19429 2307 2307
intro 20010
intro 20011
mp 19431 19969 20012
intro 20013
dne 20014
mp 19429 20009 20015
mp 1845 19977 20016
intro 20017
intro 20018
= 113 1240
imp 20020 89
all 20021
imp 20022 89
imp 13008 17058
imp 764 20024
spec 210 17 2307
spec 20025 1242 20026
= 703 6
imp 20028 89
all 20029
imp 20030 89
imp 20031 764
spec 400 17 2307
spec 20032 1242 20033
mp 1916 20034 2307
mp 20023 20027 20035
mp 19344 20036 2307
mp 1810 20019 20037
mp 1848 2307 20038
intro 20039
* 1811 17
+ 19463 20041
s 20042
+ 20043 1
s 6
* 20045 262
s 20046
= 20044 20047
imp 20048 89
all 20049
imp 20050 89
* 1 20047
+ 20052 20042
= 290 20053
imp 20054 89
all 20055
imp 20056 89
imp 20057 89
imp 20051 20058
imp 20059 89
+ 112 2139
s 20061
+ 20062 1
* 20045 278
s 20064
= 20063 20065
imp 20066 89
all 20067
imp 20068 89
* 1 20065
+ 20070 20061
= 255 20071
imp 20072 89
all 20073
imp 20074 89
imp 20075 89
imp 20069 20076
imp 20077 89
imp 20078 89
imp 20060 20079
imp 20080 89
subst 10037 17 1242 2307 10045
+ 2156 20041
s 20083
+ 20084 1
* 7666 262
s 20086
= 20085 20087
imp 20088 89
all 20089
imp 20090 89
* 1 20087
+ 20092 20083
= 290 20093
imp 20094 89
all 20095
imp 20096 89
imp 20097 89
imp 20091 20098
imp 20099 89
+ 5 2139
s 20101
+ 20102 1
* 7666 278
s 20104
= 20103 20105
imp 20106 89
all 20107
imp 20108 89
* 1 20105
+ 20110 20101
= 255 20111
imp 20112 89
all 20113
imp 20114 89
imp 20115 89
imp 20109 20116
imp 20117 89
imp 20118 89
imp 20100 20119
imp 20120 89
* 1912 255
s 20122
= 169 20123
imp 20124 89
all 20125
imp 20126 89
* 1 20123
+ 20128 17
= 262 20129
imp 20130 89
all 20131
imp 20132 89
imp 20133 89
imp 20127 20134
imp 20135 89
= 9806 20123
imp 20137 89
all 20138
imp 20139 89
+ 20128 1242
= 262 20141
imp 20142 89
all 20143
imp 20144 89
imp 20145 89
imp 20140 20146
imp 20147 89
+ 1912 1
* 3814 262
s 20150
= 20149 20151
imp 20152 89
all 20153
imp 20154 89
* 1 20151
+ 20156 1240
= 290 20157
imp 20158 89
all 20159
imp 20160 89
imp 20161 89
imp 20155 20162
imp 20163 89
= 7 20151
imp 20165 89
all 20166
imp 20167 89
+ 20156 5
= 290 20169
imp 20170 89
all 20171
imp 20172 89
imp 20173 89
imp 20168 20174
imp 20175 89
= 1242 1
imp 20176 20177
imp 20164 20178
* 3949 290
s 20180
= 169 20181
imp 20182 89
all 20183
imp 20184 89
* 1 20181
+ 20186 17
= 288 20187
imp 20188 89
all 20189
imp 20190 89
imp 20191 89
imp 20185 20192
imp 20193 89
= 7 20181
imp 20195 89
all 20196
imp 20197 89
+ 20186 5
= 288 20199
imp 20200 89
all 20201
imp 20202 89
imp 20203 89
imp 20198 20204
imp 20205 89
imp 20206 104
imp 20194 20207
all 20208
imp 17002 104
imp 16628 20210
all 20211
all 20212
= 891 605
imp 20214 89
all 20215
imp 20216 89
imp 20217 89
imp 604 20218
imp 20219 89
= 891 280
imp 20221 89
all 20222
imp 20223 89
imp 20224 89
imp 277 20225
imp 20226 89
imp 20227 104
imp 20220 20228
all 20229
all 20230
all 20231
spec 759 255 2307
spec 20232 278 20233
spec 20213 1242 20234
spec 20209 889 20235
spec 20179 5 20236
* 1912 884
s 20238
= 9806 20239
imp 20240 89
all 20241
imp 20242 89
* 1 20239
+ 20244 1242
= 891 20245
imp 20246 89
all 20247
imp 20248 89
imp 20249 89
imp 20243 20250
imp 20251 89
= 20149 1912
imp 20253 89
all 20254
imp 20255 89
+ 3814 1
= 20257 3814
imp 20258 89
all 20259
imp 20260 89
* 3814 891
s 20262
= 7 20263
imp 20264 89
all 20265
imp 20266 89
* 1 20263
+ 20268 5
= 889 20269
imp 20270 89
all 20271
imp 20272 89
imp 20273 89
imp 20267 20274
imp 20275 89
imp 20276 20176
imp 20261 20277
spec 19406 1242 2307
spec 20278 889 20279
spec 92 3122 2307
mp 20256 20280 20281
mp 20252 20282 2307
mp 20148 20237 20283
* 6 262
s 20285
= 250 20286
imp 20287 89
all 20288
imp 20289 89
* 1 20286
+ 20291 112
= 290 20292
imp 20293 89
all 20294
imp 20295 89
imp 20296 89
imp 20290 20297
imp 20298 89
subst 20299 17 1242 2307 2307
mp 20136 20284 20300
+ 19008 2140
s 20302
+ 20303 1
= 20304 20087
imp 20305 89
all 20306
imp 20307 89
+ 20092 20302
= 290 20309
imp 20310 89
all 20311
imp 20312 89
imp 20313 89
imp 20308 20314
imp 20315 89
+ 1240 2156
s 20317
+ 20318 1
= 20319 20105
imp 20320 89
all 20321
imp 20322 89
+ 20110 20317
= 255 20324
imp 20325 89
all 20326
imp 20327 89
imp 20328 89
imp 20323 20329
imp 20330 89
imp 20331 89
imp 20316 20332
imp 20333 89
* 1912 127
s 20335
= 7 20336
imp 20337 89
all 20338
imp 20339 89
* 1 20336
+ 20341 5
= 278 20342
imp 20343 89
all 20344
imp 20345 89
imp 20346 89
imp 20340 20347
imp 20348 89
= 9744 20336
imp 20350 89
all 20351
imp 20352 89
+ 20341 889
= 278 20354
imp 20355 89
all 20356
imp 20357 89
imp 20358 89
imp 20353 20359
imp 20360 89
* 3814 278
s 20362
= 9806 20363
imp 20364 89
all 20365
imp 20366 89
* 1 20363
+ 20368 1242
= 255 20369
imp 20370 89
all 20371
imp 20372 89
imp 20373 89
imp 20367 20374
imp 20375 89
= 7 20363
imp 20377 89
all 20378
imp 20379 89
+ 20368 5
= 255 20381
imp 20382 89
all 20383
imp 20384 89
imp 20385 89
imp 20380 20386
imp 20387 89
= 889 1
imp 20388 20389
imp 20376 20390
* 3949 255
s 20392
= 169 20393
imp 20394 89
all 20395
imp 20396 89
* 1 20393
+ 20398 17
= 262 20399
imp 20400 89
all 20401
imp 20402 89
imp 20403 89
imp 20397 20404
imp 20405 89
= 7 20393
imp 20407 89
all 20408
imp 20409 89
+ 20398 5
= 262 20411
imp 20412 89
all 20413
imp 20414 89
imp 20415 89
imp 20410 20416
imp 20417 89
imp 20418 104
imp 20406 20419
all 20420
= 7 19195
imp 20422 89
all 20423
imp 20424 89
+ 19200 5
= 290 20426
imp 20427 89
all 20428
imp 20429 89
imp 20430 89
imp 20425 20431
imp 20432 89
imp 20433 104
imp 19208 20434
all 20435
all 20436
= 288 605
imp 20438 89
all 20439
imp 20440 89
imp 20441 89
imp 604 20442
imp 20443 89
= 288 280
imp 20445 89
all 20446
imp 20447 89
imp 20448 89
imp 277 20449
imp 20450 89
imp 20451 104
imp 20444 20452
all 20453
all 20454
all 20455
spec 759 127 2307
spec 20456 112 20457
spec 20437 1242 20458
spec 20421 891 20459
spec 20391 1 20460
* 1912 290
s 20462
= 9744 20463
imp 20464 89
all 20465
imp 20466 89
* 1 20463
+ 20468 889
= 288 20469
imp 20470 89
all 20471
imp 20472 89
imp 20473 89
imp 20467 20474
imp 20475 89
* 3814 288
s 20477
= 7 20478
imp 20479 89
all 20480
imp 20481 89
* 1 20478
+ 20483 5
= 884 20484
imp 20485 89
all 20486
imp 20487 89
imp 20488 89
imp 20482 20489
imp 20490 89
imp 20491 20388
imp 20261 20492
spec 19859 1242 2307
spec 20493 891 20494
mp 20256 20495 20281
mp 20476 20496 2307
mp 20361 20461 20497
* 6 278
s 20499
= 169 20500
imp 20501 89
all 20502
imp 20503 89
* 1 20500
+ 20505 17
= 255 20506
imp 20507 89
all 20508
imp 20509 89
imp 20510 89
imp 20504 20511
imp 20512 89
subst 20513 17 1242 2307 2307
mp 20349 20498 20514
* 1976 127
s 20516
= 18971 20517
imp 20518 89
all 20519
imp 20520 89
* 1 20517
+ 20522 18969
= 278 20523
imp 20524 89
all 20525
imp 20526 89
imp 20527 89
imp 20521 20528
imp 20529 89
* 1976 255
s 20531
= 18955 20532
imp 20533 89
all 20534
imp 20535 89
* 1 20532
+ 20537 18953
= 262 20538
imp 20539 89
all 20540
imp 20541 89
imp 20542 89
imp 20536 20543
imp 20544 89
mp 20545 2307 2307
mp 20530 20546 2307
intro 20547
subst 20334 891 1 20515 20548
subst 20121 889 5 20301 20549
subst 20081 1242 17 20082 20550
mp 1848 2307 20551
intro 20552
mp 19344 20040 20553
intro 20554
dne 20555
intro 20556
intro 20557
intro 20558
gen 20559
gen 20560
gen 20561
mp 1920 2307 20562
mp 18640 2307 2307
mp 18656 20564 2307
intro 20565
mp 18659 20563 20566
intro 20567
mp 18662 19342 20568
intro 20569
mp 18665 19311 20570
intro 20571
mp 18668 19278 20572
intro 20573
mp 19276 19277 20574
intro 20575
mp 19173 19174 20576
intro 20577
mp 19120 19121 20578
intro 20579
intro 20580
mp 18912 2307 2307
intro 20582
intro 20583
mp 18914 2307 20584
intro 20585
dne 20586
mp 18912 20581 20587
intro 20588
mp 18656 2307 2307
intro 20590
intro 20591
mp 18914 2307 20592
intro 20593
dne 20594
mp 18656 20589 20595
intro 20596
mp 18915 20597 2307
mp 19064 2307 20598
intro 20599
gen 20600
mp 18917 2307 20601
intro 20602
dne 20603
mp 19007 2307 20604
intro 20605
gen 20606
mp 18920 18950 20607
intro 20608
dne 20609
intro 20610
mp 18699 2307 2307
intro 20612
intro 20613
mp 18701 2307 20614
intro 20615
dne 20616
mp 18699 20611 20617
intro 20618
mp 18692 2307 2307
intro 20620
intro 20621
mp 18701 2307 20622
intro 20623
dne 20624
mp 18692 20619 20625
intro 20626
mp 18702 20627 2307
mp 18905 2307 20628
intro 20629
gen 20630
mp 18704 2307 20631
intro 20632
dne 20633
mp 18848 2307 20634
intro 20635
gen 20636
mp 18707 18791 20637
intro 20638
dne 20639
intro 20640
mp 966 2307 2307
intro 20642
intro 20643
mp 968 2307 20644
intro 20645
dne 20646
mp 966 20641 20647
intro 20648
mp 950 2307 2307
intro 20650
intro 20651
mp 968 2307 20652
intro 20653
dne 20654
mp 950 20649 20655
intro 20656
mp 969 2307 2307
intro 20658
intro 20659
mp 971 2307 20660
intro 20661
dne 20662
mp 969 20657 20663
intro 20664
mp 932 2307 2307
intro 20666
intro 20667
mp 971 2307 20668
intro 20669
dne 20670
mp 932 20665 20671
intro 20672
mp 972 2307 2307
intro 20674
intro 20675
mp 974 2307 20676
intro 20677
dne 20678
mp 972 20673 20679
intro 20680
mp 974 2307 17549
intro 20682
dne 20683
mp 248 20681 20684
intro 20685
mp 975 2307 2307
intro 20687
intro 20688
mp 977 2307 20689
intro 20690
dne 20691
mp 975 20686 20692
intro 20693
mp 977 2307 17565
intro 20695
dne 20696
mp 232 20694 20697
intro 20698
mp 978 20699 2307
mp 18680 2307 20700
intro 20701
gen 20702
mp 980 2307 20703
intro 20704
dne 20705
mp 18623 2307 20706
intro 20707
gen 20708
mp 983 2307 20709
intro 20710
dne 20711
mp 18566 2307 20712
intro 20713
gen 20714
mp 986 2307 20715
intro 20716
dne 20717
mp 18510 2307 20718
intro 20719
gen 20720
mp 989 2307 20721
intro 20722
dne 20723
intro 20724
gen 20725
gen 20726
gen 20727
gen 20728
gen 20729
mp 1069 18472 20730
intro 20731
imp 20433 89
all 20733
imp 858 89
all 20735
imp 20736 89
= 884 465
imp 20738 89
all 20739
imp 20740 89
imp 20741 89
imp 454 20742
imp 20743 89
imp 20744 89
all 20745
imp 20746 89
all 20747
spec 482 255 2307
spec 20748 278 20749
spec 20737 5 20750
* 702 290
s 20752
= 7 20753
imp 20754 89
all 20755
imp 20756 89
* 1 20753
+ 20758 5
= 288 20759
imp 20760 89
all 20761
imp 20762 89
imp 20763 89
imp 20757 20764
imp 20765 89
= 169 530
imp 20767 89
all 20768
imp 20769 89
* 1 530
+ 20771 17
= 255 20772
imp 20773 89
all 20774
imp 20775 89
imp 20776 89
imp 20770 20777
imp 20778 89
= 7 530
imp 20780 89
all 20781
imp 20782 89
+ 20771 5
= 255 20784
imp 20785 89
all 20786
imp 20787 89
imp 20788 89
imp 20783 20789
imp 20790 89
* 702 255
s 20792
= 169 20793
imp 20794 89
all 20795
imp 20796 89
* 1 20793
+ 20798 17
= 262 20799
imp 20800 89
all 20801
imp 20802 89
imp 20803 89
imp 20797 20804
imp 20805 89
= 7 20793
imp 20807 89
all 20808
imp 20809 89
+ 20798 5
= 262 20811
imp 20812 89
all 20813
imp 20814 89
imp 20815 89
imp 20810 20816
imp 20817 89
imp 20818 104
imp 20806 20819
* 704 262
s 20821
= 169 20822
imp 20823 89
all 20824
imp 20825 89
* 1 20822
+ 20827 17
= 290 20828
imp 20829 89
all 20830
imp 20831 89
imp 20832 89
imp 20826 20833
imp 20834 89
= 7 20822
imp 20836 89
all 20837
imp 20838 89
+ 20827 5
= 290 20840
imp 20841 89
all 20842
imp 20843 89
imp 20844 89
imp 20839 20845
imp 20846 89
imp 20847 104
imp 20835 20848
all 20849
spec 17207 17 17228
spec 20850 1 20851
spec 20820 5 20852
= 250 127
imp 20854 89
all 20855
imp 20856 89
= 703 278
imp 20858 89
all 20859
imp 20860 89
imp 20766 20818
imp 20861 20862
imp 18751 826
imp 811 20864
all 20865
spec 20866 17 2307
spec 20863 1 20867
mp 20857 20868 2307
mp 20433 20869 2307
mp 20791 20853 20870
mp 20779 20871 2307
subst 20766 1 5 20872 2307
mp 19208 2307 20873
intro 20874
gen 20875
mp 20734 20751 20876
intro 20877
dne 20878
intro 20879
intro 20880
intro 20881
gen 20882
gen 20883
gen 20884
gen 20885
gen 20886
gen 20887
gen 20888
mp 883 20732 20889
intro 20890
imp 510 416
imp 377 20892
all 20893
+ 5358 1
= 20895 5
imp 20896 89
all 20897
imp 20898 89
imp 20899 89
imp 20894 20900
imp 20901 89
imp 20902 89
imp 377 20903
imp 20904 89
imp 20905 89
all 20906
+ 12133 1
= 20908 5
imp 20909 89
all 20910
imp 20911 89
imp 20912 89
imp 419 20913
imp 20914 89
imp 20915 89
imp 377 20916
imp 20917 89
imp 20918 89
all 20919
imp 20920 89
spec 429 113 2307
spec 20921 5 20922
* 704 5
s 20924
= 703 20925
imp 20926 89
all 20927
imp 20928 89
* 1 20925
+ 20930 127
= 17 20931
imp 20932 89
all 20933
imp 20934 89
imp 20935 89
imp 20929 20936
imp 20937 89
= 169 262
imp 20939 89
all 20940
imp 20941 89
imp 20942 18724
all 20943
all 20944
imp 20945 89
imp 20938 20946
imp 20947 89
imp 20948 89
all 20949
imp 20950 89
imp 20951 89
all 20952
imp 20953 89
imp 826 779
imp 811 20955
all 20956
all 20957
imp 20958 89
all 20959
= 11406 5
imp 20961 89
all 20962
imp 20963 89
= 8 278
imp 20965 89
all 20966
imp 20967 89
imp 20968 416
imp 377 20969
all 20970
= 10478 5
imp 20972 89
all 20973
imp 20974 89
imp 858 779
imp 20942 20976
all 20977
all 20978
imp 20979 89
all 20980
imp 20981 89
imp 20975 20982
imp 20971 20983
imp 377 20984
= 9026 5
imp 20986 89
all 20987
imp 20988 89
imp 18751 779
imp 654 20990
all 20991
all 20992
imp 20993 89
all 20994
imp 20995 89
imp 20989 20996
imp 419 20997
imp 377 20998
all 20999
= 9126 5
imp 21001 89
all 21002
imp 21003 89
imp 19904 779
imp 654 21005
all 21006
all 21007
imp 21008 89
all 21009
imp 21010 89
imp 21004 21011
imp 419 21012
imp 377 21013
all 21014
all 21015
spec 792 127 2307
spec 21016 112 21017
spec 21000 17 21018
spec 20985 1 21019
mp 377 21020 2307
mp 20894 21021 2307
= 11406 5358
imp 21023 89
all 21024
imp 21025 89
= 10478 12133
imp 21027 89
all 21028
imp 21029 89
imp 20912 20975
imp 21030 21031
= 9026 17
imp 21033 89
all 21034
imp 21035 89
imp 108 20989
imp 21036 21037
all 21038
spec 125 127 2307
spec 21039 14777 21040
spec 21032 1 21041
= 14777 14777
spec 21024 5 2307
refl 14777
law 21045
mp 21043 21044 21046
intro 21047
mp 21026 21042 21048
mp 20899 21049 2307
mp 20964 21022 21050
* 933 5
s 21052
= 951 21053
imp 21054 89
all 21055
imp 21056 89
* 1 21053
+ 21058 278
= 17 21059
imp 21060 89
all 21061
imp 21062 89
imp 21063 89
imp 21057 21064
imp 21065 89
= 169 290
imp 21067 89
all 21068
imp 21069 89
imp 21070 18752
all 21071
all 21072
imp 21073 89
imp 21066 21074
imp 21075 89
imp 21076 89
all 21077
imp 21078 89
imp 21079 89
all 21080
imp 21081 89
* 704 112
s 21083
= 703 21084
imp 21085 89
all 21086
imp 21087 89
* 1 21084
+ 21089 127
= 5 21090
imp 21091 89
all 21092
imp 21093 89
imp 21094 89
imp 21088 21095
imp 21096 89
= 127 16323
imp 21098 89
all 21099
imp 21100 89
imp 21101 89
imp 16321 21102
imp 21103 89
= 112 16323
imp 21105 89
all 21106
imp 21107 89
imp 21108 89
imp 16321 21109
imp 21110 89
imp 21104 21111
imp 20942 21112
all 21113
all 21114
imp 21115 89
imp 21097 21116
imp 21117 89
imp 21118 89
all 21119
imp 20968 562
imp 377 21121
all 21122
= 8 255
imp 21124 89
all 21125
imp 21126 89
imp 21127 640
imp 377 21128
all 21129
* 933 127
s 21131
= 169 21132
imp 21133 89
all 21134
imp 21135 89
* 1 21132
+ 21137 17
= 5 21138
imp 21139 89
all 21140
imp 21141 89
imp 21142 89
imp 21136 21143
imp 21144 89
= 278 662
imp 21146 89
all 21147
imp 21148 89
imp 21149 89
imp 660 21150
imp 21151 89
imp 21152 676
imp 21070 21153
all 21154
all 21155
imp 21156 89
imp 21145 21157
imp 21158 89
imp 21159 89
all 21160
imp 21161 89
imp 412 21162
imp 21130 21163
imp 636 21164
imp 412 514
imp 377 21166
all 21167
= 5 20772
imp 21169 89
all 21170
imp 21171 89
imp 21172 89
imp 20770 21173
imp 21174 89
= 255 819
imp 21176 89
all 21177
imp 21178 89
imp 21179 89
imp 817 21180
imp 21181 89
= 112 819
imp 21183 89
all 21184
imp 21185 89
imp 21186 89
imp 817 21187
imp 21188 89
imp 21182 21189
imp 654 21190
all 21191
all 21192
imp 21193 89
imp 21175 21194
imp 21195 89
imp 21196 89
all 21197
imp 21198 89
imp 510 21199
imp 21168 21200
imp 506 21201
all 21202
spec 692 1 2307
spec 691 5 21204
spec 21203 112 21205
spec 21165 17 21206
mp 373 21207 2307
mp 21123 21208 2307
= 20908 17
imp 21210 89
all 21211
imp 21212 89
= 113 12133
imp 21214 89
all 21215
imp 21216 89
= 128 12161
imp 21218 89
all 21219
imp 21220 89
+ 12161 1
= 21222 5
imp 21223 89
all 21224
imp 21225 89
imp 21226 764
imp 21221 21227
= 11406 17
imp 21229 89
all 21230
imp 21231 89
imp 108 20964
imp 21232 21233
all 21234
spec 125 17 2307
spec 21235 5358 21236
spec 21228 5 21237
= 15618 5358
spec 21215 278 2307
spec 15919 278 15920
mp 21239 21240 21241
intro 21242
mp 21217 21238 21243
mp 21213 21244 2307
mp 117 21209 21245
= 934 953
imp 21247 89
all 21248
imp 21249 89
+ 958 255
= 17 21251
imp 21252 89
all 21253
imp 21254 89
imp 21255 89
imp 21250 21256
imp 21257 89
= 169 288
imp 21259 89
all 21260
imp 21261 89
imp 19707 472
imp 21262 21263
all 21264
all 21265
imp 21266 89
imp 21258 21267
imp 21268 89
imp 21269 89
all 21270
imp 21271 89
imp 21272 89
all 21273
imp 21274 89
spec 21273 1 2307
imp 858 21111
imp 20942 21277
all 21278
all 21279
imp 21280 89
imp 21097 21281
imp 21282 89
spec 21077 17 2307
mp 21097 2307 2307
= 250 290
imp 21286 89
all 21287
imp 21288 89
= 278 16755
imp 21290 89
all 21291
imp 21292 89
imp 21293 89
imp 16754 21294
imp 21295 89
= 127 16755
imp 21297 89
all 21298
imp 21299 89
imp 21300 89
imp 16754 21301
imp 21302 89
imp 21296 21303
imp 21289 21304
= 278 819
imp 21306 89
all 21307
imp 21308 89
imp 21309 89
imp 817 21310
imp 21311 89
imp 21182 21312
imp 21262 21313
all 21314
spec 21315 5 2307
spec 21305 1 21316
mp 20942 21317 2307
imp 17002 21296
imp 21289 21319
imp 19707 21182
imp 21262 21321
all 21322
spec 21323 5 2307
spec 21320 1 21324
mp 20942 21325 2307
mp 858 21326 2307
mp 21104 21318 21327
intro 21328
intro 21329
gen 21330
gen 21331
mp 21280 21285 21332
intro 21333
mp 21283 21284 21334
intro 21335
mp 21079 21276 21336
intro 21337
intro 21338
mp 21115 2307 2307
intro 21340
intro 21341
mp 21117 2307 21342
intro 21343
dne 21344
mp 21115 21339 21345
intro 21346
intro 21285
intro 21348
mp 21117 2307 21349
intro 21350
dne 21351
mp 21097 21347 21352
intro 21353
mp 21118 21354 2307
mp 21275 2307 21355
intro 21356
gen 21357
mp 21120 21246 21358
intro 21359
dne 21360
mp 21082 2307 21361
intro 21362
gen 21363
mp 20960 21051 21364
intro 21365
dne 21366
intro 21367
mp 20899 2307 2307
intro 21369
intro 21370
mp 20901 2307 21371
intro 21372
dne 21373
mp 20899 21368 21374
intro 21375
mp 20894 2307 2307
intro 21377
intro 21378
mp 20901 2307 21379
intro 21380
dne 21381
mp 20894 21376 21382
intro 21383
mp 20902 2307 2307
intro 21385
intro 21386
mp 20904 2307 21387
intro 21388
dne 21389
mp 20902 21384 21390
intro 21391
mp 377 2307 2307
intro 21393
intro 21394
mp 20904 2307 21395
intro 21396
dne 21397
mp 377 21392 21398
intro 21399
mp 20905 21400 2307
mp 20954 2307 21401
intro 21402
gen 21403
mp 20907 20923 21404
intro 21405
dne 21406
gen 21407
gen 21408
gen 21409
gen 21410
mp 843 20891 21411
intro 21412
= 169 127
imp 21414 89
all 21415
imp 21416 89
imp 826 21111
imp 21417 21418
all 21419
all 21420
imp 21421 89
all 21422
imp 21423 89
imp 412 21424
all 21425
= 25 17
imp 21427 89
all 21428
imp 21429 89
spec 21425 5 2307
spec 92 5 2307
mp 21430 21431 21432
intro 21433
= 169 702
imp 21435 89
all 21436
imp 21437 89
imp 21438 21418
all 21439
all 21440
imp 21441 89
all 21442
imp 21443 89
imp 569 21444
imp 21425 21445
all 21446
= 2 17
imp 21448 89
all 21449
imp 21450 89
= 169 0
imp 21452 89
all 21453
imp 21454 89
imp 21455 780
all 21456
all 21457
imp 21458 89
all 21459
imp 21460 89
imp 21451 21461
ind 21425
= 0 465
imp 21464 89
all 21465
imp 21466 89
imp 21467 89
imp 454 21468
imp 21469 89
imp 16330 21470
imp 21455 21471
all 21472
all 21473
spec 21459 0 2307
= 169 17
imp 21476 89
all 21477
imp 21478 89
spec 181 5 2307
= 250 5
imp 21481 89
all 21482
imp 21483 89
imp 97 21484
imp 254 21485
= 703 17
imp 21487 89
all 21488
imp 21489 89
imp 108 17058
imp 21490 21491
all 21492
spec 125 6 2307
spec 21493 0 21494
spec 21486 5 21495
mp 21455 21496 2307
spec 97 5 2307
mp 21451 21497 21498
mp 21479 21480 21499
intro 21500
dne 21501
intro 21502
intro 21503
gen 21504
gen 21505
mp 21474 21475 21506
intro 21507
intro 21508
mp 21462 21463 21509
mp 412 2307 2307
= 169 704
imp 21512 89
all 21513
imp 21514 89
imp 858 676
imp 21515 21516
all 21517
all 21518
imp 21519 89
all 21520
imp 21521 89
imp 16762 89
all 21523
imp 826 89
all 21525
imp 21526 89
= 288 465
imp 21528 89
all 21529
imp 21530 89
imp 21531 89
imp 454 21532
imp 21533 89
imp 21534 89
all 21535
imp 21536 89
all 21537
spec 482 278 2307
spec 21538 127 21539
spec 21527 5 21540
= 169 933
imp 21542 89
all 21543
imp 21544 89
imp 18751 21189
imp 21545 21546
all 21547
all 21548
imp 21549 89
all 21550
imp 21551 89
= 169 19866
imp 21553 89
all 21554
imp 21555 89
+ 19871 17
= 5 21557
imp 21558 89
all 21559
imp 21560 89
imp 21561 89
imp 21556 21562
imp 21563 89
imp 21312 21189
imp 811 21565
all 21566
all 21567
imp 21568 89
imp 21564 21569
imp 21570 89
imp 21571 89
all 21572
= 233 278
imp 21574 89
all 21575
imp 21576 89
= 59 255
imp 21578 89
all 21579
imp 21580 89
imp 20968 21581
imp 377 21582
all 21583
* 704 255
s 21585
= 169 21586
imp 21587 89
all 21588
imp 21589 89
* 1 21586
+ 21591 17
= 5 21592
imp 21593 89
all 21594
imp 21595 89
imp 21596 89
imp 21590 21597
imp 21598 89
= 255 851
imp 21600 89
all 21601
imp 21602 89
imp 21603 89
imp 849 21604
imp 21605 89
= 112 851
imp 21607 89
all 21608
imp 21609 89
imp 21610 89
imp 849 21611
imp 21612 89
imp 21606 21613
imp 20942 21614
all 21615
all 21616
imp 21617 89
imp 21599 21618
imp 21619 89
imp 21620 89
all 21621
imp 21622 89
imp 20968 21623
imp 21584 21624
imp 21577 21625
= 233 255
imp 21627 89
all 21628
imp 21629 89
= 59 262
imp 21631 89
all 21632
imp 21633 89
imp 412 21634
imp 377 21635
all 21636
= 5 19201
imp 21638 89
all 21639
imp 21640 89
imp 21641 89
imp 19199 21642
imp 21643 89
= 262 18744
imp 21645 89
all 21646
imp 21647 89
imp 21648 89
imp 18742 21649
imp 21650 89
= 112 18744
imp 21652 89
all 21653
imp 21654 89
imp 21655 89
imp 18742 21656
imp 21657 89
imp 21651 21658
imp 654 21659
all 21660
all 21661
imp 21662 89
imp 21644 21663
imp 21664 89
imp 21665 89
all 21666
imp 21667 89
imp 21127 21668
imp 21637 21669
imp 21630 21670
all 21671
= 290 662
imp 21673 89
all 21674
imp 21675 89
imp 21676 89
imp 660 21677
imp 21678 89
imp 21679 676
imp 654 21680
all 21681
all 21682
imp 21683 89
imp 650 21684
imp 21685 89
imp 21686 89
all 21687
imp 21688 89
imp 412 21689
imp 643 21690
imp 636 21691
all 21692
all 21693
spec 692 5 2307
spec 21694 112 21695
spec 21672 17 21696
spec 21626 1 21697
mp 506 21698 2307
= 8 262
imp 21700 89
all 21701
imp 21702 89
imp 21703 21581
imp 377 21704
spec 21705 1 2307
mp 377 21706 2307
= 128 255
imp 21708 89
all 21709
imp 21710 89
= 25 278
imp 21712 89
all 21713
imp 21714 89
imp 20964 108
imp 21715 21716
spec 125 1 2307
spec 124 112 21718
spec 21717 278 21719
mp 510 21720 2307
mp 21711 21721 2307
mp 21127 21707 21722
intro 21723
intro 21724
gen 21725
mp 517 21699 21726
= 9026 127
imp 21728 89
all 21729
imp 21730 89
= 25 290
imp 21732 89
all 21733
imp 21734 89
imp 21004 108
imp 21735 21736
spec 124 255 21718
spec 21737 112 21738
= 8 290
imp 21740 89
all 21741
imp 21742 89
imp 16861 21743
= 8 288
imp 21745 89
all 21746
imp 21747 89
imp 858 21748
all 21749
= 8 884
imp 21751 89
all 21752
imp 21753 89
imp 20744 21754
all 21755
all 21756
spec 697 255 2307
spec 21757 278 21758
spec 21750 17 21759
spec 21744 1 21760
mp 16762 21761 2307
mp 21703 21739 21762
mp 21731 21763 2307
mp 510 21727 21764
= 169 935
imp 21766 89
all 21767
imp 21768 89
imp 19707 21613
imp 21769 21770
all 21771
all 21772
imp 21773 89
all 21774
imp 21775 89
spec 21774 1 2307
imp 12336 89
= 250 262
imp 21779 89
all 21780
imp 21781 89
= 255 17196
imp 21783 89
all 21784
imp 21785 89
imp 21786 89
imp 17195 21787
imp 21788 89
= 127 17196
imp 21790 89
all 21791
imp 21792 89
imp 21793 89
imp 17195 21794
imp 21795 89
imp 21789 21796
imp 21782 21797
= 278 18744
imp 21799 89
all 21800
imp 21801 89
imp 21802 89
imp 18742 21803
imp 21804 89
imp 21651 21805
imp 21070 21806
all 21807
spec 21808 5 2307
spec 21798 1 21809
mp 811 21810 2307
= 7 16510
imp 21812 89
all 21813
imp 21814 89
+ 16515 5
= 891 21816
imp 21817 89
all 21818
imp 21819 89
imp 21820 89
imp 21815 21821
imp 21822 89
imp 21823 21789
imp 21782 21824
imp 19745 21651
imp 21070 21826
all 21827
spec 21828 5 2307
spec 21825 1 21829
mp 811 21830 2307
mp 18751 21831 2307
mp 21312 21811 21832
intro 21833
= 25 255
imp 21835 89
all 21836
imp 21837 89
imp 1681 21484
imp 121 21839
spec 210 5 2307
spec 21840 278 21841
= 250 6
imp 21843 89
all 21844
imp 21845 89
imp 21846 121
spec 400 5 2307
spec 21847 278 21848
mp 21545 21849 2307
mp 21838 21842 21850
mp 21778 21851 2307
mp 811 21834 21852
mp 21189 2307 21853
intro 21854
* 6 290
s 21856
= 169 21857
imp 21858 89
all 21859
imp 21860 89
* 1 21857
+ 21862 17
= 127 21863
imp 21864 89
all 21865
imp 21866 89
imp 21867 89
imp 21861 21868
imp 21869 89
subst 2810 5 278 2307 2934
* 933 288
s 21872
= 7 21873
imp 21874 89
all 21875
imp 21876 89
* 1 21873
+ 21878 5
= 884 21879
imp 21880 89
all 21881
imp 21882 89
imp 21883 89
imp 21877 21884
imp 21885 89
* 935 290
s 21887
= 7 21888
imp 21889 89
all 21890
imp 21891 89
* 1 21888
+ 21893 5
= 127 21894
imp 21895 89
all 21896
imp 21897 89
imp 21898 89
imp 21892 21899
imp 21900 89
= 703 21873
imp 21902 89
all 21903
imp 21904 89
+ 21878 127
= 884 21906
imp 21907 89
all 21908
imp 21909 89
imp 21910 89
imp 21905 21911
imp 21912 89
* 935 884
s 21914
= 951 21915
imp 21916 89
all 21917
imp 21918 89
* 1 21915
+ 21920 278
= 891 21921
imp 21922 89
all 21923
imp 21924 89
imp 21925 89
imp 21919 21926
imp 21927 89
= 7 21915
imp 21929 89
all 21930
imp 21931 89
+ 21920 5
= 891 21933
imp 21934 89
all 21935
imp 21936 89
imp 21937 89
imp 21932 21938
imp 21939 89
imp 21940 12333
imp 21928 21941
* 1628 891
s 21943
= 169 21944
imp 21945 89
all 21946
imp 21947 89
* 1 21944
+ 21949 17
= 889 21950
imp 21951 89
all 21952
imp 21953 89
imp 21954 89
imp 21948 21955
imp 21956 89
= 7 21944
imp 21958 89
all 21959
imp 21960 89
+ 21949 5
= 889 21962
imp 21963 89
all 21964
imp 21965 89
imp 21966 89
imp 21961 21967
imp 21968 89
imp 21969 104
imp 21957 21970
all 21971
* 249 889
s 21973
= 169 21974
imp 21975 89
all 21976
imp 21977 89
* 1 21974
+ 21979 17
= 1242 21980
imp 21981 89
all 21982
imp 21983 89
imp 21984 89
imp 21978 21985
imp 21986 89
= 7 21974
imp 21988 89
all 21989
imp 21990 89
+ 21979 5
= 1242 21992
imp 21993 89
all 21994
imp 21995 89
imp 21996 89
imp 21991 21997
imp 21998 89
imp 21999 104
imp 21987 22000
all 22001
all 22002
= 1240 605
imp 22004 89
all 22005
imp 22006 89
imp 22007 89
imp 604 22008
imp 22009 89
= 1240 280
imp 22011 89
all 22012
imp 22013 89
imp 22014 89
imp 277 22015
imp 22016 89
imp 22017 104
imp 22010 22018
all 22019
all 22020
all 22021
spec 759 288 2307
spec 22022 290 22023
spec 22003 278 22024
spec 21972 112 22025
spec 21942 1 22026
mp 21913 22027 2307
mp 21886 22028 2307
subst 21901 112 1 22029 2307
intro 22030
* 6 884
s 22032
= 169 22033
imp 22034 89
all 22035
imp 22036 89
* 1 22033
+ 22038 17
= 891 22039
imp 22040 89
all 22041
imp 22042 89
imp 22043 89
imp 22037 22044
imp 22045 89
subst 4140 278 5 21871 4142
subst 22046 5 278 22047 2307
mp 21886 22031 22048
subst 21870 278 5 21871 22049
mp 21189 2307 22050
intro 22051
mp 21778 21855 22052
intro 22053
dne 22054
intro 22055
intro 22056
gen 22057
gen 22058
mp 21549 21777 22059
intro 22060
intro 22061
mp 21568 2307 2307
intro 22063
intro 22064
mp 21570 2307 22065
intro 22066
dne 22067
mp 21568 22062 22068
intro 22069
mp 21564 2307 2307
intro 22071
intro 22072
mp 21570 2307 22073
intro 22074
dne 22075
mp 21564 22070 22076
intro 22077
mp 21571 22078 2307
mp 21776 2307 22079
intro 22080
gen 22081
mp 21573 21765 22082
intro 22083
dne 22084
mp 21552 2307 22085
intro 22086
gen 22087
mp 21524 21541 22088
intro 22089
dne 22090
mp 21522 2307 22091
intro 22092
gen 22093
mp 21423 21511 22094
intro 22095
dne 22096
intro 22097
= 25 168
imp 22099 89
all 22100
imp 22101 89
imp 186 108
imp 22102 22103
spec 124 193 21718
spec 22104 17 22105
spec 102 1 2307
mp 102 22106 22107
mp 569 22108 2307
mp 412 22098 22109
intro 22110
intro 22111
gen 22112
mp 21447 21510 22113
mp 21426 21434 22114
intro 22115
intro 22116
intro 22117
gen 22118
gen 22119
gen 22120
gen 22121
mp 793 21413 22122
intro 22123
+ 613 5
= 22125 278
imp 22126 89
all 22127
imp 22128 89
imp 22129 89
imp 277 22130
imp 22131 89
+ 613 17
= 22133 278
imp 22134 89
all 22135
imp 22136 89
imp 22137 89
imp 604 22138
imp 22139 89
= 250 19866
imp 22141 89
all 22142
imp 22143 89
* 19866 1
+ 22145 112
= 22146 255
imp 22147 89
all 22148
imp 22149 89
imp 22150 89
imp 22144 22151
imp 22152 89
+ 22145 5
= 22154 255
imp 22155 89
all 22156
imp 22157 89
imp 22158 89
imp 19870 22159
imp 22160 89
imp 22161 1680
imp 22153 22162
* 21586 1
+ 22164 17
= 22165 262
imp 22166 89
all 22167
imp 22168 89
imp 22169 89
imp 21590 22170
imp 22171 89
= 7 21586
imp 22173 89
all 22174
imp 22175 89
+ 22164 5
= 22177 262
imp 22178 89
all 22179
imp 22180 89
imp 22181 89
imp 22176 22182
imp 22183 89
imp 22184 104
imp 22172 22185
all 22186
= 728 290
imp 22188 89
all 22189
imp 22190 89
imp 22191 89
imp 727 22192
imp 22193 89
= 436 290
imp 22195 89
all 22196
imp 22197 89
imp 22198 89
imp 434 22199
imp 22200 89
imp 22201 104
imp 22194 22202
all 22203
all 22204
spec 747 127 2307
spec 22205 449 22206
spec 22187 5 22207
spec 22163 1 22208
imp 19879 22161
* 656 1
+ 22211 5
= 22212 262
imp 22213 89
all 22214
imp 22215 89
imp 22216 89
imp 660 22217
imp 22218 89
imp 669 22219
all 22220
= 290 465
imp 22222 89
all 22223
imp 22224 89
imp 22225 89
imp 454 22226
imp 22227 89
= 456 290
imp 22229 89
all 22230
imp 22231 89
imp 22232 89
imp 454 22233
imp 22234 89
imp 22228 22235
all 22236
all 22237
spec 752 127 2307
spec 22238 112 22239
spec 22221 17 22240
spec 22210 5 22241
mp 612 22242 2307
mp 22140 22209 22243
spec 22210 1 22241
mp 287 22245 2307
mp 22132 22244 22246
intro 22247
intro 22248
gen 22249
gen 22250
gen 22251
gen 22252
gen 22253
mp 760 22124 22254
intro 22255
mp 454 2307 2307
intro 22257
intro 22258
mp 471 2307 22259
intro 22260
dne 22261
mp 454 2307 22262
mp 469 2307 2307
intro 22264
intro 22265
mp 471 2307 22266
intro 22267
dne 22268
spec 22135 1 2307
* 273 5
+ 22271 17
= 22272 1
subst 5306 127 465 2307 5308
= 22272 42
= 613 279
spec 66 450 2307
spec 22276 1 22277
refl 456
law 22279
subst 22275 455 464 22278 22280
subst 22273 465 127 22274 22281
mp 457 22270 22282
intro 22283
mp 22137 2307 22284
intro 22285
gen 22286
mp 468 22269 22287
intro 22288
dne 22289
mp 460 22263 22290
intro 22291
intro 22292
gen 22293
gen 22294
gen 22295
gen 22296
mp 753 22256 22297
intro 22298
imp 714 89
all 22300
= 112 17
+ 709 17
= 710 22303
= 2044 8046
= 127 112
imp 22305 22306
= 11182 13
imp 22308 13013
all 22309
spec 46 112 2307
spec 22310 17 22311
spec 22307 709 22312
* 704 17
+ 22314 127
= 22315 1
* 704 1
+ 22317 112
+ 22314 112
= 22318 22319
imp 412 1680
imp 121 22321
spec 214 5 2307
spec 22322 1 22323
= 250 704
imp 22325 89
all 22326
imp 22327 89
= 703 933
imp 22329 89
all 22330
imp 22331 89
+ 20924 112
= 22333 255
+ 22317 127
= 22335 255
imp 22336 204
imp 22334 22337
imp 22332 22338
= 951 935
imp 22340 89
all 22341
imp 22342 89
+ 21052 127
= 22344 262
* 933 1
+ 22346 278
= 22347 262
imp 22348 204
imp 22345 22349
imp 22343 22350
all 22351
= 934 1628
imp 22353 89
all 22354
imp 22355 89
+ 952 278
= 22357 290
* 935 1
+ 22359 17
= 22360 290
imp 22361 204
imp 22358 22362
imp 22356 22363
all 22364
all 22365
= 703 1284
imp 22367 89
all 22368
imp 22369 89
+ 18126 112
= 22371 288
* 1628 1
+ 22373 17
= 22374 288
imp 22375 204
imp 22372 22376
imp 22370 22377
all 22378
all 22379
all 22380
= 710 884
= 713 884
imp 22383 204
imp 22382 22384
imp 708 22385
all 22386
all 22387
all 22388
all 22389
spec 722 278 2307
spec 22390 127 22391
spec 22381 17 22392
spec 22366 112 22393
spec 22352 1 22394
spec 22339 5 22395
mp 22328 22396 2307
mp 714 22397 2307
mp 711 22398 2307
mp 108 22324 22399
= 951 933
imp 22401 89
all 22402
imp 22403 89
= 22315 255
= 22318 255
imp 22406 412
imp 22405 22407
imp 22404 22408
= 934 935
imp 22410 89
all 22411
imp 22412 89
+ 21052 278
= 22414 262
+ 22346 127
= 22416 262
imp 22417 204
imp 22415 22418
imp 22413 22419
all 22420
= 1642 1628
imp 22422 89
all 22423
imp 22424 89
+ 952 255
= 22426 290
imp 22427 22362
imp 22425 22428
all 22429
all 22430
spec 22381 112 22392
spec 22431 17 22432
spec 22421 5 22433
spec 22409 1 22434
mp 708 22435 2307
mp 711 22436 2307
mp 714 22437 2307
mp 204 22400 22438
subst 2810 5 1 22439 2934
subst 3011 1 5 22440 3019
refl 22303
law 22442
subst 22320 5 1 22441 22443
= 1 22333
refl 713
law 22446
subst 22445 713 278 2307 22447
subst 17664 713 22303 22444 22448
subst 22316 278 22303 22449 2307
mp 22304 22313 22450
mp 22302 2307 22451
intro 22452
gen 22453
mp 22301 2307 22454
intro 22455
dne 22456
mp 37 2307 22457
intro 22458
gen 22459
mp 731 2307 22460
intro 22461
dne 22462
intro 22463
mp 739 2307 2307
intro 22465
intro 22466
mp 741 2307 22467
intro 22468
dne 22469
mp 739 22464 22470
intro 22471
mp 434 2307 2307
intro 22473
intro 22474
mp 741 2307 22475
intro 22476
dne 22477
mp 434 22472 22478
intro 22479
mp 742 22480 2307
intro 22481
mp 732 2307 2307
intro 22483
intro 22484
mp 734 2307 22485
intro 22486
dne 22487
mp 732 22482 22488
intro 22489
mp 727 2307 2307
intro 22491
intro 22492
mp 734 2307 22493
intro 22494
dne 22495
mp 727 22490 22496
intro 22497
mp 735 22498 2307
intro 22499
intro 22500
gen 22501
gen 22502
gen 22503
gen 22504
mp 748 22299 22505
intro 22506
s 22315
+ 22508 1
= 22509 22315
imp 22510 89
all 22511
imp 22512 89
spec 181 710 2307
+ 22333 1
= 22515 22315
imp 22516 89
all 22517
imp 22518 89
= 22509 22333
imp 22520 89
all 22521
imp 22522 89
* 933 112
+ 22524 278
s 22525
+ 22526 1
* 933 17
+ 22528 127
= 22527 22529
imp 22530 89
all 22531
imp 22532 89
+ 22529 1
= 22534 5
imp 22535 89
all 22536
imp 22537 89
= 22527 5
imp 22539 89
all 22540
imp 22541 89
imp 22538 22542
imp 22533 22543
* 935 127
+ 22545 255
s 22546
+ 22547 1
= 22548 17
imp 22549 89
all 22550
imp 22551 89
= 22548 5
imp 22553 89
all 22554
imp 22555 89
imp 108 22556
imp 22552 22557
all 22558
s 710
spec 125 22560 2307
spec 22559 713 22561
spec 22544 710 22562
+ 22314 704
+ 22564 1
= 22565 22333
imp 22566 89
all 22567
imp 22568 89
= 22509 22564
imp 22570 89
all 22571
imp 22572 89
+ 22524 933
= 22527 22574
imp 22575 89
all 22576
imp 22577 89
+ 22574 1
= 22579 5
imp 22580 89
all 22581
imp 22582 89
imp 22583 22542
imp 22578 22584
+ 709 702
spec 22559 22586 22561
spec 22585 713 22587
+ 22314 702
+ 22589 1
= 22590 22564
imp 22591 89
all 22592
imp 22593 89
= 22509 22589
imp 22595 89
all 22596
imp 22597 89
+ 22524 704
= 22527 22599
imp 22600 89
all 22601
imp 22602 89
+ 22599 1
= 22604 5
imp 22605 89
all 22606
imp 22607 89
imp 22608 22542
imp 22603 22609
+ 709 249
spec 22559 22611 22561
spec 22610 22586 22612
= 22560 22611
= 22508 1
imp 22615 22542
spec 110 22560 2307
spec 22616 22611 22617
= 1 22589
addS 709 112
law 22620
refl 22611
law 22622
subst 22619 22611 22560 22621 22623
mp 22614 22618 22624
mp 22598 22613 22625
+ 22314 1
= 22627 22314
imp 22628 89
all 22629
imp 22630 89
+ 22524 1
= 22632 22524
imp 22633 89
all 22634
imp 22635 89
+ 22524 5
= 22604 22637
imp 22638 89
all 22639
imp 22640 89
imp 17068 22641
imp 22636 22642
+ 22545 1
= 22644 22545
imp 22645 89
all 22646
imp 22647 89
+ 22545 17
+ 22649 1
+ 22545 5
= 22650 22651
imp 22652 89
all 22653
imp 22654 89
imp 108 22655
imp 22648 22656
all 22657
* 1628 278
+ 22659 1
= 22660 112
imp 22661 89
all 22662
imp 22663 89
+ 22659 17
+ 22665 1
= 22666 135
imp 22667 89
all 22668
imp 22669 89
imp 108 22670
imp 22664 22671
all 22672
all 22673
spec 144 709 2307
spec 22674 709 22675
spec 22658 249 22676
spec 22643 702 22677
spec 92 709 2307
mp 22631 22678 22679
mp 708 22680 2307
mp 22594 22626 22681
mp 22573 22588 22682
+ 20924 1
= 22684 22333
imp 22685 89
all 22686
imp 22687 89
= 22565 20924
imp 22689 89
all 22690
imp 22691 89
= 22579 22528
imp 22693 89
all 22694
imp 22695 89
+ 22528 1
= 22697 5
imp 22698 89
all 22699
imp 22700 89
imp 22701 22583
imp 22696 22702
+ 22545 935
+ 22704 1
= 22705 17
imp 22706 89
all 22707
imp 22708 89
= 22705 5
imp 22710 89
all 22711
imp 22712 89
imp 108 22713
imp 22709 22714
all 22715
spec 125 22586 2307
spec 22716 712 22717
spec 22703 713 22718
* 704 168
+ 22720 1
= 22721 20924
imp 22722 89
all 22723
imp 22724 89
= 22565 22720
imp 22726 89
all 22727
imp 22728 89
* 933 249
= 22579 22730
imp 22731 89
all 22732
imp 22733 89
+ 22730 1
= 22735 5
imp 22736 89
all 22737
imp 22738 89
imp 22739 22583
imp 22734 22740
* 702 6
spec 22716 22742 22717
spec 22741 712 22743
= 22586 22742
= 22564 1
imp 22746 22583
spec 110 22586 2307
spec 22747 22742 22748
= 1 22720
mulS 702 5
law 22751
refl 22742
law 22753
subst 22750 22742 22586 22752 22754
mp 22745 22749 22755
mp 22729 22744 22756
= 951 704
imp 22758 89
all 22759
imp 22760 89
= 934 933
imp 22762 89
all 22763
imp 22764 89
= 22735 21052
imp 22766 89
all 22767
imp 22768 89
imp 21484 22769
imp 22765 22770
= 1642 935
imp 22772 89
all 22773
imp 22774 89
* 935 17
+ 22776 1
= 22777 952
imp 22778 89
all 22779
imp 22780 89
imp 108 22781
imp 22775 22782
all 22783
= 1629 112
imp 22785 89
all 22786
imp 22787 89
* 1628 17
+ 22789 1
= 22790 148
imp 22791 89
all 22792
imp 22793 89
imp 108 22794
imp 22788 22795
all 22796
all 22797
spec 157 702 2307
spec 22798 702 22799
spec 22784 6 22800
spec 22771 1 22801
spec 92 702 2307
mp 22761 22802 22803
mp 186 22804 2307
mp 22725 22757 22805
mp 22692 22719 22806
= 713 713
spec 22686 17 2307
mp 22808 22809 22447
intro 22810
mp 22688 22807 22811
mp 22569 22683 22812
mp 22523 22563 22813
= 713 710
= 22333 1
imp 22816 22538
spec 110 713 2307
spec 22817 710 22818
= 1 22315
refl 710
law 22821
subst 22820 710 278 2307 22822
subst 22816 278 710 22823 2307
mp 22815 22819 22824
mp 22519 22814 22825
mp 22513 22514 22826
intro 22827
imp 204 89
spec 700 1 2307
spec 699 5 22830
mp 22829 22831 2307
mp 186 22828 22832
intro 22833
dne 22834
intro 22835
intro 22836
intro 22837
gen 22838
gen 22839
gen 22840
gen 22841
gen 22842
gen 22843
mp 723 22507 22844
intro 22845
imp 3011 89
spec 210 1 2307
spec 209 5 22848
imp 420 412
spec 206 5 2307
spec 22850 1 22851
mp 200 22852 2307
mp 204 22849 22853
imp 1680 121
spec 110 5 2307
spec 22855 1 22856
subst 3011 1 5 2307 3019
mp 104 22857 22858
mp 108 2307 22859
intro 22860
mp 22847 22854 22861
intro 22862
gen 22863
gen 22864
mp 701 22846 22865
intro 22866
+ 5 464
= 22868 127
spec 21713 464 2307
* 5 273
+ 17 22871
= 22872 1
= 25 42
spec 15 5 2307
spec 22874 464 22875
subst 22873 465 127 22274 22876
mp 22869 22870 22877
intro 22878
mp 21715 2307 22879
intro 22880
gen 22881
mp 468 22269 22882
intro 22883
dne 22884
intro 22885
gen 22886
gen 22887
gen 22888
gen 22889
mp 698 22867 22890
intro 22891
= 7 127
imp 22893 89
all 22894
imp 22895 89
* 20500 1
* 19866 17
s 22898
= 22897 22899
imp 22900 89
all 22901
imp 22902 89
imp 22896 22903
all 22904
imp 22905 89
all 22906
imp 204 514
imp 377 22908
all 22909
* 6 255
s 22911
* 22912 1
* 257 17
s 22914
= 22913 22915
imp 22916 89
all 22917
imp 22918 89
imp 569 22919
all 22920
imp 22921 89
all 22922
imp 22923 89
imp 22910 22924
imp 506 22925
spec 586 17 2307
spec 22926 5 22927
mp 636 22928 2307
mp 643 22929 2307
+ 19871 112
= 5 22931
imp 22932 89
all 22933
imp 22934 89
imp 22935 89
imp 22144 22936
imp 22937 89
imp 826 21189
imp 811 22939
all 22940
all 22941
imp 22942 89
imp 22938 22943
imp 22944 89
imp 22945 89
all 22946
imp 22947 89
s 22271
* 272 278
+ 22950 17
* 22949 22951
+ 278 22952
= 22953 605
imp 22954 89
all 22955
imp 22956 89
imp 22957 89
imp 604 22958
imp 22959 89
* 21586 112
s 22961
* 21585 262
+ 22963 127
* 22962 22964
+ 262 22965
= 22966 662
imp 22967 89
all 22968
imp 22969 89
imp 22970 89
imp 660 22971
imp 22972 89
imp 669 22973
imp 654 22974
all 22975
all 22976
imp 22977 89
imp 22960 22978
imp 22979 89
s 455
* 449 127
+ 22982 5
* 22981 22983
+ 127 22984
spec 22946 22985 2307
= 25 272
imp 22987 89
all 22988
imp 22989 89
imp 121 21846
spec 175 5 2307
spec 22991 449 22992
= 128 272
imp 22994 89
all 22995
imp 22996 89
= 25 127
imp 22998 89
all 22999
imp 23000 89
= 113 278
imp 23002 89
all 23003
imp 23004 89
imp 20964 121
imp 23005 23006
= 128 17
imp 23008 89
all 23009
imp 23010 89
imp 108 764
imp 23011 23012
all 23013
spec 125 5 2307
spec 23014 112 23015
spec 23007 449 23016
mp 23001 23017 2307
+ 6077 1
= 23019 272
imp 23020 89
all 23021
imp 23022 89
= 128 6077
imp 23024 89
all 23025
imp 23026 89
= 11406 6131
imp 23028 89
all 23029
imp 23030 89
+ 6131 1
= 23032 5
imp 23033 89
all 23034
imp 23035 89
imp 23036 20964
imp 23031 23037
= 10478 17
imp 23039 89
all 23040
imp 23041 89
imp 108 20975
imp 23042 23043
all 23044
spec 125 112 2307
spec 23045 218 23046
spec 23038 449 23047
= 112 218
imp 12333 20964
spec 110 112 2307
spec 23050 218 23051
= 1 6077
spec 56 112 2307
refl 218
law 23055
subst 23053 218 112 23054 23056
mp 23049 23052 23057
mp 23027 23048 23058
= 128 127
imp 23060 89
all 23061
imp 23062 89
= 233 249
imp 23064 89
all 23065
imp 23066 89
= 233 702
imp 23068 89
all 23069
imp 23070 89
= 23032 709
imp 23072 89
all 23073
imp 23074 89
imp 20964 23075
imp 23071 23076
= 233 704
imp 23078 89
all 23079
imp 23080 89
+ 13997 1
= 23082 20924
imp 23083 89
all 23084
imp 23085 89
imp 108 23086
imp 23081 23087
all 23088
= 23082 148
imp 23090 89
all 23091
imp 23092 89
imp 108 23093
imp 636 23094
all 23095
all 23096
spec 157 51 2307
spec 23097 168 23098
spec 23089 112 23099
spec 23077 112 23100
spec 368 17 2307
mp 23067 23101 23102
spec 92 112 2307
mp 23063 23103 23104
mp 23023 23059 23105
mp 22997 23018 23106
mp 22990 22993 23107
mp 604 2307 23108
* 1 22983
+ 23110 127
* 23111 450
+ 23112 5
= 22985 23113
spec 22955 23111 2307
s 613
* 23116 22951
+ 278 23117
* 1 22951
+ 23119 278
* 23120 273
+ 23121 17
= 23118 23122
s 22145
* 19865 255
+ 23125 5
* 23124 23126
+ 255 23127
* 1 23126
+ 23129 255
* 23130 19866
+ 23131 5
= 23128 23132
all 23133
s 22164
* 21585 17
+ 23136 5
* 23135 23137
+ 17 23138
* 1 23137
+ 23140 17
* 23141 21586
+ 23142 5
= 23139 23143
all 23144
all 23145
spec 599 449 2307
spec 23146 127 23147
spec 23134 5 23148
spec 23123 1 23149
mp 23114 23115 23150
intro 23151
mp 22957 23109 23152
intro 23153
mp 22960 2307 23154
= 22211 22965
imp 23156 89
all 23157
imp 23158 89
* 19195 1
= 23160 5
imp 23161 89
all 23162
imp 23163 89
+ 290 5
= 23165 19201
imp 23166 89
all 23167
imp 23168 89
imp 23169 89
imp 19199 23170
imp 23171 89
imp 23164 23172
imp 19208 23173
+ 23125 112
* 22899 23175
= 169 20753
imp 23177 89
all 23178
imp 23179 89
+ 20758 17
= 288 23181
imp 23182 89
all 23183
imp 23184 89
imp 23185 89
imp 23180 23186
imp 23187 89
* 20753 1
= 23189 5
imp 23190 89
all 23191
imp 23192 89
+ 288 5
= 23194 23181
imp 23195 89
all 23196
imp 23197 89
imp 23198 89
imp 23180 23199
imp 23200 89
imp 23193 23201
imp 23188 23202
all 23203
* 16615 1
= 23205 5
imp 23206 89
all 23207
imp 23208 89
= 8883 16621
imp 23210 89
all 23211
imp 23212 89
imp 23213 89
imp 16619 23214
imp 23215 89
imp 23209 23216
imp 16628 23217
all 23218
all 23219
+ 891 5
= 23221 605
imp 23222 89
all 23223
imp 23224 89
imp 23225 89
imp 604 23226
imp 23227 89
imp 617 23228
imp 20220 23229
all 23230
all 23231
all 23232
spec 631 255 2307
spec 23233 278 23234
spec 23220 5 23235
spec 23204 1 23236
spec 23174 23176 23237
mp 669 23238 2307
= 22211 22962
imp 23240 89
all 23241
imp 23242 89
* 933 262
s 23244
* 23245 127
s 23246
= 23160 23247
imp 23248 89
all 23249
imp 23250 89
* 23247 5
= 23160 23252
imp 23253 89
all 23254
imp 23255 89
imp 23251 23256
= 23189 17
imp 23258 89
all 23259
imp 23260 89
= 23189 69
imp 23262 89
all 23263
imp 23264 89
imp 23261 23265
all 23266
spec 397 20500 2307
spec 23267 22899 23268
spec 23257 23175 23269
= 7 255
imp 23271 89
all 23272
imp 23273 89
* 20286 1
= 23275 23247
imp 23276 89
all 23277
imp 23278 89
imp 23274 23279
spec 23280 5 2307
mp 654 23281 2307
mp 23243 23270 23282
mp 23159 23239 23283
intro 23284
intro 23285
gen 23286
gen 23287
mp 22977 23155 23288
intro 23289
mp 22980 22986 23290
intro 23291
mp 22948 2307 23292
intro 23293
gen 23294
mp 22907 22930 23295
intro 23296
dne 23297
intro 23298
intro 23299
intro 23300
gen 23301
gen 23302
gen 23303
gen 23304
mp 693 22892 23305
intro 23306
mp 604 2307 2307
intro 23308
intro 23309
mp 611 2307 23310
intro 23311
dne 23312
mp 604 2307 23313
mp 609 2307 2307
intro 23315
intro 23316
mp 611 2307 23317
intro 23318
dne 23319
= 7242 22931
imp 23321 89
all 23322
imp 23323 89
= 22145 17
imp 23325 89
all 23326
+ 21591 127
= 5356 23328
imp 23329 89
all 23330
imp 23331 89
* 8 19866
+ 23333 112
= 7242 23334
spec 23330 8 2307
* 18 21586
+ 23337 127
= 8046 23338
* 5 19866
+ 23340 112
subst 5321 255 23341 2307 5323
* 17 21586
+ 23343 127
+ 23344 1
= 23345 23338
* 21586 5
= 1 23347
refl 22145
law 23349
subst 23348 22145 17 2307 23350
subst 10037 17 22145 23351 10045
+ 23344 23347
= 23353 1
* 1 15120
* 5 15120
+ 14801 112
+ 23356 23357
+ 5 23358
+ 10415 23359
+ 23355 23360
+ 1 23361
= 1 23338
= 23338 1
+ 23356 14801
+ 5 23365
+ 10415 23366
+ 23355 23367
+ 1 23368
+ 23369 112
* 278 255
* 5 23371
* 17 23371
+ 23373 1761
+ 17 23374
+ 1339 23375
+ 23372 23376
+ 5 23377
+ 23378 127
= 23379 1
+ 23368 112
+ 1 23381
+ 23377 127
+ 5 23383
= 23384 8
= 23383 1
+ 23367 112
+ 23355 23387
+ 23376 127
+ 23372 23389
+ 23372 1
= 23390 23391
= 23389 1
+ 23366 112
+ 10415 23394
+ 23375 127
+ 1339 23396
= 23397 14733
= 23396 1
+ 23365 112
+ 5 23400
+ 23374 127
+ 17 23402
= 23403 25
+ 23374 1
+ 23373 14810
= 23405 23406
* 255 262
* 112 23408
+ 23409 5
+ 23410 1
+ 23409 8
= 23411 23412
all 23413
spec 23 23356 2307
spec 23414 14801 23415
spec 23407 112 23416
refl 23401
law 23418
subst 23404 23400 23358 23417 23419
+ 23375 1
+ 17 23405
= 23421 23422
+ 112 8
= 159 23424
all 23425
spec 23 5 2307
spec 23426 23365 23427
spec 23423 112 23428
subst 23399 23401 23359 23420 23429
refl 23395
law 23431
subst 23398 23394 23359 23430 23432
+ 23376 1
+ 1339 23421
= 23434 23435
spec 15734 23366 15735
spec 23436 112 23437
subst 23393 23395 23360 23433 23438
refl 23388
law 23440
subst 23392 23387 23360 23439 23441
+ 23377 1
+ 23372 23434
= 23443 23444
* 17 23408
+ 23446 5
+ 23447 1
+ 23446 8
= 23448 23449
all 23450
spec 23 23355 2307
spec 23451 23367 23452
spec 23445 112 23453
subst 23386 23388 23361 23442 23454
refl 23382
law 23456
subst 23385 23381 23361 23455 23457
+ 23378 1
+ 5 23443
= 23459 23460
spec 23 1 2307
spec 22 23368 23462
spec 23461 112 23463
subst 23380 23382 23362 23458 23464
= 23338 2044
= 23337 1
+ 15120 278
+ 51 23468
* 13 23469
+ 5 17
+ 23371 255
+ 51 23472
* 23471 23473
= 23474 1
+ 23355 10415
+ 1 23476
+ 23477 23366
+ 23372 1339
+ 5 23479
+ 23480 23375
= 23481 1
+ 23476 23366
+ 1 23483
+ 23479 23375
+ 5 23485
= 23486 8
+ 23479 1
+ 23372 14733
= 23488 23489
spec 23451 10415 23452
spec 23490 23366 23491
refl 23484
law 23493
subst 23487 23483 23368 23492 23494
+ 23480 1
+ 5 23488
= 23496 23497
spec 22 23476 23462
spec 23498 23366 23499
subst 23482 23484 23369 23495 23500
* 1 23469
* 5 23469
+ 23502 23503
* 5 23473
* 17 23473
+ 23505 23506
= 23507 1
+ 23477 23503
+ 23480 23506
= 23510 23496
= 23506 1
* 5 51
* 5 23468
+ 23513 23514
* 17 51
* 17 23472
+ 23516 23517
= 23518 1
+ 5 23514
+ 17 23517
= 23521 25
+ 23371 1
* 17 23523
+ 23373 70
= 23524 23525
* 112 8
+ 148 386
= 23527 23528
all 23529
spec 74 5 2307
spec 23530 15120 23531
spec 23526 278 23532
refl 23520
law 23534
subst 23522 23514 23365 23533 23535
+ 1 23517
= 23518 23537
spec 53 5 2307
refl 23515
law 23540
subst 23538 23513 5 23539 23541
subst 23519 23520 23366 23536 23542
* 17 233
+ 23516 70
= 23544 23545
spec 23530 51 23531
spec 23546 23468 23547
subst 23512 23515 23366 23543 23548
refl 23509
law 23550
subst 23511 23503 23366 23549 23551
+ 1 23506
= 23507 23553
= 23505 1
* 1 23468
+ 52 23556
* 5 23472
+ 23513 23558
= 23559 1
+ 1 23556
+ 5 23558
= 23562 8
* 5 23523
+ 23372 59
= 23564 23565
spec 74 1 2307
spec 73 15120 23567
spec 23566 278 23568
refl 23561
law 23570
subst 23563 23556 23476 23569 23571
+ 1 23558
= 23559 23573
spec 53 1 2307
refl 23557
law 23576
subst 23574 52 1 23575 23577
subst 23560 23561 23477 23572 23578
* 5 233
+ 23513 59
= 23580 23581
spec 73 51 23567
spec 23582 23468 23583
subst 23555 23557 23477 23579 23584
refl 23504
law 23586
subst 23554 23502 23477 23585 23587
subst 23508 23509 23478 23552 23588
* 23471 1
+ 59 70
= 23590 23591
spec 80 1 2307
spec 79 5 23593
spec 23592 23469 23594
subst 23475 23504 23478 23589 23595
subst 23475 23478 23369 23501 23596
* 13 19866
* 23471 21586
= 23599 23590
= 21586 1
+ 23468 51
+ 23472 51
= 23603 1
+ 15120 14169
+ 23371 233
+ 51 23523
= 23606 23607
+ 23408 8
+ 23408 1
+ 5 23610
= 23609 23611
all 23612
spec 34 15120 2307
spec 23613 51 23614
spec 23608 278 23615
+ 15120 14167
+ 23371 9051
= 23618 23523
refl 23617
law 23620
subst 23619 14167 14169 14171 23621
+ 23472 1
+ 23371 10478
= 23623 23624
+ 23408 5
+ 23626 1
= 23627 23609
all 23628
spec 23 15120 2307
spec 23629 278 23630
spec 23625 51 23631
subst 23604 23617 23605 23622 23632
subst 23604 23605 23469 23616 23633
s 23468
= 1 23603
+ 23468 0
s 23637
+ 23472 0
s 23639
= 23640 193
add0 23468
law 23642
refl 23638
law 23644
subst 23641 23637 23468 23643 23645
addS 23468 0
law 23647
subst 23604 23638 23635 23646 23648
refl 23602
law 23650
subst 23636 23602 23635 23649 23651
= 21586 193
= 21585 1
* 14460 278
* 14169 255
= 23656 1
+ 278 15120
spec 11116 15120 11117
+ 6131 15120
+ 6191 23371
+ 1 23371
= 23661 23662
refl 23660
law 23664
subst 23663 6131 278 10480 23665
* 14169 1
+ 55 1340
= 23667 23668
spec 8925 127 8926
spec 23669 278 23670
subst 23657 23660 23658 23666 23671
subst 23657 23658 23468 23659 23672
= 21585 1343
refl 19865
law 23675
subst 23674 702 14460 14485 23676
subst 23654 23655 23468 23673 23677
refl 19866
law 23679
subst 23653 19865 23468 23678 23680
subst 23601 23635 23602 23652 23681
subst 23601 23602 23469 23634 23682
refl 23598
law 23684
subst 23600 19866 23469 23683 23685
= 23337 21591
spec 22874 1 22875
refl 23333
law 23689
subst 23687 8 13 23688 23690
subst 23467 23598 23470 23686 23691
subst 23467 23470 23369 23597 23692
refl 23334
law 23694
subst 23466 23333 23369 23693 23695
subst 23364 23370 23362 23465 23696
subst 23363 23334 23362 23697 23695
+ 23359 23477
+ 1761 127
+ 23373 23700
+ 17 23701
+ 23702 23480
= 23703 1
+ 10415 23358
+ 23355 23705
+ 1 23706
+ 5 23707
+ 1339 23701
+ 23372 23709
+ 5 23710
+ 17 23711
= 23712 1
+ 5 23706
+ 1 23714
+ 17 23710
+ 5 23716
= 23717 8
= 23716 1
+ 5 23705
+ 23355 23720
+ 17 23709
+ 23372 23722
= 23723 23391
+ 17 14733
+ 1339 25
= 23725 23726
+ 5 113
= 23424 23728
all 23729
spec 34 5 2307
spec 23730 10415 23731
spec 23727 23358 23732
refl 23721
law 23734
subst 23724 23720 23360 23733 23735
+ 17 23391
+ 23372 25
= 23737 23738
spec 23730 23355 23731
spec 23739 23705 23740
subst 23719 23721 23361 23736 23741
refl 23715
law 23743
subst 23718 23714 23361 23742 23744
spec 23730 1 23731
spec 32 23706 23746
subst 23713 23715 23362 23745 23747
+ 23358 23477
+ 5 23749
+ 23701 23480
+ 17 23751
= 23752 25
= 23751 1
+ 10415 23357
+ 23355 23755
+ 1 23756
+ 23356 23757
+ 1339 23700
+ 23372 23759
+ 5 23760
+ 23373 23761
= 23762 1
+ 23356 23756
+ 1 23764
+ 23373 23760
+ 5 23766
= 23767 8
= 23766 1
+ 23356 23755
+ 23355 23770
+ 23373 23759
+ 23372 23772
= 23773 23391
+ 23373 14733
+ 23373 1
+ 1339 23776
= 23775 23777
+ 23409 1
+ 5 23779
= 23412 23780
all 23781
spec 34 23356 2307
spec 23782 10415 23783
spec 23778 23357 23784
refl 23771
law 23786
subst 23774 23770 23705 23785 23787
+ 23373 23391
+ 23372 23776
= 23789 23790
spec 23782 23355 23783
spec 23791 23755 23792
subst 23769 23771 23706 23788 23793
refl 23765
law 23795
subst 23768 23764 23706 23794 23796
+ 23373 8
+ 5 23776
= 23798 23799
spec 23782 1 23783
spec 23800 23756 23801
subst 23763 23765 23707 23797 23802
+ 23357 23477
+ 23356 23804
+ 23700 23480
+ 23373 23806
= 23807 23776
= 23806 1
+ 23355 14731
+ 1 23810
+ 14801 23811
+ 23372 15205
+ 5 23813
+ 1761 23814
= 23815 1
+ 14801 23810
+ 1 23817
+ 1761 23813
+ 5 23819
= 23820 8
= 23819 1
+ 14801 14731
+ 23355 23823
+ 1761 15205
+ 23372 23825
= 23826 23391
+ 1761 14733
+ 1339 14810
= 23828 23829
+ 6247 1
+ 5 23831
= 15764 23832
all 23833
spec 34 14801 2307
spec 23834 10415 23835
spec 23830 112 23836
refl 23824
law 23838
subst 23827 23823 23755 23837 23839
+ 1761 23391
+ 23372 14810
= 23841 23842
spec 23834 23355 23835
spec 23843 14731 23844
subst 23822 23824 23756 23840 23845
refl 23818
law 23847
subst 23821 23817 23756 23846 23848
+ 1761 8
+ 5 14810
= 23850 23851
spec 23834 1 23835
spec 23852 23810 23853
subst 23816 23818 23757 23849 23854
+ 112 23477
+ 14801 23856
+ 127 23480
+ 1761 23858
= 23859 14810
= 23858 1
+ 112 23476
+ 1 23862
+ 127 23479
+ 5 23864
= 23865 8
= 23864 1
+ 23355 14746
+ 23372 14768
= 23869 23391
refl 23868
law 23871
subst 23870 14746 14731 14749 23872
+ 127 23391
+ 23372 128
= 23874 23875
+ 278 8
+ 5 11406
= 23877 23878
all 23879
spec 34 112 2307
spec 23880 23355 23881
spec 23876 10415 23882
subst 23867 23868 23810 23873 23883
refl 23863
law 23885
subst 23866 23862 23810 23884 23886
spec 23880 1 23881
spec 14739 23476 23888
subst 23861 23863 23811 23887 23889
refl 23857
law 23891
subst 23860 23856 23811 23890 23892
+ 23700 1
+ 1761 128
= 23894 23895
spec 15766 112 15767
spec 23896 23477 23897
subst 23809 23857 23812 23893 23898
subst 23809 23812 23757 23855 23899
refl 23805
law 23901
subst 23808 23804 23757 23900 23902
+ 23701 1
+ 23373 23894
= 23904 23905
spec 23414 23357 23415
spec 23906 23477 23907
subst 23754 23805 23758 23903 23908
subst 23754 23758 23707 23803 23909
refl 23750
law 23911
subst 23753 23749 23707 23910 23912
+ 23702 1
+ 17 23904
= 23914 23915
spec 23426 23358 23427
spec 23916 23477 23917
subst 23704 23750 23708 23913 23918
subst 23704 23708 23362 23748 23919
+ 23359 22145
+ 23702 23347
= 23922 23914
= 23347 1
* 23469 1
* 23473 5
= 23926 1
* 23468 1
+ 55 23928
* 23472 5
+ 234 23930
= 23931 1
+ 1 23928
+ 5 23930
= 23934 8
= 23930 1
* 15120 1
+ 23937 1340
* 23371 5
+ 23939 1427
= 23940 1
+ 23355 1340
+ 23372 1427
= 23943 23391
refl 23942
law 23945
subst 23944 1340 10415 14753 23946
= 23940 14791
= 23939 1
* 127 10415
* 278 1339
= 23951 1
* 15408 278
* 14801 1
* 5 1340
= 23954 23955
spec 85 127 15178
spec 23956 278 23957
* 1515 278
* 1364 255
= 23960 1343
spec 15478 1 15479
refl 23959
law 23963
subst 23961 1515 15408 23962 23964
= 1 23960
* 1364 1
* 278 59
= 23967 23968
spec 10207 1 10208
spec 23969 278 23970
subst 23966 23959 23950 23971 23964
subst 23952 23959 23953 23965 23972
subst 23952 23953 23355 23958 23973
* 127 1340
* 278 1427
= 23976 1340
refl 23975
law 23978
subst 23977 1340 10415 14753 23979
* 23371 1
* 278 1429
= 23981 23982
spec 10207 278 10208
spec 23983 1 23984
subst 23949 23975 23950 23980 23985
subst 23949 23950 23355 23974 23986
refl 23938
law 23988
subst 23948 23937 23355 23987 23989
subst 23941 23942 23476 23947 23990
* 23472 1
+ 23981 1429
= 23992 23993
* 23626 1
* 23408 1
+ 23996 59
= 23995 23997
all 23998
spec 80 15120 2307
spec 23999 278 24000
spec 23994 1 24001
subst 23936 23938 23476 23991 24002
refl 23933
law 24004
subst 23935 23928 23476 24003 24005
+ 1 23930
= 23931 24007
spec 56 1 2307
refl 23929
law 24010
subst 24008 55 1 24009 24011
subst 23932 23933 23477 24006 24012
* 23473 1
+ 55 23992
= 24014 24015
spec 8925 23468 8926
spec 24016 1 24017
subst 23927 23929 23477 24013 24018
= 23347 64
subst 24020 19866 23469 23683 23350
subst 23924 23925 23477 24019 24021
refl 23921
law 24023
subst 23923 22145 23477 24022 24024
+ 1 23347
= 23353 24026
= 23344 1
= 23344 2044
= 23343 1
= 23343 70
refl 23340
law 24032
subst 24031 19866 23469 23683 24033
subst 24030 23503 23366 23549 24034
refl 23341
law 24036
subst 24029 23340 23366 24035 24037
subst 24028 23394 23359 23430 24038
+ 23341 22145
refl 24040
law 24041
subst 24027 23341 23359 24039 24042
subst 23354 23921 23699 24025 24043
subst 23354 23699 23362 23920 24044
subst 23354 23362 23334 23698 24045
subst 23346 22145 17 23352 24046
subst 23339 23341 255 23342 24047
mp 23335 23336 24048
intro 24049
mp 23332 2307 24050
intro 24051
gen 24052
mp 23327 2307 24053
intro 24054
dne 24055
mp 23324 2307 24056
intro 24057
gen 24058
mp 608 23320 24059
intro 24060
dne 24061
mp 622 23314 24062
intro 24063
intro 24064
intro 24065
gen 24066
gen 24067
gen 24068
gen 24069
gen 24070
mp 632 23307 24071
intro 24072
* 794 1512
+ 112 24074
= 24075 1
* 1 15164
* 1 1480
* 17 5587
* 1 24079
+ 17 1480
+ 5 24081
+ 24080 24082
+ 24078 24083
+ 24077 24084
+ 64 24085
* 5 1512
+ 24087 112
* 24088 702
+ 24089 17
= 1 24090
= 24090 1
+ 24080 24081
+ 24078 24093
+ 24077 24094
+ 64 24095
+ 24096 5
* 5 1478
* 5 15109
* 112 2126
* 5 24100
+ 112 15109
+ 24101 24102
+ 24099 24103
+ 24098 24104
+ 14897 24105
+ 24106 17
= 24107 1
+ 24095 5
+ 64 24109
+ 24105 17
+ 14897 24111
= 24112 14921
= 24111 1
+ 24094 5
+ 24077 24115
+ 24104 17
+ 24098 24117
+ 24098 1
= 24118 24119
= 24117 1
+ 24093 5
+ 24078 24122
+ 24103 17
+ 24099 24124
+ 24099 1
= 24125 24126
= 24124 1
+ 24081 5
+ 24080 24129
+ 24102 17
+ 24101 24131
+ 24101 1
= 24132 24133
= 24131 1
+ 17 14911
+ 112 25
+ 17 113
= 24137 24138
spec 14740 5 14741
spec 24139 1480 24140
+ 1480 5
+ 17 24142
+ 15109 17
+ 112 24144
= 24145 113
spec 15158 5 15159
refl 24143
law 24148
subst 24146 24142 14911 24147 24149
+ 24102 1
+ 112 15156
= 24151 24152
spec 14780 1480 14781
spec 24153 5 24154
subst 24135 24143 24136 24150 24155
subst 24135 24136 24082 24141 24156
refl 24130
law 24158
subst 24134 24129 24082 24157 24159
+ 24103 1
+ 24101 24151
= 24161 24162
* 278 278
* 127 24164
* 17 24165
+ 24166 5
+ 24167 1
+ 24166 8
= 24168 24169
all 24170
spec 23 24080 2307
spec 24171 24081 24172
spec 24163 5 24173
subst 24128 24130 24083 24160 24174
refl 24123
law 24176
subst 24127 24122 24083 24175 24177
+ 24104 1
+ 24099 24161
= 24179 24180
* 17 15120
+ 24182 5
+ 24183 1
+ 24182 8
= 24184 24185
all 24186
spec 23 24078 2307
spec 24187 24093 24188
spec 24181 5 24189
subst 24121 24123 24084 24178 24190
refl 24116
law 24192
subst 24120 24115 24084 24191 24193
+ 24105 1
+ 24098 24179
= 24195 24196
* 17 15107
+ 24198 5
+ 24199 1
+ 24198 8
= 24200 24201
all 24202
spec 23 24077 2307
spec 24203 24094 24204
spec 24197 5 24205
subst 24114 24116 24085 24194 24206
refl 24110
law 24208
subst 24113 24109 24085 24207 24209
+ 24106 1
+ 14897 24195
= 24211 24212
+ 24142 1
+ 1480 8
= 24214 24215
all 24216
spec 23 64 2307
spec 24217 24095 24218
spec 24213 5 24219
subst 24108 24110 24086 24210 24220
= 24090 42
= 24089 1
+ 24078 17
+ 64 24224
+ 51 112
* 24225 24226
+ 24099 112
+ 14897 24228
* 24229 14460
= 24230 1
+ 64 24077
+ 24232 24094
+ 14897 24098
+ 24234 1
+ 14897 24119
= 24235 24236
spec 24217 24077 24218
spec 24237 24094 24238
* 64 24226
* 24224 24226
+ 24240 24241
* 14897 14460
* 24228 14460
+ 24243 24244
= 24245 1
+ 24232 24241
+ 24234 24244
= 24248 24235
= 24244 1
+ 24078 24080
+ 24251 24081
+ 24099 24101
+ 24253 1
+ 24099 24133
= 24254 24255
spec 24187 24080 24188
spec 24256 24081 24257
* 24078 24226
* 17 24226
+ 24259 24260
* 24099 14460
* 112 14460
+ 24262 24263
= 24264 1
+ 24251 24260
+ 24253 24263
= 24267 24254
= 24263 1
+ 23516 1480
* 112 51
+ 24271 15109
= 24272 15157
spec 53 17 2307
refl 24270
law 24275
subst 24273 23516 17 24274 24276
* 112 233
+ 24271 386
= 24278 24279
spec 15249 51 15250
spec 24280 112 24281
subst 24269 24270 24081 24277 24282
refl 24266
law 24284
subst 24268 24260 24081 24283 24285
+ 1 24263
= 24264 24287
= 24262 1
* 24078 51
* 24078 112
+ 24290 24291
* 24099 51
* 24099 127
+ 24293 24294
= 24295 1
+ 24078 24291
+ 24099 24294
= 24298 24126
= 24294 1
* 1480 112
* 1 24301
* 15109 127
* 5 24303
= 24304 59
* 15109 1
* 112 1515
= 24306 24307
spec 15233 112 15234
spec 24308 112 24309
refl 24302
law 24311
subst 24305 24301 24079 24310 24312
* 24099 1
* 5 24306
= 24314 24315
spec 85 1480 15178
spec 24316 112 24317
subst 24300 24302 24080 24313 24318
refl 24297
law 24320
subst 24299 24291 24080 24319 24321
+ 1 24294
= 24295 24323
spec 53 24078 2307
refl 24292
law 24326
subst 24324 24290 24078 24325 24327
subst 24296 24297 24251 24322 24328
* 24099 233
+ 24293 24314
= 24330 24331
* 24182 8
* 24182 5
* 24182 1
+ 24334 24335
= 24333 24336
all 24337
spec 74 24078 2307
spec 24338 51 24339
spec 24332 112 24340
subst 24289 24292 24251 24329 24341
refl 24261
law 24343
subst 24288 24259 24251 24342 24344
subst 24265 24266 24252 24286 24345
* 24228 1
+ 24314 386
= 24347 24348
* 24183 1
+ 24335 59
= 24350 24351
all 24352
spec 80 24078 2307
spec 24353 17 24354
spec 24349 24226 24355
subst 24250 24261 24252 24346 24356
subst 24250 24252 24094 24258 24357
refl 24247
law 24359
subst 24249 24241 24094 24358 24360
+ 1 24244
= 24245 24362
= 24243 1
* 64 51
* 64 112
+ 24365 24366
* 14897 51
* 14897 127
+ 24368 24369
= 24370 1
+ 64 24366
+ 14897 24369
= 24373 14921
* 14897 1
* 5 70
= 24375 24376
spec 85 5 15178
spec 24377 112 24378
refl 24372
law 24380
subst 24374 24366 24077 24379 24381
+ 1 24369
= 24370 24383
spec 53 64 2307
refl 24367
law 24386
subst 24384 24365 64 24385 24387
subst 24371 24372 24232 24382 24388
* 14897 233
+ 24368 24375
= 24390 24391
* 1480 8
* 1480 5
+ 24394 15280
= 24393 24395
all 24396
spec 74 64 2307
spec 24397 51 24398
spec 24392 112 24399
subst 24364 24367 24232 24389 24400
refl 24242
law 24402
subst 24363 24240 24232 24401 24403
subst 24246 24247 24233 24361 24404
* 24229 1
+ 24375 24347
= 24406 24407
* 24142 1
+ 15280 59
= 24409 24410
all 24411
spec 80 64 2307
spec 24412 24224 24413
spec 24408 24226 24414
subst 24231 24242 24233 24405 24415
subst 24231 24233 24096 24239 24416
* 24225 249
* 24229 702
= 24419 24406
= 702 1
spec 14747 51 14748
= 1 14463
= 14463 1
+ 112 0
s 24425
= 14470 193
add0 112
law 24428
refl 24426
law 24430
subst 24427 24425 112 24429 24431
addS 112 0
law 24433
subst 24424 24426 249 24432 24434
refl 2127
law 24436
subst 24423 2127 249 24435 24437
subst 24421 2127 24226 24422 24438
refl 24418
law 24440
subst 24420 249 24226 24439 24441
* 1 702
= 24089 24443
= 24088 1
+ 64 24078
+ 24446 17
+ 14897 24099
+ 24448 1
+ 14897 24126
= 24449 24450
spec 24217 24078 24218
spec 24451 17 24452
= 24088 8046
= 24087 1
* 1 14911
* 5 25
+ 14897 59
= 24457 24458
spec 73 5 23567
spec 24459 1480 24460
= 24087 59
= 1512 1
= 1512 42
refl 589
law 24465
subst 24464 495 1480 15411 24466
subst 24463 24142 14911 24147 24467
refl 592
law 24469
subst 24462 589 14911 24468 24470
subst 24455 24456 24446 24461 24471
refl 593
law 24473
subst 24454 592 24446 24472 24474
subst 24445 24447 24225 24453 24475
refl 594
law 24477
subst 24444 593 24225 24476 24478
subst 24223 24418 24227 24442 24479
subst 24223 24227 24096 24417 24480
refl 595
law 24482
subst 24222 594 24096 24481 24483
subst 24092 24097 24086 24221 24484
subst 24091 595 24086 24485 24483
+ 24080 14911
+ 24078 24487
+ 24077 24488
+ 64 24489
+ 17 24490
+ 17 15109
+ 24101 24492
+ 24099 24493
+ 24098 24494
+ 14897 24495
+ 112 24496
= 24497 1
+ 17 24489
+ 64 24499
+ 112 24495
+ 14897 24501
= 24502 14921
= 24501 1
+ 17 24488
+ 24077 24505
+ 112 24494
+ 24098 24507
= 24508 24119
= 24507 1
+ 17 24487
+ 24078 24511
+ 112 24493
+ 24099 24513
= 24514 24126
= 24513 1
+ 24080 24136
+ 112 24492
+ 24101 24518
= 24519 24133
refl 24517
law 24521
subst 24520 24136 24082 24141 24522
+ 112 24133
+ 24101 113
= 24524 24525
spec 14740 24080 14741
spec 24526 14911 24527
subst 24516 24517 24083 24523 24528
refl 24512
law 24530
subst 24515 24511 24083 24529 24531
+ 112 24126
+ 24099 113
= 24533 24534
spec 14740 24078 14741
spec 24535 24487 24536
subst 24510 24512 24084 24532 24537
refl 24506
law 24539
subst 24509 24505 24084 24538 24540
+ 112 24119
+ 24098 113
= 24542 24543
spec 14740 24077 14741
spec 24544 24488 24545
subst 24504 24506 24085 24541 24546
refl 24500
law 24548
subst 24503 24499 24085 24547 24549
+ 112 14921
+ 14897 113
= 24551 24552
spec 14740 64 14741
spec 24553 24489 24554
subst 24498 24500 24086 24550 24555
= 24075 113
= 24074 1
+ 1 8892
+ 51 24559
* 24560 14911
+ 5 18098
+ 51 24562
* 24563 24492
= 24564 1
+ 24077 24251
+ 64 24566
+ 14911 24567
+ 24098 24253
+ 14897 24569
+ 24492 24570
= 24571 1
+ 24080 1480
+ 24078 24573
+ 24077 24574
+ 64 24575
+ 5 24576
+ 24101 15109
+ 24099 24578
+ 24098 24579
+ 14897 24580
+ 17 24581
= 24582 1
+ 5 24575
+ 64 24584
+ 17 24580
+ 14897 24586
= 24587 14921
= 24586 1
+ 5 24574
+ 24077 24590
+ 17 24579
+ 24098 24592
= 24593 24119
= 24592 1
+ 5 24573
+ 24078 24596
+ 17 24578
+ 24099 24598
= 24599 24126
+ 17 24133
+ 24101 25
= 24601 24602
spec 23730 24080 23731
spec 24603 1480 24604
refl 24597
law 24606
subst 24600 24596 24487 24605 24607
+ 17 24126
+ 24099 25
= 24609 24610
spec 23730 24078 23731
spec 24611 24573 24612
subst 24595 24597 24488 24608 24613
refl 24591
law 24615
subst 24594 24590 24488 24614 24616
+ 17 24119
+ 24098 25
= 24618 24619
spec 23730 24077 23731
spec 24620 24574 24621
subst 24589 24591 24489 24617 24622
refl 24585
law 24624
subst 24588 24584 24489 24623 24625
+ 17 14921
+ 14897 25
= 24627 24628
spec 23730 64 23731
spec 24629 24575 24630
subst 24583 24585 24490 24626 24631
+ 1480 24567
+ 5 24633
+ 15109 24570
+ 17 24635
= 24636 25
= 24635 1
+ 1480 24566
+ 64 24639
+ 15109 24569
+ 14897 24641
= 24642 14921
= 24641 1
+ 1480 24251
+ 24077 24645
+ 15109 24253
+ 24098 24647
= 24648 24119
= 24647 1
+ 1480 24080
+ 24078 24651
+ 15109 24101
+ 24099 24653
= 24654 24126
spec 15158 24080 15159
refl 24652
law 24657
subst 24655 24651 24573 24656 24658
+ 15109 24126
+ 24099 15156
= 24660 24661
+ 15120 8
+ 15120 1
+ 5 24664
= 24663 24665
all 24666
spec 34 1480 2307
spec 24667 24078 24668
spec 24662 24080 24669
subst 24650 24652 24574 24659 24670
refl 24646
law 24672
subst 24649 24645 24574 24671 24673
+ 15109 24119
+ 24098 15156
= 24675 24676
spec 24667 24077 24668
spec 24677 24251 24678
subst 24644 24646 24575 24674 24679
refl 24640
law 24681
subst 24643 24639 24575 24680 24682
+ 15109 14921
+ 14897 15156
= 24684 24685
spec 24667 64 24668
spec 24686 24566 24687
subst 24638 24640 24576 24683 24688
refl 24634
law 24690
subst 24637 24633 24576 24689 24691
+ 24492 1
+ 17 15156
= 24693 24694
spec 23426 1480 23427
spec 24695 24567 24696
subst 24572 24634 24577 24692 24697
subst 24572 24577 24490 24632 24698
* 51 14911
* 24559 14911
+ 24700 24701
* 51 24492
* 24562 24492
+ 24703 24704
= 24705 1
+ 14911 24701
+ 24492 24704
= 24708 24693
= 24704 1
+ 24077 24080
+ 24446 24711
+ 24098 24101
+ 24448 24713
= 24714 1
+ 24078 24711
+ 64 24716
+ 24099 24713
+ 14897 24718
= 24719 14921
+ 24099 24119
+ 24098 24126
= 24721 24722
+ 24182 1
+ 5 24724
= 24185 24725
all 24726
spec 34 24078 2307
spec 24727 24077 24728
spec 24723 24080 24729
refl 24717
law 24731
subst 24720 24716 24566 24730 24732
spec 24451 24711 24452
subst 24715 24717 24567 24733 24734
* 8892 14911
+ 24456 24736
* 5 24492
* 18098 24492
+ 24738 24739
= 24740 1
+ 24446 24736
+ 24448 24739
= 24743 24449
= 24739 1
* 8892 5
* 8892 1480
+ 24746 24747
* 18098 17
* 18098 15109
+ 24749 24750
= 24751 1
+ 24077 24747
+ 24098 24750
= 24754 24119
= 24750 1
* 112 1480
* 1 24757
* 127 15109
* 5 24759
= 24760 59
= 24759 1
* 495 112
* 1511 127
= 24764 15408
refl 24763
law 24766
subst 24765 495 1480 15411 24767
= 1 24764
* 1511 1
* 127 386
= 24770 24771
all 23969
spec 86 112 2307
spec 24773 17 24774
spec 24772 112 24775
subst 24769 24763 24757 24776 24767
subst 24762 24763 24301 24768 24777
subst 24762 24301 24079 24310 24778
refl 24758
law 24780
subst 24761 24757 24079 24779 24781
* 18098 1
* 5 1515
= 24783 24784
spec 85 112 15178
spec 24785 1480 24786
subst 24756 24758 24080 24782 24787
refl 24753
law 24789
subst 24755 24747 24080 24788 24790
+ 1 24750
= 24751 24792
= 24749 1
* 1 148
* 5 146
= 24796 59
spec 15409 5 15410
refl 24795
law 24799
subst 24797 148 15164 24798 24800
spec 24785 5 24786
subst 24794 24795 24077 24801 24802
refl 24748
law 24804
subst 24793 24746 24077 24803 24805
subst 24752 24753 24711 24791 24806
* 18098 25
+ 24749 24783
= 24808 24809
* 15068 8
* 15068 5
* 15068 1
+ 24812 24813
= 24811 24814
all 24815
spec 74 8892 2307
spec 24816 5 24817
spec 24810 1480 24818
subst 24745 24748 24711 24807 24819
refl 24742
law 24821
subst 24744 24736 24711 24820 24822
+ 1 24739
= 24740 24824
refl 24737
law 24826
subst 24825 24456 24446 24461 24827
subst 24741 24742 24712 24823 24828
* 24562 1
+ 59 24783
= 24830 24831
spec 79 8892 23593
spec 24832 14911 24833
subst 24710 24737 24712 24829 24834
subst 24710 24712 24567 24735 24835
refl 24707
law 24837
subst 24709 24701 24567 24836 24838
+ 1 24704
= 24705 24840
= 24703 1
* 51 1480
+ 234 24843
* 51 15109
+ 13997 24845
= 24846 1
+ 5 24843
+ 17 24845
= 24849 25
spec 56 1480 2307
refl 24848
law 24852
subst 24850 24843 1480 24851 24853
+ 1 24845
= 24846 24855
spec 56 5 2307
refl 24844
law 24858
subst 24856 234 5 24857 24859
subst 24847 24848 14911 24854 24860
* 51 25
+ 13997 55
= 24862 24863
spec 9172 5 9173
spec 24864 1480 24865
subst 24842 24844 14911 24861 24866
refl 24702
law 24868
subst 24841 24700 14911 24867 24869
subst 24706 24707 24568 24839 24870
* 24563 1
+ 55 24830
= 24872 24873
spec 8925 24559 8926
spec 24874 14911 24875
subst 24565 24702 24568 24871 24876
subst 24565 24568 24490 24699 24877
* 24560 589
* 24563 1512
= 24880 24872
refl 24879
law 24882
subst 24881 589 14911 24468 24883
* 1 1512
= 24074 24885
= 794 1
+ 24559 51
+ 24562 51
= 24889 1
+ 51 8892
+ 1 24891
+ 5 233
= 24893 9030
spec 34 1 2307
spec 33 51 24895
spec 24894 8892 24896
+ 8892 51
+ 1 24898
+ 18098 51
+ 5 24900
= 24901 8
+ 18098 1
+ 1 18098
= 24903 24904
spec 15 8892 2307
spec 24905 51 24906
refl 24899
law 24908
subst 24902 24898 24891 24907 24909
+ 24562 1
+ 5 24903
= 24911 24912
spec 22 8892 23462
spec 24913 51 24914
subst 24890 24899 24892 24910 24915
subst 24890 24892 24560 24897 24916
s 24559
= 1 24889
+ 24559 0
s 24920
+ 24562 0
s 24922
= 24923 193
add0 24559
law 24925
refl 24921
law 24927
subst 24924 24920 24559 24926 24928
addS 24559 0
law 24930
subst 24890 24921 24918 24929 24931
refl 24888
law 24933
subst 24919 24888 24918 24932 24934
= 794 193
= 709 1
* 24226 1
* 14460 5
= 24939 1
+ 55 386
+ 234 1513
= 24942 1
+ 1 386
+ 5 1513
= 24945 8
spec 15409 1 15410
refl 24944
law 24948
subst 24946 386 8892 24947 24949
+ 1 1513
= 24942 24951
refl 24941
law 24953
subst 24952 55 1 24009 24954
subst 24943 24944 24559 24950 24955
* 14460 1
+ 55 1515
= 24957 24958
spec 8925 112 8926
spec 24959 1 24960
subst 24940 24941 24559 24956 24961
= 709 64
refl 435
law 24964
subst 24963 249 24226 24439 24965
subst 24937 24938 24559 24962 24966
refl 588
law 24968
subst 24936 435 24559 24967 24969
subst 24887 24918 24888 24935 24970
subst 24887 24888 24560 24917 24971
refl 590
law 24973
subst 24886 588 24560 24972 24974
subst 24558 24879 24561 24884 24975
subst 24558 24561 24490 24878 24976
refl 591
law 24978
subst 24557 590 24490 24977 24979
subst 24076 24491 24086 24556 24980
subst 24076 24086 595 24486 24981
gen 24982
gen 24983
gen 24984
gen 24985
mp 600 24073 24986
intro 24987
imp 569 22903
all 24989
imp 24990 89
all 24991
imp 24992 89
imp 204 24993
all 24994
spec 24994 1 2307
spec 92 1 2307
mp 92 24996 24997
intro 24998
imp 434 22903
all 25000
imp 25001 89
all 25002
imp 25003 89
imp 525 25004
imp 24994 25005
all 25006
= 7 0
imp 25008 89
all 25009
imp 25010 89
imp 25011 578
all 25012
imp 25013 89
all 25014
imp 25015 89
imp 97 25016
ind 24994
* 6 112
s 25019
* 25020 1
* 450 0
s 25022
= 25021 25023
imp 25024 89
all 25025
imp 25026 89
imp 25011 25027
all 25028
spec 25014 0 2307
spec 181 1 2307
imp 97 186
imp 21455 25032
= 250 17
imp 25034 89
all 25035
imp 25036 89
imp 108 21484
imp 25037 25038
all 25039
spec 125 193 2307
spec 25040 0 25041
spec 25033 1 25042
mp 25011 25043 2307
spec 97 1 2307
mp 97 25044 25045
mp 180 25031 25046
intro 25047
dne 25048
intro 25049
gen 25050
mp 25029 25030 25051
intro 25052
intro 25053
mp 25017 25018 25054
spec 22104 5 22105
mp 102 25056 22107
mp 525 25057 2307
mp 204 2307 25058
= 7 702
imp 25060 89
all 25061
imp 25062 89
* 21586 17
s 25064
= 22913 25065
imp 25066 89
all 25067
imp 25068 89
imp 25063 25069
all 25070
imp 25071 89
all 25072
imp 25073 89
* 530 5
= 25075 23124
imp 25076 89
all 25077
imp 25078 89
imp 25079 89
all 25080
= 113 112
imp 25082 89
all 25083
imp 25084 89
* 656 5
= 25086 23135
imp 25087 89
all 25088
imp 25089 89
imp 25090 89
all 25091
imp 25092 89
imp 22896 25093
imp 23063 25094
imp 21584 25095
imp 21577 25096
imp 21127 21634
imp 377 25098
all 25099
* 813 5
s 23160
= 25101 25102
imp 25103 89
all 25104
imp 25105 89
imp 25106 89
all 25107
imp 25108 89
imp 525 25109
imp 21715 25110
imp 25100 25111
imp 21630 25112
all 25113
= 233 262
imp 25115 89
all 25116
imp 25117 89
= 59 290
imp 25119 89
all 25120
imp 25121 89
imp 510 25122
imp 377 25123
all 25124
* 845 5
* 16737 1
s 25127
= 25126 25128
imp 25129 89
all 25130
imp 25131 89
imp 25132 89
all 25133
imp 25134 89
imp 525 25135
imp 521 25136
imp 25125 25137
imp 25118 25138
all 25139
all 25140
spec 546 112 2307
spec 25141 17 25142
spec 25114 17 25143
spec 25097 5 25144
mp 506 25145 2307
mp 517 25146 2307
spec 92 17 2307
mp 25085 25147 25148
mp 866 25149 2307
= 7 704
imp 25151 89
all 25152
imp 25153 89
* 23245 17
s 25155
= 23275 25156
imp 25157 89
all 25158
imp 25159 89
imp 25154 25160
all 25161
imp 25162 89
all 25163
imp 25164 89
= 7 933
imp 25166 89
all 25167
imp 25168 89
* 21857 1
* 21888 17
s 25171
= 25170 25172
imp 25173 89
all 25174
imp 25175 89
imp 25169 25176
all 25177
imp 25178 89
all 25179
imp 25180 89
* 127 25156
+ 25182 17
* 23245 25183
s 25184
= 23275 25185
imp 25186 89
all 25187
imp 25188 89
imp 25154 25189
all 25190
* 17 23124
+ 25192 1
spec 25179 25193 2307
* 845 1
= 25195 5
imp 25196 89
all 25197
imp 25198 89
s 23347
* 22962 25200
* 112 25200
+ 25202 5
* 21586 25203
s 25204
= 1 25185
* 23245 1
s 25207
* 127 25208
+ 25209 1
* 23245 25210
s 25211
* 23247 25208
= 25212 25213
* 21888 1
s 25215
* 5 25216
+ 25217 1
* 21888 25218
s 25219
* 21888 5
s 25221
* 25222 25216
= 25220 25223
all 25224
spec 557 21586 2307
spec 25225 112 25226
spec 25214 5 25227
refl 25205
law 25229
subst 25206 25205 25201 25228 25230
* 23247 25156
= 23275 25232
imp 25233 89
all 25234
imp 25235 89
* 21888 278
s 25237
= 25195 25238
imp 25239 89
all 25240
imp 25241 89
* 25238 5
= 25195 25243
imp 25244 89
all 25245
imp 25246 89
imp 25242 25247
= 23205 17
imp 25249 89
all 25250
imp 25251 89
= 23205 69
imp 25253 89
all 25254
imp 25255 89
imp 25252 25256
all 25257
* 193 255
s 25259
spec 397 25260 2307
spec 25258 22962 25261
spec 25248 25200 25262
= 7 278
imp 25264 89
all 25265
imp 25266 89
= 25170 25238
imp 25268 89
all 25269
imp 25270 89
imp 23274 25271
spec 25272 1 2307
spec 209 127 22848
spec 400 1 2307
spec 399 127 25275
mp 25154 25276 2307
mp 20968 25274 25277
mp 12337 25278 2307
mp 25267 25273 25279
mp 23279 25263 25280
mp 25236 2307 25281
intro 25282
* 21888 112
s 25284
* 25238 25285
= 25170 25286
imp 25287 89
all 25288
imp 25289 89
subst 3011 1 127 2307 3019
* 933 290
s 25292
* 25293 1
= 25294 5
imp 25295 89
all 25296
imp 25297 89
* 25200 22962
= 1 25232
* 23247 1
* 1 23247
= 25301 25302
spec 66 22962 2307
spec 25303 25200 25304
refl 25201
law 25306
subst 25300 25201 25299 25305 25307
* 20822 1
= 25309 25156
imp 25310 89
all 25311
imp 25312 89
= 25294 25285
imp 25314 89
all 25315
imp 25316 89
* 25285 5
= 25294 25318
imp 25319 89
all 25320
imp 25321 89
imp 25317 25322
* 935 288
s 25324
* 25325 1
= 25326 17
imp 25327 89
all 25328
imp 25329 89
= 25326 69
imp 25331 89
all 25332
imp 25333 89
imp 25330 25334
all 25335
spec 397 20793 2307
spec 25336 25200 25337
spec 25323 22962 25338
* 20793 17
= 25340 25200
spec 25311 17 2307
mp 25341 25342 2307
intro 25343
mp 25313 25339 25344
subst 25298 25299 25201 25308 25345
subst 25290 127 1 25291 25346
mp 25236 2307 25347
intro 25348
mp 12337 25283 25349
intro 25350
dne 25351
subst 25199 25201 25205 25231 25352
intro 25353
gen 25354
mp 25191 25194 25355
intro 25356
mp 25181 2307 25357
intro 25358
gen 25359
mp 25078 2307 25360
intro 25361
dne 25362
mp 25165 2307 25363
intro 25364
gen 25365
mp 25081 25150 25366
intro 25367
dne 25368
mp 25074 2307 25369
intro 25370
gen 25371
mp 24992 25059 25372
intro 25373
dne 25374
intro 25375
intro 25376
gen 25377
mp 25007 25055 25378
mp 24995 24999 25379
intro 25380
intro 25381
gen 25382
gen 25383
mp 587 24988 25384
intro 25385
s 148
* 17 25387
+ 25388 5
* 112 25389
s 25390
= 25391 1
* 5 1534
* 1 25393
+ 9366 14897
+ 25394 25395
+ 51 25396
s 495
* 25398 25387
= 1 25399
= 25399 1
+ 51 14897
+ 51 9366
* 25402 25403
+ 51 1480
+ 51 15164
* 25405 25406
= 25407 1
+ 25394 14897
+ 25403 25409
* 5 24079
+ 25411 1480
+ 25406 25412
= 25413 1
+ 9366 25409
+ 51 25415
+ 15164 25412
+ 51 25417
= 25418 233
+ 25411 1
+ 15164 25420
+ 15164 1
+ 25411 25422
= 25421 25423
+ 1478 8
+ 1478 1
+ 5 25426
= 25425 25427
all 25428
spec 34 9366 2307
spec 25429 25394 25430
spec 25424 14897 25431
refl 25416
law 25433
subst 25419 25415 25396 25432 25434
+ 25406 1
+ 51 25422
= 25436 25437
spec 9032 9366 9033
spec 25438 25409 25439
subst 25414 25416 25397 25435 25440
* 51 25403
* 14897 25403
+ 25442 25443
* 51 25406
* 1480 25406
+ 25445 25446
= 25447 1
+ 25403 25443
+ 25406 25446
= 25450 25436
= 25446 1
+ 14897 25394
spec 14924 25394 14925
* 14897 9366
+ 24368 25455
* 1480 51
* 1480 15164
+ 25457 25458
= 25459 1
+ 14897 25455
+ 1480 25458
= 25462 14922
= 25458 1
* 1 1534
* 5 25465
* 5 5587
* 17 25467
= 25468 1
* 64 1534
spec 24377 1534 24378
* 59 1534
* 69 5587
* 1 5587
= 25473 25474
= 70 9366
spec 66 5 2307
spec 25476 1 25477
refl 25472
law 25479
subst 25475 59 64 25478 25480
= 1 25473
spec 15283 1 15284
spec 84 1534 25483
subst 25482 25472 25466 25484 25480
subst 25469 25472 25470 25481 25485
subst 25469 25470 25394 25471 25486
* 17 9366
* 5 25488
* 112 15164
* 17 25490
= 25491 70
= 25490 1
* 9366 17
spec 15217 17 15218
* 70 17
* 148 112
= 25497 8892
refl 25496
law 25499
subst 25498 70 9366 9374 25500
= 1 25497
spec 15229 17 15235
subst 25502 25496 25488 25503 25500
subst 25493 25496 25494 25501 25504
subst 25493 25494 25465 25495 25505
refl 25489
law 25507
subst 25492 25488 25465 25506 25508
spec 15282 9366 15285
subst 25464 25489 25466 25509 25510
subst 25464 25466 25394 25487 25511
refl 25461
law 25513
subst 25463 25455 25394 25512 25514
+ 1 25458
= 25459 25516
spec 53 14897 2307
refl 25456
law 25519
subst 25517 24368 14897 25518 25520
subst 25460 25461 25453 25515 25521
* 1480 233
+ 25457 15280
= 25523 25524
* 15109 8
* 15109 5
+ 25527 24306
= 25526 25528
all 25529
spec 74 14897 2307
spec 25530 51 25531
spec 25525 9366 25532
subst 25452 25456 25453 25522 25533
subst 25452 25453 25409 25454 25534
refl 25449
law 25536
subst 25451 25443 25409 25535 25537
+ 1 25446
= 25447 25539
= 25445 1
* 51 9366
+ 9147 25542
* 51 15164
+ 9147 25544
= 25545 1
+ 51 25542
+ 51 25544
= 25548 233
spec 56 9366 2307
refl 25547
law 25551
subst 25549 25542 9366 25550 25552
+ 1 25544
= 25545 25554
refl 25543
law 25556
subst 25555 9147 51 9161 25557
subst 25546 25547 25403 25553 25558
spec 9168 9366 9174
subst 25541 25543 25403 25559 25560
refl 25444
law 25562
subst 25540 25442 25403 25561 25563
subst 25448 25449 25410 25538 25564
* 25405 1
+ 55 15280
= 25566 25567
spec 8925 14897 8926
spec 25568 25403 25569
subst 25408 25444 25410 25565 25570
subst 25408 25410 25397 25441 25571
* 25402 548
* 25405 25387
= 25574 25566
= 25387 1
+ 9366 51
+ 1 15164
= 25422 25578
spec 15 9366 2307
spec 25579 51 25580
s 9366
+ 15164 51
= 1 25583
= 25583 1
+ 9366 0
s 25586
+ 15164 0
s 25588
= 25589 193
add0 9366
law 25591
refl 25587
law 25593
subst 25590 25586 9366 25592 25594
addS 9366 0
law 25596
subst 25585 25587 25582 25595 25597
refl 25577
law 25599
subst 25584 25577 25582 25598 25600
= 25387 193
refl 548
law 25603
subst 25602 70 9366 9374 25604
subst 25576 25582 25577 25601 25605
subst 25576 25577 25403 25581 25606
refl 25573
law 25608
subst 25575 548 25403 25607 25609
* 1 25387
= 25399 25611
= 25398 1
+ 14897 51
spec 14924 51 14925
s 14897
+ 1480 51
= 1 25617
= 25617 1
+ 14897 0
s 25620
+ 1480 0
s 25622
= 25623 193
add0 14897
law 25625
refl 25621
law 25627
subst 25624 25620 14897 25626 25628
addS 14897 0
law 25630
subst 25619 25621 25616 25629 25631
refl 25614
law 25633
subst 25618 25614 25616 25632 25634
= 25398 193
refl 553
law 25637
subst 25636 69 14897 14902 25638
subst 25613 25616 25614 25635 25639
subst 25613 25614 25402 25615 25640
refl 554
law 25642
subst 25612 553 25402 25641 25643
subst 25401 25573 25404 25610 25644
subst 25401 25404 25397 25572 25645
subst 25400 554 25397 25646 25643
+ 25396 51
+ 15164 1480
+ 25411 25649
+ 25650 51
= 25651 1
+ 51 25395
+ 25394 25653
+ 25411 233
+ 51 25420
= 25655 25656
* 17 24100
+ 25658 8
+ 25658 1
+ 5 25660
= 25659 25661
all 25662
spec 34 25394 2307
spec 25663 51 25664
spec 25657 25395 25665
+ 25395 51
+ 25394 25667
+ 25649 51
+ 25411 25669
= 25670 25420
= 25669 1
+ 9366 25402
+ 15164 233
= 25674 25437
spec 25429 51 25430
spec 25675 14897 25676
+ 9366 25614
+ 15164 25617
= 25679 25422
refl 25678
law 25681
subst 25680 25614 25402 25615 25682
+ 25649 1
+ 15164 14922
= 25684 25685
+ 1478 5
+ 25687 1
= 25688 25425
all 25689
spec 23 9366 2307
spec 25690 14897 25691
spec 25686 51 25692
subst 25672 25678 25673 25683 25693
subst 25672 25673 25653 25677 25694
refl 25668
law 25696
subst 25671 25667 25653 25695 25697
+ 25650 1
+ 25411 25684
= 25699 25700
+ 25658 5
+ 25702 1
= 25703 25659
all 25704
spec 23 25394 2307
spec 25705 25395 25706
spec 25701 51 25707
subst 25652 25668 25654 25698 25708
subst 25652 25654 25397 25666 25709
s 25396
= 1 25651
+ 25396 0
s 25713
+ 25650 0
s 25715
= 25716 193
add0 25396
law 25718
refl 25714
law 25720
subst 25717 25713 25396 25719 25721
addS 25396 0
law 25723
subst 25652 25714 25711 25722 25724
refl 25648
law 25726
subst 25712 25648 25711 25725 25727
= 25391 193
= 25390 1
* 1 14897
+ 25731 5
+ 1 25732
* 17 25733
* 5 1480
+ 25735 17
+ 5 25736
* 112 25737
= 25738 1
* 17 25732
+ 70 25740
* 112 25736
+ 148 25742
= 25743 1
+ 9366 25740
+ 15164 25742
= 25746 25422
= 25742 1
* 17 25731
+ 25749 69
* 112 25735
+ 25751 495
= 25752 1
+ 25394 69
+ 25411 495
= 25755 25420
refl 25754
law 25757
subst 25756 69 14897 14902 25758
+ 1 495
= 25752 25760
= 25751 1
* 17 14897
* 1 25763
* 5 24757
= 25765 59
= 24757 1
* 14897 17
spec 15282 17 15285
* 69 17
= 24763 8892
refl 25770
law 25772
subst 25771 69 14897 14902 25773
= 1 24763
spec 15296 17 15297
subst 25775 25770 25763 25776 25773
subst 25767 25770 25768 25774 25777
subst 25767 25768 25393 25769 25778
refl 25764
law 25780
subst 25766 25763 25393 25779 25781
* 9366 14897
spec 15217 14897 15218
* 70 14897
* 148 1480
= 25786 24078
refl 25785
law 25788
subst 25787 70 9366 9374 25789
= 1 25786
spec 15229 14897 15235
subst 25791 25785 25749 25792 25789
subst 25762 25785 25783 25790 25793
subst 25762 25783 25764 25784 25794
subst 25762 25764 25394 25782 25795
refl 25750
law 25797
subst 25761 25749 25394 25796 25798
subst 25753 25754 25409 25759 25799
+ 25735 1
* 112 25801
+ 25751 386
= 25802 25803
spec 15249 25731 15250
spec 25804 5 25805
subst 25748 25750 25409 25800 25806
refl 25745
law 25808
subst 25747 25740 25409 25807 25809
+ 1 25742
= 25743 25811
refl 25741
law 25813
subst 25812 70 9366 9374 25814
subst 25744 25745 25415 25810 25815
spec 15249 1 15250
spec 23529 25732 25817
subst 25739 25741 25415 25816 25818
subst 25739 25415 25396 25432 25819
= 25390 386
= 25389 1
+ 25732 1
+ 25736 5
= 25824 1
+ 25731 13
+ 25735 8
+ 5 25801
= 25827 25828
* 17 15109
+ 25830 8
+ 25830 1
+ 5 25832
= 25831 25833
all 25834
spec 34 25731 2307
spec 25835 1 25836
spec 25829 5 25837
+ 25731 8
+ 25735 18
= 25840 25801
refl 25839
law 25842
subst 25841 8 13 23688 25843
+ 25736 1
+ 25735 25
= 25845 25846
+ 25830 5
+ 25848 1
= 25849 25831
all 25850
spec 23 25731 2307
spec 25851 5 25852
spec 25847 1 25853
subst 25825 25839 25826 25844 25854
subst 25825 25826 25733 25838 25855
= 25389 13
= 25388 1
* 5 25403
* 17 25406
= 25860 1
+ 5 25731
spec 22874 25731 22875
* 5 9366
+ 23513 25864
* 17 15164
+ 23516 25866
= 25867 1
+ 5 25864
+ 17 25866
= 25870 25
= 25866 1
* 64 17
spec 24377 17 24378
* 59 17
* 69 112
= 25876 8892
refl 25875
law 25878
subst 25877 59 64 25478 25879
= 1 25876
spec 84 17 25483
subst 25881 25875 25864 25882 25879
subst 25872 25875 25873 25880 25883
subst 25872 25873 25731 25874 25884
refl 25869
law 25886
subst 25871 25864 25731 25885 25887
+ 1 25866
= 25867 25889
refl 25865
law 25891
subst 25890 23513 5 23539 25892
subst 25868 25869 25862 25888 25893
spec 23546 9366 23547
subst 25861 25865 25862 25894 25895
subst 25861 25862 25732 25863 25896
= 25388 70
refl 549
law 25899
subst 25898 548 25403 25607 25900
subst 25858 25859 25732 25897 25901
refl 550
law 25903
subst 25857 549 25732 25902 25904
subst 25822 25823 25733 25856 25905
refl 551
law 25907
subst 25821 550 25733 25906 25908
subst 25730 25734 25396 25820 25909
refl 552
law 25911
subst 25729 551 25396 25910 25912
subst 25392 25711 25648 25728 25913
subst 25392 25648 25397 25710 25914
subst 25392 25397 554 25647 25915
gen 25916
gen 25917
gen 25918
mp 558 25386 25919
intro 25920
* 257 5
* 20793 1
s 25923
= 25922 25924
imp 25925 89
all 25926
imp 25927 89
imp 25928 89
all 25929
imp 25930 89
= 58 278
imp 25932 89
all 25933
spec 21583 193 2307
spec 368 1 2307
mp 368 25935 25936
= 113 127
imp 25938 89
all 25939
imp 25940 89
imp 764 186
imp 21417 25942
spec 25040 17 25041
spec 25943 112 25944
+ 193 5
= 25946 17
spec 567 5 2307
+ 6 17
= 25949 1
+ 51 13
+ 168 5
= 1 25952
= 25952 1
+ 14524 5
= 25955 1
+ 51 18
= 25957 233
refl 9030
law 25959
subst 25958 8 13 23688 25960
+ 14524 1
+ 51 25
= 25962 25963
spec 9032 5 9033
spec 25964 1 25965
subst 25956 9030 25951 25961 25966
= 25952 13
= 168 1
spec 22874 51 22875
+ 17 51
= 1 25971
= 25971 1
s 9386
+ 17 0
s 25975
= 25976 193
refl 25974
law 25978
subst 25977 9386 5 9388 25979
addS 5 0
law 25981
subst 25973 25974 6 25980 25982
refl 1535
law 25984
subst 25972 1535 6 25983 25985
subst 25969 1535 8921 25970 25986
refl 7
law 25988
subst 25968 6 8921 25987 25989
subst 25954 9029 25951 25967 25990
subst 25953 7 25951 25991 25989
+ 233 5
spec 9032 1 9033
spec 9031 5 25994
= 25949 42
= 6 1
spec 15 1 2307
spec 14 51 25998
= 1 1535
= 1535 1
+ 1 0
s 26002
= 25974 193
add0 1
law 26005
refl 26003
law 26007
subst 26004 26002 1 26006 26008
addS 1 0
law 26010
subst 26001 26003 193 26009 26011
refl 1532
law 26013
subst 26000 1532 193 26012 26014
subst 25997 1532 233 25999 26015
refl 25946
law 26017
subst 25996 193 233 26016 26018
subst 25950 25993 25951 25995 26019
subst 25950 25951 7 25992 26020
subst 25950 7 17 2307 26021
mp 25947 25948 26022
intro 26023
mp 569 25945 26024
mp 25941 26025 2307
mp 22896 25937 26026
* 16848 5
s 25309
= 26028 26029
imp 26030 89
all 26031
imp 26032 89
imp 26033 89
all 26034
imp 26035 89
* 257 1
* 256 256
* 256 26038
s 26039
= 26037 26040
imp 26041 89
all 26042
= 233 256
imp 26044 89
all 26045
imp 26046 89
spec 493 526 2307
= 233 709
imp 26049 89
all 26050
imp 26051 89
imp 377 26052
imp 23071 26053
spec 384 168 2307
spec 26054 278 26055
mp 23067 26056 23102
mp 21630 26057 2307
mp 26047 26048 26058
* 16925 5
s 25294
= 26060 26061
imp 26062 89
all 26063
imp 26064 89
imp 26065 89
all 26066
imp 26067 89
* 702 17
* 702 16847
* 26069 26070
+ 26071 5
* 16848 26072
= 26073 26029
imp 26074 89
all 26075
imp 26076 89
* 249 5
* 249 256
* 26078 26079
+ 26080 1
spec 26066 26081 2307
* 257 26081
* 20793 26080
s 26084
= 26083 26085
spec 26075 26080 2307
= 26073 1
* 257 26080
+ 26089 26037
* 16848 26071
+ 26091 26028
= 26092 1
+ 26089 26040
* 16847 16847
* 16847 26095
s 26096
+ 26091 26097
= 26098 1
* 655 26080
s 26100
+ 26089 26101
* 19194 26071
s 26103
+ 26091 26104
= 26105 1
+ 257 655
* 26107 26080
s 26108
+ 16848 19194
* 26110 26071
s 26111
* 1 26071
s 26113
= 26112 26114
= 1 20822
= 20822 1
+ 249 168
* 26118 255
s 26119
+ 702 249
* 26121 262
s 26122
= 26123 1
+ 256 655
s 26125
= 1 26110
+ 16848 1
+ 16847 1
s 26129
= 26128 26130
spec 11 256 2307
spec 26131 655 26132
refl 26107
law 26134
subst 26127 26107 26126 26133 26135
= 26123 193
* 26121 1
+ 712 435
= 26138 26139
+ 704 5
* 26141 1
+ 22317 59
= 26142 26143
all 26144
spec 80 249 2307
spec 26145 168 26146
spec 26140 255 26147
refl 26120
law 26149
subst 26137 26119 26125 26148 26150
subst 26124 26126 26107 26136 26151
s 6596
= 20822 26153
+ 249 17
s 26155
= 1 26121
addS 249 17
law 26158
refl 26118
law 26160
subst 26157 26118 26156 26159 26161
= 704 193
+ 702 112
= 1 26164
refl 26155
law 26166
subst 26165 26155 127 2307 26167
subst 26163 127 26155 26168 14487
subst 14462 26156 26118 26162 26169
refl 20793
law 26171
subst 26154 702 26118 26170 26172
subst 26117 26120 26107 26152 26173
subst 26116 20793 26107 26174 26172
refl 26109
law 26176
subst 26115 26107 20793 26175 26177
+ 26089 26100
s 26179
+ 26091 26103
s 26181
= 26182 193
= 1 26111
* 26110 1
* 16848 1
* 19194 1
+ 26186 26187
= 26185 26188
+ 16925 5
* 26190 1
* 16925 1
+ 26192 59
= 26191 26193
all 26194
spec 80 257 2307
spec 26195 655 26196
spec 26189 26080 26197
refl 26108
law 26199
subst 26184 26108 26179 26198 26200
refl 26180
law 26202
subst 26183 26179 26108 26201 26203
addS 26089 26100
law 26205
subst 26106 26180 26109 26204 26206
subst 26106 26109 26085 26178 26207
+ 26091 193
= 26098 26209
= 1 26103
= 26103 1
* 168 26078
* 255 26079
* 26213 26214
* 262 26070
* 1 26216
= 26217 26096
* 249 26069
= 1 26219
= 26219 1
* 168 5
* 249 26222
* 249 17
* 702 26224
= 26225 712
refl 26223
law 26227
subst 26226 26222 255 2307 26228
+ 25735 15164
+ 14897 26230
+ 5 26231
= 1 26225
= 26225 1
+ 5 14897
* 24226 26235
* 14460 24081
= 26237 1
+ 26235 26230
+ 24081 1
+ 17 14922
= 26240 26241
spec 23426 14897 23427
spec 26242 26230 26243
* 51 26235
* 112 26235
+ 26245 26246
* 51 24081
* 127 24081
+ 26248 26249
= 26250 1
+ 26235 26246
+ 24081 26249
= 26253 26240
= 26249 1
+ 15164 25735
+ 1 1478
= 25426 26257
spec 15 15164 2307
spec 26258 25735 26259
* 112 14897
+ 148 26261
* 127 1480
+ 146 26263
= 26264 1
+ 15164 26261
+ 1478 26263
= 26267 25426
= 26263 1
* 5 495
* 17 1511
= 26271 70
refl 26270
law 26273
subst 26272 495 1480 15411 26274
* 15164 17
* 1478 1
* 17 1515
= 26277 26278
spec 15283 112 15284
spec 26279 17 26280
* 148 17
* 146 112
= 26283 8892
refl 26282
law 26285
subst 26284 148 15164 24798 26286
= 1 26283
* 146 1
* 127 70
= 26289 26290
spec 24773 5 24774
spec 26291 17 26292
subst 26288 26282 26261 26293 26286
subst 26269 26282 26276 26287 26294
subst 26269 26276 26270 26281 26295
subst 26269 26270 25735 26275 26296
refl 26266
law 26298
subst 26268 26261 25735 26297 26299
+ 1 26263
= 26264 26301
refl 26262
law 26303
subst 26302 148 15164 24798 26304
subst 26265 26266 26256 26300 26305
* 127 25
+ 146 1515
= 26307 26308
* 278 8
+ 1364 1340
= 26310 26311
all 26312
spec 74 112 2307
spec 26313 5 26314
spec 26309 14897 26315
subst 26255 26262 26256 26306 26316
subst 26255 26256 26230 26260 26317
refl 26252
law 26319
subst 26254 26246 26230 26318 26320
+ 1 26249
= 26250 26322
= 26248 1
* 51 14897
+ 234 26325
+ 13997 24843
= 26327 1
+ 5 26325
+ 17 24843
= 26330 25
spec 56 14897 2307
refl 26329
law 26333
subst 26331 26325 14897 26332 26334
+ 1 24843
= 26327 26336
refl 26326
law 26338
subst 26337 234 5 24857 26339
subst 26328 26329 26235 26335 26340
spec 24864 14897 24865
subst 26324 26326 26235 26341 26342
refl 26247
law 26344
subst 26323 26245 26235 26343 26345
subst 26251 26252 26239 26321 26346
spec 24959 26235 24960
subst 26238 26247 26239 26347 26348
subst 26238 26239 26232 26244 26349
* 24226 26222
* 14460 26224
= 26352 24957
= 26224 1
* 14524 5
* 24226 17
= 26356 1
+ 234 69
+ 13997 495
= 26359 1
+ 5 69
+ 17 495
= 26362 25
refl 26361
law 26364
subst 26363 69 14897 14902 26365
= 26359 25760
refl 26358
law 26368
subst 26367 234 5 24857 26369
subst 26360 26361 26235 26366 26370
= 24938 24941
spec 8925 17 8926
spec 26372 5 26373
subst 26357 26358 26235 26371 26374
= 26224 9366
= 249 1
spec 15919 51 15920
= 1 2127
= 2127 1
= 24426 193
add0 17
law 26382
refl 25976
law 26384
subst 26381 25975 17 26383 26385
addS 17 0
law 26387
subst 26380 25976 168 26386 26388
refl 25971
law 26390
subst 26379 25971 168 26389 26391
subst 26377 25971 14524 26378 26392
refl 26222
law 26394
subst 26376 168 14524 26393 26395
subst 26354 26355 26235 26375 26396
refl 26351
law 26398
subst 26353 26222 26235 26397 26399
* 1 26224
= 26225 26401
subst 26402 249 24226 24439 26228
subst 26234 26351 26236 26400 26403
subst 26234 26236 26232 26350 26404
subst 26233 26223 26232 26405 26228
+ 5 15164
* 14524 26407
+ 17 1478
* 24226 26409
= 26410 1
+ 14897 25735
+ 26407 26412
+ 1480 25830
+ 26409 26414
= 26415 1
+ 15164 26412
+ 5 26417
+ 1478 26414
+ 17 26419
= 26420 25
= 26419 1
+ 14897 26256
+ 1478 25830
+ 1480 26424
= 26425 14922
refl 26423
law 26427
subst 26426 26256 26230 26260 26428
+ 1478 14922
+ 1480 25426
= 26430 26431
+ 15107 8
+ 5 15315
= 26433 26434
all 26435
spec 34 15164 2307
spec 26436 14897 26437
spec 26432 25735 26438
subst 26422 26423 26231 26429 26439
refl 26418
law 26441
subst 26421 26417 26231 26440 26442
+ 26409 1
+ 17 25426
= 26444 26445
spec 23426 15164 23427
spec 26446 26412 26447
subst 26416 26418 26232 26443 26448
* 51 26407
* 17 26407
+ 26450 26451
* 51 26409
* 112 26409
+ 26453 26454
= 26455 1
+ 26407 26451
+ 26409 26454
= 26458 26444
= 26454 1
+ 69 25866
* 112 1478
+ 495 26462
= 26463 1
+ 14897 25866
+ 1480 26462
= 26466 14922
= 26462 1
* 14897 112
spec 15282 112 15285
* 495 127
= 26471 15408
refl 25876
law 26473
subst 26472 69 14897 14902 26474
= 1 26471
spec 15296 112 15297
subst 26476 25876 25866 26477 26474
subst 26468 25876 26469 26475 26478
subst 26468 26469 25735 26470 26479
refl 26465
law 26481
subst 26467 25866 25735 26480 26482
+ 1 26462
= 26463 26484
refl 26461
law 26486
subst 26485 69 14897 14902 26487
subst 26464 26465 26412 26483 26488
* 112 25
+ 495 386
= 26490 26491
spec 15249 5 15250
spec 26492 15164 26493
subst 26460 26461 26412 26489 26494
refl 26457
law 26496
subst 26459 26451 26412 26495 26497
+ 1 26454
= 26455 26499
= 26453 1
+ 234 25544
* 51 1478
+ 13997 26503
= 26504 1
+ 5 25544
+ 17 26503
= 26507 25
spec 56 15164 2307
refl 26506
law 26510
subst 26508 25544 15164 26509 26511
+ 1 26503
= 26504 26513
refl 26502
law 26515
subst 26514 234 5 24857 26516
subst 26505 26506 26407 26512 26517
spec 24864 15164 24865
subst 26501 26502 26407 26518 26519
refl 26452
law 26521
subst 26500 26450 26407 26520 26522
subst 26456 26457 26413 26498 26523
spec 26372 26407 26373
subst 26411 26452 26413 26524 26525
subst 26411 26413 26232 26449 26526
* 14524 26078
* 24226 26069
= 26529 24938
= 26069 1
* 24226 5
* 14460 17
= 26533 1
+ 234 148
+ 13997 146
= 26536 1
+ 5 148
+ 17 146
= 26539 25
refl 26538
law 26541
subst 26540 148 15164 24798 26542
+ 1 146
= 26536 26544
refl 26535
law 26546
subst 26545 234 5 24857 26547
subst 26537 26538 26407 26543 26548
spec 24959 5 24960
subst 26534 26535 26407 26549 26550
= 26069 9366
refl 26078
law 26553
subst 26552 249 24226 24439 26554
subst 26531 26532 26407 26551 26555
refl 26528
law 26557
subst 26530 26078 26407 26556 26558
* 1 26069
= 26219 26560
refl 26213
law 26562
subst 26561 168 14524 26393 26563
subst 26221 26528 26408 26559 26564
subst 26221 26408 26232 26527 26565
subst 26221 26232 26223 26406 26566
subst 26221 26223 256 26229 26567
subst 26220 26213 256 26568 26563
* 16847 1
= 26570 26096
= 1 26216
= 26216 1
* 255 249
* 26574 256
* 262 702
* 26576 16847
* 1 16847
= 26577 26578
= 2265 6596
spec 66 255 2307
spec 26580 249 26581
refl 26575
law 26583
subst 26579 26574 256 26582 26584
= 1 26577
* 26576 1
* 262 712
= 26587 26588
* 291 1
* 290 59
= 26590 26591
all 26592
spec 86 255 2307
spec 26593 249 26594
spec 26589 256 26595
subst 26586 26575 26214 26596 26584
subst 26573 26575 26038 26585 26597
refl 26214
law 26599
subst 26572 26214 26038 26598 26600
refl 26039
law 26602
subst 26571 26038 26214 26601 26603
subst 26218 256 26213 26569 26604
* 26069 1
* 19194 26606
* 26219 2265
= 26607 26608
* 20752 59
* 709 2547
= 26610 26611
all 26612
* 22314 59
* 20924 70
= 26614 26615
all 26616
all 26617
spec 501 168 2307
spec 26618 255 26619
spec 26613 26078 26620
spec 26609 26079 26621
subst 26212 26215 26039 26605 26622
refl 26100
law 26624
subst 26211 26100 26039 26623 26625
refl 26094
law 26627
subst 26210 26039 26100 26626 26628
subst 26099 26102 26085 26208 26629
+ 26091 1
= 26092 26631
refl 26090
law 26633
subst 26632 26037 26040 2307 26634
subst 26093 26094 26085 26630 26635
+ 26071 1
* 16848 26637
+ 26091 26186
= 26638 26639
* 16925 8
+ 26060 26192
= 26641 26642
all 26643
spec 74 257 2307
spec 26644 26080 26645
spec 26640 1 26646
subst 26088 26090 26085 26636 26647
mp 26086 26087 26648
intro 26649
mp 26077 26082 26650
intro 26651
mp 26068 2307 26652
intro 26653
gen 26654
mp 26043 26059 26655
intro 26656
dne 26657
mp 26036 2307 26658
intro 26659
gen 26660
mp 25934 26027 26661
intro 26662
dne 26663
mp 25931 2307 26664
intro 26665
gen 26666
mp 524 2307 26667
intro 26668
dne 26669
intro 26670
intro 26671
intro 26672
intro 26673
gen 26674
gen 26675
gen 26676
gen 26677
mp 547 25921 26678
intro 26679
* 1511 69
= 26681 1
* 112 83
* 112 69
* 127 26684
= 26685 1
* 112 24376
* 146 148
= 1 26688
spec 26291 70 26292
refl 497
law 26691
subst 26689 497 26687 26690 26692
= 26685 1515
= 26684 1
* 17 148
= 1 26696
= 26696 1
= 26696 70
refl 24376
law 26700
subst 26699 70 9366 9374 26701
subst 26698 25864 25731 25885 26702
subst 26697 24376 25731 26703 26701
* 17 64
= 26261 1
* 1 69
= 26270 59
refl 26707
law 26709
subst 26708 69 14897 14902 26710
* 9366 5
spec 15217 5 15218
* 70 5
= 26282 9366
refl 26714
law 26716
subst 26715 70 9366 9374 26717
= 1 26282
spec 15229 5 15235
subst 26719 26714 26705 26720 26717
subst 26706 26714 26712 26718 26721
subst 26706 26712 26707 26713 26722
subst 26706 26707 25731 26711 26723
= 26684 386
refl 83
law 26726
subst 26725 59 64 25478 26727
subst 26695 26705 25731 26724 26728
subst 26695 25731 24376 26704 26729
refl 26683
law 26731
subst 26694 83 24376 26730 26732
subst 26686 26687 497 26693 26733
spec 24772 59 24775
subst 26682 26683 497 26734 26735
gen 26736
gen 26737
gen 26738
gen 26739
mp 502 26680 26740
intro 26741
spec 484 1 2307
mp 377 26743 2307
* 168 1
* 17 1534
s 26746
= 26745 26747
imp 26748 89
all 26749
imp 26750 89
s 59
* 6 26752
= 26753 488
spec 26749 26752 2307
s 64
* 193 26756
* 1 1
* 1 26758
s 26759
= 26757 26760
subst 2810 5 193 2307 2934
* 6 5
s 26763
* 20045 26764
= 26765 1
+ 26758 26759
+ 26758 26767
+ 26758 26768
+ 1 26769
+ 1 26770
+ 1 26771
+ 51 26772
+ 51 26773
* 193 193
* 193 26775
s 26776
* 6 6
* 6 26778
s 26779
= 1 26780
= 26780 1
+ 26773 51
+ 486 487
+ 486 26784
+ 486 26785
+ 5 26786
+ 5 26787
+ 5 26788
+ 51 26789
+ 26790 51
= 26791 1
+ 26772 51
+ 51 26793
+ 26789 51
+ 51 26795
= 26796 233
= 26795 1
+ 51 26771
+ 1 26799
spec 24894 26771 24896
+ 26771 51
+ 1 26802
+ 26788 51
+ 5 26804
= 26805 8
= 26804 1
+ 51 26770
+ 1 26808
spec 24894 26770 24896
+ 26770 51
+ 1 26811
+ 26787 51
+ 5 26813
= 26814 8
= 26813 1
+ 51 26769
+ 1 26817
spec 24894 26769 24896
+ 26769 51
+ 1 26820
+ 26786 51
+ 5 26822
= 26823 8
= 26822 1
+ 51 26768
+ 26758 26826
+ 486 233
+ 486 1
+ 51 26829
= 26828 26830
+ 1534 8
+ 1534 1
+ 5 26833
= 26832 26834
all 26835
spec 34 26758 2307
spec 26836 51 26837
spec 26831 26768 26838
+ 26768 51
+ 26758 26840
+ 26785 51
+ 486 26842
= 26843 26829
= 26842 1
+ 51 26767
+ 26758 26846
spec 26831 26767 26838
+ 26767 51
+ 26758 26849
+ 26784 51
+ 486 26851
= 26852 26829
= 26851 1
+ 51 26759
+ 26758 26855
spec 26831 26759 26838
+ 26759 51
+ 26758 26858
+ 487 51
+ 486 26860
= 26861 26829
+ 487 1
+ 1 487
= 26863 26864
spec 15 26759 2307
spec 26865 51 26866
refl 26859
law 26868
subst 26862 26858 26855 26867 26869
+ 26784 1
+ 486 26863
= 26871 26872
+ 1534 5
+ 26874 1
= 26875 26832
all 26876
spec 23 26758 2307
spec 26877 26759 26878
spec 26873 51 26879
subst 26854 26859 26856 26870 26880
subst 26854 26856 26846 26857 26881
refl 26850
law 26883
subst 26853 26849 26846 26882 26884
+ 26785 1
+ 486 26871
= 26886 26887
spec 26877 26767 26878
spec 26888 51 26889
subst 26845 26850 26847 26885 26890
subst 26845 26847 26826 26848 26891
refl 26841
law 26893
subst 26844 26840 26826 26892 26894
+ 26786 1
+ 486 26886
= 26896 26897
spec 26877 26768 26878
spec 26898 51 26899
subst 26825 26841 26827 26895 26900
subst 26825 26827 26817 26839 26901
refl 26821
law 26903
subst 26824 26820 26817 26902 26904
+ 26787 1
+ 5 26896
= 26906 26907
spec 22 26769 23462
spec 26908 51 26909
subst 26816 26821 26818 26905 26910
subst 26816 26818 26808 26819 26911
refl 26812
law 26913
subst 26815 26811 26808 26912 26914
+ 26788 1
+ 5 26906
= 26916 26917
spec 22 26770 23462
spec 26918 51 26919
subst 26807 26812 26809 26915 26920
subst 26807 26809 26799 26810 26921
refl 26803
law 26923
subst 26806 26802 26799 26922 26924
+ 26789 1
+ 5 26916
= 26926 26927
spec 22 26771 23462
spec 26928 51 26929
subst 26798 26803 26800 26925 26930
subst 26798 26800 26773 26801 26931
refl 26794
law 26933
subst 26797 26793 26773 26932 26934
+ 26790 1
+ 51 26926
= 26936 26937
spec 9032 26772 9033
spec 26938 51 26939
subst 26792 26794 26774 26935 26940
s 26773
= 1 26791
+ 26773 0
s 26944
+ 26790 0
s 26946
= 26947 193
add0 26773
law 26949
refl 26945
law 26951
subst 26948 26944 26773 26950 26952
addS 26773 0
law 26954
subst 26792 26945 26942 26953 26955
refl 26783
law 26957
subst 26943 26783 26942 26956 26958
= 26780 193
= 26779 1
+ 1 26758
+ 1 26962
+ 51 26963
* 233 26964
+ 5 486
+ 5 26966
+ 51 26967
* 8921 26968
= 26969 1
+ 1 26768
+ 26964 26971
+ 5 26785
+ 26968 26973
= 26974 1
+ 26963 26971
+ 51 26976
+ 26967 26973
+ 51 26978
= 26979 233
= 26978 1
+ 26962 26971
+ 1 26982
+ 26966 26973
+ 5 26984
= 26985 8
= 26984 1
+ 26758 26971
+ 1 26988
+ 486 26973
+ 5 26990
= 26991 8
+ 486 8
+ 5 26829
= 26993 26994
spec 26836 1 26837
spec 26995 26768 26996
refl 26989
law 26998
subst 26992 26988 26770 26997 26999
+ 26966 1
= 27001 26994
spec 22 26758 23462
spec 27002 26971 27003
subst 26987 26989 26771 27000 27004
refl 26983
law 27006
subst 26986 26982 26771 27005 27007
+ 26967 1
+ 5 27001
= 27009 27010
spec 22 26962 23462
spec 27011 26971 27012
subst 26981 26983 26772 27008 27013
refl 26977
law 27015
subst 26980 26976 26772 27014 27016
+ 26968 1
+ 51 27009
= 27018 27019
spec 9032 26963 9033
spec 27020 26971 27021
subst 26975 26977 26773 27017 27022
* 51 26964
* 1 26964
+ 27024 27025
* 51 26968
* 5 26968
+ 27027 27028
= 27029 1
+ 26964 27025
+ 26968 27028
= 27032 27018
= 27028 1
* 1 26963
+ 52 27035
* 5 26967
+ 23513 27037
= 27038 1
+ 1 27035
+ 5 27037
= 27041 8
= 27037 1
* 1 26962
+ 26758 27044
* 5 26966
+ 486 27046
= 27047 26829
* 5 8
+ 486 59
= 27049 27050
spec 73 1 23567
spec 27051 26758 27052
refl 27045
law 27054
subst 27048 27044 26767 27053 27055
spec 27051 26962 27052
subst 27043 27045 26768 27056 27057
refl 27040
law 27059
subst 27042 27035 26768 27058 27060
+ 1 27037
= 27038 27062
refl 27036
law 27064
subst 27063 52 1 23575 27065
subst 27039 27040 26971 27061 27066
spec 23582 26963 23583
subst 27034 27036 26971 27067 27068
refl 27031
law 27070
subst 27033 27025 26971 27069 27071
+ 1 27028
= 27029 27073
= 27027 1
* 51 26963
+ 9147 27076
* 51 26967
+ 9147 27078
= 27079 1
+ 51 27076
+ 51 27078
= 27082 233
= 27078 1
* 51 26962
+ 55 27085
* 51 26966
+ 234 27087
= 27088 1
+ 1 27085
+ 5 27087
= 27091 8
= 27087 1
* 51 26758
+ 55 27094
* 51 486
+ 234 27096
= 27097 1
+ 1 27094
+ 5 27096
= 27100 8
spec 56 26758 2307
refl 27099
law 27103
subst 27101 27094 26758 27102 27104
+ 1 27096
= 27097 27106
refl 27095
law 27108
subst 27107 55 1 24009 27109
subst 27098 27099 26962 27105 27110
spec 9172 1 9173
spec 9171 26758 27112
subst 27093 27095 26962 27111 27113
refl 27090
law 27115
subst 27092 27085 26962 27114 27116
+ 1 27087
= 27088 27118
refl 27086
law 27120
subst 27119 55 1 24009 27121
subst 27089 27090 26963 27117 27122
spec 9171 26962 27112
subst 27084 27086 26963 27123 27124
refl 27081
law 27126
subst 27083 27076 26963 27125 27127
+ 1 27078
= 27079 27129
refl 27077
law 27131
subst 27130 9147 51 9161 27132
subst 27080 27081 26964 27128 27133
spec 9168 26963 9174
subst 27075 27077 26964 27134 27135
refl 27026
law 27137
subst 27074 27024 26964 27136 27138
subst 27030 27031 26972 27072 27139
spec 8925 1 8926
spec 8924 26964 27141
subst 26970 27026 26972 27140 27142
subst 26970 26972 26773 27023 27143
* 233 26775
* 8921 26778
= 27146 8922
= 26778 1
* 233 233
* 8921 8921
= 27150 1
+ 233 26962
spec 9031 26962 25994
* 1 233
+ 9166 27154
* 51 8921
* 5 8921
+ 27156 27157
= 27158 1
+ 233 27154
+ 8921 27157
= 27161 9029
= 27157 1
+ 52 26758
+ 23513 486
+ 1 486
= 27165 27166
refl 27164
law 27168
subst 27167 52 1 23575 27169
spec 23582 1 23583
subst 27163 27164 26962 27170 27171
refl 27160
law 27173
subst 27162 27154 26962 27172 27174
+ 1 27157
= 27158 27176
= 27156 1
+ 9147 234
= 27179 1
+ 51 55
+ 51 234
= 27182 233
refl 27181
law 27184
subst 27183 55 1 24009 27185
+ 1 234
= 27179 27187
refl 9167
law 27189
subst 27188 9147 51 9161 27190
subst 27180 27181 233 27186 27191
spec 9168 1 9174
subst 27178 9167 233 27192 27193
refl 27155
law 27195
subst 27177 9166 233 27194 27196
subst 27159 27160 27152 27175 27197
spec 8924 233 27141
subst 27151 27155 27152 27198 27199
subst 27151 27152 26964 27153 27200
* 233 193
* 8921 6
= 27203 8922
refl 27202
law 27205
subst 27204 193 233 26016 27206
* 1 6
= 26778 27208
refl 26775
law 27210
subst 27209 193 233 26016 27211
subst 27148 27202 27149 27207 27212
subst 27148 27149 26964 27201 27213
refl 27145
law 27215
subst 27147 26775 26964 27214 27216
* 1 26778
= 26779 27218
refl 26776
law 27220
subst 27219 193 233 26016 27221
subst 26961 27145 26965 27217 27222
subst 26961 26965 26773 27144 27223
refl 26777
law 27225
subst 26960 26776 26773 27224 27226
subst 26782 26942 26783 26959 27227
subst 26782 26783 26774 26941 27228
subst 26781 26777 26774 27229 27226
+ 51 233
+ 51 26962
* 27231 27232
+ 51 8921
+ 51 26966
* 27234 27235
= 27236 1
+ 1 26971
+ 51 27238
+ 27232 27239
+ 5 26973
+ 51 27241
+ 27235 27242
= 27243 1
+ 26962 27239
+ 51 27245
+ 26966 27242
+ 51 27247
= 27248 233
= 27247 1
+ 26758 27239
+ 1 27251
+ 486 27242
+ 5 27253
= 27254 8
= 27253 1
+ 26758 27238
+ 51 27257
+ 486 27241
+ 51 27259
= 27260 233
= 27259 1
spec 26995 26971 26996
subst 27262 26989 26771 27000 27263
refl 27258
law 27265
subst 27261 27257 26771 27264 27266
spec 26831 27238 26838
subst 27256 27258 26799 27267 27268
refl 27252
law 27270
subst 27255 27251 26799 27269 27271
spec 27002 27239 27003
subst 27250 27252 26800 27272 27273
subst 27250 26800 26773 26801 27274
refl 27246
law 27276
subst 27249 27245 26773 27275 27277
+ 27235 1
+ 51 27001
= 27279 27280
spec 9032 26962 9033
spec 27281 27239 27282
subst 27244 27246 26774 27278 27283
* 51 27232
* 233 27232
+ 27285 27286
* 51 27235
* 8921 27235
+ 27288 27289
= 27290 1
+ 27232 27286
+ 27235 27289
= 27293 27279
= 27289 1
+ 1 26767
+ 27232 27296
+ 5 26784
+ 27235 27298
= 27299 1
+ 26962 27296
+ 51 27301
+ 26966 27298
+ 51 27303
= 27304 233
= 27303 1
+ 26758 27296
+ 1 27307
+ 486 27298
+ 5 27309
= 27310 8
spec 26995 26767 26996
refl 27308
law 27313
subst 27311 27307 26971 27312 27314
spec 27002 27296 27003
subst 27306 27308 27238 27315 27316
refl 27302
law 27318
subst 27305 27301 27238 27317 27319
spec 27281 27296 27282
subst 27300 27302 27239 27320 27321
* 1 27232
+ 27285 27323
* 5 27235
+ 27288 27325
= 27326 1
+ 27232 27323
+ 27235 27325
= 27329 27279
= 27325 1
+ 52 27044
+ 23513 27046
= 27333 1
+ 1 27044
+ 5 27046
= 27336 8
refl 27335
law 27338
subst 27337 27044 26767 27053 27339
+ 1 27046
= 27333 27341
refl 27332
law 27343
subst 27342 52 1 23575 27344
subst 27334 27335 27296 27340 27345
spec 23582 26962 23583
subst 27331 27332 27296 27346 27347
refl 27328
law 27349
subst 27330 27323 27296 27348 27350
+ 1 27325
= 27326 27352
= 27288 1
+ 9147 27085
+ 9147 27087
= 27356 1
+ 51 27085
+ 51 27087
= 27359 233
refl 27358
law 27361
subst 27360 27085 26962 27114 27362
= 27356 27118
refl 27355
law 27365
subst 27364 9147 51 9161 27366
subst 27357 27358 27232 27363 27367
spec 9168 26962 9174
subst 27354 27355 27232 27368 27369
refl 27324
law 27371
subst 27353 27285 27232 27370 27372
subst 27327 27328 27297 27351 27373
spec 8924 27232 27141
subst 27295 27324 27297 27374 27375
subst 27295 27297 27239 27322 27376
refl 27292
law 27378
subst 27294 27286 27239 27377 27379
+ 1 27289
= 27290 27381
refl 27287
law 27383
subst 27382 27285 27232 27370 27384
subst 27291 27292 27240 27380 27385
* 27234 1
+ 55 8922
= 27387 27388
spec 8925 233 8926
spec 27389 27232 27390
subst 27237 27287 27240 27386 27391
subst 27237 27240 26774 27284 27392
* 193 1
s 27394
* 27231 27395
* 27234 26764
= 27397 27387
= 26764 1
+ 26962 51
+ 26966 51
= 27401 1
+ 51 26758
+ 1 27403
spec 24894 26758 24896
+ 26758 51
+ 1 27406
+ 486 51
+ 5 27408
= 27409 8
= 26829 27166
spec 15 26758 2307
spec 27411 51 27412
refl 27407
law 27414
subst 27410 27406 27403 27413 27415
spec 27002 51 27003
subst 27402 27407 27404 27416 27417
subst 27402 27404 27232 27405 27418
s 26962
= 1 27401
+ 26962 0
s 27422
+ 26966 0
s 27424
= 27425 193
add0 26962
law 27427
refl 27423
law 27429
subst 27426 27422 26962 27428 27430
addS 26962 0
law 27432
subst 27402 27423 27420 27431 27433
refl 27400
law 27435
subst 27421 27400 27420 27434 27436
= 26764 193
= 26763 1
* 233 1
* 8921 5
= 27441 1
+ 55 26758
+ 234 486
= 27444 27166
refl 27443
law 27446
subst 27445 55 1 24009 27447
spec 8924 1 27141
subst 27442 27443 26962 27448 27449
= 26763 64
refl 27394
law 27452
subst 27451 193 233 26016 27453
subst 27439 27440 26962 27450 27454
refl 27395
law 27456
subst 27438 27394 26962 27455 27457
subst 27399 27420 27400 27437 27458
subst 27399 27400 27232 27419 27459
refl 27396
law 27461
subst 27398 27395 27232 27460 27462
* 1 26764
= 26765 27464
s 193
= 20045 1
+ 233 51
+ 8921 51
= 27469 1
+ 51 1532
+ 51 1535
= 27472 233
refl 27471
law 27474
subst 27473 1532 233 25999 27475
spec 9031 51 25994
subst 27470 27471 27231 27476 27477
s 233
= 1 27469
+ 233 0
s 27481
+ 8921 0
s 27483
= 27484 193
add0 233
law 27486
refl 27482
law 27488
subst 27485 27481 233 27487 27489
addS 233 0
law 27491
subst 27470 27482 27479 27490 27492
refl 27468
law 27494
subst 27480 27468 27479 27493 27495
= 20045 193
refl 27466
law 27498
subst 27497 193 233 26016 27499
subst 27467 27479 27468 27496 27500
subst 27467 27468 27231 27478 27501
* 27466 27395
refl 27503
law 27504
subst 27465 27466 27231 27502 27505
subst 26766 27396 27233 27463 27506
subst 26766 27233 26774 27393 27507
subst 26766 26774 26777 27230 27508
subst 26761 193 5 26762 27509
mp 26754 26755 27510
intro 27511
mp 26751 2307 27512
intro 27513
gen 27514
mp 196 26744 27515
intro 27516
dne 27517
intro 27518
gen 27519
mp 494 26742 27520
intro 27521
spec 198 1 2307
= 0 1
imp 27524 89
imp 377 27525
spec 189 0 2307
spec 27526 1 27527
mp 377 27528 2307
subst 3011 1 0 2307 3019
mp 27524 27529 27530
intro 27531
mp 192 27523 27532
intro 27533
gen 27534
mp 485 27522 27535
intro 27536
imp 463 89
all 27538
= 22125 17
imp 27540 89
all 27541
imp 27542 89
imp 27543 89
imp 277 27544
imp 27545 89
imp 27546 89
all 27547
imp 27548 89
* 193 5
spec 447 27550 2307
spec 27549 17 27551
imp 287 89
all 27553
imp 27554 89
spec 27553 1 2307
imp 22132 287
* 527 1
+ 27558 5
= 27559 255
imp 27560 89
all 27561
imp 27562 89
imp 27563 89
imp 16321 27564
imp 27565 89
imp 27566 16330
all 27567
= 456 262
imp 27569 89
all 27570
imp 27571 89
imp 27572 89
imp 454 27573
imp 27574 89
imp 27575 16340
all 27576
all 27577
spec 476 112 2307
spec 27578 17 27579
spec 27568 5 27580
spec 27557 1 27581
mp 463 27582 2307
mp 472 27556 27583
intro 27584
mp 27555 2307 27585
intro 27586
gen 27587
mp 27539 27552 27588
intro 27589
dne 27590
gen 27591
gen 27592
gen 27593
mp 483 27537 27594
intro 27595
mp 462 2307 22259
intro 27597
dne 27598
mp 454 2307 27599
mp 460 2307 2307
intro 27601
intro 27602
mp 462 2307 27603
intro 27604
dne 27605
spec 607 1 2307
= 1 22272
subst 27608 456 127 2307 22280
subst 17726 456 465 22281 27609
mp 466 27607 27610
intro 27611
mp 609 2307 27612
intro 27613
gen 27614
mp 459 27606 27615
intro 27616
dne 27617
mp 469 27600 27618
intro 27619
intro 27620
gen 27621
gen 27622
gen 27623
gen 27624
mp 477 27596 27625
intro 27626
= 436 168
imp 27628 89
all 27629
imp 27630 89
imp 27631 89
imp 434 27632
imp 27633 89
imp 27634 89
all 27635
imp 27636 89
imp 446 27637
all 27638
= 7 168
imp 27640 89
all 27641
imp 27642 89
+ 26745 5
= 27644 0
imp 27645 89
all 27646
imp 27647 89
imp 27648 89
imp 27643 27649
imp 27650 89
imp 27651 89
all 27652
imp 27653 89
ind 446
+ 58 0
= 27656 0
imp 27657 89
all 27658
imp 27659 89
imp 27660 89
imp 368 27661
imp 27662 89
spec 27652 0 2307
mp 368 2307 25936
* 193 0
+ 27666 0
= 27667 0
spec 27658 0 2307
* 6 0
+ 27670 0
= 27671 1
mul0 193
law 27673
add0 27666
law 27675
subst 27672 27666 0 27674 27676
mp 27668 27669 27677
intro 27678
mp 27660 27665 27679
intro 27680
mp 27663 27664 27681
intro 27682
mp 27654 27655 27683
+ 712 5
= 27685 249
imp 27686 89
all 27687
imp 27688 89
imp 27689 89
imp 25063 27690
imp 27691 89
imp 27692 89
all 27693
imp 27694 89
mp 440 2307 2307
intro 27696
intro 27697
mp 442 2307 27698
intro 27699
dne 27700
+ 22317 5
= 27702 702
imp 27703 89
all 27704
imp 27705 89
imp 27706 89
imp 25154 27707
imp 27708 89
imp 27709 89
all 27710
imp 27711 89
= 6 249
imp 27713 89
s 168
+ 27715 1
= 27716 702
imp 27717 89
all 27718
imp 27719 89
+ 712 168
= 27721 249
imp 27722 89
all 27723
imp 27724 89
imp 27725 89
imp 27720 27726
imp 27727 89
spec 27710 6 2307
imp 25969 89
= 19345 5
imp 27731 89
all 27732
imp 27733 89
imp 27730 27734
imp 21484 27735
spec 210 6 2307
spec 27736 249 27737
mp 21438 27738 2307
mp 27714 27739 2307
mp 27720 2307 27740
+ 435 6
= 27742 168
spec 27723 1 2307
+ 709 168
= 27745 1
s 436
s 22303
= 27748 193
refl 27747
law 27750
subst 27749 436 17 2307 27751
addS 435 5
law 27753
subst 27746 27747 168 27752 27754
mp 27743 27744 27755
intro 27756
mp 27725 27741 27757
intro 27758
mp 27728 27729 27759
intro 27760
mp 27712 2307 27761
intro 27762
+ 712 0
= 27764 249
imp 27765 89
all 27766
imp 27767 89
imp 27768 89
imp 23071 27769
imp 27770 89
spec 27710 0 2307
spec 368 112 2307
mp 23071 2307 27773
* 249 193
+ 27775 0
= 27776 168
spec 27766 193 2307
+ 22742 0
= 27779 1
+ 435 249
= 22586 1
+ 64 1
+ 64 168
= 27783 27784
= 1 702
= 1 168
refl 6
law 27788
subst 27787 6 249 2307 27789
refl 249
law 27791
subst 27786 249 6 27790 27792
+ 58 6
refl 27794
law 27795
subst 27785 6 249 27793 27796
subst 27782 27742 168 27755 27797
mulS 249 1
law 27799
add0 27775
law 27801
subst 27780 27775 27781 27800 27802
subst 27780 27781 168 27798 27803
mp 27777 27778 27804
intro 27805
mp 27768 27774 27806
intro 27807
mp 27771 27772 27808
intro 27809
mp 27712 2307 27810
intro 27811
mp 27714 27763 27812
intro 27813
dne 27814
mp 27712 2307 27815
intro 27816
gen 27817
mp 439 27701 27818
intro 27819
dne 27820
intro 27821
mp 442 2307 22475
intro 27823
dne 27824
mp 434 27822 27825
mp 27695 2307 27826
intro 27827
gen 27828
mp 445 2307 27829
intro 27830
dne 27831
intro 27832
gen 27833
mp 27639 27684 27834
gen 27835
mp 448 27627 27836
intro 27837
= 8 249
imp 27839 89
all 27840
imp 27841 89
imp 27842 416
imp 377 27843
all 27844
imp 27845 420
imp 27846 89
imp 27847 89
imp 377 27848
imp 27849 89
imp 27850 89
all 27851
imp 27852 89
imp 428 27853
all 27854
= 8 0
imp 27856 89
all 27857
imp 27858 89
imp 27859 416
imp 377 27860
all 27861
imp 27862 200
imp 27863 89
imp 27864 89
imp 377 27865
imp 27866 89
imp 27867 89
all 27868
imp 27869 89
ind 428
= 59 168
imp 27872 89
all 27873
imp 27874 89
imp 27859 27875
imp 377 27876
all 27877
imp 102 89
imp 27878 27879
imp 27880 89
imp 27881 89
imp 368 27882
imp 27883 89
spec 27868 193 2307
= 233 0
imp 27886 89
all 27887
imp 27888 89
spec 181 0 2307
imp 108 377
imp 373 27891
all 27892
spec 125 51 2307
spec 27893 1 27894
spec 27892 0 27895
mp 377 27896 2307
mp 27859 27897 2307
mp 27889 27890 27898
intro 27899
dne 27900
intro 27901
intro 27902
gen 27903
mp 27878 2307 27904
mp 102 27905 22107
intro 27906
mp 27881 27665 27907
intro 27908
mp 27884 27885 27909
intro 27910
mp 27870 27871 27911
= 8 702
imp 27913 89
all 27914
imp 27915 89
imp 27916 416
imp 377 27917
all 27918
imp 764 89
imp 27919 27920
imp 27921 89
imp 27922 89
imp 377 27923
imp 27924 89
imp 27925 89
all 27926
imp 27927 89
* 5 168
= 233 27929
imp 27930 89
all 27931
imp 27932 89
* 17 249
= 59 27934
imp 27935 89
all 27936
imp 27937 89
imp 27842 27938
imp 377 27939
all 27940
= 113 27929
imp 27942 89
all 27943
imp 27944 89
imp 27945 89
imp 27941 27946
imp 27947 89
imp 27948 89
imp 27933 27949
imp 27950 89
spec 27926 27208 2307
= 233 168
imp 27953 89
all 27954
imp 27955 89
spec 384 1 2307
spec 383 6 27957
mp 377 27958 2307
spec 368 5 2307
mp 27956 27959 27960
mp 27933 2307 27961
imp 27787 89
= 70 112
imp 27964 89
all 27965
imp 27966 89
= 70 148
imp 27968 89
all 27969
imp 27970 89
imp 27967 27971
spec 397 1 2307
spec 396 5 27973
spec 27972 168 27974
imp 510 562
imp 377 27976
spec 27977 1 2307
mp 377 27978 2307
spec 399 17 25275
spec 209 168 22848
mp 27842 27981 2307
mp 27963 27982 2307
mp 434 27980 27983
mp 412 27979 27984
mp 416 27975 27985
mp 27938 2307 27986
intro 27987
= 64 27929
spec 27936 5 2307
= 9366 27934
subst 3011 1 168 2307 3019
* 1 249
= 435 27993
spec 66 168 2307
spec 27994 5 27995
subst 27991 168 1 27992 27996
mp 27989 27990 27997
intro 27998
mp 27938 2307 27999
intro 28000
mp 27963 27988 28001
intro 28002
dne 28003
intro 28004
intro 28005
gen 28006
mp 27941 2307 28007
= 8 27929
imp 28009 89
all 28010
imp 28011 89
spec 21235 1 21236
spec 23013 27208 28013
mp 121 28014 2307
spec 407 1 2307
spec 406 6 28016
mp 27956 28017 27960
mp 28012 28015 28018
mp 27945 28008 28019
intro 28020
mp 27948 27962 28021
intro 28022
mp 27951 27952 28023
intro 28024
intro 28025
mp 121 2307 2307
intro 28027
intro 28028
mp 421 2307 28029
intro 28030
dne 28031
mp 121 28026 28032
intro 28033
mp 419 2307 2307
intro 28035
intro 28036
mp 421 2307 28037
intro 28038
dne 28039
mp 419 28034 28040
intro 28041
mp 422 2307 2307
intro 28043
intro 28044
mp 424 2307 28045
intro 28046
dne 28047
mp 422 28042 28048
intro 28049
mp 424 2307 21395
intro 28051
dne 28052
mp 377 28050 28053
intro 28054
mp 425 28055 2307
mp 27928 2307 28056
intro 28057
gen 28058
mp 427 2307 28059
intro 28060
dne 28061
intro 28062
gen 28063
mp 27855 27912 28064
gen 28065
mp 430 27838 28066
intro 28067
+ 23516 1
= 28069 69
imp 28070 89
all 28071
imp 28072 89
= 25 23516
imp 28074 89
all 28075
imp 28076 89
= 113 24271
imp 28078 89
all 28079
imp 28080 89
+ 24271 1
= 28082 5
imp 28083 89
all 28084
imp 28085 89
imp 28086 121
imp 28081 28087
spec 23014 23513 23015
spec 28088 59 28089
= 5 23513
spec 22855 23513 22856
= 1 23516
refl 23513
law 28094
subst 28093 23513 5 23539 28095
mp 28091 28092 28096
mp 28077 28090 28097
= 28082 148
imp 28099 89
all 28100
imp 28101 89
imp 377 28102
imp 25085 28103
= 147 1513
imp 28105 89
all 28106
imp 28107 89
imp 108 28108
imp 23063 28109
all 28110
= 11406 112
imp 28112 89
all 28113
imp 28114 89
+ 1758 1
= 28116 148
imp 28117 89
all 28118
imp 28119 89
imp 108 28120
imp 28115 28121
all 28122
all 28123
spec 157 5 2307
spec 28124 5 28125
spec 28111 51 28126
spec 28104 1 28127
mp 21430 28128 21432
mp 377 28129 2307
mp 28073 28098 28130
intro 28131
gen 28132
gen 28133
mp 408 28068 28134
intro 28135
+ 25971 1
= 28137 1535
imp 28138 89
all 28139
imp 28140 89
= 14778 18
imp 28142 89
all 28143
imp 28144 89
imp 28145 23011
all 28146
spec 166 5 2307
spec 28147 1 28148
spec 164 51 28149
= 169 1535
imp 28151 89
all 28152
imp 28153 89
= 28137 168
imp 28155 89
all 28156
imp 28157 89
+ 2127 1
= 28159 249
imp 28160 89
all 28161
imp 28162 89
= 28159 5
imp 28164 89
all 28165
imp 28166 89
imp 21484 28167
imp 28163 28168
+ 14463 1
= 28170 17
imp 28171 89
all 28172
imp 28173 89
= 28170 5
imp 28175 89
all 28176
imp 28177 89
imp 108 28178
imp 28174 28179
all 28180
spec 125 1535 2307
spec 28181 6 28182
spec 28169 1532 28183
= 1535 6
imp 25973 28167
spec 110 1535 2307
spec 28186 6 28187
subst 27787 6 8921 25987 27789
subst 25973 8921 6 28189 25970
mp 28185 28188 28190
mp 28158 28184 28191
= 7 1535
imp 28193 89
all 28194
imp 28195 89
= 250 168
imp 28197 89
all 28198
imp 28199 89
imp 186 21484
imp 28200 28201
spec 21493 193 21494
spec 28202 1532 28203
mp 173 28204 2307
= 193 1532
imp 25997 186
spec 110 193 2307
spec 28207 1532 28208
subst 26000 1532 233 25999 26014
subst 25997 233 1532 28210 26016
mp 28206 28209 28211
mp 28196 28205 28212
mp 28154 28192 28213
mp 28141 28150 28214
intro 28215
gen 28216
gen 28217
mp 401 28136 28218
intro 28219
= 1515 495
imp 28221 89
all 28222
imp 28223 89
* 112 64
= 28225 69
spec 28222 64 2307
* 127 14897
= 28228 1
* 386 5
* 1513 17
= 28231 9366
refl 28230
law 28233
subst 28232 386 17 2307 28234
= 1 28231
spec 24773 1 24774
spec 15232 5 28237
subst 28236 28230 28225 28238 28234
subst 28229 28230 69 28235 28239
mp 28226 28227 28240
intro 28241
mp 28224 2307 28242
intro 28243
gen 28244
mp 389 2307 28245
intro 28246
dne 28247
intro 28248
gen 28249
gen 28250
gen 28251
mp 398 28220 28252
intro 28253
+ 9147 1
= 28255 69
imp 28256 89
all 28257
imp 28258 89
= 233 9147
imp 28260 89
all 28261
imp 28262 89
= 28255 5
imp 28264 89
all 28265
imp 28266 89
imp 28267 377
imp 28263 28268
spec 27893 9147 27894
spec 28269 59 28270
= 51 9147
= 51 1
imp 28273 377
spec 110 51 2307
spec 28274 9147 28275
= 1 9147
refl 9147
law 28278
subst 28277 9147 51 9161 28279
mp 28272 28276 28280
mp 28263 28271 28281
= 28255 148
imp 28283 89
all 28284
imp 28285 89
imp 377 28286
imp 636 28287
= 23082 1513
imp 28289 89
all 28290
imp 28291 89
imp 108 28292
imp 506 28293
all 28294
spec 23097 5 23098
spec 28295 51 28296
spec 28288 1 28297
mp 373 28298 2307
mp 377 28299 2307
mp 28259 28282 28300
intro 28301
intro 28302
gen 28303
gen 28304
mp 385 28254 28305
intro 28306
imp 97 368
spec 175 0 2307
spec 28308 1 28309
mp 97 28310 25045
gen 28311
mp 369 28307 28312
intro 28313
= 51 225
imp 28315 89
all 28316
imp 28317 89
imp 28318 89
imp 223 28319
imp 28320 89
= 51 264
imp 28322 89
all 28323
imp 28324 89
imp 28325 89
imp 261 28326
imp 28327 89
+ 6314 2263
s 28329
+ 28330 1
= 28331 297
imp 28332 89
all 28333
imp 28334 89
+ 302 28329
= 51 28336
imp 28337 89
all 28338
imp 28339 89
imp 28340 89
imp 28335 28341
imp 28342 89
+ 17 6695
s 28344
+ 28345 1
= 28346 316
imp 28347 89
all 28348
imp 28349 89
+ 321 28344
= 278 28351
imp 28352 89
all 28353
imp 28354 89
imp 28355 89
imp 28350 28356
imp 28357 89
imp 28358 89
imp 28343 28359
imp 28360 89
imp 287 28361
imp 28328 28362
imp 254 28363
all 28364
all 28365
all 28366
imp 28321 339
imp 28368 89
imp 28369 89
imp 28367 28370
imp 28371 89
imp 28372 89
imp 248 28373
imp 28374 89
imp 28375 89
imp 28321 28376
imp 28377 89
imp 28378 89
all 28379
imp 28380 89
imp 28381 89
all 28382
imp 28383 89
imp 28384 89
all 28385
imp 28386 89
spec 360 51 2307
s 9147
= 217 28389
imp 28390 89
all 28391
imp 28392 89
* 1 28389
+ 28394 51
= 51 28395
imp 28396 89
all 28397
imp 28398 89
imp 28399 89
imp 28393 28400
imp 28401 89
* 249 51
s 28403
= 169 28404
imp 28405 89
all 28406
imp 28407 89
* 1 28404
+ 28409 17
= 51 28410
imp 28411 89
all 28412
imp 28413 89
imp 28414 89
imp 28408 28415
imp 28416 89
+ 6251 1427
s 28418
+ 28419 1
* 295 51
s 28421
= 28420 28422
imp 28423 89
all 28424
imp 28425 89
* 1 28422
+ 28427 28418
= 51 28428
imp 28429 89
all 28430
imp 28431 89
imp 28432 89
imp 28426 28433
imp 28434 89
+ 17 6593
s 28436
+ 28437 1
= 28438 316
imp 28439 89
all 28440
imp 28441 89
+ 321 28436
= 278 28443
imp 28444 89
all 28445
imp 28446 89
imp 28447 89
imp 28442 28448
imp 28449 89
imp 28450 89
imp 28435 28451
imp 28452 89
imp 287 28453
imp 28417 28454
imp 254 28455
all 28456
all 28457
all 28458
imp 28402 339
imp 28460 89
imp 28461 89
imp 28459 28462
imp 28463 89
imp 28464 89
imp 248 28465
imp 28466 89
imp 28467 89
imp 28402 28468
imp 28469 89
imp 28470 89
all 28471
imp 28472 89
imp 28473 89
all 28474
imp 28475 89
spec 28385 51 2307
= 0 241
imp 28478 89
all 28479
imp 28480 89
imp 28481 89
imp 239 28482
imp 28483 89
= 0 280
imp 28485 89
all 28486
imp 28487 89
imp 28488 89
imp 277 28489
imp 28490 89
+ 1761 1364
s 28492
+ 28493 1
= 28494 28422
imp 28495 89
all 28496
imp 28497 89
+ 28427 28492
= 51 28499
imp 28500 89
all 28501
imp 28502 89
imp 28503 89
imp 28498 28504
imp 28505 89
+ 17 1339
s 28507
+ 28508 1
= 28509 316
imp 28510 89
all 28511
imp 28512 89
+ 321 28507
= 0 28514
imp 28515 89
all 28516
imp 28517 89
imp 28518 89
imp 28513 28519
imp 28520 89
imp 28521 89
imp 28506 28522
imp 28523 89
imp 28491 28524
imp 28417 28525
imp 254 28526
all 28527
all 28528
all 28529
imp 28484 89
imp 28402 28531
imp 28532 89
imp 28533 89
imp 28530 28534
imp 28535 89
imp 28536 89
imp 28484 28537
imp 28538 89
imp 28539 89
imp 28402 28540
imp 28541 89
imp 28542 89
all 28543
imp 28544 89
spec 28474 0 2307
= 233 28389
imp 28547 89
all 28548
imp 28549 89
+ 28394 0
= 0 28551
imp 28552 89
all 28553
imp 28554 89
imp 28555 89
imp 28550 28556
imp 28557 89
= 7 28404
imp 28559 89
all 28560
imp 28561 89
+ 28409 5
= 0 28563
imp 28564 89
all 28565
imp 28566 89
imp 28567 89
imp 28562 28568
imp 28569 89
+ 15068 1513
s 28571
+ 28572 1
= 28573 28422
imp 28574 89
all 28575
imp 28576 89
+ 28427 28571
= 51 28578
imp 28579 89
all 28580
imp 28581 89
imp 28582 89
imp 28577 28583
imp 28584 89
+ 17 14801
s 28586
+ 28587 1
= 28588 28422
imp 28589 89
all 28590
imp 28591 89
+ 28427 28586
= 0 28593
imp 28594 89
all 28595
imp 28596 89
imp 28597 89
imp 28592 28598
imp 28599 89
imp 28600 89
imp 28585 28601
imp 28602 89
imp 28570 28603
imp 28417 28604
imp 254 28605
all 28606
all 28607
all 28608
imp 28558 89
imp 28402 28610
imp 28611 89
imp 28612 89
imp 28609 28613
imp 28614 89
imp 28615 89
imp 28558 28616
imp 28617 89
imp 28618 89
imp 28402 28619
imp 28620 89
spec 28543 51 2307
+ 216 0
= 28623 28389
spec 28391 0 2307
= 28623 1
= 1 28389
= 28389 1
= 28389 193
refl 28389
law 28630
subst 28629 9147 51 9161 28631
subst 28628 216 8895 8943 28632
subst 28627 28389 8895 28633 28631
+ 8895 0
add0 8895
law 28636
= 28623 26002
refl 28623
law 28639
subst 28638 216 8895 8943 28640
subst 28626 28635 8895 28637 28641
subst 28626 8895 28389 28634 28642
mp 28624 28625 28643
intro 28644
mp 28393 2307 28645
* 0 28389
+ 28647 51
= 51 28648
spec 28397 0 2307
= 1 28648
= 28648 1
= 28648 1532
= 28647 1
* 0 8895
spec 49 8895 2307
= 28647 48
refl 28647
law 28658
subst 28657 28389 8895 28633 28659
subst 28654 28655 0 28656 28660
refl 28648
law 28662
subst 28653 28647 0 28661 28663
subst 28652 14282 51 14356 28664
subst 28651 28648 51 28665 28663
mp 28649 28650 28666
intro 28667
mp 28399 28646 28668
intro 28669
mp 28402 2307 28670
= 8895 28389
spec 28548 51 2307
mp 28672 28673 28634
intro 28674
mp 28550 2307 28675
+ 28647 0
= 0 28677
spec 28553 0 2307
= 1 28677
= 28677 1
+ 0 0
add0 0
law 28683
= 28677 26002
refl 28677
law 28686
subst 28685 28647 0 28661 28687
subst 28681 28682 0 28684 28688
subst 28680 28677 0 28689 28687
mp 28678 28679 28690
intro 28691
mp 28555 28676 28692
intro 28693
mp 28558 2307 28694
= 250 112
imp 28696 89
all 28697
imp 28698 89
spec 181 17 2307
= 2 112
imp 28701 89
all 28702
imp 28703 89
= 703 0
imp 28705 89
all 28706
imp 28707 89
imp 97 17058
imp 28708 28709
spec 17071 0 17072
spec 28710 17 28711
mp 254 28712 2307
spec 97 17 2307
mp 28704 28713 28714
mp 28699 28700 28715
intro 28716
dne 28717
intro 28718
intro 28719
intro 28720
gen 28721
gen 28722
gen 28723
mp 28609 2307 28724
mp 28558 28671 28694
intro 28726
mp 28612 28725 28727
intro 28728
mp 28615 28695 28729
intro 28730
mp 28618 28671 28731
intro 28732
mp 28621 28622 28733
intro 28734
mp 28545 28546 28735
intro 28736
mp 28476 28477 28737
intro 28738
mp 28387 28388 28739
intro 28740
gen 28741
gen 28742
mp 364 28314 28743
intro 28744
spec 21493 1 21494
spec 25039 5 28746
spec 21840 1 21841
mp 108 28748 2307
mp 187 28749 2307
mp 186 28747 28750
mp 204 28751 2307
mp 21479 21480 28752
intro 28753
dne 28754
intro 28755
intro 28756
gen 28757
gen 28758
mp 215 28745 28759
intro 28760
mp 192 27523 2307
= 703 112
imp 28763 89
all 28764
imp 28765 89
spec 28764 1 2307
+ 702 5
= 28768 1
= 1 133
refl 135
law 28771
subst 28770 135 17 2307 28772
subst 10037 17 135 28773 10045
= 28768 128
+ 51 8046
+ 112 193
+ 127 6
= 1 28778
= 28778 1
+ 112 233
+ 127 8921
= 28782 1
+ 51 113
+ 51 14777
= 28785 233
spec 14747 1 14748
refl 28784
law 28788
subst 28786 113 8046 28787 28789
+ 127 233
+ 51 128
= 28791 28792
spec 23880 51 23881
spec 28793 1 28794
subst 28783 28784 28776 28790 28795
= 28778 128
refl 28777
law 28798
subst 28797 193 233 26016 28799
subst 28780 28781 28776 28796 28800
subst 28779 28777 28776 28801 28799
+ 24226 1
+ 14460 5
= 28804 1
+ 14460 1
= 28806 28792
spec 9032 112 9033
spec 28807 1 28808
subst 28805 28784 28776 28790 28809
= 28768 13
refl 250
law 28812
subst 28811 249 24226 24439 28813
subst 28769 28803 28776 28810 28814
subst 28769 28776 28777 28802 28815
subst 28775 193 5 26762 28816
subst 28769 135 17 28774 28817
mp 25034 28767 28818
intro 28819
mp 28766 2307 28820
intro 28821
gen 28822
mp 196 28762 28823
intro 28824
dne 28825
mp 25037 2307 28826
intro 28827
= 112 113
= 1 24425
refl 25975
law 28831
subst 28830 25975 17 26383 28832
subst 28829 0 1 27530 28833
subst 12527 25 5 2307 28834
mp 37 2307 28835
intro 28836
dne 28837
mp 25037 2307 28838
intro 28839
mp 192 28828 28840
intro 28841
dne 28842
mp 25037 2307 28843
intro 28844
gen 28845
mp 107 2307 28846
intro 28847
dne 28848
intro 28849
intro 28850
gen 28851
gen 28852
mp 211 28761 28853
intro 28854
imp 186 89
= 8 168
imp 28857 89
all 28858
imp 28859 89
imp 28856 28860
all 28861
imp 206 28862
all 28863
imp 97 89
imp 28865 27859
all 28866
ind 206
mp 97 2307 25045
intro 28869
dne 28870
intro 28871
gen 28872
mp 28867 28868 28873
= 25 249
imp 28875 89
all 28876
imp 28877 89
spec 175 1 2307
spec 174 17 28879
imp 27920 510
spec 28881 1 2307
imp 764 20031
spec 175 17 2307
spec 28883 1 28884
mp 121 28885 2307
subst 17058 193 5 26762 28886
mp 25037 2307 28887
intro 28888
mp 420 28882 28889
mp 412 28880 28890
subst 27916 193 5 26762 28891
mp 28878 2307 28892
intro 28893
gen 28894
mp 196 28762 28895
intro 28896
dne 28897
mp 28860 2307 28898
intro 28899
spec 97 6 2307
subst 27842 0 1 27530 28901
mp 28860 2307 28902
intro 28903
mp 192 28900 28904
intro 28905
dne 28906
intro 28907
gen 28908
intro 28909
gen 28910
mp 28864 28874 28911
mp 207 28855 28912
intro 28913
= 193 0
imp 28915 89
= 6 193
imp 28917 89
all 28918
imp 28919 89
imp 28916 28920
imp 198 28921
all 28922
= 0 0
imp 28924 89
= 0 193
imp 28926 89
all 28927
imp 28928 89
imp 28925 28929
ind 198
refl 0
law 28932
mp 28924 2307 28933
intro 28934
dne 28935
intro 28936
mp 28930 28931 28937
= 193 193
spec 28918 1 2307
refl 193
law 28941
mp 28939 28940 28942
intro 28943
intro 28944
intro 28945
gen 28946
mp 28923 28938 28947
mp 199 28914 28948
intro 28949
mp 186 28747 2307
spec 110 1 2307
spec 109 5 28952
subst 2810 5 1 2307 2934
mp 3011 28953 28954
mp 204 28951 28955
mp 21479 21480 28956
intro 28957
intro 28958
gen 28959
gen 28960
mp 190 28950 28961
intro 28962
nz 1
law 28964
+ 5 193
= 28966 9386
+ 1 6
= 28968 26002
= 6 0
imp 28969 28970
+ 1 168
= 28972 13
= 168 5
imp 28973 28974
all 28975
spec 46 193 2307
spec 28976 0 28977
spec 28971 5 28978
+ 17 6
= 28980 1
= 1 25975
refl 9386
law 28983
subst 28982 9386 5 9388 28984
subst 25954 5 9386 28985 2307
+ 17 8921
= 28987 1
+ 17 233
= 28989 25963
spec 23730 51 23731
spec 28990 1 28991
subst 28988 9030 25951 25961 28992
= 28980 25
refl 28966
law 28995
subst 28994 193 233 26016 28996
subst 28981 24893 25951 28993 28997
subst 28981 25951 7 25992 28998
subst 28981 7 9386 28986 28999
mp 28967 28979 29000
mp 28915 28965 29001
mp 89 2307 29002
intro 29003
gen 29004
mp 179 2307 29005
intro 29006
dne 29007
intro 29008
gen 29009
mp 182 28963 29010
intro 29011
spec 28198 1 2307
+ 249 5
= 29014 193
= 1 135
refl 25
law 29017
subst 29016 25 5 2307 29018
subst 2810 5 25 29019 2934
= 29014 1
+ 51 42
s 25
s 135
= 1 29024
= 29024 1
+ 42 51
+ 7877 51
= 29028 1
+ 1 14524
spec 24894 17 24896
+ 1 25971
+ 5 2127
= 29033 8
refl 29032
law 29035
subst 29034 25971 14524 26378 29036
+ 7877 1
= 29038 23728
spec 22 17 23462
spec 29039 51 29040
subst 29029 29032 29030 29037 29041
subst 29029 29030 29022 29031 29042
s 42
= 1 29028
+ 42 0
s 29046
+ 7877 0
s 29048
= 29049 193
add0 42
law 29051
refl 29047
law 29053
subst 29050 29046 42 29052 29054
addS 42 0
law 29056
subst 29029 29047 29044 29055 29057
refl 29027
law 29059
subst 29045 29027 29044 29058 29060
= 29024 193
refl 29023
law 29063
subst 29062 25 42 15921 29064
subst 29026 29044 29027 29061 29065
subst 29026 29027 29022 29043 29066
subst 29025 29023 29022 29067 29064
+ 24226 5
= 29069 1
+ 51 135
= 29071 233
refl 25963
law 29073
subst 29072 25 42 15921 29074
= 28803 28784
spec 9032 17 9033
spec 29076 1 29077
subst 29070 25963 29022 29075 29078
= 29014 13
refl 169
law 29081
subst 29080 168 14524 26393 29082
subst 29021 25962 29022 29079 29083
subst 29021 29022 29023 29068 29084
subst 29015 25 5 29020 29085
mp 170 29013 29086
intro 29087
mp 28200 2307 29088
intro 29089
gen 29090
mp 107 2307 29091
intro 29092
dne 29093
intro 29094
gen 29095
gen 29096
mp 176 29012 29097
intro 29098
spec 130 1 2307
+ 113 5
= 29101 18
= 14778 113
= 14777 112
imp 29103 29104
= 20895 8
= 5358 5
imp 29106 29107
all 29108
spec 40 113 2307
spec 29109 17 29110
spec 29105 5 29111
+ 14777 17
= 29113 1
+ 1 7877
+ 133 5
= 1 29116
= 29116 1
+ 1411 5
= 29119 1
+ 5 8046
spec 32 112 23746
+ 17 14777
= 29123 25
refl 23728
law 29125
subst 29124 113 8046 28787 29126
+ 1411 1
+ 17 128
= 29128 29129
spec 23426 112 23427
spec 29130 1 29131
subst 29120 23728 29121 29127 29132
subst 29120 29121 29115 29122 29133
= 29116 13
refl 159
law 29136
subst 29135 135 7877 16189 29137
subst 29118 29038 29115 29134 29138
subst 29117 159 29115 29139 29137
+ 8046 5
+ 8042 17
= 29142 1
+ 1 135
+ 5 133
= 29145 8
refl 29144
law 29147
subst 29146 135 7877 16189 29148
+ 8042 1
= 29150 14738
spec 22 112 23462
spec 29151 5 29152
subst 29143 29144 29115 29149 29153
= 29113 42
refl 29101
law 29156
subst 29155 113 8046 28787 29157
subst 29114 29141 29115 29154 29158
subst 29114 29115 159 29140 29159
subst 29114 159 18 2307 29160
mp 29102 29112 29161
mp 114 29100 29162
intro 29163
mp 132 2307 29164
intro 29165
gen 29166
mp 162 2307 29167
intro 29168
dne 29169
intro 29170
gen 29171
gen 29172
gen 29173
mp 167 29099 29174
intro 29175
+ 1494 1
= 29177 146
imp 29178 89
all 29179
imp 29180 89
+ 14963 1
= 29182 1494
imp 29183 89
all 29184
imp 29185 89
+ 15164 1515
+ 1494 29187
= 29188 146
spec 29184 29187 2307
+ 1478 64
+ 14963 29191
= 29192 8892
= 1 7242
refl 618
law 29195
subst 29194 618 127 2307 29196
subst 5306 127 618 29197 5308
* 7242 5
+ 1478 29199
+ 14963 29200
* 7242 1
= 29201 29202
= 1 14777
refl 113
law 29205
subst 29204 113 17 2307 29206
subst 10037 17 113 29207 10045
= 29201 1
+ 15164 15107
+ 10415 29210
+ 64 29211
* 618 113
* 7242 14777
= 1 29214
= 29214 1
* 2040 8046
+ 17 255
* 29218 8042
= 29219 1
+ 64 15164
+ 10415 15107
+ 29221 29222
+ 14897 1478
+ 1339 15118
+ 29224 29225
= 29226 1
+ 15164 29222
+ 64 29228
+ 1478 29225
+ 14897 29230
= 29231 14921
+ 1478 14733
+ 1339 25426
= 29233 29234
spec 26436 10415 26437
spec 29235 15107 29236
refl 29229
law 29238
subst 29232 29228 29211 29237 29239
+ 29224 1
+ 14897 25426
= 29241 29242
spec 24217 15164 24218
spec 29243 29222 29244
subst 29227 29229 29212 29240 29245
* 5 8046
* 278 8046
+ 29247 29248
* 17 8042
* 255 8042
+ 29250 29251
= 29252 1
+ 29221 29248
+ 29224 29251
= 29255 29241
= 29251 1
+ 1340 1494
+ 1427 14963
= 29259 1
+ 10415 1494
+ 1339 14963
= 29262 14733
spec 14751 112 14752
refl 29261
law 29265
subst 29263 1494 15107 29264 29266
+ 1 14963
= 29259 29268
refl 29258
law 29270
subst 29269 1340 10415 14753 29271
subst 29260 29261 29222 29267 29272
spec 10746 1 10747
spec 11631 112 29274
subst 29257 29258 29222 29273 29275
refl 29254
law 29277
subst 29256 29248 29222 29276 29278
+ 1 29251
= 29252 29280
= 29250 1
+ 59 15164
+ 69 1478
= 29284 26257
refl 29283
law 29286
subst 29285 59 64 25478 29287
spec 23530 1 23531
spec 72 112 29289
subst 29282 29283 29221 29288 29290
refl 29249
law 29292
subst 29281 29247 29221 29291 29293
subst 29253 29254 29223 29279 29294
* 29218 1
+ 70 1429
= 29296 29297
* 135 1
+ 386 59
= 29299 29300
all 29301
spec 80 5 2307
spec 29302 278 29303
spec 29298 8046 29304
subst 29220 29249 29223 29295 29305
subst 29220 29223 29212 29246 29306
* 2040 113
* 29218 14777
= 29309 29296
refl 29308
law 29311
subst 29310 113 8046 28787 29312
* 1 14777
= 29214 29314
spec 11116 5 11117
refl 29213
law 29317
subst 29315 618 2040 29316 29318
subst 29216 29308 29217 29313 29319
subst 29216 29217 29212 29307 29320
subst 29215 29213 29212 29321 29318
+ 10415 15164
+ 64 29323
+ 15107 29324
+ 1339 1478
+ 14897 29326
+ 15118 29327
= 29328 1
+ 15107 29323
+ 64 29330
+ 15118 29326
+ 14897 29332
= 29333 14921
= 29332 1
+ 15107 15164
+ 10415 29336
+ 15118 1478
+ 1339 29338
= 29339 14733
+ 15118 1
+ 1 15118
= 29341 29342
spec 15 15107 2307
spec 29343 15164 29344
refl 29337
law 29346
subst 29340 29336 29210 29345 29347
+ 15118 14733
+ 1339 29341
= 29349 29350
+ 10522 8
+ 10522 1
+ 5 29353
= 29352 29354
all 29355
spec 34 15107 2307
spec 29356 10415 29357
spec 29351 15164 29358
subst 29335 29337 29211 29348 29359
refl 29331
law 29361
subst 29334 29330 29211 29360 29362
+ 15118 14921
+ 14897 29341
= 29364 29365
spec 29356 64 29357
spec 29366 29323 29367
subst 29329 29331 29212 29363 29368
* 618 1
+ 15164 29370
+ 15107 29371
+ 15118 29200
= 29373 29341
= 29200 1
+ 64 10415
+ 15164 29376
+ 14897 1339
+ 1478 29378
= 29379 1
+ 15164 10415
+ 64 29381
+ 1478 1339
+ 14897 29383
= 29384 14921
spec 26258 10415 26259
refl 29382
law 29387
subst 29385 29381 29323 29386 29388
+ 1478 14921
= 29390 29242
spec 26436 64 26437
spec 29391 10415 29392
subst 29380 29382 29324 29389 29393
= 29200 25426
= 29199 1
* 2040 1
* 29218 5
= 29398 1
+ 59 1340
+ 69 1427
= 29401 1
+ 64 1340
+ 14897 1427
= 29404 14921
refl 29403
law 29406
subst 29405 1340 10415 14753 29407
= 29401 14791
refl 29400
law 29410
subst 29409 59 64 25478 29411
subst 29402 29403 29376 29408 29412
spec 29298 1 29304
subst 29399 29400 29376 29413 29414
= 29199 64
refl 29370
law 29417
subst 29416 618 2040 29316 29418
subst 29396 29397 29376 29415 29419
refl 29371
law 29421
subst 29395 29370 29376 29420 29422
subst 29375 29377 29324 29394 29423
refl 29372
law 29425
subst 29374 29371 29324 29424 29426
+ 1 29200
= 29201 29428
+ 1494 29371
refl 29430
law 29431
subst 29429 1494 15107 29264 29432
subst 29209 29372 29325 29427 29433
subst 29209 29325 29212 29369 29434
subst 29209 29212 29213 29322 29435
subst 29203 113 17 29208 29436
subst 29193 618 127 29198 29437
mp 29189 29190 29438
intro 29439
mp 29186 2307 29440
intro 29441
gen 29442
mp 116 2307 29443
intro 29444
dne 29445
mp 29181 2307 29446
intro 29447
gen 29448
mp 131 2307 29449
intro 29450
dne 29451
intro 29452
intro 29453
gen 29454
gen 29455
gen 29456
gen 29457
mp 158 29176 29458
intro 29459
+ 1447 1
= 29461 133
imp 29462 89
all 29463
imp 29464 89
+ 12135 1
= 29466 1447
imp 29467 89
all 29468
imp 29469 89
+ 1447 8
= 29471 133
spec 29468 8 2307
+ 12135 18
= 29474 8046
+ 7242 1
= 29474 29476
= 29474 1
+ 5 14805
+ 1 29479
+ 618 113
+ 7242 14777
= 1 29482
= 29482 1
+ 2040 8046
+ 29218 8042
= 29486 1
+ 1 14805
+ 5 29488
spec 32 14805 23746
+ 278 8046
+ 5 29491
+ 255 8042
+ 17 29493
= 29494 25
= 29493 1
+ 1 1447
+ 5 12135
= 29498 8
spec 11116 112 11117
refl 29497
law 29501
subst 29499 1447 14805 29500 29502
spec 10559 1 10560
spec 15884 112 29504
subst 29496 29497 29488 29503 29505
refl 29492
law 29507
subst 29495 29491 29488 29506 29508
+ 29218 1
+ 17 10478
= 29510 29511
spec 23426 278 23427
spec 29512 8046 29513
subst 29487 29492 29489 29509 29514
subst 29487 29489 29480 29490 29515
+ 2040 113
+ 29218 14777
= 29518 29510
refl 29517
law 29520
subst 29519 113 8046 28787 29521
+ 1 14777
= 29482 29523
refl 29481
law 29525
subst 29524 618 2040 29316 29526
subst 29484 29517 29485 29522 29527
subst 29484 29485 29480 29516 29528
subst 29483 29481 29480 29529 29526
+ 14805 13
+ 15652 23471
= 29532 1
+ 1 2040
+ 112 29534
+ 5 29218
+ 127 29536
= 29537 1
+ 112 2040
+ 1 29539
+ 127 29218
+ 5 29541
= 29542 8
+ 127 25
= 29544 29129
spec 23880 5 23881
spec 29545 278 29546
refl 29540
law 29548
subst 29543 29539 29479 29547 29549
spec 14739 2040 23888
subst 29538 29540 29480 29550 29551
+ 278 13
+ 112 29553
+ 255 23471
+ 127 29555
= 29556 128
= 29555 1
+ 1 618
+ 5 7242
= 29560 8
refl 29559
law 29562
subst 29561 618 2040 29316 29563
spec 15884 5 29504
subst 29558 29559 29534 29564 29565
refl 29554
law 29567
subst 29557 29553 29534 29566 29568
+ 15652 1
+ 127 10478
= 29570 29571
+ 618 1
= 29573 23877
all 29574
spec 23 112 2307
spec 29575 278 29576
spec 29572 13 29577
subst 29533 29554 29535 29569 29578
subst 29533 29535 29480 29552 29579
+ 14805 8
+ 15652 18
= 29582 29570
refl 29581
law 29584
subst 29583 8 13 23688 29585
+ 1 18
= 29474 29587
refl 29471
law 29589
subst 29588 1447 14805 29500 29590
subst 29478 29581 29531 29586 29591
subst 29478 29531 29480 29580 29592
subst 29478 29480 29481 29530 29593
subst 29477 113 17 29208 29594
subst 29475 618 127 29198 29595
mp 29472 29473 29596
intro 29597
mp 29470 2307 29598
intro 29599
gen 29600
mp 116 2307 29601
intro 29602
dne 29603
mp 29465 2307 29604
intro 29605
gen 29606
mp 131 2307 29607
intro 29608
dne 29609
intro 29610
intro 29611
gen 29612
gen 29613
gen 29614
gen 29615
mp 145 29460 29616
intro 29617
= 14737 17
spec 28113 8 2307
+ 278 18
= 29621 1
= 29621 13
= 1 5358
subst 29624 14777 112 2307 21046
subst 9662 112 14777 29625 10030
+ 1 8042
+ 5358 5
= 1 29628
= 29628 1
+ 15618 5
= 29631 1
+ 5 2044
spec 32 127 23746
+ 17 618
= 29635 25
spec 14464 1 14465
refl 14738
law 29638
subst 29636 128 2044 29637 29639
+ 15618 1
+ 17 11406
= 29641 29642
spec 23426 127 23427
spec 29643 1 29644
subst 29632 14738 29633 29640 29645
subst 29632 29633 29627 29634 29646
= 29628 13
spec 14464 5 14465
refl 14778
law 29650
subst 29648 14777 8042 29649 29651
subst 29630 29150 29627 29647 29652
subst 29629 14778 29627 29653 29651
+ 127 13
+ 278 23471
= 29656 1
+ 5 5358
= 29658 8
refl 29523
law 29660
subst 29659 14777 8042 29649 29661
spec 15885 1 15886
spec 23879 5 29663
subst 29657 29523 29627 29662 29664
= 29621 11406
refl 14737
law 29667
subst 29666 8 13 23688 29668
subst 29622 29655 29627 29665 29669
subst 29622 29627 14778 29654 29670
subst 29623 14777 112 29626 29671
subst 29622 113 17 29208 29672
mp 29619 29620 29673
intro 29674
mp 28115 2307 29675
intro 29676
gen 29677
mp 116 2307 29678
intro 29679
dne 29680
mp 23011 2307 29681
intro 29682
gen 29683
mp 116 2307 29684
intro 29685
dne 29686
intro 29687
intro 29688
gen 29689
gen 29690
gen 29691
mp 126 29618 29692
intro 29693
= 9386 1
spec 106 0 2307
= 25975 1
subst 29697 5 1 2307 9388
mp 29695 29696 29698
intro 29699
intro 29700
gen 29701
gen 29702
mp 111 29694 29703
intro 29704
= 1532 193
spec 100 51 2307
= 1 6
subst 29708 193 233 26016 28942
subst 26001 233 193 29709 25999
mp 29706 29707 29710
intro 29711
gen 29712
mp 103 29705 29713
intro 29714
spec 95 1 2307
spec 3 1 2307
mp 3 29716 29717
intro 29718
gen 29719
mp 98 29715 29720
intro 29721
= 26002 1
spec 90 0 2307
mp 29723 29724 26006
intro 29725
gen 29726
mp 93 29722 29727
intro 29728
* 69 193
* 5 193
* 17 29731
= 29730 29732
imp 84 29733
all 29734
* 59 0
* 1 0
* 5 29737
= 29736 29738
ind 84
* 69 0
= 29741 1
= 5992 70
= 1 17610
mul0 1
law 29745
refl 29737
law 29747
subst 29744 29737 0 29746 29748
refl 17610
law 29750
subst 29743 0 29737 29749 29751
= 1 5992
mul0 5
law 29754
subst 29753 17610 0 29755 29751
subst 27524 17610 29738 29752 29756
mul0 59
law 29758
subst 29742 0 29738 29757 29759
mp 29739 29740 29760
* 495 6
= 29762 1
+ 82 69
* 495 5
+ 29765 495
= 29766 1
+ 83 69
+ 26684 495
= 29769 1
+ 59 5
* 17 29771
+ 69 17
* 112 29773
= 29774 386
* 17 6
= 1 29776
mulS 5 1
law 29778
refl 29731
law 29780
subst 29777 29731 29771 29779 29781
refl 29772
law 29783
subst 29775 29771 29731 29782 29784
= 1 29774
* 112 14891
+ 26684 386
= 29787 29788
spec 15249 59 15250
spec 29789 5 29790
subst 29786 29772 29768 29791 29784
subst 29770 29772 29732 29785 29792
= 29766 25760
refl 29764
law 29795
subst 29794 82 83 2307 29796
subst 29767 29768 29732 29793 29797
mulS 69 1
law 29799
subst 29763 29764 29732 29798 29800
intro 29801
gen 29802
mp 29735 29761 29803
gen 29804
gen 29805
mp 87 29729 29806
intro 29807
* 1397 5
= 29809 1
* 1 18
* 5 1397
= 29812 1
+ 9366 64
+ 15164 14897
= 29815 1
+ 70 64
+ 148 14897
+ 148 1
= 29818 29819
spec 66 1 2307
spec 65 5 29821
refl 29817
law 29823
subst 29820 64 59 29822 29824
= 29815 14898
spec 65 17 29821
refl 29814
law 29828
subst 29826 9366 70 29827 29829
subst 29816 29817 77 29825 29830
* 5 113
+ 15164 59
= 29832 29833
spec 73 17 23567
spec 29834 5 29835
subst 29813 29814 77 29831 29836
* 1397 1
* 1 1397
= 29838 29839
spec 66 18 2307
spec 29840 1 29841
subst 29810 29811 77 29837 29842
gen 29843
gen 29844
gen 29845
mp 81 29808 29846
intro 29847
* 17 28966
* 17 193
+ 69 29850
= 29849 29851
imp 72 29852
all 29853
* 5 26002
+ 59 17610
= 29855 29856
ind 72
* 17 9386
= 29859 1
= 69 1
+ 59 0
+ 69 0
= 29863 14891
refl 29862
law 29865
subst 29864 0 17610 29756 29866
= 1 29863
add0 59
law 29869
subst 29868 29862 59 29870 29866
subst 29861 29862 29856 29867 29871
= 29859 70
refl 29855
law 29874
subst 29873 26002 1 26006 29875
subst 29860 59 29856 29872 29876
mp 29857 29858 29877
* 112 28980
= 29879 1
* 17 9
s 18
* 112 29882
= 29883 1
+ 68 17
* 112 18
+ 29886 112
= 29887 1
+ 71 17
+ 495 148
+ 29890 112
= 29891 1
+ 70 17
+ 69 29893
+ 148 112
+ 495 29895
+ 495 1
= 29896 29897
* 112 6
= 1 29899
mulS 17 1
law 29901
refl 29850
law 29903
subst 29900 29850 29893 29902 29904
refl 29894
law 29906
subst 29898 29893 29850 29905 29907
+ 29890 1
+ 495 29819
= 29909 29910
+ 1511 5
+ 29912 1
+ 1511 8
= 29913 29914
all 29915
spec 23 69 2307
spec 29916 70 29917
spec 29911 17 29918
subst 29892 29894 29851 29908 29919
= 29887 8046
refl 29885
law 29922
subst 29921 68 71 2307 29923
subst 29888 29889 29851 29920 29924
mulS 17 8
law 29926
subst 29884 29885 29851 29925 29927
= 29879 386
addS 5 1
law 29930
refl 29849
law 29932
subst 29929 28966 9 29931 29933
subst 29880 29881 29851 29928 29934
intro 29935
gen 29936
mp 29854 29878 29937
gen 29938
gen 29939
mp 75 29848 29940
intro 29941
= 29731 27550
imp 65 29943
all 29944
= 29737 48
ind 65
= 17610 1
= 1 13799
refl 48
law 29950
subst 29949 48 0 13805 29951
subst 29948 0 48 29952 29746
mp 29946 29947 29953
= 29776 1
= 29773 1
+ 64 5
* 6 17
= 1 29958
spec 62 1 2307
spec 61 5 29960
refl 27550
law 29962
subst 29959 27550 29957 29961 29963
= 29773 42
refl 29771
law 29966
subst 29965 59 64 2307 29967
subst 29956 29957 27550 29964 29968
subst 29955 29771 27550 29969 29779
intro 29970
gen 29971
mp 29945 29954 29972
gen 29973
mp 67 29942 29974
intro 29975
* 6 193
+ 29731 193
= 29977 29978
imp 61 29979
all 29980
+ 29737 0
= 27666 29982
ind 61
= 27670 1
+ 17610 0
= 1 29986
add0 29737
law 29988
refl 29982
law 29990
subst 29987 29982 29737 29989 29991
subst 27524 29737 29982 29992 29749
subst 29985 0 29982 29993 27674
mp 29983 29984 29994
* 168 6
= 29996 1
+ 26222 168
= 29998 1
+ 60 6
+ 69 5
+ 30001 168
= 30002 1
+ 60 5
s 30004
+ 30001 17
s 30006
= 30007 1
+ 29771 1
s 30009
+ 29773 5
s 30011
= 30012 1
+ 29771 193
+ 29773 6
= 30015 28968
refl 30014
law 30017
subst 30016 29771 29731 29782 30018
= 1 30015
addS 29771 1
law 30021
subst 30020 30014 30010 30022 30018
subst 30013 30014 29978 30019 30023
= 30007 193
+ 30001 1
+ 14891 5
= 30026 30027
+ 589 1
+ 29897 5
= 30029 30030
all 30031
spec 29 59 2307
spec 30032 1 30033
spec 30028 5 30034
refl 30005
law 30036
subst 30025 30004 30009 30035 30037
subst 30008 30010 29978 30024 30038
addS 60 5
law 30040
subst 30003 30005 29978 30039 30041
= 29998 28972
subst 30043 58 60 2307 27796
subst 29999 30000 29978 30042 30044
mulS 6 1
law 30046
subst 29997 27794 29978 30045 30047
intro 30048
gen 30049
mp 29981 29995 30050
gen 30051
mp 63 29976 30052
intro 30053
* 51 193
= 30055 193
imp 56 30056
all 30057
* 51 0
= 30059 0
ind 56
mul0 51
law 30062
mp 30060 30061 30063
* 51 6
= 30065 1
+ 55 51
+ 234 51
= 30068 1
+ 55 0
s 30070
+ 234 0
s 30072
= 30073 1
s 55
= 235 193
refl 30075
law 30077
subst 30076 55 1 2307 30078
= 30073 193
add0 55
law 30081
refl 30071
law 30083
subst 30080 30070 55 30082 30084
subst 30074 30075 193 30079 30085
addS 55 0
law 30087
subst 30069 30071 193 30086 30088
mulS 51 1
law 30090
subst 30066 30067 193 30089 30091
intro 30092
gen 30093
mp 30058 30064 30094
mp 57 30054 30095
intro 30096
= 23513 1
+ 29737 1
+ 17610 5
= 30100 1
= 30100 13
refl 30099
law 30103
subst 30102 29737 0 29746 30104
subst 30101 2 1 29717 30105
mulS 1 0
law 30107
subst 30098 30099 1 30106 30108
gen 30109
mp 54 30097 30110
intro 30111
* 0 193
= 30113 0
imp 49 30114
all 30115
* 0 0
= 30117 0
ind 49
mul0 0
law 30120
mp 30118 30119 30121
* 0 6
= 30123 1
+ 48 0
+ 13799 0
= 30126 1
add0 48
law 30128
subst 30127 48 0 2307 30129
mulS 0 1
law 30131
subst 30124 30125 0 30130 30132
intro 30133
gen 30134
mp 30116 30122 30135
mp 50 30112 30136
intro 30137
= 113 25
imp 30139 22302
= 128 8
imp 30141 12413
all 30142
spec 40 17 2307
spec 30143 5 30144
spec 30140 1 30145
= 135 1
= 7877 1
spec 14 5 25998
subst 30148 13 8 30149 2307
subst 30147 42 8 30150 15921
mp 36 30146 30151
intro 30152
gen 30153
gen 30154
gen 30155
mp 47 30138 30156
intro 30157
+ 17 193
= 30159 28966
imp 30160 37
imp 38 30161
all 30162
= 9386 26002
imp 30164 104
ind 38
subst 29697 26002 1 26006 2307
subst 1680 9386 1 30167 28985
intro 30168
mp 30165 30166 30169
= 29023 9
inj 25 8
law 30172
+ 112 6
= 30174 1
subst 30175 28966 9 29931 2307
= 1 30174
addS 17 1
law 30178
refl 30159
law 30180
subst 30177 30159 29023 30179 30181
subst 29026 30159 9 30176 30182
mp 30171 30173 30183
mp 36 2307 30184
intro 30185
intro 30186
gen 30187
mp 30163 30170 30188
gen 30189
gen 30190
mp 41 30158 30191
intro 30192
+ 112 18
= 30194 1
+ 1397 5
= 30196 1
+ 23471 1
+ 1413 1
= 30199 24138
spec 23426 17 23427
spec 30200 1 30201
= 30196 13
spec 15919 5 15920
refl 19
law 30205
subst 30203 18 23471 30204 30206
subst 30197 30198 31 30202 30207
= 1 30196
+ 1397 1
= 30210 24137
spec 14780 5 14781
spec 30211 1 30212
subst 30209 19 20 30213 30206
subst 30195 19 31 30208 30214
gen 30215
gen 30216
gen 30217
mp 35 30193 30218
intro 30219
+ 17 13
+ 135 17
= 1 30222
spec 14780 1 14781
spec 23425 5 30224
refl 26
law 30226
subst 30223 26 30221 30225 30227
= 30194 113
refl 20
law 30230
subst 30229 8 13 23688 30231
subst 30195 30221 26 30228 30232
subst 30197 20 26 30233 30213
gen 30234
gen 30235
gen 30236
mp 30 30220 30237
intro 30238
+ 18 193
+ 17 28966
= 30240 30241
imp 21 30242
all 30243
+ 8 0
+ 5 26002
= 30245 30246
ind 21
+ 18 0
= 30249 1
= 18 25
= 1 9386
refl 26002
law 30253
subst 30252 26002 1 26006 30254
refl 8
law 30256
subst 30251 1 26002 30255 30257
add0 8
law 30259
subst 30250 8 30246 30258 30260
mp 30247 30248 30261
+ 1397 6
= 30263 1
s 19
s 30196
= 30266 1
s 20
s 30194
= 30269 1
+ 17 9
+ 112 29882
= 30272 113
= 1 28980
subst 30274 28966 9 29931 28996
refl 30271
law 30276
subst 30273 9 28966 30275 30277
= 1 30272
addS 17 8
law 30280
subst 30279 30271 30268 30281 30277
subst 30270 30271 30241 30278 30282
= 30266 193
refl 30265
law 30285
subst 30284 19 20 2307 30286
subst 30267 30268 30241 30283 30287
addS 18 1
law 30289
subst 30264 30265 30241 30288 30290
intro 30291
gen 30292
mp 30244 30262 30293
gen 30294
gen 30295
mp 24 30239 30296
intro 30297
= 28966 25946
imp 14 30299
all 30300
= 26002 2
ind 14
+ 0 5
= 1 30304
refl 2
law 30306
subst 30305 2 1 29717 30307
subst 29695 1 2 30308 26006
mp 30302 30303 30309
= 29882 1
s 13
= 1 25949
spec 11 1 2307
spec 10 5 30314
subst 30313 25946 30312 30315 26018
= 29882 193
refl 9
law 30318
subst 30317 8 13 2307 30319
subst 30311 30312 25946 30316 30320
subst 28981 9 25946 30321 29931
intro 30322
gen 30323
mp 30301 30310 30324
gen 30325
mp 16 30298 30326
intro 30327
+ 6 193
s 28966
= 30329 30330
imp 10 30331
all 30332
+ 193 0
= 30334 26003
ind 10
+ 6 0
= 30337 1
subst 28917 1 26002 30255 28942
add0 193
law 30340
subst 30338 193 26003 30339 30341
mp 30335 30336 30342
+ 168 6
= 30344 1
s 7
s 25952
= 30347 1
s 9
s 29882
= 30350 193
refl 30349
law 30352
subst 30351 9 28966 30275 30353
= 30347 193
refl 30346
law 30356
subst 30355 7 9 2307 30357
subst 30348 30349 30330 30354 30358
addS 6 1
law 30360
subst 30345 30346 30330 30359 30361
intro 30362
gen 30363
mp 30333 30343 30364
gen 30365
mp 12 30328 30366
intro 30367
+ 0 193
= 30369 193
imp 3 30370
all 30371
= 28682 0
ind 3
mp 30373 30374 28684
+ 0 6
= 30376 1
s 2
s 30304
= 30379 193
refl 30378
law 30381
subst 30380 2 1 2307 30382
addS 0 1
law 30384
subst 30377 30378 193 30383 30385
intro 30386
gen 30387
mp 30372 30375 30388
mp 4 30368 30389"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (n2 + (Nat.succ 0))) → (((n0 * n0) = (n1 + (Nat.succ 0))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ ((n11 * n0) + (n1 * n12))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + ((n11 * n0) + (n1 * n12)))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + (n12 * n0))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + (n12 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (n2 * n6)) = ((Nat.succ 0) + (n2 * n7))) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n2 * n6)) = (n3 + (n2 * n7))) → False)) → False) → False)) → False) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + ((Nat.succ (Nat.succ 0)) * n5)) = (n2 + ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → (((n2 * n2) = (n3 + (Nat.succ 0))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n0 + (n4 * n5)) = (n2 + (n4 * n6))) → False)) → False) → False)) → False) → (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n5) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((((Nat.succ ((n15 * n0) + (n1 * n16))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + ((n15 * n0) + (n1 * n16)))) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + (n16 * n0))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + (n16 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n14 : Nat, ((((Nat.succ n6) + n14) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n5) * n11))) + n6)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ n5) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n5) * n13))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n5) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((((Nat.succ ((n15 * n2) + (n3 * n16))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + ((n15 * n2) + (n3 * n16)))) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + (n16 * n2))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + (n16 * n2)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n5) * n11))) + n8)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n5) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n5) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((n6 + (n4 * n10)) = (n8 + (n4 * n11))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n7 + (n4 * n10)) = (n9 + (n4 * n11))) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (n2 + (Nat.succ 0))) → (((n0 * n0) = (n1 + (Nat.succ 0))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ ((n11 * n0) + (n1 * n12))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + ((n11 * n0) + (n1 * n12)))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + (n12 * n0))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + (n12 * n0))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n5)))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (n2 * n6)) = ((Nat.succ 0) + (n2 * n7))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n2 * n6)) = (n3 + (n2 * n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + ((Nat.succ (Nat.succ 0)) * n5)) = (n2 + ((Nat.succ (Nat.succ 0)) * n6)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → (((n2 * n2) = (n3 + (Nat.succ 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n0 + (n4 * n5)) = (n2 + (n4 * n6))))) → (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n5)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)))) → (((∃ n17 : Nat, (((Nat.succ ((n15 * n0) + (n1 * n16))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + ((n15 * n0) + (n1 * n16)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + (n16 * n0))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + (n16 * n0))))))))))))) ∧ (((∃ n14 : Nat, (((Nat.succ n6) + n14) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n5) * n11))) + n6)))) ∧ ((∃ n14 : Nat, (((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ n5) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n5) * n13))) + n7)))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n5)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)))) → (((∃ n17 : Nat, (((Nat.succ ((n15 * n2) + (n3 * n16))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + ((n15 * n2) + (n3 * n16)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + (n16 * n2))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + (n16 * n2))))))))))))) ∧ (((∃ n14 : Nat, (((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n5) * n11))) + n8)))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n5) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n5) * n13))) + n9)))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, ((n6 + (n4 * n10)) = (n8 + (n4 * n11))))) ∧ (∃ n10 : Nat, (∃ n11 : Nat, ((n7 + (n4 * n10)) = (n9 + (n4 * n11)))))))))))))))))))))))) :=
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
