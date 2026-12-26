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
= 4 31
imp 204 9
all 205
imp 206 9
= 23 31
imp 208 9
all 209
imp 210 9
imp 194 211
all 212
all 213
all 214
imp 207 215
all 216
all 217
= 42 31
imp 219 9
all 220
imp 221 9
imp 194 222
all 223
all 224
all 225
imp 207 226
all 227
all 228
+ 5 3
= 230 24
imp 231 9
all 232
imp 233 9
imp 194 234
all 235
all 236
all 237
imp 207 238
all 239
all 240
= 155 50
imp 242 9
all 243
imp 244 9
= 42 85
imp 246 9
all 247
imp 248 9
v n15
* 31 250
v n14
* 252 24
+ 251 253
s 254
+ 255 3
= 256 94
imp 257 9
all 258
imp 259 9
+ 99 254
= 57 261
imp 262 9
all 263
imp 264 9
imp 265 9
imp 260 266
imp 267 9
* 24 250
+ 31 269
s 270
+ 271 3
= 272 113
imp 273 9
all 274
imp 275 9
+ 118 270
= 75 277
imp 278 9
all 279
imp 280 9
imp 281 9
imp 276 282
imp 283 9
imp 284 9
imp 268 285
imp 286 9
imp 84 287
imp 66 288
imp 249 289
all 290
all 291
all 292
v n8
s 294
+ 295 3
v n9
s 297
* 298 5
s 299
= 296 300
imp 301 9
all 302
imp 303 9
* 3 300
+ 305 294
= 13 306
imp 307 9
all 308
imp 309 9
imp 310 9
imp 304 311
imp 312 9
+ 138 3
* 298 24
s 315
= 314 316
imp 317 9
all 318
imp 319 9
* 3 316
+ 321 57
= 31 322
imp 323 9
all 324
imp 325 9
imp 326 9
imp 320 327
imp 328 9
imp 329 9
imp 313 330
imp 331 9
imp 332 9
imp 293 333
imp 334 9
imp 335 9
imp 40 336
imp 337 9
imp 338 9
imp 22 339
imp 340 9
imp 341 9
all 342
imp 343 9
imp 344 9
all 345
imp 346 9
imp 347 9
all 348
imp 349 9
imp 350 9
all 351
imp 352 9
v n13
= 42 354
imp 355 9
all 356
imp 357 9
imp 358 289
all 359
all 360
all 361
s 43
* 363 5
s 364
= 137 365
imp 366 9
all 367
imp 368 9
* 3 365
+ 370 50
= 13 371
imp 372 9
all 373
imp 374 9
imp 375 9
imp 369 376
imp 377 9
* 363 24
s 379
= 155 380
imp 381 9
all 382
imp 383 9
* 3 380
+ 385 75
= 31 386
imp 387 9
all 388
imp 389 9
imp 390 9
imp 384 391
imp 392 9
imp 393 9
imp 378 394
imp 395 9
imp 396 9
imp 362 397
imp 398 9
imp 399 9
imp 40 400
imp 401 9
imp 402 9
imp 22 403
imp 404 9
imp 405 9
all 406
imp 407 9
imp 408 9
all 409
imp 410 9
imp 411 9
all 412
imp 413 9
imp 414 9
all 415
imp 416 9
s 13
+ 418 3
= 419 31
imp 420 9
all 421
imp 422 9
= 42 24
imp 424 9
all 425
imp 426 9
imp 427 9
imp 423 428
imp 429 9
imp 417 430
imp 353 431
imp 245 432
all 433
all 434
all 435
all 436
all 437
all 438
imp 207 439
all 440
all 441
imp 442 9
imp 241 443
imp 444 9
imp 445 9
imp 229 446
imp 447 9
imp 448 9
imp 218 449
imp 450 9
imp 451 9
imp 203 452
imp 453 9"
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
= 217 17
imp 1353 89
all 1354
imp 1355 89
imp 990 373
all 1357
all 1358
all 1359
imp 1356 1360
all 1361
all 1362
= 217 278
imp 1364 89
all 1365
imp 1366 89
* 17 278
* 127 5
+ 1368 1369
= 169 1370
imp 1371 89
all 1372
imp 1373 89
* 5 278
+ 17 1375
= 7 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 1374 1381
imp 1382 89
imp 990 1383
imp 1367 1384
all 1385
all 1386
all 1387
all 1388
all 1389
= 250 17
imp 1391 89
all 1392
imp 1393 89
imp 990 1394
all 1395
all 1396
all 1397
imp 1356 1398
all 1399
all 1400
imp 990 121
all 1402
all 1403
all 1404
imp 1356 1405
all 1406
all 1407
s 290
+ 1409 1
= 1410 1275
imp 1411 89
all 1412
imp 1413 89
+ 1280 290
= 127 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1414 1420
imp 1421 89
+ 935 1
= 1423 1290
imp 1424 89
all 1425
imp 1426 89
+ 1295 262
= 17 1428
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1427 1433
imp 1434 89
imp 1435 89
imp 1422 1436
imp 1437 89
imp 1438 89
imp 1272 1439
imp 1440 89
imp 1441 89
imp 248 1442
imp 1443 89
imp 1444 89
imp 232 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
= 112 5
= 17 1
imp 1461 89
imp 1460 1462
imp 1463 89
imp 1327 1464
imp 1459 1465
all 1466
all 1467
all 1468
all 1469
all 1470
all 1471
all 1472
= 951 255
imp 1474 89
all 1475
imp 1476 89
v n15
* 17 1478
* 1229 5
+ 1479 1480
s 1481
+ 1482 1
= 1483 297
imp 1484 89
all 1485
imp 1486 89
+ 302 1481
= 262 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 1487 1493
imp 1494 89
* 5 1478
+ 17 1496
s 1497
+ 1498 1
= 1499 316
imp 1500 89
all 1501
imp 1502 89
+ 321 1497
= 278 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1503 1509
imp 1510 89
imp 1511 89
imp 1495 1512
imp 1513 89
imp 287 1514
imp 271 1515
imp 1228 1516
all 1517
all 1518
all 1519
imp 1520 1439
imp 1521 89
imp 1522 89
imp 248 1523
imp 1524 89
imp 1525 89
imp 232 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
= 250 1231
imp 1541 89
all 1542
imp 1543 89
imp 1544 1516
all 1545
all 1546
all 1547
* 991 112
s 1549
= 934 1550
imp 1551 89
all 1552
imp 1553 89
* 1 1550
+ 1555 255
= 127 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1554 1561
imp 1562 89
* 991 5
s 1564
= 951 1565
imp 1566 89
all 1567
imp 1568 89
* 1 1565
+ 1570 278
= 17 1571
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 1569 1576
imp 1577 89
imp 1578 89
imp 1563 1579
imp 1580 89
imp 1581 89
imp 1548 1582
imp 1583 89
imp 1584 89
imp 248 1585
imp 1586 89
imp 1587 89
imp 232 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
= 703 17
imp 1603 89
all 1604
imp 1605 89
= 250 5
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 1606 1611
imp 1612 89
imp 1602 1613
imp 1540 1614
imp 1477 1615
all 1616
all 1617
all 1618
all 1619
all 1620
all 1621
imp 1356 1622
all 1623
all 1624
imp 1625 89
imp 1408 1626
imp 1627 89
imp 1628 89
imp 1401 1629
imp 1630 89
imp 1631 89
imp 1363 1632
imp 1633 89
hyp
mp 1078 1635 1635
mp 1363 1635 1635
mp 1401 1635 1635
mp 1408 1635 1635
mp 1625 1639 1635
intro 1640
mp 1628 1638 1641
intro 1642
mp 1631 1637 1643
intro 1644
mp 1634 1636 1645
intro 1646
intro 1647
= 951 933
imp 1649 89
all 1650
imp 1651 89
s 1231
= 250 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 1516
all 1658
all 1659
all 1660
s 991
* 1662 112
s 1663
= 934 1664
imp 1665 89
all 1666
imp 1667 89
* 1 1664
+ 1669 255
= 127 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 1668 1675
imp 1676 89
* 1662 5
s 1678
= 951 1679
imp 1680 89
all 1681
imp 1682 89
* 1 1679
+ 1684 278
= 17 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1683 1690
imp 1691 89
imp 1692 89
imp 1677 1693
imp 1694 89
imp 1695 89
imp 1661 1696
imp 1697 89
imp 1698 89
imp 248 1699
imp 1700 89
imp 1701 89
imp 232 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 1613
imp 1540 1717
imp 1652 1718
all 1719
all 1720
all 1721
all 1722
all 1723
imp 1621 1724
all 1725
= 951 0
imp 1727 89
all 1728
imp 1729 89
imp 254 1268
all 1731
all 1732
all 1733
imp 1734 1148
imp 1735 89
imp 1736 89
imp 248 1737
imp 1738 89
imp 1739 89
imp 232 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 1613
imp 1459 1755
imp 1730 1756
all 1757
all 1758
all 1759
all 1760
all 1761
ind 1621
= 951 278
imp 1764 89
all 1765
imp 1766 89
spec 181 127 1635
= 2 278
imp 1769 89
all 1770
imp 1771 89
= 934 0
imp 1773 89
all 1774
imp 1775 89
= 934 5
imp 1777 89
all 1778
imp 1779 89
imp 97 1780
imp 1776 1781
= 1423 17
imp 1783 89
all 1784
imp 1785 89
= 1423 5
imp 1787 89
all 1788
imp 1789 89
imp 108 1790
imp 1786 1791
all 1792
spec 125 702 1635
spec 1793 0 1794
spec 1782 127 1795
mp 1730 1796 1635
spec 97 127 1635
mp 1772 1797 1798
mp 1767 1768 1799
intro 1800
dne 1801
intro 1802
intro 1803
intro 1804
gen 1805
gen 1806
gen 1807
gen 1808
gen 1809
mp 1762 1763 1810
= 250 1478
imp 1812 89
all 1813
imp 1814 89
v n17
* 17 1816
v n16
* 1818 5
+ 1817 1819
s 1820
+ 1821 1
= 1822 297
imp 1823 89
all 1824
imp 1825 89
+ 302 1820
= 262 1827
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
imp 1826 1832
imp 1833 89
* 5 1816
+ 17 1835
s 1836
+ 1837 1
= 1838 316
imp 1839 89
all 1840
imp 1841 89
+ 321 1836
= 278 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1842 1848
imp 1849 89
imp 1850 89
imp 1834 1851
imp 1852 89
imp 287 1853
imp 271 1854
imp 1815 1855
all 1856
all 1857
all 1858
s 889
* 1860 112
s 1861
= 934 1862
imp 1863 89
all 1864
imp 1865 89
* 1 1862
+ 1867 255
= 127 1868
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
imp 1866 1873
imp 1874 89
* 1860 5
s 1876
= 951 1877
imp 1878 89
all 1879
imp 1880 89
* 1 1877
+ 1882 278
= 17 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1881 1888
imp 1889 89
imp 1890 89
imp 1875 1891
imp 1892 89
imp 1893 89
imp 1859 1894
imp 1895 89
imp 1896 89
imp 248 1897
imp 1898 89
imp 1899 89
imp 232 1900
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
imp 1911 89
all 1912
imp 1913 89
* 290 1
+ 311 1915
= 112 1916
* 1 288
+ 5 1918
= 17 1919
imp 1920 89
imp 1917 1921
imp 1922 89
imp 1923 89
imp 1914 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
all 1930
s 1229
= 250 1932
imp 1933 89
all 1934
imp 1935 89
* 17 1818
* 1478 5
+ 1937 1938
s 1939
+ 1940 1
= 1941 297
imp 1942 89
all 1943
imp 1944 89
+ 302 1939
= 262 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1945 1951
imp 1952 89
* 5 1818
+ 17 1954
s 1955
+ 1956 1
= 1957 316
imp 1958 89
all 1959
imp 1960 89
+ 321 1955
= 278 1962
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
imp 1961 1967
imp 1968 89
imp 1969 89
imp 1953 1970
imp 1971 89
imp 287 1972
imp 271 1973
imp 1936 1974
all 1975
all 1976
all 1977
s 891
s 1979
* 1980 112
s 1981
= 1423 1982
imp 1983 89
all 1984
imp 1985 89
* 1 1982
+ 1987 262
= 127 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1986 1993
imp 1994 89
* 1980 5
s 1996
= 951 1997
imp 1998 89
all 1999
imp 2000 89
* 1 1997
+ 2002 278
= 17 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2001 2008
imp 2009 89
imp 2010 89
imp 1995 2011
imp 2012 89
imp 2013 89
imp 1978 2014
imp 2015 89
imp 2016 89
imp 248 2017
imp 2018 89
imp 2019 89
imp 232 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
= 250 1818
imp 2035 89
all 2036
imp 2037 89
v n18
* 17 2039
* 1816 5
+ 2040 2041
s 2042
+ 2043 1
= 2044 297
imp 2045 89
all 2046
imp 2047 89
+ 302 2042
= 262 2049
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 2048 2054
imp 2055 89
* 5 2039
+ 17 2057
s 2058
+ 2059 1
= 2060 316
imp 2061 89
all 2062
imp 2063 89
+ 321 2058
= 278 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 2064 2070
imp 2071 89
imp 2072 89
imp 2056 2073
imp 2074 89
imp 287 2075
imp 271 2076
imp 2038 2077
all 2078
all 2079
all 2080
* 1653 112
s 2082
= 934 2083
imp 2084 89
all 2085
imp 2086 89
* 1 2083
+ 2088 255
= 127 2089
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 2087 2094
imp 2095 89
* 1653 5
s 2097
= 951 2098
imp 2099 89
all 2100
imp 2101 89
* 1 2098
+ 2103 278
= 17 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 2102 2109
imp 2110 89
imp 2111 89
imp 2096 2112
imp 2113 89
imp 2114 89
imp 2081 2115
imp 2116 89
imp 2117 89
imp 248 2118
imp 2119 89
imp 2120 89
imp 232 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
* 5 884
* 288 1
+ 2136 2137
= 127 2138
* 1 884
+ 5 2140
= 17 2141
imp 2142 89
imp 2139 2143
imp 2144 89
imp 2145 89
imp 2135 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2034 2154
s 1478
= 250 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 1855
all 2161
all 2162
all 2163
s 1860
* 2165 112
s 2166
= 934 2167
imp 2168 89
all 2169
imp 2170 89
* 1 2167
+ 2172 255
= 127 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 2171 2178
imp 2179 89
* 2165 5
s 2181
= 951 2182
imp 2183 89
all 2184
imp 2185 89
* 1 2182
+ 2187 278
= 17 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
imp 2186 2193
imp 2194 89
imp 2195 89
imp 2180 2196
imp 2197 89
imp 2198 89
imp 2164 2199
imp 2200 89
imp 2201 89
imp 248 2202
imp 2203 89
imp 2204 89
imp 232 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
= 250 1816
imp 2220 89
all 2221
imp 2222 89
v n19
* 17 2224
* 2039 5
+ 2225 2226
s 2227
+ 2228 1
= 2229 297
imp 2230 89
all 2231
imp 2232 89
+ 302 2227
= 262 2234
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
imp 2233 2239
imp 2240 89
* 5 2224
+ 17 2242
s 2243
+ 2244 1
= 2245 316
imp 2246 89
all 2247
imp 2248 89
+ 321 2243
= 278 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
imp 2249 2255
imp 2256 89
imp 2257 89
imp 2241 2258
imp 2259 89
imp 287 2260
imp 271 2261
imp 2223 2262
all 2263
all 2264
all 2265
* 1932 112
s 2267
= 934 2268
imp 2269 89
all 2270
imp 2271 89
* 1 2268
+ 2273 255
= 127 2274
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 2272 2279
imp 2280 89
* 1932 5
s 2282
= 951 2283
imp 2284 89
all 2285
imp 2286 89
* 1 2283
+ 2288 278
= 17 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
imp 2287 2294
imp 2295 89
imp 2296 89
imp 2281 2297
imp 2298 89
imp 2299 89
imp 2266 2300
imp 2301 89
imp 2302 89
imp 248 2303
imp 2304 89
imp 2305 89
imp 232 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
* 884 1
+ 1096 2321
= 112 2322
* 1 891
+ 5 2324
= 17 2325
imp 2326 89
imp 2323 2327
imp 2328 89
imp 2329 89
imp 2320 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2219 2338
all 2339
imp 995 2077
all 2341
all 2342
all 2343
imp 2344 1204
imp 2345 89
imp 2346 89
imp 248 2347
imp 2348 89
imp 2349 89
imp 232 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
v n20
* 17 2365
* 2224 5
+ 2366 2367
s 2368
+ 2369 1
= 2370 297
imp 2371 89
all 2372
imp 2373 89
+ 302 2368
= 262 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2374 2380
imp 2381 89
* 5 2365
+ 17 2383
s 2384
+ 2385 1
= 2386 316
imp 2387 89
all 2388
imp 2389 89
+ 321 2384
= 278 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 2390 2396
imp 2397 89
imp 2398 89
imp 2382 2399
imp 2400 89
imp 287 2401
imp 271 2402
imp 1228 2403
all 2404
all 2405
all 2406
imp 2407 1307
imp 2408 89
imp 2409 89
imp 248 2410
imp 2411 89
imp 2412 89
imp 232 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
* 891 1
+ 908 2428
= 112 2429
* 1 889
+ 5 2431
= 17 2432
imp 2433 89
imp 2430 2434
imp 2435 89
imp 2436 89
imp 2427 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2364 2445
all 2446
all 2447
+ 2225 892
s 2449
+ 2450 1
= 2451 297
imp 2452 89
all 2453
imp 2454 89
+ 302 2449
= 262 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2455 2461
imp 2462 89
imp 2463 2258
imp 2464 89
imp 287 2465
imp 271 2466
imp 995 2467
all 2468
all 2469
all 2470
imp 2471 1204
imp 2472 89
imp 2473 89
imp 248 2474
imp 2475 89
imp 2476 89
imp 232 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
v n21
* 17 2492
+ 2493 1232
s 2494
+ 2495 1
= 2496 297
imp 2497 89
all 2498
imp 2499 89
+ 302 2494
= 262 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 2500 2506
imp 2507 89
* 5 2492
+ 17 2509
s 2510
+ 2511 1
= 2512 316
imp 2513 89
all 2514
imp 2515 89
+ 321 2510
= 278 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 2516 2522
imp 2523 89
imp 2524 89
imp 2508 2525
imp 2526 89
imp 287 2527
imp 271 2528
imp 1228 2529
all 2530
all 2531
all 2532
imp 2533 1307
imp 2534 89
imp 2535 89
imp 248 2536
imp 2537 89
imp 2538 89
imp 232 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
* 5 1231
+ 2554 1329
= 112 2555
* 1 1231
+ 5 2557
= 17 2558
imp 2559 89
imp 2556 2560
imp 2561 89
imp 2562 89
imp 2553 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2491 2571
all 2572
all 2573
all 2574
spec 1351 262 1635
spec 2575 255 2576
spec 2448 278 2577
spec 2340 5 2578
spec 2155 1 2579
mp 1716 2580 1635
= 951 112
imp 2582 89
all 2583
imp 2584 89
imp 1606 89
imp 2585 2586
imp 2587 89
= 934 127
imp 2589 89
all 2590
imp 2591 89
imp 2585 89
imp 2592 2593
imp 2594 89
= 255 262
imp 2596 89
= 1 127
refl 112
law 2599
subst 2598 112 1916 1635 2600
* 17 884
* 288 5
+ 2602 2603
= 25 2604
imp 2605 89
all 2606
imp 2607 89
= 934 17
imp 2609 89
all 2610
imp 2611 89
= 1423 112
imp 2613 89
all 2614
imp 2615 89
imp 121 1790
imp 2616 2617
= 1410 17
imp 2619 89
all 2620
imp 2621 89
= 1410 5
imp 2623 89
all 2624
imp 2625 89
imp 108 2626
imp 2622 2627
all 2628
spec 125 704 1635
spec 2629 5 2630
spec 2618 1916 2631
= 951 5
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
imp 2612 2637
= 250 1229
imp 2639 89
all 2640
imp 2641 89
imp 2642 1855
all 2643
all 2644
all 2645
+ 991 1
* 1979 112
s 2648
= 2647 2649
imp 2650 89
all 2651
imp 2652 89
* 1 2649
+ 2654 884
= 127 2655
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2653 2660
imp 2661 89
+ 1273 1
* 1979 5
s 2664
= 2663 2665
imp 2666 89
all 2667
imp 2668 89
* 1 2665
+ 2670 288
= 17 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
imp 2669 2676
imp 2677 89
imp 2678 89
imp 2662 2679
imp 2680 89
imp 2681 89
imp 2646 2682
imp 2683 89
imp 2684 89
imp 248 2685
imp 2686 89
imp 2687 89
imp 232 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
= 1423 290
imp 2703 89
all 2704
imp 2705 89
= 1410 288
imp 2707 89
all 2708
imp 2709 89
imp 1815 2077
all 2711
all 2712
all 2713
+ 1979 1
= 2715 1862
imp 2716 89
all 2717
imp 2718 89
+ 1867 891
= 127 2720
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
imp 2719 2725
imp 2726 89
= 2647 1877
imp 2728 89
all 2729
imp 2730 89
+ 1882 884
= 17 2732
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
imp 2731 2737
imp 2738 89
imp 2739 89
imp 2727 2740
imp 2741 89
imp 2742 89
imp 2714 2743
imp 2744 89
imp 2745 89
imp 248 2746
imp 2747 89
imp 2748 89
imp 232 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
= 1423 2083
imp 2764 89
all 2765
imp 2766 89
+ 2088 262
= 127 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2767 2773
imp 2774 89
imp 2775 2112
imp 2776 89
imp 2777 89
imp 2081 2778
imp 2779 89
imp 2780 89
imp 248 2781
imp 2782 89
imp 2783 89
imp 232 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 1780 89
imp 2616 2799
imp 2800 89
imp 2798 2801
imp 2763 2802
imp 2710 2803
= 2663 884
imp 2805 89
all 2806
imp 2807 89
imp 2038 2262
all 2809
all 2810
all 2811
+ 1860 1
= 2813 2083
imp 2814 89
all 2815
imp 2816 89
+ 2088 889
= 127 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 2817 2823
imp 2824 89
= 2715 2098
imp 2826 89
all 2827
imp 2828 89
+ 2103 891
= 17 2830
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
imp 2829 2835
imp 2836 89
imp 2837 89
imp 2825 2838
imp 2839 89
imp 2840 89
imp 2812 2841
imp 2842 89
imp 2843 89
imp 248 2844
imp 2845 89
imp 2846 89
imp 232 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 1790 89
imp 2622 2862
imp 2863 89
imp 2320 2864
imp 2861 2865
imp 2808 2866
all 2867
= 2647 891
imp 2869 89
all 2870
imp 2871 89
imp 2223 2403
all 2873
all 2874
all 2875
+ 1653 1
= 2877 2268
imp 2878 89
all 2879
imp 2880 89
+ 2273 1231
= 127 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2881 2887
imp 2888 89
= 1423 2283
imp 2890 89
all 2891
imp 2892 89
+ 2288 262
= 17 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2893 2899
imp 2900 89
imp 2901 89
imp 2889 2902
imp 2903 89
imp 2904 89
imp 2876 2905
imp 2906 89
imp 2907 89
imp 248 2908
imp 2909 89
imp 2910 89
imp 232 2911
imp 2912 89
imp 2913 89
all 2914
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
= 250 2039
imp 2926 89
all 2927
imp 2928 89
imp 2929 2403
all 2930
all 2931
all 2932
* 2156 112
s 2934
= 934 2935
imp 2936 89
all 2937
imp 2938 89
* 1 2935
+ 2940 255
= 127 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2939 2946
imp 2947 89
* 2156 5
s 2949
= 951 2950
imp 2951 89
all 2952
imp 2953 89
* 1 2950
+ 2955 278
= 17 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
imp 2954 2961
imp 2962 89
imp 2963 89
imp 2948 2964
imp 2965 89
imp 2966 89
imp 2933 2967
imp 2968 89
imp 2969 89
imp 248 2970
imp 2971 89
imp 2972 89
imp 232 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
= 2663 17
imp 2988 89
all 2989
imp 2990 89
imp 2991 1611
imp 2992 89
imp 2987 2993
imp 2925 2994
imp 2872 2995
all 2996
all 2997
= 2715 889
imp 2999 89
all 3000
imp 3001 89
* 2365 5
+ 2493 3003
s 3004
+ 3005 1
= 3006 297
imp 3007 89
all 3008
imp 3009 89
+ 302 3004
= 262 3011
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 3010 3016
imp 3017 89
imp 3018 2525
imp 3019 89
imp 287 3020
imp 271 3021
imp 2929 3022
all 3023
all 3024
all 3025
= 1410 2935
imp 3027 89
all 3028
imp 3029 89
+ 2940 290
= 127 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 3030 3036
imp 3037 89
= 1423 2950
imp 3039 89
all 3040
imp 3041 89
+ 2955 262
= 17 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3042 3048
imp 3049 89
imp 3050 89
imp 3038 3051
imp 3052 89
imp 3053 89
imp 3026 3054
imp 3055 89
imp 3056 89
imp 248 3057
imp 3058 89
imp 3059 89
imp 232 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
= 250 2224
imp 3075 89
all 3076
imp 3077 89
imp 3078 3022
all 3079
all 3080
all 3081
s 1818
* 3083 112
s 3084
= 934 3085
imp 3086 89
all 3087
imp 3088 89
* 1 3085
+ 3090 255
= 127 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3089 3096
imp 3097 89
* 3083 5
s 3099
= 951 3100
imp 3101 89
all 3102
imp 3103 89
* 1 3100
+ 3105 278
= 17 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 3104 3111
imp 3112 89
imp 3113 89
imp 3098 3114
imp 3115 89
imp 3116 89
imp 3082 3117
imp 3118 89
imp 3119 89
imp 248 3120
imp 3121 89
imp 3122 89
imp 232 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 1613
imp 3074 3138
imp 3002 3139
all 3140
all 3141
all 3142
= 951 1231
imp 3144 89
all 3145
imp 3146 89
v n22
* 17 3148
* 2492 5
+ 3149 3150
s 3151
+ 3152 1
= 3153 297
imp 3154 89
all 3155
imp 3156 89
+ 302 3151
= 262 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 3157 3163
imp 3164 89
* 5 3148
+ 17 3166
s 3167
+ 3168 1
= 3169 316
imp 3170 89
all 3171
imp 3172 89
+ 321 3167
= 278 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 3173 3179
imp 3180 89
imp 3181 89
imp 3165 3182
imp 3183 89
imp 287 3184
imp 271 3185
imp 1228 3186
all 3187
all 3188
all 3189
imp 3190 1439
imp 3191 89
imp 3192 89
imp 248 3193
imp 3194 89
imp 3195 89
imp 232 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
= 250 2365
imp 3211 89
all 3212
imp 3213 89
imp 3214 3186
all 3215
all 3216
all 3217
s 1816
* 3219 112
s 3220
= 934 3221
imp 3222 89
all 3223
imp 3224 89
* 1 3221
+ 3226 255
= 127 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 3225 3232
imp 3233 89
* 3219 5
s 3235
= 951 3236
imp 3237 89
all 3238
imp 3239 89
* 1 3236
+ 3241 278
= 17 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3240 3247
imp 3248 89
imp 3249 89
imp 3234 3250
imp 3251 89
imp 3252 89
imp 3218 3253
imp 3254 89
imp 3255 89
imp 248 3256
imp 3257 89
imp 3258 89
imp 232 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 1613
imp 3210 3274
imp 3147 3275
all 3276
all 3277
all 3278
all 3279
spec 3280 255 1635
spec 3143 278 3281
spec 2998 127 3282
spec 2868 5 3283
spec 2804 1 3284
+ 262 1
= 3286 290
imp 3287 89
all 3288
imp 3289 89
+ 290 1
= 3291 5
imp 3292 89
all 3293
imp 3294 89
= 262 1
imp 3296 89
imp 3297 2626
imp 3295 3298
spec 210 255 1635
spec 3299 262 3300
= 1423 1409
imp 3302 89
all 3303
imp 3304 89
= 1410 6
imp 3306 89
all 3307
imp 3308 89
imp 3309 3295
spec 400 255 1635
spec 3310 262 3311
mp 3305 3312 1635
mp 3290 3301 3313
mp 2597 3314 1635
mp 2706 3285 3315
mp 2702 3316 1635
mp 1914 3317 1635
mp 2612 1635 1635
intro 3319
intro 3320
mp 2638 3318 3321
intro 3322
dne 3323
mp 2612 2632 3324
= 169 2604
imp 3326 89
all 3327
imp 3328 89
= 25 168
imp 3330 89
all 3331
imp 3332 89
= 113 249
imp 3334 89
all 3335
imp 3336 89
imp 1610 121
imp 3337 3338
= 128 17
imp 3340 89
all 3341
imp 3342 89
imp 108 764
imp 3343 3344
all 3345
spec 125 5 1635
spec 3346 6 3347
spec 3339 1916 3348
spec 102 5 1635
mp 3333 3349 3350
+ 17 2136
= 7 3352
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 3329 3357
= 217 884
imp 3359 89
all 3360
imp 3361 89
= 217 891
imp 3363 89
all 3364
imp 3365 89
* 112 891
+ 3367 1080
= 250 3368
imp 3369 89
all 3370
imp 3371 89
+ 112 1096
= 7 3373
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 3372 3378
imp 3379 89
imp 2798 3380
imp 3366 3381
= 217 889
imp 3383 89
all 3384
imp 3385 89
= 169 893
imp 3387 89
all 3388
imp 3389 89
= 7 909
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
imp 3390 3395
imp 3396 89
imp 2320 3397
imp 3386 3398
all 3399
= 217 1231
imp 3401 89
all 3402
imp 3403 89
imp 888 2403
all 3405
all 3406
all 3407
imp 3408 970
imp 3409 89
imp 3410 89
imp 248 3411
imp 3412 89
imp 3413 89
imp 232 3414
imp 3415 89
imp 3416 89
all 3417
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
* 17 1231
* 889 5
+ 3429 3430
= 169 3431
imp 3432 89
all 3433
imp 3434 89
+ 17 2554
= 7 3436
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 3435 3441
imp 3442 89
imp 3428 3443
imp 3404 3444
all 3445
all 3446
= 217 1229
imp 3448 89
all 3449
imp 3450 89
+ 2493 892
s 3452
+ 3453 1
= 3454 297
imp 3455 89
all 3456
imp 3457 89
+ 302 3452
= 262 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 3458 3464
imp 3465 89
imp 3466 2525
imp 3467 89
imp 287 3468
imp 271 3469
imp 888 3470
all 3471
all 3472
all 3473
imp 3474 970
imp 3475 89
imp 3476 89
imp 248 3477
imp 3478 89
imp 3479 89
imp 232 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
+ 1230 1369
= 169 3495
imp 3496 89
all 3497
imp 3498 89
= 7 1249
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3499 3504
imp 3505 89
imp 3494 3506
imp 3451 3507
all 3508
all 3509
all 3510
spec 1389 288 1635
spec 3511 290 3512
spec 3447 262 3513
spec 3400 5 3514
spec 3382 1 3515
mp 3362 3516 1635
mp 1914 3517 1635
mp 3329 1635 1635
intro 3519
intro 3520
mp 3358 3518 3521
intro 3522
dne 3523
mp 3329 3351 3524
mp 2608 3325 3525
subst 1790 1916 112 2601 3526
mp 2592 1635 3527
= 1 112
refl 17
law 3530
subst 3529 17 1919 1635 3531
= 8 3352
imp 3533 89
all 3534
imp 3535 89
imp 108 1780
imp 2612 3537
spec 1793 1 1794
spec 3538 1919 3539
mp 2636 1635 1635
intro 3541
intro 3542
mp 2638 3318 3543
intro 3544
dne 3545
mp 2636 3540 3546
imp 186 108
imp 3333 3548
spec 125 1 1635
spec 124 193 3550
spec 3549 1919 3551
spec 102 1 1635
mp 102 3552 3553
mp 3356 1635 1635
intro 3555
intro 3556
mp 3358 3518 3557
intro 3558
dne 3559
mp 3356 3554 3560
mp 3536 3547 3561
subst 1780 1919 17 3532 3562
mp 2585 3528 3563
intro 3564
mp 2595 1635 3565
intro 3566
= 7 278
imp 3568 89
all 3569
imp 3570 89
= 1 255
= 278 5
= 127 1
imp 3574 89
imp 3573 3575
= 2647 1862
imp 3577 89
all 3578
imp 3579 89
+ 1867 884
= 127 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3580 3586
imp 3587 89
= 2663 1877
imp 3589 89
all 3590
imp 3591 89
+ 1882 288
= 17 3593
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 3592 3598
imp 3599 89
imp 3600 89
imp 3588 3601
imp 3602 89
imp 3603 89
imp 1859 3604
imp 3605 89
imp 3606 89
imp 248 3607
imp 3608 89
imp 3609 89
imp 232 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
= 2715 2083
imp 3625 89
all 3626
imp 3627 89
+ 2088 891
= 127 3629
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
imp 3628 3634
imp 3635 89
= 2647 2098
imp 3637 89
all 3638
imp 3639 89
+ 2103 884
= 17 3641
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 3640 3646
imp 3647 89
imp 3648 89
imp 3636 3649
imp 3650 89
imp 3651 89
imp 2081 3652
imp 3653 89
imp 3654 89
imp 248 3655
imp 3656 89
imp 3657 89
imp 232 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
= 255 17
= 278 1
imp 3674 89
imp 3673 3675
imp 3676 89
imp 2798 3677
imp 3672 3678
= 2813 2268
imp 3680 89
all 3681
imp 3682 89
+ 2273 889
= 127 3684
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
imp 3683 3689
imp 3690 89
= 2715 2283
imp 3692 89
all 3693
imp 3694 89
+ 2288 891
= 17 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 3695 3701
imp 3702 89
imp 3703 89
imp 3691 3704
imp 3705 89
imp 3706 89
imp 2266 3707
imp 3708 89
imp 3709 89
imp 248 3710
imp 3711 89
imp 3712 89
imp 232 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
= 262 5
= 255 1
imp 3729 89
imp 3728 3730
imp 3731 89
imp 2320 3732
imp 3727 3733
all 3734
= 2877 2935
imp 3736 89
all 3737
imp 3738 89
+ 2940 1231
= 127 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3739 3745
imp 3746 89
imp 3747 3051
imp 3748 89
imp 3749 89
imp 2933 3750
imp 3751 89
imp 3752 89
imp 248 3753
imp 3754 89
imp 3755 89
imp 232 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
= 290 5
imp 3771 1462
imp 3772 89
imp 2987 3773
imp 3770 3774
all 3775
all 3776
= 1410 3085
imp 3778 89
all 3779
imp 3780 89
+ 3090 290
= 127 3782
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
imp 3781 3787
imp 3788 89
= 1423 3100
imp 3790 89
all 3791
imp 3792 89
+ 3105 262
= 17 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
imp 3793 3799
imp 3800 89
imp 3801 89
imp 3789 3802
imp 3803 89
imp 3804 89
imp 3082 3805
imp 3806 89
imp 3807 89
imp 248 3808
imp 3809 89
imp 3810 89
imp 232 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3137 1464
imp 3825 3826
all 3827
all 3828
all 3829
imp 3190 1307
imp 3831 89
imp 3832 89
imp 248 3833
imp 3834 89
imp 3835 89
imp 232 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 1464
imp 3210 3851
all 3852
all 3853
all 3854
all 3855
v n23
* 17 3857
+ 3858 1232
s 3859
+ 3860 1
= 3861 297
imp 3862 89
all 3863
imp 3864 89
+ 302 3859
= 262 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 3865 3871
imp 3872 89
* 5 3857
+ 17 3874
s 3875
+ 3876 1
= 3877 316
imp 3878 89
all 3879
imp 3880 89
+ 321 3875
= 278 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3881 3887
imp 3888 89
imp 3889 89
imp 3873 3890
imp 3891 89
imp 287 3892
imp 271 3893
imp 1228 3894
all 3895
all 3896
all 3897
imp 3898 1439
imp 3899 89
imp 3900 89
imp 248 3901
imp 3902 89
imp 3903 89
imp 232 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3898 1307
imp 3919 89
imp 3920 89
imp 248 3921
imp 3922 89
imp 3923 89
imp 232 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 1464
imp 3918 3939
all 3940
all 3941
all 3942
all 3943
all 3944
spec 1472 288 1635
spec 3945 290 3946
spec 3856 262 3947
spec 3830 278 3948
spec 3777 127 3949
spec 3735 5 3950
spec 3679 1 3951
= 250 290
imp 3953 89
all 3954
imp 3955 89
imp 3956 2077
all 3957
all 3958
all 3959
* 704 112
s 3961
= 2715 3962
imp 3963 89
all 3964
imp 3965 89
* 1 3962
+ 3967 891
= 127 3968
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
imp 3966 3973
imp 3974 89
* 704 5
s 3976
= 2647 3977
imp 3978 89
all 3979
imp 3980 89
* 1 3977
+ 3982 884
= 17 3983
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 3981 3988
imp 3989 89
imp 3990 89
imp 3975 3991
imp 3992 89
imp 3993 89
imp 3960 3994
imp 3995 89
imp 3996 89
imp 248 3997
imp 3998 89
imp 3999 89
imp 232 4000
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
subst 4014 255 262 1635 1635
mp 3624 3952 4015
mp 1914 4016 1635
mp 3573 1635 1635
intro 4018
intro 4019
mp 3576 4017 4020
intro 4021
dne 4022
refl 278
law 4024
subst 3572 278 5 4023 4025
subst 1610 1916 112 2601 3524
subst 3571 5 278 4026 4027
mp 2592 1635 4028
= 7 127
imp 4030 89
all 4031
imp 4032 89
= 1 278
mp 3574 1635 1635
intro 4035
intro 4036
mp 3576 4017 4037
intro 4038
dne 4039
refl 127
law 4041
subst 4034 127 1 4040 4042
subst 186 1919 17 3532 3560
subst 4033 1 127 4043 4044
mp 2585 4029 4045
intro 4046
mp 2595 1635 4047
intro 4048
mp 2597 3567 4049
intro 4050
dne 4051
intro 4052
mp 1920 1635 1635
intro 4054
intro 4055
mp 1922 1635 4056
intro 4057
dne 4058
mp 1920 4053 4059
intro 4060
mp 1917 1635 1635
intro 4062
intro 4063
mp 1922 1635 4064
intro 4065
dne 4066
mp 1917 4061 4067
intro 4068
mp 1923 1635 1635
intro 4070
intro 4071
mp 1925 1635 4072
intro 4073
dne 4074
mp 1923 4069 4075
intro 4076
mp 1914 1635 1635
intro 4078
intro 4079
mp 1925 1635 4080
intro 4081
dne 4082
mp 1914 4077 4083
intro 4084
mp 1926 4085 1635
mp 2595 1635 4086
intro 4087
gen 4088
mp 1928 1635 4089
intro 4090
dne 4091
mp 2588 1635 4092
intro 4093
gen 4094
mp 1931 2581 4095
intro 4096
dne 4097
intro 4098
intro 4099
intro 4100
gen 4101
gen 4102
gen 4103
gen 4104
gen 4105
intro 4106
gen 4107
mp 1726 1811 4108
intro 4109
gen 4110
gen 4111
mp 1625 1648 4112
intro 4113
= 250 1860
imp 4115 89
all 4116
imp 4117 89
imp 4118 1268
all 4119
all 4120
all 4121
s 1273
* 4123 112
s 4124
= 1410 4125
imp 4126 89
all 4127
imp 4128 89
* 1 4125
+ 4130 290
= 127 4131
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 4129 4136
imp 4137 89
* 4123 5
s 4139
= 1423 4140
imp 4141 89
all 4142
imp 4143 89
* 1 4140
+ 4145 262
= 17 4146
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
imp 4144 4151
imp 4152 89
imp 4153 89
imp 4138 4154
imp 4155 89
imp 4156 89
imp 4122 4157
imp 4158 89
imp 4159 89
imp 248 4160
imp 4161 89
imp 4162 89
imp 232 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
= 934 4125
imp 4178 89
all 4179
imp 4180 89
+ 4130 255
= 127 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4181 4187
imp 4188 89
= 951 4140
imp 4190 89
all 4191
imp 4192 89
+ 4145 278
= 17 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4193 4199
imp 4200 89
imp 4201 89
imp 4189 4202
imp 4203 89
imp 4204 89
imp 4122 4205
imp 4206 89
imp 4207 89
imp 248 4208
imp 4209 89
imp 4210 89
imp 232 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 1464
imp 4177 4226
all 4227
all 4228
all 4229
all 4230
imp 1470 4231
all 4232
s 3431
+ 4234 1
= 4235 297
imp 4236 89
all 4237
imp 4238 89
+ 302 3431
= 262 4240
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
imp 4239 4245
imp 4246 89
s 3436
+ 4248 1
= 4249 316
imp 4250 89
all 4251
imp 4252 89
+ 321 3436
= 278 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 4253 4259
imp 4260 89
imp 4261 89
imp 4247 4262
imp 4263 89
imp 287 4264
imp 271 4265
imp 254 4266
all 4267
all 4268
all 4269
= 1410 219
imp 4271 89
all 4272
imp 4273 89
+ 224 290
= 127 4275
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 4274 4280
imp 4281 89
= 1423 235
imp 4283 89
all 4284
imp 4285 89
+ 240 262
= 17 4287
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
imp 4286 4292
imp 4293 89
imp 4294 89
imp 4282 4295
imp 4296 89
imp 4297 89
imp 4270 4298
imp 4299 89
imp 4300 89
imp 248 4301
imp 4302 89
imp 4303 89
imp 232 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4270 1148
imp 4319 89
imp 4320 89
imp 248 4321
imp 4322 89
imp 4323 89
imp 232 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 1464
imp 4318 4339
all 4340
all 4341
all 4342
all 4343
ind 1470
= 1 17
= 1423 219
imp 4347 89
all 4348
imp 4349 89
+ 224 262
= 127 4351
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
imp 4350 4356
imp 4357 89
imp 4358 1145
imp 4359 89
imp 4360 89
imp 1734 4361
imp 4362 89
imp 4363 89
imp 248 4364
imp 4365 89
imp 4366 89
imp 232 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
= 17 51
imp 4382 192
imp 4383 89
imp 4381 4384
imp 254 1516
all 4386
all 4387
all 4388
imp 4389 1148
imp 4390 89
imp 4391 89
imp 248 4392
imp 4393 89
imp 4394 89
imp 232 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 1171
all 4410
+ 1937 1080
s 4412
+ 4413 1
= 4414 297
imp 4415 89
all 4416
imp 4417 89
+ 302 4412
= 262 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 4418 4424
imp 4425 89
imp 4426 1970
imp 4427 89
imp 287 4428
imp 271 4429
imp 254 4430
all 4431
all 4432
all 4433
imp 4434 1148
imp 4435 89
imp 4436 89
imp 248 4437
imp 4438 89
imp 4439 89
imp 232 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 1171
all 4455
all 4456
spec 1175 278 1635
spec 4457 127 4458
spec 4411 5 4459
spec 4385 1 4460
mp 4338 4461 1635
mp 1169 1635 1635
intro 4463
intro 4464
mp 1170 4462 4465
intro 4466
dne 4467
refl 5
law 4469
subst 4346 5 51 4468 4470
= 112 51
= 17 0
imp 4473 89
imp 4472 4474
= 2663 219
imp 4476 89
all 4477
imp 4478 89
+ 224 288
= 127 4480
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
imp 4479 4485
imp 4486 89
imp 4487 1145
imp 4488 89
imp 4489 89
imp 1734 4490
imp 4491 89
imp 4492 89
imp 248 4493
imp 4494 89
imp 4495 89
imp 232 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
= 127 51
imp 4511 192
imp 4512 89
imp 4510 4513
spec 4411 112 4459
spec 4514 17 4515
mp 4318 4516 1635
mp 4472 1635 1635
intro 4518
intro 4519
mp 4475 4517 4520
intro 4521
dne 4522
subst 3574 51 5 4471 4523
mp 1460 1635 4524
= 112 1
= 1 5
mp 191 1635 1635
intro 4528
intro 4529
mp 1170 4462 4530
intro 4531
dne 4532
refl 1
law 4534
subst 4527 1 0 4533 4535
mp 4473 1635 1635
intro 4537
intro 4538
mp 4475 4517 4539
intro 4540
dne 4541
subst 4526 0 1 4536 4542
mp 1461 4525 4543
intro 4544
intro 4545
intro 4546
gen 4547
gen 4548
gen 4549
gen 4550
mp 4344 4345 4551
imp 2642 1974
all 4553
all 4554
all 4555
= 934 2649
imp 4557 89
all 4558
imp 4559 89
+ 2654 255
= 127 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4560 4566
imp 4567 89
= 951 2665
imp 4569 89
all 4570
imp 4571 89
+ 2670 278
= 17 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4572 4578
imp 4579 89
imp 4580 89
imp 4568 4581
imp 4582 89
imp 4583 89
imp 4556 4584
imp 4585 89
imp 4586 89
imp 248 4587
imp 4588 89
imp 4589 89
imp 232 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
* 5 290
* 262 1
+ 4605 4606
= 278 4607
* 1 290
+ 5 4609
= 127 4610
imp 4611 89
imp 4608 4612
imp 4613 89
imp 4614 89
imp 4604 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
= 2663 1664
imp 4623 89
all 4624
imp 4625 89
+ 1669 288
= 127 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4626 4632
imp 4633 89
imp 4634 1693
imp 4635 89
imp 4636 89
imp 1661 4637
imp 4638 89
imp 4639 89
imp 248 4640
imp 4641 89
imp 4642 89
imp 232 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
= 255 1916
imp 4658 1921
imp 4659 89
imp 4660 89
imp 1914 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4657 4669
= 934 1982
imp 4671 89
all 4672
imp 4673 89
+ 1987 255
= 127 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4674 4680
imp 4681 89
imp 4682 2011
imp 4683 89
imp 4684 89
imp 1978 4685
imp 4686 89
imp 4687 89
imp 248 4688
imp 4689 89
imp 4690 89
imp 232 4691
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
= 112 2138
imp 4706 2143
imp 4707 89
imp 4708 89
imp 2135 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4705 4717
all 4718
imp 995 1855
all 4720
all 4721
all 4722
imp 4723 1204
imp 4724 89
imp 4725 89
imp 248 4726
imp 4727 89
imp 4728 89
imp 232 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 1228 2262
all 4744
all 4745
all 4746
imp 4747 1307
imp 4748 89
imp 4749 89
imp 248 4750
imp 4751 89
imp 4752 89
imp 232 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 2330
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4743 4775
all 4776
all 4777
+ 2040 892
s 4779
+ 4780 1
= 4781 297
imp 4782 89
all 4783
imp 4784 89
+ 302 4779
= 262 4786
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
imp 4785 4791
imp 4792 89
imp 4793 2073
imp 4794 89
imp 287 4795
imp 271 4796
imp 995 4797
all 4798
all 4799
all 4800
imp 4801 1204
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
+ 2366 1232
s 4822
+ 4823 1
= 4824 297
imp 4825 89
all 4826
imp 4827 89
+ 302 4822
= 262 4829
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
imp 4828 4834
imp 4835 89
imp 4836 2399
imp 4837 89
imp 287 4838
imp 271 4839
imp 1228 4840
all 4841
all 4842
all 4843
imp 4844 1307
imp 4845 89
imp 4846 89
imp 248 4847
imp 4848 89
imp 4849 89
imp 232 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
+ 908 1329
= 112 4865
imp 4866 2434
imp 4867 89
imp 4868 89
imp 4864 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4821 4877
all 4878
all 4879
all 4880
spec 1351 255 1635
spec 4881 278 4882
spec 4778 127 4883
spec 4719 112 4884
spec 4670 17 4885
mp 4177 4886 1635
= 127 17
imp 1460 89
imp 4888 4889
imp 4890 89
= 278 112
imp 4888 89
imp 4892 4893
imp 4894 89
= 278 2138
= 127 2141
imp 4897 89
imp 4896 4898
imp 4899 89
imp 4900 89
imp 2135 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
= 1410 1982
imp 4909 89
all 4910
imp 4911 89
+ 1987 290
= 127 4913
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 4912 4918
imp 4919 89
= 1423 1997
imp 4921 89
all 4922
imp 4923 89
+ 2002 262
= 17 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 4924 4930
imp 4931 89
imp 4932 89
imp 4920 4933
imp 4934 89
imp 4935 89
imp 1978 4936
imp 4937 89
imp 4938 89
imp 248 4939
imp 4940 89
imp 4941 89
imp 232 4942
imp 4943 89
imp 4944 89
all 4945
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
= 2663 2167
imp 4957 89
all 4958
imp 4959 89
+ 2172 288
= 127 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4960 4966
imp 4967 89
imp 4968 2196
imp 4969 89
imp 4970 89
imp 2164 4971
imp 4972 89
imp 4973 89
imp 248 4974
imp 4975 89
imp 4976 89
imp 232 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
= 255 2322
imp 4992 2327
imp 4993 89
imp 4994 89
imp 2320 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 4991 5003
= 250 3083
imp 5005 89
all 5006
imp 5007 89
imp 5008 2077
all 5009
all 5010
all 5011
s 1653
* 5013 112
s 5014
= 934 5015
imp 5016 89
all 5017
imp 5018 89
* 1 5015
+ 5020 255
= 127 5021
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 5019 5026
imp 5027 89
* 5013 5
s 5029
= 951 5030
imp 5031 89
all 5032
imp 5033 89
* 1 5030
+ 5035 278
= 17 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 5034 5041
imp 5042 89
imp 5043 89
imp 5028 5044
imp 5045 89
imp 5046 89
imp 5012 5047
imp 5048 89
imp 5049 89
imp 248 5050
imp 5051 89
imp 5052 89
imp 232 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 2987 2437
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5067 5075
all 5076
imp 995 2262
all 5078
all 5079
all 5080
imp 5081 1204
imp 5082 89
imp 5083 89
imp 248 5084
imp 5085 89
imp 5086 89
imp 232 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 1228 3022
all 5102
all 5103
all 5104
imp 5105 1307
imp 5106 89
imp 5107 89
imp 248 5108
imp 5109 89
imp 5110 89
imp 232 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
* 889 1
+ 2554 5126
= 112 5127
imp 5128 2560
imp 5129 89
imp 5130 89
imp 5125 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5101 5139
all 5140
all 5141
+ 2366 892
s 5143
+ 5144 1
= 5145 297
imp 5146 89
all 5147
imp 5148 89
+ 302 5143
= 262 5150
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 5149 5155
imp 5156 89
imp 5157 2399
imp 5158 89
imp 287 5159
imp 271 5160
imp 995 5161
all 5162
all 5163
all 5164
imp 5165 1204
imp 5166 89
imp 5167 89
imp 248 5168
imp 5169 89
imp 5170 89
imp 232 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
+ 3149 1232
s 5186
+ 5187 1
= 5188 297
imp 5189 89
all 5190
imp 5191 89
+ 302 5186
= 262 5193
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 5192 5198
imp 5199 89
imp 5200 3182
imp 5201 89
imp 287 5202
imp 271 5203
imp 1228 5204
all 5205
all 5206
all 5207
imp 5208 1307
imp 5209 89
imp 5210 89
imp 248 5211
imp 5212 89
imp 5213 89
imp 232 5214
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
imp 5225 89
all 5226
imp 5227 89
+ 1248 1329
= 112 5229
* 1 1229
+ 5 5231
= 17 5232
imp 5233 89
imp 5230 5234
imp 5235 89
imp 5236 89
imp 5228 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5185 5245
all 5246
all 5247
all 5248
spec 1351 290 1635
spec 5249 262 5250
spec 5142 255 5251
spec 5077 112 5252
spec 5004 17 5253
mp 4956 5254 1635
= 255 127
imp 4892 89
imp 5256 5257
imp 5258 89
= 262 278
imp 5256 89
imp 5260 5261
imp 5262 89
= 290 1
* 112 884
* 288 17
+ 5265 5266
* 127 891
* 884 112
+ 5268 5269
= 5270 1
subst 3572 278 2138 1635 4025
+ 2324 5269
= 5273 1081
= 1410 2083
imp 5275 89
all 5276
imp 5277 89
+ 2088 290
= 127 5279
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
imp 5278 5284
imp 5285 89
= 1423 2098
imp 5287 89
all 5288
imp 5289 89
+ 2103 262
= 17 5291
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 5290 5296
imp 5297 89
imp 5298 89
imp 5286 5299
imp 5300 89
imp 5301 89
imp 2081 5302
imp 5303 89
imp 5304 89
imp 248 5305
imp 5306 89
imp 5307 89
imp 232 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
= 2663 2268
imp 5323 89
all 5324
imp 5325 89
+ 2273 288
= 127 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5326 5332
imp 5333 89
= 1410 2283
imp 5335 89
all 5336
imp 5337 89
+ 2288 290
= 17 5339
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
imp 5338 5344
imp 5345 89
imp 5346 89
imp 5334 5347
imp 5348 89
imp 5349 89
imp 2266 5350
imp 5351 89
imp 5352 89
imp 248 5353
imp 5354 89
imp 5355 89
imp 232 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
= 1423 2268
imp 5371 89
all 5372
imp 5373 89
+ 2273 262
= 127 5375
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
imp 5374 5380
imp 5381 89
imp 5382 2297
imp 5383 89
imp 5384 89
imp 2266 5385
imp 5386 89
imp 5387 89
imp 248 5388
imp 5389 89
imp 5390 89
imp 232 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 4526 89
imp 4888 5406
imp 5407 89
imp 5405 5408
imp 5370 5409
= 2647 2935
imp 5411 89
all 5412
imp 5413 89
+ 2940 884
= 127 5415
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
imp 5414 5420
imp 5421 89
= 2663 2950
imp 5423 89
all 5424
imp 5425 89
+ 2955 288
= 17 5427
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
imp 5426 5432
imp 5433 89
imp 5434 89
imp 5422 5435
imp 5436 89
imp 5437 89
imp 2933 5438
imp 5439 89
imp 5440 89
imp 248 5441
imp 5442 89
imp 5443 89
imp 232 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 3576 89
imp 2987 5459
imp 5458 5460
all 5461
= 2715 3085
imp 5463 89
all 5464
imp 5465 89
+ 3090 891
= 127 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 5466 5472
imp 5473 89
imp 5474 3802
imp 5475 89
imp 5476 89
imp 3082 5477
imp 5478 89
imp 5479 89
imp 248 5480
imp 5481 89
imp 5482 89
imp 232 5483
imp 5484 89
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
all 5495
imp 5496 89
= 255 5
imp 5498 1462
imp 5499 89
imp 3137 5500
imp 5497 5501
all 5502
all 5503
= 1410 3221
imp 5505 89
all 5506
imp 5507 89
+ 3226 290
= 127 5509
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 5508 5514
imp 5515 89
= 1423 3236
imp 5517 89
all 5518
imp 5519 89
+ 3241 262
= 17 5521
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
imp 5520 5526
imp 5527 89
imp 5528 89
imp 5516 5529
imp 5530 89
imp 5531 89
imp 3218 5532
imp 5533 89
imp 5534 89
imp 248 5535
imp 5536 89
imp 5537 89
imp 232 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 3273 1464
imp 5552 5553
all 5554
all 5555
all 5556
spec 5557 112 1635
spec 5504 17 5558
spec 5462 5 5559
spec 5410 1 5560
mp 5322 5561 1635
mp 2135 5562 1635
mp 1460 1635 1635
intro 5564
intro 5565
mp 1463 5563 5566
intro 5567
dne 5568
subst 2598 112 5 5569 2600
+ 1079 2321
= 5571 1081
mp 1461 1635 1635
intro 5573
intro 5574
mp 1463 5563 5575
intro 5576
dne 5577
subst 3529 17 1 5578 3531
refl 2138
law 5580
subst 5572 1 17 5579 5581
subst 5274 5 112 5570 5582
subst 5271 2138 278 5272 5583
subst 5264 5267 278 5584 1635
mp 5260 1635 5585
+ 112 2602
+ 127 3367
= 5588 1
subst 4034 127 2141 1635 4042
+ 1 3367
= 5591 1097
+ 17 2324
= 5593 1097
refl 2141
law 5595
subst 5594 1 17 5579 5596
subst 5592 5 112 5570 5597
subst 5589 2141 127 5590 5598
subst 3296 5587 127 5599 1635
mp 5256 5586 5600
intro 5601
intro 5602
mp 4897 1635 1635
intro 5604
intro 5605
mp 4899 1635 5606
intro 5607
dne 5608
mp 4897 5603 5609
intro 5610
mp 4896 1635 1635
intro 5612
intro 5613
mp 4899 1635 5614
intro 5615
dne 5616
mp 4896 5611 5617
intro 5618
mp 4900 1635 1635
intro 5620
intro 5621
mp 4902 1635 5622
intro 5623
dne 5624
mp 4900 5619 5625
intro 5626
mp 2135 1635 1635
intro 5628
intro 5629
mp 4902 1635 5630
intro 5631
dne 5632
mp 2135 5627 5633
intro 5634
mp 4903 5635 1635
mp 5263 1635 5636
intro 5637
gen 5638
mp 4905 1635 5639
intro 5640
dne 5641
mp 5259 1635 5642
intro 5643
gen 5644
mp 4908 5255 5645
intro 5646
dne 5647
intro 5648
mp 4611 1635 1635
intro 5650
intro 5651
mp 4613 1635 5652
intro 5653
dne 5654
mp 4611 5649 5655
intro 5656
mp 4608 1635 1635
intro 5658
intro 5659
mp 4613 1635 5660
intro 5661
dne 5662
mp 4608 5657 5663
intro 5664
mp 4614 1635 1635
intro 5666
intro 5667
mp 4616 1635 5668
intro 5669
dne 5670
mp 4614 5665 5671
intro 5672
mp 4604 1635 1635
intro 5674
intro 5675
mp 4616 1635 5676
intro 5677
dne 5678
mp 4604 5673 5679
intro 5680
mp 4617 5681 1635
mp 4895 1635 5682
intro 5683
gen 5684
mp 4619 1635 5685
intro 5686
dne 5687
mp 4891 1635 5688
intro 5689
gen 5690
mp 4622 4887 5691
intro 5692
dne 5693
intro 5694
intro 5695
gen 5696
gen 5697
gen 5698
gen 5699
intro 5700
gen 5701
mp 4233 4552 5702
gen 5703
gen 5704
mp 1473 4114 5705
intro 5706
imp 1224 1610
all 5708
all 5709
imp 1404 5710
all 5711
imp 1168 97
all 5713
all 5714
ind 1404
spec 97 1 1635
intro 5717
gen 5718
gen 5719
mp 5715 5716 5720
= 250 1979
imp 5722 89
all 5723
imp 5724 89
imp 5725 4266
all 5726
all 5727
all 5728
s 1409
* 5730 112
s 5731
= 1423 5732
imp 5733 89
all 5734
imp 5735 89
* 1 5732
+ 5737 262
= 127 5738
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
imp 5736 5743
imp 5744 89
* 5730 5
s 5746
= 951 5747
imp 5748 89
all 5749
imp 5750 89
* 1 5747
+ 5752 278
= 17 5753
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 5751 5758
imp 5759 89
imp 5760 89
imp 5745 5761
imp 5762 89
imp 5763 89
imp 5729 5764
imp 5765 89
imp 5766 89
imp 248 5767
imp 5768 89
imp 5769 89
imp 232 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
* 5 262
* 255 1
+ 5785 5786
= 127 5787
* 1 262
+ 5 5789
= 17 5790
imp 5791 89
imp 5788 5792
imp 5793 89
imp 5794 89
imp 1602 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5784 5803
= 112 4607
= 17 4610
imp 5806 89
imp 5805 5807
imp 5808 89
imp 5809 89
imp 4604 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 4225 5818
all 5819
imp 995 1516
all 5821
all 5822
all 5823
imp 5824 1204
imp 5825 89
imp 5826 89
imp 248 5827
imp 5828 89
imp 5829 89
imp 232 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 1228 1855
all 5845
all 5846
all 5847
imp 5848 1307
imp 5849 89
imp 5850 89
imp 248 5851
imp 5852 89
imp 5853 89
imp 232 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 1924
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5844 5876
all 5877
all 5878
+ 1937 892
s 5880
+ 5881 1
= 5882 297
imp 5883 89
all 5884
imp 5885 89
+ 302 5880
= 262 5887
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
imp 5886 5892
imp 5893 89
imp 5894 1970
imp 5895 89
imp 287 5896
imp 271 5897
imp 995 5898
all 5899
all 5900
all 5901
imp 5902 1204
imp 5903 89
imp 5904 89
imp 248 5905
imp 5906 89
imp 5907 89
imp 232 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
+ 2040 1232
s 5923
+ 5924 1
= 5925 297
imp 5926 89
all 5927
imp 5928 89
+ 302 5923
= 262 5930
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
imp 5929 5935
imp 5936 89
imp 5937 2073
imp 5938 89
imp 287 5939
imp 271 5940
imp 1228 5941
all 5942
all 5943
all 5944
imp 5945 1307
imp 5946 89
imp 5947 89
imp 248 5948
imp 5949 89
imp 5950 89
imp 232 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
+ 2136 1329
= 112 5966
imp 5967 2143
imp 5968 89
imp 5969 89
imp 5965 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 5922 5978
all 5979
all 5980
all 5981
spec 1351 127 1635
spec 5982 112 5983
spec 5879 17 5984
spec 5820 5 5985
spec 5804 1 5986
mp 1224 5987 1635
subst 3529 17 1333 1635 3531
+ 17 5785
= 7 5990
imp 5991 89
all 5992
imp 5993 89
= 951 6
imp 5995 89
all 5996
imp 5997 89
= 934 168
imp 5999 89
all 6000
imp 6001 89
imp 186 1780
imp 6002 6003
spec 1793 193 1794
spec 6004 1333 6005
+ 278 1
= 6007 5
imp 6008 89
all 6009
imp 6010 89
+ 255 1
= 6012 5
imp 6013 89
all 6014
imp 6015 89
= 934 6
imp 6017 89
all 6018
imp 6019 89
imp 6016 6020
spec 175 127 1635
spec 6021 1 6022
= 1423 1550
imp 6024 89
all 6025
imp 6026 89
+ 1555 262
= 127 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 6027 6033
imp 6034 89
imp 6035 1579
imp 6036 89
imp 6037 89
imp 1548 6038
imp 6039 89
imp 6040 89
imp 248 6041
imp 6042 89
imp 6043 89
imp 232 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 6058 6016
= 3286 5
imp 6060 89
all 6061
imp 6062 89
imp 4604 6063
all 6064
spec 6065 5 1635
spec 6059 1 6066
mp 1327 6067 1635
mp 6011 6023 6068
mp 5998 6006 6069
* 17 262
* 255 5
+ 6071 6072
= 169 6073
imp 6074 89
all 6075
imp 6076 89
imp 5994 89
imp 6077 6078
= 217 262
imp 6080 89
all 6081
imp 6082 89
= 217 290
imp 6084 89
all 6085
imp 6086 89
* 112 290
* 262 5
+ 6088 6089
= 250 6090
imp 6091 89
all 6092
imp 6093 89
+ 112 4605
= 7 6095
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 6094 6100
imp 6101 89
imp 6058 6102
imp 6087 6103
= 217 288
imp 6105 89
all 6106
imp 6107 89
= 169 292
imp 6109 89
all 6110
imp 6111 89
= 7 312
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
imp 6112 6117
imp 6118 89
imp 4604 6119
imp 6108 6120
all 6121
imp 888 1855
all 6123
all 6124
all 6125
imp 6126 970
imp 6127 89
imp 6128 89
imp 248 6129
imp 6130 89
imp 6131 89
imp 232 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 3358 89
imp 6146 6147
imp 3362 6148
all 6149
all 6150
imp 888 4797
all 6152
all 6153
all 6154
imp 6155 970
imp 6156 89
imp 6157 89
imp 248 6158
imp 6159 89
imp 6160 89
imp 232 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
+ 1079 1369
= 169 6176
imp 6177 89
all 6178
imp 6179 89
= 7 1097
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6180 6185
imp 6186 89
imp 6175 6187
imp 3366 6188
all 6189
all 6190
all 6191
spec 1389 255 1635
spec 6192 278 6193
spec 6151 127 6194
spec 6122 5 6195
spec 6104 1 6196
mp 6083 6197 1635
mp 1327 6198 1635
mp 5994 1635 1635
intro 6200
intro 6201
mp 6079 6199 6202
intro 6203
dne 6204
mp 5994 6070 6205
subst 1780 1333 17 5989 6206
intro 6207
mp 1334 1635 1635
intro 6209
intro 6210
mp 1336 1635 6211
intro 6212
dne 6213
mp 1334 6208 6214
intro 6215
mp 1331 1635 1635
intro 6217
intro 6218
mp 1336 1635 6219
intro 6220
dne 6221
mp 1331 6216 6222
intro 6223
mp 1337 1635 1635
intro 6225
intro 6226
mp 1339 1635 6227
intro 6228
dne 6229
mp 1337 6224 6230
intro 6231
mp 1327 1635 1635
intro 6233
intro 6234
mp 1339 1635 6235
intro 6236
dne 6237
mp 1327 6232 6238
intro 6239
mp 1340 6240 1635
mp 2585 1635 6241
intro 6242
gen 6243
mp 1342 1635 6244
intro 6245
dne 6246
mp 1606 1635 6247
intro 6248
gen 6249
mp 1345 5988 6250
intro 6251
dne 6252
intro 6253
gen 6254
gen 6255
intro 6256
gen 6257
mp 5712 5721 6258
intro 6259
gen 6260
gen 6261
mp 1408 5707 6262
intro 6263
+ 295 1
= 6265 17
imp 6266 89
all 6267
imp 6268 89
imp 1224 6269
all 6270
all 6271
imp 1397 6272
all 6273
imp 1168 373
all 6275
all 6276
ind 1397
imp 254 928
all 6279
all 6280
all 6281
imp 6282 4361
imp 6283 89
imp 6284 89
imp 248 6285
imp 6286 89
imp 6287 89
imp 232 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 636
imp 4338 373
all 6304
imp 888 1268
all 6306
all 6307
all 6308
imp 6309 970
imp 6310 89
imp 6311 89
imp 248 6312
imp 6313 89
imp 6314 89
imp 232 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 373
all 6330
all 6331
= 217 127
imp 6333 89
all 6334
imp 6335 89
+ 1479 892
s 6337
+ 6338 1
= 6339 297
imp 6340 89
all 6341
imp 6342 89
+ 302 6337
= 262 6344
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 6343 6349
imp 6350 89
imp 6351 1512
imp 6352 89
imp 287 6353
imp 271 6354
imp 888 6355
all 6356
all 6357
all 6358
imp 6359 970
imp 6360 89
imp 6361 89
imp 248 6362
imp 6363 89
imp 6364 89
imp 232 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 6379 373
all 6380
all 6381
all 6382
imp 1367 6383
spec 1362 112 1635
spec 6384 17 6385
mp 6336 6386 1635
spec 6332 0 6387
spec 6305 5 6388
spec 6303 1 6389
mp 1168 6390 1635
intro 6391
gen 6392
gen 6393
mp 6277 6278 6394
s 702
+ 6396 1
= 6397 112
imp 6398 89
all 6399
imp 6400 89
s 704
+ 6402 1
= 6403 127
imp 6404 89
all 6405
imp 6406 89
s 933
+ 6408 1
= 6409 5
imp 6410 89
all 6411
imp 6412 89
subst 2598 112 1330 1635 2600
= 6403 168
imp 6415 89
all 6416
imp 6417 89
= 6409 249
imp 6419 89
all 6420
imp 6421 89
imp 1610 6413
imp 6422 6423
+ 1005 1
= 6425 17
imp 6426 89
all 6427
imp 6428 89
= 6425 5
imp 6430 89
all 6431
imp 6432 89
imp 108 6433
imp 6429 6434
all 6435
spec 125 6396 1635
spec 6436 6 6437
spec 6424 1330 6438
= 951 17
imp 6440 89
all 6441
imp 6442 89
= 6409 6
imp 6444 89
all 6445
imp 6446 89
imp 1780 6447
spec 175 702 1635
spec 6448 5 6449
= 934 112
imp 6451 89
all 6452
imp 6453 89
imp 6058 6454
imp 4604 1786
all 6456
spec 6457 5 1635
spec 6455 1 6458
mp 1327 6459 1635
mp 6443 6450 6460
mp 6418 6439 6461
mp 6077 1635 1635
intro 6463
intro 6464
mp 6079 6199 6465
intro 6466
dne 6467
mp 6077 6462 6468
subst 6413 1330 112 6414 6469
intro 6470
mp 1334 6471 6214
intro 6472
mp 1331 6473 6222
intro 6474
mp 1337 6475 6230
intro 6476
mp 1327 6477 6238
intro 6478
mp 1340 6479 1635
mp 6407 1635 6480
intro 6481
gen 6482
mp 1342 1635 6483
intro 6484
dne 6485
mp 6401 1635 6486
intro 6487
gen 6488
mp 1345 5988 6489
intro 6490
dne 6491
intro 6492
gen 6493
gen 6494
intro 6495
gen 6496
mp 6274 6395 6497
intro 6498
gen 6499
gen 6500
mp 1401 6264 6501
intro 6502
+ 17 17
+ 6504 1
= 6505 1370
imp 6506 89
all 6507
imp 6508 89
= 169 6504
imp 6510 89
all 6511
imp 6512 89
+ 112 112
= 250 6514
imp 6515 89
all 6516
imp 6517 89
+ 6514 1
= 6519 5
imp 6520 89
all 6521
imp 6522 89
imp 6523 1610
imp 6518 6524
* 5 127
+ 6526 386
= 703 5
imp 6528 89
all 6529
imp 6530 89
imp 108 6531
imp 1606 6532
all 6533
+ 5 5
spec 125 6 1635
spec 6534 6535 6536
spec 6525 6527 6537
+ 17 51
+ 6539 1
= 6540 6504
imp 6541 89
all 6542
imp 6543 89
= 169 6539
imp 6545 89
all 6546
imp 6547 89
+ 112 51
= 250 6549
imp 6550 89
all 6551
imp 6552 89
+ 6549 1
= 6554 5
imp 6555 89
all 6556
imp 6557 89
imp 6558 1610
imp 6553 6559
+ 5 51
spec 6534 6561 6536
spec 6560 6535 6562
= 6 6561
= 168 1
imp 6565 1610
spec 110 6 1635
spec 6566 6561 6567
+ 51 5
= 1 6539
= 25 42
spec 15 5 1635
spec 6571 51 6572
refl 6561
law 6574
subst 6570 6561 6569 6573 6575
= 6539 1
+ 5 0
s 6578
+ 17 0
s 6580
= 6581 193
add0 5
law 6583
refl 6579
law 6585
subst 6582 6578 5 6584 6586
addS 5 0
law 6588
subst 6577 6579 6 6587 6589
subst 6570 6561 6 6590 6575
subst 6565 6561 6569 6573 6591
subst 6565 6569 6561 6576 6592
mp 6564 6568 6593
mp 6548 6563 6594
= 6505 6504
imp 6596 89
all 6597
imp 6598 89
= 6554 6514
imp 6600 89
all 6601
imp 6602 89
imp 6523 6558
imp 6603 6604
+ 127 51
+ 6606 1
= 6607 17
imp 6608 89
all 6609
imp 6610 89
= 6607 5
imp 6612 89
all 6613
imp 6614 89
imp 108 6615
imp 6611 6616
all 6617
spec 125 6561 1635
spec 6618 6535 6619
spec 6605 6535 6620
= 25 17
imp 6622 89
all 6623
imp 6624 89
= 113 112
imp 6626 89
all 6627
imp 6628 89
= 6554 135
imp 6630 89
all 6631
imp 6632 89
imp 377 6633
imp 6629 6634
= 128 127
imp 6636 89
all 6637
imp 6638 89
+ 127 5
= 134 6640
imp 6641 89
all 6642
imp 6643 89
imp 108 6644
imp 6639 6645
all 6646
= 6007 112
imp 6648 89
all 6649
imp 6650 89
+ 278 17
+ 6652 1
= 6653 135
imp 6654 89
all 6655
imp 6656 89
imp 108 6657
imp 6651 6658
all 6659
all 6660
spec 144 5 1635
spec 6661 5 6662
spec 6647 51 6663
spec 6635 5 6664
spec 92 5 1635
mp 6625 6665 6666
= 250 891
imp 6668 89
all 6669
imp 6670 89
imp 6671 4266
all 6672
all 6673
all 6674
* 1409 112
s 6676
= 1423 6677
imp 6678 89
all 6679
imp 6680 89
* 1 6677
+ 6682 262
= 127 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 6681 6688
imp 6689 89
* 1409 5
s 6691
= 951 6692
imp 6693 89
all 6694
imp 6695 89
* 1 6692
+ 6697 278
= 17 6698
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
imp 6696 6703
imp 6704 89
imp 6705 89
imp 6690 6706
imp 6707 89
imp 6708 89
imp 6675 6709
imp 6710 89
imp 6711 89
imp 248 6712
imp 6713 89
imp 6714 89
imp 232 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6729 636
imp 1327 373
all 6731
imp 888 1516
all 6733
all 6734
all 6735
imp 6736 970
imp 6737 89
imp 6738 89
imp 248 6739
imp 6740 89
imp 6741 89
imp 232 6742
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
imp 6756 373
all 6757
all 6758
= 217 255
imp 6760 89
all 6761
imp 6762 89
imp 888 5898
all 6764
all 6765
all 6766
imp 6767 970
imp 6768 89
imp 6769 89
imp 248 6770
imp 6771 89
imp 6772 89
imp 232 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
imp 6787 373
all 6788
all 6789
all 6790
imp 6763 6791
spec 1362 127 1635
spec 6792 112 6793
mp 1367 6794 1635
spec 6759 17 6795
spec 6732 5 6796
spec 6730 1 6797
mp 990 6798 1635
mp 373 6667 6799
mp 6544 6621 6800
= 6535 6535
= 6504 1
imp 6803 6523
spec 110 6535 1635
spec 6804 6535 6805
refl 6535
law 6807
mp 6802 6806 6808
mp 6599 6801 6809
mp 6544 6595 6810
mp 6513 6538 6811
+ 1368 1
= 6813 1370
imp 6814 89
all 6815
imp 6816 89
= 6505 1368
imp 6818 89
all 6819
imp 6820 89
* 112 255
= 6519 6822
imp 6823 89
all 6824
imp 6825 89
+ 6822 1
= 6827 5
imp 6828 89
all 6829
imp 6830 89
imp 6831 6523
imp 6826 6832
+ 127 127
+ 6834 1
= 6835 17
imp 6836 89
all 6837
imp 6838 89
= 6835 5
imp 6840 89
all 6841
imp 6842 89
imp 108 6843
imp 6839 6844
all 6845
spec 125 6535 1635
spec 6846 6526 6847
spec 6833 6527 6848
* 17 216
+ 6850 1
= 6851 1368
imp 6852 89
all 6853
imp 6854 89
= 6505 6850
imp 6856 89
all 6857
imp 6858 89
* 112 216
= 6519 6860
imp 6861 89
all 6862
imp 6863 89
+ 6860 1
= 6865 5
imp 6866 89
all 6867
imp 6868 89
imp 6869 6523
imp 6864 6870
* 5 216
spec 6846 6872 6847
spec 6871 6526 6873
= 6535 6872
spec 6804 6872 6805
= 1 6850
= 6850 1
+ 51 51
* 5 6879
* 17 6879
= 6881 1
* 5 51
+ 6883 6883
* 17 51
+ 6885 6885
= 6886 1
+ 5 6883
+ 17 6885
= 6889 25
spec 53 5 1635
refl 6888
law 6892
subst 6890 6883 5 6891 6893
+ 1 6885
= 6886 6895
refl 6884
law 6897
subst 6896 6883 5 6891 6898
subst 6887 6888 6535 6894 6899
* 17 233
+ 6885 70
= 6901 6902
* 112 8
+ 148 386
= 6904 6905
all 6906
spec 74 5 1635
spec 6907 51 6908
spec 6903 51 6909
subst 6882 6884 6535 6900 6910
= 6850 70
= 1 6879
= 6879 1
+ 51 0
s 6915
= 6916 193
add0 51
law 6918
refl 6916
law 6920
subst 6917 6915 51 6919 6921
addS 51 0
law 6923
subst 6914 6916 216 6922 6924
refl 6879
law 6926
subst 6913 6879 216 6925 6927
refl 6872
law 6929
subst 6912 216 6879 6928 6930
subst 6878 6880 6535 6911 6931
subst 6877 6872 6535 6932 6930
mp 6875 6876 6933
mp 6859 6874 6934
= 6813 1368
imp 6936 89
all 6937
imp 6938 89
= 6865 6822
imp 6940 89
all 6941
imp 6942 89
imp 6831 6869
imp 6943 6944
* 127 216
+ 6946 1
= 6947 17
imp 6948 89
all 6949
imp 6950 89
= 6947 5
imp 6952 89
all 6953
imp 6954 89
imp 108 6955
imp 6951 6956
all 6957
spec 125 6872 1635
spec 6958 6526 6959
spec 6945 6526 6960
= 217 5
imp 6962 89
all 6963
imp 6964 89
= 6865 148
imp 6966 89
all 6967
imp 6968 89
imp 6965 6969
imp 6629 6970
= 147 1369
imp 6972 89
all 6973
imp 6974 89
imp 108 6975
imp 6639 6976
all 6977
* 278 17
+ 6979 1
= 6980 148
imp 6981 89
all 6982
imp 6983 89
imp 108 6984
imp 6651 6985
all 6986
all 6987
spec 157 5 1635
spec 6988 5 6989
spec 6978 216 6990
spec 6971 127 6991
mp 6625 6992 6666
mp 1367 6993 1635
mp 6855 6961 6994
= 6526 6526
= 1368 1
imp 6997 6831
spec 110 6526 1635
spec 6998 6526 6999
refl 6526
law 7001
mp 6996 7000 7002
mp 6939 6995 7003
mp 6855 6935 7004
mp 6821 6849 7005
+ 1368 0
+ 7007 1
= 7008 1370
imp 7009 89
all 7010
imp 7011 89
= 6813 7007
imp 7013 89
all 7014
imp 7015 89
+ 6822 0
= 6827 7017
imp 7018 89
all 7019
imp 7020 89
+ 7017 1
= 7022 5
imp 7023 89
all 7024
imp 7025 89
imp 7026 6831
imp 7021 7027
* 127 262
+ 7029 1
= 7030 17
imp 7031 89
all 7032
imp 7033 89
= 7030 5
imp 7035 89
all 7036
imp 7037 89
imp 108 7038
imp 7034 7039
all 7040
+ 6526 0
spec 125 6526 1635
spec 7041 7042 7043
spec 7028 6527 7044
= 6526 7042
spec 6998 7042 6999
= 1 7007
add0 6526
law 7049
refl 7042
law 7051
subst 7048 7042 6526 7050 7052
mp 7046 7047 7053
mp 7016 7045 7054
+ 1370 1
= 7056 1370
imp 7057 89
all 7058
imp 7059 89
+ 6822 6979
= 7022 7061
imp 7062 89
all 7063
imp 7064 89
+ 7061 1
= 7066 5
imp 7067 89
all 7068
imp 7069 89
imp 7070 7026
imp 7065 7071
+ 7029 0
+ 7073 1
= 7074 17
imp 7075 89
all 7076
imp 7077 89
= 7074 5
imp 7079 89
all 7080
imp 7081 89
imp 108 7082
imp 7078 7083
all 7084
spec 125 7042 1635
spec 7085 6527 7086
spec 7072 6527 7087
= 2 1369
imp 7089 89
all 7090
imp 7091 89
= 6827 6822
imp 7093 89
all 7094
imp 7095 89
+ 6822 5
= 7022 7097
imp 7098 89
all 7099
imp 7100 89
imp 97 7101
imp 7096 7102
= 7030 7029
imp 7104 89
all 7105
imp 7106 89
+ 7029 17
+ 7108 1
+ 7029 5
= 7109 7110
imp 7111 89
all 7112
imp 7113 89
imp 108 7114
imp 7107 7115
all 7116
* 278 290
+ 7118 1
= 7119 112
imp 7120 89
all 7121
imp 7122 89
+ 7118 17
+ 7124 1
= 7125 135
imp 7126 89
all 7127
imp 7128 89
imp 108 7129
imp 7123 7130
all 7131
all 7132
spec 144 6526 1635
spec 7133 6526 7134
spec 7117 0 7135
spec 7103 386 7136
spec 92 6526 1635
mp 6939 7137 7138
spec 97 386 1635
mp 7092 7139 7140
mp 7012 7088 7141
= 6527 6527
= 1370 1
imp 7144 7070
spec 110 6527 1635
spec 7145 6527 7146
refl 6527
law 7148
mp 7143 7147 7149
mp 7060 7142 7150
mp 7012 7055 7151
mp 6817 7006 7152
mp 6509 6812 7153
mp 1374 1635 7154
+ 6569 1
= 7156 1376
imp 7157 89
all 7158
imp 7159 89
= 7 6569
imp 7161 89
all 7162
imp 7163 89
+ 51 17
= 169 7165
imp 7166 89
all 7167
imp 7168 89
+ 7165 1
= 7170 5
imp 7171 89
all 7172
imp 7173 89
imp 7174 186
imp 7169 7175
* 1 127
+ 5 7177
imp 108 1610
imp 1394 7179
all 7180
spec 125 193 1635
spec 7181 233 7182
spec 7176 7178 7183
= 193 233
= 6 1
imp 7186 186
spec 110 193 1635
spec 7187 233 7188
+ 1 51
spec 15 1 1635
spec 14 51 7191
= 1 6561
= 6561 1
+ 1 0
s 7195
= 6579 193
add0 1
law 7198
refl 7196
law 7200
subst 7197 7195 1 7199 7201
addS 1 0
law 7203
subst 7194 7196 193 7202 7204
refl 7190
law 7206
subst 7193 7190 193 7205 7207
subst 7186 7190 233 7192 7208
mp 7185 7189 7209
mp 7164 7184 7210
+ 1376 1
= 7212 1376
imp 7213 89
all 7214
imp 7215 89
* 17 255
+ 112 7217
= 7170 7218
imp 7219 89
all 7220
imp 7221 89
+ 7218 1
= 7223 5
imp 7224 89
all 7225
imp 7226 89
imp 7227 7174
imp 7222 7228
+ 51 112
+ 7230 1
= 7231 17
imp 7232 89
all 7233
imp 7234 89
= 7231 5
imp 7236 89
all 7237
imp 7238 89
imp 108 7239
imp 7235 7240
all 7241
spec 125 233 1635
spec 7242 7178 7243
spec 7229 7178 7244
= 8 1375
imp 7246 89
all 7247
imp 7248 89
= 7170 135
imp 7250 89
all 7251
imp 7252 89
imp 108 7253
imp 636 7254
= 7170 6640
imp 7256 89
all 7257
imp 7258 89
imp 108 7259
imp 506 7260
all 7261
all 7255
all 7263
spec 144 51 1635
spec 7264 5 7265
spec 7262 1 7266
spec 7255 7177 7267
mp 373 7268 6799
+ 6883 1
= 7270 1375
imp 7271 89
all 7272
imp 7273 89
= 8 6883
imp 7275 89
all 7276
imp 7277 89
= 25 6885
imp 7279 89
all 7280
imp 7281 89
+ 6885 1
= 7283 5
imp 7284 89
all 7285
imp 7286 89
imp 7287 108
imp 7282 7288
spec 124 52 3550
spec 7289 7177 7290
= 1 52
spec 110 1 1635
spec 109 52 7293
= 1 6883
spec 53 1 1635
refl 52
law 7297
subst 7295 52 1 7296 7298
mp 7292 7294 7299
mp 7278 7291 7300
+ 1375 1
= 7302 1375
imp 7303 89
all 7304
imp 7305 89
= 7283 7217
imp 7307 89
all 7308
imp 7309 89
+ 7217 1
= 7311 5
imp 7312 89
all 7313
imp 7314 89
imp 7315 7287
imp 7310 7316
* 112 51
+ 7318 1
= 7319 17
imp 7320 89
all 7321
imp 7322 89
= 7319 5
imp 7324 89
all 7325
imp 7326 89
imp 108 7327
imp 7323 7328
all 7329
spec 125 52 1635
spec 7330 7177 7331
spec 7317 7177 7332
= 233 278
imp 7334 89
all 7335
imp 7336 89
= 7283 69
imp 7338 89
all 7339
imp 7340 89
imp 377 7341
imp 6625 7342
+ 495 1
= 7344 148
imp 7345 89
all 7346
imp 7347 89
imp 108 7348
imp 6629 7349
all 7350
spec 157 1 1635
spec 156 1 7352
spec 7351 51 7353
spec 7343 127 7354
spec 92 1 1635
mp 92 7355 7356
= 233 216
imp 7358 89
all 7359
imp 7360 89
imp 6965 377
imp 7361 7362
imp 108 377
imp 373 7364
all 7365
spec 125 51 1635
spec 7366 216 7367
spec 7363 127 7368
spec 102 51 1635
mp 7361 7369 7370
mp 1367 7371 1635
mp 7337 7357 7372
mp 7274 7333 7373
= 7177 7177
= 1375 1
imp 7376 7315
spec 110 7177 1635
spec 7377 7177 7378
refl 7177
law 7380
mp 7375 7379 7381
mp 7306 7374 7382
mp 7274 7301 7383
mp 7249 7269 7384
mp 7160 7245 7385
= 7178 7178
= 1376 1
imp 7388 7227
spec 110 7178 1635
spec 7389 7178 7390
refl 7178
law 7392
mp 7387 7391 7393
mp 7216 7386 7394
mp 7160 7211 7395
mp 1380 7155 7396
intro 7397
intro 7398
intro 7399
gen 7400
gen 7401
gen 7402
gen 7403
gen 7404
mp 1390 6503 7405
intro 7406
imp 1224 373
all 7408
all 7409
imp 1359 7410
all 7411
ind 1359
imp 6302 4384
imp 4338 1171
all 7415
+ 1230 1080
s 7417
+ 7418 1
= 7419 297
imp 7420 89
all 7421
imp 7422 89
+ 302 7417
= 262 7424
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
imp 7423 7429
imp 7430 89
imp 7431 1264
imp 7432 89
imp 287 7433
imp 271 7434
imp 254 7435
all 7436
all 7437
all 7438
imp 7439 1148
imp 7440 89
imp 7441 89
imp 248 7442
imp 7443 89
imp 7444 89
imp 232 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7459 1171
all 7460
all 7461
spec 1175 112 1635
spec 7462 17 7463
spec 7416 5 7464
spec 7414 1 7465
mp 1168 7466 1635
mp 1170 7467 4465
intro 7468
dne 7469
subst 4346 5 51 7470 4470
spec 368 0 1635
subst 377 51 5 7471 7472
intro 7473
gen 7474
gen 7475
mp 6277 7413 7476
+ 6071 1
= 7478 6073
imp 7479 89
all 7480
imp 7481 89
= 233 6071
imp 7483 89
all 7484
imp 7485 89
= 233 6088
imp 7487 89
all 7488
imp 7489 89
+ 6088 1
= 7491 5
imp 7492 89
all 7493
imp 7494 89
imp 7495 377
imp 7490 7496
spec 7366 1328 7367
spec 7497 1330 7498
= 233 262
imp 7500 89
all 7501
imp 7502 89
= 233 148
imp 7504 89
all 7505
imp 7506 89
imp 377 7507
imp 636 7508
spec 384 5 1635
spec 7509 255 7510
imp 6058 636
imp 4604 373
all 7513
spec 7514 5 1635
spec 7512 1 7515
mp 1327 7516 1635
mp 373 7511 7517
= 233 51
imp 7519 89
all 7520
imp 7521 89
imp 377 377
imp 7522 7523
spec 7366 51 7367
spec 7524 255 7525
mp 7522 7526 7472
spec 7363 255 7368
mp 7361 7528 7370
mp 6083 7529 1635
mp 7503 7527 7530
mp 7503 7518 7531
mp 7486 7499 7532
+ 6071 0
+ 7534 1
= 7535 6073
imp 7536 89
all 7537
imp 7538 89
= 7478 7534
imp 7540 89
all 7541
imp 7542 89
+ 6088 0
= 7491 7544
imp 7545 89
all 7546
imp 7547 89
+ 7544 1
= 7549 5
imp 7550 89
all 7551
imp 7552 89
imp 7553 7495
imp 7548 7554
* 127 288
+ 7556 1
= 7557 17
imp 7558 89
all 7559
imp 7560 89
= 7557 5
imp 7562 89
all 7563
imp 7564 89
imp 108 7565
imp 7561 7566
all 7567
+ 1328 0
spec 125 1328 1635
spec 7568 7569 7570
spec 7555 1330 7571
= 1328 7569
= 6071 1
imp 7574 7495
spec 110 1328 1635
spec 7575 7569 7576
= 1 7534
add0 1328
law 7579
refl 7569
law 7581
subst 7578 7569 1328 7580 7582
mp 7573 7577 7583
mp 7543 7572 7584
+ 6073 1
= 7586 6073
imp 7587 89
all 7588
imp 7589 89
* 262 17
+ 6088 7591
= 7549 7592
imp 7593 89
all 7594
imp 7595 89
+ 7592 1
= 7597 5
imp 7598 89
all 7599
imp 7600 89
imp 7601 7553
imp 7596 7602
+ 7556 0
+ 7604 1
= 7605 17
imp 7606 89
all 7607
imp 7608 89
= 7605 5
imp 7610 89
all 7611
imp 7612 89
imp 108 7613
imp 7609 7614
all 7615
spec 125 7569 1635
spec 7616 1330 7617
spec 7603 1330 7618
= 2 6072
imp 7620 89
all 7621
imp 7622 89
= 7478 6071
imp 7624 89
all 7625
imp 7626 89
= 7491 6088
imp 7628 89
all 7629
imp 7630 89
+ 6088 5
= 7549 7632
imp 7633 89
all 7634
imp 7635 89
imp 97 7636
imp 7631 7637
= 7557 7556
imp 7639 89
all 7640
imp 7641 89
+ 7556 17
+ 7643 1
+ 7556 5
= 7644 7645
imp 7646 89
all 7647
imp 7648 89
imp 108 7649
imp 7642 7650
all 7651
* 278 884
+ 7653 1
= 7654 112
imp 7655 89
all 7656
imp 7657 89
+ 7653 17
+ 7659 1
= 7660 135
imp 7661 89
all 7662
imp 7663 89
imp 108 7664
imp 7658 7665
all 7666
all 7667
spec 144 1328 1635
spec 7668 1328 7669
spec 7652 0 7670
spec 7638 1329 7671
spec 92 1328 1635
mp 7627 7672 7673
spec 97 1329 1635
mp 7623 7674 7675
mp 7539 7619 7676
= 1330 1330
= 6073 1
imp 7679 7601
spec 110 1330 1635
spec 7680 1330 7681
refl 1330
law 7683
mp 7678 7682 7684
mp 7590 7677 7685
mp 7539 7585 7686
mp 7482 7533 7687
subst 377 1330 112 6414 7688
intro 7689
mp 1334 7690 6214
intro 7691
mp 1331 7692 6222
intro 7693
mp 1337 7694 6230
intro 7695
mp 1327 7696 6238
intro 7697
mp 1340 7698 1635
mp 506 1635 7699
intro 7700
gen 7701
mp 1342 1635 7702
intro 7703
dne 7704
mp 636 1635 7705
intro 7706
gen 7707
mp 1345 5988 7708
intro 7709
dne 7710
intro 7711
gen 7712
gen 7713
intro 7714
gen 7715
mp 7412 7477 7716
intro 7717
gen 7718
gen 7719
mp 1363 7407 7720
intro 7721
= 112 5790
imp 7723 89
imp 5788 7724
imp 7725 89
imp 7726 89
imp 1602 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 4622 89
= 278 1919
imp 7737 89
imp 4658 7738
imp 7739 89
imp 7740 89
imp 1914 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
= 262 2138
= 255 2141
imp 7751 89
imp 7750 7752
imp 7753 89
imp 7754 89
imp 2135 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
* 1409 127
s 7764
= 7 7765
imp 7766 89
all 7767
imp 7768 89
* 1 7765
+ 7770 5
= 278 7771
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
imp 7769 7776
imp 7777 89
imp 7778 89
all 7779
= 7 527
imp 7781 89
all 7782
imp 7783 89
* 1 527
+ 7785 5
= 255 7786
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 7784 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
= 262 465
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
imp 454 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
all 7806
spec 482 112 1635
spec 7807 17 7808
spec 7796 255 7809
= 290 2322
= 262 2325
imp 7812 89
imp 7811 7813
imp 7814 89
imp 7815 89
imp 2320 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
= 7 1275
imp 7825 89
all 7826
imp 7827 89
+ 1280 5
= 127 7829
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
imp 7828 7834
imp 7835 89
imp 7836 89
all 7837
imp 873 89
all 7839
imp 7840 89
= 255 465
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
imp 454 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
all 7851
spec 482 17 1635
spec 7852 5 7853
spec 7841 262 7854
= 288 2429
= 290 2432
imp 7857 89
imp 7856 7858
imp 7859 89
imp 7860 89
imp 2987 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
= 290 5571
= 262 5593
imp 7871 89
imp 7870 7872
imp 7873 89
imp 7874 89
imp 5405 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
spec 7867 5 1635
spec 7878 1 1635
= 288 225
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
imp 223 7887
imp 7888 89
= 889 264
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
imp 261 7894
imp 7895 89
= 889 1827
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
imp 1826 7901
imp 7902 89
imp 7903 1851
imp 7904 89
imp 287 7905
imp 7896 7906
imp 1815 7907
all 7908
all 7909
all 7910
= 951 1862
imp 7912 89
all 7913
imp 7914 89
+ 1867 278
= 288 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 7915 7921
imp 7922 89
= 703 1877
imp 7924 89
all 7925
imp 7926 89
+ 1882 127
= 17 7928
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
imp 7927 7933
imp 7934 89
imp 7935 89
imp 7923 7936
imp 7937 89
imp 7938 89
imp 7911 7939
imp 7940 89
imp 7941 89
imp 248 7942
imp 7943 89
imp 7944 89
imp 7889 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
spec 2133 278 1635
* 51 262
s 7958
= 217 7959
imp 7960 89
all 7961
imp 7962 89
* 1 7959
+ 7964 51
= 290 7965
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
imp 7963 7970
imp 7971 89
* 249 884
s 7973
= 169 7974
imp 7975 89
all 7976
imp 7977 89
* 1 7974
+ 7979 17
= 891 7980
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
imp 7978 7985
imp 7986 89
* 295 884
s 7988
= 1941 7989
imp 7990 89
all 7991
imp 7992 89
* 1 7989
+ 7994 1939
= 891 7995
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
imp 7993 8000
imp 8001 89
imp 8002 1970
imp 8003 89
imp 287 8004
imp 7987 8005
imp 2642 8006
all 8007
all 8008
all 8009
* 1979 262
s 8011
= 703 8012
imp 8013 89
all 8014
imp 8015 89
* 1 8012
+ 8017 127
= 290 8018
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 8016 8023
imp 8024 89
= 250 2665
imp 8026 89
all 8027
imp 8028 89
+ 2670 112
= 17 8030
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
imp 8029 8035
imp 8036 89
imp 8037 89
imp 8025 8038
imp 8039 89
imp 8040 89
imp 8010 8041
imp 8042 89
imp 8043 89
imp 248 8044
imp 8045 89
imp 8046 89
imp 7972 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
spec 7954 127 1635
* 51 255
s 8057
= 217 8058
imp 8059 89
all 8060
imp 8061 89
* 1 8058
+ 8063 51
= 262 8064
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
imp 8062 8069
imp 8070 89
= 278 241
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
imp 239 8076
imp 8077 89
* 249 288
s 8079
= 169 8080
imp 8081 89
all 8082
imp 8083 89
* 1 8080
+ 8085 17
= 884 8086
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 8084 8091
imp 8092 89
= 290 280
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
imp 277 8098
imp 8099 89
* 295 288
s 8101
= 1483 8102
imp 8103 89
all 8104
imp 8105 89
* 1 8102
+ 8107 1481
= 884 8108
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
imp 8106 8113
imp 8114 89
= 290 1504
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
imp 1503 8120
imp 8121 89
imp 8122 89
imp 8115 8123
imp 8124 89
imp 8100 8125
imp 8093 8126
imp 1544 8127
all 8128
all 8129
all 8130
* 991 255
s 8132
= 250 8133
imp 8134 89
all 8135
imp 8136 89
* 1 8133
+ 8138 112
= 262 8139
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
imp 8137 8144
imp 8145 89
= 169 1565
imp 8147 89
all 8148
imp 8149 89
+ 1570 17
= 278 8151
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
imp 8150 8156
imp 8157 89
imp 8158 89
imp 8146 8159
imp 8160 89
imp 8161 89
imp 8131 8162
imp 8163 89
imp 8164 89
imp 8078 8165
imp 8166 89
imp 8167 89
imp 8071 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
spec 8053 112 1635
* 51 278
s 8175
= 217 8176
imp 8177 89
all 8178
imp 8179 89
* 1 8176
+ 8181 51
= 255 8182
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
imp 8180 8187
imp 8188 89
= 233 219
imp 8190 89
all 8191
imp 8192 89
+ 224 0
= 127 8194
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
imp 8193 8199
imp 8200 89
* 249 290
s 8202
= 169 8203
imp 8204 89
all 8205
imp 8206 89
* 1 8203
+ 8208 17
= 288 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8207 8214
imp 8215 89
= 7 257
imp 8217 89
all 8218
imp 8219 89
+ 263 5
= 262 8221
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 8220 8226
imp 8227 89
* 295 290
s 8229
= 1235 8230
imp 8231 89
all 8232
imp 8233 89
* 1 8230
+ 8235 1233
= 288 8236
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
imp 8234 8241
imp 8242 89
= 1251 297
imp 8244 89
all 8245
imp 8246 89
+ 302 1249
= 262 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 8247 8253
imp 8254 89
imp 8255 89
imp 8243 8256
imp 8257 89
imp 8228 8258
imp 8216 8259
imp 1228 8260
all 8261
all 8262
all 8263
* 1273 278
s 8265
= 169 8266
imp 8267 89
all 8268
imp 8269 89
* 1 8266
+ 8271 17
= 255 8272
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
imp 8270 8277
imp 8278 89
imp 8279 7837
imp 8280 89
imp 8281 89
imp 8264 8282
imp 8283 89
imp 8284 89
imp 8201 8285
imp 8286 89
imp 8287 89
imp 8189 8288
imp 8289 89
spec 8171 17 1635
mp 8189 1635 1635
mp 8201 1635 1635
= 703 1653
imp 8294 89
all 8295
imp 8296 89
* 702 288
s 8298
= 250 8299
imp 8300 89
all 8301
imp 8302 89
* 1 8299
+ 8304 112
= 884 8305
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
imp 8303 8310
imp 8311 89
* 702 262
s 8313
= 7 8314
imp 8315 89
all 8316
imp 8317 89
* 1 8314
+ 8319 5
= 290 8320
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 8318 8325
imp 8326 89
* 112 1478
+ 8328 1480
s 8329
+ 8330 1
* 6396 288
s 8332
= 8331 8333
imp 8334 89
all 8335
imp 8336 89
* 1 8333
+ 8338 8329
= 884 8339
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 8337 8344
imp 8345 89
+ 112 1496
s 8347
+ 8348 1
* 6396 262
s 8350
= 8349 8351
imp 8352 89
all 8353
imp 8354 89
* 1 8351
+ 8356 8347
= 290 8357
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
imp 8355 8362
imp 8363 89
imp 8364 89
imp 8346 8365
imp 8366 89
imp 8327 8367
imp 8312 8368
imp 8297 8369
= 951 1932
imp 8371 89
all 8372
imp 8373 89
* 704 884
s 8375
= 169 8376
imp 8377 89
all 8378
imp 8379 89
* 1 8376
+ 8381 17
= 891 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 8380 8387
imp 8388 89
* 704 290
s 8390
= 7 8391
imp 8392 89
all 8393
imp 8394 89
* 1 8391
+ 8396 5
= 288 8397
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
imp 8395 8402
imp 8403 89
* 6402 884
s 8405
= 1941 8406
imp 8407 89
all 8408
imp 8409 89
* 1 8406
+ 8411 1939
= 891 8412
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
imp 8410 8417
imp 8418 89
* 6402 290
s 8420
= 1957 8421
imp 8422 89
all 8423
imp 8424 89
* 1 8421
+ 8426 1955
= 288 8427
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
imp 8425 8432
imp 8433 89
imp 8434 89
imp 8419 8435
imp 8436 89
imp 8404 8437
imp 8389 8438
imp 8374 8439
all 8440
* 249 891
s 8442
= 169 8443
imp 8444 89
all 8445
imp 8446 89
* 1 8443
+ 8448 17
= 889 8449
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
imp 8447 8454
imp 8455 89
= 7 8080
imp 8457 89
all 8458
imp 8459 89
+ 8085 5
= 884 8461
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
imp 8460 8466
imp 8467 89
* 295 891
s 8469
= 1822 8470
imp 8471 89
all 8472
imp 8473 89
* 1 8470
+ 8475 1820
= 889 8476
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
imp 8474 8481
imp 8482 89
= 1838 8102
imp 8484 89
all 8485
imp 8486 89
+ 8107 1836
= 884 8488
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 8487 8493
imp 8494 89
imp 8495 89
imp 8483 8496
imp 8497 89
imp 8468 8498
imp 8456 8499
imp 2160 8500
all 8501
all 8502
spec 8503 17 1635
spec 8441 5 8504
spec 8370 1 8505
+ 889 1
= 8507 1860
imp 8508 89
all 8509
imp 8510 89
= 703 1231
imp 8512 89
all 8513
imp 8514 89
+ 1231 1
= 8516 5
imp 8517 89
all 8518
imp 8519 89
imp 8520 6531
imp 8515 8521
imp 108 2636
imp 6443 8523
all 8524
spec 125 168 1635
spec 8525 891 8526
spec 8522 1979 8527
mp 1228 8528 1635
spec 102 891 1635
mp 8511 8529 8530
mp 4118 8506 8531
mp 8216 8532 1635
mp 8228 8533 1635
intro 8534
intro 8535
intro 8536
gen 8537
gen 8538
gen 8539
mp 8264 1635 8540
mp 8279 1635 1635
mp 7836 8542 1635
intro 8543
mp 8281 8541 8544
intro 8545
mp 8284 8293 8546
intro 8547
mp 8287 8292 8548
intro 8549
mp 8290 8291 8550
intro 8551
mp 8173 8174 8552
intro 8553
mp 8055 8056 8554
intro 8555
mp 7956 7957 8556
intro 8557
mp 2135 1635 8558
* 4123 278
s 8560
= 1083 8561
imp 8562 89
all 8563
imp 8564 89
* 1 8561
+ 8566 1081
= 255 8567
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
imp 8565 8572
imp 8573 89
= 1410 8561
imp 8575 89
all 8576
imp 8577 89
+ 8566 290
= 255 8579
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
imp 8578 8584
imp 8585 89
* 1662 255
s 8587
= 2663 8588
imp 8589 89
all 8590
imp 8591 89
* 1 8588
+ 8593 288
= 262 8594
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
imp 8592 8599
imp 8600 89
= 7 8588
imp 8602 89
all 8603
imp 8604 89
+ 8593 5
= 262 8606
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 8605 8611
imp 8612 89
imp 8613 5264
imp 8601 8614
* 1980 262
s 8616
= 169 8617
imp 8618 89
all 8619
imp 8620 89
* 1 8617
+ 8622 17
= 290 8623
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
imp 8621 8628
imp 8629 89
= 7 8617
imp 8631 89
all 8632
imp 8633 89
+ 8622 5
= 290 8635
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
imp 8634 8640
imp 8641 89
imp 8642 104
imp 8630 8643
all 8644
= 7 8203
imp 8646 89
all 8647
imp 8648 89
+ 8208 5
= 288 8650
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
imp 8649 8655
imp 8656 89
imp 8657 104
imp 8216 8658
all 8659
all 8660
= 884 605
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 604 8666
imp 8667 89
= 884 280
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
imp 277 8673
imp 8674 89
imp 8675 104
imp 8668 8676
all 8677
all 8678
all 8679
spec 759 278 1635
spec 8680 127 8681
spec 8661 1409 8682
spec 8645 262 8683
spec 8615 2138 8684
mp 8586 8685 1635
= 1099 4125
imp 8687 89
all 8688
imp 8689 89
+ 4130 1097
= 127 8691
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
imp 8690 8696
imp 8697 89
imp 8698 89
imp 8574 8699
= 2663 1273
imp 8701 89
all 8702
imp 8703 89
= 2647 991
imp 8705 89
all 8706
imp 8707 89
* 991 127
s 8709
= 7 8710
imp 8711 89
all 8712
imp 8713 89
* 1 8710
+ 8715 5
= 278 8716
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
imp 8714 8721
imp 8722 89
* 112 889
+ 8724 892
s 8725
+ 8726 1
= 8727 8588
imp 8728 89
all 8729
imp 8730 89
+ 8593 8725
= 262 8732
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
imp 8731 8737
imp 8738 89
+ 112 908
s 8740
+ 8741 1
* 1662 127
s 8743
= 8742 8744
imp 8745 89
all 8746
imp 8747 89
* 1 8744
+ 8749 8740
= 278 8750
imp 8751 89
all 8752
imp 8753 89
imp 8754 89
imp 8748 8755
imp 8756 89
imp 8757 89
imp 8739 8758
imp 8759 89
imp 8723 8760
imp 8146 8761
imp 8708 8762
= 2715 1979
imp 8764 89
all 8765
imp 8766 89
= 169 8012
imp 8768 89
all 8769
imp 8770 89
+ 8017 17
= 290 8772
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
imp 8771 8777
imp 8778 89
* 1979 278
s 8780
= 7 8781
imp 8782 89
all 8783
imp 8784 89
* 1 8781
+ 8786 5
= 255 8787
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
imp 8785 8792
imp 8793 89
= 4235 8617
imp 8795 89
all 8796
imp 8797 89
+ 8622 3431
= 290 8799
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 8798 8804
imp 8805 89
* 1980 278
s 8807
= 4249 8808
imp 8809 89
all 8810
imp 8811 89
* 1 8808
+ 8813 3436
= 255 8814
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
imp 8812 8819
imp 8820 89
imp 8821 89
imp 8806 8822
imp 8823 89
imp 8794 8824
imp 8779 8825
imp 8767 8826
all 8827
imp 4118 8260
all 8829
all 8830
spec 8831 290 1635
spec 8828 5 8832
spec 8763 1 8833
spec 92 1409 1635
mp 8704 8834 8835
mp 8279 8836 1635
mp 7836 8837 1635
mp 8574 1635 1635
intro 8839
intro 8840
mp 8700 8838 8841
intro 8842
dne 8843
mp 8574 8686 8844
mp 7750 1635 8845
= 1423 4125
imp 8847 89
all 8848
imp 8849 89
+ 4130 262
= 127 8851
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
imp 8850 8856
imp 8857 89
= 1410 8744
imp 8859 89
all 8860
imp 8861 89
+ 8749 290
= 278 8863
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
imp 8862 8868
imp 8869 89
= 7 8744
imp 8871 89
all 8872
imp 8873 89
+ 8749 5
= 278 8875
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
imp 8874 8880
imp 8881 89
imp 8882 3296
imp 8870 8883
= 169 8808
imp 8885 89
all 8886
imp 8887 89
+ 8813 17
= 255 8889
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
imp 8888 8894
imp 8895 89
= 7 8808
imp 8897 89
all 8898
imp 8899 89
+ 8813 5
= 255 8901
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
imp 8900 8906
imp 8907 89
imp 8908 104
imp 8896 8909
all 8910
imp 8228 104
imp 271 8912
all 8913
all 8914
= 290 605
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
imp 604 8920
imp 8921 89
imp 8100 104
imp 8922 8923
all 8924
all 8925
all 8926
spec 759 112 1635
spec 8927 17 8928
spec 8915 1409 8929
spec 8911 255 8930
spec 8884 2141 8931
mp 8858 8932 1635
mp 8698 1635 1635
intro 8934
intro 8935
mp 8700 8838 8936
intro 8937
dne 8938
mp 8698 8933 8939
mp 7751 8846 8940
intro 8941
mp 7754 8559 8942
intro 8943
mp 7757 7882 8944
intro 8945
mp 7880 7881 8946
intro 8947
mp 7869 1635 8948
intro 8949
gen 8950
mp 7838 7855 8951
intro 8952
dne 8953
mp 7824 1635 8954
intro 8955
gen 8956
mp 7780 7810 8957
intro 8958
dne 8959
intro 8960
mp 1200 1635 1635
intro 8962
intro 8963
mp 1202 1635 8964
intro 8965
dne 8966
mp 1200 8961 8967
intro 8968
mp 1188 1635 1635
intro 8970
intro 8971
mp 1202 1635 8972
intro 8973
dne 8974
mp 1188 8969 8975
intro 8976
mp 1203 1635 1635
intro 8978
intro 8979
mp 1205 1635 8980
intro 8981
dne 8982
mp 1203 8977 8983
intro 8984
mp 999 1635 1635
intro 8986
intro 8987
mp 1205 1635 8988
intro 8989
dne 8990
mp 999 8985 8991
intro 8992
mp 1206 1635 1635
intro 8994
intro 8995
mp 1208 1635 8996
intro 8997
dne 8998
mp 1206 8993 8999
intro 9000
mp 248 1635 1635
intro 9002
intro 9003
mp 1208 1635 9004
intro 9005
dne 9006
mp 248 9001 9007
intro 9008
mp 1209 1635 1635
intro 9010
intro 9011
mp 1211 1635 9012
intro 9013
dne 9014
mp 1209 9009 9015
intro 9016
mp 232 1635 1635
intro 9018
intro 9019
mp 1211 1635 9020
intro 9021
dne 9022
mp 232 9017 9023
intro 9024
mp 1212 9025 1635
mp 7763 1635 9026
intro 9027
gen 9028
mp 1214 1635 9029
intro 9030
dne 9031
mp 7749 1635 9032
intro 9033
gen 9034
mp 1217 1635 9035
intro 9036
dne 9037
mp 7736 1635 9038
intro 9039
gen 9040
mp 1220 1635 9041
intro 9042
dne 9043
mp 7735 1635 9044
intro 9045
gen 9046
mp 1223 1635 9047
intro 9048
dne 9049
intro 9050
gen 9051
gen 9052
gen 9053
gen 9054
gen 9055
mp 1352 7722 9056
intro 9057
= 5 0
imp 9059 89
imp 4382 9060
imp 9061 89
imp 4475 89
= 112 0
imp 9064 89
imp 4511 9065
imp 9066 89
= 278 51
= 127 0
imp 9069 89
imp 9068 9070
imp 9071 89
* 51 127
s 9073
= 1423 9074
imp 9075 89
all 9076
imp 9077 89
* 1 9074
+ 9079 262
= 278 9080
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
imp 9078 9085
imp 9086 89
= 7 9074
imp 9088 89
all 9089
imp 9090 89
+ 9079 5
= 278 9092
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
imp 9091 9097
imp 9098 89
imp 9099 3729
imp 9087 9100
= 169 8176
imp 9102 89
all 9103
imp 9104 89
+ 8181 17
= 255 9106
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
imp 9105 9111
imp 9112 89
= 7 8176
imp 9114 89
all 9115
imp 9116 89
+ 8181 5
= 255 9118
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
imp 9117 9123
imp 9124 89
imp 9125 104
imp 9113 9126
all 9127
spec 8915 0 8929
spec 9128 278 9129
spec 9101 51 9130
mp 1132 9131 1635
mp 232 9132 1635
mp 9068 1635 9133
* 51 17
s 9135
= 934 9136
imp 9137 89
all 9138
imp 9139 89
* 1 9136
+ 9141 255
= 112 9142
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
imp 9140 9147
imp 9148 89
= 7 9136
imp 9150 89
all 9151
imp 9152 89
+ 9141 5
= 112 9154
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
imp 9153 9159
imp 9160 89
imp 9161 3674
imp 9149 9162
= 169 219
imp 9164 89
all 9165
imp 9166 89
+ 224 17
= 127 9168
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
imp 9167 9173
imp 9174 89
= 7 219
imp 9176 89
all 9177
imp 9178 89
+ 224 5
= 127 9180
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
imp 9179 9185
imp 9186 89
imp 9187 104
imp 9175 9188
all 9189
= 255 605
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
imp 604 9195
imp 9196 89
= 255 280
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
imp 277 9202
imp 9203 89
imp 9204 104
imp 9197 9205
all 9206
all 9207
all 9208
spec 759 5 1635
spec 9209 1 9210
spec 757 0 9211
spec 9190 127 9212
spec 9163 0 9213
mp 1144 9214 1635
mp 248 9215 1635
mp 9069 9134 9216
intro 9217
intro 9218
mp 1144 1635 1635
intro 9220
intro 9221
mp 1146 1635 9222
intro 9223
dne 9224
mp 1144 9219 9225
intro 9226
mp 1132 1635 1635
intro 9228
intro 9229
mp 1146 1635 9230
intro 9231
dne 9232
mp 1132 9227 9233
intro 9234
mp 1147 1635 1635
intro 9236
intro 9237
mp 1149 1635 9238
intro 9239
dne 9240
mp 1147 9235 9241
intro 9242
mp 1120 1635 1635
intro 9244
intro 9245
mp 1149 1635 9246
intro 9247
dne 9248
mp 1120 9243 9249
intro 9250
mp 1150 1635 1635
intro 9252
intro 9253
mp 1152 1635 9254
intro 9255
dne 9256
mp 1150 9251 9257
intro 9258
mp 1152 1635 9004
intro 9260
dne 9261
mp 248 9259 9262
intro 9263
mp 1153 1635 1635
intro 9265
intro 9266
mp 1155 1635 9267
intro 9268
dne 9269
mp 1153 9264 9270
intro 9271
mp 1155 1635 9020
intro 9273
dne 9274
mp 232 9272 9275
intro 9276
mp 1156 9277 1635
mp 9072 1635 9278
intro 9279
gen 9280
mp 1158 1635 9281
intro 9282
dne 9283
mp 9067 1635 9284
intro 9285
gen 9286
mp 1161 1635 9287
intro 9288
dne 9289
mp 9063 1635 9290
intro 9291
gen 9292
mp 1164 1635 9293
intro 9294
dne 9295
mp 9062 1635 9296
intro 9297
gen 9298
mp 1167 1635 9299
intro 9300
dne 9301
intro 9302
gen 9303
gen 9304
gen 9305
gen 9306
mp 1176 9058 9307
intro 9308
imp 1224 89
all 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 1075 9315
all 9316
imp 1168 89
all 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
ind 1075
s 2604
+ 9325 1
= 9326 297
imp 9327 89
all 9328
imp 9329 89
+ 302 2604
= 262 9331
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
imp 9330 9336
imp 9337 89
s 3352
+ 9339 1
= 9340 316
imp 9341 89
all 9342
imp 9343 89
+ 321 3352
= 278 9345
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
imp 9344 9350
imp 9351 89
imp 9352 89
imp 9338 9353
imp 9354 89
imp 287 9355
imp 271 9356
imp 254 9357
all 9358
all 9359
all 9360
imp 232 1145
imp 9362 89
imp 9363 89
imp 9361 9364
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
imp 9384 89
all 9385
imp 9386 89
spec 9321 51 1635
spec 9385 0 1635
+ 2602 291
s 9390
+ 9391 1
= 9392 297
imp 9393 89
all 9394
imp 9395 89
+ 302 9390
= 262 9397
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
imp 9396 9402
imp 9403 89
imp 9404 9353
imp 9405 89
imp 287 9406
imp 271 9407
imp 254 9408
all 9409
all 9410
all 9411
imp 9412 342
imp 9413 89
imp 9414 89
imp 248 9415
imp 9416 89
imp 9417 89
imp 232 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
spec 363 5 1635
spec 9432 1 9433
mp 362 9389 9434
intro 9435
mp 9387 9388 9436
intro 9437
mp 9323 9324 9438
= 934 5732
imp 9440 89
all 9441
imp 9442 89
+ 5737 255
= 127 9444
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
imp 9443 9449
imp 9450 89
imp 9451 5761
imp 9452 89
imp 9453 89
imp 5729 9454
imp 9455 89
imp 9456 89
imp 248 9457
imp 9458 89
imp 9459 89
imp 232 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 4225 89
all 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
* 262 884
* 288 255
+ 9487 9488
s 9489
+ 9490 1
= 9491 5732
imp 9492 89
all 9493
imp 9494 89
+ 5737 9489
= 127 9496
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
imp 9495 9501
imp 9502 89
imp 9503 5761
imp 9504 89
imp 9505 89
imp 5729 9506
imp 9507 89
imp 9508 89
imp 248 9509
imp 9510 89
imp 9511 89
imp 232 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
spec 9484 6527 1635
spec 9527 7178 1635
* 288 278
+ 9487 9532
s 9533
+ 9534 1
= 9535 5732
imp 9536 89
all 9537
imp 9538 89
+ 5737 9533
= 127 9540
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
imp 9539 9545
imp 9546 89
+ 262 7653
s 9548
+ 9549 1
= 9550 5747
imp 9551 89
all 9552
imp 9553 89
+ 5752 9548
= 17 9555
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
imp 9554 9560
imp 9561 89
imp 9562 89
imp 9547 9563
imp 9564 89
imp 9565 89
imp 5729 9566
imp 9567 89
imp 9568 89
imp 248 9569
imp 9570 89
imp 9571 89
imp 232 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 6729 9586
* 255 891
* 884 278
+ 9588 9589
s 9590
+ 9591 1
= 9592 4125
imp 9593 89
all 9594
imp 9595 89
+ 4130 9590
= 127 9597
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
imp 9596 9602
imp 9603 89
* 278 891
+ 255 9605
s 9606
+ 9607 1
= 9608 4140
imp 9609 89
all 9610
imp 9611 89
+ 4145 9606
= 17 9613
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
imp 9612 9618
imp 9619 89
imp 9620 89
imp 9604 9621
imp 9622 89
imp 9623 89
imp 4122 9624
imp 9625 89
imp 9626 89
imp 248 9627
imp 9628 89
imp 9629 89
imp 232 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 1327 9644
all 9645
* 255 889
* 891 278
+ 9647 9648
s 9649
+ 9650 1
= 9651 1007
imp 9652 89
all 9653
imp 9654 89
+ 1012 9649
= 127 9656
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
imp 9655 9661
imp 9662 89
* 278 889
+ 255 9664
s 9665
+ 9666 1
= 9667 1026
imp 9668 89
all 9669
imp 9670 89
+ 1031 9665
= 17 9672
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
imp 9671 9677
imp 9678 89
imp 9679 89
imp 9663 9680
imp 9681 89
imp 9682 89
imp 5824 9683
imp 9684 89
imp 9685 89
imp 248 9686
imp 9687 89
imp 9688 89
imp 232 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 6756 9703
all 9704
all 9705
* 255 1231
+ 9707 1001
s 9708
+ 9709 1
= 9710 1007
imp 9711 89
all 9712
imp 9713 89
+ 1012 9708
= 127 9715
imp 9716 89
all 9717
imp 9718 89
imp 9719 89
imp 9714 9720
imp 9721 89
* 278 1231
+ 255 9723
s 9724
+ 9725 1
= 9726 1026
imp 9727 89
all 9728
imp 9729 89
+ 1031 9724
= 17 9731
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
imp 9730 9736
imp 9737 89
imp 9738 89
imp 9722 9739
imp 9740 89
imp 9741 89
imp 5902 9742
imp 9743 89
imp 9744 89
imp 248 9745
imp 9746 89
imp 9747 89
imp 232 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 6787 9762
all 9763
all 9764
all 9765
spec 1068 127 1635
spec 9766 112 9767
spec 9706 17 9768
spec 9646 5 9769
spec 9587 1 9770
mp 990 9771 1635
mp 1063 9531 9772
intro 9773
mp 9529 9530 9774
intro 9775
mp 9486 1635 9776
intro 9777
gen 9778
mp 1071 1635 9779
intro 9780
dne 9781
mp 9480 1635 9782
intro 9783
gen 9784
mp 1074 1635 9785
intro 9786
dne 9787
intro 9788
gen 9789
mp 9317 9439 9790
gen 9791
gen 9792
mp 1078 9309 9793
intro 9794
* 255 884
+ 262 9796
s 9797
+ 9798 1
= 9799 5747
imp 9800 89
all 9801
imp 9802 89
+ 5752 9797
= 17 9804
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
imp 9803 9809
imp 9810 89
imp 9811 89
imp 9503 9812
imp 9813 89
imp 9814 89
imp 5729 9815
imp 9816 89
imp 9817 89
imp 248 9818
imp 9819 89
imp 9820 89
imp 232 9821
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
* 290 891
* 884 262
+ 9836 9837
s 9838
+ 9839 1
= 9840 4125
imp 9841 89
all 9842
imp 9843 89
+ 4130 9838
= 127 9845
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
imp 9844 9850
imp 9851 89
* 262 891
+ 290 9853
s 9854
+ 9855 1
= 9856 4140
imp 9857 89
all 9858
imp 9859 89
+ 4145 9854
= 17 9861
imp 9862 89
all 9863
imp 9864 89
imp 9865 89
imp 9860 9866
imp 9867 89
imp 9868 89
imp 9852 9869
imp 9870 89
imp 9871 89
imp 4122 9872
imp 9873 89
imp 9874 89
imp 248 9875
imp 9876 89
imp 9877 89
imp 232 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
all 9890
imp 9891 89
* 288 889
* 891 290
+ 9893 9894
s 9895
+ 9896 1
= 9897 1664
imp 9898 89
all 9899
imp 9900 89
+ 1669 9895
= 127 9902
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
imp 9901 9907
imp 9908 89
* 290 889
+ 288 9910
s 9911
+ 9912 1
= 9913 1679
imp 9914 89
all 9915
imp 9916 89
+ 1684 9911
= 17 9918
imp 9919 89
all 9920
imp 9921 89
imp 9922 89
imp 9917 9923
imp 9924 89
imp 9925 89
imp 9909 9926
imp 9927 89
imp 9928 89
imp 1661 9929
imp 9930 89
imp 9931 89
imp 248 9932
imp 9933 89
imp 9934 89
imp 232 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
all 9947
imp 9948 89
* 884 1231
* 889 288
+ 9950 9951
s 9952
+ 9953 1
= 9954 1982
imp 9955 89
all 9956
imp 9957 89
+ 1987 9952
= 127 9959
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
imp 9958 9964
imp 9965 89
* 288 1231
+ 884 9967
s 9968
+ 9969 1
= 9970 1997
imp 9971 89
all 9972
imp 9973 89
+ 2002 9968
= 17 9975
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
imp 9974 9980
imp 9981 89
imp 9982 89
imp 9966 9983
imp 9984 89
imp 9985 89
imp 1978 9986
imp 9987 89
imp 9988 89
imp 248 9989
imp 9990 89
imp 9991 89
imp 232 9992
imp 9993 89
imp 9994 89
all 9995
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
= 9840 4140
imp 10007 89
all 10008
imp 10009 89
+ 4145 9838
= 17 10011
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
imp 10010 10016
imp 10017 89
= 169 1979
imp 10019 89
all 10020
imp 10021 89
imp 10022 827
all 10023
all 10024
imp 10025 89
imp 10018 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
all 10032
= 250 1679
imp 10034 89
all 10035
imp 10036 89
+ 1684 112
= 17 10038
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
imp 10037 10043
imp 10044 89
= 169 1860
imp 10046 89
all 10047
imp 10048 89
imp 858 472
imp 10049 10050
all 10051
all 10052
imp 10053 89
imp 10045 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
* 262 127
+ 7118 10063
* 168 288
s 10065
= 7 10066
imp 10067 89
all 10068
imp 10069 89
* 1 10066
+ 10071 5
= 884 10072
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
imp 10070 10077
imp 10078 89
imp 10079 472
imp 811 10080
all 10081
all 10082
imp 10083 89
imp 807 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
all 10092
= 891 819
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
imp 817 10098
imp 10099 89
imp 10100 472
imp 811 10101
all 10102
all 10103
imp 10104 89
imp 807 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
all 10113
all 10114
spec 842 112 1635
spec 10115 17 10116
spec 10093 933 10117
spec 10062 10064 10118
* 891 1229
* 1231 884
+ 10120 10121
s 10122
+ 10123 1
= 10124 2167
imp 10125 89
all 10126
imp 10127 89
+ 2172 10122
= 127 10129
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
imp 10128 10134
imp 10135 89
* 884 1229
+ 891 10137
s 10138
+ 10139 1
= 10140 2182
imp 10141 89
all 10142
imp 10143 89
+ 2187 10138
= 17 10145
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
imp 10144 10150
imp 10151 89
imp 10152 89
imp 10136 10153
imp 10154 89
imp 10155 89
imp 2164 10156
imp 10157 89
imp 10158 89
imp 248 10159
imp 10160 89
imp 10161 89
imp 232 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
all 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
* 889 1478
* 1229 891
+ 10177 10178
s 10179
+ 10180 1
= 10181 5015
imp 10182 89
all 10183
imp 10184 89
+ 5020 10179
= 127 10186
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
imp 10185 10191
imp 10192 89
* 891 1478
+ 889 10194
s 10195
+ 10196 1
= 10197 5030
imp 10198 89
all 10199
imp 10200 89
+ 5035 10195
= 17 10202
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
imp 10201 10207
imp 10208 89
imp 10209 89
imp 10193 10210
imp 10211 89
imp 10212 89
imp 5012 10213
imp 10214 89
imp 10215 89
imp 248 10216
imp 10217 89
imp 10218 89
imp 232 10219
imp 10220 89
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
= 169 1653
imp 10234 89
all 10235
imp 10236 89
imp 10237 827
all 10238
all 10239
imp 10240 89
imp 9982 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
= 250 2182
imp 10249 89
all 10250
imp 10251 89
+ 2187 112
= 17 10253
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
imp 10252 10258
imp 10259 89
= 169 1932
imp 10261 89
all 10262
imp 10263 89
imp 10264 10050
all 10265
all 10266
imp 10267 89
imp 10260 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
spec 10093 1409 10117
spec 10276 9797 10277
= 250 3219
imp 10279 89
all 10280
imp 10281 89
imp 10282 2262
all 10283
all 10284
all 10285
* 1231 1818
* 1478 889
+ 10287 10288
s 10289
+ 10290 1
s 1932
* 10292 112
s 10293
= 10291 10294
imp 10295 89
all 10296
imp 10297 89
* 1 10294
+ 10299 10289
= 127 10300
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
imp 10298 10305
imp 10306 89
* 889 1818
+ 1231 10308
s 10309
+ 10310 1
* 10292 5
s 10312
= 10311 10313
imp 10314 89
all 10315
imp 10316 89
* 1 10313
+ 10318 10309
= 17 10319
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
imp 10317 10324
imp 10325 89
imp 10326 89
imp 10307 10327
imp 10328 89
imp 10329 89
imp 10286 10330
imp 10331 89
imp 10332 89
imp 248 10333
imp 10334 89
imp 10335 89
imp 232 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
s 2039
= 250 10351
imp 10352 89
all 10353
imp 10354 89
imp 10355 2403
all 10356
all 10357
all 10358
* 1229 1816
* 1818 1231
+ 10360 10361
s 10362
+ 10363 1
s 2156
* 10365 112
s 10366
= 10364 10367
imp 10368 89
all 10369
imp 10370 89
* 1 10367
+ 10372 10362
= 127 10373
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
imp 10371 10378
imp 10379 89
* 1231 1816
+ 1229 10381
s 10382
+ 10383 1
* 10365 5
s 10385
= 10384 10386
imp 10387 89
all 10388
imp 10389 89
* 1 10386
+ 10391 10382
= 17 10392
imp 10393 89
all 10394
imp 10395 89
imp 10396 89
imp 10390 10397
imp 10398 89
imp 10399 89
imp 10380 10400
imp 10401 89
imp 10402 89
imp 10359 10403
imp 10404 89
imp 10405 89
imp 248 10406
imp 10407 89
imp 10408 89
imp 232 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
all 10421
imp 10422 89
= 262 225
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
imp 223 10428
imp 10429 89
= 884 264
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 261 10435
imp 10436 89
= 884 2234
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
imp 2233 10442
imp 10443 89
imp 10444 2258
imp 10445 89
imp 287 10446
imp 10437 10447
imp 10282 10448
all 10449
all 10450
all 10451
= 262 10300
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
imp 10298 10457
imp 10458 89
imp 10459 10327
imp 10460 89
imp 10461 89
imp 10452 10462
imp 10463 89
imp 10464 89
imp 248 10465
imp 10466 89
imp 10467 89
imp 10430 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
spec 10421 112 1635
= 2044 8230
imp 10481 89
all 10482
imp 10483 89
+ 8235 2042
= 288 10485
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
imp 10484 10490
imp 10491 89
imp 10492 2073
imp 10493 89
imp 287 10494
imp 8216 10495
imp 5008 10496
all 10497
all 10498
all 10499
* 5013 278
s 10501
= 10181 10502
imp 10503 89
all 10504
imp 10505 89
* 1 10502
+ 10507 10179
= 255 10508
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
imp 10506 10513
imp 10514 89
imp 10515 10210
imp 10516 89
imp 10517 89
imp 10500 10518
imp 10519 89
imp 10520 89
imp 248 10521
imp 10522 89
imp 10523 89
imp 8189 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
spec 10477 17 1635
= 217 9074
imp 10534 89
all 10535
imp 10536 89
+ 9079 51
= 278 10538
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
imp 10537 10543
imp 10544 89
= 112 241
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
imp 239 10550
imp 10551 89
* 249 262
s 10553
= 169 10554
imp 10555 89
all 10556
imp 10557 89
* 1 10554
+ 10559 17
= 290 10560
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
imp 10558 10565
imp 10566 89
* 295 262
s 10568
= 1822 10569
imp 10570 89
all 10571
imp 10572 89
* 1 10569
+ 10574 1820
= 290 10575
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
imp 10573 10580
imp 10581 89
= 255 1843
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
imp 1842 10587
imp 10588 89
imp 10589 89
imp 10582 10590
imp 10591 89
imp 9204 10592
imp 10567 10593
imp 2160 10594
all 10595
all 10596
all 10597
* 2165 127
s 10599
= 10124 10600
imp 10601 89
all 10602
imp 10603 89
* 1 10600
+ 10605 10122
= 278 10606
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
imp 10604 10611
imp 10612 89
= 112 10145
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
imp 10144 10618
imp 10619 89
imp 10620 89
imp 10613 10621
imp 10622 89
imp 10623 89
imp 10598 10624
imp 10625 89
imp 10626 89
imp 10552 10627
imp 10628 89
imp 10629 89
imp 10545 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
spec 10530 5 1635
spec 10633 1 1635
= 233 1979
imp 10638 89
all 10639
imp 10640 89
= 233 1860
imp 10642 89
all 10643
imp 10644 89
* 51 290
s 10646
= 7 10647
imp 10648 89
all 10649
imp 10650 89
* 1 10647
+ 10652 5
= 288 10653
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
imp 10651 10658
imp 10659 89
imp 10660 9099
imp 10645 10661
imp 10079 7793
imp 10237 10663
all 10664
spec 10665 0 1635
spec 10662 51 10666
spec 368 884 1635
mp 10641 10667 10668
mp 7972 10669 1635
mp 232 1635 10670
= 233 8176
imp 10672 89
all 10673
imp 10674 89
+ 8181 0
= 255 10676
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
imp 10675 10681
imp 10682 89
= 7 8058
imp 10684 89
all 10685
imp 10686 89
+ 8063 5
= 262 10688
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
imp 10687 10693
imp 10694 89
imp 10695 9161
imp 10645 10696
spec 10239 0 1635
spec 10697 0 10698
mp 10641 10699 10668
mp 10683 10700 1635
mp 248 1635 10701
= 17 1231
imp 10703 89
= 6265 1932
imp 10705 89
all 10706
imp 10707 89
= 6397 2156
imp 10709 89
all 10710
imp 10711 89
* 6396 891
s 10713
= 7 10714
imp 10715 89
all 10716
imp 10717 89
* 1 10714
+ 10719 5
= 889 10720
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
imp 10718 10725
imp 10726 89
= 7 8351
imp 10728 89
all 10729
imp 10730 89
+ 8356 5
= 290 10732
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
imp 10731 10737
imp 10738 89
imp 10727 10739
imp 10712 10740
* 1229 1
+ 1496 10742
= 169 3083
imp 10744 89
all 10745
imp 10746 89
* 168 889
s 10748
= 7 10749
imp 10750 89
all 10751
imp 10752 89
* 1 10749
+ 10754 5
= 1231 10755
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
imp 10753 10760
imp 10761 89
imp 10762 858
imp 10747 10763
all 10764
spec 10765 168 1635
spec 10741 10743 10766
= 6397 6
imp 10768 89
all 10769
imp 10770 89
imp 6531 10771
spec 175 168 1635
spec 10772 1231 10773
mp 2642 10774 1635
mp 10708 10767 10775
= 1957 8230
imp 10777 89
all 10778
imp 10779 89
+ 8235 1955
= 288 10781
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
imp 10780 10786
imp 10787 89
imp 10788 89
imp 8002 10789
= 703 1478
imp 10791 89
all 10792
imp 10793 89
* 702 891
s 10795
= 250 10796
imp 10797 89
all 10798
imp 10799 89
* 1 10796
+ 10801 112
= 889 10802
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
imp 10800 10807
imp 10808 89
= 7 8299
imp 10810 89
all 10811
imp 10812 89
+ 8304 5
= 884 10814
imp 10815 89
all 10816
imp 10817 89
imp 10818 89
imp 10813 10819
imp 10820 89
* 112 1816
+ 10822 1819
s 10823
+ 10824 1
= 10825 10714
imp 10826 89
all 10827
imp 10828 89
+ 10719 10823
= 889 10830
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
imp 10829 10835
imp 10836 89
+ 112 1835
s 10838
+ 10839 1
= 10840 8333
imp 10841 89
all 10842
imp 10843 89
+ 8338 10838
= 884 10845
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
imp 10844 10850
imp 10851 89
imp 10852 89
imp 10837 10853
imp 10854 89
imp 10821 10855
imp 10809 10856
imp 10794 10857
= 951 1818
imp 10859 89
all 10860
imp 10861 89
* 704 889
s 10863
= 169 10864
imp 10865 89
all 10866
imp 10867 89
* 1 10864
+ 10869 17
= 1231 10870
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
imp 10868 10875
imp 10876 89
= 7 8376
imp 10878 89
all 10879
imp 10880 89
+ 8381 5
= 891 10882
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
imp 10881 10887
imp 10888 89
* 6402 889
s 10890
= 2044 10891
imp 10892 89
all 10893
imp 10894 89
* 1 10891
+ 10896 2042
= 1231 10897
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
imp 10895 10902
imp 10903 89
= 2060 8406
imp 10905 89
all 10906
imp 10907 89
+ 8411 2058
= 891 10909
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
imp 10908 10914
imp 10915 89
imp 10916 89
imp 10904 10917
imp 10918 89
imp 10889 10919
imp 10877 10920
imp 10862 10921
all 10922
* 249 1231
s 10924
= 169 10925
imp 10926 89
all 10927
imp 10928 89
* 1 10925
+ 10930 17
= 1229 10931
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
imp 10929 10936
imp 10937 89
= 7 8443
imp 10939 89
all 10940
imp 10941 89
+ 8448 5
= 889 10943
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 10942 10948
imp 10949 89
* 295 1231
s 10951
= 2229 10952
imp 10953 89
all 10954
imp 10955 89
* 1 10952
+ 10957 2227
= 1229 10958
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
imp 10956 10963
imp 10964 89
= 2245 8470
imp 10966 89
all 10967
imp 10968 89
+ 8475 2243
= 889 10970
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 10969 10975
imp 10976 89
imp 10977 89
imp 10965 10978
imp 10979 89
imp 10950 10980
imp 10938 10981
imp 2223 10982
all 10983
all 10984
spec 10985 17 1635
spec 10923 5 10986
spec 10858 1 10987
mp 2642 10988 1635
all 10765
= 169 3219
imp 10991 89
all 10992
imp 10993 89
* 168 1231
s 10995
= 7 10996
imp 10997 89
all 10998
imp 10999 89
* 1 10996
+ 11001 5
= 1229 11002
imp 11003 89
all 11004
imp 11005 89
imp 11006 89
imp 11000 11007
imp 11008 89
imp 11009 10079
imp 10994 11010
all 11011
all 11012
= 703 2156
imp 11014 89
all 11015
imp 11016 89
= 7 10796
imp 11018 89
all 11019
imp 11020 89
+ 10801 5
= 889 11022
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
imp 11021 11027
imp 11028 89
imp 8327 11029
imp 11017 11030
imp 11013 11031
= 169 10351
imp 11033 89
all 11034
imp 11035 89
* 168 1229
s 11037
= 7 11038
imp 11039 89
all 11040
imp 11041 89
* 1 11038
+ 11043 5
= 1478 11044
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
imp 11042 11049
imp 11050 89
* 168 884
s 11052
= 7 11053
imp 11054 89
all 11055
imp 11056 89
* 1 11053
+ 11058 5
= 891 11059
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
imp 11057 11064
imp 11065 89
imp 11051 11066
imp 11036 11067
all 11068
all 11069
imp 858 10762
imp 10747 11071
imp 11070 11072
all 11073
* 168 1478
s 11075
= 7 11076
imp 11077 89
all 11078
imp 11079 89
* 1 11076
+ 11081 5
= 1818 11082
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
imp 11080 11087
imp 11088 89
* 168 891
s 11090
= 7 11091
imp 11092 89
all 11093
imp 11094 89
* 1 11091
+ 11096 5
= 889 11097
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 11095 11102
imp 11103 89
imp 11089 11104
imp 654 11105
all 11106
all 11107
imp 10079 11009
imp 866 11109
imp 11108 11110
all 11111
all 11112
* 168 1818
s 11114
= 7 11115
imp 11116 89
all 11117
imp 11118 89
* 1 11115
+ 11120 5
= 1816 11121
imp 11122 89
all 11123
imp 11124 89
imp 11125 89
imp 11119 11126
imp 11127 89
= 1231 662
imp 11129 89
all 11130
imp 11131 89
imp 11132 89
imp 660 11133
imp 11134 89
imp 11128 11135
imp 654 11136
all 11137
all 11138
= 891 772
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
imp 770 11144
imp 11145 89
imp 11146 11051
imp 866 11147
imp 11139 11148
all 11149
all 11150
all 11151
* 168 1816
s 11153
= 7 11154
imp 11155 89
all 11156
imp 11157 89
* 1 11154
+ 11159 5
= 2039 11160
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
imp 11158 11165
imp 11166 89
imp 11167 669
imp 654 11168
all 11169
all 11170
imp 873 11089
imp 866 11172
imp 11171 11173
all 11174
all 11175
all 11176
all 11177
= 2224 851
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
imp 849 11183
imp 11184 89
imp 11185 669
imp 654 11186
all 11187
all 11188
= 1816 662
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
imp 660 11194
imp 11195 89
imp 873 11196
imp 866 11197
imp 11189 11198
all 11199
all 11200
all 11201
all 11202
all 11203
spec 882 884 1635
spec 11204 288 11205
spec 11178 255 11206
spec 11152 278 11207
spec 11113 1653 11208
spec 11074 17 11209
spec 11032 5 11210
mp 10990 11211 1635
mp 1936 11212 1635
mp 271 11213 1635
mp 7987 10989 11214
imp 11066 669
imp 10747 11216
all 11217
all 11218
imp 11104 826
imp 10994 11220
all 11221
all 11222
* 702 278
s 11224
= 7 11225
imp 11226 89
all 11227
imp 11228 89
* 1 11225
+ 11230 5
= 255 11231
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
imp 11229 11236
imp 11237 89
imp 11238 10821
imp 11017 11239
imp 11223 11240
imp 11036 10763
all 11242
all 11243
imp 669 11066
imp 10747 11245
imp 11244 11246
all 11247
imp 654 11010
all 11249
all 11250
imp 826 11104
imp 866 11252
imp 11251 11253
all 11254
all 11255
= 891 662
imp 11257 89
all 11258
imp 11259 89
imp 11260 89
imp 660 11261
imp 11262 89
imp 11051 11263
imp 654 11264
all 11265
all 11266
= 288 772
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
imp 770 11272
imp 11273 89
imp 11274 10762
imp 866 11275
imp 11267 11276
all 11277
all 11278
all 11279
imp 11089 669
imp 654 11281
all 11282
all 11283
imp 873 11009
imp 866 11285
imp 11284 11286
all 11287
all 11288
all 11289
all 11290
= 1816 851
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
imp 849 11296
imp 11297 89
imp 11298 669
imp 654 11299
all 11300
all 11301
= 1478 662
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
imp 660 11307
imp 11308 89
imp 873 11309
imp 866 11310
imp 11302 11311
all 11312
all 11313
all 11314
all 11315
all 11316
spec 882 290 1635
spec 11317 262 11318
spec 11291 127 11319
spec 11280 112 11320
spec 11256 1653 11321
spec 11248 17 11322
spec 11241 1 11323
mp 11219 11324 1635
mp 1936 11325 1635
mp 287 11326 1635
mp 8657 11215 11327
mp 8002 1635 1635
intro 11329
intro 11330
mp 10790 11328 11331
intro 11332
dne 11333
mp 8002 10776 11334
mp 1953 1635 11335
= 7 8333
imp 11337 89
all 11338
imp 11339 89
+ 8338 5
= 884 11341
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
imp 11340 11346
imp 11347 89
* 6396 278
s 11349
= 7 11350
imp 11351 89
all 11352
imp 11353 89
* 1 11350
+ 11355 5
= 255 11356
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
imp 11354 11361
imp 11362 89
imp 11348 11363
imp 10712 11364
* 1 1478
+ 5 11366
spec 11218 168 1635
spec 11365 11367 11368
mp 10708 11369 10775
mp 10788 1635 1635
intro 11371
intro 11372
mp 10790 11328 11373
intro 11374
dne 11375
mp 10788 11370 11376
mp 1969 11336 11377
intro 11378
intro 11379
= 113 1229
imp 11381 89
all 11382
imp 11383 89
imp 5406 6531
imp 764 11385
spec 210 17 1635
spec 11386 1231 11387
= 703 6
imp 11389 89
all 11390
imp 11391 89
imp 11392 764
spec 400 17 1635
spec 11393 1231 11394
mp 1936 11395 1635
mp 11384 11388 11396
mp 10704 11397 1635
mp 2642 11380 11398
mp 1972 1635 11399
intro 11400
* 1818 17
+ 10822 11402
s 11403
+ 11404 1
s 6
* 11406 262
s 11407
= 11405 11408
imp 11409 89
all 11410
imp 11411 89
* 1 11408
+ 11413 11403
= 290 11414
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 11412 11419
imp 11420 89
+ 112 1817
s 11422
+ 11423 1
* 11406 278
s 11425
= 11424 11426
imp 11427 89
all 11428
imp 11429 89
* 1 11426
+ 11431 11422
= 255 11432
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
imp 11430 11437
imp 11438 89
imp 11439 89
imp 11421 11440
imp 11441 89
subst 3529 17 1231 1635 3531
+ 1835 11402
s 11444
+ 11445 1
* 10365 262
s 11447
= 11446 11448
imp 11449 89
all 11450
imp 11451 89
* 1 11448
+ 11453 11444
= 290 11454
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
imp 11452 11459
imp 11460 89
+ 5 1817
s 11462
+ 11463 1
* 10365 278
s 11465
= 11464 11466
imp 11467 89
all 11468
imp 11469 89
* 1 11466
+ 11471 11462
= 255 11472
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
imp 11470 11477
imp 11478 89
imp 11479 89
imp 11461 11480
imp 11481 89
* 1932 255
s 11483
= 169 11484
imp 11485 89
all 11486
imp 11487 89
* 1 11484
+ 11489 17
= 262 11490
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
imp 11488 11495
imp 11496 89
= 2877 11484
imp 11498 89
all 11499
imp 11500 89
+ 11489 1231
= 262 11502
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
imp 11501 11507
imp 11508 89
+ 1932 1
* 2156 262
s 11511
= 11510 11512
imp 11513 89
all 11514
imp 11515 89
* 1 11512
+ 11517 1229
= 290 11518
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
imp 11516 11523
imp 11524 89
= 7 11512
imp 11526 89
all 11527
imp 11528 89
+ 11517 5
= 290 11530
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
imp 11529 11535
imp 11536 89
= 1231 1
imp 11537 11538
imp 11525 11539
* 3083 290
s 11541
= 169 11542
imp 11543 89
all 11544
imp 11545 89
* 1 11542
+ 11547 17
= 288 11548
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
imp 11546 11553
imp 11554 89
= 7 11542
imp 11556 89
all 11557
imp 11558 89
+ 11547 5
= 288 11560
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 11559 11565
imp 11566 89
imp 11567 104
imp 11555 11568
all 11569
imp 8468 104
imp 8093 11571
all 11572
all 11573
= 891 605
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
imp 604 11579
imp 11580 89
= 891 280
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
imp 277 11586
imp 11587 89
imp 11588 104
imp 11581 11589
all 11590
all 11591
all 11592
spec 759 255 1635
spec 11593 278 11594
spec 11574 1231 11595
spec 11570 889 11596
spec 11540 5 11597
* 1932 884
s 11599
= 2877 11600
imp 11601 89
all 11602
imp 11603 89
* 1 11600
+ 11605 1231
= 891 11606
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
imp 11604 11611
imp 11612 89
= 11510 1932
imp 11614 89
all 11615
imp 11616 89
+ 2156 1
= 11618 2156
imp 11619 89
all 11620
imp 11621 89
* 2156 891
s 11623
= 7 11624
imp 11625 89
all 11626
imp 11627 89
* 1 11624
+ 11629 5
= 889 11630
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
imp 11628 11635
imp 11636 89
imp 11637 11537
imp 11622 11638
spec 10765 1231 1635
spec 11639 889 11640
spec 92 1653 1635
mp 11617 11641 11642
mp 11613 11643 1635
mp 11509 11598 11644
* 6 262
s 11646
= 250 11647
imp 11648 89
all 11649
imp 11650 89
* 1 11647
+ 11652 112
= 290 11653
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
imp 11651 11658
imp 11659 89
subst 11660 17 1231 1635 1635
mp 11497 11645 11661
+ 10360 1819
s 11663
+ 11664 1
= 11665 11448
imp 11666 89
all 11667
imp 11668 89
+ 11453 11663
= 290 11670
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
imp 11669 11675
imp 11676 89
+ 1229 1835
s 11678
+ 11679 1
= 11680 11466
imp 11681 89
all 11682
imp 11683 89
+ 11471 11678
= 255 11685
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
imp 11684 11690
imp 11691 89
imp 11692 89
imp 11677 11693
imp 11694 89
* 1932 127
s 11696
= 7 11697
imp 11698 89
all 11699
imp 11700 89
* 1 11697
+ 11702 5
= 278 11703
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
imp 11701 11708
imp 11709 89
= 2813 11697
imp 11711 89
all 11712
imp 11713 89
+ 11702 889
= 278 11715
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
imp 11714 11720
imp 11721 89
* 2156 278
s 11723
= 2877 11724
imp 11725 89
all 11726
imp 11727 89
* 1 11724
+ 11729 1231
= 255 11730
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
imp 11728 11735
imp 11736 89
= 7 11724
imp 11738 89
all 11739
imp 11740 89
+ 11729 5
= 255 11742
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
imp 11741 11747
imp 11748 89
= 889 1
imp 11749 11750
imp 11737 11751
* 3083 255
s 11753
= 169 11754
imp 11755 89
all 11756
imp 11757 89
* 1 11754
+ 11759 17
= 262 11760
imp 11761 89
all 11762
imp 11763 89
imp 11764 89
imp 11758 11765
imp 11766 89
= 7 11754
imp 11768 89
all 11769
imp 11770 89
+ 11759 5
= 262 11772
imp 11773 89
all 11774
imp 11775 89
imp 11776 89
imp 11771 11777
imp 11778 89
imp 11779 104
imp 11767 11780
all 11781
= 7 10554
imp 11783 89
all 11784
imp 11785 89
+ 10559 5
= 290 11787
imp 11788 89
all 11789
imp 11790 89
imp 11791 89
imp 11786 11792
imp 11793 89
imp 11794 104
imp 10567 11795
all 11796
all 11797
= 288 605
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
imp 604 11803
imp 11804 89
= 288 280
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
imp 277 11810
imp 11811 89
imp 11812 104
imp 11805 11813
all 11814
all 11815
all 11816
spec 759 127 1635
spec 11817 112 11818
spec 11798 1231 11819
spec 11782 891 11820
spec 11752 1 11821
* 1932 290
s 11823
= 2813 11824
imp 11825 89
all 11826
imp 11827 89
* 1 11824
+ 11829 889
= 288 11830
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
imp 11828 11835
imp 11836 89
* 2156 288
s 11838
= 7 11839
imp 11840 89
all 11841
imp 11842 89
* 1 11839
+ 11844 5
= 884 11845
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
imp 11843 11850
imp 11851 89
imp 11852 11749
imp 11622 11853
spec 11218 1231 1635
spec 11854 891 11855
mp 11617 11856 11642
mp 11837 11857 1635
mp 11722 11822 11858
* 6 278
s 11860
= 169 11861
imp 11862 89
all 11863
imp 11864 89
* 1 11861
+ 11866 17
= 255 11867
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
imp 11865 11872
imp 11873 89
subst 11874 17 1231 1635 1635
mp 11710 11859 11875
* 10292 127
s 11877
= 10311 11878
imp 11879 89
all 11880
imp 11881 89
* 1 11878
+ 11883 10309
= 278 11884
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
imp 11882 11889
imp 11890 89
* 10292 255
s 11892
= 10291 11893
imp 11894 89
all 11895
imp 11896 89
* 1 11893
+ 11898 10289
= 262 11899
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
imp 11897 11904
imp 11905 89
mp 11906 1635 1635
mp 11891 11907 1635
intro 11908
subst 11695 891 1 11876 11909
subst 11482 889 5 11662 11910
subst 11442 1231 17 11443 11911
mp 1972 1635 11912
intro 11913
mp 10704 11401 11914
intro 11915
dne 11916
intro 11917
intro 11918
intro 11919
gen 11920
gen 11921
gen 11922
mp 1978 1635 11923
mp 9966 1635 1635
mp 9982 11925 1635
intro 11926
mp 9985 11924 11927
intro 11928
mp 9988 10702 11929
intro 11930
mp 9991 10671 11931
intro 11932
mp 9994 10637 11933
intro 11934
mp 10635 10636 11935
intro 11936
mp 10532 10533 11937
intro 11938
mp 10479 10480 11939
intro 11940
intro 11941
mp 10240 1635 1635
intro 11943
intro 11944
mp 10242 1635 11945
intro 11946
dne 11947
mp 10240 11942 11948
intro 11949
mp 9982 1635 1635
intro 11951
intro 11952
mp 10242 1635 11953
intro 11954
dne 11955
mp 9982 11950 11956
intro 11957
mp 10243 11958 1635
mp 10423 1635 11959
intro 11960
gen 11961
mp 10245 1635 11962
intro 11963
dne 11964
mp 10350 1635 11965
intro 11966
gen 11967
mp 10248 10278 11968
intro 11969
dne 11970
intro 11971
mp 10025 1635 1635
intro 11973
intro 11974
mp 10027 1635 11975
intro 11976
dne 11977
mp 10025 11972 11978
intro 11979
mp 10018 1635 1635
intro 11981
intro 11982
mp 10027 1635 11983
intro 11984
dne 11985
mp 10018 11980 11986
intro 11987
mp 10028 11988 1635
mp 10233 1635 11989
intro 11990
gen 11991
mp 10030 1635 11992
intro 11993
dne 11994
mp 10176 1635 11995
intro 11996
gen 11997
mp 10033 10119 11998
intro 11999
dne 12000
intro 12001
mp 966 1635 1635
intro 12003
intro 12004
mp 968 1635 12005
intro 12006
dne 12007
mp 966 12002 12008
intro 12009
mp 950 1635 1635
intro 12011
intro 12012
mp 968 1635 12013
intro 12014
dne 12015
mp 950 12010 12016
intro 12017
mp 969 1635 1635
intro 12019
intro 12020
mp 971 1635 12021
intro 12022
dne 12023
mp 969 12018 12024
intro 12025
mp 932 1635 1635
intro 12027
intro 12028
mp 971 1635 12029
intro 12030
dne 12031
mp 932 12026 12032
intro 12033
mp 972 1635 1635
intro 12035
intro 12036
mp 974 1635 12037
intro 12038
dne 12039
mp 972 12034 12040
intro 12041
mp 974 1635 9004
intro 12043
dne 12044
mp 248 12042 12045
intro 12046
mp 975 1635 1635
intro 12048
intro 12049
mp 977 1635 12050
intro 12051
dne 12052
mp 975 12047 12053
intro 12054
mp 977 1635 9020
intro 12056
dne 12057
mp 232 12055 12058
intro 12059
mp 978 12060 1635
mp 10006 1635 12061
intro 12062
gen 12063
mp 980 1635 12064
intro 12065
dne 12066
mp 9949 1635 12067
intro 12068
gen 12069
mp 983 1635 12070
intro 12071
dne 12072
mp 9892 1635 12073
intro 12074
gen 12075
mp 986 1635 12076
intro 12077
dne 12078
mp 9835 1635 12079
intro 12080
gen 12081
mp 989 1635 12082
intro 12083
dne 12084
intro 12085
gen 12086
gen 12087
gen 12088
gen 12089
gen 12090
mp 1069 9795 12091
intro 12092
imp 11794 89
all 12094
imp 858 89
all 12096
imp 12097 89
= 884 465
imp 12099 89
all 12100
imp 12101 89
imp 12102 89
imp 454 12103
imp 12104 89
imp 12105 89
all 12106
imp 12107 89
all 12108
spec 482 255 1635
spec 12109 278 12110
spec 12098 5 12111
* 702 290
s 12113
= 7 12114
imp 12115 89
all 12116
imp 12117 89
* 1 12114
+ 12119 5
= 288 12120
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
imp 12118 12125
imp 12126 89
= 169 530
imp 12128 89
all 12129
imp 12130 89
* 1 530
+ 12132 17
= 255 12133
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
imp 12131 12138
imp 12139 89
= 7 530
imp 12141 89
all 12142
imp 12143 89
+ 12132 5
= 255 12145
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
imp 12144 12150
imp 12151 89
* 702 255
s 12153
= 169 12154
imp 12155 89
all 12156
imp 12157 89
* 1 12154
+ 12159 17
= 262 12160
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
imp 12158 12165
imp 12166 89
= 7 12154
imp 12168 89
all 12169
imp 12170 89
+ 12159 5
= 262 12172
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
imp 12171 12177
imp 12178 89
imp 12179 104
imp 12167 12180
* 704 262
s 12182
= 169 12183
imp 12184 89
all 12185
imp 12186 89
* 1 12183
+ 12188 17
= 290 12189
imp 12190 89
all 12191
imp 12192 89
imp 12193 89
imp 12187 12194
imp 12195 89
= 7 12183
imp 12197 89
all 12198
imp 12199 89
+ 12188 5
= 290 12201
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
imp 12200 12206
imp 12207 89
imp 12208 104
imp 12196 12209
all 12210
spec 8661 17 8682
spec 12211 1 12212
spec 12181 5 12213
= 250 127
imp 12215 89
all 12216
imp 12217 89
= 703 278
imp 12219 89
all 12220
imp 12221 89
imp 12127 12179
imp 12222 12223
imp 10079 826
imp 811 12225
all 12226
spec 12227 17 1635
spec 12224 1 12228
mp 12218 12229 1635
mp 11794 12230 1635
mp 12152 12214 12231
mp 12140 12232 1635
subst 12127 1 5 12233 1635
mp 10567 1635 12234
intro 12235
gen 12236
mp 12095 12112 12237
intro 12238
dne 12239
intro 12240
intro 12241
intro 12242
gen 12243
gen 12244
gen 12245
gen 12246
gen 12247
gen 12248
gen 12249
mp 883 12093 12250
intro 12251
imp 510 416
imp 377 12253
all 12254
= 6653 5
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
imp 12255 12260
imp 12261 89
imp 12262 89
imp 377 12263
imp 12264 89
imp 12265 89
all 12266
+ 255 112
+ 12268 1
= 12269 5
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
imp 419 12274
imp 12275 89
imp 12276 89
imp 377 12277
imp 12278 89
imp 12279 89
all 12280
imp 12281 89
spec 429 113 1635
spec 12282 5 12283
= 703 3977
imp 12285 89
all 12286
imp 12287 89
+ 3982 127
= 17 12289
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
imp 12288 12294
imp 12295 89
= 169 262
imp 12297 89
all 12298
imp 12299 89
imp 12300 10050
all 12301
all 12302
imp 12303 89
imp 12296 12304
imp 12305 89
imp 12306 89
all 12307
imp 12308 89
imp 12309 89
all 12310
imp 12311 89
imp 826 779
imp 811 12313
all 12314
all 12315
imp 12316 89
all 12317
= 8 278
imp 12319 89
all 12320
imp 12321 89
imp 12322 416
imp 377 12323
all 12324
imp 858 779
imp 12300 12326
all 12327
all 12328
imp 12329 89
all 12330
imp 12331 89
imp 6016 12332
imp 12325 12333
imp 377 12334
imp 10079 779
imp 654 12336
all 12337
all 12338
imp 12339 89
all 12340
imp 12341 89
imp 6063 12342
imp 419 12343
imp 377 12344
all 12345
imp 11263 779
imp 654 12347
all 12348
all 12349
imp 12350 89
all 12351
imp 12352 89
imp 3295 12353
imp 419 12354
imp 377 12355
all 12356
all 12357
spec 792 127 1635
spec 12358 112 12359
spec 12346 17 12360
spec 12335 1 12361
mp 377 12362 1635
mp 12255 12363 1635
= 6007 6652
imp 12365 89
all 12366
imp 12367 89
= 6012 12268
imp 12369 89
all 12370
imp 12371 89
imp 12273 6016
imp 12372 12373
= 3286 17
imp 12375 89
all 12376
imp 12377 89
imp 108 6063
imp 12378 12379
all 12380
spec 125 127 1635
spec 12381 6640 12382
spec 12374 1 12383
= 6640 6640
spec 12366 5 1635
refl 6640
law 12387
mp 12385 12386 12388
intro 12389
mp 12368 12384 12390
mp 12259 12391 1635
mp 6011 12364 12392
* 933 5
s 12394
= 951 12395
imp 12396 89
all 12397
imp 12398 89
* 1 12395
+ 12400 278
= 17 12401
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
imp 12399 12406
imp 12407 89
= 169 290
imp 12409 89
all 12410
imp 12411 89
imp 12412 10080
all 12413
all 12414
imp 12415 89
imp 12408 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
= 703 3962
imp 12425 89
all 12426
imp 12427 89
+ 3967 127
= 5 12429
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
imp 12428 12434
imp 12435 89
= 127 7786
imp 12437 89
all 12438
imp 12439 89
imp 12440 89
imp 7784 12441
imp 12442 89
= 112 7786
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
imp 7784 12448
imp 12449 89
imp 12443 12450
imp 12300 12451
all 12452
all 12453
imp 12454 89
imp 12436 12455
imp 12456 89
imp 12457 89
all 12458
imp 12322 562
imp 377 12460
all 12461
= 8 255
imp 12463 89
all 12464
imp 12465 89
imp 12466 640
imp 377 12467
all 12468
* 933 127
s 12470
= 169 12471
imp 12472 89
all 12473
imp 12474 89
* 1 12471
+ 12476 17
= 5 12477
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
imp 12475 12482
imp 12483 89
= 278 662
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
imp 660 12489
imp 12490 89
imp 12491 676
imp 12412 12492
all 12493
all 12494
imp 12495 89
imp 12484 12496
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
imp 412 12501
imp 12469 12502
imp 636 12503
imp 412 514
imp 377 12505
all 12506
= 5 12133
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
imp 12131 12512
imp 12513 89
= 255 819
imp 12515 89
all 12516
imp 12517 89
imp 12518 89
imp 817 12519
imp 12520 89
= 112 819
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
imp 817 12526
imp 12527 89
imp 12521 12528
imp 654 12529
all 12530
all 12531
imp 12532 89
imp 12514 12533
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
imp 510 12538
imp 12507 12539
imp 506 12540
all 12541
spec 692 1 1635
spec 691 5 12543
spec 12542 112 12544
spec 12504 17 12545
mp 373 12546 1635
mp 12462 12547 1635
= 12269 17
imp 12549 89
all 12550
imp 12551 89
= 113 12268
imp 12553 89
all 12554
imp 12555 89
+ 262 127
= 128 12557
imp 12558 89
all 12559
imp 12560 89
+ 12557 1
= 12562 5
imp 12563 89
all 12564
imp 12565 89
imp 12566 764
imp 12561 12567
= 6007 17
imp 12569 89
all 12570
imp 12571 89
imp 108 6011
imp 12572 12573
all 12574
spec 125 17 1635
spec 12575 6652 12576
spec 12568 5 12577
+ 17 278
= 12579 6652
spec 12554 278 1635
+ 1 112
= 113 12582
spec 15 17 1635
spec 12583 278 12584
mp 12580 12581 12585
intro 12586
mp 12556 12578 12587
mp 12552 12588 1635
mp 117 12548 12589
= 934 953
imp 12591 89
all 12592
imp 12593 89
+ 958 255
= 17 12595
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
imp 12594 12600
imp 12601 89
= 169 288
imp 12603 89
all 12604
imp 12605 89
imp 11066 472
imp 12606 12607
all 12608
all 12609
imp 12610 89
imp 12602 12611
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
spec 12617 1 1635
imp 858 12450
imp 12300 12621
all 12622
all 12623
imp 12624 89
imp 12436 12625
imp 12626 89
spec 12419 17 1635
mp 12436 1635 1635
= 278 8221
imp 12630 89
all 12631
imp 12632 89
imp 12633 89
imp 8220 12634
imp 12635 89
= 127 8221
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
imp 8220 12641
imp 12642 89
imp 12636 12643
imp 3956 12644
= 278 819
imp 12646 89
all 12647
imp 12648 89
imp 12649 89
imp 817 12650
imp 12651 89
imp 12521 12652
imp 12606 12653
all 12654
spec 12655 5 1635
spec 12645 1 12656
mp 12300 12657 1635
imp 8468 12636
imp 3956 12659
imp 11066 12521
imp 12606 12661
all 12662
spec 12663 5 1635
spec 12660 1 12664
mp 12300 12665 1635
mp 858 12666 1635
mp 12443 12658 12667
intro 12668
intro 12669
gen 12670
gen 12671
mp 12624 12629 12672
intro 12673
mp 12627 12628 12674
intro 12675
mp 12421 12620 12676
intro 12677
intro 12678
mp 12454 1635 1635
intro 12680
intro 12681
mp 12456 1635 12682
intro 12683
dne 12684
mp 12454 12679 12685
intro 12686
intro 12629
intro 12688
mp 12456 1635 12689
intro 12690
dne 12691
mp 12436 12687 12692
intro 12693
mp 12457 12694 1635
mp 12619 1635 12695
intro 12696
gen 12697
mp 12459 12590 12698
intro 12699
dne 12700
mp 12424 1635 12701
intro 12702
gen 12703
mp 12318 12393 12704
intro 12705
dne 12706
intro 12707
mp 12259 1635 1635
intro 12709
intro 12710
mp 12261 1635 12711
intro 12712
dne 12713
mp 12259 12708 12714
intro 12715
mp 12255 1635 1635
intro 12717
intro 12718
mp 12261 1635 12719
intro 12720
dne 12721
mp 12255 12716 12722
intro 12723
mp 12262 1635 1635
intro 12725
intro 12726
mp 12264 1635 12727
intro 12728
dne 12729
mp 12262 12724 12730
intro 12731
mp 377 1635 1635
intro 12733
intro 12734
mp 12264 1635 12735
intro 12736
dne 12737
mp 377 12732 12738
intro 12739
mp 12265 12740 1635
mp 12312 1635 12741
intro 12742
gen 12743
mp 12267 12284 12744
intro 12745
dne 12746
gen 12747
gen 12748
gen 12749
gen 12750
mp 843 12252 12751
intro 12752
= 169 127
imp 12754 89
all 12755
imp 12756 89
imp 826 12450
imp 12757 12758
all 12759
all 12760
imp 12761 89
all 12762
imp 12763 89
imp 412 12764
all 12765
spec 12765 5 1635
mp 6625 12767 6666
intro 12768
= 169 702
imp 12770 89
all 12771
imp 12772 89
imp 12773 12758
all 12774
all 12775
imp 12776 89
all 12777
imp 12778 89
imp 569 12779
imp 12765 12780
all 12781
= 2 17
imp 12783 89
all 12784
imp 12785 89
= 169 0
imp 12787 89
all 12788
imp 12789 89
imp 12790 780
all 12791
all 12792
imp 12793 89
all 12794
imp 12795 89
imp 12786 12796
ind 12765
= 0 465
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
imp 454 12803
imp 12804 89
imp 7793 12805
imp 12790 12806
all 12807
all 12808
spec 12794 0 1635
= 169 17
imp 12811 89
all 12812
imp 12813 89
spec 181 5 1635
imp 97 1610
imp 254 12816
spec 6534 0 6536
spec 12817 5 12818
mp 12790 12819 1635
spec 97 5 1635
mp 12786 12820 12821
mp 12814 12815 12822
intro 12823
dne 12824
intro 12825
intro 12826
gen 12827
gen 12828
mp 12809 12810 12829
intro 12830
intro 12831
mp 12797 12798 12832
mp 412 1635 1635
= 169 704
imp 12835 89
all 12836
imp 12837 89
imp 858 676
imp 12838 12839
all 12840
all 12841
imp 12842 89
all 12843
imp 12844 89
imp 8228 89
all 12846
imp 826 89
all 12848
imp 12849 89
= 288 465
imp 12851 89
all 12852
imp 12853 89
imp 12854 89
imp 454 12855
imp 12856 89
imp 12857 89
all 12858
imp 12859 89
all 12860
spec 482 278 1635
spec 12861 127 12862
spec 12850 5 12863
= 169 933
imp 12865 89
all 12866
imp 12867 89
imp 10079 12528
imp 12868 12869
all 12870
all 12871
imp 12872 89
all 12873
imp 12874 89
= 169 11225
imp 12876 89
all 12877
imp 12878 89
+ 11230 17
= 5 12880
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
imp 12879 12885
imp 12886 89
imp 12652 12528
imp 811 12888
all 12889
all 12890
imp 12891 89
imp 12887 12892
imp 12893 89
imp 12894 89
all 12895
= 59 255
imp 12897 89
all 12898
imp 12899 89
imp 12322 12900
imp 377 12901
all 12902
* 704 255
s 12904
= 169 12905
imp 12906 89
all 12907
imp 12908 89
* 1 12905
+ 12910 17
= 5 12911
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
imp 12909 12916
imp 12917 89
= 255 851
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
imp 849 12923
imp 12924 89
= 112 851
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
imp 849 12930
imp 12931 89
imp 12925 12932
imp 12300 12933
all 12934
all 12935
imp 12936 89
imp 12918 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 12322 12942
imp 12903 12943
imp 7337 12944
= 233 255
imp 12946 89
all 12947
imp 12948 89
= 59 262
imp 12950 89
all 12951
imp 12952 89
imp 412 12953
imp 377 12954
all 12955
= 5 10560
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
imp 10558 12961
imp 12962 89
= 262 10072
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
imp 10070 12968
imp 12969 89
= 112 10072
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
imp 10070 12975
imp 12976 89
imp 12970 12977
imp 654 12978
all 12979
all 12980
imp 12981 89
imp 12963 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
imp 12466 12987
imp 12956 12988
imp 12949 12989
all 12990
= 290 662
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
imp 660 12996
imp 12997 89
imp 12998 676
imp 654 12999
all 13000
all 13001
imp 13002 89
imp 650 13003
imp 13004 89
imp 13005 89
all 13006
imp 13007 89
imp 412 13008
imp 643 13009
imp 636 13010
all 13011
all 13012
spec 692 5 1635
spec 13013 112 13014
spec 12991 17 13015
spec 12945 1 13016
mp 506 13017 1635
= 8 262
imp 13019 89
all 13020
imp 13021 89
imp 13022 12900
imp 377 13023
spec 13024 1 1635
mp 377 13025 1635
= 128 255
imp 13027 89
all 13028
imp 13029 89
= 25 278
imp 13031 89
all 13032
imp 13033 89
imp 6011 108
imp 13034 13035
spec 124 112 3550
spec 13036 278 13037
mp 510 13038 1635
mp 13030 13039 1635
mp 12466 13026 13040
intro 13041
intro 13042
gen 13043
mp 517 13018 13044
= 3286 127
imp 13046 89
all 13047
imp 13048 89
= 25 290
imp 13050 89
all 13051
imp 13052 89
imp 3295 108
imp 13053 13054
spec 124 255 3550
spec 13055 112 13056
= 8 290
imp 13058 89
all 13059
imp 13060 89
imp 8327 13061
= 8 288
imp 13063 89
all 13064
imp 13065 89
imp 858 13066
all 13067
= 8 884
imp 13069 89
all 13070
imp 13071 89
imp 12105 13072
all 13073
all 13074
spec 697 255 1635
spec 13075 278 13076
spec 13068 17 13077
spec 13062 1 13078
mp 8228 13079 1635
mp 13022 13057 13080
mp 13049 13081 1635
mp 510 13045 13082
= 169 935
imp 13084 89
all 13085
imp 13086 89
imp 11066 12932
imp 13087 13088
all 13089
all 13090
imp 13091 89
all 13092
imp 13093 89
spec 13092 1 1635
= 5 278
imp 13096 89
= 250 262
imp 13098 89
all 13099
imp 13100 89
= 255 8650
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
imp 8649 13106
imp 13107 89
= 127 8650
imp 13109 89
all 13110
imp 13111 89
imp 13112 89
imp 8649 13113
imp 13114 89
imp 13108 13115
imp 13101 13116
= 278 10072
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
imp 10070 13122
imp 13123 89
imp 12970 13124
imp 12412 13125
all 13126
spec 13127 5 1635
spec 13117 1 13128
mp 811 13129 1635
= 7 7974
imp 13131 89
all 13132
imp 13133 89
+ 7979 5
= 891 13135
imp 13136 89
all 13137
imp 13138 89
imp 13139 89
imp 13134 13140
imp 13141 89
imp 13142 13108
imp 13101 13143
imp 11104 12970
imp 12412 13145
all 13146
spec 13147 5 1635
spec 13144 1 13148
mp 811 13149 1635
mp 10079 13150 1635
mp 12652 13130 13151
intro 13152
= 25 255
imp 13154 89
all 13155
imp 13156 89
imp 1462 1610
imp 121 13158
spec 210 5 1635
spec 13159 278 13160
= 250 6
imp 13162 89
all 13163
imp 13164 89
imp 13165 121
spec 400 5 1635
spec 13166 278 13167
mp 12868 13168 1635
mp 13157 13161 13169
mp 13097 13170 1635
mp 811 13153 13171
mp 12528 1635 13172
intro 13173
* 6 290
s 13175
= 169 13176
imp 13177 89
all 13178
imp 13179 89
* 1 13176
+ 13181 17
= 127 13182
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
imp 13180 13187
imp 13188 89
subst 4346 5 278 1635 4470
* 933 288
s 13191
= 7 13192
imp 13193 89
all 13194
imp 13195 89
* 1 13192
+ 13197 5
= 884 13198
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
imp 13196 13203
imp 13204 89
* 935 290
s 13206
= 7 13207
imp 13208 89
all 13209
imp 13210 89
* 1 13207
+ 13212 5
= 127 13213
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
imp 13211 13218
imp 13219 89
= 703 13192
imp 13221 89
all 13222
imp 13223 89
+ 13197 127
= 884 13225
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
imp 13224 13230
imp 13231 89
* 935 884
s 13233
= 951 13234
imp 13235 89
all 13236
imp 13237 89
* 1 13234
+ 13239 278
= 891 13240
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
imp 13238 13245
imp 13246 89
= 7 13234
imp 13248 89
all 13249
imp 13250 89
+ 13239 5
= 891 13252
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
imp 13251 13257
imp 13258 89
imp 13259 3574
imp 13247 13260
* 1409 891
s 13262
= 169 13263
imp 13264 89
all 13265
imp 13266 89
* 1 13263
+ 13268 17
= 889 13269
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
imp 13267 13274
imp 13275 89
= 7 13263
imp 13277 89
all 13278
imp 13279 89
+ 13268 5
= 889 13281
imp 13282 89
all 13283
imp 13284 89
imp 13285 89
imp 13280 13286
imp 13287 89
imp 13288 104
imp 13276 13289
all 13290
* 249 889
s 13292
= 169 13293
imp 13294 89
all 13295
imp 13296 89
* 1 13293
+ 13298 17
= 1231 13299
imp 13300 89
all 13301
imp 13302 89
imp 13303 89
imp 13297 13304
imp 13305 89
= 7 13293
imp 13307 89
all 13308
imp 13309 89
+ 13298 5
= 1231 13311
imp 13312 89
all 13313
imp 13314 89
imp 13315 89
imp 13310 13316
imp 13317 89
imp 13318 104
imp 13306 13319
all 13320
all 13321
= 1229 605
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
imp 604 13327
imp 13328 89
= 1229 280
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
imp 277 13334
imp 13335 89
imp 13336 104
imp 13329 13337
all 13338
all 13339
all 13340
spec 759 288 1635
spec 13341 290 13342
spec 13322 278 13343
spec 13291 112 13344
spec 13261 1 13345
mp 13232 13346 1635
mp 13205 13347 1635
subst 13220 112 1 13348 1635
intro 13349
* 6 884
s 13351
= 169 13352
imp 13353 89
all 13354
imp 13355 89
* 1 13352
+ 13357 17
= 891 13358
imp 13359 89
all 13360
imp 13361 89
imp 13362 89
imp 13356 13363
imp 13364 89
subst 3572 278 5 13190 4025
subst 13365 5 278 13366 1635
mp 13205 13350 13367
subst 13189 278 5 13190 13368
mp 12528 1635 13369
intro 13370
mp 13097 13174 13371
intro 13372
dne 13373
intro 13374
intro 13375
gen 13376
gen 13377
mp 12872 13095 13378
intro 13379
intro 13380
mp 12891 1635 1635
intro 13382
intro 13383
mp 12893 1635 13384
intro 13385
dne 13386
mp 12891 13381 13387
intro 13388
mp 12887 1635 1635
intro 13390
intro 13391
mp 12893 1635 13392
intro 13393
dne 13394
mp 12887 13389 13395
intro 13396
mp 12894 13397 1635
mp 13094 1635 13398
intro 13399
gen 13400
mp 12896 13083 13401
intro 13402
dne 13403
mp 12875 1635 13404
intro 13405
gen 13406
mp 12847 12864 13407
intro 13408
dne 13409
mp 12845 1635 13410
intro 13411
gen 13412
mp 12763 12834 13413
intro 13414
dne 13415
intro 13416
spec 3549 17 3551
mp 102 13418 3553
mp 569 13419 1635
mp 412 13417 13420
intro 13421
intro 13422
gen 13423
mp 12782 12833 13424
mp 12766 12769 13425
intro 13426
intro 13427
intro 13428
gen 13429
gen 13430
gen 13431
gen 13432
mp 793 12753 13433
intro 13434
+ 613 5
= 13436 278
imp 13437 89
all 13438
imp 13439 89
imp 13440 89
imp 277 13441
imp 13442 89
+ 613 17
= 13444 278
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
imp 604 13449
imp 13450 89
= 250 11225
imp 13452 89
all 13453
imp 13454 89
* 11225 1
+ 13456 112
= 13457 255
imp 13458 89
all 13459
imp 13460 89
imp 13461 89
imp 13455 13462
imp 13463 89
+ 13456 5
= 13465 255
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
imp 11229 13470
imp 13471 89
imp 13472 1461
imp 13464 13473
* 12905 1
+ 13475 17
= 13476 262
imp 13477 89
all 13478
imp 13479 89
imp 13480 89
imp 12909 13481
imp 13482 89
= 7 12905
imp 13484 89
all 13485
imp 13486 89
+ 13475 5
= 13488 262
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
imp 13487 13493
imp 13494 89
imp 13495 104
imp 13483 13496
all 13497
= 728 290
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
imp 727 13503
imp 13504 89
= 436 290
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
imp 434 13510
imp 13511 89
imp 13512 104
imp 13505 13513
all 13514
all 13515
spec 747 127 1635
spec 13516 449 13517
spec 13498 5 13518
spec 13474 1 13519
imp 11238 13472
* 656 1
+ 13522 5
= 13523 262
imp 13524 89
all 13525
imp 13526 89
imp 13527 89
imp 660 13528
imp 13529 89
imp 669 13530
all 13531
= 290 465
imp 13533 89
all 13534
imp 13535 89
imp 13536 89
imp 454 13537
imp 13538 89
= 456 290
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
imp 454 13544
imp 13545 89
imp 13539 13546
all 13547
all 13548
spec 752 127 1635
spec 13549 112 13550
spec 13532 17 13551
spec 13521 5 13552
mp 612 13553 1635
mp 13451 13520 13554
spec 13521 1 13552
mp 287 13556 1635
mp 13443 13555 13557
intro 13558
intro 13559
gen 13560
gen 13561
gen 13562
gen 13563
gen 13564
mp 760 13435 13565
intro 13566
mp 454 1635 1635
intro 13568
intro 13569
mp 471 1635 13570
intro 13571
dne 13572
mp 454 1635 13573
mp 469 1635 1635
intro 13575
intro 13576
mp 471 1635 13577
intro 13578
dne 13579
spec 13446 1 1635
* 273 5
+ 13582 17
= 13583 1
subst 4034 127 465 1635 4042
= 13583 42
= 613 279
spec 66 450 1635
spec 13587 1 13588
refl 456
law 13590
subst 13586 455 464 13589 13591
subst 13584 465 127 13585 13592
mp 457 13581 13593
intro 13594
mp 13448 1635 13595
intro 13596
gen 13597
mp 468 13580 13598
intro 13599
dne 13600
mp 460 13574 13601
intro 13602
intro 13603
gen 13604
gen 13605
gen 13606
gen 13607
mp 753 13567 13608
intro 13609
imp 714 89
all 13611
= 112 17
+ 709 17
= 710 13614
+ 1 127
= 13616 12582
= 127 112
imp 13617 13618
+ 1 278
= 13620 13
imp 13621 3573
all 13622
spec 46 112 1635
spec 13623 17 13624
spec 13619 709 13625
* 704 17
+ 13627 127
= 13628 1
* 704 1
+ 13630 112
+ 13627 112
= 13631 13632
imp 412 1461
imp 121 13634
spec 214 5 1635
spec 13635 1 13636
= 250 704
imp 13638 89
all 13639
imp 13640 89
= 703 933
imp 13642 89
all 13643
imp 13644 89
+ 3976 112
= 13646 255
+ 13630 127
= 13648 255
imp 13649 204
imp 13647 13650
imp 13645 13651
= 951 935
imp 13653 89
all 13654
imp 13655 89
+ 12394 127
= 13657 262
* 933 1
+ 13659 278
= 13660 262
imp 13661 204
imp 13658 13662
imp 13656 13663
all 13664
= 934 1409
imp 13666 89
all 13667
imp 13668 89
+ 952 278
= 13670 290
* 935 1
+ 13672 17
= 13673 290
imp 13674 204
imp 13671 13675
imp 13669 13676
all 13677
all 13678
= 703 1273
imp 13680 89
all 13681
imp 13682 89
+ 6691 112
= 13684 288
* 1409 1
+ 13686 17
= 13687 288
imp 13688 204
imp 13685 13689
imp 13683 13690
all 13691
all 13692
all 13693
= 710 884
= 713 884
imp 13696 204
imp 13695 13697
imp 708 13698
all 13699
all 13700
all 13701
all 13702
spec 722 278 1635
spec 13703 127 13704
spec 13694 17 13705
spec 13679 112 13706
spec 13665 1 13707
spec 13652 5 13708
mp 13641 13709 1635
mp 714 13710 1635
mp 711 13711 1635
mp 108 13637 13712
= 13628 255
= 13631 255
imp 13715 412
imp 13714 13716
imp 1652 13717
= 934 935
imp 13719 89
all 13720
imp 13721 89
+ 12394 278
= 13723 262
+ 13659 127
= 13725 262
imp 13726 204
imp 13724 13727
imp 13722 13728
all 13729
+ 952 255
= 13731 290
imp 13732 13675
imp 3305 13733
all 13734
all 13735
spec 13694 112 13705
spec 13736 17 13737
spec 13730 5 13738
spec 13718 1 13739
mp 708 13740 1635
mp 711 13741 1635
mp 714 13742 1635
mp 204 13713 13743
subst 4346 5 1 13744 4470
subst 4527 1 5 13745 4535
refl 13614
law 13747
subst 13633 5 1 13746 13748
= 1 13646
refl 713
law 13751
subst 13750 713 278 1635 13752
subst 3729 713 13614 13749 13753
subst 13629 278 13614 13754 1635
mp 13615 13626 13755
mp 13613 1635 13756
intro 13757
gen 13758
mp 13612 1635 13759
intro 13760
dne 13761
mp 37 1635 13762
intro 13763
gen 13764
mp 731 1635 13765
intro 13766
dne 13767
intro 13768
mp 739 1635 1635
intro 13770
intro 13771
mp 741 1635 13772
intro 13773
dne 13774
mp 739 13769 13775
intro 13776
mp 434 1635 1635
intro 13778
intro 13779
mp 741 1635 13780
intro 13781
dne 13782
mp 434 13777 13783
intro 13784
mp 742 13785 1635
intro 13786
mp 732 1635 1635
intro 13788
intro 13789
mp 734 1635 13790
intro 13791
dne 13792
mp 732 13787 13793
intro 13794
mp 727 1635 1635
intro 13796
intro 13797
mp 734 1635 13798
intro 13799
dne 13800
mp 727 13795 13801
intro 13802
mp 735 13803 1635
intro 13804
intro 13805
gen 13806
gen 13807
gen 13808
gen 13809
mp 748 13610 13810
intro 13811
s 13628
+ 13813 1
= 13814 13628
imp 13815 89
all 13816
imp 13817 89
spec 181 710 1635
+ 13646 1
= 13820 13628
imp 13821 89
all 13822
imp 13823 89
= 13814 13646
imp 13825 89
all 13826
imp 13827 89
* 933 112
+ 13829 278
s 13830
+ 13831 1
* 933 17
+ 13833 127
= 13832 13834
imp 13835 89
all 13836
imp 13837 89
+ 13834 1
= 13839 5
imp 13840 89
all 13841
imp 13842 89
= 13832 5
imp 13844 89
all 13845
imp 13846 89
imp 13843 13847
imp 13838 13848
* 935 127
+ 13850 255
s 13851
+ 13852 1
= 13853 17
imp 13854 89
all 13855
imp 13856 89
= 13853 5
imp 13858 89
all 13859
imp 13860 89
imp 108 13861
imp 13857 13862
all 13863
s 710
spec 125 13865 1635
spec 13864 713 13866
spec 13849 710 13867
+ 13627 704
+ 13869 1
= 13870 13646
imp 13871 89
all 13872
imp 13873 89
= 13814 13869
imp 13875 89
all 13876
imp 13877 89
+ 13829 933
= 13832 13879
imp 13880 89
all 13881
imp 13882 89
+ 13879 1
= 13884 5
imp 13885 89
all 13886
imp 13887 89
imp 13888 13847
imp 13883 13889
+ 709 702
spec 13864 13891 13866
spec 13890 713 13892
+ 13627 702
+ 13894 1
= 13895 13869
imp 13896 89
all 13897
imp 13898 89
= 13814 13894
imp 13900 89
all 13901
imp 13902 89
+ 13829 704
= 13832 13904
imp 13905 89
all 13906
imp 13907 89
+ 13904 1
= 13909 5
imp 13910 89
all 13911
imp 13912 89
imp 13913 13847
imp 13908 13914
+ 709 249
spec 13864 13916 13866
spec 13915 13891 13917
= 13865 13916
= 13813 1
imp 13920 13847
spec 110 13865 1635
spec 13921 13916 13922
= 1 13894
addS 709 112
law 13925
refl 13916
law 13927
subst 13924 13916 13865 13926 13928
mp 13919 13923 13929
mp 13903 13918 13930
+ 13627 1
= 13932 13627
imp 13933 89
all 13934
imp 13935 89
+ 13829 1
= 13937 13829
imp 13938 89
all 13939
imp 13940 89
+ 13829 5
= 13909 13942
imp 13943 89
all 13944
imp 13945 89
imp 2636 13946
imp 13941 13947
+ 13850 1
= 13949 13850
imp 13950 89
all 13951
imp 13952 89
+ 13850 17
+ 13954 1
+ 13850 5
= 13955 13956
imp 13957 89
all 13958
imp 13959 89
imp 108 13960
imp 13953 13961
all 13962
* 1409 278
+ 13964 1
= 13965 112
imp 13966 89
all 13967
imp 13968 89
+ 13964 17
+ 13970 1
= 13971 135
imp 13972 89
all 13973
imp 13974 89
imp 108 13975
imp 13969 13976
all 13977
all 13978
spec 144 709 1635
spec 13979 709 13980
spec 13963 249 13981
spec 13948 702 13982
spec 92 709 1635
mp 13936 13983 13984
mp 708 13985 1635
mp 13899 13931 13986
mp 13878 13893 13987
+ 3976 1
= 13989 13646
imp 13990 89
all 13991
imp 13992 89
= 13870 3976
imp 13994 89
all 13995
imp 13996 89
= 13884 13833
imp 13998 89
all 13999
imp 14000 89
+ 13833 1
= 14002 5
imp 14003 89
all 14004
imp 14005 89
imp 14006 13888
imp 14001 14007
+ 13850 935
+ 14009 1
= 14010 17
imp 14011 89
all 14012
imp 14013 89
= 14010 5
imp 14015 89
all 14016
imp 14017 89
imp 108 14018
imp 14014 14019
all 14020
spec 125 13891 1635
spec 14021 712 14022
spec 14008 713 14023
* 704 168
+ 14025 1
= 14026 3976
imp 14027 89
all 14028
imp 14029 89
= 13870 14025
imp 14031 89
all 14032
imp 14033 89
* 933 249
= 13884 14035
imp 14036 89
all 14037
imp 14038 89
+ 14035 1
= 14040 5
imp 14041 89
all 14042
imp 14043 89
imp 14044 13888
imp 14039 14045
* 702 6
spec 14021 14047 14022
spec 14046 712 14048
= 13891 14047
= 13869 1
imp 14051 13888
spec 110 13891 1635
spec 14052 14047 14053
= 1 14025
mulS 702 5
law 14056
refl 14047
law 14058
subst 14055 14047 13891 14057 14059
mp 14050 14054 14060
mp 14034 14049 14061
= 951 704
imp 14063 89
all 14064
imp 14065 89
= 934 933
imp 14067 89
all 14068
imp 14069 89
= 14040 12394
imp 14071 89
all 14072
imp 14073 89
imp 1610 14074
imp 14070 14075
= 1423 935
imp 14077 89
all 14078
imp 14079 89
* 935 17
+ 14081 1
= 14082 952
imp 14083 89
all 14084
imp 14085 89
imp 108 14086
imp 14080 14087
all 14088
= 1410 112
imp 14090 89
all 14091
imp 14092 89
* 1409 17
+ 14094 1
= 14095 148
imp 14096 89
all 14097
imp 14098 89
imp 108 14099
imp 14093 14100
all 14101
all 14102
spec 157 702 1635
spec 14103 702 14104
spec 14089 6 14105
spec 14076 1 14106
spec 92 702 1635
mp 14066 14107 14108
mp 186 14109 1635
mp 14030 14062 14110
mp 13997 14024 14111
= 713 713
spec 13991 17 1635
mp 14113 14114 13752
intro 14115
mp 13993 14112 14116
mp 13874 13988 14117
mp 13828 13868 14118
= 713 710
= 13646 1
imp 14121 13843
spec 110 713 1635
spec 14122 710 14123
= 1 13628
refl 710
law 14126
subst 14125 710 278 1635 14127
subst 14121 278 710 14128 1635
mp 14120 14124 14129
mp 13824 14119 14130
mp 13818 13819 14131
intro 14132
imp 204 89
spec 700 1 1635
spec 699 5 14135
mp 14134 14136 1635
mp 186 14133 14137
intro 14138
dne 14139
intro 14140
intro 14141
intro 14142
gen 14143
gen 14144
gen 14145
gen 14146
gen 14147
gen 14148
mp 723 13812 14149
intro 14150
imp 4527 89
spec 210 1 1635
spec 209 5 14153
imp 420 412
spec 206 5 1635
spec 14155 1 14156
mp 200 14157 1635
mp 204 14154 14158
imp 1461 121
spec 110 5 1635
spec 14160 1 14161
subst 4527 1 5 1635 4535
mp 104 14162 14163
mp 108 1635 14164
intro 14165
mp 14152 14159 14166
intro 14167
gen 14168
gen 14169
mp 701 14151 14170
intro 14171
+ 5 464
= 14173 127
spec 13032 464 1635
* 5 273
+ 17 14176
= 14177 1
spec 6571 464 6572
subst 14178 465 127 13585 14179
mp 14174 14175 14180
intro 14181
mp 13034 1635 14182
intro 14183
gen 14184
mp 468 13580 14185
intro 14186
dne 14187
intro 14188
gen 14189
gen 14190
gen 14191
gen 14192
mp 698 14172 14193
intro 14194
* 11861 1
* 11225 17
s 14197
= 14196 14198
imp 14199 89
all 14200
imp 14201 89
imp 4033 14202
all 14203
imp 14204 89
all 14205
imp 204 514
imp 377 14207
all 14208
* 6 255
s 14210
* 14211 1
* 257 17
s 14213
= 14212 14214
imp 14215 89
all 14216
imp 14217 89
imp 569 14218
all 14219
imp 14220 89
all 14221
imp 14222 89
imp 14209 14223
imp 506 14224
spec 586 17 1635
spec 14225 5 14226
mp 636 14227 1635
mp 643 14228 1635
+ 11230 112
= 5 14230
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
imp 13455 14235
imp 14236 89
imp 826 12528
imp 811 14238
all 14239
all 14240
imp 14241 89
imp 14237 14242
imp 14243 89
imp 14244 89
all 14245
imp 14246 89
s 13582
* 272 278
+ 14249 17
* 14248 14250
+ 278 14251
= 14252 605
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
imp 604 14257
imp 14258 89
* 12905 112
s 14260
* 12904 262
+ 14262 127
* 14261 14263
+ 262 14264
= 14265 662
imp 14266 89
all 14267
imp 14268 89
imp 14269 89
imp 660 14270
imp 14271 89
imp 669 14272
imp 654 14273
all 14274
all 14275
imp 14276 89
imp 14259 14277
imp 14278 89
s 455
* 449 127
+ 14281 5
* 14280 14282
+ 127 14283
spec 14245 14284 1635
= 25 272
imp 14286 89
all 14287
imp 14288 89
imp 121 13165
spec 175 5 1635
spec 14290 449 14291
= 128 272
imp 14293 89
all 14294
imp 14295 89
= 25 127
imp 14297 89
all 14298
imp 14299 89
= 113 278
imp 14301 89
all 14302
imp 14303 89
imp 6011 121
imp 14304 14305
spec 3346 112 3347
spec 14306 449 14307
mp 14300 14308 1635
+ 9073 1
= 14310 272
imp 14311 89
all 14312
imp 14313 89
= 128 9073
imp 14315 89
all 14316
imp 14317 89
= 6007 8175
imp 14319 89
all 14320
imp 14321 89
+ 8175 1
= 14323 5
imp 14324 89
all 14325
imp 14326 89
imp 14327 6011
imp 14322 14328
= 6012 17
imp 14330 89
all 14331
imp 14332 89
imp 108 6016
imp 14333 14334
all 14335
spec 125 112 1635
spec 14336 218 14337
spec 14329 449 14338
= 112 218
imp 3574 6011
spec 110 112 1635
spec 14341 218 14342
= 1 9073
spec 56 112 1635
refl 218
law 14346
subst 14344 218 112 14345 14347
mp 14340 14343 14348
mp 14318 14339 14349
= 233 249
imp 14351 89
all 14352
imp 14353 89
= 233 702
imp 14355 89
all 14356
imp 14357 89
= 14323 709
imp 14359 89
all 14360
imp 14361 89
imp 6011 14362
imp 14358 14363
= 233 704
imp 14365 89
all 14366
imp 14367 89
+ 9135 1
= 14369 3976
imp 14370 89
all 14371
imp 14372 89
imp 108 14373
imp 14368 14374
all 14375
= 14369 148
imp 14377 89
all 14378
imp 14379 89
imp 108 14380
imp 636 14381
all 14382
all 14383
spec 157 51 1635
spec 14384 168 14385
spec 14376 112 14386
spec 14364 112 14387
spec 368 17 1635
mp 14354 14388 14389
spec 92 112 1635
mp 6639 14390 14391
mp 14314 14350 14392
mp 14296 14309 14393
mp 14289 14292 14394
mp 604 1635 14395
* 1 14282
+ 14397 127
* 14398 450
+ 14399 5
= 14284 14400
spec 14254 14398 1635
s 613
* 14403 14250
+ 278 14404
* 1 14250
+ 14406 278
* 14407 273
+ 14408 17
= 14405 14409
s 13456
* 11224 255
+ 14412 5
* 14411 14413
+ 255 14414
* 1 14413
+ 14416 255
* 14417 11225
+ 14418 5
= 14415 14419
all 14420
s 13475
* 12904 17
+ 14423 5
* 14422 14424
+ 17 14425
* 1 14424
+ 14427 17
* 14428 12905
+ 14429 5
= 14426 14430
all 14431
all 14432
spec 599 449 1635
spec 14433 127 14434
spec 14421 5 14435
spec 14410 1 14436
mp 14401 14402 14437
intro 14438
mp 14256 14396 14439
intro 14440
mp 14259 1635 14441
= 13522 14264
imp 14443 89
all 14444
imp 14445 89
* 10554 1
= 14447 5
imp 14448 89
all 14449
imp 14450 89
+ 290 5
= 14452 10560
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
imp 10558 14457
imp 14458 89
imp 14451 14459
imp 10567 14460
+ 14412 112
* 14198 14462
= 169 12114
imp 14464 89
all 14465
imp 14466 89
+ 12119 17
= 288 14468
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
imp 14467 14473
imp 14474 89
* 12114 1
= 14476 5
imp 14477 89
all 14478
imp 14479 89
+ 288 5
= 14481 14468
imp 14482 89
all 14483
imp 14484 89
imp 14485 89
imp 14467 14486
imp 14487 89
imp 14480 14488
imp 14475 14489
all 14490
* 8080 1
= 14492 5
imp 14493 89
all 14494
imp 14495 89
+ 884 5
= 14497 8086
imp 14498 89
all 14499
imp 14500 89
imp 14501 89
imp 8084 14502
imp 14503 89
imp 14496 14504
imp 8093 14505
all 14506
all 14507
+ 891 5
= 14509 605
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
imp 604 14514
imp 14515 89
imp 617 14516
imp 11581 14517
all 14518
all 14519
all 14520
spec 631 255 1635
spec 14521 278 14522
spec 14508 5 14523
spec 14491 1 14524
spec 14461 14463 14525
mp 669 14526 1635
= 13522 14261
imp 14528 89
all 14529
imp 14530 89
* 933 262
s 14532
* 14533 127
s 14534
= 14447 14535
imp 14536 89
all 14537
imp 14538 89
* 14535 5
= 14447 14540
imp 14541 89
all 14542
imp 14543 89
imp 14539 14544
= 14476 17
imp 14546 89
all 14547
imp 14548 89
= 14476 69
imp 14550 89
all 14551
imp 14552 89
imp 14549 14553
all 14554
spec 397 11861 1635
spec 14555 14198 14556
spec 14545 14462 14557
= 7 255
imp 14559 89
all 14560
imp 14561 89
* 11647 1
= 14563 14535
imp 14564 89
all 14565
imp 14566 89
imp 14562 14567
spec 14568 5 1635
mp 654 14569 1635
mp 14531 14558 14570
mp 14446 14527 14571
intro 14572
intro 14573
gen 14574
gen 14575
mp 14276 14442 14576
intro 14577
mp 14279 14285 14578
intro 14579
mp 14247 1635 14580
intro 14581
gen 14582
mp 14206 14229 14583
intro 14584
dne 14585
intro 14586
intro 14587
intro 14588
gen 14589
gen 14590
gen 14591
gen 14592
mp 693 14195 14593
intro 14594
mp 604 1635 1635
intro 14596
intro 14597
mp 611 1635 14598
intro 14599
dne 14600
mp 604 1635 14601
mp 609 1635 1635
intro 14603
intro 14604
mp 611 1635 14605
intro 14606
dne 14607
+ 255 17
= 14609 14230
imp 14610 89
all 14611
imp 14612 89
= 13456 17
imp 14614 89
all 14615
+ 262 112
+ 12910 127
= 14617 14618
imp 14619 89
all 14620
imp 14621 89
* 8 11225
+ 14623 112
= 14609 14624
spec 14620 8 1635
* 18 12905
+ 14627 127
= 12582 14628
* 5 11225
+ 14630 112
= 1 262
refl 255
law 14633
subst 14632 255 14631 1635 14634
* 17 12905
+ 14636 127
+ 14637 1
= 14638 14628
* 12905 5
= 1 14640
refl 13456
law 14642
subst 14641 13456 17 1635 14643
subst 3529 17 13456 14644 3531
+ 14637 14640
= 14646 1
* 127 278
* 1 14648
* 1 278
* 5 14648
+ 1375 112
+ 14651 14652
+ 5 14653
+ 14650 14654
+ 14649 14655
+ 1 14656
= 1 14628
= 14628 1
+ 14651 1375
+ 5 14660
+ 14650 14661
+ 14649 14662
+ 1 14663
+ 14664 112
* 278 255
* 5 14666
* 17 14666
+ 14668 7217
+ 17 14669
+ 1328 14670
+ 14667 14671
+ 5 14672
+ 14673 127
= 14674 1
+ 14663 112
+ 1 14676
+ 14672 127
+ 5 14678
= 14679 8
= 14678 1
+ 14662 112
+ 14649 14682
+ 14671 127
+ 14667 14684
+ 14667 1
= 14685 14686
= 14684 1
+ 14661 112
+ 14650 14689
+ 14670 127
+ 1328 14691
+ 1328 1
= 14692 14693
= 14691 1
+ 14660 112
+ 5 14696
+ 14669 127
+ 17 14698
= 14699 25
+ 14669 1
+ 14668 7311
= 14701 14702
* 255 262
* 112 14704
+ 14705 5
+ 14706 1
+ 14705 8
= 14707 14708
all 14709
spec 23 14651 1635
spec 14710 1375 14711
spec 14703 112 14712
refl 14697
law 14714
subst 14700 14696 14653 14713 14715
+ 14670 1
+ 17 14701
= 14717 14718
+ 112 8
= 159 14720
all 14721
spec 23 5 1635
spec 14722 14660 14723
spec 14719 112 14724
subst 14695 14697 14654 14716 14725
refl 14690
law 14727
subst 14694 14689 14654 14726 14728
+ 14671 1
+ 1328 14717
= 14730 14731
+ 6071 5
+ 14733 1
+ 6071 8
= 14734 14735
all 14736
spec 23 14650 1635
spec 14737 14661 14738
spec 14732 112 14739
subst 14688 14690 14655 14729 14740
refl 14683
law 14742
subst 14687 14682 14655 14741 14743
+ 14672 1
+ 14667 14730
= 14745 14746
* 17 14704
+ 14748 5
+ 14749 1
+ 14748 8
= 14750 14751
all 14752
spec 23 14649 1635
spec 14753 14662 14754
spec 14747 112 14755
subst 14681 14683 14656 14744 14756
refl 14677
law 14758
subst 14680 14676 14656 14757 14759
+ 14673 1
+ 5 14745
= 14761 14762
spec 23 1 1635
spec 22 14663 14764
spec 14763 112 14765
subst 14675 14677 14657 14760 14766
= 14628 13616
= 14627 1
+ 14648 278
+ 51 14770
* 13 14771
+ 5 17
+ 14666 255
+ 51 14774
* 14773 14775
= 14776 1
+ 14649 14650
+ 1 14778
+ 14779 14661
+ 14667 1328
+ 5 14781
+ 14782 14670
= 14783 1
+ 14778 14661
+ 1 14785
+ 14781 14670
+ 5 14787
= 14788 8
+ 14781 1
+ 14667 14693
= 14790 14791
spec 14753 14650 14754
spec 14792 14661 14793
refl 14786
law 14795
subst 14789 14785 14663 14794 14796
+ 14782 1
+ 5 14790
= 14798 14799
spec 22 14778 14764
spec 14800 14661 14801
subst 14784 14786 14664 14797 14802
* 1 14771
* 5 14771
+ 14804 14805
* 5 14775
* 17 14775
+ 14807 14808
= 14809 1
+ 14779 14805
+ 14782 14808
= 14812 14798
= 14808 1
* 5 14770
+ 6883 14815
* 17 14774
+ 6885 14817
= 14818 1
+ 5 14815
+ 17 14817
= 14821 25
+ 14666 1
* 17 14823
+ 14668 70
= 14824 14825
spec 6907 14648 6908
spec 14826 278 14827
refl 14820
law 14829
subst 14822 14815 14660 14828 14830
+ 1 14817
= 14818 14832
refl 14816
law 14834
subst 14833 6883 5 6891 14835
subst 14819 14820 14661 14831 14836
spec 6903 14770 6909
subst 14814 14816 14661 14837 14838
refl 14811
law 14840
subst 14813 14805 14661 14839 14841
+ 1 14808
= 14809 14843
= 14807 1
* 1 14770
+ 52 14846
* 5 14774
+ 6883 14848
= 14849 1
+ 1 14846
+ 5 14848
= 14852 8
* 5 14823
+ 14667 59
= 14854 14855
spec 74 1 1635
spec 73 14648 14857
spec 14856 278 14858
refl 14851
law 14860
subst 14853 14846 14778 14859 14861
+ 1 14848
= 14849 14863
refl 14847
law 14865
subst 14864 52 1 7296 14866
subst 14850 14851 14779 14862 14867
* 5 233
+ 6883 59
= 14869 14870
spec 73 51 14857
spec 14871 14770 14872
subst 14845 14847 14779 14868 14873
refl 14806
law 14875
subst 14844 14804 14779 14874 14876
subst 14810 14811 14780 14842 14877
* 14773 1
+ 59 70
= 14879 14880
spec 80 1 1635
spec 79 5 14882
spec 14881 14771 14883
subst 14777 14806 14780 14878 14884
subst 14777 14780 14664 14803 14885
* 13 11225
* 14773 12905
= 14888 14879
= 12905 1
+ 14770 51
+ 14774 51
= 14892 1
+ 51 278
+ 14648 14894
+ 14666 233
+ 51 14823
= 14896 14897
+ 14704 8
+ 14704 1
+ 5 14900
= 14899 14901
all 14902
spec 34 14648 1635
spec 14903 51 14904
spec 14898 278 14905
+ 278 51
+ 14648 14907
+ 255 51
+ 14666 14909
= 14910 14823
+ 1 255
= 6012 14912
spec 15 278 1635
spec 14913 51 14914
refl 14908
law 14916
subst 14911 14907 14894 14915 14917
+ 14774 1
+ 14666 6012
= 14919 14920
+ 14704 5
+ 14922 1
= 14923 14899
all 14924
spec 23 14648 1635
spec 14925 278 14926
spec 14921 51 14927
subst 14893 14908 14895 14918 14928
subst 14893 14895 14771 14906 14929
s 14770
= 1 14892
+ 14770 0
s 14933
+ 14774 0
s 14935
= 14936 193
add0 14770
law 14938
refl 14934
law 14940
subst 14937 14933 14770 14939 14941
addS 14770 0
law 14943
subst 14893 14934 14931 14942 14944
refl 14891
law 14946
subst 14932 14891 14931 14945 14947
= 12905 193
= 12904 1
+ 51 127
* 14951 278
* 14894 255
= 14953 1
+ 278 14648
spec 14913 14648 14914
+ 8175 14648
+ 8057 14666
+ 1 14666
= 14958 14959
spec 56 278 1635
refl 14957
law 14962
subst 14960 8175 278 14961 14963
* 14894 1
+ 55 1329
= 14965 14966
* 6569 1
+ 55 59
= 14968 14969
all 14970
spec 80 51 1635
spec 14971 127 14972
spec 14967 278 14973
subst 14954 14957 14955 14964 14974
subst 14954 14955 14770 14956 14975
= 12904 1332
= 704 1
= 6007 13620
spec 15 127 1635
spec 14979 51 14980
= 1 14907
= 14907 1
+ 127 0
s 14984
+ 278 0
s 14986
= 14987 193
add0 127
law 14989
refl 14985
law 14991
subst 14988 14984 127 14990 14992
addS 127 0
law 14994
subst 14983 14985 702 14993 14995
refl 6606
law 14997
subst 14982 6606 702 14996 14998
subst 14978 6606 14951 14981 14999
refl 11224
law 15001
subst 14977 702 14951 15000 15002
subst 14950 14952 14770 14976 15003
refl 11225
law 15005
subst 14949 11224 14770 15004 15006
subst 14890 14931 14891 14948 15007
subst 14890 14891 14771 14930 15008
refl 14887
law 15010
subst 14889 11225 14771 15009 15011
= 14627 12910
spec 6571 1 6572
refl 14623
law 15015
subst 15013 8 13 15014 15016
subst 14769 14887 14772 15012 15017
subst 14769 14772 14664 14886 15018
refl 14624
law 15020
subst 14768 14623 14664 15019 15021
subst 14659 14665 14657 14767 15022
subst 14658 14624 14657 15023 15021
+ 14654 14779
+ 7217 127
+ 14668 15026
+ 17 15027
+ 15028 14782
= 15029 1
+ 14650 14653
+ 14649 15031
+ 1 15032
+ 5 15033
+ 1328 15027
+ 14667 15035
+ 5 15036
+ 17 15037
= 15038 1
+ 5 15032
+ 1 15040
+ 17 15036
+ 5 15042
= 15043 8
= 15042 1
+ 5 15031
+ 14649 15046
+ 17 15035
+ 14667 15048
= 15049 14686
+ 17 14693
+ 1328 25
= 15051 15052
+ 5 113
= 14720 15054
all 15055
spec 34 5 1635
spec 15056 14650 15057
spec 15053 14653 15058
refl 15047
law 15060
subst 15050 15046 14655 15059 15061
+ 17 14686
+ 14667 25
= 15063 15064
spec 15056 14649 15057
spec 15065 15031 15066
subst 15045 15047 14656 15062 15067
refl 15041
law 15069
subst 15044 15040 14656 15068 15070
spec 15056 1 15057
spec 32 15032 15072
subst 15039 15041 14657 15071 15073
+ 14653 14779
+ 5 15075
+ 15027 14782
+ 17 15077
= 15078 25
= 15077 1
+ 14650 14652
+ 14649 15081
+ 1 15082
+ 14651 15083
+ 1328 15026
+ 14667 15085
+ 5 15086
+ 14668 15087
= 15088 1
+ 14651 15082
+ 1 15090
+ 14668 15086
+ 5 15092
= 15093 8
= 15092 1
+ 14651 15081
+ 14649 15096
+ 14668 15085
+ 14667 15098
= 15099 14686
+ 14668 14693
+ 14668 1
+ 1328 15102
= 15101 15103
+ 14705 1
+ 5 15105
= 14708 15106
all 15107
spec 34 14651 1635
spec 15108 14650 15109
spec 15104 14652 15110
refl 15097
law 15112
subst 15100 15096 15031 15111 15113
+ 14668 14686
+ 14667 15102
= 15115 15116
spec 15108 14649 15109
spec 15117 15081 15118
subst 15095 15097 15032 15114 15119
refl 15091
law 15121
subst 15094 15090 15032 15120 15122
+ 14668 8
+ 5 15102
= 15124 15125
spec 15108 1 15109
spec 15126 15082 15127
subst 15089 15091 15033 15123 15128
+ 14652 14779
+ 14651 15130
+ 15026 14782
+ 14668 15132
= 15133 15102
= 15132 1
+ 14650 112
+ 14649 15136
+ 1 15137
+ 1375 15138
+ 1328 127
+ 14667 15140
+ 5 15141
+ 7217 15142
= 15143 1
+ 1375 15137
+ 1 15145
+ 7217 15141
+ 5 15147
= 15148 8
= 15147 1
+ 1375 15136
+ 14649 15151
+ 7217 15140
+ 14667 15153
= 15154 14686
+ 7217 14693
+ 1328 7311
= 15156 15157
* 112 262
+ 15159 8
+ 15159 1
+ 5 15161
= 15160 15162
all 15163
spec 34 1375 1635
spec 15164 14650 15165
spec 15158 112 15166
refl 15152
law 15168
subst 15155 15151 15081 15167 15169
+ 7217 14686
+ 14667 7311
= 15171 15172
spec 15164 14649 15165
spec 15173 15136 15174
subst 15150 15152 15082 15170 15175
refl 15146
law 15177
subst 15149 15145 15082 15176 15178
+ 7217 8
+ 5 7311
= 15180 15181
spec 15164 1 15165
spec 15182 15137 15183
subst 15144 15146 15083 15179 15184
+ 112 14779
+ 1375 15186
+ 127 14782
+ 7217 15188
= 15189 7311
= 15188 1
+ 112 14778
+ 1 15192
+ 127 14781
+ 5 15194
= 15195 8
= 15194 1
+ 112 14650
+ 14649 15198
+ 127 1328
+ 14667 15200
= 15201 14686
= 128 13616
spec 15 112 1635
spec 15203 14650 15204
refl 15199
law 15206
subst 15202 15198 15136 15205 15207
+ 127 14686
+ 14667 128
= 15209 15210
+ 278 8
+ 5 6007
= 15212 15213
all 15214
spec 34 112 1635
spec 15215 14649 15216
spec 15211 14650 15217
subst 15197 15199 15137 15208 15218
refl 15193
law 15220
subst 15196 15192 15137 15219 15221
+ 127 8
+ 5 128
= 15223 15224
spec 15215 1 15216
spec 15225 14778 15226
subst 15191 15193 15138 15222 15227
refl 15187
law 15229
subst 15190 15186 15138 15228 15230
+ 15026 1
+ 7217 128
= 15232 15233
+ 15159 5
+ 15235 1
= 15236 15160
all 15237
spec 23 1375 1635
spec 15238 112 15239
spec 15234 14779 15240
subst 15135 15187 15139 15231 15241
subst 15135 15139 15083 15185 15242
refl 15131
law 15244
subst 15134 15130 15083 15243 15245
+ 15027 1
+ 14668 15232
= 15247 15248
spec 14710 14652 14711
spec 15249 14779 15250
subst 15080 15131 15084 15246 15251
subst 15080 15084 15033 15129 15252
refl 15076
law 15254
subst 15079 15075 15033 15253 15255
+ 15028 1
+ 17 15247
= 15257 15258
spec 14722 14653 14723
spec 15259 14779 15260
subst 15030 15076 15034 15256 15261
subst 15030 15034 14657 15074 15262
+ 14654 13456
+ 15028 14640
= 15265 15257
= 14640 1
* 14771 1
* 14775 5
= 15269 1
* 14770 1
+ 55 15271
* 14774 5
+ 234 15273
= 15274 1
+ 1 15271
+ 5 15273
= 15277 8
= 15273 1
* 14648 1
+ 15280 1329
* 14666 5
+ 15282 6072
= 15283 1
+ 14649 1329
+ 14667 6072
= 15286 14686
= 5786 1332
spec 66 278 1635
spec 15288 1 15289
refl 15285
law 15291
subst 15287 1329 14650 15290 15292
+ 1 6072
= 15283 15294
= 15282 1
* 127 14650
* 278 1328
= 15298 1
* 7177 278
* 1375 1
* 5 1329
= 15301 15302
spec 86 1 1635
spec 85 127 15304
spec 15303 278 15305
* 127 1
* 15307 278
* 278 5
* 15309 255
= 15310 1332
= 1329 14650
spec 66 127 1635
spec 15312 1 15313
refl 15308
law 15315
subst 15311 15307 7177 15314 15316
= 1 15310
* 15309 1
* 278 59
= 15319 15320
* 6072 1
* 255 59
= 15322 15323
all 15324
spec 86 127 1635
spec 15325 1 15326
spec 15321 278 15327
subst 15318 15308 15297 15328 15316
subst 15299 15308 15300 15317 15329
subst 15299 15300 14649 15306 15330
* 127 1329
* 278 6072
= 15333 1329
refl 15332
law 15335
subst 15334 1329 14650 15290 15336
* 14666 1
* 278 5786
= 15338 15339
spec 15325 278 15326
spec 15340 1 15341
subst 15296 15332 15297 15337 15342
subst 15296 15297 14649 15331 15343
refl 15281
law 15345
subst 15295 15280 14649 15344 15346
subst 15284 15285 14778 15293 15347
* 14774 1
+ 15338 5786
= 15349 15350
* 14922 1
* 14704 1
+ 15353 59
= 15352 15354
all 15355
spec 80 14648 1635
spec 15356 278 15357
spec 15351 1 15358
subst 15279 15281 14778 15348 15359
refl 15276
law 15361
subst 15278 15271 14778 15360 15362
+ 1 15273
= 15274 15364
spec 56 1 1635
refl 15272
law 15367
subst 15365 55 1 15366 15368
subst 15275 15276 14779 15363 15369
* 14775 1
+ 55 15349
= 15371 15372
spec 14971 14770 14972
spec 15373 1 15374
subst 15270 15272 14779 15370 15375
= 14640 64
subst 15377 11225 14771 15009 14643
subst 15267 15268 14779 15376 15378
refl 15264
law 15380
subst 15266 13456 14779 15379 15381
+ 1 14640
= 14646 15383
= 14637 1
= 14637 13616
= 14636 1
= 14636 70
refl 14630
law 15389
subst 15388 11225 14771 15009 15390
subst 15387 14805 14661 14839 15391
refl 14631
law 15393
subst 15386 14630 14661 15392 15394
subst 15385 14689 14654 14726 15395
+ 14631 13456
refl 15397
law 15398
subst 15384 14631 14654 15396 15399
subst 14647 15264 15025 15382 15400
subst 14647 15025 14657 15263 15401
subst 14647 14657 14624 15024 15402
subst 14639 13456 17 14645 15403
subst 14629 14631 255 14635 15404
mp 14625 14626 15405
intro 15406
mp 14622 1635 15407
intro 15408
gen 15409
mp 14616 1635 15410
intro 15411
dne 15412
mp 14613 1635 15413
intro 15414
gen 15415
mp 608 14608 15416
intro 15417
dne 15418
mp 622 14602 15419
intro 15420
intro 15421
intro 15422
gen 15423
gen 15424
gen 15425
gen 15426
gen 15427
mp 632 14595 15428
intro 15429
* 127 112
+ 15431 17
* 794 15432
+ 112 15433
= 15434 1
* 5 112
* 1 15436
* 17 112
* 1 15438
* 112 112
* 17 15440
* 1 15441
+ 17 15438
+ 5 15443
+ 15442 15444
+ 15439 15445
+ 15437 15446
+ 64 15447
* 5 15432
+ 15449 112
* 15450 702
+ 15451 17
= 1 15452
= 15452 1
+ 15442 15443
+ 15439 15455
+ 15437 15456
+ 64 15457
+ 15458 5
* 5 17
* 17 127
* 5 15461
* 112 127
* 5 15463
* 127 127
* 112 15465
* 5 15466
+ 112 15463
+ 15467 15468
+ 15464 15469
+ 15462 15470
+ 15460 15471
+ 15472 17
= 15473 1
+ 15457 5
+ 64 15475
+ 15471 17
+ 15460 15477
+ 15460 1
= 15478 15479
= 15477 1
+ 15456 5
+ 15437 15482
+ 15470 17
+ 15462 15484
+ 15462 1
= 15485 15486
= 15484 1
+ 15455 5
+ 15439 15489
+ 15469 17
+ 15464 15491
+ 15464 1
= 15492 15493
= 15491 1
+ 15443 5
+ 15442 15496
+ 15468 17
+ 15467 15498
+ 15467 1
= 15499 15500
= 15498 1
+ 5 15438
+ 17 15503
+ 112 25
+ 17 113
= 15505 15506
all 15225
spec 34 17 1635
spec 15508 5 15509
spec 15507 15438 15510
+ 15438 5
+ 17 15512
+ 15463 17
+ 112 15514
= 15515 113
+ 15463 1
+ 1 15463
= 15517 15518
spec 15 15438 1635
spec 15519 5 15520
refl 15513
law 15522
subst 15516 15512 15503 15521 15523
+ 15468 1
+ 112 15517
= 15525 15526
+ 6640 1
= 15528 15223
all 15529
spec 23 17 1635
spec 15530 15438 15531
spec 15527 5 15532
subst 15502 15513 15504 15524 15533
subst 15502 15504 15444 15511 15534
refl 15497
law 15536
subst 15501 15496 15444 15535 15537
+ 15469 1
+ 15467 15525
= 15539 15540
* 278 278
* 127 15542
* 17 15543
+ 15544 5
+ 15545 1
+ 15544 8
= 15546 15547
all 15548
spec 23 15442 1635
spec 15549 15443 15550
spec 15541 5 15551
subst 15495 15497 15445 15538 15552
refl 15490
law 15554
subst 15494 15489 15445 15553 15555
+ 15470 1
+ 15464 15539
= 15557 15558
* 17 14648
+ 15560 5
+ 15561 1
+ 15560 8
= 15562 15563
all 15564
spec 23 15439 1635
spec 15565 15455 15566
spec 15559 5 15567
subst 15488 15490 15446 15556 15568
refl 15483
law 15570
subst 15487 15482 15446 15569 15571
+ 15471 1
+ 15462 15557
= 15573 15574
* 112 278
* 17 15576
+ 15577 5
+ 15578 1
+ 15577 8
= 15579 15580
all 15581
spec 23 15437 1635
spec 15582 15456 15583
spec 15575 5 15584
subst 15481 15483 15447 15572 15585
refl 15476
law 15587
subst 15480 15475 15447 15586 15588
+ 15472 1
+ 15460 15573
= 15590 15591
+ 15512 1
+ 15438 8
= 15593 15594
all 15595
spec 23 64 1635
spec 15596 15457 15597
spec 15592 5 15598
subst 15474 15476 15448 15589 15599
= 15452 42
= 15451 1
+ 15439 17
+ 64 15603
* 15604 7230
+ 15464 112
+ 15460 15606
* 15607 14951
= 15608 1
+ 64 15437
+ 15610 15456
+ 15460 15462
+ 15612 1
+ 15460 15486
= 15613 15614
spec 15596 15437 15597
spec 15615 15456 15616
* 64 7230
* 15603 7230
+ 15618 15619
* 15460 14951
* 15606 14951
+ 15621 15622
= 15623 1
+ 15610 15619
+ 15612 15622
= 15626 15613
= 15622 1
+ 15439 15442
+ 15629 15443
+ 15464 15467
+ 15631 1
+ 15464 15500
= 15632 15633
spec 15565 15442 15566
spec 15634 15443 15635
* 15439 7230
* 17 7230
+ 15637 15638
* 15464 14951
* 112 14951
+ 15640 15641
= 15642 1
+ 15629 15638
+ 15631 15641
= 15645 15632
= 15641 1
+ 6885 15438
+ 7318 15463
= 15649 15518
spec 53 17 1635
refl 15648
law 15652
subst 15650 6885 17 15651 15653
* 112 233
+ 7318 386
= 15655 15656
* 127 8
+ 1369 15307
= 15658 15659
all 15660
spec 74 17 1635
spec 15661 51 15662
spec 15657 112 15663
subst 15647 15648 15443 15654 15664
refl 15644
law 15666
subst 15646 15638 15443 15665 15667
+ 1 15641
= 15642 15669
= 15640 1
* 15439 51
* 15439 112
+ 15672 15673
* 15464 51
* 15464 127
+ 15675 15676
= 15677 1
+ 15439 15673
+ 15464 15676
= 15680 15493
= 15676 1
* 15438 112
* 1 15683
* 15463 127
* 5 15685
= 15686 59
* 15463 1
* 112 15307
= 15688 15689
* 1369 1
* 127 59
= 15691 15692
all 15693
spec 86 17 1635
spec 15694 112 15695
spec 15690 112 15696
refl 15684
law 15698
subst 15687 15683 15441 15697 15699
* 15464 1
* 5 15688
= 15701 15702
spec 85 15438 15304
spec 15703 112 15704
subst 15682 15684 15442 15700 15705
refl 15679
law 15707
subst 15681 15673 15442 15706 15708
+ 1 15676
= 15677 15710
spec 53 15439 1635
refl 15674
law 15713
subst 15711 15672 15439 15712 15714
subst 15678 15679 15629 15709 15715
* 15464 233
+ 15675 15701
= 15717 15718
* 15560 8
* 15560 5
* 15560 1
+ 15721 15722
= 15720 15723
all 15724
spec 74 15439 1635
spec 15725 51 15726
spec 15719 112 15727
subst 15671 15674 15629 15716 15728
refl 15639
law 15730
subst 15670 15637 15629 15729 15731
subst 15643 15644 15630 15668 15732
* 15606 1
+ 15701 386
= 15734 15735
* 15561 1
+ 15722 59
= 15737 15738
all 15739
spec 80 15439 1635
spec 15740 17 15741
spec 15736 7230 15742
subst 15628 15639 15630 15733 15743
subst 15628 15630 15456 15636 15744
refl 15625
law 15746
subst 15627 15619 15456 15745 15747
+ 1 15622
= 15623 15749
= 15621 1
* 64 51
* 64 112
+ 15752 15753
* 15460 51
* 15460 127
+ 15755 15756
= 15757 1
+ 64 15753
+ 15460 15756
= 15760 15479
* 15460 1
* 5 70
= 15762 15763
spec 85 5 15304
spec 15764 112 15765
refl 15759
law 15767
subst 15761 15753 15437 15766 15768
+ 1 15756
= 15757 15770
spec 53 64 1635
refl 15754
law 15773
subst 15771 15752 64 15772 15774
subst 15758 15759 15610 15769 15775
* 15460 233
+ 15755 15762
= 15777 15778
* 15438 8
* 15438 5
* 15438 1
+ 15781 15782
= 15780 15783
all 15784
spec 74 64 1635
spec 15785 51 15786
spec 15779 112 15787
subst 15751 15754 15610 15776 15788
refl 15620
law 15790
subst 15750 15618 15610 15789 15791
subst 15624 15625 15611 15748 15792
* 15607 1
+ 15762 15734
= 15794 15795
* 15512 1
+ 15782 59
= 15797 15798
all 15799
spec 80 64 1635
spec 15800 15603 15801
spec 15796 7230 15802
subst 15609 15620 15611 15793 15803
subst 15609 15611 15458 15617 15804
* 15604 249
* 15607 702
= 15807 15794
= 702 1
spec 15203 51 15204
= 1 6606
= 6606 1
+ 112 0
s 15813
= 14985 193
add0 112
law 15816
refl 15814
law 15818
subst 15815 15813 112 15817 15819
addS 112 0
law 15821
subst 15812 15814 249 15820 15822
refl 6549
law 15824
subst 15811 6549 249 15823 15825
subst 15809 6549 7230 15810 15826
refl 15806
law 15828
subst 15808 249 7230 15827 15829
* 1 702
= 15451 15831
= 15450 1
+ 64 15439
+ 15834 17
+ 15460 15464
+ 15836 1
+ 15460 15493
= 15837 15838
spec 15596 15439 15597
spec 15839 17 15840
= 15450 12582
= 15449 1
* 1 15503
* 5 25
+ 15460 59
= 15845 15846
spec 73 5 14857
spec 15847 15438 15848
= 15449 59
= 15432 1
= 15432 42
= 15307 7177
spec 66 112 1635
spec 15853 17 15854
refl 589
law 15856
subst 15852 495 15438 15855 15857
subst 15851 15512 15503 15521 15858
refl 592
law 15860
subst 15850 589 15503 15859 15861
subst 15843 15844 15834 15849 15862
refl 593
law 15864
subst 15842 592 15834 15863 15865
subst 15833 15835 15604 15841 15866
refl 594
law 15868
subst 15832 593 15604 15867 15869
subst 15602 15806 15605 15830 15870
subst 15602 15605 15458 15805 15871
refl 595
law 15873
subst 15601 594 15458 15872 15874
subst 15454 15459 15448 15600 15875
subst 15453 595 15448 15876 15874
+ 15442 15503
+ 15439 15878
+ 15437 15879
+ 64 15880
+ 17 15881
+ 17 15463
+ 15467 15883
+ 15464 15884
+ 15462 15885
+ 15460 15886
+ 112 15887
= 15888 1
+ 17 15880
+ 64 15890
+ 112 15886
+ 15460 15892
= 15893 15479
= 15892 1
+ 17 15879
+ 15437 15896
+ 112 15885
+ 15462 15898
= 15899 15486
= 15898 1
+ 17 15878
+ 15439 15902
+ 112 15884
+ 15464 15904
= 15905 15493
= 15904 1
+ 15442 15504
+ 112 15883
+ 15467 15909
= 15910 15500
refl 15908
law 15912
subst 15911 15504 15444 15511 15913
+ 112 15500
+ 15467 113
= 15915 15916
spec 15508 15442 15509
spec 15917 15503 15918
subst 15907 15908 15445 15914 15919
refl 15903
law 15921
subst 15906 15902 15445 15920 15922
+ 112 15493
+ 15464 113
= 15924 15925
spec 15508 15439 15509
spec 15926 15878 15927
subst 15901 15903 15446 15923 15928
refl 15897
law 15930
subst 15900 15896 15446 15929 15931
+ 112 15486
+ 15462 113
= 15933 15934
spec 15508 15437 15509
spec 15935 15879 15936
subst 15895 15897 15447 15932 15937
refl 15891
law 15939
subst 15894 15890 15447 15938 15940
+ 112 15479
+ 15460 113
= 15942 15943
spec 15508 64 15509
spec 15944 15880 15945
subst 15889 15891 15448 15941 15946
= 15434 113
= 15433 1
* 1 112
+ 1 15950
+ 51 15951
* 15952 15503
+ 5 6526
+ 51 15954
* 15955 15883
= 15956 1
+ 15437 15629
+ 64 15958
+ 15503 15959
+ 15462 15631
+ 15460 15961
+ 15883 15962
= 15963 1
+ 15442 15438
+ 15439 15965
+ 15437 15966
+ 64 15967
+ 5 15968
+ 15467 15463
+ 15464 15970
+ 15462 15971
+ 15460 15972
+ 17 15973
= 15974 1
+ 5 15967
+ 64 15976
+ 17 15972
+ 15460 15978
= 15979 15479
= 15978 1
+ 5 15966
+ 15437 15982
+ 17 15971
+ 15462 15984
= 15985 15486
= 15984 1
+ 5 15965
+ 15439 15988
+ 17 15970
+ 15464 15990
= 15991 15493
+ 17 15500
+ 15467 25
= 15993 15994
spec 15056 15442 15057
spec 15995 15438 15996
refl 15989
law 15998
subst 15992 15988 15878 15997 15999
+ 17 15493
+ 15464 25
= 16001 16002
spec 15056 15439 15057
spec 16003 15965 16004
subst 15987 15989 15879 16000 16005
refl 15983
law 16007
subst 15986 15982 15879 16006 16008
+ 17 15486
+ 15462 25
= 16010 16011
spec 15056 15437 15057
spec 16012 15966 16013
subst 15981 15983 15880 16009 16014
refl 15977
law 16016
subst 15980 15976 15880 16015 16017
+ 17 15479
+ 15460 25
= 16019 16020
spec 15056 64 15057
spec 16021 15967 16022
subst 15975 15977 15881 16018 16023
+ 15438 15959
+ 5 16025
+ 15463 15962
+ 17 16027
= 16028 25
= 16027 1
+ 15438 15958
+ 64 16031
+ 15463 15961
+ 15460 16033
= 16034 15479
= 16033 1
+ 15438 15629
+ 15437 16037
+ 15463 15631
+ 15462 16039
= 16040 15486
= 16039 1
+ 15438 15442
+ 15439 16043
+ 15463 15467
+ 15464 16045
= 16046 15493
spec 15519 15442 15520
refl 16044
law 16049
subst 16047 16043 15965 16048 16050
+ 15463 15493
+ 15464 15517
= 16052 16053
+ 14648 8
+ 14648 1
+ 5 16056
= 16055 16057
all 16058
spec 34 15438 1635
spec 16059 15439 16060
spec 16054 15442 16061
subst 16042 16044 15966 16051 16062
refl 16038
law 16064
subst 16041 16037 15966 16063 16065
+ 15463 15486
+ 15462 15517
= 16067 16068
spec 16059 15437 16060
spec 16069 15629 16070
subst 16036 16038 15967 16066 16071
refl 16032
law 16073
subst 16035 16031 15967 16072 16074
+ 15463 15479
+ 15460 15517
= 16076 16077
spec 16059 64 16060
spec 16078 15958 16079
subst 16030 16032 15968 16075 16080
refl 16026
law 16082
subst 16029 16025 15968 16081 16083
+ 15883 1
+ 17 15517
= 16085 16086
spec 14722 15438 14723
spec 16087 15959 16088
subst 15964 16026 15969 16084 16089
subst 15964 15969 15881 16024 16090
* 51 15503
* 15951 15503
+ 16092 16093
* 51 15883
* 15954 15883
+ 16095 16096
= 16097 1
+ 15503 16093
+ 15883 16096
= 16100 16085
= 16096 1
+ 15437 15442
+ 15834 16103
+ 15462 15467
+ 15836 16105
= 16106 1
+ 15439 16103
+ 64 16108
+ 15464 16105
+ 15460 16110
= 16111 15479
+ 15464 15486
+ 15462 15493
= 16113 16114
+ 15560 1
+ 5 16116
= 15563 16117
all 16118
spec 34 15439 1635
spec 16119 15437 16120
spec 16115 15442 16121
refl 16109
law 16123
subst 16112 16108 15958 16122 16124
spec 15839 16103 15840
subst 16107 16109 15959 16125 16126
* 15950 15503
+ 15844 16128
* 5 15883
* 6526 15883
+ 16130 16131
= 16132 1
+ 15834 16128
+ 15836 16131
= 16135 15837
= 16131 1
* 15950 5
* 15950 15438
+ 16138 16139
* 6526 17
* 6526 15463
+ 16141 16142
= 16143 1
+ 15437 16139
+ 15462 16142
= 16146 15486
= 16142 1
* 112 15438
* 1 16149
* 127 15463
* 5 16151
= 16152 59
= 16151 1
* 495 112
* 15431 127
= 16156 7177
refl 16155
law 16158
subst 16157 495 15438 15855 16159
= 1 16156
* 15431 1
* 127 386
= 16162 16163
all 15321
spec 86 112 1635
spec 16165 17 16166
spec 16164 112 16167
subst 16161 16155 16149 16168 16159
subst 16154 16155 15683 16160 16169
subst 16154 15683 15441 15697 16170
refl 16150
law 16172
subst 16153 16149 15441 16171 16173
* 6526 1
* 5 15307
= 16175 16176
spec 85 112 15304
spec 16177 15438 16178
subst 16148 16150 15442 16174 16179
refl 16145
law 16181
subst 16147 16139 15442 16180 16182
+ 1 16142
= 16143 16184
= 16141 1
* 1 148
* 5 146
= 16188 59
spec 15853 5 15854
refl 16187
law 16191
subst 16189 148 15436 16190 16192
spec 16177 5 16178
subst 16186 16187 15437 16193 16194
refl 16140
law 16196
subst 16185 16138 15437 16195 16197
subst 16144 16145 16103 16183 16198
* 6526 25
+ 16141 16175
= 16200 16201
* 1368 8
* 1368 5
* 1368 1
+ 16204 16205
= 16203 16206
all 16207
spec 74 15950 1635
spec 16208 5 16209
spec 16202 15438 16210
subst 16137 16140 16103 16199 16211
refl 16134
law 16213
subst 16136 16128 16103 16212 16214
+ 1 16131
= 16132 16216
refl 16129
law 16218
subst 16217 15844 15834 15849 16219
subst 16133 16134 16104 16215 16220
* 15954 1
+ 59 16175
= 16222 16223
spec 79 15950 14882
spec 16224 15503 16225
subst 16102 16129 16104 16221 16226
subst 16102 16104 15959 16127 16227
refl 16099
law 16229
subst 16101 16093 15959 16228 16230
+ 1 16096
= 16097 16232
= 16095 1
* 51 15438
+ 234 16235
* 51 15463
+ 9135 16237
= 16238 1
+ 5 16235
+ 17 16237
= 16241 25
spec 56 15438 1635
refl 16240
law 16244
subst 16242 16235 15438 16243 16245
+ 1 16237
= 16238 16247
spec 56 5 1635
refl 16236
law 16250
subst 16248 234 5 16249 16251
subst 16239 16240 15503 16246 16252
* 51 25
+ 9135 55
= 16254 16255
* 51 8
+ 234 55
= 16257 16258
all 16259
spec 74 51 1635
spec 16260 5 16261
spec 16256 15438 16262
subst 16234 16236 15503 16253 16263
refl 16094
law 16265
subst 16233 16092 15503 16264 16266
subst 16098 16099 15960 16231 16267
* 15955 1
+ 55 16222
= 16269 16270
spec 14971 15951 14972
spec 16271 15503 16272
subst 15957 16094 15960 16268 16273
subst 15957 15960 15881 16091 16274
* 15952 589
* 15955 15432
= 16277 16269
refl 16276
law 16279
subst 16278 589 15503 15859 16280
* 1 15432
= 15433 16282
= 794 1
+ 15951 51
+ 15954 51
= 16286 1
+ 51 15950
+ 1 16288
+ 5 233
+ 51 8
= 16290 16291
spec 34 1 1635
spec 33 51 16293
spec 16292 15950 16294
+ 15950 51
+ 1 16296
+ 6526 51
+ 5 16298
= 16299 8
+ 6526 1
+ 1 6526
= 16301 16302
spec 15 15950 1635
spec 16303 51 16304
refl 16297
law 16306
subst 16300 16296 16288 16305 16307
+ 15954 1
+ 5 16301
= 16309 16310
spec 22 15950 14764
spec 16311 51 16312
subst 16287 16297 16289 16308 16313
subst 16287 16289 15952 16295 16314
s 15951
= 1 16286
+ 15951 0
s 16318
+ 15954 0
s 16320
= 16321 193
add0 15951
law 16323
refl 16319
law 16325
subst 16322 16318 15951 16324 16326
addS 15951 0
law 16328
subst 16287 16319 16316 16327 16329
refl 16285
law 16331
subst 16317 16285 16316 16330 16332
= 794 193
= 709 1
* 7230 1
* 14951 5
= 16337 1
+ 55 386
+ 234 1369
= 16340 1
+ 1 386
+ 5 1369
= 16343 8
spec 15853 1 15854
refl 16342
law 16346
subst 16344 386 15950 16345 16347
+ 1 1369
= 16340 16349
refl 16339
law 16351
subst 16350 55 1 15366 16352
subst 16341 16342 15951 16348 16353
* 14951 1
+ 55 15307
= 16355 16356
spec 14971 112 14972
spec 16357 1 16358
subst 16338 16339 15951 16354 16359
= 709 64
refl 435
law 16362
subst 16361 249 7230 15827 16363
subst 16335 16336 15951 16360 16364
refl 588
law 16366
subst 16334 435 15951 16365 16367
subst 16284 16316 16285 16333 16368
subst 16284 16285 15952 16315 16369
refl 590
law 16371
subst 16283 588 15952 16370 16372
subst 15949 16276 15953 16281 16373
subst 15949 15953 15881 16275 16374
refl 591
law 16376
subst 15948 590 15881 16375 16377
subst 15435 15882 15448 15947 16378
subst 15435 15448 595 15877 16379
gen 16380
gen 16381
gen 16382
gen 16383
mp 600 15430 16384
intro 16385
imp 569 14202
all 16387
imp 16388 89
all 16389
imp 16390 89
imp 204 16391
all 16392
spec 16392 1 1635
mp 92 16394 7356
intro 16395
imp 434 14202
all 16397
imp 16398 89
all 16399
imp 16400 89
imp 525 16401
imp 16392 16402
all 16403
= 7 0
imp 16405 89
all 16406
imp 16407 89
imp 16408 578
all 16409
imp 16410 89
all 16411
imp 16412 89
imp 97 16413
ind 16392
* 6 112
s 16416
* 16417 1
* 450 0
s 16419
= 16418 16420
imp 16421 89
all 16422
imp 16423 89
imp 16408 16424
all 16425
spec 16411 0 1635
spec 181 1 1635
imp 97 186
imp 12790 16429
spec 7181 0 7182
spec 16430 1 16431
mp 16408 16432 1635
mp 97 16433 5717
mp 180 16428 16434
intro 16435
dne 16436
intro 16437
gen 16438
mp 16426 16427 16439
intro 16440
intro 16441
mp 16414 16415 16442
spec 3549 5 3551
mp 102 16444 3553
mp 525 16445 1635
mp 204 1635 16446
= 7 702
imp 16448 89
all 16449
imp 16450 89
* 12905 17
s 16452
= 14212 16453
imp 16454 89
all 16455
imp 16456 89
imp 16451 16457
all 16458
imp 16459 89
all 16460
imp 16461 89
* 530 5
= 16463 14411
imp 16464 89
all 16465
imp 16466 89
imp 16467 89
all 16468
* 656 5
= 16470 14422
imp 16471 89
all 16472
imp 16473 89
imp 16474 89
all 16475
imp 16476 89
imp 4033 16477
imp 6639 16478
imp 12903 16479
imp 7337 16480
imp 12466 12953
imp 377 16482
all 16483
* 813 5
s 14447
= 16485 16486
imp 16487 89
all 16488
imp 16489 89
imp 16490 89
all 16491
imp 16492 89
imp 525 16493
imp 13034 16494
imp 16484 16495
imp 12949 16496
all 16497
= 59 290
imp 16499 89
all 16500
imp 16501 89
imp 510 16502
imp 377 16503
all 16504
* 845 5
* 8203 1
s 16507
= 16506 16508
imp 16509 89
all 16510
imp 16511 89
imp 16512 89
all 16513
imp 16514 89
imp 525 16515
imp 521 16516
imp 16505 16517
imp 7503 16518
all 16519
all 16520
spec 546 112 1635
spec 16521 17 16522
spec 16498 17 16523
spec 16481 5 16524
mp 506 16525 1635
mp 517 16526 1635
spec 92 17 1635
mp 6629 16527 16528
mp 866 16529 1635
= 7 704
imp 16531 89
all 16532
imp 16533 89
* 14533 17
s 16535
= 14563 16536
imp 16537 89
all 16538
imp 16539 89
imp 16534 16540
all 16541
imp 16542 89
all 16543
imp 16544 89
= 7 933
imp 16546 89
all 16547
imp 16548 89
* 13176 1
* 13207 17
s 16551
= 16550 16552
imp 16553 89
all 16554
imp 16555 89
imp 16549 16556
all 16557
imp 16558 89
all 16559
imp 16560 89
* 127 16536
+ 16562 17
* 14533 16563
s 16564
= 14563 16565
imp 16566 89
all 16567
imp 16568 89
imp 16534 16569
all 16570
* 17 14411
+ 16572 1
spec 16559 16573 1635
* 845 1
= 16575 5
imp 16576 89
all 16577
imp 16578 89
s 14640
* 14261 16580
* 112 16580
+ 16582 5
* 12905 16583
s 16584
= 1 16565
* 14533 1
s 16587
* 127 16588
+ 16589 1
* 14533 16590
s 16591
* 14535 16588
= 16592 16593
* 13207 1
s 16595
* 5 16596
+ 16597 1
* 13207 16598
s 16599
* 13207 5
s 16601
* 16602 16596
= 16600 16603
all 16604
spec 557 12905 1635
spec 16605 112 16606
spec 16594 5 16607
refl 16585
law 16609
subst 16586 16585 16581 16608 16610
imp 2598 89
* 14535 16536
= 14563 16613
imp 16614 89
all 16615
imp 16616 89
* 13207 278
s 16618
= 16575 16619
imp 16620 89
all 16621
imp 16622 89
* 16619 5
= 16575 16624
imp 16625 89
all 16626
imp 16627 89
imp 16623 16628
= 14492 17
imp 16630 89
all 16631
imp 16632 89
= 14492 69
imp 16634 89
all 16635
imp 16636 89
imp 16633 16637
all 16638
* 193 255
s 16640
spec 397 16641 1635
spec 16639 14261 16642
spec 16629 16580 16643
= 16550 16619
imp 16645 89
all 16646
imp 16647 89
imp 14562 16648
spec 16649 1 1635
spec 209 127 14153
spec 400 1 1635
spec 399 127 16652
mp 16534 16653 1635
mp 12322 16651 16654
mp 16612 16655 1635
mp 3571 16650 16656
mp 14567 16644 16657
mp 16617 1635 16658
intro 16659
* 13207 112
s 16661
* 16619 16662
= 16550 16663
imp 16664 89
all 16665
imp 16666 89
subst 4527 1 127 1635 4535
* 933 290
s 16669
* 16670 1
= 16671 5
imp 16672 89
all 16673
imp 16674 89
* 16580 14261
= 1 16613
* 14535 1
* 1 14535
= 16678 16679
spec 66 14261 1635
spec 16680 16580 16681
refl 16581
law 16683
subst 16677 16581 16676 16682 16684
* 12183 1
= 16686 16536
imp 16687 89
all 16688
imp 16689 89
= 16671 16662
imp 16691 89
all 16692
imp 16693 89
* 16662 5
= 16671 16695
imp 16696 89
all 16697
imp 16698 89
imp 16694 16699
* 935 288
s 16701
* 16702 1
= 16703 17
imp 16704 89
all 16705
imp 16706 89
= 16703 69
imp 16708 89
all 16709
imp 16710 89
imp 16707 16711
all 16712
spec 397 12154 1635
spec 16713 16580 16714
spec 16700 14261 16715
* 12154 17
= 16717 16580
spec 16688 17 1635
mp 16718 16719 1635
intro 16720
mp 16690 16716 16721
subst 16675 16676 16581 16685 16722
subst 16667 127 1 16668 16723
mp 16617 1635 16724
intro 16725
mp 16612 16660 16726
intro 16727
dne 16728
subst 16579 16581 16585 16611 16729
intro 16730
gen 16731
mp 16571 16574 16732
intro 16733
mp 16561 1635 16734
intro 16735
gen 16736
mp 16466 1635 16737
intro 16738
dne 16739
mp 16545 1635 16740
intro 16741
gen 16742
mp 16469 16530 16743
intro 16744
dne 16745
mp 16462 1635 16746
intro 16747
gen 16748
mp 16390 16447 16749
intro 16750
dne 16751
intro 16752
intro 16753
gen 16754
mp 16404 16443 16755
mp 16393 16396 16756
intro 16757
intro 16758
gen 16759
gen 16760
mp 587 16386 16761
intro 16762
s 148
* 17 16764
+ 16765 5
* 112 16766
s 16767
= 16768 1
* 17 17
* 5 16770
* 1 16771
* 1 17
+ 16773 15460
+ 16772 16774
+ 51 16775
s 495
* 16777 16764
= 1 16778
= 16778 1
+ 51 15460
+ 51 16773
* 16781 16782
+ 51 15438
+ 51 15436
* 16784 16785
= 16786 1
+ 16772 15460
+ 16782 16788
* 5 15441
+ 16790 15438
+ 16785 16791
= 16792 1
+ 16773 16788
+ 51 16794
+ 15436 16791
+ 51 16796
= 16797 233
+ 16790 1
+ 15436 16799
+ 15436 1
+ 16790 16801
= 16800 16802
+ 15461 8
+ 15461 1
+ 5 16805
= 16804 16806
all 16807
spec 34 16773 1635
spec 16808 16772 16809
spec 16803 15460 16810
refl 16795
law 16812
subst 16798 16794 16775 16811 16813
+ 16785 1
+ 51 16801
= 16815 16816
= 7156 16291
all 16818
spec 23 51 1635
spec 16819 16773 16820
spec 16817 16788 16821
subst 16793 16795 16776 16814 16822
* 51 16782
* 15460 16782
+ 16824 16825
* 51 16785
* 15438 16785
+ 16827 16828
= 16829 1
+ 16782 16825
+ 16785 16828
= 16832 16815
= 16828 1
+ 15460 16772
+ 15438 1
+ 1 15438
= 16836 16837
spec 15 15460 1635
spec 16838 16772 16839
* 15460 16773
+ 15755 16841
* 15438 51
* 15438 15436
+ 16843 16844
= 16845 1
+ 15460 16841
+ 15438 16844
= 16848 16836
= 16844 1
* 1 16770
* 5 16851
* 5 15440
* 17 16853
= 16854 1
* 64 16770
spec 15764 16770 15765
* 59 16770
* 69 15440
* 1 15440
= 16859 16860
= 70 16773
spec 66 5 1635
spec 16862 1 16863
refl 16858
law 16865
subst 16861 59 64 16864 16866
= 1 16859
* 148 1
* 112 59
= 16869 16870
all 16871
spec 86 5 1635
spec 16872 1 16873
spec 84 16770 16874
subst 16868 16858 16852 16875 16866
subst 16855 16858 16856 16867 16876
subst 16855 16856 16772 16857 16877
* 17 16773
* 5 16879
* 112 15436
* 17 16881
= 16882 70
= 16881 1
* 16773 17
* 15436 1
* 5 386
= 16886 16887
spec 85 17 15304
spec 16888 17 16889
* 70 17
* 148 112
= 16892 15950
= 386 15950
spec 66 17 1635
spec 16894 1 16895
refl 16891
law 16897
subst 16893 70 16773 16896 16898
= 1 16892
spec 15694 1 15695
spec 16871 17 16901
subst 16900 16891 16879 16902 16898
subst 16884 16891 16885 16899 16903
subst 16884 16885 16851 16890 16904
refl 16880
law 16906
subst 16883 16879 16851 16905 16907
* 17 386
= 15782 16909
spec 16872 17 16873
spec 16910 16773 16911
subst 16850 16880 16852 16908 16912
subst 16850 16852 16772 16878 16913
refl 16847
law 16915
subst 16849 16841 16772 16914 16916
+ 1 16844
= 16845 16918
spec 53 15460 1635
refl 16842
law 16921
subst 16919 15755 15460 16920 16922
subst 16846 16847 16835 16917 16923
* 15438 233
+ 16843 15782
= 16925 16926
* 15463 8
* 15463 5
+ 16929 15688
= 16928 16930
all 16931
spec 74 15460 1635
spec 16932 51 16933
spec 16927 16773 16934
subst 16834 16842 16835 16924 16935
subst 16834 16835 16788 16840 16936
refl 16831
law 16938
subst 16833 16825 16788 16937 16939
+ 1 16828
= 16829 16941
= 16827 1
* 51 51
* 51 16773
+ 16944 16945
* 51 15436
+ 16944 16947
= 16948 1
+ 51 16945
+ 51 16947
= 16951 233
spec 56 16773 1635
refl 16950
law 16954
subst 16952 16945 16773 16953 16955
+ 1 16947
= 16948 16957
spec 56 51 1635
refl 16946
law 16960
subst 16958 16944 51 16959 16961
subst 16949 16950 16782 16956 16962
* 51 233
+ 16944 55
= 16964 16965
spec 16260 51 16261
spec 16966 16773 16967
subst 16943 16946 16782 16963 16968
refl 16826
law 16970
subst 16942 16824 16782 16969 16971
subst 16830 16831 16789 16940 16972
* 16784 1
+ 55 15782
= 16974 16975
spec 14971 15460 14972
spec 16976 16782 16977
subst 16787 16826 16789 16973 16978
subst 16787 16789 16776 16823 16979
* 16781 548
* 16784 16764
= 16982 16974
= 16764 1
+ 16773 51
+ 1 15436
= 16801 16986
spec 15 16773 1635
spec 16987 51 16988
s 16773
+ 15436 51
= 1 16991
= 16991 1
+ 16773 0
s 16994
+ 15436 0
s 16996
= 16997 193
add0 16773
law 16999
refl 16995
law 17001
subst 16998 16994 16773 17000 17002
addS 16773 0
law 17004
subst 16993 16995 16990 17003 17005
refl 16985
law 17007
subst 16992 16985 16990 17006 17008
= 16764 193
refl 548
law 17011
subst 17010 70 16773 16896 17012
subst 16984 16990 16985 17009 17013
subst 16984 16985 16782 16989 17014
refl 16981
law 17016
subst 16983 548 16782 17015 17017
* 1 16764
= 16778 17019
= 16777 1
+ 15460 51
spec 16838 51 16839
s 15460
+ 15438 51
= 1 17025
= 17025 1
+ 15460 0
s 17028
+ 15438 0
s 17030
= 17031 193
add0 15460
law 17033
refl 17029
law 17035
subst 17032 17028 15460 17034 17036
addS 15460 0
law 17038
subst 17027 17029 17024 17037 17039
refl 17022
law 17041
subst 17026 17022 17024 17040 17042
= 16777 193
spec 16894 5 16895
refl 553
law 17046
subst 17044 69 15460 17045 17047
subst 17021 17024 17022 17043 17048
subst 17021 17022 16781 17023 17049
refl 554
law 17051
subst 17020 553 16781 17050 17052
subst 16780 16981 16783 17018 17053
subst 16780 16783 16776 16980 17054
subst 16779 554 16776 17055 17052
+ 16775 51
+ 15436 15438
+ 16790 17058
+ 17059 51
= 17060 1
+ 51 16774
+ 16772 17062
+ 16790 233
+ 51 16799
= 17064 17065
* 17 15466
+ 17067 8
+ 17067 1
+ 5 17069
= 17068 17070
all 17071
spec 34 16772 1635
spec 17072 51 17073
spec 17066 16774 17074
+ 16774 51
+ 16772 17076
+ 17058 51
+ 16790 17078
= 17079 16799
= 17078 1
+ 16773 16781
+ 15436 233
= 17083 16816
spec 16808 51 16809
spec 17084 15460 17085
+ 16773 17022
+ 15436 17025
= 17088 16801
refl 17087
law 17090
subst 17089 17022 16781 17023 17091
+ 17058 1
+ 15436 16836
= 17093 17094
+ 15461 5
+ 17096 1
= 17097 16804
all 17098
spec 23 16773 1635
spec 17099 15460 17100
spec 17095 51 17101
subst 17081 17087 17082 17092 17102
subst 17081 17082 17062 17086 17103
refl 17077
law 17105
subst 17080 17076 17062 17104 17106
+ 17059 1
+ 16790 17093
= 17108 17109
+ 17067 5
+ 17111 1
= 17112 17068
all 17113
spec 23 16772 1635
spec 17114 16774 17115
spec 17110 51 17116
subst 17061 17077 17063 17107 17117
subst 17061 17063 16776 17075 17118
s 16775
= 1 17060
+ 16775 0
s 17122
+ 17059 0
s 17124
= 17125 193
add0 16775
law 17127
refl 17123
law 17129
subst 17126 17122 16775 17128 17130
addS 16775 0
law 17132
subst 17061 17123 17120 17131 17133
refl 17057
law 17135
subst 17121 17057 17120 17134 17136
= 16768 193
= 16767 1
* 1 15460
+ 17140 5
+ 1 17141
* 17 17142
* 5 15438
+ 17144 17
+ 5 17145
* 112 17146
= 17147 1
* 17 17141
+ 70 17149
* 112 17145
+ 148 17151
= 17152 1
+ 16773 17149
+ 15436 17151
= 17155 16801
= 17151 1
* 17 17140
+ 17158 69
* 112 17144
+ 17160 495
= 17161 1
+ 16772 69
+ 16790 495
= 17164 16799
refl 17163
law 17166
subst 17165 69 15460 17045 17167
+ 1 495
= 17161 17169
= 17160 1
* 17 15460
* 1 17172
* 5 16149
= 17174 59
= 16149 1
* 15460 17
spec 16910 17 16911
* 69 17
= 16155 15950
refl 17179
law 17181
subst 17180 69 15460 17045 17182
= 1 16155
* 495 1
* 112 70
= 17185 17186
spec 15694 5 15695
spec 17187 17 17188
subst 17184 17179 17172 17189 17182
subst 17176 17179 17177 17183 17190
subst 17176 17177 16771 17178 17191
refl 17173
law 17193
subst 17175 17172 16771 17192 17194
* 16773 15460
spec 16888 15460 16889
* 70 15460
* 148 15438
= 17199 15439
refl 17198
law 17201
subst 17200 70 16773 16896 17202
= 1 17199
spec 16871 15460 16901
subst 17204 17198 17158 17205 17202
subst 17171 17198 17196 17203 17206
subst 17171 17196 17173 17197 17207
subst 17171 17173 16772 17195 17208
refl 17159
law 17210
subst 17170 17158 16772 17209 17211
subst 17162 17163 16788 17168 17212
+ 17144 1
* 112 17214
+ 17160 386
= 17215 17216
spec 15661 17140 15662
spec 17217 5 17218
subst 17157 17159 16788 17213 17219
refl 17154
law 17221
subst 17156 17149 16788 17220 17222
+ 1 17151
= 17152 17224
refl 17150
law 17226
subst 17225 70 16773 16896 17227
subst 17153 17154 16794 17223 17228
spec 15661 1 15662
spec 6906 17141 17230
subst 17148 17150 16794 17229 17231
subst 17148 16794 16775 16811 17232
= 16767 386
= 16766 1
+ 17141 1
+ 17145 5
= 17237 1
+ 17140 13
+ 17144 8
+ 5 17214
= 17240 17241
* 17 15463
+ 17243 8
+ 17243 1
+ 5 17245
= 17244 17246
all 17247
spec 34 17140 1635
spec 17248 1 17249
spec 17242 5 17250
+ 17140 8
+ 17144 18
= 17253 17214
refl 17252
law 17255
subst 17254 8 13 15014 17256
+ 17145 1
+ 17144 25
= 17258 17259
+ 17243 5
+ 17261 1
= 17262 17244
all 17263
spec 23 17140 1635
spec 17264 5 17265
spec 17260 1 17266
subst 17238 17252 17239 17257 17267
subst 17238 17239 17142 17251 17268
= 16766 13
= 16765 1
* 5 16782
* 17 16785
= 17273 1
+ 5 17140
spec 6571 17140 6572
* 5 16773
+ 6883 17277
* 17 15436
+ 6885 17279
= 17280 1
+ 5 17277
+ 17 17279
= 17283 25
= 17279 1
* 64 17
spec 15764 17 15765
* 59 17
* 69 112
= 17289 15950
refl 17288
law 17291
subst 17290 59 64 16864 17292
= 1 17289
spec 84 17 16874
subst 17294 17288 17277 17295 17292
subst 17285 17288 17286 17293 17296
subst 17285 17286 17140 17287 17297
refl 17282
law 17299
subst 17284 17277 17140 17298 17300
+ 1 17279
= 17280 17302
refl 17278
law 17304
subst 17303 6883 5 6891 17305
subst 17281 17282 17275 17301 17306
spec 6903 16773 6909
subst 17274 17278 17275 17307 17308
subst 17274 17275 17141 17276 17309
= 16765 70
refl 549
law 17312
subst 17311 548 16782 17015 17313
subst 17271 17272 17141 17310 17314
refl 550
law 17316
subst 17270 549 17141 17315 17317
subst 17235 17236 17142 17269 17318
refl 551
law 17320
subst 17234 550 17142 17319 17321
subst 17139 17143 16775 17233 17322
refl 552
law 17324
subst 17138 551 16775 17323 17325
subst 16769 17120 17057 17137 17326
subst 16769 17057 16776 17119 17327
subst 16769 16776 554 17056 17328
gen 17329
gen 17330
gen 17331
mp 558 16763 17332
intro 17333
* 257 5
* 12154 1
s 17336
= 17335 17337
imp 17338 89
all 17339
imp 17340 89
imp 17341 89
all 17342
imp 17343 89
= 58 278
imp 17345 89
all 17346
spec 12902 193 1635
spec 368 1 1635
mp 368 17348 17349
= 113 127
imp 17351 89
all 17352
imp 17353 89
imp 764 186
imp 12757 17355
spec 7181 17 7182
spec 17356 112 17357
+ 193 5
= 17359 17
spec 567 5 1635
+ 6 17
= 17362 1
+ 51 13
+ 168 5
= 1 17365
= 17365 1
+ 7165 5
= 17368 1
+ 51 18
= 17370 233
refl 16291
law 17372
subst 17371 8 13 15014 17373
+ 51 25
= 7170 17375
spec 16819 5 16820
spec 17376 1 17377
subst 17369 16291 17364 17374 17378
= 17365 13
refl 7
law 17381
subst 17380 6 6569 6592 17382
subst 17367 7156 17364 17379 17383
subst 17366 7 17364 17384 17382
+ 233 5
spec 16819 1 16820
spec 16818 5 17387
= 17362 42
refl 17359
law 17390
subst 17389 193 233 7209 17391
subst 17363 17386 17364 17388 17392
subst 17363 17364 7 17385 17393
subst 17363 7 17 1635 17394
mp 17360 17361 17395
intro 17396
mp 569 17358 17397
mp 17354 17398 1635
mp 4033 17350 17399
* 8314 5
s 16686
= 17401 17402
imp 17403 89
all 17404
imp 17405 89
imp 17406 89
all 17407
imp 17408 89
* 257 1
* 256 256
* 256 17411
s 17412
= 17410 17413
imp 17414 89
all 17415
= 233 256
imp 17417 89
all 17418
imp 17419 89
spec 493 526 1635
= 233 709
imp 17422 89
all 17423
imp 17424 89
imp 377 17425
imp 14358 17426
spec 384 168 1635
spec 17427 278 17428
mp 14354 17429 14389
mp 12949 17430 1635
mp 17420 17421 17431
* 8391 5
s 16671
= 17433 17434
imp 17435 89
all 17436
imp 17437 89
imp 17438 89
all 17439
imp 17440 89
* 702 17
* 702 8313
* 17442 17443
+ 17444 5
* 8314 17445
= 17446 17402
imp 17447 89
all 17448
imp 17449 89
* 249 5
* 249 256
* 17451 17452
+ 17453 1
spec 17439 17454 1635
* 257 17454
* 12154 17453
s 17457
= 17456 17458
spec 17448 17453 1635
= 17446 1
* 257 17453
+ 17462 17410
* 8314 17444
+ 17464 17401
= 17465 1
+ 17462 17413
* 8313 8313
* 8313 17468
s 17469
+ 17464 17470
= 17471 1
* 655 17453
s 17473
+ 17462 17474
* 10553 17444
s 17476
+ 17464 17477
= 17478 1
+ 257 655
* 17480 17453
s 17481
+ 8314 10553
* 17483 17444
s 17484
* 1 17444
s 17486
= 17485 17487
= 1 12183
= 12183 1
+ 249 168
* 17491 255
s 17492
+ 702 249
* 17494 262
s 17495
= 17496 1
+ 256 655
s 17498
= 1 17483
+ 8314 1
+ 8313 1
s 17502
= 17501 17503
spec 11 256 1635
spec 17504 655 17505
refl 17480
law 17507
subst 17500 17480 17499 17506 17508
= 17496 193
* 17494 1
+ 712 435
= 17511 17512
+ 704 5
* 17514 1
+ 13630 59
= 17515 17516
all 17517
spec 80 249 1635
spec 17518 168 17519
spec 17513 255 17520
refl 17493
law 17522
subst 17510 17492 17498 17521 17523
subst 17497 17499 17480 17509 17524
s 5789
= 12183 17526
+ 249 17
s 17528
= 1 17494
addS 249 17
law 17531
refl 17491
law 17533
subst 17530 17491 17529 17532 17534
= 704 193
+ 702 112
= 1 17537
refl 17528
law 17539
subst 17538 17528 127 1635 17540
refl 702
law 17542
subst 17536 127 17528 17541 17543
subst 14978 17529 17491 17535 17544
refl 12154
law 17546
subst 17527 702 17491 17545 17547
subst 17490 17493 17480 17525 17548
subst 17489 12154 17480 17549 17547
refl 17482
law 17551
subst 17488 17480 12154 17550 17552
+ 17462 17473
s 17554
+ 17464 17476
s 17556
= 17557 193
= 1 17484
* 17483 1
* 8314 1
* 10553 1
+ 17561 17562
= 17560 17563
+ 8391 5
* 17565 1
* 8391 1
+ 17567 59
= 17566 17568
all 17569
spec 80 257 1635
spec 17570 655 17571
spec 17564 17453 17572
refl 17481
law 17574
subst 17559 17481 17554 17573 17575
refl 17555
law 17577
subst 17558 17554 17481 17576 17578
addS 17462 17473
law 17580
subst 17479 17555 17482 17579 17581
subst 17479 17482 17458 17553 17582
+ 17464 193
= 17471 17584
= 1 17476
= 17476 1
* 168 17451
* 255 17452
* 17588 17589
* 262 17443
* 1 17591
= 17592 17469
* 249 17442
= 1 17594
= 17594 1
* 168 5
* 249 17597
* 249 17
* 702 17599
= 17600 712
refl 17598
law 17602
subst 17601 17597 255 1635 17603
+ 17144 15436
+ 15460 17605
+ 5 17606
= 1 17600
= 17600 1
+ 5 15460
* 7230 17610
* 14951 15443
= 17612 1
+ 17610 17605
+ 15443 1
+ 17 16836
= 17615 17616
spec 14722 15460 14723
spec 17617 17605 17618
* 51 17610
* 112 17610
+ 17620 17621
* 51 15443
* 127 15443
+ 17623 17624
= 17625 1
+ 17610 17621
+ 15443 17624
= 17628 17615
= 17624 1
+ 15436 17144
+ 1 15461
= 16805 17632
spec 15 15436 1635
spec 17633 17144 17634
* 112 15460
+ 148 17636
* 127 15438
+ 146 17638
= 17639 1
+ 15436 17636
+ 15461 17638
= 17642 16805
= 17638 1
* 5 495
* 17 15431
= 17646 70
refl 17645
law 17648
subst 17647 495 15438 15855 17649
* 15436 17
* 15461 1
* 17 15307
= 17652 17653
spec 16872 112 16873
spec 17654 17 17655
* 148 17
* 146 112
= 17658 15950
refl 17657
law 17660
subst 17659 148 15436 16190 17661
= 1 17658
* 146 1
* 127 70
= 17664 17665
spec 16165 5 16166
spec 17666 17 17667
subst 17663 17657 17636 17668 17661
subst 17644 17657 17651 17662 17669
subst 17644 17651 17645 17656 17670
subst 17644 17645 17144 17650 17671
refl 17641
law 17673
subst 17643 17636 17144 17672 17674
+ 1 17638
= 17639 17676
refl 17637
law 17678
subst 17677 148 15436 16190 17679
subst 17640 17641 17631 17675 17680
* 127 25
+ 146 15307
= 17682 17683
* 278 8
+ 15309 1329
= 17685 17686
all 17687
spec 74 112 1635
spec 17688 5 17689
spec 17684 15460 17690
subst 17630 17637 17631 17681 17691
subst 17630 17631 17605 17635 17692
refl 17627
law 17694
subst 17629 17621 17605 17693 17695
+ 1 17624
= 17625 17697
= 17623 1
* 51 15460
+ 234 17700
+ 9135 16235
= 17702 1
+ 5 17700
+ 17 16235
= 17705 25
spec 56 15460 1635
refl 17704
law 17708
subst 17706 17700 15460 17707 17709
+ 1 16235
= 17702 17711
refl 17701
law 17713
subst 17712 234 5 16249 17714
subst 17703 17704 17610 17710 17715
spec 16256 15460 16262
subst 17699 17701 17610 17716 17717
refl 17622
law 17719
subst 17698 17620 17610 17718 17720
subst 17626 17627 17614 17696 17721
spec 16357 17610 16358
subst 17613 17622 17614 17722 17723
subst 17613 17614 17607 17619 17724
* 7230 17597
* 14951 17599
= 17727 16355
= 17599 1
* 7165 5
* 7230 17
= 17731 1
+ 234 69
+ 9135 495
= 17734 1
+ 5 69
+ 17 495
= 17737 25
refl 17736
law 17739
subst 17738 69 15460 17045 17740
= 17734 17169
refl 17733
law 17743
subst 17742 234 5 16249 17744
subst 17735 17736 17610 17741 17745
= 16336 16339
spec 14971 17 14972
spec 17747 5 17748
subst 17732 17733 17610 17746 17749
= 17599 16773
= 249 1
spec 12583 51 12584
= 1 6549
= 6549 1
= 15814 193
add0 17
law 17757
refl 6581
law 17759
subst 17756 6580 17 17758 17760
addS 17 0
law 17762
subst 17755 6581 168 17761 17763
refl 6539
law 17765
subst 17754 6539 168 17764 17766
subst 17752 6539 7165 17753 17767
refl 17597
law 17769
subst 17751 168 7165 17768 17770
subst 17729 17730 17610 17750 17771
refl 17726
law 17773
subst 17728 17597 17610 17772 17774
* 1 17599
= 17600 17776
subst 17777 249 7230 15827 17603
subst 17609 17726 17611 17775 17778
subst 17609 17611 17607 17725 17779
subst 17608 17598 17607 17780 17603
+ 5 15436
* 7165 17782
+ 17 15461
* 7230 17784
= 17785 1
+ 15460 17144
+ 17782 17787
+ 15438 17243
+ 17784 17789
= 17790 1
+ 15436 17787
+ 5 17792
+ 15461 17789
+ 17 17794
= 17795 25
= 17794 1
+ 15460 17631
+ 15461 17243
+ 15438 17799
= 17800 16836
refl 17798
law 17802
subst 17801 17631 17605 17635 17803
+ 15461 16836
+ 15438 16805
= 17805 17806
+ 15576 8
+ 15576 1
+ 5 17809
= 17808 17810
all 17811
spec 34 15436 1635
spec 17812 15460 17813
spec 17807 17144 17814
subst 17797 17798 17606 17804 17815
refl 17793
law 17817
subst 17796 17792 17606 17816 17818
+ 17784 1
+ 17 16805
= 17820 17821
spec 14722 15436 14723
spec 17822 17787 17823
subst 17791 17793 17607 17819 17824
* 51 17782
* 17 17782
+ 17826 17827
* 51 17784
* 112 17784
+ 17829 17830
= 17831 1
+ 17782 17827
+ 17784 17830
= 17834 17820
= 17830 1
+ 69 17279
* 112 15461
+ 495 17838
= 17839 1
+ 15460 17279
+ 15438 17838
= 17842 16836
= 17838 1
* 15460 112
spec 16910 112 16911
* 495 127
= 17847 7177
refl 17289
law 17849
subst 17848 69 15460 17045 17850
= 1 17847
spec 17187 112 17188
subst 17852 17289 17279 17853 17850
subst 17844 17289 17845 17851 17854
subst 17844 17845 17144 17846 17855
refl 17841
law 17857
subst 17843 17279 17144 17856 17858
+ 1 17838
= 17839 17860
refl 17837
law 17862
subst 17861 69 15460 17045 17863
subst 17840 17841 17787 17859 17864
* 112 25
+ 495 386
= 17866 17867
spec 15661 5 15662
spec 17868 15436 17869
subst 17836 17837 17787 17865 17870
refl 17833
law 17872
subst 17835 17827 17787 17871 17873
+ 1 17830
= 17831 17875
= 17829 1
+ 234 16947
* 51 15461
+ 9135 17879
= 17880 1
+ 5 16947
+ 17 17879
= 17883 25
spec 56 15436 1635
refl 17882
law 17886
subst 17884 16947 15436 17885 17887
+ 1 17879
= 17880 17889
refl 17878
law 17891
subst 17890 234 5 16249 17892
subst 17881 17882 17782 17888 17893
spec 16256 15436 16262
subst 17877 17878 17782 17894 17895
refl 17828
law 17897
subst 17876 17826 17782 17896 17898
subst 17832 17833 17788 17874 17899
spec 17747 17782 17748
subst 17786 17828 17788 17900 17901
subst 17786 17788 17607 17825 17902
* 7165 17451
* 7230 17442
= 17905 16336
= 17442 1
* 7230 5
* 14951 17
= 17909 1
+ 234 148
+ 9135 146
= 17912 1
+ 5 148
+ 17 146
= 17915 25
refl 17914
law 17917
subst 17916 148 15436 16190 17918
+ 1 146
= 17912 17920
refl 17911
law 17922
subst 17921 234 5 16249 17923
subst 17913 17914 17782 17919 17924
spec 16357 5 16358
subst 17910 17911 17782 17925 17926
= 17442 16773
refl 17451
law 17929
subst 17928 249 7230 15827 17930
subst 17907 17908 17782 17927 17931
refl 17904
law 17933
subst 17906 17451 17782 17932 17934
* 1 17442
= 17594 17936
refl 17588
law 17938
subst 17937 168 7165 17768 17939
subst 17596 17904 17783 17935 17940
subst 17596 17783 17607 17903 17941
subst 17596 17607 17598 17781 17942
subst 17596 17598 256 17604 17943
subst 17595 17588 256 17944 17939
* 8313 1
= 17946 17469
= 1 17591
= 17591 1
* 255 249
* 17950 256
* 262 702
* 17952 8313
* 1 8313
= 17953 17954
= 4606 5789
spec 66 255 1635
spec 17956 249 17957
refl 17951
law 17959
subst 17955 17950 256 17958 17960
= 1 17953
* 17952 1
* 262 712
= 17963 17964
* 291 1
* 290 59
= 17966 17967
all 17968
spec 86 255 1635
spec 17969 249 17970
spec 17965 256 17971
subst 17962 17951 17589 17972 17960
subst 17949 17951 17411 17961 17973
refl 17589
law 17975
subst 17948 17589 17411 17974 17976
refl 17412
law 17978
subst 17947 17411 17589 17977 17979
subst 17593 256 17588 17945 17980
* 17442 1
* 10553 17982
* 17594 4606
= 17983 17984
* 12113 59
* 709 1915
= 17986 17987
all 17988
* 13627 59
* 3976 70
= 17990 17991
all 17992
all 17993
spec 501 168 1635
spec 17994 255 17995
spec 17989 17451 17996
spec 17985 17452 17997
subst 17587 17590 17412 17981 17998
refl 17473
law 18000
subst 17586 17473 17412 17999 18001
refl 17467
law 18003
subst 17585 17412 17473 18002 18004
subst 17472 17475 17458 17583 18005
+ 17464 1
= 17465 18007
refl 17463
law 18009
subst 18008 17410 17413 1635 18010
subst 17466 17467 17458 18006 18011
+ 17444 1
* 8314 18013
+ 17464 17561
= 18014 18015
* 8391 8
+ 17433 17567
= 18017 18018
all 18019
spec 74 257 1635
spec 18020 17453 18021
spec 18016 1 18022
subst 17461 17463 17458 18012 18023
mp 17459 17460 18024
intro 18025
mp 17450 17455 18026
intro 18027
mp 17441 1635 18028
intro 18029
gen 18030
mp 17416 17432 18031
intro 18032
dne 18033
mp 17409 1635 18034
intro 18035
gen 18036
mp 17347 17400 18037
intro 18038
dne 18039
mp 17344 1635 18040
intro 18041
gen 18042
mp 524 1635 18043
intro 18044
dne 18045
intro 18046
intro 18047
intro 18048
intro 18049
gen 18050
gen 18051
gen 18052
gen 18053
mp 547 17334 18054
intro 18055
* 15431 69
= 18057 1
* 112 83
* 112 69
* 127 18060
= 18061 1
* 112 15763
* 146 148
= 1 18064
spec 17666 70 17667
refl 497
law 18067
subst 18065 497 18063 18066 18068
= 18061 15307
= 18060 1
* 17 148
= 1 18072
= 18072 1
= 18072 70
refl 15763
law 18076
subst 18075 70 16773 16896 18077
subst 18074 17277 17140 17298 18078
subst 18073 15763 17140 18079 18077
* 17 64
= 17636 1
* 1 69
= 17645 59
refl 18083
law 18085
subst 18084 69 15460 17045 18086
* 16773 5
spec 16888 5 16889
* 70 5
= 17657 16773
refl 18090
law 18092
subst 18091 70 16773 16896 18093
= 1 17657
spec 16871 5 16901
subst 18095 18090 18081 18096 18093
subst 18082 18090 18088 18094 18097
subst 18082 18088 18083 18089 18098
subst 18082 18083 17140 18087 18099
= 18060 386
refl 83
law 18102
subst 18101 59 64 16864 18103
subst 18071 18081 17140 18100 18104
subst 18071 17140 15763 18080 18105
refl 18059
law 18107
subst 18070 83 15763 18106 18108
subst 18062 18063 497 18069 18109
spec 16164 59 16167
subst 18058 18059 497 18110 18111
gen 18112
gen 18113
gen 18114
gen 18115
mp 502 18056 18116
intro 18117
spec 484 1 1635
mp 377 18119 1635
* 168 1
* 17 16770
s 18122
= 18121 18123
imp 18124 89
all 18125
imp 18126 89
s 59
* 6 18128
= 18129 488
spec 18125 18128 1635
s 64
* 193 18132
* 1 1
* 1 18134
s 18135
= 18133 18136
subst 4346 5 193 1635 4470
* 6 5
s 18139
* 11406 18140
= 18141 1
+ 18134 18135
+ 18134 18143
+ 18134 18144
+ 1 18145
+ 1 18146
+ 1 18147
+ 51 18148
+ 51 18149
* 193 193
* 193 18151
s 18152
* 6 6
* 6 18154
s 18155
= 1 18156
= 18156 1
+ 18149 51
+ 486 487
+ 486 18160
+ 486 18161
+ 5 18162
+ 5 18163
+ 5 18164
+ 51 18165
+ 18166 51
= 18167 1
+ 18148 51
+ 51 18169
+ 18165 51
+ 51 18171
= 18172 233
= 18171 1
+ 51 18147
+ 1 18175
spec 16292 18147 16294
+ 18147 51
+ 1 18178
+ 18164 51
+ 5 18180
= 18181 8
= 18180 1
+ 51 18146
+ 1 18184
spec 16292 18146 16294
+ 18146 51
+ 1 18187
+ 18163 51
+ 5 18189
= 18190 8
= 18189 1
+ 51 18145
+ 1 18193
spec 16292 18145 16294
+ 18145 51
+ 1 18196
+ 18162 51
+ 5 18198
= 18199 8
= 18198 1
+ 51 18144
+ 18134 18202
+ 486 233
+ 486 1
+ 51 18205
= 18204 18206
+ 16770 8
+ 16770 1
+ 5 18209
= 18208 18210
all 18211
spec 34 18134 1635
spec 18212 51 18213
spec 18207 18144 18214
+ 18144 51
+ 18134 18216
+ 18161 51
+ 486 18218
= 18219 18205
= 18218 1
+ 51 18143
+ 18134 18222
spec 18207 18143 18214
+ 18143 51
+ 18134 18225
+ 18160 51
+ 486 18227
= 18228 18205
= 18227 1
+ 51 18135
+ 18134 18231
spec 18207 18135 18214
+ 18135 51
+ 18134 18234
+ 487 51
+ 486 18236
= 18237 18205
+ 487 1
+ 1 487
= 18239 18240
spec 15 18135 1635
spec 18241 51 18242
refl 18235
law 18244
subst 18238 18234 18231 18243 18245
+ 18160 1
+ 486 18239
= 18247 18248
+ 16770 5
+ 18250 1
= 18251 18208
all 18252
spec 23 18134 1635
spec 18253 18135 18254
spec 18249 51 18255
subst 18230 18235 18232 18246 18256
subst 18230 18232 18222 18233 18257
refl 18226
law 18259
subst 18229 18225 18222 18258 18260
+ 18161 1
+ 486 18247
= 18262 18263
spec 18253 18143 18254
spec 18264 51 18265
subst 18221 18226 18223 18261 18266
subst 18221 18223 18202 18224 18267
refl 18217
law 18269
subst 18220 18216 18202 18268 18270
+ 18162 1
+ 486 18262
= 18272 18273
spec 18253 18144 18254
spec 18274 51 18275
subst 18201 18217 18203 18271 18276
subst 18201 18203 18193 18215 18277
refl 18197
law 18279
subst 18200 18196 18193 18278 18280
+ 18163 1
+ 5 18272
= 18282 18283
spec 22 18145 14764
spec 18284 51 18285
subst 18192 18197 18194 18281 18286
subst 18192 18194 18184 18195 18287
refl 18188
law 18289
subst 18191 18187 18184 18288 18290
+ 18164 1
+ 5 18282
= 18292 18293
spec 22 18146 14764
spec 18294 51 18295
subst 18183 18188 18185 18291 18296
subst 18183 18185 18175 18186 18297
refl 18179
law 18299
subst 18182 18178 18175 18298 18300
+ 18165 1
+ 5 18292
= 18302 18303
spec 22 18147 14764
spec 18304 51 18305
subst 18174 18179 18176 18301 18306
subst 18174 18176 18149 18177 18307
refl 18170
law 18309
subst 18173 18169 18149 18308 18310
+ 18166 1
+ 51 18302
= 18312 18313
spec 16819 18148 16820
spec 18314 51 18315
subst 18168 18170 18150 18311 18316
s 18149
= 1 18167
+ 18149 0
s 18320
+ 18166 0
s 18322
= 18323 193
add0 18149
law 18325
refl 18321
law 18327
subst 18324 18320 18149 18326 18328
addS 18149 0
law 18330
subst 18168 18321 18318 18329 18331
refl 18159
law 18333
subst 18319 18159 18318 18332 18334
= 18156 193
= 18155 1
+ 1 18134
+ 1 18338
+ 51 18339
* 233 18340
+ 5 486
+ 5 18342
+ 51 18343
* 6569 18344
= 18345 1
+ 1 18144
+ 18340 18347
+ 5 18161
+ 18344 18349
= 18350 1
+ 18339 18347
+ 51 18352
+ 18343 18349
+ 51 18354
= 18355 233
= 18354 1
+ 18338 18347
+ 1 18358
+ 18342 18349
+ 5 18360
= 18361 8
= 18360 1
+ 18134 18347
+ 1 18364
+ 486 18349
+ 5 18366
= 18367 8
+ 486 8
+ 5 18205
= 18369 18370
spec 18212 1 18213
spec 18371 18144 18372
refl 18365
law 18374
subst 18368 18364 18146 18373 18375
+ 18342 1
= 18377 18370
spec 22 18134 14764
spec 18378 18347 18379
subst 18363 18365 18147 18376 18380
refl 18359
law 18382
subst 18362 18358 18147 18381 18383
+ 18343 1
+ 5 18377
= 18385 18386
spec 22 18338 14764
spec 18387 18347 18388
subst 18357 18359 18148 18384 18389
refl 18353
law 18391
subst 18356 18352 18148 18390 18392
+ 18344 1
+ 51 18385
= 18394 18395
spec 16819 18339 16820
spec 18396 18347 18397
subst 18351 18353 18149 18393 18398
* 51 18340
* 1 18340
+ 18400 18401
* 51 18344
* 5 18344
+ 18403 18404
= 18405 1
+ 18340 18401
+ 18344 18404
= 18408 18394
= 18404 1
* 1 18339
+ 52 18411
* 5 18343
+ 6883 18413
= 18414 1
+ 1 18411
+ 5 18413
= 18417 8
= 18413 1
* 1 18338
+ 18134 18420
* 5 18342
+ 486 18422
= 18423 18205
* 5 8
+ 486 59
= 18425 18426
spec 73 1 14857
spec 18427 18134 18428
refl 18421
law 18430
subst 18424 18420 18143 18429 18431
spec 18427 18338 18428
subst 18419 18421 18144 18432 18433
refl 18416
law 18435
subst 18418 18411 18144 18434 18436
+ 1 18413
= 18414 18438
refl 18412
law 18440
subst 18439 52 1 7296 18441
subst 18415 18416 18347 18437 18442
spec 14871 18339 14872
subst 18410 18412 18347 18443 18444
refl 18407
law 18446
subst 18409 18401 18347 18445 18447
+ 1 18404
= 18405 18449
= 18403 1
* 51 18339
+ 16944 18452
* 51 18343
+ 16944 18454
= 18455 1
+ 51 18452
+ 51 18454
= 18458 233
= 18454 1
* 51 18338
+ 55 18461
* 51 18342
+ 234 18463
= 18464 1
+ 1 18461
+ 5 18463
= 18467 8
= 18463 1
* 51 18134
+ 55 18470
* 51 486
+ 234 18472
= 18473 1
+ 1 18470
+ 5 18472
= 18476 8
spec 56 18134 1635
refl 18475
law 18479
subst 18477 18470 18134 18478 18480
+ 1 18472
= 18473 18482
refl 18471
law 18484
subst 18483 55 1 15366 18485
subst 18474 18475 18338 18481 18486
spec 16260 1 16261
spec 16259 18134 18488
subst 18469 18471 18338 18487 18489
refl 18466
law 18491
subst 18468 18461 18338 18490 18492
+ 1 18463
= 18464 18494
refl 18462
law 18496
subst 18495 55 1 15366 18497
subst 18465 18466 18339 18493 18498
spec 16259 18338 18488
subst 18460 18462 18339 18499 18500
refl 18457
law 18502
subst 18459 18452 18339 18501 18503
+ 1 18454
= 18455 18505
refl 18453
law 18507
subst 18506 16944 51 16959 18508
subst 18456 18457 18340 18504 18509
spec 16966 18339 16967
subst 18451 18453 18340 18510 18511
refl 18402
law 18513
subst 18450 18400 18340 18512 18514
subst 18406 18407 18348 18448 18515
spec 14971 1 14972
spec 14970 18340 18517
subst 18346 18402 18348 18516 18518
subst 18346 18348 18149 18399 18519
* 233 18151
* 6569 18154
= 18522 14968
= 18154 1
* 233 233
* 6569 6569
= 18526 1
+ 233 18338
spec 16818 18338 17387
* 1 233
+ 16964 18530
* 51 6569
* 5 6569
+ 18532 18533
= 18534 1
+ 233 18530
+ 6569 18533
= 18537 7156
= 18533 1
+ 52 18134
+ 6883 486
+ 1 486
= 18541 18542
refl 18540
law 18544
subst 18543 52 1 7296 18545
spec 14871 1 14872
subst 18539 18540 18338 18546 18547
refl 18536
law 18549
subst 18538 18530 18338 18548 18550
+ 1 18533
= 18534 18552
= 18532 1
+ 16944 234
= 18555 1
+ 51 55
+ 51 234
= 18558 233
refl 18557
law 18560
subst 18559 55 1 15366 18561
+ 1 234
= 18555 18563
refl 16965
law 18565
subst 18564 16944 51 16959 18566
subst 18556 18557 233 18562 18567
spec 16966 1 16967
subst 18554 16965 233 18568 18569
refl 18531
law 18571
subst 18553 16964 233 18570 18572
subst 18535 18536 18528 18551 18573
spec 14970 233 18517
subst 18527 18531 18528 18574 18575
subst 18527 18528 18340 18529 18576
* 233 193
* 6569 6
= 18579 14968
refl 18578
law 18581
subst 18580 193 233 7209 18582
* 1 6
= 18154 18584
refl 18151
law 18586
subst 18585 193 233 7209 18587
subst 18524 18578 18525 18583 18588
subst 18524 18525 18340 18577 18589
refl 18521
law 18591
subst 18523 18151 18340 18590 18592
* 1 18154
= 18155 18594
refl 18152
law 18596
subst 18595 193 233 7209 18597
subst 18337 18521 18341 18593 18598
subst 18337 18341 18149 18520 18599
refl 18153
law 18601
subst 18336 18152 18149 18600 18602
subst 18158 18318 18159 18335 18603
subst 18158 18159 18150 18317 18604
subst 18157 18153 18150 18605 18602
+ 51 233
+ 51 18338
* 18607 18608
+ 51 6569
+ 51 18342
* 18610 18611
= 18612 1
+ 1 18347
+ 51 18614
+ 18608 18615
+ 5 18349
+ 51 18617
+ 18611 18618
= 18619 1
+ 18338 18615
+ 51 18621
+ 18342 18618
+ 51 18623
= 18624 233
= 18623 1
+ 18134 18615
+ 1 18627
+ 486 18618
+ 5 18629
= 18630 8
= 18629 1
+ 18134 18614
+ 51 18633
+ 486 18617
+ 51 18635
= 18636 233
= 18635 1
spec 18371 18347 18372
subst 18638 18365 18147 18376 18639
refl 18634
law 18641
subst 18637 18633 18147 18640 18642
spec 18207 18614 18214
subst 18632 18634 18175 18643 18644
refl 18628
law 18646
subst 18631 18627 18175 18645 18647
spec 18378 18615 18379
subst 18626 18628 18176 18648 18649
subst 18626 18176 18149 18177 18650
refl 18622
law 18652
subst 18625 18621 18149 18651 18653
+ 18611 1
+ 51 18377
= 18655 18656
spec 16819 18338 16820
spec 18657 18615 18658
subst 18620 18622 18150 18654 18659
* 51 18608
* 233 18608
+ 18661 18662
* 51 18611
* 6569 18611
+ 18664 18665
= 18666 1
+ 18608 18662
+ 18611 18665
= 18669 18655
= 18665 1
+ 1 18143
+ 18608 18672
+ 5 18160
+ 18611 18674
= 18675 1
+ 18338 18672
+ 51 18677
+ 18342 18674
+ 51 18679
= 18680 233
= 18679 1
+ 18134 18672
+ 1 18683
+ 486 18674
+ 5 18685
= 18686 8
spec 18371 18143 18372
refl 18684
law 18689
subst 18687 18683 18347 18688 18690
spec 18378 18672 18379
subst 18682 18684 18614 18691 18692
refl 18678
law 18694
subst 18681 18677 18614 18693 18695
spec 18657 18672 18658
subst 18676 18678 18615 18696 18697
* 1 18608
+ 18661 18699
* 5 18611
+ 18664 18701
= 18702 1
+ 18608 18699
+ 18611 18701
= 18705 18655
= 18701 1
+ 52 18420
+ 6883 18422
= 18709 1
+ 1 18420
+ 5 18422
= 18712 8
refl 18711
law 18714
subst 18713 18420 18143 18429 18715
+ 1 18422
= 18709 18717
refl 18708
law 18719
subst 18718 52 1 7296 18720
subst 18710 18711 18672 18716 18721
spec 14871 18338 14872
subst 18707 18708 18672 18722 18723
refl 18704
law 18725
subst 18706 18699 18672 18724 18726
+ 1 18701
= 18702 18728
= 18664 1
+ 16944 18461
+ 16944 18463
= 18732 1
+ 51 18461
+ 51 18463
= 18735 233
refl 18734
law 18737
subst 18736 18461 18338 18490 18738
= 18732 18494
refl 18731
law 18741
subst 18740 16944 51 16959 18742
subst 18733 18734 18608 18739 18743
spec 16966 18338 16967
subst 18730 18731 18608 18744 18745
refl 18700
law 18747
subst 18729 18661 18608 18746 18748
subst 18703 18704 18673 18727 18749
spec 14970 18608 18517
subst 18671 18700 18673 18750 18751
subst 18671 18673 18615 18698 18752
refl 18668
law 18754
subst 18670 18662 18615 18753 18755
+ 1 18665
= 18666 18757
refl 18663
law 18759
subst 18758 18661 18608 18746 18760
subst 18667 18668 18616 18756 18761
* 18610 1
+ 55 14968
= 18763 18764
spec 14971 233 14972
spec 18765 18608 18766
subst 18613 18663 18616 18762 18767
subst 18613 18616 18150 18660 18768
* 193 1
s 18770
* 18607 18771
* 18610 18140
= 18773 18763
= 18140 1
+ 18338 51
+ 18342 51
= 18777 1
+ 51 18134
+ 1 18779
spec 16292 18134 16294
+ 18134 51
+ 1 18782
+ 486 51
+ 5 18784
= 18785 8
= 18205 18542
spec 15 18134 1635
spec 18787 51 18788
refl 18783
law 18790
subst 18786 18782 18779 18789 18791
spec 18378 51 18379
subst 18778 18783 18780 18792 18793
subst 18778 18780 18608 18781 18794
s 18338
= 1 18777
+ 18338 0
s 18798
+ 18342 0
s 18800
= 18801 193
add0 18338
law 18803
refl 18799
law 18805
subst 18802 18798 18338 18804 18806
addS 18338 0
law 18808
subst 18778 18799 18796 18807 18809
refl 18776
law 18811
subst 18797 18776 18796 18810 18812
= 18140 193
= 18139 1
* 233 1
* 6569 5
= 18817 1
+ 55 18134
+ 234 486
= 18820 18542
refl 18819
law 18822
subst 18821 55 1 15366 18823
spec 14970 1 18517
subst 18818 18819 18338 18824 18825
= 18139 64
refl 18770
law 18828
subst 18827 193 233 7209 18829
subst 18815 18816 18338 18826 18830
refl 18771
law 18832
subst 18814 18770 18338 18831 18833
subst 18775 18796 18776 18813 18834
subst 18775 18776 18608 18795 18835
refl 18772
law 18837
subst 18774 18771 18608 18836 18838
* 1 18140
= 18141 18840
s 193
= 11406 1
+ 233 51
+ 6569 51
= 18845 1
+ 51 7190
+ 51 6561
= 18848 233
refl 18847
law 18850
subst 18849 7190 233 7192 18851
spec 16818 51 17387
subst 18846 18847 18607 18852 18853
s 233
= 1 18845
+ 233 0
s 18857
+ 6569 0
s 18859
= 18860 193
add0 233
law 18862
refl 18858
law 18864
subst 18861 18857 233 18863 18865
addS 233 0
law 18867
subst 18846 18858 18855 18866 18868
refl 18844
law 18870
subst 18856 18844 18855 18869 18871
= 11406 193
refl 18842
law 18874
subst 18873 193 233 7209 18875
subst 18843 18855 18844 18872 18876
subst 18843 18844 18607 18854 18877
* 18842 18771
refl 18879
law 18880
subst 18841 18842 18607 18878 18881
subst 18142 18772 18609 18839 18882
subst 18142 18609 18150 18769 18883
subst 18142 18150 18153 18606 18884
subst 18137 193 5 18138 18885
mp 18130 18131 18886
intro 18887
mp 18127 1635 18888
intro 18889
gen 18890
mp 196 18120 18891
intro 18892
dne 18893
intro 18894
gen 18895
mp 494 18118 18896
intro 18897
spec 198 1 1635
= 0 1
imp 18900 89
imp 377 18901
spec 189 0 1635
spec 18902 1 18903
mp 377 18904 1635
subst 4527 1 0 1635 4535
mp 18900 18905 18906
intro 18907
mp 192 18899 18908
intro 18909
gen 18910
mp 485 18898 18911
intro 18912
imp 463 89
all 18914
= 13436 17
imp 18916 89
all 18917
imp 18918 89
imp 18919 89
imp 277 18920
imp 18921 89
imp 18922 89
all 18923
imp 18924 89
* 193 5
spec 447 18926 1635
spec 18925 17 18927
imp 287 89
all 18929
imp 18930 89
spec 18929 1 1635
imp 13443 287
* 527 1
+ 18934 5
= 18935 255
imp 18936 89
all 18937
imp 18938 89
imp 18939 89
imp 7784 18940
imp 18941 89
imp 18942 7793
all 18943
= 456 262
imp 18945 89
all 18946
imp 18947 89
imp 18948 89
imp 454 18949
imp 18950 89
imp 18951 7803
all 18952
all 18953
spec 476 112 1635
spec 18954 17 18955
spec 18944 5 18956
spec 18933 1 18957
mp 463 18958 1635
mp 472 18932 18959
intro 18960
mp 18931 1635 18961
intro 18962
gen 18963
mp 18915 18928 18964
intro 18965
dne 18966
gen 18967
gen 18968
gen 18969
mp 483 18913 18970
intro 18971
mp 462 1635 13570
intro 18973
dne 18974
mp 454 1635 18975
mp 460 1635 1635
intro 18977
intro 18978
mp 462 1635 18979
intro 18980
dne 18981
spec 607 1 1635
= 1 13583
subst 18984 456 127 1635 13591
subst 3674 456 465 13592 18985
mp 466 18983 18986
intro 18987
mp 609 1635 18988
intro 18989
gen 18990
mp 459 18982 18991
intro 18992
dne 18993
mp 469 18976 18994
intro 18995
intro 18996
gen 18997
gen 18998
gen 18999
gen 19000
mp 477 18972 19001
intro 19002
= 436 168
imp 19004 89
all 19005
imp 19006 89
imp 19007 89
imp 434 19008
imp 19009 89
imp 19010 89
all 19011
imp 19012 89
imp 446 19013
all 19014
= 7 168
imp 19016 89
all 19017
imp 19018 89
+ 18121 5
= 19020 0
imp 19021 89
all 19022
imp 19023 89
imp 19024 89
imp 19019 19025
imp 19026 89
imp 19027 89
all 19028
imp 19029 89
ind 446
+ 58 0
= 19032 0
imp 19033 89
all 19034
imp 19035 89
imp 19036 89
imp 368 19037
imp 19038 89
spec 19028 0 1635
mp 368 1635 17349
* 193 0
+ 19042 0
= 19043 0
spec 19034 0 1635
* 6 0
+ 19046 0
= 19047 1
mul0 193
law 19049
add0 19042
law 19051
subst 19048 19042 0 19050 19052
mp 19044 19045 19053
intro 19054
mp 19036 19041 19055
intro 19056
mp 19039 19040 19057
intro 19058
mp 19030 19031 19059
+ 712 5
= 19061 249
imp 19062 89
all 19063
imp 19064 89
imp 19065 89
imp 16451 19066
imp 19067 89
imp 19068 89
all 19069
imp 19070 89
mp 440 1635 1635
intro 19072
intro 19073
mp 442 1635 19074
intro 19075
dne 19076
+ 13630 5
= 19078 702
imp 19079 89
all 19080
imp 19081 89
imp 19082 89
imp 16534 19083
imp 19084 89
imp 19085 89
all 19086
imp 19087 89
= 6 249
imp 19089 89
s 168
+ 19091 1
= 19092 702
imp 19093 89
all 19094
imp 19095 89
+ 712 168
= 19097 249
imp 19098 89
all 19099
imp 19100 89
imp 19101 89
imp 19096 19102
imp 19103 89
spec 19086 6 1635
imp 6565 89
= 6265 5
imp 19107 89
all 19108
imp 19109 89
imp 19106 19110
imp 1610 19111
spec 210 6 1635
spec 19112 249 19113
mp 12773 19114 1635
mp 19090 19115 1635
mp 19096 1635 19116
+ 435 6
= 19118 168
spec 19099 1 1635
+ 709 168
= 19121 1
s 436
s 13614
= 19124 193
refl 19123
law 19126
subst 19125 436 17 1635 19127
addS 435 5
law 19129
subst 19122 19123 168 19128 19130
mp 19119 19120 19131
intro 19132
mp 19101 19117 19133
intro 19134
mp 19104 19105 19135
intro 19136
mp 19088 1635 19137
intro 19138
+ 712 0
= 19140 249
imp 19141 89
all 19142
imp 19143 89
imp 19144 89
imp 14358 19145
imp 19146 89
spec 19086 0 1635
spec 368 112 1635
mp 14358 1635 19149
* 249 193
+ 19151 0
= 19152 168
spec 19142 193 1635
+ 14047 0
= 19155 1
+ 435 249
= 13891 1
+ 64 1
+ 64 168
= 19159 19160
= 1 702
= 1 168
refl 6
law 19164
subst 19163 6 249 1635 19165
refl 249
law 19167
subst 19162 249 6 19166 19168
+ 58 6
refl 19170
law 19171
subst 19161 6 249 19169 19172
subst 19158 19118 168 19131 19173
mulS 249 1
law 19175
add0 19151
law 19177
subst 19156 19151 19157 19176 19178
subst 19156 19157 168 19174 19179
mp 19153 19154 19180
intro 19181
mp 19144 19150 19182
intro 19183
mp 19147 19148 19184
intro 19185
mp 19088 1635 19186
intro 19187
mp 19090 19139 19188
intro 19189
dne 19190
mp 19088 1635 19191
intro 19192
gen 19193
mp 439 19077 19194
intro 19195
dne 19196
intro 19197
mp 442 1635 13780
intro 19199
dne 19200
mp 434 19198 19201
mp 19071 1635 19202
intro 19203
gen 19204
mp 445 1635 19205
intro 19206
dne 19207
intro 19208
gen 19209
mp 19015 19060 19210
gen 19211
mp 448 19003 19212
intro 19213
= 8 249
imp 19215 89
all 19216
imp 19217 89
imp 19218 416
imp 377 19219
all 19220
imp 19221 420
imp 19222 89
imp 19223 89
imp 377 19224
imp 19225 89
imp 19226 89
all 19227
imp 19228 89
imp 428 19229
all 19230
= 8 0
imp 19232 89
all 19233
imp 19234 89
imp 19235 416
imp 377 19236
all 19237
imp 19238 200
imp 19239 89
imp 19240 89
imp 377 19241
imp 19242 89
imp 19243 89
all 19244
imp 19245 89
ind 428
= 59 168
imp 19248 89
all 19249
imp 19250 89
imp 19235 19251
imp 377 19252
all 19253
imp 102 89
imp 19254 19255
imp 19256 89
imp 19257 89
imp 368 19258
imp 19259 89
spec 19244 193 1635
= 233 0
imp 19262 89
all 19263
imp 19264 89
spec 181 0 1635
spec 7366 1 7367
spec 7365 0 19267
mp 377 19268 1635
mp 19235 19269 1635
mp 19265 19266 19270
intro 19271
dne 19272
intro 19273
intro 19274
gen 19275
mp 19254 1635 19276
mp 102 19277 3553
intro 19278
mp 19257 19041 19279
intro 19280
mp 19260 19261 19281
intro 19282
mp 19246 19247 19283
= 8 702
imp 19285 89
all 19286
imp 19287 89
imp 19288 416
imp 377 19289
all 19290
imp 764 89
imp 19291 19292
imp 19293 89
imp 19294 89
imp 377 19295
imp 19296 89
imp 19297 89
all 19298
imp 19299 89
* 5 168
= 233 19301
imp 19302 89
all 19303
imp 19304 89
* 17 249
= 59 19306
imp 19307 89
all 19308
imp 19309 89
imp 19218 19310
imp 377 19311
all 19312
= 113 19301
imp 19314 89
all 19315
imp 19316 89
imp 19317 89
imp 19313 19318
imp 19319 89
imp 19320 89
imp 19305 19321
imp 19322 89
spec 19298 18584 1635
= 233 168
imp 19325 89
all 19326
imp 19327 89
spec 384 1 1635
spec 383 6 19329
mp 377 19330 1635
spec 368 5 1635
mp 19328 19331 19332
mp 19305 1635 19333
imp 19163 89
= 70 112
imp 19336 89
all 19337
imp 19338 89
= 70 148
imp 19340 89
all 19341
imp 19342 89
imp 19339 19343
spec 397 1 1635
spec 396 5 19345
spec 19344 168 19346
imp 510 562
imp 377 19348
spec 19349 1 1635
mp 377 19350 1635
spec 399 17 16652
spec 209 168 14153
mp 19218 19353 1635
mp 19335 19354 1635
mp 434 19352 19355
mp 412 19351 19356
mp 416 19347 19357
mp 19310 1635 19358
intro 19359
= 64 19301
spec 19308 5 1635
= 16773 19306
subst 4527 1 168 1635 4535
* 1 249
= 435 19365
spec 66 168 1635
spec 19366 5 19367
subst 19363 168 1 19364 19368
mp 19361 19362 19369
intro 19370
mp 19310 1635 19371
intro 19372
mp 19335 19360 19373
intro 19374
dne 19375
intro 19376
intro 19377
gen 19378
mp 19313 1635 19379
= 8 19301
imp 19381 89
all 19382
imp 19383 89
spec 12575 1 12576
spec 3345 18584 19385
mp 121 19386 1635
spec 407 1 1635
spec 406 6 19388
mp 19328 19389 19332
mp 19384 19387 19390
mp 19317 19380 19391
intro 19392
mp 19320 19334 19393
intro 19394
mp 19323 19324 19395
intro 19396
intro 19397
mp 121 1635 1635
intro 19399
intro 19400
mp 421 1635 19401
intro 19402
dne 19403
mp 121 19398 19404
intro 19405
mp 419 1635 1635
intro 19407
intro 19408
mp 421 1635 19409
intro 19410
dne 19411
mp 419 19406 19412
intro 19413
mp 422 1635 1635
intro 19415
intro 19416
mp 424 1635 19417
intro 19418
dne 19419
mp 422 19414 19420
intro 19421
mp 424 1635 12735
intro 19423
dne 19424
mp 377 19422 19425
intro 19426
mp 425 19427 1635
mp 19300 1635 19428
intro 19429
gen 19430
mp 427 1635 19431
intro 19432
dne 19433
intro 19434
gen 19435
mp 19231 19284 19436
gen 19437
mp 430 19214 19438
intro 19439
= 113 7318
imp 19441 89
all 19442
imp 19443 89
imp 7327 121
imp 19444 19445
spec 3346 6883 3347
spec 19446 59 19447
= 5 6883
spec 14160 6883 14161
= 1 6885
refl 6883
law 19452
subst 19451 6883 5 6891 19453
mp 19449 19450 19454
mp 7282 19448 19455
= 7319 148
imp 19457 89
all 19458
imp 19459 89
imp 377 19460
imp 6629 19461
spec 6978 51 6990
spec 19462 1 19463
mp 6625 19464 6666
mp 377 19465 1635
mp 7341 19456 19466
intro 19467
gen 19468
gen 19469
mp 408 19440 19470
intro 19471
= 6540 6561
imp 19473 89
all 19474
imp 19475 89
= 15528 18
imp 19477 89
all 19478
imp 19479 89
imp 19480 3343
all 19481
spec 166 5 1635
spec 19482 1 19483
spec 164 51 19484
= 169 6561
imp 19486 89
all 19487
imp 19488 89
= 6540 168
imp 19490 89
all 19491
imp 19492 89
= 6554 249
imp 19494 89
all 19495
imp 19496 89
imp 1610 6558
imp 19497 19498
spec 6618 6 6619
spec 19499 7190 19500
= 6561 6
imp 6577 6558
spec 110 6561 1635
spec 19503 6 19504
subst 19163 6 6569 6592 19165
subst 6577 6569 6 19506 6573
mp 19502 19505 19507
mp 19493 19501 19508
= 7 6561
imp 19510 89
all 19511
imp 19512 89
= 250 168
imp 19514 89
all 19515
imp 19516 89
imp 186 1610
imp 19517 19518
spec 6534 193 6536
spec 19519 7190 19520
mp 173 19521 1635
= 193 7190
spec 7187 7190 7188
subst 7193 7190 233 7192 7207
subst 7186 233 7190 19525 7209
mp 19523 19524 19526
mp 19513 19522 19527
mp 19489 19509 19528
mp 19476 19485 19529
intro 19530
gen 19531
gen 19532
mp 401 19472 19533
intro 19534
= 15307 495
imp 19536 89
all 19537
imp 19538 89
* 112 64
= 19540 69
spec 19537 64 1635
* 127 15460
= 19543 1
* 386 5
* 1369 17
= 19546 16773
refl 19545
law 19548
subst 19547 386 17 1635 19549
= 1 19546
spec 16165 1 16166
spec 15693 5 19552
subst 19551 19545 19540 19553 19549
subst 19544 19545 69 19550 19554
mp 19541 19542 19555
intro 19556
mp 19539 1635 19557
intro 19558
gen 19559
mp 389 1635 19560
intro 19561
dne 19562
intro 19563
gen 19564
gen 19565
gen 19566
mp 398 19535 19567
intro 19568
+ 16944 1
= 19570 69
imp 19571 89
all 19572
imp 19573 89
= 233 16944
imp 19575 89
all 19576
imp 19577 89
= 19570 5
imp 19579 89
all 19580
imp 19581 89
imp 19582 377
imp 19578 19583
spec 7366 16944 7367
spec 19584 59 19585
= 51 16944
= 51 1
imp 19588 377
spec 110 51 1635
spec 19589 16944 19590
= 1 16944
refl 16944
law 19593
subst 19592 16944 51 16959 19594
mp 19587 19591 19595
mp 19578 19586 19596
= 19570 148
imp 19598 89
all 19599
imp 19600 89
imp 377 19601
imp 636 19602
= 14369 1369
imp 19604 89
all 19605
imp 19606 89
imp 108 19607
imp 506 19608
all 19609
spec 14384 5 14385
spec 19610 51 19611
spec 19603 1 19612
mp 373 19613 1635
mp 377 19614 1635
mp 19574 19597 19615
intro 19616
intro 19617
gen 19618
gen 19619
mp 385 19569 19620
intro 19621
imp 97 368
spec 175 0 1635
spec 19623 1 19624
mp 97 19625 5717
gen 19626
mp 369 19622 19627
intro 19628
= 51 225
imp 19630 89
all 19631
imp 19632 89
imp 19633 89
imp 223 19634
imp 19635 89
= 51 264
imp 19637 89
all 19638
imp 19639 89
imp 19640 89
imp 261 19641
imp 19642 89
* 17 290
+ 19644 6089
s 19645
+ 19646 1
= 19647 297
imp 19648 89
all 19649
imp 19650 89
+ 302 19645
= 51 19652
imp 19653 89
all 19654
imp 19655 89
imp 19656 89
imp 19651 19657
imp 19658 89
+ 17 4605
s 19660
+ 19661 1
= 19662 316
imp 19663 89
all 19664
imp 19665 89
+ 321 19660
= 278 19667
imp 19668 89
all 19669
imp 19670 89
imp 19671 89
imp 19666 19672
imp 19673 89
imp 19674 89
imp 19659 19675
imp 19676 89
imp 287 19677
imp 19643 19678
imp 254 19679
all 19680
all 19681
all 19682
imp 19636 339
imp 19684 89
imp 19685 89
imp 19683 19686
imp 19687 89
imp 19688 89
imp 248 19689
imp 19690 89
imp 19691 89
imp 19636 19692
imp 19693 89
imp 19694 89
all 19695
imp 19696 89
imp 19697 89
all 19698
imp 19699 89
imp 19700 89
all 19701
imp 19702 89
spec 360 51 1635
s 16944
= 217 19705
imp 19706 89
all 19707
imp 19708 89
* 1 19705
+ 19710 51
= 51 19711
imp 19712 89
all 19713
imp 19714 89
imp 19715 89
imp 19709 19716
imp 19717 89
* 249 51
s 19719
= 169 19720
imp 19721 89
all 19722
imp 19723 89
* 1 19720
+ 19725 17
= 51 19726
imp 19727 89
all 19728
imp 19729 89
imp 19730 89
imp 19724 19731
imp 19732 89
s 6073
+ 19734 1
* 295 51
s 19736
= 19735 19737
imp 19738 89
all 19739
imp 19740 89
* 1 19737
+ 19742 6073
= 51 19743
imp 19744 89
all 19745
imp 19746 89
imp 19747 89
imp 19741 19748
imp 19749 89
s 5990
+ 19751 1
= 19752 316
imp 19753 89
all 19754
imp 19755 89
+ 321 5990
= 278 19757
imp 19758 89
all 19759
imp 19760 89
imp 19761 89
imp 19756 19762
imp 19763 89
imp 19764 89
imp 19750 19765
imp 19766 89
imp 287 19767
imp 19733 19768
imp 254 19769
all 19770
all 19771
all 19772
imp 19718 339
imp 19774 89
imp 19775 89
imp 19773 19776
imp 19777 89
imp 19778 89
imp 248 19779
imp 19780 89
imp 19781 89
imp 19718 19782
imp 19783 89
imp 19784 89
all 19785
imp 19786 89
imp 19787 89
all 19788
imp 19789 89
spec 19701 51 1635
= 0 241
imp 19792 89
all 19793
imp 19794 89
imp 19795 89
imp 239 19796
imp 19797 89
= 0 280
imp 19799 89
all 19800
imp 19801 89
imp 19802 89
imp 277 19803
imp 19804 89
+ 7217 15309
s 19806
+ 19807 1
= 19808 19737
imp 19809 89
all 19810
imp 19811 89
+ 19742 19806
= 51 19813
imp 19814 89
all 19815
imp 19816 89
imp 19817 89
imp 19812 19818
imp 19819 89
+ 17 1328
s 19821
+ 19822 1
= 19823 316
imp 19824 89
all 19825
imp 19826 89
+ 321 19821
= 0 19828
imp 19829 89
all 19830
imp 19831 89
imp 19832 89
imp 19827 19833
imp 19834 89
imp 19835 89
imp 19820 19836
imp 19837 89
imp 19805 19838
imp 19733 19839
imp 254 19840
all 19841
all 19842
all 19843
imp 19798 89
imp 19718 19845
imp 19846 89
imp 19847 89
imp 19844 19848
imp 19849 89
imp 19850 89
imp 19798 19851
imp 19852 89
imp 19853 89
imp 19718 19854
imp 19855 89
imp 19856 89
all 19857
imp 19858 89
spec 19788 0 1635
= 233 19705
imp 19861 89
all 19862
imp 19863 89
+ 19710 0
= 0 19865
imp 19866 89
all 19867
imp 19868 89
imp 19869 89
imp 19864 19870
imp 19871 89
= 7 19720
imp 19873 89
all 19874
imp 19875 89
+ 19725 5
= 0 19877
imp 19878 89
all 19879
imp 19880 89
imp 19881 89
imp 19876 19882
imp 19883 89
s 1370
+ 19885 1
= 19886 19737
imp 19887 89
all 19888
imp 19889 89
+ 19742 1370
= 51 19891
imp 19892 89
all 19893
imp 19894 89
imp 19895 89
imp 19890 19896
imp 19897 89
s 1376
+ 19899 1
= 19900 19737
imp 19901 89
all 19902
imp 19903 89
+ 19742 1376
= 0 19905
imp 19906 89
all 19907
imp 19908 89
imp 19909 89
imp 19904 19910
imp 19911 89
imp 19912 89
imp 19898 19913
imp 19914 89
imp 19884 19915
imp 19733 19916
imp 254 19917
all 19918
all 19919
all 19920
imp 19872 89
imp 19718 19922
imp 19923 89
imp 19924 89
imp 19921 19925
imp 19926 89
imp 19927 89
imp 19872 19928
imp 19929 89
imp 19930 89
imp 19718 19931
imp 19932 89
spec 19857 51 1635
+ 216 0
= 19935 19705
spec 19707 0 1635
= 19935 1
= 1 19705
= 19705 1
= 19705 193
refl 19705
law 19942
subst 19941 16944 51 16959 19943
subst 19940 216 6879 6928 19944
subst 19939 19705 6879 19945 19943
+ 6879 0
add0 6879
law 19948
= 19935 7195
refl 19935
law 19951
subst 19950 216 6879 6928 19952
subst 19938 19947 6879 19949 19953
subst 19938 6879 19705 19946 19954
mp 19936 19937 19955
intro 19956
mp 19709 1635 19957
* 0 19705
+ 19959 51
= 51 19960
spec 19713 0 1635
= 1 19960
= 19960 1
+ 0 51
spec 3 51 1635
= 19960 7190
= 19959 1
* 0 6879
spec 49 6879 1635
= 19959 48
refl 19959
law 19972
subst 19971 19705 6879 19945 19973
subst 19968 19969 0 19970 19974
refl 19960
law 19976
subst 19967 19959 0 19975 19977
subst 19964 19965 51 19966 19978
subst 19963 19960 51 19979 19977
mp 19961 19962 19980
intro 19981
mp 19715 19958 19982
intro 19983
mp 19718 1635 19984
= 6879 19705
spec 19862 51 1635
mp 19986 19987 19946
intro 19988
mp 19864 1635 19989
+ 19959 0
= 0 19991
spec 19867 0 1635
= 1 19991
= 19991 1
+ 0 0
add0 0
law 19997
= 19991 7195
refl 19991
law 20000
subst 19999 19959 0 19975 20001
subst 19995 19996 0 19998 20002
subst 19994 19991 0 20003 20001
mp 19992 19993 20004
intro 20005
mp 19869 19990 20006
intro 20007
mp 19872 1635 20008
= 250 112
imp 20010 89
all 20011
imp 20012 89
spec 181 17 1635
= 2 112
imp 20015 89
all 20016
imp 20017 89
= 703 0
imp 20019 89
all 20020
imp 20021 89
imp 97 6531
imp 20022 20023
spec 8525 0 8526
spec 20024 17 20025
mp 254 20026 1635
spec 97 17 1635
mp 20018 20027 20028
mp 20013 20014 20029
intro 20030
dne 20031
intro 20032
intro 20033
intro 20034
gen 20035
gen 20036
gen 20037
mp 19921 1635 20038
mp 19872 19985 20008
intro 20040
mp 19924 20039 20041
intro 20042
mp 19927 20009 20043
intro 20044
mp 19930 19985 20045
intro 20046
mp 19933 19934 20047
intro 20048
mp 19859 19860 20049
intro 20050
mp 19790 19791 20051
intro 20052
mp 19703 19704 20053
intro 20054
gen 20055
gen 20056
mp 364 19629 20057
intro 20058
spec 6534 1 6536
spec 7180 5 20060
spec 13159 1 13160
mp 108 20062 1635
mp 187 20063 1635
mp 186 20061 20064
mp 204 20065 1635
mp 12814 12815 20066
intro 20067
dne 20068
intro 20069
intro 20070
gen 20071
gen 20072
mp 215 20059 20073
intro 20074
mp 192 18899 1635
= 703 112
imp 20077 89
all 20078
imp 20079 89
spec 20078 1 1635
+ 702 5
= 20082 1
= 1 133
refl 135
law 20085
subst 20084 135 17 1635 20086
subst 3529 17 135 20087 3531
= 20082 128
+ 51 12582
+ 112 193
+ 127 6
= 1 20092
= 20092 1
+ 112 233
+ 127 6569
= 20096 1
+ 51 113
+ 51 6640
= 20099 233
spec 15203 1 15204
refl 20098
law 20102
subst 20100 113 12582 20101 20103
+ 127 233
+ 51 128
= 20105 20106
spec 15215 51 15216
spec 20107 1 20108
subst 20097 20098 20090 20104 20109
= 20092 128
refl 20091
law 20112
subst 20111 193 233 7209 20113
subst 20094 20095 20090 20110 20114
subst 20093 20091 20090 20115 20113
+ 14951 5
= 20117 1
+ 14951 1
= 20119 20106
spec 16819 112 16820
spec 20120 1 20121
subst 20118 20098 20090 20104 20122
= 20082 13
refl 250
law 20125
subst 20124 249 7230 15827 20126
subst 20083 7231 20090 20123 20127
subst 20083 20090 20091 20116 20128
subst 20089 193 5 18138 20129
subst 20083 135 17 20088 20130
mp 1391 20081 20131
intro 20132
mp 20080 1635 20133
intro 20134
gen 20135
mp 196 20076 20136
intro 20137
dne 20138
mp 1394 1635 20139
intro 20140
= 112 113
= 1 15813
refl 6580
law 20144
subst 20143 6580 17 17758 20145
subst 20142 0 1 18906 20146
subst 4526 25 5 1635 20147
mp 37 1635 20148
intro 20149
dne 20150
mp 1394 1635 20151
intro 20152
mp 192 20141 20153
intro 20154
dne 20155
mp 1394 1635 20156
intro 20157
gen 20158
mp 107 1635 20159
intro 20160
dne 20161
intro 20162
intro 20163
gen 20164
gen 20165
mp 211 20075 20166
intro 20167
imp 186 89
= 8 168
imp 20170 89
all 20171
imp 20172 89
imp 20169 20173
all 20174
imp 206 20175
all 20176
imp 97 89
imp 20178 19235
all 20179
ind 206
mp 97 1635 5717
intro 20182
dne 20183
intro 20184
gen 20185
mp 20180 20181 20186
= 25 249
imp 20188 89
all 20189
imp 20190 89
spec 175 1 1635
spec 174 17 20192
imp 19292 510
spec 20194 1 1635
imp 764 11392
spec 175 17 1635
spec 20196 1 20197
mp 121 20198 1635
subst 6531 193 5 18138 20199
mp 1394 1635 20200
intro 20201
mp 420 20195 20202
mp 412 20193 20203
subst 19288 193 5 18138 20204
mp 20191 1635 20205
intro 20206
gen 20207
mp 196 20076 20208
intro 20209
dne 20210
mp 20173 1635 20211
intro 20212
spec 97 6 1635
subst 19218 0 1 18906 20214
mp 20173 1635 20215
intro 20216
mp 192 20213 20217
intro 20218
dne 20219
intro 20220
gen 20221
intro 20222
gen 20223
mp 20177 20187 20224
mp 207 20168 20225
intro 20226
= 193 0
imp 20228 89
= 6 193
imp 20230 89
all 20231
imp 20232 89
imp 20229 20233
imp 198 20234
all 20235
= 0 0
imp 20237 89
= 0 193
imp 20239 89
all 20240
imp 20241 89
imp 20238 20242
ind 198
refl 0
law 20245
mp 20237 1635 20246
intro 20247
dne 20248
intro 20249
mp 20243 20244 20250
= 193 193
spec 20231 1 1635
refl 193
law 20254
mp 20252 20253 20255
intro 20256
intro 20257
intro 20258
gen 20259
mp 20236 20251 20260
mp 199 20227 20261
intro 20262
mp 186 20061 1635
spec 109 5 7293
subst 4346 5 1 1635 4470
mp 4527 20265 20266
mp 204 20264 20267
mp 12814 12815 20268
intro 20269
intro 20270
gen 20271
gen 20272
mp 190 20263 20273
intro 20274
nz 1
law 20276
+ 5 193
= 20278 6578
+ 1 6
= 20280 7195
= 6 0
imp 20281 20282
+ 1 168
= 20284 13
= 168 5
imp 20285 20286
all 20287
spec 46 193 1635
spec 20288 0 20289
spec 20283 5 20290
+ 17 6
= 20292 1
= 1 6580
refl 6578
law 20295
subst 20294 6578 5 6584 20296
subst 17367 5 6578 20297 1635
+ 17 6569
= 20299 1
+ 17 233
= 20301 17375
spec 15056 51 15057
spec 20302 1 20303
subst 20300 16291 17364 17374 20304
= 20292 25
refl 20278
law 20307
subst 20306 193 233 7209 20308
subst 20293 16290 17364 20305 20309
subst 20293 17364 7 17385 20310
subst 20293 7 6578 20298 20311
mp 20279 20291 20312
mp 20228 20277 20313
mp 89 1635 20314
intro 20315
gen 20316
mp 179 1635 20317
intro 20318
dne 20319
intro 20320
gen 20321
mp 182 20275 20322
intro 20323
spec 19515 1 1635
+ 249 5
= 20326 193
= 1 135
refl 25
law 20329
subst 20328 25 5 1635 20330
subst 4346 5 25 20331 4470
= 20326 1
+ 51 42
s 25
s 135
= 1 20336
= 20336 1
+ 42 51
+ 5 112
+ 20340 51
= 20341 1
+ 1 7165
spec 16292 17 16294
+ 1 6539
+ 5 6549
= 20346 8
refl 20345
law 20348
subst 20347 6539 7165 17753 20349
+ 20340 1
= 20351 15054
spec 22 17 14764
spec 20352 51 20353
subst 20342 20345 20343 20350 20354
subst 20342 20343 20334 20344 20355
s 42
= 1 20341
+ 42 0
s 20359
+ 20340 0
s 20361
= 20362 193
add0 42
law 20364
refl 20360
law 20366
subst 20363 20359 42 20365 20367
addS 42 0
law 20369
subst 20342 20360 20357 20368 20370
refl 20339
law 20372
subst 20358 20339 20357 20371 20373
= 20336 193
spec 12583 1 12584
refl 20335
law 20377
subst 20375 25 42 20376 20378
subst 20338 20357 20339 20374 20379
subst 20338 20339 20334 20356 20380
subst 20337 20335 20334 20381 20378
+ 7230 5
= 20383 1
+ 51 135
= 20385 233
refl 17375
law 20387
subst 20386 25 42 20376 20388
= 7231 20098
spec 16819 17 16820
spec 20390 1 20391
subst 20384 17375 20334 20389 20392
= 20326 13
refl 169
law 20395
subst 20394 168 7165 17768 20396
subst 20333 7170 20334 20393 20397
subst 20333 20334 20335 20382 20398
subst 20327 25 5 20332 20399
mp 170 20325 20400
intro 20401
mp 19517 1635 20402
intro 20403
gen 20404
mp 107 1635 20405
intro 20406
dne 20407
intro 20408
gen 20409
gen 20410
mp 176 20324 20411
intro 20412
spec 130 1 1635
+ 113 5
= 20415 18
= 15528 113
= 6640 112
imp 20417 20418
= 6653 8
= 6652 5
imp 20420 20421
all 20422
spec 40 113 1635
spec 20423 17 20424
spec 20419 5 20425
+ 6640 17
= 20427 1
+ 1 20340
+ 133 5
= 1 20430
= 20430 1
+ 17 127
+ 20433 5
= 20434 1
+ 5 12582
spec 32 112 15072
+ 17 6640
= 20438 25
refl 15054
law 20440
subst 20439 113 12582 20101 20441
+ 20433 1
+ 17 128
= 20443 20444
spec 14722 112 14723
spec 20445 1 20446
subst 20435 15054 20436 20442 20447
subst 20435 20436 20429 20437 20448
= 20430 13
spec 15203 5 15204
refl 159
law 20452
subst 20450 135 20340 20451 20453
subst 20432 20351 20429 20449 20454
subst 20431 159 20429 20455 20453
+ 12582 5
+ 5 127
+ 20458 17
= 20459 1
+ 1 135
+ 5 133
= 20462 8
refl 20461
law 20464
subst 20463 135 20340 20451 20465
+ 20458 1
= 20467 15224
spec 22 112 14764
spec 20468 5 20469
subst 20460 20461 20429 20466 20470
= 20427 42
refl 20415
law 20473
subst 20472 113 12582 20101 20474
subst 20428 20457 20429 20471 20475
subst 20428 20429 159 20456 20476
subst 20428 159 18 1635 20477
mp 20416 20426 20478
mp 114 20414 20479
intro 20480
mp 132 1635 20481
intro 20482
gen 20483
mp 162 1635 20484
intro 20485
dne 20486
intro 20487
gen 20488
gen 20489
gen 20490
mp 167 20413 20491
intro 20492
* 278 112
+ 20494 1
= 20495 146
imp 20496 89
all 20497
imp 20498 89
* 255 127
+ 20500 1
= 20501 20494
imp 20502 89
all 20503
imp 20504 89
+ 15436 15307
+ 20494 20506
= 20507 146
spec 20503 20506 1635
+ 15461 64
+ 20500 20510
= 20511 15950
= 1 14609
refl 618
law 20514
subst 20513 618 127 1635 20515
subst 4034 127 618 20516 4042
* 14609 5
+ 15461 20518
+ 20500 20519
* 14609 1
= 20520 20521
= 1 6640
refl 113
law 20524
subst 20523 113 17 1635 20525
subst 3529 17 113 20526 3531
= 20520 1
+ 15436 15576
+ 14650 20529
+ 64 20530
* 618 113
* 14609 6640
= 1 20533
= 20533 1
+ 5 278
* 20536 12582
+ 17 255
* 20538 20458
= 20539 1
+ 64 15436
+ 14650 15576
+ 20541 20542
+ 15460 15461
* 127 255
+ 1328 20545
+ 20544 20546
= 20547 1
+ 15436 20542
+ 64 20549
+ 15461 20546
+ 15460 20551
= 20552 15479
+ 15461 14693
+ 1328 16805
= 20554 20555
spec 17812 14650 17813
spec 20556 15576 20557
refl 20550
law 20559
subst 20553 20549 20530 20558 20560
+ 20544 1
+ 15460 16805
= 20562 20563
spec 15596 15436 15597
spec 20564 20542 20565
subst 20548 20550 20531 20561 20566
* 5 12582
* 278 12582
+ 20568 20569
* 17 20458
* 255 20458
+ 20571 20572
= 20573 1
+ 20541 20569
+ 20544 20572
= 20576 20562
= 20572 1
+ 1329 20494
+ 6072 20500
= 20580 1
+ 14650 20494
+ 1328 20500
= 20583 14693
spec 15288 112 15289
refl 20582
law 20586
subst 20584 20494 15576 20585 20587
+ 1 20500
= 20580 20589
refl 20579
law 20591
subst 20590 1329 14650 15290 20592
subst 20581 20582 20542 20588 20593
* 255 8
+ 6072 5786
= 20595 20596
* 262 8
+ 6089 4606
= 20598 20599
all 20600
spec 74 278 1635
spec 20601 1 20602
spec 20597 112 20603
subst 20578 20579 20542 20594 20604
refl 20575
law 20606
subst 20577 20569 20542 20605 20607
+ 1 20572
= 20573 20609
= 20571 1
+ 59 15436
+ 69 15461
= 20613 17632
refl 20612
law 20615
subst 20614 59 64 16864 20616
spec 6907 1 6908
spec 72 112 20618
subst 20611 20612 20541 20617 20619
refl 20570
law 20621
subst 20610 20568 20541 20620 20622
subst 20574 20575 20543 20608 20623
* 20538 1
+ 70 5786
= 20625 20626
* 135 1
+ 386 59
= 20628 20629
all 20630
spec 80 5 1635
spec 20631 278 20632
spec 20627 12582 20633
subst 20540 20570 20543 20624 20634
subst 20540 20543 20531 20567 20635
* 20536 113
* 20538 6640
= 20638 20625
refl 20637
law 20640
subst 20639 113 12582 20101 20641
* 1 6640
= 20533 20643
spec 14913 5 14914
refl 20532
law 20646
subst 20644 618 20536 20645 20647
subst 20535 20637 20537 20642 20648
subst 20535 20537 20531 20636 20649
subst 20534 20532 20531 20650 20647
+ 14650 15436
+ 64 20652
+ 15576 20653
+ 1328 15461
+ 15460 20655
+ 20545 20656
= 20657 1
+ 15576 20652
+ 64 20659
+ 20545 20655
+ 15460 20661
= 20662 15479
= 20661 1
+ 15576 15436
+ 14650 20665
+ 20545 15461
+ 1328 20667
= 20668 14693
+ 20545 1
+ 1 20545
= 20670 20671
spec 15 15576 1635
spec 20672 15436 20673
refl 20666
law 20675
subst 20669 20665 20529 20674 20676
+ 20545 14693
+ 1328 20670
= 20678 20679
* 278 262
+ 20681 8
+ 20681 1
+ 5 20683
= 20682 20684
all 20685
spec 34 15576 1635
spec 20686 14650 20687
spec 20680 15436 20688
subst 20664 20666 20530 20677 20689
refl 20660
law 20691
subst 20663 20659 20530 20690 20692
+ 20545 15479
+ 15460 20670
= 20694 20695
spec 20686 64 20687
spec 20696 20652 20697
subst 20658 20660 20531 20693 20698
* 618 1
+ 15436 20700
+ 15576 20701
+ 20545 20519
= 20703 20670
= 20519 1
+ 64 14650
+ 15436 20706
+ 15460 1328
+ 15461 20708
= 20709 1
+ 15436 14650
+ 64 20711
+ 15461 1328
+ 15460 20713
= 20714 15479
spec 17633 14650 17634
refl 20712
law 20717
subst 20715 20711 20652 20716 20718
+ 15461 15479
= 20720 20563
spec 17812 64 17813
spec 20721 14650 20722
subst 20710 20712 20653 20719 20723
= 20519 16805
= 20518 1
* 20536 1
* 20538 5
= 20728 1
+ 59 1329
+ 69 6072
= 20731 1
+ 64 1329
+ 15460 6072
= 20734 15479
refl 20733
law 20736
subst 20735 1329 14650 15290 20737
= 20731 15294
refl 20730
law 20740
subst 20739 59 64 16864 20741
subst 20732 20733 20706 20738 20742
spec 20627 1 20633
subst 20729 20730 20706 20743 20744
= 20518 64
refl 20700
law 20747
subst 20746 618 20536 20645 20748
subst 20726 20727 20706 20745 20749
refl 20701
law 20751
subst 20725 20700 20706 20750 20752
subst 20705 20707 20653 20724 20753
refl 20702
law 20755
subst 20704 20701 20653 20754 20756
+ 1 20519
= 20520 20758
+ 20494 20701
refl 20760
law 20761
subst 20759 20494 15576 20585 20762
subst 20528 20702 20654 20757 20763
subst 20528 20654 20531 20699 20764
subst 20528 20531 20532 20651 20765
subst 20522 113 17 20527 20766
subst 20512 618 127 20517 20767
mp 20508 20509 20768
intro 20769
mp 20505 1635 20770
intro 20771
gen 20772
mp 116 1635 20773
intro 20774
dne 20775
mp 20499 1635 20776
intro 20777
gen 20778
mp 131 1635 20779
intro 20780
dne 20781
intro 20782
intro 20783
gen 20784
gen 20785
gen 20786
gen 20787
mp 158 20493 20788
intro 20789
+ 278 112
+ 20791 1
= 20792 133
imp 20793 89
all 20794
imp 20795 89
+ 255 127
+ 20797 1
= 20798 20791
imp 20799 89
all 20800
imp 20801 89
+ 20791 8
= 20803 133
spec 20800 8 1635
+ 20797 18
= 20806 12582
+ 14609 1
= 20806 20808
= 20806 1
+ 112 278
+ 5 20811
+ 1 20812
+ 618 113
+ 14609 6640
= 1 20815
= 20815 1
+ 20536 12582
+ 20538 20458
= 20819 1
+ 1 20811
+ 5 20821
spec 32 20811 15072
+ 278 12582
+ 5 20824
+ 255 20458
+ 17 20826
= 20827 25
= 20826 1
+ 1 20791
+ 5 20797
= 20831 8
spec 14913 112 14914
refl 20830
law 20834
subst 20832 20791 20811 20833 20835
+ 255 8
+ 5 6012
= 20837 20838
+ 262 8
+ 5 3286
= 20840 20841
all 20842
spec 34 278 1635
spec 20843 1 20844
spec 20839 112 20845
subst 20829 20830 20821 20836 20846
refl 20825
law 20848
subst 20828 20824 20821 20847 20849
+ 20538 1
+ 17 6012
= 20851 20852
spec 14722 278 14723
spec 20853 12582 20854
subst 20820 20825 20822 20850 20855
subst 20820 20822 20813 20823 20856
+ 20536 113
+ 20538 6640
= 20859 20851
refl 20858
law 20861
subst 20860 113 12582 20101 20862
+ 1 6640
= 20815 20864
refl 20814
law 20866
subst 20865 618 20536 20645 20867
subst 20817 20858 20818 20863 20868
subst 20817 20818 20813 20857 20869
subst 20816 20814 20813 20870 20867
+ 20811 13
+ 127 255
+ 20873 14773
= 20874 1
+ 1 20536
+ 112 20876
+ 5 20538
+ 127 20878
= 20879 1
+ 112 20536
+ 1 20881
+ 127 20538
+ 5 20883
= 20884 8
+ 127 25
= 20886 20444
spec 15215 5 15216
spec 20887 278 20888
refl 20882
law 20890
subst 20885 20881 20812 20889 20891
spec 15225 20536 15226
subst 20880 20882 20813 20892 20893
+ 278 13
+ 112 20895
+ 255 14773
+ 127 20897
= 20898 128
= 20897 1
+ 1 618
+ 5 14609
= 20902 8
refl 20901
law 20904
subst 20903 618 20536 20645 20905
spec 20839 5 20845
subst 20900 20901 20876 20906 20907
refl 20896
law 20909
subst 20899 20895 20876 20908 20910
+ 20873 1
+ 127 6012
= 20912 20913
+ 618 1
= 20915 15212
all 20916
spec 23 112 1635
spec 20917 278 20918
spec 20914 13 20919
subst 20875 20896 20877 20911 20920
subst 20875 20877 20813 20894 20921
+ 20811 8
+ 20873 18
= 20924 20912
refl 20923
law 20926
subst 20925 8 13 15014 20927
+ 1 18
= 20806 20929
refl 20803
law 20931
subst 20930 20791 20811 20833 20932
subst 20810 20923 20872 20928 20933
subst 20810 20872 20813 20922 20934
subst 20810 20813 20814 20871 20935
subst 20809 113 17 20527 20936
subst 20807 618 127 20517 20937
mp 20804 20805 20938
intro 20939
mp 20802 1635 20940
intro 20941
gen 20942
mp 116 1635 20943
intro 20944
dne 20945
mp 20796 1635 20946
intro 20947
gen 20948
mp 131 1635 20949
intro 20950
dne 20951
intro 20952
intro 20953
gen 20954
gen 20955
gen 20956
gen 20957
mp 145 20790 20958
intro 20959
= 15223 17
spec 6649 8 1635
+ 278 18
= 20963 1
= 20963 13
= 1 6652
subst 20966 6640 112 1635 12388
subst 2598 112 6640 20967 2600
+ 1 20458
+ 6652 5
= 1 20970
= 20970 1
+ 12579 5
= 20973 1
+ 5 13616
spec 32 127 15072
+ 17 618
= 20977 25
spec 14979 1 14980
refl 15224
law 20980
subst 20978 128 13616 20979 20981
+ 12579 1
+ 17 6007
= 20983 20984
spec 14722 127 14723
spec 20985 1 20986
subst 20974 15224 20975 20982 20987
subst 20974 20975 20969 20976 20988
= 20970 13
spec 14979 5 14980
refl 15528
law 20992
subst 20990 6640 20458 20991 20993
subst 20972 20467 20969 20989 20994
subst 20971 15528 20969 20995 20993
+ 127 13
+ 278 14773
= 20998 1
+ 5 6652
= 21000 8
refl 20864
law 21002
subst 21001 6640 20458 20991 21003
all 20839
spec 34 127 1635
spec 21005 1 21006
spec 15214 5 21007
subst 20999 20864 20969 21004 21008
= 20963 6007
refl 15223
law 21011
subst 21010 8 13 15014 21012
subst 20964 20997 20969 21009 21013
subst 20964 20969 15528 20996 21014
subst 20965 6640 112 20968 21015
subst 20964 113 17 20527 21016
mp 20961 20962 21017
intro 21018
mp 6651 1635 21019
intro 21020
gen 21021
mp 116 1635 21022
intro 21023
dne 21024
mp 3343 1635 21025
intro 21026
gen 21027
mp 116 1635 21028
intro 21029
dne 21030
intro 21031
intro 21032
gen 21033
gen 21034
gen 21035
mp 126 20960 21036
intro 21037
= 6578 1
spec 106 0 1635
= 6580 1
subst 21041 5 1 1635 6584
mp 21039 21040 21042
intro 21043
intro 21044
gen 21045
gen 21046
mp 111 21038 21047
intro 21048
= 7190 193
spec 100 51 1635
= 1 6
subst 21052 193 233 7209 20255
subst 7194 233 193 21053 7192
mp 21050 21051 21054
intro 21055
gen 21056
mp 103 21049 21057
intro 21058
spec 95 1 1635
spec 3 1 1635
mp 3 21060 21061
intro 21062
gen 21063
mp 98 21059 21064
intro 21065
= 7195 1
spec 90 0 1635
mp 21067 21068 7199
intro 21069
gen 21070
mp 93 21066 21071
intro 21072
* 69 193
* 5 193
* 17 21075
= 21074 21076
imp 84 21077
all 21078
* 59 0
* 1 0
* 5 21081
= 21080 21082
ind 84
* 69 0
= 21085 1
* 5 0
* 17 0
= 21088 70
= 1 21087
mul0 1
law 21091
refl 21081
law 21093
subst 21090 21081 0 21092 21094
refl 21087
law 21096
subst 21089 0 21081 21095 21097
= 1 21088
mul0 5
law 21100
subst 21099 21087 0 21101 21097
subst 18900 21087 21082 21098 21102
mul0 59
law 21104
subst 21086 0 21082 21103 21105
mp 21083 21084 21106
* 495 6
= 21108 1
+ 82 69
* 495 5
+ 21111 495
= 21112 1
+ 83 69
+ 18060 495
= 21115 1
+ 59 5
* 17 21117
+ 69 17
* 112 21119
= 21120 386
* 17 6
= 1 21122
mulS 5 1
law 21124
refl 21075
law 21126
subst 21123 21075 21117 21125 21127
refl 21118
law 21129
subst 21121 21117 21075 21128 21130
= 1 21120
+ 69 1
* 112 21133
+ 18060 386
= 21134 21135
spec 15661 59 15662
spec 21136 5 21137
subst 21132 21118 21114 21138 21130
subst 21116 21118 21076 21131 21139
= 21112 17169
refl 21110
law 21142
subst 21141 82 83 1635 21143
subst 21113 21114 21076 21140 21144
mulS 69 1
law 21146
subst 21109 21110 21076 21145 21147
intro 21148
gen 21149
mp 21079 21107 21150
gen 21151
gen 21152
mp 87 21073 21153
intro 21154
+ 112 17
* 21156 5
= 21157 1
* 1 18
* 5 21156
= 21160 1
+ 16773 64
+ 15436 15460
= 21163 1
+ 70 64
+ 148 15460
+ 148 1
= 21166 21167
spec 66 1 1635
spec 65 5 21169
refl 21165
law 21171
subst 21168 64 59 21170 21172
+ 1 15460
= 21163 21174
spec 65 17 21169
refl 21162
law 21177
subst 21175 16773 70 21176 21178
subst 21164 21165 77 21173 21179
* 5 113
+ 15436 59
= 21181 21182
spec 73 17 14857
spec 21183 5 21184
subst 21161 21162 77 21180 21185
* 21156 1
* 1 21156
= 21187 21188
spec 66 18 1635
spec 21189 1 21190
subst 21158 21159 77 21186 21191
gen 21192
gen 21193
gen 21194
mp 81 21155 21195
intro 21196
* 17 20278
* 17 193
+ 69 21199
= 21198 21200
imp 72 21201
all 21202
* 5 7195
+ 59 21087
= 21204 21205
ind 72
* 17 6578
= 21208 1
= 69 1
+ 59 0
+ 69 0
= 21212 21133
refl 21211
law 21214
subst 21213 0 21087 21102 21215
= 1 21212
add0 59
law 21218
subst 21217 21211 59 21219 21215
subst 21210 21211 21205 21216 21220
= 21208 70
refl 21204
law 21223
subst 21222 7195 1 7199 21224
subst 21209 59 21205 21221 21225
mp 21206 21207 21226
* 112 20292
= 21228 1
* 17 9
s 18
* 112 21231
= 21232 1
+ 68 17
* 112 18
+ 21235 112
= 21236 1
+ 71 17
+ 495 148
+ 21239 112
= 21240 1
+ 70 17
+ 69 21242
+ 148 112
+ 495 21244
= 21245 7344
* 112 6
= 1 21247
mulS 17 1
law 21249
refl 21199
law 21251
subst 21248 21199 21242 21250 21252
refl 21243
law 21254
subst 21246 21242 21199 21253 21255
+ 21239 1
+ 495 21167
= 21257 21258
+ 15431 5
+ 21260 1
+ 15431 8
= 21261 21262
all 21263
spec 23 69 1635
spec 21264 70 21265
spec 21259 17 21266
subst 21241 21243 21200 21256 21267
= 21236 12582
refl 21234
law 21270
subst 21269 68 71 1635 21271
subst 21237 21238 21200 21268 21272
mulS 17 8
law 21274
subst 21233 21234 21200 21273 21275
= 21228 386
addS 5 1
law 21278
refl 21198
law 21280
subst 21277 20278 9 21279 21281
subst 21229 21230 21200 21276 21282
intro 21283
gen 21284
mp 21203 21227 21285
gen 21286
gen 21287
mp 75 21197 21288
intro 21289
= 21075 18926
imp 65 21291
all 21292
= 21081 48
ind 65
= 21087 1
* 0 5
= 1 21297
spec 49 1 1635
refl 48
law 21300
subst 21298 48 0 21299 21301
subst 21296 0 48 21302 21092
mp 21294 21295 21303
= 21122 1
= 21119 1
+ 64 5
* 6 17
= 1 21308
spec 62 1 1635
spec 61 5 21310
refl 18926
law 21312
subst 21309 18926 21307 21311 21313
= 21119 42
refl 21117
law 21316
subst 21315 59 64 1635 21317
subst 21306 21307 18926 21314 21318
subst 21305 21117 18926 21319 21125
intro 21320
gen 21321
mp 21293 21304 21322
gen 21323
mp 67 21290 21324
intro 21325
* 6 193
+ 21075 193
= 21327 21328
imp 61 21329
all 21330
+ 21081 0
= 19042 21332
ind 61
= 19046 1
+ 21087 0
= 1 21336
add0 21081
law 21338
refl 21332
law 21340
subst 21337 21332 21081 21339 21341
subst 18900 21081 21332 21342 21095
subst 21335 0 21332 21343 19050
mp 21333 21334 21344
* 168 6
= 21346 1
+ 17597 168
= 21348 1
+ 60 6
+ 69 5
+ 21351 168
= 21352 1
+ 60 5
s 21354
+ 21351 17
s 21356
= 21357 1
+ 21117 1
s 21359
+ 21119 5
s 21361
= 21362 1
+ 21117 193
+ 21119 6
= 21365 20280
refl 21364
law 21367
subst 21366 21117 21075 21128 21368
= 1 21365
addS 21117 1
law 21371
subst 21370 21364 21360 21372 21368
subst 21363 21364 21328 21369 21373
= 21357 193
+ 21351 1
+ 21133 5
= 21376 21377
+ 589 1
+ 7344 5
= 21379 21380
all 21381
spec 29 59 1635
spec 21382 1 21383
spec 21378 5 21384
refl 21355
law 21386
subst 21375 21354 21359 21385 21387
subst 21358 21360 21328 21374 21388
addS 60 5
law 21390
subst 21353 21355 21328 21389 21391
= 21348 20284
subst 21393 58 60 1635 19172
subst 21349 21350 21328 21392 21394
mulS 6 1
law 21396
subst 21347 19170 21328 21395 21397
intro 21398
gen 21399
mp 21331 21345 21400
gen 21401
mp 63 21326 21402
intro 21403
* 51 193
= 21405 193
imp 56 21406
all 21407
* 51 0
= 21409 0
ind 56
mul0 51
law 21412
mp 21410 21411 21413
* 51 6
= 21415 1
+ 55 51
+ 234 51
= 21418 1
+ 55 0
s 21420
+ 234 0
s 21422
= 21423 1
s 55
= 235 193
refl 21425
law 21427
subst 21426 55 1 1635 21428
= 21423 193
add0 55
law 21431
refl 21421
law 21433
subst 21430 21420 55 21432 21434
subst 21424 21425 193 21429 21435
addS 55 0
law 21437
subst 21419 21421 193 21436 21438
mulS 51 1
law 21440
subst 21416 21417 193 21439 21441
intro 21442
gen 21443
mp 21408 21414 21444
mp 57 21404 21445
intro 21446
= 6883 1
+ 21081 1
+ 21087 5
= 21450 1
= 21450 13
refl 21449
law 21453
subst 21452 21081 0 21092 21454
subst 21451 2 1 21061 21455
mulS 1 0
law 21457
subst 21448 21449 1 21456 21458
gen 21459
mp 54 21447 21460
intro 21461
* 0 193
= 21463 0
imp 49 21464
all 21465
* 0 0
= 21467 0
ind 49
mul0 0
law 21470
mp 21468 21469 21471
* 0 6
= 21473 1
+ 48 0
+ 21297 0
= 21476 1
add0 48
law 21478
subst 21477 48 0 1635 21479
mulS 0 1
law 21481
subst 21474 21475 0 21480 21482
intro 21483
gen 21484
mp 21466 21472 21485
mp 50 21462 21486
intro 21487
= 113 25
imp 21489 13613
= 128 8
= 127 5
imp 21491 21492
all 21493
spec 40 17 1635
spec 21494 5 21495
spec 21490 1 21496
= 135 1
= 20340 1
spec 14 5 7191
subst 21499 13 8 21500 1635
subst 21498 42 8 21501 20376
mp 36 21497 21502
intro 21503
gen 21504
gen 21505
gen 21506
mp 47 21488 21507
intro 21508
+ 17 193
= 21510 20278
imp 21511 37
imp 38 21512
all 21513
= 6578 7195
imp 21515 104
ind 38
subst 21041 7195 1 7199 1635
subst 1461 6578 1 21518 20297
intro 21519
mp 21516 21517 21520
= 20335 9
inj 25 8
law 21523
+ 112 6
= 21525 1
subst 21526 20278 9 21279 1635
= 1 21525
addS 17 1
law 21529
refl 21510
law 21531
subst 21528 21510 20335 21530 21532
subst 20338 21510 9 21527 21533
mp 21522 21524 21534
mp 36 1635 21535
intro 21536
intro 21537
gen 21538
mp 21514 21521 21539
gen 21540
gen 21541
mp 41 21509 21542
intro 21543
+ 112 18
= 21545 1
+ 21156 5
= 21547 1
+ 14773 1
+ 17 112
+ 21550 1
= 21551 15506
spec 14722 17 14723
spec 21552 1 21553
= 21547 13
spec 12583 5 12584
refl 19
law 21557
subst 21555 18 14773 21556 21558
subst 21548 21549 31 21554 21559
= 1 21547
+ 21156 1
= 21562 15505
spec 15530 5 15531
spec 21563 1 21564
subst 21561 19 20 21565 21558
subst 21546 19 31 21560 21566
gen 21567
gen 21568
gen 21569
mp 35 21544 21570
intro 21571
+ 17 13
+ 135 17
= 1 21574
spec 15530 1 15531
spec 14721 5 21576
refl 26
law 21578
subst 21575 26 21573 21577 21579
= 21545 113
refl 20
law 21582
subst 21581 8 13 15014 21583
subst 21546 21573 26 21580 21584
subst 21548 20 26 21585 21565
gen 21586
gen 21587
gen 21588
mp 30 21572 21589
intro 21590
+ 18 193
+ 17 20278
= 21592 21593
imp 21 21594
all 21595
+ 8 0
+ 5 7195
= 21597 21598
ind 21
+ 18 0
= 21601 1
= 18 25
= 1 6578
refl 7195
law 21605
subst 21604 7195 1 7199 21606
refl 8
law 21608
subst 21603 1 7195 21607 21609
add0 8
law 21611
subst 21602 8 21598 21610 21612
mp 21599 21600 21613
+ 21156 6
= 21615 1
s 19
s 21547
= 21618 1
s 20
s 21545
= 21621 1
+ 17 9
+ 112 21231
= 21624 113
= 1 20292
subst 21626 20278 9 21279 20308
refl 21623
law 21628
subst 21625 9 20278 21627 21629
= 1 21624
addS 17 8
law 21632
subst 21631 21623 21620 21633 21629
subst 21622 21623 21593 21630 21634
= 21618 193
refl 21617
law 21637
subst 21636 19 20 1635 21638
subst 21619 21620 21593 21635 21639
addS 18 1
law 21641
subst 21616 21617 21593 21640 21642
intro 21643
gen 21644
mp 21596 21614 21645
gen 21646
gen 21647
mp 24 21591 21648
intro 21649
= 20278 17359
imp 14 21651
all 21652
= 7195 2
ind 14
+ 0 5
= 1 21656
refl 2
law 21658
subst 21657 2 1 21061 21659
subst 21039 1 2 21660 7199
mp 21654 21655 21661
= 21231 1
s 13
= 1 17362
spec 11 1 1635
spec 10 5 21666
subst 21665 17359 21664 21667 17391
= 21231 193
refl 9
law 21670
subst 21669 8 13 1635 21671
subst 21663 21664 17359 21668 21672
subst 20293 9 17359 21673 21279
intro 21674
gen 21675
mp 21653 21662 21676
gen 21677
mp 16 21650 21678
intro 21679
+ 6 193
s 20278
= 21681 21682
imp 10 21683
all 21684
+ 193 0
= 21686 7196
ind 10
+ 6 0
= 21689 1
subst 20230 1 7195 21607 20255
add0 193
law 21692
subst 21690 193 7196 21691 21693
mp 21687 21688 21694
+ 168 6
= 21696 1
s 7
s 17365
= 21699 1
s 9
s 21231
= 21702 193
refl 21701
law 21704
subst 21703 9 20278 21627 21705
= 21699 193
refl 21698
law 21708
subst 21707 7 9 1635 21709
subst 21700 21701 21682 21706 21710
addS 6 1
law 21712
subst 21697 21698 21682 21711 21713
intro 21714
gen 21715
mp 21685 21695 21716
gen 21717
mp 12 21680 21718
intro 21719
+ 0 193
= 21721 193
imp 3 21722
all 21723
= 19996 0
ind 3
mp 21725 21726 19998
+ 0 6
= 21728 1
s 2
s 21656
= 21731 193
refl 21730
law 21733
subst 21732 2 1 1635 21734
addS 0 1
law 21736
subst 21729 21730 193 21735 21737
intro 21738
gen 21739
mp 21724 21727 21740
mp 4 21720 21741"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n3) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = n4) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n3) + n8) = n2) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n12) * n9))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ ((n13 * n0) + (n1 * n14))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + ((n13 * n0) + (n1 * n14)))) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + (n14 * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + (n14 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n12 : Nat, ((((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n3) * n9))) + n4)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n12) * n9))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ ((n13 * n0) + (n1 * n14))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + ((n13 * n0) + (n1 * n14)))) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + (n14 * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + (n14 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n2) * n9))) + n6)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n6) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n7) → False)) → False) → False)) → False))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))))))) → (∃ n5 : Nat, (((Nat.succ 0) + n5) = n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))))))) → (∃ n5 : Nat, (((Nat.succ n2) + n5) = n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))))))) → (∃ n5 : Nat, ((n2 + n5) = n4))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n3) + n8) = n2)) → ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n12) * n9))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ ((n13 * n0) + (n1 * n14))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + ((n13 * n0) + (n1 * n14)))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + (n14 * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + (n14 * n0))))))))))))) ∧ (((∃ n12 : Nat, (((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n3) * n9))) + n4)))) ∧ ((∃ n12 : Nat, (((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n5)))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n12) * n9))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ ((n13 * n0) + (n1 * n14))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + ((n13 * n0) + (n1 * n14)))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + (n14 * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + (n14 * n0))))))))))))) ∧ (((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n2) * n9))) + n6)))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n7)))))))))))) → ((∃ n8 : Nat, (((Nat.succ n4) + n8) = n6)) ∧ (∃ n8 : Nat, (((Nat.succ n5) + n8) = n7))))))))))))))))))) :=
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
