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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 1 3
* 5 5
= 11 12
imp 13 7
all 14
imp 15 7
v n1
* 17 17
= 11 18
imp 16 19
+ 12 3
= 21 1
imp 22 7
all 23
imp 24 7
= 3 0
imp 25 26
imp 27 7
imp 20 28
imp 29 7
+ 3 1
= 18 31
imp 30 32
imp 10 33
all 34
all 35
= 11 17
imp 37 7
all 38
imp 39 7
imp 30 40
imp 10 41
all 42
all 43
+ 17 3
= 45 5
imp 46 7
all 47
imp 48 7
= 31 17
imp 49 50
+ 5 3
= 52 17
imp 53 7
all 54
imp 55 7
= 1 0
imp 56 57
imp 58 7
imp 51 59
imp 60 7
= 17 31
imp 61 62
all 63
all 64
imp 62 61
all 66
all 67
imp 68 7
imp 65 69
imp 70 7
imp 71 7
imp 44 72
imp 73 7
imp 74 7
imp 36 75
imp 76 7"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 2 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 6
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
* 113 17
+ 119 1
* 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
+ 98 5
+ 132 1
= 133 18
imp 134 80
all 135
imp 136 80
imp 137 103
all 138
all 139
all 140
s 17
+ 142 1
= 143 6
imp 144 80
all 145
imp 146 80
imp 94 147
all 148
all 149
= 7 5
imp 151 80
all 152
imp 153 80
imp 154 80
all 155
= 1 0
imp 157 80
s 1
= 5 159
imp 160 80
all 161
imp 162 80
imp 158 163
all 164
imp 94 80
= 8 17
imp 167 80
all 168
imp 169 80
imp 166 170
all 171
all 172
imp 90 80
= 143 5
imp 175 80
all 176
imp 177 80
imp 174 178
imp 94 179
all 180
all 181
s 51
+ 183 1
= 184 17
imp 185 80
all 186
imp 187 80
+ 51 1
* 17 17
= 189 190
imp 191 80
all 192
imp 193 80
* 5 5
= 189 195
imp 194 196
+ 190 1
= 198 51
imp 199 80
all 200
imp 201 80
imp 202 157
imp 203 80
imp 197 204
imp 205 80
+ 1 51
= 195 207
imp 206 208
imp 188 209
all 210
all 211
= 189 5
imp 213 80
all 214
imp 215 80
imp 206 216
imp 188 217
all 218
all 219
= 189 6
imp 221 80
all 222
imp 223 80
all 224
= 7 17
imp 226 80
all 227
imp 228 80
imp 166 229
all 230
all 231
= 207 5
imp 170 233
= 51 0
imp 94 235
imp 236 80
imp 234 237
imp 238 80
= 5 207
imp 239 240
all 241
all 242
imp 240 239
all 244
all 245
imp 246 80
imp 243 247
imp 248 80
imp 249 80
imp 220 250
imp 251 80
hyp
mp 212 253 253
mp 220 253 253
mp 243 253 253
mp 246 256 253
intro 257
mp 249 255 258
intro 259
mp 252 254 260
intro 261
intro 262
= 1 17
refl 5
law 265
subst 264 5 207 253 266
intro 267
mp 234 253 268
spec 155 1 253
= 143 98
imp 271 80
all 272
imp 273 80
imp 107 178
imp 274 275
s 98
+ 277 1
= 278 17
imp 279 80
all 280
imp 281 80
= 278 5
imp 283 80
all 284
imp 285 80
imp 94 286
imp 282 287
all 288
spec 111 159 253
spec 289 5 290
spec 276 1 291
+ 5 51
+ 293 1
= 294 17
imp 295 80
all 296
imp 297 80
= 7 293
imp 299 80
all 300
imp 301 80
+ 17 51
= 143 303
imp 304 80
all 305
imp 306 80
+ 303 1
= 308 5
imp 309 80
all 310
imp 311 80
imp 312 178
imp 307 313
spec 289 207 290
spec 314 5 315
= 159 207
= 6 1
imp 318 178
spec 96 159 253
spec 319 207 320
= 1 293
spec 15 1 253
spec 14 51 323
refl 207
law 325
subst 322 207 189 324 326
= 293 1
+ 1 0
s 329
+ 5 0
s 331
= 332 159
add0 1
law 334
refl 330
law 336
subst 333 329 1 335 337
addS 1 0
law 339
subst 328 330 159 338 340
subst 322 207 159 341 326
subst 318 207 189 324 342
subst 318 189 207 327 343
mp 317 321 344
mp 302 316 345
= 25 17
imp 347 80
all 348
imp 349 80
= 308 98
imp 351 80
all 352
imp 353 80
imp 107 312
imp 354 355
+ 98 51
+ 357 1
= 358 17
imp 359 80
all 360
imp 361 80
= 358 5
imp 363 80
all 364
imp 365 80
imp 94 366
imp 362 367
all 368
spec 111 207 253
spec 369 5 370
spec 356 5 371
imp 328 312
spec 96 207 253
spec 373 5 374
mp 233 375 267
mp 298 372 376
= 5 5
= 17 1
imp 379 107
spec 96 5 253
spec 380 5 381
mp 378 382 266
mp 350 377 383
mp 298 346 384
mp 229 292 385
mp 94 386 253
mp 154 270 387
intro 388
dne 389
intro 390
mp 236 269 391
intro 392
intro 393
gen 394
gen 395
mp 246 263 396
intro 397
imp 170 80
= 189 0
imp 400 80
all 401
imp 402 80
spec 155 0 253
= 189 51
imp 405 80
all 406
imp 407 80
imp 216 216
imp 408 409
= 189 17
imp 411 80
all 412
imp 413 80
imp 94 216
imp 414 415
all 416
spec 111 51 253
spec 417 51 418
spec 410 0 419
spec 224 0 253
mp 408 420 421
= 51 1
imp 423 216
spec 96 51 253
spec 424 0 425
mp 236 253 253
intro 427
intro 428
mp 238 253 429
intro 430
dne 431
= 25 142
imp 433 80
all 434
imp 435 80
= 99 277
imp 437 80
all 438
imp 439 80
imp 286 107
imp 440 441
= 114 17
imp 443 80
all 444
imp 445 80
= 114 5
imp 447 80
all 448
imp 449 80
imp 94 450
imp 446 451
all 452
spec 111 5 253
spec 453 6 454
spec 442 1 455
spec 88 5 253
mp 436 456 457
spec 231 1 253
spec 230 5 459
mp 399 460 253
mp 178 458 461
mp 94 432 462
mp 235 426 463
mp 403 422 464
mp 403 404 465
intro 466
dne 467
mp 240 253 468
intro 469
mp 234 253 253
intro 471
intro 472
mp 238 253 473
intro 474
dne 475
mp 170 476 253
subst 322 207 5 477 326
subst 379 207 207 326 478
mp 240 253 479
intro 480
mp 399 470 481
intro 482
dne 483
intro 484
gen 485
gen 486
mp 243 398 487
intro 488
= 1 5
imp 490 80
spec 181 1 253
spec 180 5 492
imp 107 80
= 8 98
imp 495 80
all 496
imp 497 80
imp 494 498
spec 172 5 253
spec 499 1 500
mp 166 501 253
mp 170 493 502
spec 380 1 381
refl 1
law 505
subst 490 1 5 253 506
mp 90 504 507
mp 94 253 508
intro 509
mp 491 503 510
intro 511
gen 512
gen 513
mp 232 489 514
intro 515
imp 83 224
spec 149 0 253
spec 517 1 518
spec 83 1 253
mp 83 519 520
gen 521
mp 225 516 522
intro 523
+ 51 51
+ 525 1
= 526 293
imp 527 80
all 528
imp 529 80
+ 51 5
+ 531 1
= 532 18
imp 533 80
all 534
imp 535 80
imp 536 414
all 537
spec 140 51 253
spec 538 1 539
spec 537 51 540
= 184 293
imp 542 80
all 543
imp 544 80
= 526 183
imp 546 80
all 547
imp 548 80
= 184 5
imp 550 80
all 551
imp 552 80
= 526 5
imp 554 80
all 555
imp 556 80
imp 553 557
imp 549 558
= 526 17
imp 560 80
all 561
imp 562 80
imp 94 557
imp 563 564
all 565
spec 111 525 253
spec 566 183 567
spec 559 207 568
= 525 183
= 525 1
imp 571 557
spec 96 525 253
spec 572 183 573
= 1 183
= 1 525
+ 51 0
s 577
= 578 159
add0 51
law 580
refl 578
law 582
subst 579 577 51 581 583
addS 51 0
law 585
subst 571 578 183 584 586
refl 525
law 588
subst 576 525 183 587 589
refl 183
law 591
subst 575 183 525 590 592
mp 570 574 593
mp 549 569 594
= 198 293
imp 596 80
all 597
imp 598 80
= 184 190
imp 600 80
all 601
imp 602 80
* 98 98
= 184 604
imp 605 80
all 606
imp 607 80
+ 604 1
= 609 5
imp 610 80
all 611
imp 612 80
imp 613 553
imp 608 614
imp 94 553
imp 188 616
all 617
spec 111 183 253
spec 618 195 619
spec 615 207 620
s 183
s 622
+ 623 1
= 624 190
imp 625 80
all 626
imp 627 80
= 184 623
imp 629 80
all 630
imp 631 80
= 624 5
imp 633 80
all 634
imp 635 80
imp 636 553
imp 632 637
spec 618 623 619
spec 638 195 639
+ 183 183
= 641 623
spec 630 183 253
= 641 1
+ 51 525
+ 51 645
= 1 623
= 623 1
+ 645 51
= 649 1
+ 525 51
+ 51 651
= 652 189
+ 51 189
= 526 654
+ 51 8
= 532 656
all 657
spec 23 51 253
spec 658 51 659
spec 655 51 660
refl 652
law 662
subst 653 651 645 661 663
+ 645 1
+ 51 526
= 665 666
spec 658 525 659
spec 667 51 668
subst 650 652 646 664 669
s 645
= 1 649
+ 645 0
s 673
= 674 159
add0 645
law 676
refl 674
law 678
subst 675 673 645 677 679
addS 645 0
law 681
subst 650 674 671 680 682
refl 649
law 684
subst 672 649 671 683 685
= 623 159
= 622 1
s 525
= 1 651
= 651 1
+ 525 0
s 692
= 693 159
add0 525
law 695
refl 693
law 697
subst 694 692 525 696 698
addS 525 0
law 700
subst 691 693 689 699 701
refl 651
law 703
subst 690 651 689 702 704
= 622 159
refl 622
law 707
subst 706 183 525 590 708
subst 688 689 651 705 709
subst 688 651 645 661 710
refl 623
law 712
subst 687 622 645 711 713
subst 648 671 649 686 714
subst 648 649 646 670 715
subst 647 623 646 716 713
+ 525 525
spec 655 525 660
+ 525 183
= 720 526
refl 720
law 722
subst 721 183 525 590 723
+ 1 183
= 641 725
refl 641
law 727
subst 726 183 525 590 728
subst 644 720 718 724 729
subst 644 718 646 719 730
subst 644 646 623 717 731
mp 642 643 732
intro 733
mp 632 640 734
* 183 183
+ 736 1
= 737 190
imp 738 80
all 739
imp 740 80
= 624 736
imp 742 80
all 743
imp 744 80
= 737 5
imp 746 80
all 747
imp 748 80
imp 749 636
imp 745 750
= 624 17
imp 752 80
all 753
imp 754 80
imp 94 636
imp 755 756
all 757
spec 111 623 253
spec 758 736 759
spec 751 195 760
= 623 736
imp 648 636
spec 96 623 253
spec 763 736 764
= 1 736
= 736 1
* 525 525
= 768 1
* 51 525
+ 770 770
= 771 1
+ 525 770
= 773 526
= 770 1
* 51 51
+ 776 776
= 777 1
+ 51 776
= 779 189
spec 53 51 253
refl 779
law 782
subst 780 776 51 781 783
+ 1 776
= 777 785
refl 777
law 787
subst 786 776 51 781 788
subst 778 779 525 784 789
* 51 189
+ 776 52
= 791 792
* 51 8
* 51 5
+ 795 52
= 794 796
all 797
spec 71 51 253
spec 798 51 799
spec 793 51 800
subst 775 777 525 790 801
refl 773
law 803
subst 774 770 525 802 804
+ 1 770
= 771 806
refl 771
law 808
subst 807 770 525 802 809
subst 772 773 718 805 810
* 525 1
+ 52 52
= 812 813
* 531 1
+ 52 56
= 815 816
all 817
spec 77 51 253
spec 818 51 819
spec 814 525 820
subst 769 771 718 811 821
subst 769 718 646 719 822
* 525 183
= 824 812
refl 824
law 826
subst 825 183 525 590 827
* 1 183
= 736 829
refl 736
law 831
subst 830 183 525 590 832
subst 767 824 768 828 833
subst 767 768 646 823 834
subst 766 736 646 835 832
subst 648 646 736 836 716
mp 762 765 837
mp 745 761 838
= 198 190
imp 840 80
all 841
imp 842 80
= 737 604
imp 844 80
all 845
imp 846 80
imp 613 749
imp 847 848
= 737 17
imp 850 80
all 851
imp 852 80
imp 94 749
imp 853 854
all 855
spec 111 736 253
spec 856 195 857
spec 849 195 858
= 184 98
imp 860 80
all 861
imp 862 80
= 737 121
imp 864 80
all 865
imp 866 80
imp 553 867
imp 863 868
= 184 113
imp 870 80
all 871
imp 872 80
* 183 17
+ 874 1
* 113 5
= 875 876
imp 877 80
all 878
imp 879 80
imp 94 880
imp 873 881
all 882
= 875 121
imp 884 80
all 885
imp 886 80
imp 94 887
imp 863 888
all 889
all 890
spec 130 183 253
spec 891 5 892
spec 883 183 893
spec 869 5 894
mp 188 895 253
mp 188 896 253
mp 741 859 897
= 195 195
= 190 1
imp 900 613
spec 96 195 253
spec 901 195 902
refl 195
law 904
mp 899 903 905
mp 843 898 906
mp 741 839 907
mp 628 735 908
mp 603 621 909
spec 901 207 902
= 189 604
imp 912 80
all 913
imp 914 80
imp 915 191
= 609 51
imp 917 80
all 918
imp 919 80
imp 920 157
imp 921 80
imp 916 922
imp 923 80
= 190 207
imp 924 925
imp 863 926
spec 211 5 253
spec 927 1 928
mp 188 929 253
mp 206 930 253
mp 208 911 931
mp 599 910 932
mp 545 595 933
mp 530 541 934
intro 935
intro 936
gen 937
gen 938
mp 220 524 939
intro 940
= 1 531
mp 197 253 253
intro 943
intro 944
mp 205 253 945
intro 946
dne 947
= 189 183
imp 949 80
all 950
imp 951 80
imp 553 216
imp 952 953
spec 417 183 418
spec 954 195 955
spec 88 51 253
mp 952 956 957
mp 603 958 909
mp 194 948 959
refl 189
law 961
subst 942 189 195 960 962
subst 900 189 207 327 963
intro 964
intro 965
gen 966
gen 967
mp 212 941 968
intro 969
spec 164 1 253
mp 158 971 253
s 113
+ 973 1
= 974 98
imp 975 80
all 976
imp 977 80
spec 976 1 253
+ 973 5
= 980 1
= 1 98
+ 113 17
= 1 983
refl 132
law 985
subst 984 132 17 253 986
refl 17
law 988
subst 982 17 132 987 989
= 980 114
subst 264 5 159 253 266
+ 1 98
+ 51 993
+ 98 159
+ 113 6
= 1 996
= 996 1
+ 98 189
+ 113 531
= 1000 1
+ 51 99
+ 113 5
+ 51 1003
= 1004 189
+ 1 113
= 114 1006
spec 15 98 253
spec 1007 1 1008
refl 1002
law 1010
subst 1005 99 993 1009 1011
+ 113 189
+ 51 114
= 1013 1014
v n5
+ 1016 8
+ 1016 1
+ 5 1018
= 1017 1019
all 1020
spec 34 98 253
spec 1021 51 1022
spec 1015 1 1023
subst 1001 1002 994 1012 1024
= 996 114
refl 995
law 1027
subst 1026 159 189 343 1028
subst 998 999 994 1025 1029
subst 997 995 994 1030 1028
+ 51 98
+ 1032 1
+ 51 113
+ 1034 5
= 1035 1
+ 1034 1
= 1037 1014
spec 658 98 659
spec 1038 1 1039
subst 1036 1002 994 1012 1040
= 980 13
= 973 1
spec 1007 51 1008
+ 113 51
= 1 1045
= 1045 1
+ 98 0
s 1048
+ 113 0
s 1050
= 1051 159
add0 98
law 1053
refl 1049
law 1055
subst 1052 1048 98 1054 1056
addS 98 0
law 1058
subst 1047 1049 277 1057 1059
refl 357
law 1061
subst 1046 357 277 1060 1062
subst 1043 357 1032 1044 1063
refl 278
law 1065
subst 1042 277 1032 1064 1066
subst 981 1033 994 1041 1067
subst 981 994 995 1031 1068
subst 991 159 5 992 1069
subst 981 132 17 990 1070
mp 279 979 1071
intro 1072
mp 978 253 1073
intro 1074
gen 1075
mp 162 972 1076
intro 1077
dne 1078
mp 282 253 1079
intro 1080
= 98 1
= 98 99
subst 490 1 0 253 506
= 1 1048
+ 17 0
add0 17
law 1087
refl 1086
law 1089
subst 1085 1086 17 1088 1090
subst 1083 0 1 1084 1091
subst 1082 25 5 253 1092
mp 37 253 1093
intro 1094
dne 1095
mp 282 253 1096
intro 1097
mp 158 1081 1098
intro 1099
dne 1100
mp 282 253 1101
intro 1102
gen 1103
mp 93 253 1104
intro 1105
dne 1106
intro 1107
intro 1108
gen 1109
gen 1110
mp 182 970 1111
intro 1112
imp 178 80
= 8 142
imp 1115 80
all 1116
imp 1117 80
imp 1114 1118
all 1119
imp 172 1120
all 1121
imp 83 80
= 8 0
imp 1124 80
all 1125
imp 1126 80
imp 1123 1127
all 1128
ind 172
mp 83 253 520
intro 1131
dne 1132
intro 1133
gen 1134
mp 1129 1130 1135
= 25 277
imp 1137 80
all 1138
imp 1139 80
= 8 973
imp 1141 80
all 1142
imp 1143 80
spec 149 1 253
spec 148 17 1145
imp 450 80
= 8 113
imp 1148 80
all 1149
imp 1150 80
imp 1147 1151
spec 1152 1 253
= 974 5
imp 1154 80
all 1155
imp 1156 80
= 974 6
imp 1158 80
all 1159
imp 1160 80
imp 450 1161
spec 149 17 253
spec 1162 1 1163
mp 107 1164 253
subst 1157 159 5 992 1165
mp 282 253 1166
intro 1167
mp 494 1153 1168
mp 498 1146 1169
subst 1144 159 5 992 1170
mp 1140 253 1171
intro 1172
gen 1173
mp 162 972 1174
intro 1175
dne 1176
mp 1118 253 1177
intro 1178
= 8 277
imp 1180 80
all 1181
imp 1182 80
spec 83 6 253
subst 1183 0 1 1084 1184
mp 1118 253 1185
intro 1186
mp 158 1179 1187
intro 1188
dne 1189
intro 1190
gen 1191
intro 1192
gen 1193
mp 1122 1136 1194
mp 173 1113 1195
intro 1196
= 159 0
imp 1198 80
= 6 159
imp 1200 80
all 1201
imp 1202 80
imp 1199 1203
imp 164 1204
all 1205
= 0 0
imp 1207 80
= 0 159
imp 1209 80
all 1210
imp 1211 80
imp 1208 1212
ind 164
refl 0
law 1215
mp 1207 253 1216
intro 1217
dne 1218
intro 1219
mp 1213 1214 1220
= 159 159
spec 1201 1 253
refl 159
law 1224
mp 1222 1223 1225
intro 1226
intro 1227
intro 1228
gen 1229
mp 1206 1221 1230
mp 165 1197 1231
intro 1232
nz 1
law 1234
+ 5 159
= 1236 331
+ 1 6
= 1238 329
= 6 0
imp 1239 1240
+ 1 142
= 1242 13
= 142 5
imp 1243 1244
all 1245
spec 46 159 253
spec 1246 0 1247
spec 1241 5 1248
+ 17 6
= 1250 1
+ 142 5
= 1252 1
= 1 1086
add0 5
law 1255
refl 331
law 1257
subst 1254 331 5 1256 1258
subst 1253 5 331 1259 253
+ 51 13
= 1 1252
+ 51 17
+ 1263 5
= 1264 1
+ 51 18
= 1266 189
= 25 42
spec 15 5 253
spec 1268 1 1269
refl 656
law 1271
subst 1267 8 13 1270 1272
+ 1263 1
+ 51 25
= 1274 1275
spec 658 5 659
spec 1276 1 1277
subst 1265 656 1261 1273 1278
= 1252 13
= 142 1
spec 1268 51 1269
= 1 303
= 303 1
s 1086
= 1285 159
refl 332
law 1287
subst 1286 331 5 1256 1288
addS 5 0
law 1290
subst 1284 332 6 1289 1291
refl 293
law 1293
subst 1283 293 6 1292 1294
subst 1281 293 531 1282 1295
refl 7
law 1297
subst 1280 6 531 1296 1298
subst 1253 532 1261 1279 1299
subst 1262 7 1261 1300 1298
+ 5 189
+ 17 531
= 1303 1
+ 17 189
= 1305 1275
+ 98 8
+ 5 99
= 1307 1308
all 1309
spec 34 5 253
spec 1310 51 1311
spec 1306 1 1312
subst 1304 656 1261 1273 1313
= 1250 25
refl 1236
law 1316
subst 1315 159 189 343 1317
subst 1251 1302 1261 1314 1318
subst 1251 1261 7 1301 1319
subst 1251 7 331 1260 1320
mp 1237 1249 1321
mp 1198 1235 1322
mp 80 253 1323
intro 1324
gen 1325
mp 153 253 1326
intro 1327
dne 1328
intro 1329
gen 1330
mp 156 1233 1331
intro 1332
= 278 142
imp 1334 80
all 1335
imp 1336 80
spec 1335 1 253
+ 277 5
= 1339 159
= 1 132
refl 25
law 1342
subst 1341 25 5 253 1343
subst 264 5 25 1344 266
= 1339 1
+ 51 42
s 25
s 132
= 1 1349
= 1349 1
+ 42 51
+ 5 98
+ 1353 51
= 1354 1
+ 1 1263
= 1302 656
spec 34 1 253
spec 33 51 1358
spec 1357 17 1359
+ 1 303
+ 5 357
= 1362 8
= 99 993
spec 15 17 253
spec 1364 51 1365
refl 1361
law 1367
subst 1363 303 1263 1366 1368
+ 1353 1
= 1370 1308
spec 23 1 253
spec 22 17 1372
spec 1371 51 1373
subst 1355 1361 1356 1369 1374
subst 1355 1356 1347 1360 1375
s 42
= 1 1354
+ 42 0
s 1379
+ 1353 0
s 1381
= 1382 159
add0 42
law 1384
refl 1380
law 1386
subst 1383 1379 42 1385 1387
addS 42 0
law 1389
subst 1355 1380 1377 1388 1390
refl 1352
law 1392
subst 1378 1352 1377 1391 1393
= 1349 159
spec 1364 1 1365
refl 1348
law 1397
subst 1395 25 42 1396 1398
subst 1351 1377 1352 1394 1399
subst 1351 1352 1347 1376 1400
subst 1350 1348 1347 1401 1398
+ 1032 5
= 1403 1
+ 51 132
= 1405 189
refl 1275
law 1407
subst 1406 25 42 1396 1408
= 1033 1002
spec 658 17 659
spec 1410 1 1411
subst 1404 1275 1347 1409 1412
= 1339 13
= 277 1
= 1 357
= 357 1
= 1049 159
refl 1285
law 1419
subst 1418 1086 17 1088 1420
addS 17 0
law 1422
subst 1417 1285 142 1421 1423
refl 303
law 1425
subst 1416 303 142 1424 1426
subst 1415 303 1263 1366 1427
refl 143
law 1429
subst 1414 142 1263 1428 1430
subst 1346 1274 1347 1413 1431
subst 1346 1347 1348 1402 1432
subst 1340 25 5 1345 1433
mp 144 1338 1434
intro 1435
mp 1337 253 1436
intro 1437
gen 1438
mp 93 253 1439
intro 1440
dne 1441
intro 1442
gen 1443
gen 1444
mp 150 1333 1445
intro 1446
spec 116 1 253
+ 99 5
= 1449 18
+ 1003 1
= 1451 99
= 1003 98
imp 1452 1453
+ 1016 17
+ 1455 1
= 1456 8
= 1455 5
imp 1457 1458
all 1459
spec 40 99 253
spec 1460 17 1461
spec 1454 5 1462
+ 1003 17
= 1464 1
+ 1 1353
+ 983 5
= 1 1467
= 1467 1
+ 17 113
+ 1470 5
= 1471 1
+ 5 993
spec 1310 1 1311
spec 32 98 1474
+ 17 1003
= 1476 25
refl 1308
law 1478
subst 1477 99 993 1009 1479
+ 1470 1
+ 17 114
= 1481 1482
= 133 1307
all 1484
spec 23 5 253
spec 1485 98 1486
spec 1483 1 1487
subst 1472 1308 1473 1480 1488
subst 1472 1473 1466 1475 1489
= 1467 13
spec 1007 5 1008
refl 133
law 1493
subst 1491 132 1353 1492 1494
subst 1469 1370 1466 1490 1495
subst 1468 133 1466 1496 1494
+ 993 5
+ 5 113
+ 1499 17
= 1500 1
+ 1 132
+ 5 983
= 1503 8
refl 1502
law 1505
subst 1504 132 1353 1492 1506
+ 1499 1
+ 5 114
= 1508 1509
spec 22 98 1372
spec 1510 5 1511
subst 1501 1502 1466 1507 1512
= 1464 42
refl 1449
law 1515
subst 1514 99 993 1009 1516
subst 1465 1498 1466 1513 1517
subst 1465 1466 133 1497 1518
subst 1465 133 18 253 1519
mp 1450 1463 1520
mp 100 1448 1521
intro 1522
mp 118 253 1523
intro 1524
gen 1525
mp 136 253 1526
intro 1527
dne 1528
intro 1529
gen 1530
gen 1531
gen 1532
mp 141 1447 1533
intro 1534
* 1016 98
+ 1536 1
= 1537 119
imp 1538 80
all 1539
imp 1540 80
v n6
* 1542 113
+ 1543 1
= 1544 1536
imp 1545 80
all 1546
imp 1547 80
* 5 98
* 113 1
+ 1549 1550
+ 1536 1551
= 1552 119
spec 1546 1551 253
* 17 113
+ 1555 61
+ 1543 1556
* 1 98
= 1557 1558
+ 1016 5
= 1 1016
+ 1542 17
= 1 1562
refl 1560
law 1564
subst 1563 1560 113 253 1565
refl 113
law 1567
subst 1561 113 1560 1566 1568
* 1562 5
+ 1555 1570
+ 1543 1571
* 1562 1
= 1572 1573
= 1 1003
refl 99
law 1576
subst 1575 99 17 253 1577
subst 982 17 99 1578 989
= 1572 1
* 1 1016
* 98 1016
+ 1549 1582
+ 1581 1583
+ 61 1584
* 1560 99
* 1562 1003
= 1 1587
= 1587 1
+ 5 1016
* 1590 993
+ 17 1542
* 1592 1499
= 1593 1
+ 61 1549
+ 1581 1582
+ 1595 1596
* 5 17
+ 1598 1555
* 5 1542
* 113 1542
+ 1600 1601
+ 1599 1602
= 1603 1
+ 1549 1596
+ 61 1605
+ 1555 1602
+ 1598 1607
+ 1598 1
= 1608 1609
+ 1600 1
+ 1555 1611
+ 1555 1
+ 1600 1613
= 1612 1614
+ 1582 8
+ 1582 1
+ 5 1617
= 1616 1618
all 1619
spec 34 1549 253
spec 1620 1581 1621
spec 1615 1582 1622
refl 1606
law 1624
subst 1610 1605 1584 1623 1625
+ 1599 1
+ 1598 1613
= 1627 1628
* 17 98
+ 1630 5
+ 1631 1
+ 1630 8
= 1632 1633
all 1634
spec 23 61 253
spec 1635 1549 1636
spec 1629 1596 1637
subst 1604 1606 1585 1626 1638
* 5 993
* 1016 993
+ 1640 1641
* 17 1499
* 1542 1499
+ 1643 1644
= 1645 1
+ 1595 1641
+ 1599 1644
= 1648 1627
= 1644 1
* 1016 1
+ 1651 1536
* 1542 5
+ 1653 1543
= 1654 1
+ 1581 1536
+ 1600 1543
= 1657 1611
* 1542 1
* 1 1542
= 1659 1660
spec 63 1016 253
spec 1661 98 1662
refl 1656
law 1664
subst 1658 1536 1582 1663 1665
+ 1 1543
= 1654 1667
spec 1661 1 1662
refl 1652
law 1670
subst 1668 1651 1581 1669 1671
subst 1655 1656 1596 1666 1672
* 1542 8
+ 1653 1659
= 1674 1675
v n7
* 1677 8
* 1677 5
* 1677 1
+ 1679 1680
= 1678 1681
all 1682
spec 71 1016 253
spec 1683 1 1684
spec 1676 98 1685
subst 1650 1652 1596 1673 1686
refl 1647
law 1688
subst 1649 1641 1596 1687 1689
+ 1 1644
= 1645 1691
= 1643 1
+ 56 1549
+ 66 1555
+ 1 1555
= 1695 1696
* 1 17
= 67 1698
spec 63 5 253
spec 1699 1 1700
refl 1694
law 1702
subst 1697 56 61 1701 1703
* 98 8
* 98 1
+ 121 1706
= 1705 1707
all 1708
spec 71 5 253
spec 1709 1 1710
spec 69 98 1711
subst 1693 1694 1595 1704 1712
refl 1642
law 1714
subst 1692 1640 1595 1713 1715
subst 1646 1647 1597 1690 1716
* 1592 1
+ 67 1659
= 1718 1719
* 132 1
+ 1706 56
= 1721 1722
all 1723
spec 77 5 253
spec 1724 1016 1725
spec 1720 993 1726
subst 1594 1642 1597 1717 1727
subst 1594 1597 1585 1639 1728
* 1590 99
* 1592 1003
= 1731 1718
refl 1730
law 1733
subst 1732 99 993 1009 1734
* 1 1003
= 1587 1736
+ 1542 1
+ 1 1542
= 1738 1739
spec 15 1016 253
spec 1740 5 1741
refl 1586
law 1743
subst 1737 1560 1590 1742 1744
subst 1589 1730 1591 1735 1745
subst 1589 1591 1585 1729 1746
subst 1588 1586 1585 1747 1744
+ 1581 1549
+ 61 1749
+ 1582 1750
+ 1600 1555
+ 1598 1752
+ 1601 1753
= 1754 1
+ 1582 1749
+ 61 1756
+ 1601 1752
+ 1598 1758
= 1759 1609
= 1758 1
+ 1582 1549
+ 1581 1762
+ 1601 1555
+ 1600 1764
= 1765 1611
+ 1601 1
+ 1 1601
= 1767 1768
spec 15 1582 253
spec 1769 1549 1770
refl 1763
law 1772
subst 1766 1762 1583 1771 1773
+ 1601 1611
+ 1600 1767
= 1775 1776
* 1016 1677
+ 1778 8
+ 1778 1
+ 5 1780
= 1779 1781
all 1782
spec 34 1582 253
spec 1783 1581 1784
spec 1777 1549 1785
subst 1761 1763 1584 1774 1786
refl 1757
law 1788
subst 1760 1756 1584 1787 1789
+ 1601 1609
+ 1598 1767
= 1791 1792
spec 1783 61 1784
spec 1793 1749 1794
subst 1755 1757 1585 1790 1795
* 1560 1
+ 1549 1797
+ 1582 1798
+ 1601 1571
= 1800 1767
= 1571 1
+ 61 1581
+ 1549 1803
+ 1598 1600
+ 1555 1805
= 1806 1
+ 1549 1581
+ 61 1808
+ 1555 1600
+ 1598 1810
= 1811 1609
= 1613 1696
spec 15 1549 253
spec 1813 1581 1814
refl 1809
law 1816
subst 1812 1808 1749 1815 1817
+ 1555 1609
= 1819 1628
spec 1620 61 1621
spec 1820 1581 1821
subst 1807 1809 1750 1818 1822
= 1571 1613
= 1570 1
* 1590 1
* 1592 5
= 1827 1
+ 56 1651
+ 66 1653
= 1830 1
+ 61 1651
+ 1598 1653
= 1833 1609
refl 1832
law 1835
subst 1834 1651 1581 1669 1836
+ 1 1653
= 1830 1838
refl 1829
law 1840
subst 1839 56 61 1701 1841
subst 1831 1832 1803 1837 1842
spec 1720 1 1726
subst 1828 1829 1803 1843 1844
= 1570 61
refl 1797
law 1847
subst 1846 1560 1590 1742 1848
subst 1825 1826 1803 1845 1849
refl 1798
law 1851
subst 1824 1797 1803 1850 1852
subst 1802 1804 1750 1823 1853
refl 1799
law 1855
subst 1801 1798 1750 1854 1856
+ 1 1571
= 1572 1858
+ 1536 1798
refl 1860
law 1861
subst 1859 1536 1582 1663 1862
subst 1580 1799 1751 1857 1863
subst 1580 1751 1585 1796 1864
subst 1580 1585 1586 1748 1865
subst 1574 99 17 1579 1866
subst 1559 1560 113 1569 1867
mp 1553 1554 1868
intro 1869
mp 1548 253 1870
intro 1871
gen 1872
mp 102 253 1873
intro 1874
dne 1875
mp 1541 253 1876
intro 1877
gen 1878
mp 117 253 1879
intro 1880
dne 1881
intro 1882
intro 1883
gen 1884
gen 1885
gen 1886
gen 1887
mp 131 1535 1888
intro 1889
= 1018 98
imp 1891 80
all 1892
imp 1893 80
+ 113 8
= 1895 17
spec 1892 8 253
+ 1016 18
= 1898 1
= 1898 13
= 1 113
= 1 1455
refl 1003
law 1903
subst 1902 1003 98 253 1904
refl 98
law 1906
subst 1901 98 1003 1905 1907
+ 1 1499
+ 1455 5
= 1 1910
= 1910 1
+ 17 1016
+ 1913 5
= 1914 1
+ 5 1006
spec 32 113 1474
+ 17 1560
= 1918 25
+ 1 1016
= 1018 1920
spec 15 113 253
spec 1921 1 1922
refl 1509
law 1924
subst 1919 114 1006 1923 1925
+ 1913 1
+ 17 1018
= 1927 1928
spec 1485 113 1486
spec 1929 1 1930
subst 1915 1509 1916 1926 1931
subst 1915 1916 1909 1917 1932
= 1910 13
spec 1921 5 1922
refl 1451
law 1936
subst 1934 1003 1499 1935 1937
subst 1912 1508 1909 1933 1938
subst 1911 1451 1909 1939 1937
+ 113 13
+ 5 17
+ 1016 1942
= 1943 1
+ 1 1003
+ 5 1455
= 1946 8
refl 1945
law 1948
subst 1947 1003 1499 1935 1949
+ 1542 8
+ 5 1738
= 1951 1952
all 1953
spec 34 113 253
spec 1954 1 1955
spec 1020 5 1956
subst 1944 1945 1909 1950 1957
= 1898 1018
refl 1895
law 1960
subst 1959 8 13 1270 1961
subst 1899 1941 1909 1958 1962
subst 1899 1909 1451 1940 1963
subst 1900 1003 98 1908 1964
subst 1899 99 17 1579 1965
mp 1896 1897 1966
intro 1967
mp 1894 253 1968
intro 1969
gen 1970
mp 102 253 1971
intro 1972
dne 1973
mp 446 253 1974
intro 1975
gen 1976
mp 102 253 1977
intro 1978
dne 1979
intro 1980
intro 1981
gen 1982
gen 1983
gen 1984
mp 112 1890 1985
intro 1986
= 331 1
spec 92 0 253
= 1086 1
subst 1990 5 1 253 1256
mp 1988 1989 1991
intro 1992
intro 1993
gen 1994
gen 1995
mp 97 1987 1996
intro 1997
= 207 159
spec 86 51 253
= 1 6
subst 2001 159 189 343 1225
subst 328 189 159 2002 324
mp 1999 2000 2003
intro 2004
gen 2005
mp 89 1998 2006
intro 2007
spec 81 1 253
spec 3 1 253
mp 3 2009 2010
intro 2011
gen 2012
mp 84 2008 2013
intro 2014
+ 98 17
* 2016 5
= 2017 1
* 1 18
* 5 2016
= 2020 1
+ 1698 61
+ 1549 1598
= 2023 1
+ 67 61
+ 121 1598
+ 121 1
= 2026 2027
spec 63 1 253
spec 62 5 2029
refl 2025
law 2031
subst 2028 61 56 2030 2032
+ 1 1598
= 2023 2034
spec 62 17 2029
refl 2022
law 2037
subst 2035 1698 67 2036 2038
subst 2024 2025 74 2033 2039
* 5 99
+ 1549 56
= 2041 2042
spec 71 1 253
spec 70 17 2044
spec 2043 5 2045
subst 2021 2022 74 2040 2046
* 2016 1
* 1 2016
= 2048 2049
spec 63 18 253
spec 2050 1 2051
subst 2018 2019 74 2047 2052
gen 2053
gen 2054
gen 2055
mp 78 2015 2056
intro 2057
* 17 1236
* 17 159
+ 66 2060
= 2059 2061
imp 69 2062
all 2063
* 5 329
* 5 0
+ 56 2066
= 2065 2067
ind 69
* 17 331
= 2070 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 2074 2075
* 17 0
= 1 2077
mul0 5
law 2079
refl 2066
law 2081
subst 2078 2066 0 2080 2082
refl 2073
law 2084
subst 2076 0 2066 2083 2085
= 1 2074
add0 56
law 2088
subst 2087 2073 56 2089 2085
subst 2072 2073 2067 2086 2090
= 2070 67
refl 2065
law 2093
subst 2092 329 1 335 2094
subst 2071 56 2067 2091 2095
mp 2068 2069 2096
* 98 1250
= 2098 1
* 17 9
s 18
* 98 2101
= 2102 1
+ 65 17
* 98 18
+ 2105 98
= 2106 1
+ 68 17
* 98 17
+ 2109 121
+ 2110 98
= 2111 1
+ 67 17
+ 66 2113
+ 121 98
+ 2109 2115
+ 2109 1
= 2116 2117
* 98 6
= 1 2119
mulS 17 1
law 2121
refl 2060
law 2123
subst 2120 2060 2113 2122 2124
refl 2114
law 2126
subst 2118 2113 2060 2125 2127
+ 2110 1
+ 2109 2027
= 2129 2130
* 113 98
+ 2132 5
+ 2133 1
+ 2132 8
= 2134 2135
all 2136
spec 23 66 253
spec 2137 67 2138
spec 2131 17 2139
subst 2112 2114 2061 2128 2140
= 2106 993
refl 2104
law 2143
subst 2142 65 68 253 2144
subst 2107 2108 2061 2141 2145
mulS 17 8
law 2147
subst 2103 2104 2061 2146 2148
= 2098 1706
addS 5 1
law 2151
refl 2059
law 2153
subst 2150 1236 9 2152 2154
subst 2099 2100 2061 2149 2155
intro 2156
gen 2157
mp 2064 2097 2158
gen 2159
gen 2160
mp 72 2058 2161
intro 2162
* 5 159
* 159 5
= 2164 2165
imp 62 2166
all 2167
* 1 0
= 2169 48
ind 62
= 2066 1
* 0 5
= 1 2173
spec 49 1 253
refl 48
law 2176
subst 2174 48 0 2175 2177
mul0 1
law 2179
subst 2172 0 48 2178 2180
mp 2170 2171 2181
* 17 6
= 2183 1
+ 56 5
+ 66 17
= 2186 1
+ 61 5
* 6 17
= 1 2189
spec 59 1 253
spec 58 5 2191
refl 2165
law 2193
subst 2190 2165 2188 2192 2194
= 2186 42
refl 2185
law 2197
subst 2196 56 61 253 2198
subst 2187 2188 2165 2195 2199
mulS 5 1
law 2201
subst 2184 2185 2165 2200 2202
intro 2203
gen 2204
mp 2168 2182 2205
gen 2206
mp 64 2163 2207
intro 2208
* 6 159
+ 2164 159
= 2210 2211
imp 58 2212
all 2213
* 159 0
+ 2169 0
= 2215 2216
ind 58
* 6 0
= 2219 1
= 0 1
+ 2066 0
= 1 2222
add0 2169
law 2224
refl 2216
law 2226
subst 2223 2216 2169 2225 2227
= 1 2066
refl 2169
law 2230
subst 2229 2169 0 2180 2231
subst 2221 2169 2216 2228 2232
mul0 159
law 2234
subst 2220 0 2216 2233 2235
mp 2217 2218 2236
* 142 6
= 2238 1
+ 55 6
* 142 5
+ 2241 142
= 2242 1
+ 57 6
+ 66 5
+ 2245 142
= 2246 1
+ 57 5
s 2248
+ 2245 17
s 2250
= 2251 1
+ 2185 1
s 2253
+ 2186 5
s 2255
= 2256 1
+ 2185 159
+ 2186 6
= 2259 1238
= 1 2183
refl 2164
law 2262
subst 2261 2164 2185 2202 2263
refl 2258
law 2265
subst 2260 2185 2164 2264 2266
= 1 2259
addS 2185 1
law 2269
subst 2268 2258 2254 2270 2266
subst 2257 2258 2211 2267 2271
= 2251 159
+ 2245 1
+ 2075 5
= 2274 2275
+ 2109 5
+ 2277 1
+ 2117 5
= 2278 2279
all 2280
spec 29 56 253
spec 2281 1 2282
spec 2276 5 2283
refl 2249
law 2285
subst 2273 2248 2253 2284 2286
subst 2252 2254 2211 2272 2287
addS 57 5
law 2289
subst 2247 2249 2211 2288 2290
= 2242 1242
refl 2240
law 2293
subst 2292 55 57 253 2294
subst 2243 2244 2211 2291 2295
mulS 6 1
law 2297
subst 2239 2240 2211 2296 2298
intro 2299
gen 2300
mp 2214 2237 2301
gen 2302
mp 60 2209 2303
intro 2304
* 51 159
= 2306 159
imp 53 2307
all 2308
* 51 0
= 2310 0
ind 53
mul0 51
law 2313
mp 2311 2312 2314
* 51 6
= 2316 1
+ 52 51
+ 795 51
= 2319 1
+ 52 0
s 2321
+ 795 0
s 2323
= 2324 1
s 52
s 795
= 2327 159
refl 2326
law 2329
subst 2328 52 1 253 2330
= 2324 159
add0 52
law 2333
refl 2322
law 2335
subst 2332 2321 52 2334 2336
subst 2325 2326 159 2331 2337
addS 52 0
law 2339
subst 2320 2322 159 2338 2340
mulS 51 1
law 2342
subst 2317 2318 159 2341 2343
intro 2344
gen 2345
mp 2309 2315 2346
mp 54 2305 2347
intro 2348
* 0 159
= 2350 0
imp 49 2351
all 2352
* 0 0
= 2354 0
ind 49
mul0 0
law 2357
mp 2355 2356 2358
* 0 6
= 2360 1
+ 48 0
+ 2173 0
= 2363 1
add0 48
law 2365
subst 2364 48 0 253 2366
mulS 0 1
law 2368
subst 2361 2362 0 2367 2369
intro 2370
gen 2371
mp 2353 2359 2372
mp 50 2349 2373
intro 2374
= 99 25
= 98 17
imp 2376 2377
= 114 8
= 113 5
imp 2379 2380
all 2381
spec 40 17 253
spec 2382 5 2383
spec 2378 1 2384
= 132 1
= 1353 1
spec 14 5 323
subst 2387 13 8 2388 253
subst 2386 42 8 2389 1396
mp 36 2385 2390
intro 2391
gen 2392
gen 2393
gen 2394
mp 47 2375 2395
intro 2396
+ 17 159
= 2398 1236
imp 2399 37
imp 38 2400
all 2401
= 331 329
imp 2403 90
ind 38
subst 1990 329 1 335 253
subst 379 331 1 2406 1259
intro 2407
mp 2404 2405 2408
= 1348 9
inj 25 8
law 2411
+ 98 6
= 2413 1
subst 2414 1236 9 2152 253
= 1 2413
addS 17 1
law 2417
refl 2398
law 2419
subst 2416 2398 1348 2418 2420
subst 1351 2398 9 2415 2421
mp 2410 2412 2422
mp 36 253 2423
intro 2424
intro 2425
gen 2426
mp 2402 2409 2427
gen 2428
gen 2429
mp 41 2397 2430
intro 2431
+ 98 18
= 2433 1
+ 2016 5
= 2435 1
+ 1942 1
+ 17 98
+ 2438 1
+ 17 99
= 2439 2440
spec 1485 17 1486
spec 2441 1 2442
= 2435 13
spec 1364 5 1365
refl 19
law 2446
subst 2444 18 1942 2445 2447
subst 2436 2437 31 2443 2448
= 1 2435
+ 2016 1
+ 98 25
= 2451 2452
= 1451 1895
all 2454
spec 23 17 253
spec 2455 5 2456
spec 2453 1 2457
subst 2450 19 20 2458 2447
subst 2434 19 31 2449 2459
gen 2460
gen 2461
gen 2462
mp 35 2432 2463
intro 2464
+ 17 13
+ 132 17
= 1 2467
spec 2455 1 2456
spec 1484 5 2469
refl 26
law 2471
subst 2468 26 2466 2470 2472
= 2433 99
refl 20
law 2475
subst 2474 8 13 1270 2476
subst 2434 2466 26 2473 2477
subst 2436 20 26 2478 2458
gen 2479
gen 2480
gen 2481
mp 30 2465 2482
intro 2483
+ 18 159
+ 17 1236
= 2485 2486
imp 21 2487
all 2488
+ 8 0
+ 5 329
= 2490 2491
ind 21
+ 18 0
= 2494 1
= 18 25
= 1 331
refl 329
law 2498
subst 2497 329 1 335 2499
refl 8
law 2501
subst 2496 1 329 2500 2502
add0 8
law 2504
subst 2495 8 2491 2503 2505
mp 2492 2493 2506
+ 2016 6
= 2508 1
s 19
s 2435
= 2511 1
s 20
s 2433
= 2514 1
+ 17 9
+ 98 2101
= 2517 99
= 1 1250
subst 2519 1236 9 2152 1317
refl 2516
law 2521
subst 2518 9 1236 2520 2522
= 1 2517
addS 17 8
law 2525
subst 2524 2516 2513 2526 2522
subst 2515 2516 2486 2523 2527
= 2511 159
refl 2510
law 2530
subst 2529 19 20 253 2531
subst 2512 2513 2486 2528 2532
addS 18 1
law 2534
subst 2509 2510 2486 2533 2535
intro 2536
gen 2537
mp 2489 2507 2538
gen 2539
gen 2540
mp 24 2484 2541
intro 2542
+ 159 5
= 1236 2544
imp 14 2545
all 2546
= 329 2
ind 14
+ 0 5
= 1 2550
refl 2
law 2552
subst 2551 2 1 2010 2553
subst 1988 1 2 2554 335
mp 2548 2549 2555
= 2101 1
s 13
+ 6 17
= 1 2559
spec 11 1 253
spec 10 5 2561
refl 2544
law 2563
subst 2560 2544 2558 2562 2564
= 2101 159
refl 9
law 2567
subst 2566 8 13 253 2568
subst 2557 2558 2544 2565 2569
subst 1251 9 2544 2570 2152
intro 2571
gen 2572
mp 2547 2556 2573
gen 2574
mp 16 2543 2575
intro 2576
+ 6 159
s 1236
= 2578 2579
imp 10 2580
all 2581
+ 159 0
= 2583 330
ind 10
+ 6 0
= 2586 1
subst 1200 1 329 2500 1225
add0 159
law 2589
subst 2587 159 330 2588 2590
mp 2584 2585 2591
+ 142 6
= 2593 1
s 7
s 1252
= 2596 1
s 9
s 2101
= 2599 159
refl 2598
law 2601
subst 2600 9 1236 2520 2602
= 2596 159
refl 2595
law 2605
subst 2604 7 9 253 2606
subst 2597 2598 2579 2603 2607
addS 6 1
law 2609
subst 2594 2595 2579 2608 2610
intro 2611
gen 2612
mp 2582 2592 2613
gen 2614
mp 12 2577 2615
intro 2616
+ 0 159
= 2618 159
imp 3 2619
all 2620
+ 0 0
= 2622 0
ind 3
add0 0
law 2625
mp 2623 2624 2626
+ 0 6
= 2628 1
s 2
s 2550
= 2631 159
refl 2630
law 2633
subst 2632 2 1 253 2634
addS 0 1
law 2636
subst 2629 2630 159 2635 2637
intro 2638
gen 2639
mp 2621 2627 2640
mp 4 2617 2641"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (n0 * n0)) → False)) → False) → (((Nat.succ 0) + n1) = (n0 * n0))) → ((((∀ n2 : Nat, ((((n0 * n0) + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → ((n0 * n0) = (n1 + (Nat.succ 0))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (n0 * n0)) → False)) → False) → (((Nat.succ 0) + n1) = (n0 * n0))) → ((((∀ n2 : Nat, ((((n0 * n0) + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((n1 + (Nat.succ 0)) = n0)) → ((((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → ((Nat.succ 0) = 0)) → False)) → False) → (n0 = (n1 + (Nat.succ 0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 = (n1 + (Nat.succ 0))) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((n1 + (Nat.succ 0)) = n0)) → ((((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → ((Nat.succ 0) = 0)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((((∃ n2 : Nat, (((Nat.succ 0) + n2) = (n0 * n0))) → (((Nat.succ 0) + n1) = (n0 * n0))) ∧ ((∃ n2 : Nat, (((n0 * n0) + n2) = (Nat.succ 0))) → (n1 = 0))) → ((n0 * n0) = (n1 + (Nat.succ 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((((∃ n2 : Nat, (((Nat.succ 0) + n2) = (n0 * n0))) → (((Nat.succ 0) + n1) = (n0 * n0))) ∧ ((∃ n2 : Nat, (((n0 * n0) + n2) = (Nat.succ 0))) → (n1 = 0))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, ((n1 + n2) = n0)) → ((n1 + (Nat.succ 0)) = n0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = n1)) → ((Nat.succ 0) = 0))) → (n0 = (n1 + (Nat.succ 0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((n0 = (n1 + (Nat.succ 0))) → (((∃ n2 : Nat, ((n1 + n2) = n0)) → ((n1 + (Nat.succ 0)) = n0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = n1)) → ((Nat.succ 0) = 0))))))))) :=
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
