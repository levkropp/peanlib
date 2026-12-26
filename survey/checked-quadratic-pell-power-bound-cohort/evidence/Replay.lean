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
= 4 26
imp 204 9
all 205
imp 206 9
+ 32 1
= 31 208
imp 209 9
all 210
imp 211 9
imp 212 9
imp 207 213
imp 214 9
= 49 50
imp 216 9
all 217
imp 218 9
* 48 5
s 220
= 68 221
imp 222 9
all 223
imp 224 9
* 3 221
+ 226 24
= 13 227
imp 228 9
all 229
imp 230 9
imp 231 9
imp 225 232
imp 233 9
* 24 57
s 235
+ 236 3
s 48
* 238 5
s 239
= 237 240
imp 241 9
all 242
imp 243 9
* 3 240
+ 245 235
= 13 246
imp 247 9
all 248
imp 249 9
imp 250 9
imp 244 251
imp 252 9
imp 234 253
imp 219 254
all 255
all 256
s 13
* 258 24
s 259
= 42 260
imp 261 9
all 262
imp 263 9
* 3 260
+ 265 5
= 31 266
imp 267 9
all 268
imp 269 9
imp 270 9
imp 264 271
imp 272 9
imp 273 9
imp 257 274
imp 275 9
imp 276 9
imp 215 277
imp 278 9
imp 279 9
all 280
imp 281 9
imp 282 9
all 283
imp 284 9
imp 285 9
all 286
imp 287 9
all 288
all 289
v n8
= 49 291
imp 292 9
all 293
imp 294 9
* 24 43
s 296
+ 297 3
= 298 240
imp 299 9
all 300
imp 301 9
+ 245 296
= 13 303
imp 304 9
all 305
imp 306 9
imp 307 9
imp 302 308
imp 309 9
imp 234 310
imp 295 311
all 312
all 313
* 136 24
s 315
= 155 316
imp 317 9
all 318
imp 319 9
* 3 316
+ 321 75
= 31 322
imp 323 9
all 324
imp 325 9
imp 326 9
imp 320 327
imp 328 9
imp 329 9
imp 314 330
imp 331 9
imp 332 9
imp 215 333
imp 334 9
imp 335 9
all 336
imp 337 9
imp 338 9
all 339
imp 340 9
= 42 87
imp 342 9
all 343
imp 344 9
v n13
* 31 346
* 85 24
+ 347 348
s 349
+ 350 3
= 351 94
imp 352 9
all 353
imp 354 9
+ 99 349
= 57 356
imp 357 9
all 358
imp 359 9
imp 360 9
imp 355 361
imp 362 9
* 24 346
+ 31 364
s 365
+ 366 3
= 367 113
imp 368 9
all 369
imp 370 9
+ 118 365
= 75 372
imp 373 9
all 374
imp 375 9
imp 376 9
imp 371 377
imp 378 9
imp 379 9
imp 363 380
imp 381 9
imp 84 382
imp 66 383
imp 345 384
all 385
all 386
all 387
s 291
* 389 5
s 390
= 137 391
imp 392 9
all 393
imp 394 9
* 3 391
+ 396 50
= 13 397
imp 398 9
all 399
imp 400 9
imp 401 9
imp 395 402
imp 403 9
* 389 24
s 405
= 155 406
imp 407 9
all 408
imp 409 9
* 3 406
+ 411 75
= 31 412
imp 413 9
all 414
imp 415 9
imp 416 9
imp 410 417
imp 418 9
imp 419 9
imp 404 420
imp 421 9
imp 422 9
imp 388 423
imp 424 9
imp 425 9
imp 40 426
imp 427 9
imp 428 9
imp 22 429
imp 430 9
imp 431 9
all 432
imp 433 9
imp 434 9
all 435
imp 436 9
imp 437 9
all 438
imp 439 9
imp 440 9
all 441
imp 442 9
+ 5 3
= 444 31
imp 445 9
all 446
imp 447 9
imp 443 448
imp 341 449
all 450
all 451
all 452
all 453
all 454
all 455
imp 456 9
imp 290 457
imp 458 9
imp 459 9
imp 203 460
imp 461 9"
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
= 217 235
imp 1079 89
all 1080
imp 1081 89
+ 240 51
= 17 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1082 1088
imp 1089 89
= 169 0
imp 1091 89
all 1092
imp 1093 89
* 5 278
s 1095
+ 1096 1
s 168
* 1098 112
s 1099
= 1097 1100
imp 1101 89
all 1102
imp 1103 89
* 1 1100
+ 1105 1095
= 127 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1104 1111
imp 1112 89
imp 472 1113
imp 1094 1114
all 1115
all 1116
imp 1090 89
imp 1117 1118
imp 1119 89
imp 1120 89
imp 1090 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
all 1129
* 5 262
s 1131
+ 1132 1
= 1133 1100
imp 1134 89
all 1135
imp 1136 89
+ 1105 1131
= 127 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1137 1143
imp 1144 89
imp 472 1145
imp 811 1146
all 1147
all 1148
imp 807 89
imp 1149 1150
imp 1151 89
imp 1152 89
imp 1090 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
= 169 933
imp 1162 89
all 1163
imp 1164 89
imp 1165 1146
all 1166
all 1167
* 112 278
s 1169
+ 1170 1
s 702
* 1172 5
s 1173
= 1171 1174
imp 1175 89
all 1176
imp 1177 89
* 1 1174
+ 1179 1169
= 17 1180
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
imp 1178 1185
imp 1186 89
imp 1187 89
imp 1168 1188
imp 1189 89
imp 1190 89
imp 1090 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 1161 1199
all 1200
all 1201
all 1202
imp 1161 89
all 1204
imp 1205 89
all 1206
all 1207
* 5 255
s 1209
+ 1210 1
= 1211 1100
imp 1212 89
all 1213
imp 1214 89
+ 1105 1209
= 127 1216
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
imp 1215 1221
imp 1222 89
imp 472 1223
imp 1094 1224
all 1225
all 1226
= 250 235
imp 1228 89
all 1229
imp 1230 89
+ 240 112
= 17 1232
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
imp 1231 1237
imp 1238 89
imp 1239 89
imp 1227 1240
imp 1241 89
imp 1242 89
imp 1090 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
= 1 51
imp 1251 1252
all 1253
all 1254
* 17 891
* 884 5
+ 1256 1257
s 1258
+ 1259 1
= 1260 297
imp 1261 89
all 1262
imp 1263 89
+ 302 1258
= 262 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1264 1270
imp 1271 89
* 5 891
+ 17 1273
s 1274
+ 1275 1
= 1276 316
imp 1277 89
all 1278
imp 1279 89
+ 321 1274
= 278 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1280 1286
imp 1287 89
imp 1288 89
imp 1272 1289
imp 1290 89
imp 287 1291
imp 271 1292
imp 254 1293
all 1294
all 1295
all 1296
= 934 219
imp 1298 89
all 1299
imp 1300 89
+ 224 255
= 127 1302
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 1301 1307
imp 1308 89
= 951 235
imp 1310 89
all 1311
imp 1312 89
+ 240 278
= 17 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1313 1319
imp 1320 89
imp 1321 89
imp 1309 1322
imp 1323 89
imp 1324 89
imp 1297 1325
imp 1326 89
imp 1327 89
imp 248 1328
imp 1329 89
imp 1330 89
imp 232 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
= 5 51
imp 1346 192
imp 1347 89
imp 1345 1348
all 1349
all 1350
all 1351
all 1352
= 250 1174
imp 1354 89
all 1355
imp 1356 89
+ 1179 112
= 17 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 1357 1363
imp 1364 89
imp 1365 89
imp 1168 1366
imp 1367 89
imp 1368 89
imp 1090 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
= 169 262
imp 1378 89
all 1379
imp 1380 89
* 5 290
s 1382
+ 1383 1
= 1384 1100
imp 1385 89
all 1386
imp 1387 89
+ 1105 1382
= 127 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1388 1394
imp 1395 89
imp 472 1396
imp 1381 1397
all 1398
all 1399
* 704 5
s 1401
= 250 1402
imp 1403 89
all 1404
imp 1405 89
* 1 1402
+ 1407 112
= 17 1408
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 1406 1413
imp 1414 89
imp 1415 89
imp 1400 1416
imp 1417 89
imp 1418 89
imp 1090 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
* 1 112
= 5 1428
imp 1429 89
imp 1427 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1377 1435
all 1436
all 1437
all 1438
= 934 1007
imp 1440 89
all 1441
imp 1442 89
+ 1012 255
= 127 1444
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
imp 1443 1449
imp 1450 89
= 951 1026
imp 1452 89
all 1453
imp 1454 89
+ 1031 278
= 17 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1455 1461
imp 1462 89
imp 1463 89
imp 1451 1464
imp 1465 89
imp 1466 89
imp 999 1467
imp 1468 89
imp 1469 89
imp 248 1470
imp 1471 89
imp 1472 89
imp 232 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
= 250 889
imp 1488 89
all 1489
imp 1490 89
v n14
* 17 1492
v n13
* 1494 5
+ 1493 1495
s 1496
+ 1497 1
= 1498 297
imp 1499 89
all 1500
imp 1501 89
+ 302 1496
= 262 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 1502 1508
imp 1509 89
* 5 1492
+ 17 1511
s 1512
+ 1513 1
= 1514 316
imp 1515 89
all 1516
imp 1517 89
+ 321 1512
= 278 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 287 1529
imp 271 1530
imp 1491 1531
all 1532
all 1533
all 1534
s 288
* 1536 112
s 1537
= 934 1538
imp 1539 89
all 1540
imp 1541 89
* 1 1538
+ 1543 255
= 127 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1542 1549
imp 1550 89
* 1536 5
s 1552
= 951 1553
imp 1554 89
all 1555
imp 1556 89
* 1 1553
+ 1558 278
= 17 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1557 1564
imp 1565 89
imp 1566 89
imp 1551 1567
imp 1568 89
imp 1569 89
imp 1535 1570
imp 1571 89
imp 1572 89
imp 248 1573
imp 1574 89
imp 1575 89
imp 232 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
* 278 1
+ 1209 1591
= 112 1592
* 1 255
+ 5 1594
= 17 1595
imp 1596 89
imp 1593 1597
imp 1598 89
imp 1599 89
imp 1590 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1487 1608
all 1609
all 1610
all 1611
all 1612
all 1613
= 169 290
imp 1615 89
all 1616
imp 1617 89
* 5 884
s 1619
+ 1620 1
= 1621 1100
imp 1622 89
all 1623
imp 1624 89
+ 1105 1619
= 127 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1625 1631
imp 1632 89
imp 472 1633
imp 1618 1634
all 1635
all 1636
* 933 5
s 1638
= 951 1639
imp 1640 89
all 1641
imp 1642 89
* 1 1639
+ 1644 278
= 17 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1643 1650
imp 1651 89
imp 1652 89
imp 1637 1653
imp 1654 89
imp 1655 89
imp 1090 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
= 250 891
imp 1665 89
all 1666
imp 1667 89
* 17 1494
* 889 5
+ 1669 1670
s 1671
+ 1672 1
= 1673 297
imp 1674 89
all 1675
imp 1676 89
+ 302 1671
= 262 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 1677 1683
imp 1684 89
* 5 1494
+ 17 1686
s 1687
+ 1688 1
= 1689 316
imp 1690 89
all 1691
imp 1692 89
+ 321 1687
= 278 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 1693 1699
imp 1700 89
imp 1701 89
imp 1685 1702
imp 1703 89
imp 287 1704
imp 271 1705
imp 1668 1706
all 1707
all 1708
all 1709
s 290
* 1711 112
s 1712
= 934 1713
imp 1714 89
all 1715
imp 1716 89
* 1 1713
+ 1718 255
= 127 1719
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
imp 1717 1724
imp 1725 89
* 1711 5
s 1727
= 951 1728
imp 1729 89
all 1730
imp 1731 89
* 1 1728
+ 1733 278
= 17 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
imp 1732 1739
imp 1740 89
imp 1741 89
imp 1726 1742
imp 1743 89
imp 1744 89
imp 1710 1745
imp 1746 89
imp 1747 89
imp 248 1748
imp 1749 89
imp 1750 89
imp 232 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 117
imp 1664 1766
all 1767
all 1768
all 1769
all 1770
all 1771
all 1772
imp 1773 89
imp 1208 1774
imp 1775 89
hyp
mp 1078 1777 1777
mp 1208 1777 1777
mp 1773 1779 1777
intro 1780
mp 1776 1778 1781
intro 1782
intro 1783
= 169 1711
imp 1785 89
all 1786
imp 1787 89
imp 1788 1634
all 1789
all 1790
s 933
* 1792 5
s 1793
= 951 1794
imp 1795 89
all 1796
imp 1797 89
* 1 1794
+ 1799 278
= 17 1800
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
imp 1798 1805
imp 1806 89
imp 1807 89
imp 1791 1808
imp 1809 89
imp 1810 89
imp 1090 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
s 891
= 250 1820
imp 1821 89
all 1822
imp 1823 89
imp 1824 1706
all 1825
all 1826
all 1827
s 1711
* 1829 112
s 1830
= 934 1831
imp 1832 89
all 1833
imp 1834 89
* 1 1831
+ 1836 255
= 127 1837
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 1835 1842
imp 1843 89
* 1829 5
s 1845
= 951 1846
imp 1847 89
all 1848
imp 1849 89
* 1 1846
+ 1851 278
= 17 1852
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
imp 1850 1857
imp 1858 89
imp 1859 89
imp 1844 1860
imp 1861 89
imp 1862 89
imp 1828 1863
imp 1864 89
imp 1865 89
imp 248 1866
imp 1867 89
imp 1868 89
imp 232 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1883 117
imp 1819 1884
all 1885
all 1886
all 1887
imp 1770 1888
all 1889
s 311
+ 1891 1
= 1892 1100
imp 1893 89
all 1894
imp 1895 89
+ 1105 311
= 127 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 1896 1902
imp 1903 89
imp 472 1904
imp 1094 1905
all 1906
all 1907
imp 1908 1322
imp 1909 89
imp 1910 89
imp 1090 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 254 928
all 1920
all 1921
all 1922
imp 1923 1325
imp 1924 89
imp 1925 89
imp 248 1926
imp 1927 89
imp 1928 89
imp 232 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1943 117
imp 1919 1944
all 1945
all 1946
all 1947
ind 1770
= 112 1
imp 1950 764
spec 110 17 1777
spec 1951 5 1952
= 1 17
imp 254 1706
all 1955
all 1956
all 1957
+ 935 1
= 1959 219
imp 1960 89
all 1961
imp 1962 89
+ 224 262
= 127 1964
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1963 1969
imp 1970 89
imp 1971 1322
imp 1972 89
imp 1973 89
imp 1958 1974
imp 1975 89
imp 1976 89
imp 248 1977
imp 1978 89
imp 1979 89
imp 232 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
= 17 51
imp 1995 192
imp 1996 89
imp 1994 1997
imp 254 1531
all 1999
all 2000
all 2001
imp 2002 1325
imp 2003 89
imp 2004 89
imp 248 2005
imp 2006 89
imp 2007 89
imp 232 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 1348
all 2023
v n15
* 17 2025
+ 2026 1257
s 2027
+ 2028 1
= 2029 297
imp 2030 89
all 2031
imp 2032 89
+ 302 2027
= 262 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
imp 2033 2039
imp 2040 89
* 5 2025
+ 17 2042
s 2043
+ 2044 1
= 2045 316
imp 2046 89
all 2047
imp 2048 89
+ 321 2043
= 278 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 2049 2055
imp 2056 89
imp 2057 89
imp 2041 2058
imp 2059 89
imp 287 2060
imp 271 2061
imp 254 2062
all 2063
all 2064
all 2065
imp 2066 1325
imp 2067 89
imp 2068 89
imp 248 2069
imp 2070 89
imp 2071 89
imp 232 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 1348
all 2087
all 2088
spec 1352 127 1777
spec 2089 112 2090
spec 2024 5 2091
spec 1998 1 2092
mp 1943 2093 1777
mp 1346 1777 1777
intro 2095
intro 2096
mp 1347 2094 2097
intro 2098
dne 2099
refl 5
law 2101
subst 1954 5 51 2100 2102
imp 1094 1634
all 2104
all 2105
imp 2106 1240
imp 2107 89
imp 2108 89
imp 1090 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 1252
spec 1254 127 1777
spec 2118 17 2119
mp 1919 2120 1777
subst 1950 51 5 2103 2121
mp 37 1953 2122
intro 2123
intro 2124
gen 2125
gen 2126
gen 2127
mp 1948 1949 2128
= 169 288
imp 2130 89
all 2131
imp 2132 89
s 1273
+ 2134 1
= 2135 1100
imp 2136 89
all 2137
imp 2138 89
+ 1105 1273
= 127 2140
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
imp 2139 2145
imp 2146 89
imp 472 2147
imp 2133 2148
all 2149
all 2150
= 250 953
imp 2152 89
all 2153
imp 2154 89
+ 958 112
= 17 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2155 2161
imp 2162 89
imp 2163 89
imp 2151 2164
imp 2165 89
imp 2166 89
imp 1090 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
= 112 1594
imp 2176 89
imp 2175 2177
imp 2178 89
imp 2179 89
all 2180
= 169 1536
imp 2182 89
all 2183
imp 2184 89
imp 2185 2148
all 2186
all 2187
= 250 1026
imp 2189 89
all 2190
imp 2191 89
+ 1031 112
= 17 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2192 2198
imp 2199 89
imp 2200 89
imp 2188 2201
imp 2202 89
imp 2203 89
imp 1090 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
= 169 884
imp 2213 89
all 2214
imp 2215 89
s 908
+ 2217 1
= 2218 1100
imp 2219 89
all 2220
imp 2221 89
+ 1105 908
= 127 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2222 2228
imp 2229 89
imp 472 2230
imp 2216 2231
all 2232
all 2233
= 250 1728
imp 2235 89
all 2236
imp 2237 89
+ 1733 112
= 17 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2238 2244
imp 2245 89
imp 2246 89
imp 2234 2247
imp 2248 89
imp 2249 89
imp 1090 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
* 1 262
= 5 2259
imp 2260 89
imp 2258 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2212 2266
imp 1165 2231
all 2268
all 2269
imp 2270 1366
imp 2271 89
imp 2272 89
imp 1090 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
s 1686
+ 2282 1
= 2283 1100
imp 2284 89
all 2285
imp 2286 89
+ 1105 1686
= 127 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2287 2293
imp 2294 89
imp 472 2295
imp 1381 2296
all 2297
all 2298
imp 2299 1416
imp 2300 89
imp 2301 89
imp 1090 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
* 1 290
= 5 2311
imp 2312 89
imp 2310 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2281 2318
all 2319
spec 1438 278 1777
spec 2320 112 2321
spec 2267 17 2322
mp 1819 2323 1777
= 250 1492
imp 2325 89
all 2326
imp 2327 89
v n16
* 17 2329
* 2025 5
+ 2330 2331
s 2332
+ 2333 1
= 2334 297
imp 2335 89
all 2336
imp 2337 89
+ 302 2332
= 262 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2338 2344
imp 2345 89
* 5 2329
+ 17 2347
s 2348
+ 2349 1
= 2350 316
imp 2351 89
all 2352
imp 2353 89
+ 321 2348
= 278 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2354 2360
imp 2361 89
imp 2362 89
imp 2346 2363
imp 2364 89
imp 287 2365
imp 271 2366
imp 2328 2367
all 2368
all 2369
all 2370
* 1820 112
s 2372
= 934 2373
imp 2374 89
all 2375
imp 2376 89
* 1 2373
+ 2378 255
= 127 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2377 2384
imp 2385 89
* 1820 5
s 2387
= 951 2388
imp 2389 89
all 2390
imp 2391 89
* 1 2388
+ 2393 278
= 17 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2392 2399
imp 2400 89
imp 2401 89
imp 2386 2402
imp 2403 89
imp 2404 89
imp 2371 2405
imp 2406 89
imp 2407 89
imp 248 2408
imp 2409 89
imp 2410 89
imp 232 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
* 262 1
+ 1382 2426
= 127 2427
+ 5 2311
= 112 2429
imp 2430 89
imp 2428 2431
imp 2432 89
imp 2433 89
imp 2425 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
s 889
= 250 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 1531
all 2447
all 2448
all 2449
s 1536
* 2451 112
s 2452
= 1959 2453
imp 2454 89
all 2455
imp 2456 89
* 1 2453
+ 2458 262
= 127 2459
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 2457 2464
imp 2465 89
* 2451 5
s 2467
= 934 2468
imp 2469 89
all 2470
imp 2471 89
* 1 2468
+ 2473 255
= 17 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2472 2479
imp 2480 89
imp 2481 89
imp 2466 2482
imp 2483 89
imp 2484 89
imp 2450 2485
imp 2486 89
imp 2487 89
imp 248 2488
imp 2489 89
imp 2490 89
imp 232 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
s 1494
= 250 2506
imp 2507 89
all 2508
imp 2509 89
* 1492 5
+ 2026 2511
s 2512
+ 2513 1
= 2514 297
imp 2515 89
all 2516
imp 2517 89
+ 302 2512
= 262 2519
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
imp 2518 2524
imp 2525 89
imp 2526 2058
imp 2527 89
imp 287 2528
imp 271 2529
imp 2510 2530
all 2531
all 2532
all 2533
+ 1711 1
s 991
* 2536 112
s 2537
= 2535 2538
imp 2539 89
all 2540
imp 2541 89
* 1 2538
+ 2543 290
= 127 2544
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
imp 2542 2549
imp 2550 89
* 2536 5
s 2552
= 951 2553
imp 2554 89
all 2555
imp 2556 89
* 1 2553
+ 2558 278
= 17 2559
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
imp 2557 2564
imp 2565 89
imp 2566 89
imp 2551 2567
imp 2568 89
imp 2569 89
imp 2534 2570
imp 2571 89
imp 2572 89
imp 248 2573
imp 2574 89
imp 2575 89
imp 232 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
= 250 2025
imp 2591 89
all 2592
imp 2593 89
v n17
* 17 2595
* 2329 5
+ 2596 2597
s 2598
+ 2599 1
= 2600 297
imp 2601 89
all 2602
imp 2603 89
+ 302 2598
= 262 2605
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 2604 2610
imp 2611 89
* 5 2595
+ 17 2613
s 2614
+ 2615 1
= 2616 316
imp 2617 89
all 2618
imp 2619 89
+ 321 2614
= 278 2621
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
imp 2620 2626
imp 2627 89
imp 2628 89
imp 2612 2629
imp 2630 89
imp 287 2631
imp 271 2632
imp 2594 2633
all 2634
all 2635
all 2636
* 2442 112
s 2638
= 934 2639
imp 2640 89
all 2641
imp 2642 89
* 1 2639
+ 2644 255
= 127 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 2643 2650
imp 2651 89
* 2442 5
s 2653
= 951 2654
imp 2655 89
all 2656
imp 2657 89
* 1 2654
+ 2659 278
= 17 2660
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
imp 2658 2665
imp 2666 89
imp 2667 89
imp 2652 2668
imp 2669 89
imp 2670 89
imp 2637 2671
imp 2672 89
imp 2673 89
imp 248 2674
imp 2675 89
imp 2676 89
imp 232 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
* 290 1
+ 311 2692
= 278 2693
* 1 288
+ 5 2695
= 17 2696
imp 2697 89
imp 2694 2698
imp 2699 89
imp 2700 89
imp 2691 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2590 2709
s 1492
= 250 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 2367
all 2716
all 2717
all 2718
s 1820
* 2720 112
s 2721
= 934 2722
imp 2723 89
all 2724
imp 2725 89
* 1 2722
+ 2727 255
= 127 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2726 2733
imp 2734 89
* 2720 5
s 2736
= 951 2737
imp 2738 89
all 2739
imp 2740 89
* 1 2737
+ 2742 278
= 17 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 2741 2748
imp 2749 89
imp 2750 89
imp 2735 2751
imp 2752 89
imp 2753 89
imp 2719 2754
imp 2755 89
imp 2756 89
imp 248 2757
imp 2758 89
imp 2759 89
imp 232 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
= 250 2329
imp 2775 89
all 2776
imp 2777 89
v n18
* 17 2779
* 2595 5
+ 2780 2781
s 2782
+ 2783 1
= 2784 297
imp 2785 89
all 2786
imp 2787 89
+ 302 2782
= 262 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
imp 2788 2794
imp 2795 89
* 5 2779
+ 17 2797
s 2798
+ 2799 1
= 2800 316
imp 2801 89
all 2802
imp 2803 89
+ 321 2798
= 278 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2804 2810
imp 2811 89
imp 2812 89
imp 2796 2813
imp 2814 89
imp 287 2815
imp 271 2816
imp 2778 2817
all 2818
all 2819
all 2820
* 2506 112
s 2822
= 934 2823
imp 2824 89
all 2825
imp 2826 89
* 1 2823
+ 2828 255
= 127 2829
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
imp 2827 2834
imp 2835 89
* 2506 5
s 2837
= 951 2838
imp 2839 89
all 2840
imp 2841 89
* 1 2838
+ 2843 278
= 17 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 2842 2849
imp 2850 89
imp 2851 89
imp 2836 2852
imp 2853 89
imp 2854 89
imp 2821 2855
imp 2856 89
imp 2857 89
imp 248 2858
imp 2859 89
imp 2860 89
imp 232 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
* 288 1
+ 1619 2876
= 112 2877
* 1 884
+ 5 2879
= 17 2880
imp 2881 89
imp 2878 2882
imp 2883 89
imp 2884 89
imp 2875 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2774 2893
all 2894
imp 995 2633
all 2896
all 2897
all 2898
imp 2899 1467
imp 2900 89
imp 2901 89
imp 248 2902
imp 2903 89
imp 2904 89
imp 232 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
v n19
* 17 2920
* 2779 5
+ 2921 2922
s 2923
+ 2924 1
= 2925 297
imp 2926 89
all 2927
imp 2928 89
+ 302 2923
= 262 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2929 2935
imp 2936 89
* 5 2920
+ 17 2938
s 2939
+ 2940 1
= 2941 316
imp 2942 89
all 2943
imp 2944 89
+ 321 2939
= 278 2946
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 2945 2951
imp 2952 89
imp 2953 89
imp 2937 2954
imp 2955 89
imp 287 2956
imp 271 2957
imp 1491 2958
all 2959
all 2960
all 2961
imp 2962 1570
imp 2963 89
imp 2964 89
imp 248 2965
imp 2966 89
imp 2967 89
imp 232 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
* 884 1
+ 1273 2983
= 112 2984
* 1 891
+ 5 2986
= 17 2987
imp 2988 89
imp 2985 2989
imp 2990 89
imp 2991 89
imp 2982 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 2919 3000
all 3001
all 3002
+ 2780 892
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
imp 3018 2813
imp 3019 89
imp 287 3020
imp 271 3021
imp 995 3022
all 3023
all 3024
all 3025
imp 3026 1467
imp 3027 89
imp 3028 89
imp 248 3029
imp 3030 89
imp 3031 89
imp 232 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
v n20
* 17 3047
+ 3048 1495
s 3049
+ 3050 1
= 3051 297
imp 3052 89
all 3053
imp 3054 89
+ 302 3049
= 262 3056
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
imp 3055 3061
imp 3062 89
* 5 3047
+ 17 3064
s 3065
+ 3066 1
= 3067 316
imp 3068 89
all 3069
imp 3070 89
+ 321 3065
= 278 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 3071 3077
imp 3078 89
imp 3079 89
imp 3063 3080
imp 3081 89
imp 287 3082
imp 271 3083
imp 1491 3084
all 3085
all 3086
all 3087
imp 3088 1570
imp 3089 89
imp 3090 89
imp 248 3091
imp 3092 89
imp 3093 89
imp 232 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
+ 908 1591
= 112 3109
* 1 889
+ 5 3111
= 17 3112
imp 3113 89
imp 3110 3114
imp 3115 89
imp 3116 89
imp 3108 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3046 3125
all 3126
all 3127
all 3128
spec 1613 255 1777
spec 3129 278 3130
spec 3003 127 3131
spec 2895 17 3132
spec 2710 5 3133
mp 2505 3134 1777
+ 278 1
= 3136 127
imp 3137 89
all 3138
imp 3139 89
+ 255 1
= 3141 278
imp 3142 89
all 3143
imp 3144 89
= 8 255
imp 3146 89
all 3147
imp 3148 89
* 17 290
= 1 255
refl 278
law 3152
subst 3151 278 3150 1777 3153
* 127 884
+ 3155 1
= 3156 5
imp 3157 89
all 3158
imp 3159 89
= 1 278
refl 127
law 3162
subst 3161 127 2427 1777 3163
+ 289 1
= 3165 292
imp 3166 89
all 3167
imp 3168 89
* 112 288
+ 3170 1
= 3171 289
imp 3172 89
all 3173
imp 3174 89
* 112 884
= 3156 3176
imp 3177 89
all 3178
imp 3179 89
+ 3176 1
= 3181 5
imp 3182 89
all 3183
imp 3184 89
imp 3185 3160
imp 3180 3186
* 278 891
+ 3188 1
= 3189 17
imp 3190 89
all 3191
imp 3192 89
= 3189 5
imp 3194 89
all 3195
imp 3196 89
imp 108 3197
imp 3193 3198
all 3199
spec 125 3150 1777
spec 3200 1382 3201
spec 3187 2427 3202
+ 288 1
= 3204 288
imp 3205 89
all 3206
imp 3207 89
+ 884 1
= 3209 5
imp 3210 89
all 3211
imp 3212 89
= 3156 148
imp 3214 89
all 3215
imp 3216 89
imp 3213 3217
imp 132 3218
* 278 17
+ 3220 1
* 127 5
= 3221 3222
imp 3223 89
all 3224
imp 3225 89
imp 108 3226
imp 3140 3227
all 3228
= 3141 112
imp 3230 89
all 3231
imp 3232 89
* 255 17
+ 3234 1
= 3235 148
imp 3236 89
all 3237
imp 3238 89
imp 108 3239
imp 3233 3240
all 3241
all 3242
spec 157 17 1777
spec 3243 5 3244
spec 3229 290 3245
spec 3219 290 3246
= 169 891
imp 3248 89
all 3249
imp 3250 89
imp 3251 2296
all 3252
all 3253
imp 3254 1567
imp 3255 89
imp 3256 89
imp 1090 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
= 169 889
imp 3266 89
all 3267
imp 3268 89
s 1511
+ 3270 1
= 3271 1100
imp 3272 89
all 3273
imp 3274 89
+ 1105 1511
= 127 3276
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 3275 3281
imp 3282 89
imp 472 3283
imp 3269 3284
all 3285
all 3286
* 991 5
s 3288
= 934 3289
imp 3290 89
all 3291
imp 3292 89
* 1 3289
+ 3294 255
= 17 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
imp 3293 3300
imp 3301 89
imp 3302 89
imp 3287 3303
imp 3304 89
imp 3305 89
imp 1090 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
= 1959 2639
imp 3315 89
all 3316
imp 3317 89
+ 2644 262
= 127 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3318 3324
imp 3325 89
imp 3326 2668
imp 3327 89
imp 3328 89
imp 2637 3329
imp 3330 89
imp 3331 89
imp 248 3332
imp 3333 89
imp 3334 89
imp 232 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3349 132
imp 3314 3350
= 169 1494
imp 3352 89
all 3353
imp 3354 89
s 2042
+ 3356 1
= 3357 1100
imp 3358 89
all 3359
imp 3360 89
+ 1105 2042
= 127 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 3361 3367
imp 3368 89
imp 472 3369
imp 3355 3370
all 3371
all 3372
= 1959 2388
imp 3374 89
all 3375
imp 3376 89
+ 2393 262
= 17 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 3377 3383
imp 3384 89
imp 3385 89
imp 3373 3386
imp 3387 89
imp 3388 89
imp 1090 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
= 3136 17
imp 3398 89
all 3399
imp 3400 89
imp 2875 3401
imp 3397 3402
all 3403
= 169 1492
imp 3405 89
all 3406
imp 3407 89
s 2347
+ 3409 1
= 3410 1100
imp 3411 89
all 3412
imp 3413 89
+ 1105 2347
= 127 3415
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 3414 3420
imp 3421 89
imp 472 3422
imp 3408 3423
all 3424
all 3425
imp 3426 2668
imp 3427 89
imp 3428 89
imp 1090 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
= 250 2595
imp 3438 89
all 3439
imp 3440 89
imp 3441 2958
all 3442
all 3443
all 3444
* 2711 112
s 3446
= 934 3447
imp 3448 89
all 3449
imp 3450 89
* 1 3447
+ 3452 255
= 127 3453
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 3451 3458
imp 3459 89
* 2711 5
s 3461
= 951 3462
imp 3463 89
all 3464
imp 3465 89
* 1 3462
+ 3467 278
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
imp 3445 3479
imp 3480 89
imp 3481 89
imp 248 3482
imp 3483 89
imp 3484 89
imp 232 3485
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
imp 3499 117
imp 3437 3500
all 3501
all 3502
spec 3503 17 1777
spec 3404 5 3504
spec 3351 1 3505
mp 3265 3506 1777
mp 2425 3507 1777
mp 117 3247 3508
spec 92 290 1777
mp 3208 3509 3510
mp 3175 3203 3511
+ 289 0
+ 3513 1
= 3514 292
imp 3515 89
all 3516
imp 3517 89
= 3165 3513
imp 3519 89
all 3520
imp 3521 89
+ 3176 0
= 3181 3523
imp 3524 89
all 3525
imp 3526 89
+ 3523 1
= 3528 5
imp 3529 89
all 3530
imp 3531 89
imp 3532 3185
imp 3527 3533
* 127 891
+ 3535 1
= 3536 17
imp 3537 89
all 3538
imp 3539 89
= 3536 5
imp 3541 89
all 3542
imp 3543 89
imp 108 3544
imp 3540 3545
all 3546
+ 1382 0
spec 125 1382 1777
spec 3547 3548 3549
spec 3534 2427 3550
= 1382 3548
= 289 1
imp 3553 3185
spec 110 1382 1777
spec 3554 3548 3555
= 1 3513
add0 1382
law 3558
refl 3548
law 3560
subst 3557 3548 1382 3559 3561
mp 3552 3556 3562
mp 3522 3551 3563
+ 292 1
= 3565 292
imp 3566 89
all 3567
imp 3568 89
* 288 17
+ 3176 3570
= 3528 3571
imp 3572 89
all 3573
imp 3574 89
+ 3571 1
= 3576 5
imp 3577 89
all 3578
imp 3579 89
imp 3580 3532
imp 3575 3581
+ 3535 0
+ 3583 1
= 3584 17
imp 3585 89
all 3586
imp 3587 89
= 3584 5
imp 3589 89
all 3590
imp 3591 89
imp 108 3592
imp 3588 3593
all 3594
spec 125 3548 1777
spec 3595 2427 3596
spec 3582 2427 3597
= 2 291
imp 3599 89
all 3600
imp 3601 89
= 3165 289
imp 3603 89
all 3604
imp 3605 89
= 3181 3176
imp 3607 89
all 3608
imp 3609 89
+ 3176 5
= 3528 3611
imp 3612 89
all 3613
imp 3614 89
imp 97 3615
imp 3610 3616
= 3536 3535
imp 3618 89
all 3619
imp 3620 89
+ 3535 17
+ 3622 1
+ 3535 5
= 3623 3624
imp 3625 89
all 3626
imp 3627 89
imp 108 3628
imp 3621 3629
all 3630
* 278 889
+ 3632 1
= 3633 112
imp 3634 89
all 3635
imp 3636 89
+ 3632 17
+ 3638 1
= 3639 135
imp 3640 89
all 3641
imp 3642 89
imp 108 3643
imp 3637 3644
all 3645
all 3646
spec 144 1382 1777
spec 3647 1382 3648
spec 3631 0 3649
spec 3617 2426 3650
spec 92 1382 1777
mp 3606 3651 3652
spec 97 2426 1777
mp 3602 3653 3654
mp 3518 3598 3655
= 2427 2427
= 292 1
imp 3658 3580
spec 110 2427 1777
spec 3659 2427 3660
refl 2427
law 3662
mp 3657 3661 3663
mp 3569 3656 3664
mp 3518 3564 3665
mp 3169 3512 3666
subst 3160 2427 127 3164 3667
subst 3149 3150 278 3154 3668
intro 3669
mp 2430 1777 1777
intro 3671
intro 3672
mp 2432 1777 3673
intro 3674
dne 3675
mp 2430 3670 3676
intro 3677
mp 2428 1777 1777
intro 3679
intro 3680
mp 2432 1777 3681
intro 3682
dne 3683
mp 2428 3678 3684
intro 3685
mp 2433 1777 1777
intro 3687
intro 3688
mp 2435 1777 3689
intro 3690
dne 3691
mp 2433 3686 3692
intro 3693
mp 2425 1777 1777
intro 3695
intro 3696
mp 2435 1777 3697
intro 3698
dne 3699
mp 2425 3694 3700
intro 3701
mp 2436 3702 1777
mp 3145 1777 3703
intro 3704
gen 3705
mp 2438 1777 3706
intro 3707
dne 3708
mp 3140 1777 3709
intro 3710
gen 3711
mp 2441 3135 3712
intro 3713
dne 3714
intro 3715
mp 2176 1777 1777
intro 3717
intro 3718
mp 2178 1777 3719
intro 3720
dne 3721
mp 2176 3716 3722
intro 3723
mp 2175 1777 1777
intro 3725
intro 3726
mp 2178 1777 3727
intro 3728
dne 3729
mp 2175 3724 3730
intro 3731
mp 2179 3732 1777
mp 132 1777 3733
intro 3734
gen 3735
mp 2181 2324 3736
intro 3737
dne 3738
intro 3739
intro 3740
gen 3741
gen 3742
gen 3743
intro 3744
gen 3745
mp 1890 2129 3746
gen 3747
gen 3748
mp 1773 1784 3749
intro 3750
= 250 1494
imp 3752 89
all 3753
imp 3754 89
imp 3755 2530
all 3756
all 3757
all 3758
* 991 112
s 3760
= 934 3761
imp 3762 89
all 3763
imp 3764 89
* 1 3761
+ 3766 255
= 127 3767
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 3765 3772
imp 3773 89
= 951 3289
imp 3775 89
all 3776
imp 3777 89
+ 3294 278
= 17 3779
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
imp 3778 3784
imp 3785 89
imp 3786 89
imp 3774 3787
imp 3788 89
imp 3789 89
imp 3759 3790
imp 3791 89
imp 3792 89
imp 248 3793
imp 3794 89
imp 3795 89
imp 232 3796
imp 3797 89
imp 3798 89
all 3799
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
* 255 1
+ 1131 3811
= 127 3812
+ 5 2259
= 112 3814
imp 3815 89
imp 3813 3816
imp 3817 89
imp 3818 89
imp 3810 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
= 278 2427
= 127 2429
imp 3829 89
imp 3828 3830
imp 3831 89
imp 3832 89
imp 2425 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
= 255 2693
= 278 2696
imp 3843 89
imp 3842 3844
imp 3845 89
imp 3846 89
imp 2691 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
= 262 2877
= 255 2880
imp 3857 89
imp 3856 3858
imp 3859 89
imp 3860 89
imp 2875 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
* 1711 127
s 3870
= 7 3871
imp 3872 89
all 3873
imp 3874 89
* 1 3871
+ 3876 5
= 278 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 3875 3882
imp 3883 89
imp 3884 89
all 3885
= 7 527
imp 3887 89
all 3888
imp 3889 89
* 1 527
+ 3891 5
= 255 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 3890 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
= 262 465
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
imp 454 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
all 3912
spec 482 112 1777
spec 3913 17 3914
spec 3902 255 3915
= 290 2984
= 262 2987
imp 3918 89
imp 3917 3919
imp 3920 89
imp 3921 89
imp 3499 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
= 7 1538
imp 3931 89
all 3932
imp 3933 89
+ 1543 5
= 127 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 3934 3940
imp 3941 89
imp 3942 89
all 3943
imp 873 89
all 3945
imp 3946 89
= 255 465
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 454 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
all 3957
spec 482 17 1777
spec 3958 5 3959
spec 3947 262 3960
= 250 2779
imp 3962 89
all 3963
imp 3964 89
* 2920 5
+ 3048 3966
s 3967
+ 3968 1
= 3969 297
imp 3970 89
all 3971
imp 3972 89
+ 302 3967
= 262 3974
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
imp 3973 3979
imp 3980 89
imp 3981 3080
imp 3982 89
imp 287 3983
imp 271 3984
imp 3965 3985
all 3986
all 3987
all 3988
s 2025
* 3990 112
s 3991
= 934 3992
imp 3993 89
all 3994
imp 3995 89
* 1 3992
+ 3997 255
= 127 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 3996 4003
imp 4004 89
* 3990 5
s 4006
= 951 4007
imp 4008 89
all 4009
imp 4010 89
* 1 4007
+ 4012 278
= 17 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4011 4018
imp 4019 89
imp 4020 89
imp 4005 4021
imp 4022 89
imp 4023 89
imp 3989 4024
imp 4025 89
imp 4026 89
imp 248 4027
imp 4028 89
imp 4029 89
imp 232 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
* 891 1
+ 908 4045
= 288 4046
= 290 3112
imp 4048 89
imp 4047 4049
imp 4050 89
imp 4051 89
imp 4044 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
= 1959 3447
imp 4061 89
all 4062
imp 4063 89
+ 3452 262
= 127 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 4064 4070
imp 4071 89
imp 4072 3476
imp 4073 89
imp 4074 89
imp 3445 4075
imp 4076 89
imp 4077 89
imp 248 4078
imp 4079 89
imp 4080 89
imp 232 4081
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
imp 4092 89
all 4093
imp 4094 89
+ 1256 2983
= 290 4096
+ 17 2986
= 262 4098
imp 4099 89
imp 4097 4100
imp 4101 89
imp 4102 89
imp 4095 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
spec 4058 5 1777
spec 4106 1 1777
= 288 225
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 223 4115
imp 4116 89
= 889 264
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 261 4122
imp 4123 89
= 889 2605
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
imp 2604 4129
imp 4130 89
imp 4131 2629
imp 4132 89
imp 287 4133
imp 4124 4134
imp 2594 4135
all 4136
all 4137
all 4138
= 951 2639
imp 4140 89
all 4141
imp 4142 89
+ 2644 278
= 288 4144
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
imp 4143 4149
imp 4150 89
= 703 2654
imp 4152 89
all 4153
imp 4154 89
+ 2659 127
= 17 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 4155 4161
imp 4162 89
imp 4163 89
imp 4151 4164
imp 4165 89
imp 4166 89
imp 4139 4167
imp 4168 89
imp 4169 89
imp 248 4170
imp 4171 89
imp 4172 89
imp 4117 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
spec 2873 278 1777
* 51 262
s 4186
= 217 4187
imp 4188 89
all 4189
imp 4190 89
* 1 4187
+ 4192 51
= 290 4193
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 4191 4198
imp 4199 89
* 249 884
s 4201
= 169 4202
imp 4203 89
all 4204
imp 4205 89
* 1 4202
+ 4207 17
= 891 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 4206 4213
imp 4214 89
* 295 884
s 4216
= 2334 4217
imp 4218 89
all 4219
imp 4220 89
* 1 4217
+ 4222 2332
= 891 4223
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
imp 4221 4228
imp 4229 89
imp 4230 2363
imp 4231 89
imp 287 4232
imp 4215 4233
imp 2328 4234
all 4235
all 4236
all 4237
* 1820 262
s 4239
= 703 4240
imp 4241 89
all 4242
imp 4243 89
* 1 4240
+ 4245 127
= 290 4246
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 4244 4251
imp 4252 89
= 250 2388
imp 4254 89
all 4255
imp 4256 89
+ 2393 112
= 17 4258
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
imp 4257 4263
imp 4264 89
imp 4265 89
imp 4253 4266
imp 4267 89
imp 4268 89
imp 4238 4269
imp 4270 89
imp 4271 89
imp 248 4272
imp 4273 89
imp 4274 89
imp 4200 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
spec 4182 127 1777
* 51 255
s 4285
= 217 4286
imp 4287 89
all 4288
imp 4289 89
* 1 4286
+ 4291 51
= 262 4292
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 4290 4297
imp 4298 89
= 278 241
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
imp 239 4304
imp 4305 89
* 249 288
s 4307
= 169 4308
imp 4309 89
all 4310
imp 4311 89
* 1 4308
+ 4313 17
= 884 4314
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
imp 4312 4319
imp 4320 89
= 290 280
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 277 4326
imp 4327 89
* 295 288
s 4329
= 2514 4330
imp 4331 89
all 4332
imp 4333 89
* 1 4330
+ 4335 2512
= 884 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
imp 4334 4341
imp 4342 89
= 290 2050
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 2049 4348
imp 4349 89
imp 4350 89
imp 4343 4351
imp 4352 89
imp 4328 4353
imp 4321 4354
imp 3755 4355
all 4356
all 4357
all 4358
* 991 255
s 4360
= 250 4361
imp 4362 89
all 4363
imp 4364 89
* 1 4361
+ 4366 112
= 262 4367
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
imp 4365 4372
imp 4373 89
= 169 3289
imp 4375 89
all 4376
imp 4377 89
+ 3294 17
= 278 4379
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 4378 4384
imp 4385 89
imp 4386 89
imp 4374 4387
imp 4388 89
imp 4389 89
imp 4359 4390
imp 4391 89
imp 4392 89
imp 4306 4393
imp 4394 89
imp 4395 89
imp 4299 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
spec 4281 112 1777
* 51 278
s 4403
= 217 4404
imp 4405 89
all 4406
imp 4407 89
* 1 4404
+ 4409 51
= 255 4410
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 4408 4415
imp 4416 89
= 233 219
imp 4418 89
all 4419
imp 4420 89
+ 224 0
= 127 4422
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
imp 4421 4427
imp 4428 89
* 249 290
s 4430
= 169 4431
imp 4432 89
all 4433
imp 4434 89
* 1 4431
+ 4436 17
= 288 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4435 4442
imp 4443 89
= 7 257
imp 4445 89
all 4446
imp 4447 89
+ 263 5
= 262 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4448 4454
imp 4455 89
* 295 290
s 4457
= 1498 4458
imp 4459 89
all 4460
imp 4461 89
* 1 4458
+ 4463 1496
= 288 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 4462 4469
imp 4470 89
= 1514 297
imp 4472 89
all 4473
imp 4474 89
+ 302 1512
= 262 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 4475 4481
imp 4482 89
imp 4483 89
imp 4471 4484
imp 4485 89
imp 4456 4486
imp 4444 4487
imp 1491 4488
all 4489
all 4490
all 4491
* 1536 278
s 4493
= 169 4494
imp 4495 89
all 4496
imp 4497 89
* 1 4494
+ 4499 17
= 255 4500
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
imp 4498 4505
imp 4506 89
imp 4507 3943
imp 4508 89
imp 4509 89
imp 4492 4510
imp 4511 89
imp 4512 89
imp 4429 4513
imp 4514 89
imp 4515 89
imp 4417 4516
imp 4517 89
spec 4399 17 1777
mp 4417 1777 1777
mp 4429 1777 1777
= 703 2506
imp 4522 89
all 4523
imp 4524 89
* 702 288
s 4526
= 250 4527
imp 4528 89
all 4529
imp 4530 89
* 1 4527
+ 4532 112
= 884 4533
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
imp 4531 4538
imp 4539 89
* 702 262
s 4541
= 7 4542
imp 4543 89
all 4544
imp 4545 89
* 1 4542
+ 4547 5
= 290 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4546 4553
imp 4554 89
* 112 2025
+ 4556 2511
s 4557
+ 4558 1
* 1172 288
s 4560
= 4559 4561
imp 4562 89
all 4563
imp 4564 89
* 1 4561
+ 4566 4557
= 884 4567
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
imp 4565 4572
imp 4573 89
+ 112 2042
s 4575
+ 4576 1
* 1172 262
s 4578
= 4577 4579
imp 4580 89
all 4581
imp 4582 89
* 1 4579
+ 4584 4575
= 290 4585
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 4583 4590
imp 4591 89
imp 4592 89
imp 4574 4593
imp 4594 89
imp 4555 4595
imp 4540 4596
imp 4525 4597
= 951 2711
imp 4599 89
all 4600
imp 4601 89
* 704 884
s 4603
= 169 4604
imp 4605 89
all 4606
imp 4607 89
* 1 4604
+ 4609 17
= 891 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4608 4615
imp 4616 89
* 704 290
s 4618
= 7 4619
imp 4620 89
all 4621
imp 4622 89
* 1 4619
+ 4624 5
= 288 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4623 4630
imp 4631 89
s 704
* 4633 884
s 4634
= 2334 4635
imp 4636 89
all 4637
imp 4638 89
* 1 4635
+ 4640 2332
= 891 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4639 4646
imp 4647 89
* 4633 290
s 4649
= 2350 4650
imp 4651 89
all 4652
imp 4653 89
* 1 4650
+ 4655 2348
= 288 4656
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
imp 4654 4661
imp 4662 89
imp 4663 89
imp 4648 4664
imp 4665 89
imp 4632 4666
imp 4617 4667
imp 4602 4668
all 4669
= 250 3990
imp 4671 89
all 4672
imp 4673 89
* 249 891
s 4675
= 169 4676
imp 4677 89
all 4678
imp 4679 89
* 1 4676
+ 4681 17
= 889 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4680 4687
imp 4688 89
= 7 4308
imp 4690 89
all 4691
imp 4692 89
+ 4313 5
= 884 4694
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 4693 4699
imp 4700 89
* 295 891
s 4702
= 2600 4703
imp 4704 89
all 4705
imp 4706 89
* 1 4703
+ 4708 2598
= 889 4709
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 4707 4714
imp 4715 89
= 2616 4330
imp 4717 89
all 4718
imp 4719 89
+ 4335 2614
= 884 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 4720 4726
imp 4727 89
imp 4728 89
imp 4716 4729
imp 4730 89
imp 4701 4731
imp 4689 4732
imp 4674 4733
all 4734
all 4735
spec 4736 17 1777
spec 4670 5 4737
spec 4598 1 4738
+ 889 1
= 4740 2442
imp 4741 89
all 4742
imp 4743 89
= 703 1494
imp 4745 89
all 4746
imp 4747 89
+ 1494 1
= 4749 5
imp 4750 89
all 4751
imp 4752 89
= 703 5
imp 4754 89
all 4755
imp 4756 89
imp 4753 4757
imp 4748 4758
= 951 17
imp 4760 89
all 4761
imp 4762 89
= 951 5
imp 4764 89
all 4765
imp 4766 89
imp 108 4767
imp 4763 4768
all 4769
spec 125 168 1777
spec 4770 891 4771
spec 4759 1820 4772
mp 1491 4773 1777
spec 102 891 1777
mp 4744 4774 4775
mp 2446 4739 4776
mp 4444 4777 1777
mp 4456 4778 1777
intro 4779
intro 4780
intro 4781
gen 4782
gen 4783
gen 4784
mp 4492 1777 4785
mp 4507 1777 1777
mp 3942 4787 1777
intro 4788
mp 4509 4786 4789
intro 4790
mp 4512 4521 4791
intro 4792
mp 4515 4520 4793
intro 4794
mp 4518 4519 4795
intro 4796
mp 4401 4402 4797
intro 4798
mp 4283 4284 4799
intro 4800
mp 4184 4185 4801
intro 4802
mp 2875 1777 4803
* 2451 278
s 4805
= 1260 4806
imp 4807 89
all 4808
imp 4809 89
* 1 4806
+ 4811 1258
= 255 4812
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
imp 4810 4817
imp 4818 89
= 2535 4806
imp 4820 89
all 4821
imp 4822 89
+ 4811 290
= 255 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4823 4829
imp 4830 89
+ 1536 1
* 2536 255
s 4833
= 4832 4834
imp 4835 89
all 4836
imp 4837 89
* 1 4834
+ 4839 288
= 262 4840
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
imp 4838 4845
imp 4846 89
= 7 4834
imp 4848 89
all 4849
imp 4850 89
+ 4839 5
= 262 4852
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 4851 4857
imp 4858 89
= 290 1
imp 4859 4860
imp 4847 4861
* 2720 262
s 4863
= 169 4864
imp 4865 89
all 4866
imp 4867 89
* 1 4864
+ 4869 17
= 290 4870
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 4868 4875
imp 4876 89
= 7 4864
imp 4878 89
all 4879
imp 4880 89
+ 4869 5
= 290 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4881 4887
imp 4888 89
imp 4889 104
imp 4877 4890
all 4891
= 7 4431
imp 4893 89
all 4894
imp 4895 89
+ 4436 5
= 288 4897
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4896 4902
imp 4903 89
imp 4904 104
imp 4444 4905
all 4906
all 4907
= 884 605
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
imp 604 4913
imp 4914 89
= 884 280
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
imp 277 4920
imp 4921 89
imp 4922 104
imp 4915 4923
all 4924
all 4925
all 4926
spec 759 278 1777
spec 4927 127 4928
spec 4908 1711 4929
spec 4892 262 4930
spec 4862 2877 4931
mp 4831 4932 1777
= 1276 2453
imp 4934 89
all 4935
imp 4936 89
+ 2458 1274
= 127 4938
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 4937 4943
imp 4944 89
imp 4945 89
imp 4819 4946
= 4832 1536
imp 4948 89
all 4949
imp 4950 89
+ 991 1
= 4952 991
imp 4953 89
all 4954
imp 4955 89
* 991 127
s 4957
= 7 4958
imp 4959 89
all 4960
imp 4961 89
* 1 4958
+ 4963 5
= 278 4964
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 4962 4969
imp 4970 89
* 112 889
+ 4972 892
s 4973
+ 4974 1
= 4975 4834
imp 4976 89
all 4977
imp 4978 89
+ 4839 4973
= 262 4980
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 4979 4985
imp 4986 89
+ 112 908
s 4988
+ 4989 1
* 2536 127
s 4991
= 4990 4992
imp 4993 89
all 4994
imp 4995 89
* 1 4992
+ 4997 4988
= 278 4998
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 4996 5003
imp 5004 89
imp 5005 89
imp 4987 5006
imp 5007 89
imp 4971 5008
imp 4374 5009
imp 4956 5010
+ 1820 1
= 5012 1820
imp 5013 89
all 5014
imp 5015 89
= 169 4240
imp 5017 89
all 5018
imp 5019 89
+ 4245 17
= 290 5021
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 5020 5026
imp 5027 89
* 1820 278
s 5029
= 7 5030
imp 5031 89
all 5032
imp 5033 89
* 1 5030
+ 5035 5
= 255 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 5034 5041
imp 5042 89
= 1673 4864
imp 5044 89
all 5045
imp 5046 89
+ 4869 1671
= 290 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5047 5053
imp 5054 89
* 2720 278
s 5056
= 1689 5057
imp 5058 89
all 5059
imp 5060 89
* 1 5057
+ 5062 1687
= 255 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 5061 5068
imp 5069 89
imp 5070 89
imp 5055 5071
imp 5072 89
imp 5043 5073
imp 5028 5074
imp 5016 5075
all 5076
imp 2446 4488
all 5078
all 5079
spec 5080 290 1777
spec 5077 5 5081
spec 5011 1 5082
spec 92 1711 1777
mp 4951 5083 5084
mp 4507 5085 1777
mp 3942 5086 1777
mp 4819 1777 1777
intro 5088
intro 5089
mp 4947 5087 5090
intro 5091
dne 5092
mp 4819 4933 5093
mp 3856 1777 5094
= 2535 4992
imp 5096 89
all 5097
imp 5098 89
+ 4997 290
= 278 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 5099 5105
imp 5106 89
= 7 4992
imp 5108 89
all 5109
imp 5110 89
+ 4997 5
= 278 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5111 5117
imp 5118 89
= 262 1
imp 5119 5120
imp 5107 5121
= 169 5057
imp 5123 89
all 5124
imp 5125 89
+ 5062 17
= 255 5127
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 5126 5132
imp 5133 89
= 7 5057
imp 5135 89
all 5136
imp 5137 89
+ 5062 5
= 255 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 5138 5144
imp 5145 89
imp 5146 104
imp 5134 5147
all 5148
imp 4456 104
imp 271 5150
all 5151
all 5152
= 290 605
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
imp 604 5158
imp 5159 89
imp 4328 104
imp 5160 5161
all 5162
all 5163
all 5164
spec 759 112 1777
spec 5165 17 5166
spec 5153 1711 5167
spec 5149 255 5168
spec 5122 2880 5169
mp 2466 5170 1777
mp 4945 1777 1777
intro 5172
intro 5173
mp 4947 5087 5174
intro 5175
dne 5176
mp 4945 5171 5177
mp 3857 5095 5178
intro 5179
mp 3860 4804 5180
intro 5181
mp 3863 4110 5182
intro 5183
mp 4108 4109 5184
intro 5185
mp 4060 1777 5186
intro 5187
gen 5188
mp 3944 3961 5189
intro 5190
dne 5191
mp 3930 1777 5192
intro 5193
gen 5194
mp 3886 3916 5195
intro 5196
dne 5197
intro 5198
mp 1463 1777 1777
intro 5200
intro 5201
mp 1465 1777 5202
intro 5203
dne 5204
mp 1463 5199 5205
intro 5206
mp 1451 1777 1777
intro 5208
intro 5209
mp 1465 1777 5210
intro 5211
dne 5212
mp 1451 5207 5213
intro 5214
mp 1466 1777 1777
intro 5216
intro 5217
mp 1468 1777 5218
intro 5219
dne 5220
mp 1466 5215 5221
intro 5222
mp 999 1777 1777
intro 5224
intro 5225
mp 1468 1777 5226
intro 5227
dne 5228
mp 999 5223 5229
intro 5230
mp 1469 1777 1777
intro 5232
intro 5233
mp 1471 1777 5234
intro 5235
dne 5236
mp 1469 5231 5237
intro 5238
mp 248 1777 1777
intro 5240
intro 5241
mp 1471 1777 5242
intro 5243
dne 5244
mp 248 5239 5245
intro 5246
mp 1472 1777 1777
intro 5248
intro 5249
mp 1474 1777 5250
intro 5251
dne 5252
mp 1472 5247 5253
intro 5254
mp 232 1777 1777
intro 5256
intro 5257
mp 1474 1777 5258
intro 5259
dne 5260
mp 232 5255 5261
intro 5262
mp 1475 5263 1777
mp 3869 1777 5264
intro 5265
gen 5266
mp 1477 1777 5267
intro 5268
dne 5269
mp 3855 1777 5270
intro 5271
gen 5272
mp 1480 1777 5273
intro 5274
dne 5275
mp 3841 1777 5276
intro 5277
gen 5278
mp 1483 1777 5279
intro 5280
dne 5281
mp 3827 1777 5282
intro 5283
gen 5284
mp 1486 1777 5285
intro 5286
dne 5287
intro 5288
gen 5289
gen 5290
gen 5291
gen 5292
gen 5293
mp 1614 3751 5294
intro 5295
imp 1618 1905
all 5297
all 5298
= 250 1639
imp 5300 89
all 5301
imp 5302 89
+ 1644 112
= 17 5304
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 5303 5309
imp 5310 89
imp 5311 89
imp 5299 5312
imp 5313 89
imp 5314 89
imp 1090 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
* 1 127
= 17 5324
imp 5325 89
imp 5323 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 2133 1634
all 5332
all 5333
imp 5334 2164
imp 5335 89
imp 5336 89
imp 1090 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
* 1 278
= 112 5346
imp 5347 89
imp 5345 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
* 704 17
s 5354
= 7 5355
imp 5356 89
all 5357
imp 5358 89
* 1 5355
+ 5360 5
= 112 5361
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
imp 5359 5366
imp 5367 89
imp 5368 89
all 5369
= 278 465
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 454 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
all 5380
spec 482 5 1777
spec 5381 1 5382
spec 480 112 5383
imp 2216 2148
all 5385
all 5386
imp 5387 2247
imp 5388 89
imp 5389 89
imp 1090 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
= 127 1594
imp 5399 89
imp 5398 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
spec 5403 1 1777
= 127 1083
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 1082 5411
imp 5412 89
= 255 1897
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 1896 5418
imp 5419 89
imp 3954 5420
imp 1618 5421
all 5422
all 5423
= 169 1639
imp 5425 89
all 5426
imp 5427 89
+ 1644 17
= 127 5429
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5428 5434
imp 5435 89
imp 5436 89
imp 5424 5437
imp 5438 89
imp 5439 89
imp 5413 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
spec 5343 17 1777
* 51 17
s 5447
= 217 5448
imp 5449 89
all 5450
imp 5451 89
* 1 5448
+ 5453 51
= 112 5454
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
imp 5452 5459
imp 5460 89
* 1098 127
s 5462
= 1384 5463
imp 5464 89
all 5465
imp 5466 89
* 1 5463
+ 5468 1382
= 278 5469
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 5467 5474
imp 5475 89
imp 873 5476
imp 1381 5477
all 5478
all 5479
imp 5480 5369
imp 5481 89
imp 5482 89
imp 5461 5483
imp 5484 89
spec 5443 5 1777
mp 5461 1777 1777
= 169 935
imp 5488 89
all 5489
imp 5490 89
= 250 1711
imp 5492 89
all 5493
imp 5494 89
= 7 530
imp 5496 89
all 5497
imp 5498 89
* 1 530
+ 5500 5
= 255 5501
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 5499 5506
imp 5507 89
* 295 278
s 5509
= 1892 5510
imp 5511 89
all 5512
imp 5513 89
* 1 5510
+ 5515 311
= 255 5516
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 5514 5521
imp 5522 89
imp 5508 5523
imp 5495 5524
* 1098 255
s 5526
= 1621 5527
imp 5528 89
all 5529
imp 5530 89
* 1 5527
+ 5532 1619
= 262 5533
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
imp 5531 5538
imp 5539 89
imp 669 5540
imp 2185 5541
all 5542
spec 5543 5 1777
spec 5525 1 5544
+ 262 1
= 5546 935
imp 5547 89
all 5548
imp 5549 89
= 250 290
imp 5551 89
all 5552
imp 5553 89
+ 290 1
= 5555 5
imp 5556 89
all 5557
imp 5558 89
= 250 5
imp 5560 89
all 5561
imp 5562 89
imp 5559 5563
imp 5554 5564
= 703 17
imp 5566 89
all 5567
imp 5568 89
imp 108 4757
imp 5569 5570
all 5571
spec 125 6 1777
spec 5572 255 5573
spec 5565 933 5574
mp 1381 5575 1777
spec 102 255 1777
mp 5550 5576 5577
mp 5491 5545 5578
mp 873 5579 1777
intro 5580
intro 5581
gen 5582
gen 5583
mp 5480 1777 5584
mp 5368 5585 1777
intro 5586
mp 5482 5487 5587
intro 5588
mp 5485 5486 5589
intro 5590
mp 5445 5446 5591
intro 5592
mp 5345 1777 5593
* 4633 17
s 5595
= 1211 5596
imp 5597 89
all 5598
imp 5599 89
* 1 5596
+ 5601 1209
= 112 5602
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 5600 5607
imp 5608 89
= 703 5596
imp 5610 89
all 5611
imp 5612 89
+ 5601 127
= 112 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5613 5619
imp 5620 89
* 1792 112
s 5622
= 951 5623
imp 5624 89
all 5625
imp 5626 89
* 1 5623
+ 5628 278
= 127 5629
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 5627 5634
imp 5635 89
= 7 5623
imp 5637 89
all 5638
imp 5639 89
+ 5628 5
= 127 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5640 5646
imp 5647 89
= 127 1
imp 5648 5649
imp 5636 5650
* 1005 127
s 5652
= 169 5653
imp 5654 89
all 5655
imp 5656 89
* 1 5653
+ 5658 17
= 278 5659
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
imp 5657 5664
imp 5665 89
= 7 5653
imp 5667 89
all 5668
imp 5669 89
+ 5658 5
= 278 5671
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 5670 5676
imp 5677 89
imp 5678 104
imp 5666 5679
all 5680
= 169 530
imp 5682 89
all 5683
imp 5684 89
+ 5500 17
= 255 5686
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 5685 5691
imp 5692 89
imp 5508 104
imp 5693 5694
all 5695
all 5696
= 262 605
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 604 5702
imp 5703 89
= 262 280
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 277 5709
imp 5710 89
imp 5711 104
imp 5704 5712
all 5713
all 5714
all 5715
spec 759 17 1777
spec 5716 5 5717
spec 5697 702 5718
spec 5681 112 5719
spec 5651 5346 5720
mp 5621 5721 1777
= 951 704
imp 5723 89
all 5724
imp 5725 89
= 934 933
imp 5727 89
all 5728
imp 5729 89
* 933 112
s 5731
= 7 5732
imp 5733 89
all 5734
imp 5735 89
* 1 5732
+ 5737 5
= 127 5738
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
imp 5736 5743
imp 5744 89
= 1133 5623
imp 5746 89
all 5747
imp 5748 89
+ 5628 1131
= 127 5750
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
imp 5749 5755
imp 5756 89
imp 5745 5757
imp 5730 5758
imp 5491 5477
all 5760
spec 5761 127 1777
spec 5759 1 5762
spec 92 702 1777
mp 5726 5763 5764
mp 5368 5765 1777
mp 5609 5722 5766
mp 5347 5594 5767
intro 5768
mp 5350 5406 5769
intro 5770
mp 5405 1777 5771
intro 5772
gen 5773
mp 5370 5384 5774
intro 5775
dne 5776
intro 5777
mp 1365 1777 1777
intro 5779
intro 5780
mp 1367 1777 5781
intro 5782
dne 5783
mp 1365 5778 5784
intro 5785
mp 1168 1777 1777
intro 5787
intro 5788
mp 1367 1777 5789
intro 5790
dne 5791
mp 1168 5786 5792
intro 5793
mp 1368 1777 1777
intro 5795
intro 5796
mp 1370 1777 5797
intro 5798
dne 5799
mp 1368 5794 5800
intro 5801
mp 1090 1777 1777
intro 5803
intro 5804
mp 1370 1777 5805
intro 5806
dne 5807
mp 1090 5802 5808
intro 5809
mp 1371 5810 1777
mp 5353 1777 5811
intro 5812
gen 5813
mp 1373 1777 5814
intro 5815
dne 5816
mp 5331 1777 5817
intro 5818
gen 5819
mp 1376 1777 5820
intro 5821
dne 5822
intro 5823
gen 5824
gen 5825
gen 5826
mp 1439 5296 5827
intro 5828
= 5 0
imp 5830 89
imp 1995 5831
imp 5832 89
= 112 51
= 17 0
imp 5835 89
imp 5834 5836
imp 5837 89
= 127 51
= 112 0
imp 5840 89
imp 5839 5841
imp 5842 89
= 278 51
= 127 0
imp 5845 89
imp 5844 5846
imp 5847 89
* 51 127
s 5849
= 1959 5850
imp 5851 89
all 5852
imp 5853 89
* 1 5850
+ 5855 262
= 278 5856
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 5854 5861
imp 5862 89
= 7 5850
imp 5864 89
all 5865
imp 5866 89
+ 5855 5
= 278 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5867 5873
imp 5874 89
= 255 1
imp 5875 5876
imp 5863 5877
= 169 4404
imp 5879 89
all 5880
imp 5881 89
+ 4409 17
= 255 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5882 5888
imp 5889 89
= 7 4404
imp 5891 89
all 5892
imp 5893 89
+ 4409 5
= 255 5895
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 5894 5900
imp 5901 89
imp 5902 104
imp 5890 5903
all 5904
spec 5153 0 5167
spec 5905 278 5906
spec 5878 51 5907
mp 1309 5908 1777
mp 232 5909 1777
mp 5844 1777 5910
= 934 5448
imp 5912 89
all 5913
imp 5914 89
+ 5453 255
= 112 5916
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
imp 5915 5921
imp 5922 89
= 7 5448
imp 5924 89
all 5925
imp 5926 89
+ 5453 5
= 112 5928
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
imp 5927 5933
imp 5934 89
= 278 1
imp 5935 5936
imp 5923 5937
= 169 219
imp 5939 89
all 5940
imp 5941 89
+ 224 17
= 127 5943
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 5942 5948
imp 5949 89
= 7 219
imp 5951 89
all 5952
imp 5953 89
+ 224 5
= 127 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5954 5960
imp 5961 89
imp 5962 104
imp 5950 5963
all 5964
= 255 605
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
imp 604 5970
imp 5971 89
= 255 280
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
imp 277 5977
imp 5978 89
imp 5979 104
imp 5972 5980
all 5981
all 5982
all 5983
spec 759 5 1777
spec 5984 1 5985
spec 757 0 5986
spec 5965 127 5987
spec 5938 0 5988
mp 1321 5989 1777
mp 248 5990 1777
mp 5845 5911 5991
intro 5992
intro 5993
mp 1321 1777 1777
intro 5995
intro 5996
mp 1323 1777 5997
intro 5998
dne 5999
mp 1321 5994 6000
intro 6001
mp 1309 1777 1777
intro 6003
intro 6004
mp 1323 1777 6005
intro 6006
dne 6007
mp 1309 6002 6008
intro 6009
mp 1324 1777 1777
intro 6011
intro 6012
mp 1326 1777 6013
intro 6014
dne 6015
mp 1324 6010 6016
intro 6017
mp 1297 1777 1777
intro 6019
intro 6020
mp 1326 1777 6021
intro 6022
dne 6023
mp 1297 6018 6024
intro 6025
mp 1327 1777 1777
intro 6027
intro 6028
mp 1329 1777 6029
intro 6030
dne 6031
mp 1327 6026 6032
intro 6033
mp 1329 1777 5242
intro 6035
dne 6036
mp 248 6034 6037
intro 6038
mp 1330 1777 1777
intro 6040
intro 6041
mp 1332 1777 6042
intro 6043
dne 6044
mp 1330 6039 6045
intro 6046
mp 1332 1777 5258
intro 6048
dne 6049
mp 232 6047 6050
intro 6051
mp 1333 6052 1777
mp 5848 1777 6053
intro 6054
gen 6055
mp 1335 1777 6056
intro 6057
dne 6058
mp 5843 1777 6059
intro 6060
gen 6061
mp 1338 1777 6062
intro 6063
dne 6064
mp 5838 1777 6065
intro 6066
gen 6067
mp 1341 1777 6068
intro 6069
dne 6070
mp 5833 1777 6071
intro 6072
gen 6073
mp 1344 1777 6074
intro 6075
dne 6076
intro 6077
gen 6078
gen 6079
gen 6080
gen 6081
mp 1353 5829 6082
intro 6083
= 703 5448
imp 6085 89
all 6086
imp 6087 89
+ 5453 127
= 112 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6088 6094
imp 6095 89
imp 5935 1950
imp 6096 6097
spec 5965 17 5987
spec 6098 51 6099
mp 1239 6100 1777
mp 1090 6101 1777
intro 6102
mp 1239 1777 1777
intro 6104
intro 6105
mp 1241 1777 6106
intro 6107
dne 6108
mp 1239 6103 6109
intro 6110
mp 1227 1777 1777
intro 6112
intro 6113
mp 1241 1777 6114
intro 6115
dne 6116
mp 1227 6111 6117
intro 6118
mp 1242 1777 1777
intro 6120
intro 6121
mp 1244 1777 6122
intro 6123
dne 6124
mp 1242 6119 6125
intro 6126
mp 1244 1777 5805
intro 6128
dne 6129
mp 1090 6127 6130
intro 6131
mp 1245 6132 1777
mp 1995 1777 6133
intro 6134
gen 6135
mp 1247 1777 6136
intro 6137
dne 6138
mp 1346 1777 6139
intro 6140
gen 6141
mp 1250 1777 6142
intro 6143
dne 6144
intro 6145
gen 6146
gen 6147
mp 1255 6084 6148
intro 6149
imp 1377 89
all 6151
imp 6152 89
imp 1206 6153
all 6154
imp 1251 89
all 6156
imp 6157 89
ind 1206
spec 6156 51 1777
spec 1129 1 1777
mp 1129 6160 6161
intro 6162
mp 6158 6159 6163
imp 5491 1397
all 6165
all 6166
* 4633 5
s 6168
= 250 6169
imp 6170 89
all 6171
imp 6172 89
* 1 6169
+ 6174 112
= 17 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6173 6180
imp 6181 89
imp 6182 89
imp 6167 6183
imp 6184 89
imp 6185 89
imp 1090 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
* 1 17
spec 6195 6198 1777
* 112 255
s 6200
+ 6201 1
= 6202 6169
imp 6203 89
all 6204
imp 6205 89
+ 6174 6200
= 17 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 6206 6212
imp 6213 89
imp 6214 89
imp 6167 6215
imp 6216 89
imp 6217 89
imp 1090 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 1427 6226
imp 811 1905
all 6228
all 6229
imp 6230 1150
imp 6231 89
imp 6232 89
imp 1090 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 1165 1905
all 6242
all 6243
* 112 262
s 6245
+ 6246 1
= 6247 1174
imp 6248 89
all 6249
imp 6250 89
+ 1179 6245
= 17 6252
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
imp 6251 6257
imp 6258 89
imp 6259 89
imp 6244 6260
imp 6261 89
imp 6262 89
imp 1090 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6241 6271
all 6272
spec 1202 17 1777
spec 6273 5 6274
spec 6227 1 6275
mp 1161 6276 1777
mp 1199 6199 6277
intro 6278
mp 6197 1777 6279
intro 6280
gen 6281
mp 1205 1777 6282
intro 6283
dne 6284
intro 6285
gen 6286
mp 6155 6164 6287
gen 6288
mp 1208 6150 6289
intro 6290
* 127 255
s 6292
+ 6293 1
= 6294 6169
imp 6295 89
all 6296
imp 6297 89
+ 6174 6292
= 17 6299
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 6298 6304
imp 6305 89
imp 6306 89
imp 6167 6307
imp 6308 89
imp 6309 89
imp 1090 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 1788 1905
all 6319
all 6320
* 278 262
s 6322
+ 6323 1
= 6324 1794
imp 6325 89
all 6326
imp 6327 89
+ 1799 6322
= 17 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6328 6334
imp 6335 89
imp 6336 89
imp 6321 6337
imp 6338 89
imp 6339 89
imp 1090 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 3899 472
imp 1788 6349
all 6350
all 6351
imp 6352 89
imp 6336 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 669 472
imp 2185 6361
all 6362
all 6363
imp 6364 89
imp 2200 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
* 17 127
= 288 819
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 817 6379
imp 6380 89
imp 6381 472
imp 811 6382
all 6383
all 6384
imp 6385 89
imp 807 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
all 6394
all 6395
spec 842 5 1777
spec 6396 1 6397
spec 840 249 6398
spec 6373 6374 6399
imp 2185 1634
all 6401
all 6402
* 255 290
s 6404
+ 6405 1
= 6406 1026
imp 6407 89
all 6408
imp 6409 89
+ 1031 6404
= 17 6411
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
imp 6410 6416
imp 6417 89
imp 6418 89
imp 6403 6419
imp 6420 89
imp 6421 89
imp 1090 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
= 169 991
imp 6431 89
all 6432
imp 6433 89
imp 6434 2148
all 6435
all 6436
* 262 288
s 6438
+ 6439 1
= 6440 1846
imp 6441 89
all 6442
imp 6443 89
+ 1851 6438
= 17 6445
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
imp 6444 6450
imp 6451 89
imp 6452 89
imp 6437 6453
imp 6454 89
imp 6455 89
imp 1090 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
= 112 1083
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 1082 6469
imp 6470 89
= 278 1626
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 1625 6476
imp 6477 89
imp 5377 6478
imp 2185 6479
all 6480
all 6481
= 112 6411
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6410 6487
imp 6488 89
imp 6489 89
imp 6482 6490
imp 6491 89
imp 6492 89
imp 6471 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
spec 6462 5 1777
spec 6496 1 1777
= 233 933
imp 6501 89
all 6502
imp 6503 89
= 233 935
imp 6505 89
all 6506
imp 6507 89
imp 5875 5935
imp 6508 6509
spec 6351 0 1777
spec 6510 51 6511
spec 368 278 1777
mp 6504 6512 6513
mp 232 6514 1777
mp 1090 1777 6515
= 5 262
imp 6517 89
* 1098 278
s 6519
= 1892 6520
imp 6521 89
all 6522
imp 6523 89
* 1 6520
+ 6525 311
= 255 6526
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 6524 6531
imp 6532 89
+ 1098 1
= 6534 1711
imp 6535 89
all 6536
imp 6537 89
+ 295 1
= 6539 1536
imp 6540 89
all 6541
imp 6542 89
= 7 297
imp 6544 89
all 6545
imp 6546 89
+ 302 5
= 262 6548
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
imp 6547 6553
imp 6554 89
= 7 316
imp 6556 89
all 6557
imp 6558 89
+ 321 5
= 278 6560
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
imp 6559 6565
imp 6566 89
imp 6555 6567
imp 6543 6568
imp 826 3899
imp 6434 6570
all 6571
spec 6572 6 1777
spec 6569 2311 6573
= 6539 6
imp 6575 89
all 6576
imp 6577 89
imp 5563 6578
spec 175 6 1777
spec 6579 262 6580
mp 1618 6581 1777
mp 6538 6574 6582
= 250 288
imp 6584 89
all 6585
imp 6586 89
= 1621 297
imp 6588 89
all 6589
imp 6590 89
+ 302 1619
= 262 6592
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
imp 6591 6597
imp 6598 89
imp 4456 6599
imp 6587 6600
* 1098 262
s 6602
= 2135 6603
imp 6604 89
all 6605
imp 6606 89
* 1 6603
+ 6608 1273
= 290 6609
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
imp 6607 6614
imp 6615 89
imp 826 6616
imp 2216 6617
all 6618
spec 6619 5 1777
spec 6601 1 6620
mp 1618 6621 1777
all 6572
= 169 1820
imp 6624 89
all 6625
imp 6626 89
imp 6627 859
all 6628
all 6629
= 250 1536
imp 6631 89
all 6632
imp 6633 89
imp 287 4456
imp 6634 6635
imp 6630 6636
= 169 2442
imp 6638 89
all 6639
imp 6640 89
* 168 288
s 6642
= 7 6643
imp 6644 89
all 6645
imp 6646 89
* 1 6643
+ 6648 5
= 884 6649
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 6647 6654
imp 6655 89
imp 6656 826
imp 6641 6657
all 6658
all 6659
imp 3899 826
imp 6434 6661
imp 6660 6662
all 6663
* 168 884
s 6665
= 7 6666
imp 6667 89
all 6668
imp 6669 89
* 1 6666
+ 6671 5
= 891 6672
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 6670 6677
imp 6678 89
imp 6679 858
imp 654 6680
all 6681
all 6682
imp 669 858
imp 866 6684
imp 6683 6685
all 6686
all 6687
* 168 891
s 6689
= 7 6690
imp 6691 89
all 6692
imp 6693 89
* 1 6690
+ 6695 5
= 889 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 6694 6701
imp 6702 89
= 884 662
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 660 6708
imp 6709 89
imp 6703 6710
imp 654 6711
all 6712
all 6713
= 290 772
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
imp 770 6719
imp 6720 89
imp 6721 6656
imp 866 6722
imp 6714 6723
all 6724
all 6725
all 6726
* 168 889
s 6728
= 7 6729
imp 6730 89
all 6731
imp 6732 89
* 1 6729
+ 6734 5
= 1494 6735
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
imp 6733 6740
imp 6741 89
imp 6742 669
imp 654 6743
all 6744
all 6745
imp 873 6679
imp 866 6747
imp 6746 6748
all 6749
all 6750
all 6751
all 6752
= 1492 851
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 849 6758
imp 6759 89
imp 6760 669
imp 654 6761
all 6762
all 6763
= 889 662
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
imp 660 6769
imp 6770 89
imp 873 6771
imp 866 6772
imp 6764 6773
all 6774
all 6775
all 6776
all 6777
all 6778
spec 882 278 1777
spec 6779 127 6780
spec 6753 112 6781
spec 6727 17 6782
spec 6688 935 6783
spec 6664 5 6784
spec 6637 1 6785
mp 6623 6786 1777
mp 1788 6787 1777
mp 472 6788 1777
mp 3899 6622 6789
mp 6533 6583 6790
intro 6791
= 25 290
imp 6793 89
all 6794
imp 6795 89
= 17 1
imp 6797 89
imp 6798 5563
imp 121 6799
spec 210 5 1777
spec 6800 262 6801
= 250 6
imp 6803 89
all 6804
imp 6805 89
imp 6806 121
spec 400 5 1777
spec 6807 262 6808
mp 1788 6809 1777
mp 6796 6802 6810
mp 6518 6811 1777
mp 1618 6792 6812
mp 1904 1777 6813
intro 6814
* 17 884
s 6816
+ 6817 1
s 6
* 6819 127
s 6820
= 6818 6821
imp 6822 89
all 6823
imp 6824 89
* 1 6821
+ 6826 6816
= 278 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6825 6832
imp 6833 89
subst 1954 5 262 1777 2102
* 2451 127
s 6836
= 1621 6837
imp 6838 89
all 6839
imp 6840 89
* 1 6837
+ 6842 1619
= 278 6843
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
imp 6841 6848
imp 6849 89
= 7 1713
imp 6851 89
all 6852
imp 6853 89
+ 1718 5
= 127 6855
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
imp 6854 6860
imp 6861 89
= 1959 1713
imp 6863 89
all 6864
imp 6865 89
+ 1718 262
= 127 6867
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 6866 6872
imp 6873 89
* 1536 127
s 6875
= 2535 6876
imp 6877 89
all 6878
imp 6879 89
* 1 6876
+ 6881 290
= 278 6882
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
imp 6880 6887
imp 6888 89
= 7 6876
imp 6890 89
all 6891
imp 6892 89
+ 6881 5
= 278 6894
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
imp 6893 6899
imp 6900 89
imp 6901 5120
imp 6889 6902
* 991 278
s 6904
= 169 6905
imp 6906 89
all 6907
imp 6908 89
* 1 6905
+ 6910 17
= 255 6911
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
imp 6909 6916
imp 6917 89
= 7 6905
imp 6919 89
all 6920
imp 6921 89
+ 6910 5
= 255 6923
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
imp 6922 6928
imp 6929 89
imp 6930 104
imp 6918 6931
all 6932
spec 5153 262 5167
spec 6933 255 6934
spec 6903 1 6935
* 1711 278
s 6937
= 1959 6938
imp 6939 89
all 6940
imp 6941 89
* 1 6938
+ 6943 262
= 255 6944
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6942 6949
imp 6950 89
= 2535 1711
imp 6952 89
all 6953
imp 6954 89
* 1536 255
s 6956
= 7 6957
imp 6958 89
all 6959
imp 6960 89
* 1 6957
+ 6962 5
= 262 6963
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
imp 6961 6968
imp 6969 89
imp 6970 6901
imp 4951 6971
spec 6572 262 1777
spec 6972 255 6973
spec 92 935 1777
mp 6955 6974 6975
mp 6951 6976 1777
mp 6874 6936 6977
= 169 571
imp 6979 89
all 6980
imp 6981 89
* 1 571
+ 6983 17
= 278 6984
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 6982 6989
imp 6990 89
subst 6991 5 262 1777 1777
mp 6862 6978 6992
subst 6850 255 1 6993 1777
subst 6834 262 5 6835 6994
mp 1904 1777 6995
intro 6996
mp 6518 6815 6997
intro 6998
dne 6999
intro 7000
intro 7001
gen 7002
gen 7003
mp 6321 1777 7004
mp 6336 7005 1777
intro 7006
mp 6339 6516 7007
intro 7008
mp 6342 6500 7009
intro 7010
mp 6498 6499 7011
intro 7012
intro 7013
mp 6352 1777 1777
intro 7015
intro 7016
mp 6354 1777 7017
intro 7018
dne 7019
mp 6352 7014 7020
intro 7021
mp 6336 1777 1777
intro 7023
intro 7024
mp 6354 1777 7025
intro 7026
dne 7027
mp 6336 7022 7028
intro 7029
mp 6355 7030 1777
mp 6464 1777 7031
intro 7032
gen 7033
mp 6357 1777 7034
intro 7035
dne 7036
mp 6430 1777 7037
intro 7038
gen 7039
mp 6360 6400 7040
intro 7041
dne 7042
intro 7043
mp 807 1777 1777
intro 7045
intro 7046
mp 1151 1777 7047
intro 7048
dne 7049
mp 807 7044 7050
intro 7051
mp 1149 1777 1777
intro 7053
intro 7054
mp 1151 1777 7055
intro 7056
dne 7057
mp 1149 7052 7058
intro 7059
mp 1152 1777 1777
intro 7061
intro 7062
mp 1154 1777 7063
intro 7064
dne 7065
mp 1152 7060 7066
intro 7067
mp 1154 1777 5805
intro 7069
dne 7070
mp 1090 7068 7071
intro 7072
mp 1155 7073 1777
mp 6348 1777 7074
intro 7075
gen 7076
mp 1157 1777 7077
intro 7078
dne 7079
mp 6318 1777 7080
intro 7081
gen 7082
mp 1160 1777 7083
intro 7084
dne 7085
intro 7086
gen 7087
gen 7088
gen 7089
mp 1203 6291 7090
intro 7091
= 51 1083
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
imp 1082 7097
imp 7098 89
= 51 465
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 454 7104
imp 7105 89
* 5 127
s 7107
+ 7108 1
= 7109 1100
imp 7110 89
all 7111
imp 7112 89
+ 1105 7107
= 51 7114
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
imp 7113 7119
imp 7120 89
imp 7106 7121
imp 1094 7122
all 7123
all 7124
imp 7099 89
imp 7125 7126
imp 7127 89
imp 7128 89
imp 7099 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
spec 1127 51 1777
* 51 51
s 7136
= 217 7137
imp 7138 89
all 7139
imp 7140 89
* 1 7137
+ 7142 51
= 51 7143
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 7141 7148
imp 7149 89
* 168 51
s 7151
= 7 7152
imp 7153 89
all 7154
imp 7155 89
* 1 7152
+ 7157 5
= 51 7158
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
imp 7156 7163
imp 7164 89
* 5 112
s 7166
+ 7167 1
* 1098 51
s 7169
= 7168 7170
imp 7171 89
all 7172
imp 7173 89
* 1 7170
+ 7175 7166
= 51 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
imp 7174 7181
imp 7182 89
imp 7165 7183
imp 1094 7184
all 7185
all 7186
imp 7150 89
imp 7187 7188
imp 7189 89
imp 7190 89
imp 7150 7191
imp 7192 89
spec 7132 51 1777
+ 216 0
= 7195 7137
spec 7139 0 1777
= 7195 1
+ 51 51
= 1 7137
= 7137 1
= 1 7199
= 7199 1
+ 51 0
s 7204
= 7205 193
add0 51
law 7207
refl 7205
law 7209
subst 7206 7204 51 7208 7210
addS 51 0
law 7212
subst 7203 7205 216 7211 7213
refl 7199
law 7215
subst 7202 7199 216 7214 7216
= 7137 193
spec 56 51 1777
refl 7137
law 7220
subst 7218 7136 51 7219 7221
subst 7201 216 7199 7217 7222
subst 7200 7137 7199 7223 7221
+ 7199 0
add0 7199
law 7226
+ 1 0
= 7195 7228
refl 7195
law 7230
subst 7229 216 7199 7217 7231
subst 7198 7225 7199 7227 7232
subst 7198 7199 7137 7224 7233
mp 7196 7197 7234
intro 7235
mp 7141 1777 7236
* 0 7137
+ 7238 51
= 51 7239
spec 7145 0 1777
= 1 7239
= 7239 1
+ 0 51
spec 3 51 1777
+ 1 51
= 7239 7246
= 7238 1
* 0 7199
spec 49 7199 1777
= 7238 48
refl 7238
law 7252
subst 7251 7137 7199 7223 7253
subst 7248 7249 0 7250 7254
refl 7239
law 7256
subst 7247 7238 0 7255 7257
subst 7243 7244 51 7245 7258
subst 7242 7239 51 7259 7257
mp 7240 7241 7260
intro 7261
mp 7147 7237 7262
intro 7263
mp 7150 1777 7264
= 169 17
imp 7266 89
all 7267
imp 7268 89
spec 181 5 1777
= 2 17
imp 7271 89
all 7272
imp 7273 89
imp 97 5563
imp 254 7275
spec 5572 0 5573
spec 7276 5 7277
mp 1094 7278 1777
spec 97 5 1777
mp 7274 7279 7280
mp 7269 7270 7281
intro 7282
dne 7283
intro 7284
intro 7285
gen 7286
gen 7287
mp 7187 1777 7288
mp 7150 7289 7264
intro 7290
mp 7190 7265 7291
intro 7292
mp 7193 7194 7293
intro 7294
mp 7134 7135 7295
intro 7296
gen 7297
mp 1130 7092 7298
intro 7299
imp 1487 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 1075 7306
all 7307
imp 1345 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
ind 1075
* 288 5
+ 6816 7316
s 7317
+ 7318 1
= 7319 297
imp 7320 89
all 7321
imp 7322 89
+ 302 7317
= 262 7324
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
imp 7323 7329
imp 7330 89
+ 17 1619
s 7332
+ 7333 1
= 7334 316
imp 7335 89
all 7336
imp 7337 89
+ 321 7332
= 278 7339
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
imp 7338 7344
imp 7345 89
imp 7346 89
imp 7331 7347
imp 7348 89
imp 287 7349
imp 271 7350
imp 254 7351
all 7352
all 7353
all 7354
imp 232 1322
imp 7356 89
imp 7357 89
imp 7355 7358
imp 7359 89
imp 7360 89
imp 248 7361
imp 7362 89
imp 7363 89
imp 232 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
spec 7312 51 1777
spec 7379 0 1777
+ 6816 291
s 7384
+ 7385 1
= 7386 297
imp 7387 89
all 7388
imp 7389 89
+ 302 7384
= 262 7391
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
imp 7390 7396
imp 7397 89
imp 7398 7347
imp 7399 89
imp 287 7400
imp 271 7401
imp 254 7402
all 7403
all 7404
all 7405
imp 7406 342
imp 7407 89
imp 7408 89
imp 248 7409
imp 7410 89
imp 7411 89
imp 232 7412
imp 7413 89
imp 7414 89
all 7415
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
spec 363 5 1777
spec 7426 1 7427
mp 362 7383 7428
intro 7429
mp 7381 7382 7430
intro 7431
mp 7314 7315 7432
imp 1883 89
all 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
= 934 2453
imp 7440 89
all 7441
imp 7442 89
+ 2458 255
= 127 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 7443 7449
imp 7450 89
= 951 2468
imp 7452 89
all 7453
imp 7454 89
+ 2473 278
= 17 7456
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 7455 7461
imp 7462 89
imp 7463 89
imp 7451 7464
imp 7465 89
imp 7466 89
imp 2450 7467
imp 7468 89
imp 7469 89
imp 248 7470
imp 7471 89
imp 7472 89
imp 232 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
* 262 884
* 288 255
+ 7494 7495
s 7496
+ 7497 1
= 7498 1831
imp 7499 89
all 7500
imp 7501 89
+ 1836 7496
= 127 7503
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7502 7508
imp 7509 89
imp 7510 1860
imp 7511 89
imp 7512 89
imp 1828 7513
imp 7514 89
imp 7515 89
imp 248 7516
imp 7517 89
imp 7518 89
imp 232 7519
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
+ 7107 386
spec 7491 7537 1777
+ 5 5324
spec 7534 7539 1777
imp 6874 1742
imp 7541 89
imp 7542 89
imp 1710 7543
imp 7544 89
imp 7545 89
imp 248 7546
imp 7547 89
imp 7548 89
imp 232 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
* 288 278
+ 7494 7564
s 7565
+ 7566 1
= 7567 1831
imp 7568 89
all 7569
imp 7570 89
+ 1836 7565
= 127 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 7571 7577
imp 7578 89
* 278 884
+ 262 7580
s 7581
+ 7582 1
= 7583 1846
imp 7584 89
all 7585
imp 7586 89
+ 1851 7581
= 17 7588
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
imp 7587 7593
imp 7594 89
imp 7595 89
imp 7579 7596
imp 7597 89
imp 7598 89
imp 1828 7599
imp 7600 89
imp 7601 89
imp 248 7602
imp 7603 89
imp 7604 89
imp 232 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7563 7619
* 255 891
* 884 278
+ 7621 7622
s 7623
+ 7624 1
= 7625 2453
imp 7626 89
all 7627
imp 7628 89
+ 2458 7623
= 127 7630
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 7629 7635
imp 7636 89
+ 255 3188
s 7638
+ 7639 1
= 7640 2468
imp 7641 89
all 7642
imp 7643 89
+ 2473 7638
= 17 7645
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
imp 7644 7650
imp 7651 89
imp 7652 89
imp 7637 7653
imp 7654 89
imp 7655 89
imp 2450 7656
imp 7657 89
imp 7658 89
imp 248 7659
imp 7660 89
imp 7661 89
imp 232 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 1590 7676
all 7677
imp 888 2530
all 7679
all 7680
all 7681
imp 7682 970
imp 7683 89
imp 7684 89
imp 248 7685
imp 7686 89
imp 7687 89
imp 232 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 995 2530
all 7703
all 7704
all 7705
* 255 889
* 891 278
+ 7707 7708
s 7709
+ 7710 1
= 7711 1007
imp 7712 89
all 7713
imp 7714 89
+ 1012 7709
= 127 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7715 7721
imp 7722 89
+ 255 3632
s 7724
+ 7725 1
= 7726 1026
imp 7727 89
all 7728
imp 7729 89
+ 1031 7724
= 17 7731
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
imp 7730 7736
imp 7737 89
imp 7738 89
imp 7723 7739
imp 7740 89
imp 7741 89
imp 7706 7742
imp 7743 89
imp 7744 89
imp 248 7745
imp 7746 89
imp 7747 89
imp 232 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 7702 7762
all 7763
all 7764
+ 2330 892
s 7766
+ 7767 1
= 7768 297
imp 7769 89
all 7770
imp 7771 89
+ 302 7766
= 262 7773
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
imp 7772 7778
imp 7779 89
imp 7780 2363
imp 7781 89
imp 287 7782
imp 271 7783
imp 888 7784
all 7785
all 7786
all 7787
imp 7788 970
imp 7789 89
imp 7790 89
imp 248 7791
imp 7792 89
imp 7793 89
imp 232 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 995 7784
all 7809
all 7810
all 7811
* 255 1494
+ 7813 1001
s 7814
+ 7815 1
= 7816 1007
imp 7817 89
all 7818
imp 7819 89
+ 1012 7814
= 127 7821
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
imp 7820 7826
imp 7827 89
* 278 1494
+ 255 7829
s 7830
+ 7831 1
= 7832 1026
imp 7833 89
all 7834
imp 7835 89
+ 1031 7830
= 17 7837
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 7836 7842
imp 7843 89
imp 7844 89
imp 7828 7845
imp 7846 89
imp 7847 89
imp 7812 7848
imp 7849 89
imp 7850 89
imp 248 7851
imp 7852 89
imp 7853 89
imp 232 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7808 7868
all 7869
all 7870
all 7871
spec 1068 127 1777
spec 7872 112 7873
spec 7765 17 7874
spec 7678 5 7875
spec 7620 1 7876
mp 990 7877 1777
mp 1063 7540 7878
intro 7879
mp 7536 7538 7880
intro 7881
mp 7493 1777 7882
intro 7883
gen 7884
mp 1071 1777 7885
intro 7886
dne 7887
mp 7439 1777 7888
intro 7889
gen 7890
mp 1074 1777 7891
intro 7892
dne 7893
intro 7894
gen 7895
mp 7308 7433 7896
gen 7897
gen 7898
mp 1078 7300 7899
intro 7900
* 255 884
+ 262 7902
s 7903
+ 7904 1
= 7905 1846
imp 7906 89
all 7907
imp 7908 89
+ 1851 7903
= 17 7910
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
imp 7909 7915
imp 7916 89
imp 7917 89
imp 7510 7918
imp 7919 89
imp 7920 89
imp 1828 7921
imp 7922 89
imp 7923 89
imp 248 7924
imp 7925 89
imp 7926 89
imp 232 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
* 290 891
* 884 262
+ 7942 7943
s 7944
+ 7945 1
= 7946 2453
imp 7947 89
all 7948
imp 7949 89
+ 2458 7944
= 127 7951
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
imp 7950 7956
imp 7957 89
* 262 891
+ 290 7959
s 7960
+ 7961 1
= 7962 2468
imp 7963 89
all 7964
imp 7965 89
+ 2473 7960
= 17 7967
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
imp 7966 7972
imp 7973 89
imp 7974 89
imp 7958 7975
imp 7976 89
imp 7977 89
imp 2450 7978
imp 7979 89
imp 7980 89
imp 248 7981
imp 7982 89
imp 7983 89
imp 232 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
* 288 889
* 891 290
+ 7999 8000
s 8001
+ 8002 1
= 8003 2538
imp 8004 89
all 8005
imp 8006 89
+ 2543 8001
= 127 8008
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
imp 8007 8013
imp 8014 89
* 290 889
+ 288 8016
s 8017
+ 8018 1
= 8019 2553
imp 8020 89
all 8021
imp 8022 89
+ 2558 8017
= 17 8024
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
imp 8023 8029
imp 8030 89
imp 8031 89
imp 8015 8032
imp 8033 89
imp 8034 89
imp 2534 8035
imp 8036 89
imp 8037 89
imp 248 8038
imp 8039 89
imp 8040 89
imp 232 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
* 884 1494
* 889 288
+ 8056 8057
s 8058
+ 8059 1
= 8060 2722
imp 8061 89
all 8062
imp 8063 89
+ 2727 8058
= 127 8065
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
imp 8064 8070
imp 8071 89
* 288 1494
+ 884 8073
s 8074
+ 8075 1
= 8076 2737
imp 8077 89
all 8078
imp 8079 89
+ 2742 8074
= 17 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8080 8086
imp 8087 89
imp 8088 89
imp 8072 8089
imp 8090 89
imp 8091 89
imp 2719 8092
imp 8093 89
imp 8094 89
imp 248 8095
imp 8096 89
imp 8097 89
imp 232 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
= 7946 2468
imp 8113 89
all 8114
imp 8115 89
+ 2473 7944
= 17 8117
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
imp 8116 8122
imp 8123 89
imp 6627 827
all 8125
all 8126
imp 8127 89
imp 8124 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
all 8134
= 250 2553
imp 8136 89
all 8137
imp 8138 89
+ 2558 112
= 17 8140
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
imp 8139 8145
imp 8146 89
imp 858 472
imp 6641 8148
all 8149
all 8150
imp 8151 89
imp 8147 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
* 278 290
* 262 127
+ 8161 8162
imp 6656 472
imp 811 8164
all 8165
all 8166
imp 8167 89
imp 807 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
all 8176
= 891 819
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 817 8182
imp 8183 89
imp 8184 472
imp 811 8185
all 8186
all 8187
imp 8188 89
imp 807 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
all 8197
all 8198
spec 842 112 1777
spec 8199 17 8200
spec 8177 933 8201
spec 8160 8163 8202
imp 4674 2633
all 8204
all 8205
all 8206
* 891 1492
* 1494 884
+ 8208 8209
s 8210
+ 8211 1
s 2442
* 8213 112
s 8214
= 8212 8215
imp 8216 89
all 8217
imp 8218 89
* 1 8215
+ 8220 8210
= 127 8221
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 8219 8226
imp 8227 89
* 884 1492
+ 891 8229
s 8230
+ 8231 1
* 8213 5
s 8233
= 8232 8234
imp 8235 89
all 8236
imp 8237 89
* 1 8234
+ 8239 8230
= 17 8240
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
imp 8238 8245
imp 8246 89
imp 8247 89
imp 8228 8248
imp 8249 89
imp 8250 89
imp 8207 8251
imp 8252 89
imp 8253 89
imp 248 8254
imp 8255 89
imp 8256 89
imp 232 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
s 2329
= 250 8272
imp 8273 89
all 8274
imp 8275 89
imp 8276 2817
all 8277
all 8278
all 8279
* 889 2025
* 1492 891
+ 8281 8282
s 8283
+ 8284 1
s 2506
* 8286 112
s 8287
= 8285 8288
imp 8289 89
all 8290
imp 8291 89
* 1 8288
+ 8293 8283
= 127 8294
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
imp 8292 8299
imp 8300 89
* 891 2025
+ 889 8302
s 8303
+ 8304 1
* 8286 5
s 8306
= 8305 8307
imp 8308 89
all 8309
imp 8310 89
* 1 8307
+ 8312 8303
= 17 8313
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 8311 8318
imp 8319 89
imp 8320 89
imp 8301 8321
imp 8322 89
imp 8323 89
imp 8280 8324
imp 8325 89
imp 8326 89
imp 248 8327
imp 8328 89
imp 8329 89
imp 232 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
imp 8341 89
all 8342
imp 8343 89
= 169 2506
imp 8345 89
all 8346
imp 8347 89
imp 8348 827
all 8349
all 8350
imp 8351 89
imp 8088 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
all 8358
= 250 8234
imp 8360 89
all 8361
imp 8362 89
+ 8239 112
= 17 8364
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
imp 8363 8369
imp 8370 89
= 169 2711
imp 8372 89
all 8373
imp 8374 89
imp 8375 8148
all 8376
all 8377
imp 8378 89
imp 8371 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
spec 8177 1711 8201
spec 8387 7903 8388
s 2595
= 250 8390
imp 8391 89
all 8392
imp 8393 89
imp 8394 2958
all 8395
all 8396
all 8397
* 1494 2329
* 2025 889
+ 8399 8400
s 8401
+ 8402 1
s 2711
* 8404 112
s 8405
= 8403 8406
imp 8407 89
all 8408
imp 8409 89
* 1 8406
+ 8411 8401
= 127 8412
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
imp 8410 8417
imp 8418 89
* 889 2329
+ 1494 8420
s 8421
+ 8422 1
* 8404 5
s 8424
= 8423 8425
imp 8426 89
all 8427
imp 8428 89
* 1 8425
+ 8430 8421
= 17 8431
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
imp 8429 8436
imp 8437 89
imp 8438 89
imp 8419 8439
imp 8440 89
imp 8441 89
imp 8398 8442
imp 8443 89
imp 8444 89
imp 248 8445
imp 8446 89
imp 8447 89
imp 232 8448
imp 8449 89
imp 8450 89
all 8451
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
s 2779
= 250 8463
imp 8464 89
all 8465
imp 8466 89
imp 8467 3985
all 8468
all 8469
all 8470
* 1492 2595
* 2329 1494
+ 8472 8473
s 8474
+ 8475 1
s 3990
* 8477 112
s 8478
= 8476 8479
imp 8480 89
all 8481
imp 8482 89
* 1 8479
+ 8484 8474
= 127 8485
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
imp 8483 8490
imp 8491 89
* 1494 2595
+ 1492 8493
s 8494
+ 8495 1
* 8477 5
s 8497
= 8496 8498
imp 8499 89
all 8500
imp 8501 89
* 1 8498
+ 8503 8494
= 17 8504
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
imp 8502 8509
imp 8510 89
imp 8511 89
imp 8492 8512
imp 8513 89
imp 8514 89
imp 8471 8515
imp 8516 89
imp 8517 89
imp 248 8518
imp 8519 89
imp 8520 89
imp 232 8521
imp 8522 89
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
= 262 225
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
imp 223 8540
imp 8541 89
= 884 264
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
imp 261 8547
imp 8548 89
= 884 2930
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 2929 8554
imp 8555 89
imp 8556 2954
imp 8557 89
imp 287 8558
imp 8549 8559
imp 8394 8560
all 8561
all 8562
all 8563
= 262 8412
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
imp 8410 8569
imp 8570 89
imp 8571 8439
imp 8572 89
imp 8573 89
imp 8564 8574
imp 8575 89
imp 8576 89
imp 248 8577
imp 8578 89
imp 8579 89
imp 8542 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
spec 8533 112 1777
= 2784 4458
imp 8593 89
all 8594
imp 8595 89
+ 4463 2782
= 288 8597
imp 8598 89
all 8599
imp 8600 89
imp 8601 89
imp 8596 8602
imp 8603 89
imp 8604 2813
imp 8605 89
imp 287 8606
imp 4444 8607
imp 8276 8608
all 8609
all 8610
all 8611
* 8286 278
s 8613
= 8285 8614
imp 8615 89
all 8616
imp 8617 89
* 1 8614
+ 8619 8283
= 255 8620
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
imp 8618 8625
imp 8626 89
imp 8627 8321
imp 8628 89
imp 8629 89
imp 8612 8630
imp 8631 89
imp 8632 89
imp 248 8633
imp 8634 89
imp 8635 89
imp 4417 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
spec 8589 17 1777
= 217 5850
imp 8646 89
all 8647
imp 8648 89
+ 5855 51
= 278 8650
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
imp 8649 8655
imp 8656 89
= 112 241
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
imp 239 8662
imp 8663 89
* 249 262
s 8665
= 169 8666
imp 8667 89
all 8668
imp 8669 89
* 1 8666
+ 8671 17
= 290 8672
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
imp 8670 8677
imp 8678 89
* 295 262
s 8680
= 2600 8681
imp 8682 89
all 8683
imp 8684 89
* 1 8681
+ 8686 2598
= 290 8687
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
imp 8685 8692
imp 8693 89
= 255 2621
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
imp 2620 8699
imp 8700 89
imp 8701 89
imp 8694 8702
imp 8703 89
imp 5979 8704
imp 8679 8705
imp 4674 8706
all 8707
all 8708
all 8709
* 8213 127
s 8711
= 8212 8712
imp 8713 89
all 8714
imp 8715 89
* 1 8712
+ 8717 8210
= 278 8718
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
imp 8716 8723
imp 8724 89
= 112 8240
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
imp 8238 8730
imp 8731 89
imp 8732 89
imp 8725 8733
imp 8734 89
imp 8735 89
imp 8710 8736
imp 8737 89
imp 8738 89
imp 8664 8739
imp 8740 89
imp 8741 89
imp 8657 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
spec 8642 5 1777
spec 8745 1 1777
= 233 1820
imp 8750 89
all 8751
imp 8752 89
= 233 2442
imp 8754 89
all 8755
imp 8756 89
* 51 290
s 8758
= 7 8759
imp 8760 89
all 8761
imp 8762 89
* 1 8759
+ 8764 5
= 288 8765
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
imp 8763 8770
imp 8771 89
imp 8772 5875
imp 8757 8773
imp 6656 3899
imp 8348 8775
all 8776
spec 8777 0 1777
spec 8774 51 8778
spec 368 884 1777
mp 8753 8779 8780
mp 4200 8781 1777
mp 232 1777 8782
= 233 4404
imp 8784 89
all 8785
imp 8786 89
+ 4409 0
= 255 8788
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
imp 8787 8793
imp 8794 89
= 7 4286
imp 8796 89
all 8797
imp 8798 89
+ 4291 5
= 262 8800
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
imp 8799 8805
imp 8806 89
imp 8807 5935
imp 8757 8808
spec 8350 0 1777
spec 8809 0 8810
mp 8753 8811 8780
mp 8795 8812 1777
mp 248 1777 8813
= 17 1494
imp 8815 89
= 6539 2711
imp 8817 89
all 8818
imp 8819 89
+ 1172 1
= 8821 3990
imp 8822 89
all 8823
imp 8824 89
* 1172 891
s 8826
= 7 8827
imp 8828 89
all 8829
imp 8830 89
* 1 8827
+ 8832 5
= 889 8833
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
imp 8831 8838
imp 8839 89
= 7 4579
imp 8841 89
all 8842
imp 8843 89
+ 4584 5
= 290 8845
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
imp 8844 8850
imp 8851 89
imp 8840 8852
imp 8825 8853
* 1492 1
+ 2042 8855
= 169 8272
imp 8857 89
all 8858
imp 8859 89
imp 6742 858
imp 8860 8861
all 8862
spec 8863 168 1777
spec 8854 8856 8864
= 8821 6
imp 8866 89
all 8867
imp 8868 89
imp 4757 8869
spec 175 168 1777
spec 8870 1494 8871
mp 2328 8872 1777
mp 8820 8865 8873
= 2350 4458
imp 8875 89
all 8876
imp 8877 89
+ 4463 2348
= 288 8879
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
imp 8878 8884
imp 8885 89
imp 8886 89
imp 4230 8887
= 703 2025
imp 8889 89
all 8890
imp 8891 89
* 702 891
s 8893
= 250 8894
imp 8895 89
all 8896
imp 8897 89
* 1 8894
+ 8899 112
= 889 8900
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 8898 8905
imp 8906 89
= 7 4527
imp 8908 89
all 8909
imp 8910 89
+ 4532 5
= 884 8912
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
imp 8911 8917
imp 8918 89
* 112 2595
+ 8920 2597
s 8921
+ 8922 1
= 8923 8827
imp 8924 89
all 8925
imp 8926 89
+ 8832 8921
= 889 8928
imp 8929 89
all 8930
imp 8931 89
imp 8932 89
imp 8927 8933
imp 8934 89
+ 112 2613
s 8936
+ 8937 1
= 8938 4561
imp 8939 89
all 8940
imp 8941 89
+ 4566 8936
= 884 8943
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
imp 8942 8948
imp 8949 89
imp 8950 89
imp 8935 8951
imp 8952 89
imp 8919 8953
imp 8907 8954
imp 8892 8955
= 951 2329
imp 8957 89
all 8958
imp 8959 89
* 704 889
s 8961
= 169 8962
imp 8963 89
all 8964
imp 8965 89
* 1 8962
+ 8967 17
= 1494 8968
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
imp 8966 8973
imp 8974 89
= 7 4604
imp 8976 89
all 8977
imp 8978 89
+ 4609 5
= 891 8980
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
imp 8979 8985
imp 8986 89
* 4633 889
s 8988
= 2784 8989
imp 8990 89
all 8991
imp 8992 89
* 1 8989
+ 8994 2782
= 1494 8995
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
imp 8993 9000
imp 9001 89
= 2800 4635
imp 9003 89
all 9004
imp 9005 89
+ 4640 2798
= 891 9007
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
imp 9006 9012
imp 9013 89
imp 9014 89
imp 9002 9015
imp 9016 89
imp 8987 9017
imp 8975 9018
imp 8960 9019
all 9020
* 249 1494
s 9022
= 169 9023
imp 9024 89
all 9025
imp 9026 89
* 1 9023
+ 9028 17
= 1492 9029
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
imp 9027 9034
imp 9035 89
= 7 4676
imp 9037 89
all 9038
imp 9039 89
+ 4681 5
= 889 9041
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
imp 9040 9046
imp 9047 89
* 295 1494
s 9049
= 2925 9050
imp 9051 89
all 9052
imp 9053 89
* 1 9050
+ 9055 2923
= 1492 9056
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
imp 9054 9061
imp 9062 89
= 2941 4703
imp 9064 89
all 9065
imp 9066 89
+ 4708 2939
= 889 9068
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
imp 9067 9073
imp 9074 89
imp 9075 89
imp 9063 9076
imp 9077 89
imp 9048 9078
imp 9036 9079
imp 3441 9080
all 9081
all 9082
spec 9083 17 1777
spec 9021 5 9084
spec 8956 1 9085
mp 2328 9086 1777
all 8863
= 169 8390
imp 9089 89
all 9090
imp 9091 89
* 168 1494
s 9093
= 7 9094
imp 9095 89
all 9096
imp 9097 89
* 1 9094
+ 9099 5
= 1492 9100
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
imp 9098 9105
imp 9106 89
imp 9107 6656
imp 9092 9108
all 9109
all 9110
= 703 3990
imp 9112 89
all 9113
imp 9114 89
= 7 8894
imp 9116 89
all 9117
imp 9118 89
+ 8899 5
= 889 9120
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
imp 9119 9125
imp 9126 89
imp 4555 9127
imp 9115 9128
imp 9111 9129
= 169 8463
imp 9131 89
all 9132
imp 9133 89
* 168 1492
s 9135
= 7 9136
imp 9137 89
all 9138
imp 9139 89
* 1 9136
+ 9141 5
= 2025 9142
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
imp 9140 9147
imp 9148 89
imp 9149 6679
imp 9134 9150
all 9151
all 9152
imp 858 6742
imp 8860 9154
imp 9153 9155
all 9156
* 168 2025
s 9158
= 7 9159
imp 9160 89
all 9161
imp 9162 89
* 1 9159
+ 9164 5
= 2329 9165
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
imp 9163 9170
imp 9171 89
imp 9172 6703
imp 654 9173
all 9174
all 9175
imp 6656 9107
imp 866 9177
imp 9176 9178
all 9179
all 9180
* 168 2329
s 9182
= 7 9183
imp 9184 89
all 9185
imp 9186 89
* 1 9183
+ 9188 5
= 2595 9189
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
imp 9187 9194
imp 9195 89
= 1494 662
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
imp 660 9201
imp 9202 89
imp 9196 9203
imp 654 9204
all 9205
all 9206
= 891 772
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
imp 770 9212
imp 9213 89
imp 9214 9149
imp 866 9215
imp 9207 9216
all 9217
all 9218
all 9219
* 168 2595
s 9221
= 7 9222
imp 9223 89
all 9224
imp 9225 89
* 1 9222
+ 9227 5
= 2779 9228
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 9226 9233
imp 9234 89
imp 9235 669
imp 654 9236
all 9237
all 9238
imp 873 9172
imp 866 9240
imp 9239 9241
all 9242
all 9243
all 9244
all 9245
= 2920 851
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
imp 849 9251
imp 9252 89
imp 9253 669
imp 654 9254
all 9255
all 9256
= 2595 662
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
imp 660 9262
imp 9263 89
imp 873 9264
imp 866 9265
imp 9257 9266
all 9267
all 9268
all 9269
all 9270
all 9271
spec 882 884 1777
spec 9272 288 9273
spec 9246 255 9274
spec 9220 278 9275
spec 9181 2506 9276
spec 9157 17 9277
spec 9130 5 9278
mp 9088 9279 1777
mp 2715 9280 1777
mp 271 9281 1777
mp 4215 9087 9282
imp 6679 669
imp 8860 9284
all 9285
all 9286
imp 6703 826
imp 9092 9288
all 9289
all 9290
* 702 278
s 9292
= 7 9293
imp 9294 89
all 9295
imp 9296 89
* 1 9293
+ 9298 5
= 255 9299
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
imp 9297 9304
imp 9305 89
imp 9306 8919
imp 9115 9307
imp 9291 9308
imp 9134 8861
all 9310
all 9311
imp 669 6679
imp 8860 9313
imp 9312 9314
all 9315
imp 654 9108
all 9317
all 9318
imp 826 6703
imp 866 9320
imp 9319 9321
all 9322
all 9323
= 891 662
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
imp 660 9329
imp 9330 89
imp 9149 9331
imp 654 9332
all 9333
all 9334
= 288 772
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
imp 770 9340
imp 9341 89
imp 9342 6742
imp 866 9343
imp 9335 9344
all 9345
all 9346
all 9347
imp 9172 669
imp 654 9349
all 9350
all 9351
imp 873 9107
imp 866 9353
imp 9352 9354
all 9355
all 9356
all 9357
all 9358
= 2595 851
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
imp 849 9364
imp 9365 89
imp 9366 669
imp 654 9367
all 9368
all 9369
= 2025 662
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
imp 660 9375
imp 9376 89
imp 873 9377
imp 866 9378
imp 9370 9379
all 9380
all 9381
all 9382
all 9383
all 9384
spec 882 290 1777
spec 9385 262 9386
spec 9359 127 9387
spec 9348 112 9388
spec 9324 2506 9389
spec 9316 17 9390
spec 9309 1 9391
mp 9287 9392 1777
mp 2715 9393 1777
mp 287 9394 1777
mp 4904 9283 9395
mp 4230 1777 1777
intro 9397
intro 9398
mp 8888 9396 9399
intro 9400
dne 9401
mp 4230 8874 9402
mp 2346 1777 9403
= 7 4561
imp 9405 89
all 9406
imp 9407 89
+ 4566 5
= 884 9409
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
imp 9408 9414
imp 9415 89
* 1172 278
s 9417
= 7 9418
imp 9419 89
all 9420
imp 9421 89
* 1 9418
+ 9423 5
= 255 9424
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
imp 9422 9429
imp 9430 89
imp 9416 9431
imp 8825 9432
* 1 2025
+ 5 9434
spec 9286 168 1777
spec 9433 9435 9436
mp 8820 9437 8873
mp 8886 1777 1777
intro 9439
intro 9440
mp 8888 9396 9441
intro 9442
dne 9443
mp 8886 9438 9444
mp 2362 9404 9445
intro 9446
intro 9447
= 113 1492
imp 9449 89
all 9450
imp 9451 89
imp 1950 89
imp 9453 4757
imp 764 9454
spec 210 17 1777
spec 9455 1494 9456
= 703 6
imp 9458 89
all 9459
imp 9460 89
imp 9461 764
spec 400 17 1777
spec 9462 1494 9463
mp 2715 9464 1777
mp 9452 9457 9465
mp 8816 9466 1777
mp 2328 9448 9467
mp 2365 1777 9468
intro 9469
* 2329 17
+ 8920 9471
s 9472
+ 9473 1
* 6819 262
s 9475
= 9474 9476
imp 9477 89
all 9478
imp 9479 89
* 1 9476
+ 9481 9472
= 290 9482
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
imp 9480 9487
imp 9488 89
+ 112 2596
s 9490
+ 9491 1
* 6819 278
s 9493
= 9492 9494
imp 9495 89
all 9496
imp 9497 89
* 1 9494
+ 9499 9490
= 255 9500
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
imp 9498 9505
imp 9506 89
imp 9507 89
imp 9489 9508
imp 9509 89
= 1 112
refl 17
law 9512
subst 9511 17 1494 1777 9513
+ 2613 9471
s 9515
+ 9516 1
* 8477 262
s 9518
= 9517 9519
imp 9520 89
all 9521
imp 9522 89
* 1 9519
+ 9524 9515
= 290 9525
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
imp 9523 9530
imp 9531 89
+ 5 2596
s 9533
+ 9534 1
* 8477 278
s 9536
= 9535 9537
imp 9538 89
all 9539
imp 9540 89
* 1 9537
+ 9542 9533
= 255 9543
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
imp 9541 9548
imp 9549 89
imp 9550 89
imp 9532 9551
imp 9552 89
* 2711 255
s 9554
= 169 9555
imp 9556 89
all 9557
imp 9558 89
* 1 9555
+ 9560 17
= 262 9561
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
imp 9559 9566
imp 9567 89
+ 2506 1
= 9569 9555
imp 9570 89
all 9571
imp 9572 89
+ 9560 1494
= 262 9574
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
imp 9573 9579
imp 9580 89
+ 2711 1
* 3990 262
s 9583
= 9582 9584
imp 9585 89
all 9586
imp 9587 89
* 1 9584
+ 9589 1492
= 290 9590
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
imp 9588 9595
imp 9596 89
= 7 9584
imp 9598 89
all 9599
imp 9600 89
+ 9589 5
= 290 9602
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
imp 9601 9607
imp 9608 89
= 1494 1
imp 9609 9610
imp 9597 9611
* 8272 290
s 9613
= 169 9614
imp 9615 89
all 9616
imp 9617 89
* 1 9614
+ 9619 17
= 288 9620
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 9618 9625
imp 9626 89
= 7 9614
imp 9628 89
all 9629
imp 9630 89
+ 9619 5
= 288 9632
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
imp 9631 9637
imp 9638 89
imp 9639 104
imp 9627 9640
all 9641
imp 4701 104
imp 4321 9643
all 9644
all 9645
= 891 605
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
imp 604 9651
imp 9652 89
= 891 280
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
imp 277 9658
imp 9659 89
imp 9660 104
imp 9653 9661
all 9662
all 9663
all 9664
spec 759 255 1777
spec 9665 278 9666
spec 9646 1494 9667
spec 9642 889 9668
spec 9612 5 9669
* 2711 884
s 9671
= 9569 9672
imp 9673 89
all 9674
imp 9675 89
* 1 9672
+ 9677 1494
= 891 9678
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
imp 9676 9683
imp 9684 89
= 9582 2711
imp 9686 89
all 9687
imp 9688 89
+ 3990 1
= 9690 3990
imp 9691 89
all 9692
imp 9693 89
* 3990 891
s 9695
= 7 9696
imp 9697 89
all 9698
imp 9699 89
* 1 9696
+ 9701 5
= 889 9702
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
imp 9700 9707
imp 9708 89
imp 9709 9609
imp 9694 9710
spec 8863 1494 1777
spec 9711 889 9712
spec 92 2506 1777
mp 9689 9713 9714
mp 9685 9715 1777
mp 9581 9670 9716
* 6 262
s 9718
= 250 9719
imp 9720 89
all 9721
imp 9722 89
* 1 9719
+ 9724 112
= 290 9725
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
imp 9723 9730
imp 9731 89
subst 9732 17 1494 1777 1777
mp 9568 9717 9733
+ 8472 2597
s 9735
+ 9736 1
= 9737 9519
imp 9738 89
all 9739
imp 9740 89
+ 9524 9735
= 290 9742
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
imp 9741 9747
imp 9748 89
+ 1492 2613
s 9750
+ 9751 1
= 9752 9537
imp 9753 89
all 9754
imp 9755 89
+ 9542 9750
= 255 9757
imp 9758 89
all 9759
imp 9760 89
imp 9761 89
imp 9756 9762
imp 9763 89
imp 9764 89
imp 9749 9765
imp 9766 89
* 2711 127
s 9768
= 7 9769
imp 9770 89
all 9771
imp 9772 89
* 1 9769
+ 9774 5
= 278 9775
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
imp 9773 9780
imp 9781 89
+ 2442 1
= 9783 9769
imp 9784 89
all 9785
imp 9786 89
+ 9774 889
= 278 9788
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
imp 9787 9793
imp 9794 89
* 3990 278
s 9796
= 9569 9797
imp 9798 89
all 9799
imp 9800 89
* 1 9797
+ 9802 1494
= 255 9803
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
imp 9801 9808
imp 9809 89
= 7 9797
imp 9811 89
all 9812
imp 9813 89
+ 9802 5
= 255 9815
imp 9816 89
all 9817
imp 9818 89
imp 9819 89
imp 9814 9820
imp 9821 89
= 889 1
imp 9822 9823
imp 9810 9824
* 8272 255
s 9826
= 169 9827
imp 9828 89
all 9829
imp 9830 89
* 1 9827
+ 9832 17
= 262 9833
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
imp 9831 9838
imp 9839 89
= 7 9827
imp 9841 89
all 9842
imp 9843 89
+ 9832 5
= 262 9845
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
imp 9844 9850
imp 9851 89
imp 9852 104
imp 9840 9853
all 9854
= 7 8666
imp 9856 89
all 9857
imp 9858 89
+ 8671 5
= 290 9860
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
imp 9859 9865
imp 9866 89
imp 9867 104
imp 8679 9868
all 9869
all 9870
= 288 605
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 604 9876
imp 9877 89
= 288 280
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
imp 277 9883
imp 9884 89
imp 9885 104
imp 9878 9886
all 9887
all 9888
all 9889
spec 759 127 1777
spec 9890 112 9891
spec 9871 1494 9892
spec 9855 891 9893
spec 9825 1 9894
* 2711 290
s 9896
= 9783 9897
imp 9898 89
all 9899
imp 9900 89
* 1 9897
+ 9902 889
= 288 9903
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
imp 9901 9908
imp 9909 89
* 3990 288
s 9911
= 7 9912
imp 9913 89
all 9914
imp 9915 89
* 1 9912
+ 9917 5
= 884 9918
imp 9919 89
all 9920
imp 9921 89
imp 9922 89
imp 9916 9923
imp 9924 89
imp 9925 9822
imp 9694 9926
spec 9286 1494 1777
spec 9927 891 9928
mp 9689 9929 9714
mp 9910 9930 1777
mp 9795 9895 9931
* 6 278
s 9933
= 169 9934
imp 9935 89
all 9936
imp 9937 89
* 1 9934
+ 9939 17
= 255 9940
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 9938 9945
imp 9946 89
subst 9947 17 1494 1777 1777
mp 9782 9932 9948
* 8404 127
s 9950
= 8423 9951
imp 9952 89
all 9953
imp 9954 89
* 1 9951
+ 9956 8421
= 278 9957
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
imp 9955 9962
imp 9963 89
* 8404 255
s 9965
= 8403 9966
imp 9967 89
all 9968
imp 9969 89
* 1 9966
+ 9971 8401
= 262 9972
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
imp 9970 9977
imp 9978 89
mp 9979 1777 1777
mp 9964 9980 1777
intro 9981
subst 9767 891 1 9949 9982
subst 9553 889 5 9734 9983
subst 9510 1494 17 9514 9984
mp 2365 1777 9985
intro 9986
mp 8816 9470 9987
intro 9988
dne 9989
intro 9990
intro 9991
intro 9992
gen 9993
gen 9994
gen 9995
mp 2719 1777 9996
mp 8072 1777 1777
mp 8088 9998 1777
intro 9999
mp 8091 9997 10000
intro 10001
mp 8094 8814 10002
intro 10003
mp 8097 8783 10004
intro 10005
mp 8100 8749 10006
intro 10007
mp 8747 8748 10008
intro 10009
mp 8644 8645 10010
intro 10011
mp 8591 8592 10012
intro 10013
intro 10014
mp 8351 1777 1777
intro 10016
intro 10017
mp 8353 1777 10018
intro 10019
dne 10020
mp 8351 10015 10021
intro 10022
mp 8088 1777 1777
intro 10024
intro 10025
mp 8353 1777 10026
intro 10027
dne 10028
mp 8088 10023 10029
intro 10030
mp 8354 10031 1777
mp 8535 1777 10032
intro 10033
gen 10034
mp 8356 1777 10035
intro 10036
dne 10037
mp 8462 1777 10038
intro 10039
gen 10040
mp 8359 8389 10041
intro 10042
dne 10043
intro 10044
mp 8127 1777 1777
intro 10046
intro 10047
mp 8129 1777 10048
intro 10049
dne 10050
mp 8127 10045 10051
intro 10052
mp 8124 1777 1777
intro 10054
intro 10055
mp 8129 1777 10056
intro 10057
dne 10058
mp 8124 10053 10059
intro 10060
mp 8130 10061 1777
mp 8344 1777 10062
intro 10063
gen 10064
mp 8132 1777 10065
intro 10066
dne 10067
mp 8271 1777 10068
intro 10069
gen 10070
mp 8135 8203 10071
intro 10072
dne 10073
intro 10074
mp 966 1777 1777
intro 10076
intro 10077
mp 968 1777 10078
intro 10079
dne 10080
mp 966 10075 10081
intro 10082
mp 950 1777 1777
intro 10084
intro 10085
mp 968 1777 10086
intro 10087
dne 10088
mp 950 10083 10089
intro 10090
mp 969 1777 1777
intro 10092
intro 10093
mp 971 1777 10094
intro 10095
dne 10096
mp 969 10091 10097
intro 10098
mp 932 1777 1777
intro 10100
intro 10101
mp 971 1777 10102
intro 10103
dne 10104
mp 932 10099 10105
intro 10106
mp 972 1777 1777
intro 10108
intro 10109
mp 974 1777 10110
intro 10111
dne 10112
mp 972 10107 10113
intro 10114
mp 974 1777 5242
intro 10116
dne 10117
mp 248 10115 10118
intro 10119
mp 975 1777 1777
intro 10121
intro 10122
mp 977 1777 10123
intro 10124
dne 10125
mp 975 10120 10126
intro 10127
mp 977 1777 5258
intro 10129
dne 10130
mp 232 10128 10131
intro 10132
mp 978 10133 1777
mp 8112 1777 10134
intro 10135
gen 10136
mp 980 1777 10137
intro 10138
dne 10139
mp 8055 1777 10140
intro 10141
gen 10142
mp 983 1777 10143
intro 10144
dne 10145
mp 7998 1777 10146
intro 10147
gen 10148
mp 986 1777 10149
intro 10150
dne 10151
mp 7941 1777 10152
intro 10153
gen 10154
mp 989 1777 10155
intro 10156
dne 10157
intro 10158
gen 10159
gen 10160
gen 10161
gen 10162
gen 10163
mp 1069 7901 10164
intro 10165
imp 9867 89
all 10167
imp 858 89
all 10169
imp 10170 89
= 884 465
imp 10172 89
all 10173
imp 10174 89
imp 10175 89
imp 454 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
all 10181
spec 482 255 1777
spec 10182 278 10183
spec 10171 5 10184
* 702 290
s 10186
= 7 10187
imp 10188 89
all 10189
imp 10190 89
* 1 10187
+ 10192 5
= 288 10193
imp 10194 89
all 10195
imp 10196 89
imp 10197 89
imp 10191 10198
imp 10199 89
* 702 255
s 10201
= 169 10202
imp 10203 89
all 10204
imp 10205 89
* 1 10202
+ 10207 17
= 262 10208
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
imp 10206 10213
imp 10214 89
= 7 10202
imp 10216 89
all 10217
imp 10218 89
+ 10207 5
= 262 10220
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
imp 10219 10225
imp 10226 89
imp 10227 104
imp 10215 10228
* 704 262
s 10230
= 169 10231
imp 10232 89
all 10233
imp 10234 89
* 1 10231
+ 10236 17
= 290 10237
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
imp 10235 10242
imp 10243 89
= 7 10231
imp 10245 89
all 10246
imp 10247 89
+ 10236 5
= 290 10249
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
imp 10248 10254
imp 10255 89
imp 10256 104
imp 10244 10257
all 10258
spec 4908 17 4929
spec 10259 1 10260
spec 10229 5 10261
= 250 127
imp 10263 89
all 10264
imp 10265 89
= 703 278
imp 10267 89
all 10268
imp 10269 89
imp 10200 10227
imp 10270 10271
imp 811 6657
all 10273
spec 10274 17 1777
spec 10272 1 10275
mp 10266 10276 1777
mp 9867 10277 1777
mp 5508 10262 10278
mp 5693 10279 1777
subst 10200 1 5 10280 1777
mp 8679 1777 10281
intro 10282
gen 10283
mp 10168 10185 10284
intro 10285
dne 10286
intro 10287
intro 10288
intro 10289
gen 10290
gen 10291
gen 10292
gen 10293
gen 10294
gen 10295
gen 10296
mp 883 10166 10297
intro 10298
imp 510 416
imp 377 10300
all 10301
+ 278 17
+ 10303 1
= 10304 5
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
imp 10302 10309
imp 10310 89
imp 10311 89
imp 377 10312
imp 10313 89
imp 10314 89
all 10315
+ 255 112
+ 10317 1
= 10318 5
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
imp 419 10323
imp 10324 89
imp 10325 89
imp 377 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
spec 429 113 1777
spec 10331 5 10332
= 703 1402
imp 10334 89
all 10335
imp 10336 89
+ 1407 127
= 17 10338
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
imp 10337 10343
imp 10344 89
imp 1381 8148
all 10346
all 10347
imp 10348 89
imp 10345 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
imp 826 779
imp 811 10358
all 10359
all 10360
imp 10361 89
all 10362
= 3136 5
imp 10364 89
all 10365
imp 10366 89
= 8 278
imp 10368 89
all 10369
imp 10370 89
imp 10371 416
imp 377 10372
all 10373
= 3141 5
imp 10375 89
all 10376
imp 10377 89
imp 858 779
imp 1381 10379
all 10380
all 10381
imp 10382 89
all 10383
imp 10384 89
imp 10378 10385
imp 10374 10386
imp 377 10387
= 5546 5
imp 10389 89
all 10390
imp 10391 89
imp 6656 779
imp 654 10393
all 10394
all 10395
imp 10396 89
all 10397
imp 10398 89
imp 10392 10399
imp 419 10400
imp 377 10401
all 10402
imp 9331 779
imp 654 10404
all 10405
all 10406
imp 10407 89
all 10408
imp 10409 89
imp 5559 10410
imp 419 10411
imp 377 10412
all 10413
all 10414
spec 792 127 1777
spec 10415 112 10416
spec 10403 17 10417
spec 10388 1 10418
mp 377 10419 1777
mp 10302 10420 1777
= 3136 10303
imp 10422 89
all 10423
imp 10424 89
= 3141 10317
imp 10426 89
all 10427
imp 10428 89
imp 10322 10378
imp 10429 10430
= 5546 17
imp 10432 89
all 10433
imp 10434 89
imp 108 10392
imp 10435 10436
all 10437
+ 127 5
spec 125 127 1777
spec 10438 10439 10440
spec 10431 1 10441
= 10439 10439
spec 10423 5 1777
refl 10439
law 10445
mp 10443 10444 10446
intro 10447
mp 10425 10442 10448
mp 10308 10449 1777
mp 10367 10421 10450
imp 1618 8164
all 10452
all 10453
imp 10454 89
imp 1652 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
* 704 112
s 10464
= 703 10465
imp 10466 89
all 10467
imp 10468 89
* 1 10465
+ 10470 127
= 5 10471
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
imp 10469 10476
imp 10477 89
= 127 3892
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
imp 3890 10483
imp 10484 89
= 112 3892
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
imp 3890 10490
imp 10491 89
imp 10485 10492
imp 1381 10493
all 10494
all 10495
imp 10496 89
imp 10478 10497
imp 10498 89
imp 10499 89
all 10500
imp 10371 562
imp 377 10502
all 10503
imp 3149 640
imp 377 10505
all 10506
* 933 127
s 10508
= 169 10509
imp 10510 89
all 10511
imp 10512 89
* 1 10509
+ 10514 17
= 5 10515
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
imp 10513 10520
imp 10521 89
= 278 662
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
imp 660 10527
imp 10528 89
imp 10529 676
imp 1618 10530
all 10531
all 10532
imp 10533 89
imp 10522 10534
imp 10535 89
imp 10536 89
all 10537
imp 10538 89
imp 412 10539
imp 10507 10540
imp 636 10541
imp 412 514
imp 377 10543
all 10544
= 5 5686
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
imp 5685 10550
imp 10551 89
= 255 819
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
imp 817 10557
imp 10558 89
= 112 819
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
imp 817 10564
imp 10565 89
imp 10559 10566
imp 654 10567
all 10568
all 10569
imp 10570 89
imp 10552 10571
imp 10572 89
imp 10573 89
all 10574
imp 10575 89
imp 510 10576
imp 10545 10577
imp 506 10578
all 10579
spec 692 1 1777
spec 691 5 10581
spec 10580 112 10582
spec 10542 17 10583
mp 373 10584 1777
mp 10504 10585 1777
= 10318 17
imp 10587 89
all 10588
imp 10589 89
= 113 10317
imp 10591 89
all 10592
imp 10593 89
+ 262 127
= 128 10595
imp 10596 89
all 10597
imp 10598 89
+ 10595 1
= 10600 5
imp 10601 89
all 10602
imp 10603 89
imp 10604 764
imp 10599 10605
imp 108 10367
imp 3401 10607
all 10608
spec 125 17 1777
spec 10609 10303 10610
spec 10606 5 10611
+ 17 278
= 10613 10303
spec 10592 278 1777
+ 1 112
= 113 10616
spec 15 17 1777
spec 10617 278 10618
mp 10614 10615 10619
intro 10620
mp 10594 10612 10621
mp 10590 10622 1777
mp 117 10586 10623
= 934 953
imp 10625 89
all 10626
imp 10627 89
+ 958 255
= 17 10629
imp 10630 89
all 10631
imp 10632 89
imp 10633 89
imp 10628 10634
imp 10635 89
imp 6679 472
imp 2133 10637
all 10638
all 10639
imp 10640 89
imp 10636 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
spec 10647 1 1777
imp 858 10492
imp 1381 10651
all 10652
all 10653
imp 10654 89
imp 10478 10655
imp 10656 89
spec 10458 17 1777
mp 10478 1777 1777
= 278 4449
imp 10660 89
all 10661
imp 10662 89
imp 10663 89
imp 4448 10664
imp 10665 89
= 127 4449
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
imp 4448 10671
imp 10672 89
imp 10666 10673
imp 5554 10674
= 278 819
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
imp 817 10680
imp 10681 89
imp 10559 10682
imp 2133 10683
all 10684
spec 10685 5 1777
spec 10675 1 10686
mp 1381 10687 1777
imp 4701 10666
imp 5554 10689
imp 6679 10559
imp 2133 10691
all 10692
spec 10693 5 1777
spec 10690 1 10694
mp 1381 10695 1777
mp 858 10696 1777
mp 10485 10688 10697
intro 10698
intro 10699
gen 10700
gen 10701
mp 10654 10659 10702
intro 10703
mp 10657 10658 10704
intro 10705
mp 10460 10650 10706
intro 10707
intro 10708
mp 10496 1777 1777
intro 10710
intro 10711
mp 10498 1777 10712
intro 10713
dne 10714
mp 10496 10709 10715
intro 10716
intro 10659
intro 10718
mp 10498 1777 10719
intro 10720
dne 10721
mp 10478 10717 10722
intro 10723
mp 10499 10724 1777
mp 10649 1777 10725
intro 10726
gen 10727
mp 10501 10624 10728
intro 10729
dne 10730
mp 10463 1777 10731
intro 10732
gen 10733
mp 10363 10451 10734
intro 10735
dne 10736
intro 10737
mp 10308 1777 1777
intro 10739
intro 10740
mp 10310 1777 10741
intro 10742
dne 10743
mp 10308 10738 10744
intro 10745
mp 10302 1777 1777
intro 10747
intro 10748
mp 10310 1777 10749
intro 10750
dne 10751
mp 10302 10746 10752
intro 10753
mp 10311 1777 1777
intro 10755
intro 10756
mp 10313 1777 10757
intro 10758
dne 10759
mp 10311 10754 10760
intro 10761
mp 377 1777 1777
intro 10763
intro 10764
mp 10313 1777 10765
intro 10766
dne 10767
mp 377 10762 10768
intro 10769
mp 10314 10770 1777
mp 10357 1777 10771
intro 10772
gen 10773
mp 10316 10333 10774
intro 10775
dne 10776
gen 10777
gen 10778
gen 10779
gen 10780
mp 843 10299 10781
intro 10782
= 169 127
imp 10784 89
all 10785
imp 10786 89
imp 826 10492
imp 10787 10788
all 10789
all 10790
imp 10791 89
all 10792
imp 10793 89
imp 412 10794
all 10795
= 25 17
imp 10797 89
all 10798
imp 10799 89
spec 10795 5 1777
spec 92 5 1777
mp 10800 10801 10802
intro 10803
= 169 702
imp 10805 89
all 10806
imp 10807 89
imp 10808 10788
all 10809
all 10810
imp 10811 89
all 10812
imp 10813 89
imp 569 10814
imp 10795 10815
all 10816
imp 1094 780
all 10818
all 10819
imp 10820 89
all 10821
imp 10822 89
imp 7274 10823
ind 10795
= 0 465
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
imp 454 10830
imp 10831 89
imp 3899 10832
imp 1094 10833
all 10834
all 10835
spec 10821 0 1777
mp 10836 10837 7288
intro 10838
intro 10839
mp 10824 10825 10840
mp 412 1777 1777
= 169 704
imp 10843 89
all 10844
imp 10845 89
imp 858 676
imp 10846 10847
all 10848
all 10849
imp 10850 89
all 10851
imp 10852 89
imp 4456 89
all 10854
imp 826 89
all 10856
imp 10857 89
= 288 465
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
imp 454 10863
imp 10864 89
imp 10865 89
all 10866
imp 10867 89
all 10868
spec 482 278 1777
spec 10869 127 10870
spec 10858 5 10871
imp 6656 10566
imp 1165 10873
all 10874
all 10875
imp 10876 89
all 10877
imp 10878 89
= 169 9293
imp 10880 89
all 10881
imp 10882 89
+ 9298 17
= 5 10884
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
imp 10883 10889
imp 10890 89
imp 10682 10566
imp 811 10892
all 10893
all 10894
imp 10895 89
imp 10891 10896
imp 10897 89
imp 10898 89
all 10899
= 233 278
imp 10901 89
all 10902
imp 10903 89
= 59 255
imp 10905 89
all 10906
imp 10907 89
imp 10371 10908
imp 377 10909
all 10910
* 704 255
s 10912
= 169 10913
imp 10914 89
all 10915
imp 10916 89
* 1 10913
+ 10918 17
= 5 10919
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
imp 10917 10924
imp 10925 89
= 255 851
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
imp 849 10931
imp 10932 89
= 112 851
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
imp 849 10938
imp 10939 89
imp 10933 10940
imp 1381 10941
all 10942
all 10943
imp 10944 89
imp 10926 10945
imp 10946 89
imp 10947 89
all 10948
imp 10949 89
imp 10371 10950
imp 10911 10951
imp 10904 10952
= 233 255
imp 10954 89
all 10955
imp 10956 89
= 59 262
imp 10958 89
all 10959
imp 10960 89
imp 412 10961
imp 377 10962
all 10963
= 5 8672
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
imp 8670 10969
imp 10970 89
= 262 6649
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
imp 6647 10976
imp 10977 89
= 112 6649
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
imp 6647 10983
imp 10984 89
imp 10978 10985
imp 654 10986
all 10987
all 10988
imp 10989 89
imp 10971 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
imp 3149 10995
imp 10964 10996
imp 10957 10997
all 10998
= 290 662
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
imp 660 11004
imp 11005 89
imp 11006 676
imp 654 11007
all 11008
all 11009
imp 11010 89
imp 650 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 412 11016
imp 643 11017
imp 636 11018
all 11019
all 11020
spec 692 5 1777
spec 11021 112 11022
spec 10999 17 11023
spec 10953 1 11024
mp 506 11025 1777
= 8 262
imp 11027 89
all 11028
imp 11029 89
imp 11030 10908
imp 377 11031
spec 11032 1 1777
mp 377 11033 1777
= 128 255
imp 11035 89
all 11036
imp 11037 89
= 25 278
imp 11039 89
all 11040
imp 11041 89
imp 10367 108
imp 11042 11043
spec 125 1 1777
spec 124 112 11045
spec 11044 278 11046
mp 510 11047 1777
mp 11038 11048 1777
mp 3149 11034 11049
intro 11050
intro 11051
gen 11052
mp 517 11026 11053
= 5546 127
imp 11055 89
all 11056
imp 11057 89
imp 5559 108
imp 6796 11059
spec 124 255 11045
spec 11060 112 11061
= 8 290
imp 11063 89
all 11064
imp 11065 89
imp 4555 11066
= 8 288
imp 11068 89
all 11069
imp 11070 89
imp 858 11071
all 11072
= 8 884
imp 11074 89
all 11075
imp 11076 89
imp 10178 11077
all 11078
all 11079
spec 697 255 1777
spec 11080 278 11081
spec 11073 17 11082
spec 11067 1 11083
mp 4456 11084 1777
mp 11030 11062 11085
mp 11058 11086 1777
mp 510 11054 11087
imp 6679 10940
imp 5491 11089
all 11090
all 11091
imp 11092 89
all 11093
imp 11094 89
spec 11093 1 1777
= 5 278
imp 11097 89
= 250 262
imp 11099 89
all 11100
imp 11101 89
= 255 4897
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
imp 4896 11107
imp 11108 89
= 127 4897
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
imp 4896 11114
imp 11115 89
imp 11109 11116
imp 11102 11117
= 278 6649
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
imp 6647 11123
imp 11124 89
imp 10978 11125
imp 1618 11126
all 11127
spec 11128 5 1777
spec 11118 1 11129
mp 811 11130 1777
= 7 4202
imp 11132 89
all 11133
imp 11134 89
+ 4207 5
= 891 11136
imp 11137 89
all 11138
imp 11139 89
imp 11140 89
imp 11135 11141
imp 11142 89
imp 11143 11109
imp 11102 11144
imp 6703 10978
imp 1618 11146
all 11147
spec 11148 5 1777
spec 11145 1 11149
mp 811 11150 1777
mp 6656 11151 1777
mp 10682 11131 11152
intro 11153
= 25 255
imp 11155 89
all 11156
imp 11157 89
spec 6800 278 6801
spec 6807 278 6808
mp 1165 11160 1777
mp 11158 11159 11161
mp 11098 11162 1777
mp 811 11154 11163
mp 10566 1777 11164
intro 11165
* 6 290
s 11167
= 169 11168
imp 11169 89
all 11170
imp 11171 89
* 1 11168
+ 11173 17
= 127 11174
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
imp 11172 11179
imp 11180 89
subst 1954 5 278 1777 2102
* 933 288
s 11183
= 7 11184
imp 11185 89
all 11186
imp 11187 89
* 1 11184
+ 11189 5
= 884 11190
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
imp 11188 11195
imp 11196 89
* 935 290
s 11198
= 7 11199
imp 11200 89
all 11201
imp 11202 89
* 1 11199
+ 11204 5
= 127 11205
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
imp 11203 11210
imp 11211 89
= 703 11184
imp 11213 89
all 11214
imp 11215 89
+ 11189 127
= 884 11217
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
imp 11216 11222
imp 11223 89
* 935 884
s 11225
= 951 11226
imp 11227 89
all 11228
imp 11229 89
* 1 11226
+ 11231 278
= 891 11232
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
imp 11230 11237
imp 11238 89
= 7 11226
imp 11240 89
all 11241
imp 11242 89
+ 11231 5
= 891 11244
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
imp 11243 11249
imp 11250 89
imp 11251 5649
imp 11239 11252
* 1711 891
s 11254
= 169 11255
imp 11256 89
all 11257
imp 11258 89
* 1 11255
+ 11260 17
= 889 11261
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
imp 11259 11266
imp 11267 89
= 7 11255
imp 11269 89
all 11270
imp 11271 89
+ 11260 5
= 889 11273
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 11272 11278
imp 11279 89
imp 11280 104
imp 11268 11281
all 11282
* 249 889
s 11284
= 169 11285
imp 11286 89
all 11287
imp 11288 89
* 1 11285
+ 11290 17
= 1494 11291
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
imp 11289 11296
imp 11297 89
= 7 11285
imp 11299 89
all 11300
imp 11301 89
+ 11290 5
= 1494 11303
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
imp 11302 11308
imp 11309 89
imp 11310 104
imp 11298 11311
all 11312
all 11313
= 1492 605
imp 11315 89
all 11316
imp 11317 89
imp 11318 89
imp 604 11319
imp 11320 89
= 1492 280
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
imp 277 11326
imp 11327 89
imp 11328 104
imp 11321 11329
all 11330
all 11331
all 11332
spec 759 288 1777
spec 11333 290 11334
spec 11314 278 11335
spec 11283 112 11336
spec 11253 1 11337
mp 11224 11338 1777
mp 11197 11339 1777
subst 11212 112 1 11340 1777
intro 11341
* 6 884
s 11343
= 169 11344
imp 11345 89
all 11346
imp 11347 89
* 1 11344
+ 11349 17
= 891 11350
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
imp 11348 11355
imp 11356 89
subst 3151 278 5 11182 3153
subst 11357 5 278 11358 1777
mp 11197 11342 11359
subst 11181 278 5 11182 11360
mp 10566 1777 11361
intro 11362
mp 11098 11166 11363
intro 11364
dne 11365
intro 11366
intro 11367
gen 11368
gen 11369
mp 10876 11096 11370
intro 11371
intro 11372
mp 10895 1777 1777
intro 11374
intro 11375
mp 10897 1777 11376
intro 11377
dne 11378
mp 10895 11373 11379
intro 11380
mp 10891 1777 1777
intro 11382
intro 11383
mp 10897 1777 11384
intro 11385
dne 11386
mp 10891 11381 11387
intro 11388
mp 10898 11389 1777
mp 11095 1777 11390
intro 11391
gen 11392
mp 10900 11088 11393
intro 11394
dne 11395
mp 10879 1777 11396
intro 11397
gen 11398
mp 10855 10872 11399
intro 11400
dne 11401
mp 10853 1777 11402
intro 11403
gen 11404
mp 10793 10842 11405
intro 11406
dne 11407
intro 11408
= 25 168
imp 11410 89
all 11411
imp 11412 89
imp 186 108
imp 11413 11414
spec 124 193 11045
spec 11415 17 11416
spec 102 1 1777
mp 102 11417 11418
mp 569 11419 1777
mp 412 11409 11420
intro 11421
intro 11422
gen 11423
mp 10817 10841 11424
mp 10796 10804 11425
intro 11426
intro 11427
intro 11428
gen 11429
gen 11430
gen 11431
gen 11432
mp 793 10783 11433
intro 11434
+ 613 5
= 11436 278
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
imp 277 11441
imp 11442 89
+ 613 17
= 11444 278
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
imp 604 11449
imp 11450 89
= 250 9293
imp 11452 89
all 11453
imp 11454 89
* 9293 1
+ 11456 112
= 11457 255
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
imp 11455 11462
imp 11463 89
+ 11456 5
= 11465 255
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
imp 9297 11470
imp 11471 89
imp 11472 6797
imp 11464 11473
* 10913 1
+ 11475 17
= 11476 262
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
imp 10917 11481
imp 11482 89
= 7 10913
imp 11484 89
all 11485
imp 11486 89
+ 11475 5
= 11488 262
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
imp 11487 11493
imp 11494 89
imp 11495 104
imp 11483 11496
all 11497
= 728 290
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
imp 727 11503
imp 11504 89
= 436 290
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
imp 434 11510
imp 11511 89
imp 11512 104
imp 11505 11513
all 11514
all 11515
spec 747 127 1777
spec 11516 449 11517
spec 11498 5 11518
spec 11474 1 11519
imp 9306 11472
* 656 1
+ 11522 5
= 11523 262
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
imp 660 11528
imp 11529 89
imp 669 11530
all 11531
= 290 465
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
imp 454 11537
imp 11538 89
= 456 290
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
imp 454 11544
imp 11545 89
imp 11539 11546
all 11547
all 11548
spec 752 127 1777
spec 11549 112 11550
spec 11532 17 11551
spec 11521 5 11552
mp 612 11553 1777
mp 11451 11520 11554
spec 11521 1 11552
mp 287 11556 1777
mp 11443 11555 11557
intro 11558
intro 11559
gen 11560
gen 11561
gen 11562
gen 11563
gen 11564
mp 760 11435 11565
intro 11566
mp 454 1777 1777
intro 11568
intro 11569
mp 471 1777 11570
intro 11571
dne 11572
mp 454 1777 11573
mp 469 1777 1777
intro 11575
intro 11576
mp 471 1777 11577
intro 11578
dne 11579
spec 11446 1 1777
* 273 5
+ 11582 17
= 11583 1
subst 3161 127 465 1777 3163
= 11583 42
= 613 279
spec 66 450 1777
spec 11587 1 11588
refl 456
law 11590
subst 11586 455 464 11589 11591
subst 11584 465 127 11585 11592
mp 457 11581 11593
intro 11594
mp 11448 1777 11595
intro 11596
gen 11597
mp 468 11580 11598
intro 11599
dne 11600
mp 460 11574 11601
intro 11602
intro 11603
gen 11604
gen 11605
gen 11606
gen 11607
mp 753 11567 11608
intro 11609
imp 714 89
all 11611
= 112 17
+ 709 17
= 710 11614
+ 1 127
= 11616 10616
= 127 112
imp 11617 11618
+ 1 278
= 11620 13
= 278 5
imp 11621 11622
all 11623
spec 46 112 1777
spec 11624 17 11625
spec 11619 709 11626
+ 5354 127
= 11628 1
* 704 1
+ 11630 112
+ 5354 112
= 11631 11632
= 1 5
imp 412 6797
imp 121 11635
spec 214 5 1777
spec 11636 1 11637
= 250 704
imp 11639 89
all 11640
imp 11641 89
= 703 933
imp 11643 89
all 11644
imp 11645 89
+ 1401 112
= 11647 255
+ 11630 127
= 11649 255
imp 11650 204
imp 11648 11651
imp 11646 11652
= 951 935
imp 11654 89
all 11655
imp 11656 89
+ 1638 127
= 11658 262
* 933 1
+ 11660 278
= 11661 262
imp 11662 204
imp 11659 11663
imp 11657 11664
all 11665
= 934 1711
imp 11667 89
all 11668
imp 11669 89
+ 952 278
= 11671 290
* 935 1
+ 11673 17
= 11674 290
imp 11675 204
imp 11672 11676
imp 11670 11677
all 11678
all 11679
= 703 1536
imp 11681 89
all 11682
imp 11683 89
+ 1727 112
= 11685 288
* 1711 1
+ 11687 17
= 11688 288
imp 11689 204
imp 11686 11690
imp 11684 11691
all 11692
all 11693
all 11694
= 710 884
= 713 884
imp 11697 204
imp 11696 11698
imp 708 11699
all 11700
all 11701
all 11702
all 11703
spec 722 278 1777
spec 11704 127 11705
spec 11695 17 11706
spec 11680 112 11707
spec 11666 1 11708
spec 11653 5 11709
mp 11642 11710 1777
mp 714 11711 1777
mp 711 11712 1777
mp 108 11638 11713
= 951 933
imp 11715 89
all 11716
imp 11717 89
= 11628 255
= 11631 255
imp 11720 412
imp 11719 11721
imp 11718 11722
= 934 935
imp 11724 89
all 11725
imp 11726 89
+ 1638 278
= 11728 262
+ 11660 127
= 11730 262
imp 11731 204
imp 11729 11732
imp 11727 11733
all 11734
= 1959 1711
imp 11736 89
all 11737
imp 11738 89
+ 952 255
= 11740 290
imp 11741 11676
imp 11739 11742
all 11743
all 11744
spec 11695 112 11706
spec 11745 17 11746
spec 11735 5 11747
spec 11723 1 11748
mp 708 11749 1777
mp 711 11750 1777
mp 714 11751 1777
mp 204 11714 11752
subst 1954 5 1 11753 2102
refl 1
law 11755
subst 11634 1 5 11754 11756
refl 11614
law 11758
subst 11633 5 1 11757 11759
= 1 11647
refl 713
law 11762
subst 11761 713 278 1777 11763
subst 5876 713 11614 11760 11764
subst 11629 278 11614 11765 1777
mp 11615 11627 11766
mp 11613 1777 11767
intro 11768
gen 11769
mp 11612 1777 11770
intro 11771
dne 11772
mp 37 1777 11773
intro 11774
gen 11775
mp 731 1777 11776
intro 11777
dne 11778
intro 11779
mp 739 1777 1777
intro 11781
intro 11782
mp 741 1777 11783
intro 11784
dne 11785
mp 739 11780 11786
intro 11787
mp 434 1777 1777
intro 11789
intro 11790
mp 741 1777 11791
intro 11792
dne 11793
mp 434 11788 11794
intro 11795
mp 742 11796 1777
intro 11797
mp 732 1777 1777
intro 11799
intro 11800
mp 734 1777 11801
intro 11802
dne 11803
mp 732 11798 11804
intro 11805
mp 727 1777 1777
intro 11807
intro 11808
mp 734 1777 11809
intro 11810
dne 11811
mp 727 11806 11812
intro 11813
mp 735 11814 1777
intro 11815
intro 11816
gen 11817
gen 11818
gen 11819
gen 11820
mp 748 11610 11821
intro 11822
s 11628
+ 11824 1
= 11825 11628
imp 11826 89
all 11827
imp 11828 89
spec 181 710 1777
+ 11647 1
= 11831 11628
imp 11832 89
all 11833
imp 11834 89
= 11825 11647
imp 11836 89
all 11837
imp 11838 89
+ 5731 278
s 11840
+ 11841 1
* 933 17
+ 11843 127
= 11842 11844
imp 11845 89
all 11846
imp 11847 89
+ 11844 1
= 11849 5
imp 11850 89
all 11851
imp 11852 89
= 11842 5
imp 11854 89
all 11855
imp 11856 89
imp 11853 11857
imp 11848 11858
* 935 127
+ 11860 255
s 11861
+ 11862 1
= 11863 17
imp 11864 89
all 11865
imp 11866 89
= 11863 5
imp 11868 89
all 11869
imp 11870 89
imp 108 11871
imp 11867 11872
all 11873
s 710
spec 125 11875 1777
spec 11874 713 11876
spec 11859 710 11877
+ 5354 704
+ 11879 1
= 11880 11647
imp 11881 89
all 11882
imp 11883 89
= 11825 11879
imp 11885 89
all 11886
imp 11887 89
+ 5731 933
= 11842 11889
imp 11890 89
all 11891
imp 11892 89
+ 11889 1
= 11894 5
imp 11895 89
all 11896
imp 11897 89
imp 11898 11857
imp 11893 11899
+ 709 702
spec 11874 11901 11876
spec 11900 713 11902
+ 5354 702
+ 11904 1
= 11905 11879
imp 11906 89
all 11907
imp 11908 89
= 11825 11904
imp 11910 89
all 11911
imp 11912 89
+ 5731 704
= 11842 11914
imp 11915 89
all 11916
imp 11917 89
+ 11914 1
= 11919 5
imp 11920 89
all 11921
imp 11922 89
imp 11923 11857
imp 11918 11924
+ 709 249
spec 11874 11926 11876
spec 11925 11901 11927
= 11875 11926
= 11824 1
imp 11930 11857
spec 110 11875 1777
spec 11931 11926 11932
= 1 11904
addS 709 112
law 11935
refl 11926
law 11937
subst 11934 11926 11875 11936 11938
mp 11929 11933 11939
mp 11913 11928 11940
+ 5354 1
= 11942 5354
imp 11943 89
all 11944
imp 11945 89
+ 5731 1
= 11947 5731
imp 11948 89
all 11949
imp 11950 89
+ 5731 5
= 11919 11952
imp 11953 89
all 11954
imp 11955 89
imp 4767 11956
imp 11951 11957
+ 11860 1
= 11959 11860
imp 11960 89
all 11961
imp 11962 89
+ 11860 17
+ 11964 1
+ 11860 5
= 11965 11966
imp 11967 89
all 11968
imp 11969 89
imp 108 11970
imp 11963 11971
all 11972
+ 6937 1
= 11974 112
imp 11975 89
all 11976
imp 11977 89
+ 6937 17
+ 11979 1
= 11980 135
imp 11981 89
all 11982
imp 11983 89
imp 108 11984
imp 11978 11985
all 11986
all 11987
spec 144 709 1777
spec 11988 709 11989
spec 11973 249 11990
spec 11958 702 11991
spec 92 709 1777
mp 11946 11992 11993
mp 708 11994 1777
mp 11909 11941 11995
mp 11888 11903 11996
+ 1401 1
= 11998 11647
imp 11999 89
all 12000
imp 12001 89
= 11880 1401
imp 12003 89
all 12004
imp 12005 89
= 11894 11843
imp 12007 89
all 12008
imp 12009 89
+ 11843 1
= 12011 5
imp 12012 89
all 12013
imp 12014 89
imp 12015 11898
imp 12010 12016
+ 11860 935
+ 12018 1
= 12019 17
imp 12020 89
all 12021
imp 12022 89
= 12019 5
imp 12024 89
all 12025
imp 12026 89
imp 108 12027
imp 12023 12028
all 12029
spec 125 11901 1777
spec 12030 712 12031
spec 12017 713 12032
* 704 168
+ 12034 1
= 12035 1401
imp 12036 89
all 12037
imp 12038 89
= 11880 12034
imp 12040 89
all 12041
imp 12042 89
* 933 249
= 11894 12044
imp 12045 89
all 12046
imp 12047 89
+ 12044 1
= 12049 5
imp 12050 89
all 12051
imp 12052 89
imp 12053 11898
imp 12048 12054
* 702 6
spec 12030 12056 12031
spec 12055 712 12057
= 11901 12056
= 11879 1
imp 12060 11898
spec 110 11901 1777
spec 12061 12056 12062
= 1 12034
mulS 702 5
law 12065
refl 12056
law 12067
subst 12064 12056 11901 12066 12068
mp 12059 12063 12069
mp 12043 12058 12070
= 12049 1638
imp 12072 89
all 12073
imp 12074 89
imp 5563 12075
imp 5730 12076
= 1959 935
imp 12078 89
all 12079
imp 12080 89
* 935 17
+ 12082 1
= 12083 952
imp 12084 89
all 12085
imp 12086 89
imp 108 12087
imp 12081 12088
all 12089
= 2535 112
imp 12091 89
all 12092
imp 12093 89
* 1711 17
+ 12095 1
= 12096 148
imp 12097 89
all 12098
imp 12099 89
imp 108 12100
imp 12094 12101
all 12102
all 12103
spec 157 702 1777
spec 12104 702 12105
spec 12090 6 12106
spec 12077 1 12107
mp 5726 12108 5764
mp 186 12109 1777
mp 12039 12071 12110
mp 12006 12033 12111
= 713 713
spec 12000 17 1777
mp 12113 12114 11763
intro 12115
mp 12002 12112 12116
mp 11884 11997 12117
mp 11839 11878 12118
= 713 710
= 11647 1
imp 12121 11853
spec 110 713 1777
spec 12122 710 12123
= 1 11628
refl 710
law 12126
subst 12125 710 278 1777 12127
subst 12121 278 710 12128 1777
mp 12120 12124 12129
mp 11835 12119 12130
mp 11829 11830 12131
intro 12132
imp 204 89
spec 700 1 1777
spec 699 5 12135
mp 12134 12136 1777
mp 186 12133 12137
intro 12138
dne 12139
intro 12140
intro 12141
intro 12142
gen 12143
gen 12144
gen 12145
gen 12146
gen 12147
gen 12148
mp 723 11823 12149
intro 12150
imp 11634 89
spec 210 1 1777
spec 209 5 12153
imp 420 412
spec 206 5 1777
spec 12155 1 12156
mp 200 12157 1777
mp 204 12154 12158
imp 6797 121
spec 110 5 1777
spec 12160 1 12161
subst 11634 1 5 1777 11756
mp 104 12162 12163
mp 108 1777 12164
intro 12165
mp 12152 12159 12166
intro 12167
gen 12168
gen 12169
mp 701 12151 12170
intro 12171
+ 5 464
= 12173 127
spec 11040 464 1777
* 5 273
+ 17 12176
= 12177 1
= 25 42
spec 15 5 1777
spec 12179 464 12180
subst 12178 465 127 11585 12181
mp 12174 12175 12182
intro 12183
mp 11042 1777 12184
intro 12185
gen 12186
mp 468 11580 12187
intro 12188
dne 12189
intro 12190
gen 12191
gen 12192
gen 12193
gen 12194
mp 698 12172 12195
intro 12196
= 7 127
imp 12198 89
all 12199
imp 12200 89
* 9934 1
* 9293 17
s 12203
= 12202 12204
imp 12205 89
all 12206
imp 12207 89
imp 12201 12208
all 12209
imp 12210 89
all 12211
imp 204 514
imp 377 12213
all 12214
* 6 255
s 12216
* 12217 1
* 257 17
s 12219
= 12218 12220
imp 12221 89
all 12222
imp 12223 89
imp 569 12224
all 12225
imp 12226 89
all 12227
imp 12228 89
imp 12215 12229
imp 506 12230
spec 586 17 1777
spec 12231 5 12232
mp 636 12233 1777
mp 643 12234 1777
+ 9298 112
= 5 12236
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
imp 11455 12241
imp 12242 89
imp 826 10566
imp 811 12244
all 12245
all 12246
imp 12247 89
imp 12243 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
s 11582
* 272 278
+ 12255 17
* 12254 12256
+ 278 12257
= 12258 605
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
imp 604 12263
imp 12264 89
* 10913 112
s 12266
* 10912 262
+ 12268 127
* 12267 12269
+ 262 12270
= 12271 662
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
imp 660 12276
imp 12277 89
imp 669 12278
imp 654 12279
all 12280
all 12281
imp 12282 89
imp 12265 12283
imp 12284 89
s 455
* 449 127
+ 12287 5
* 12286 12288
+ 127 12289
spec 12251 12290 1777
= 25 272
imp 12292 89
all 12293
imp 12294 89
imp 121 6806
spec 175 5 1777
spec 12296 449 12297
= 128 272
imp 12299 89
all 12300
imp 12301 89
= 25 127
imp 12303 89
all 12304
imp 12305 89
= 113 278
imp 12307 89
all 12308
imp 12309 89
imp 10367 121
imp 12310 12311
= 128 17
imp 12313 89
all 12314
imp 12315 89
imp 108 764
imp 12316 12317
all 12318
spec 125 5 1777
spec 12319 112 12320
spec 12312 449 12321
mp 12306 12322 1777
+ 5849 1
= 12324 272
imp 12325 89
all 12326
imp 12327 89
= 128 5849
imp 12329 89
all 12330
imp 12331 89
= 3136 4403
imp 12333 89
all 12334
imp 12335 89
+ 4403 1
= 12337 5
imp 12338 89
all 12339
imp 12340 89
imp 12341 10367
imp 12336 12342
= 3141 17
imp 12344 89
all 12345
imp 12346 89
imp 108 10378
imp 12347 12348
all 12349
spec 125 112 1777
spec 12350 218 12351
spec 12343 449 12352
= 112 218
imp 5649 10367
spec 110 112 1777
spec 12355 218 12356
= 1 5849
spec 56 112 1777
refl 218
law 12360
subst 12358 218 112 12359 12361
mp 12354 12357 12362
mp 12332 12353 12363
= 128 127
imp 12365 89
all 12366
imp 12367 89
= 233 249
imp 12369 89
all 12370
imp 12371 89
= 233 702
imp 12373 89
all 12374
imp 12375 89
= 12337 709
imp 12377 89
all 12378
imp 12379 89
imp 10367 12380
imp 12376 12381
= 233 704
imp 12383 89
all 12384
imp 12385 89
+ 5447 1
= 12387 1401
imp 12388 89
all 12389
imp 12390 89
imp 108 12391
imp 12386 12392
all 12393
= 12387 148
imp 12395 89
all 12396
imp 12397 89
imp 108 12398
imp 636 12399
all 12400
all 12401
spec 157 51 1777
spec 12402 168 12403
spec 12394 112 12404
spec 12382 112 12405
spec 368 17 1777
mp 12372 12406 12407
spec 92 112 1777
mp 12368 12408 12409
mp 12328 12364 12410
mp 12302 12323 12411
mp 12295 12298 12412
mp 604 1777 12413
* 1 12288
+ 12415 127
* 12416 450
+ 12417 5
= 12290 12418
spec 12260 12416 1777
s 613
* 12421 12256
+ 278 12422
* 1 12256
+ 12424 278
* 12425 273
+ 12426 17
= 12423 12427
s 11456
* 9292 255
+ 12430 5
* 12429 12431
+ 255 12432
* 1 12431
+ 12434 255
* 12435 9293
+ 12436 5
= 12433 12437
all 12438
s 11475
* 10912 17
+ 12441 5
* 12440 12442
+ 17 12443
* 1 12442
+ 12445 17
* 12446 10913
+ 12447 5
= 12444 12448
all 12449
all 12450
spec 599 449 1777
spec 12451 127 12452
spec 12439 5 12453
spec 12428 1 12454
mp 12419 12420 12455
intro 12456
mp 12262 12414 12457
intro 12458
mp 12265 1777 12459
= 11522 12270
imp 12461 89
all 12462
imp 12463 89
* 8666 1
= 12465 5
imp 12466 89
all 12467
imp 12468 89
+ 290 5
= 12470 8672
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
imp 8670 12475
imp 12476 89
imp 12469 12477
imp 8679 12478
+ 12430 112
* 12204 12480
= 169 10187
imp 12482 89
all 12483
imp 12484 89
+ 10192 17
= 288 12486
imp 12487 89
all 12488
imp 12489 89
imp 12490 89
imp 12485 12491
imp 12492 89
* 10187 1
= 12494 5
imp 12495 89
all 12496
imp 12497 89
+ 288 5
= 12499 12486
imp 12500 89
all 12501
imp 12502 89
imp 12503 89
imp 12485 12504
imp 12505 89
imp 12498 12506
imp 12493 12507
all 12508
* 4308 1
= 12510 5
imp 12511 89
all 12512
imp 12513 89
+ 884 5
= 12515 4314
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
imp 4312 12520
imp 12521 89
imp 12514 12522
imp 4321 12523
all 12524
all 12525
+ 891 5
= 12527 605
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
imp 604 12532
imp 12533 89
imp 617 12534
imp 9653 12535
all 12536
all 12537
all 12538
spec 631 255 1777
spec 12539 278 12540
spec 12526 5 12541
spec 12509 1 12542
spec 12479 12481 12543
mp 669 12544 1777
= 11522 12267
imp 12546 89
all 12547
imp 12548 89
* 933 262
s 12550
* 12551 127
s 12552
= 12465 12553
imp 12554 89
all 12555
imp 12556 89
* 12553 5
= 12465 12558
imp 12559 89
all 12560
imp 12561 89
imp 12557 12562
= 12494 17
imp 12564 89
all 12565
imp 12566 89
= 12494 69
imp 12568 89
all 12569
imp 12570 89
imp 12567 12571
all 12572
spec 397 9934 1777
spec 12573 12204 12574
spec 12563 12480 12575
= 7 255
imp 12577 89
all 12578
imp 12579 89
* 9719 1
= 12581 12553
imp 12582 89
all 12583
imp 12584 89
imp 12580 12585
spec 12586 5 1777
mp 654 12587 1777
mp 12549 12576 12588
mp 12464 12545 12589
intro 12590
intro 12591
gen 12592
gen 12593
mp 12282 12460 12594
intro 12595
mp 12285 12291 12596
intro 12597
mp 12253 1777 12598
intro 12599
gen 12600
mp 12212 12235 12601
intro 12602
dne 12603
intro 12604
intro 12605
intro 12606
gen 12607
gen 12608
gen 12609
gen 12610
mp 693 12197 12611
intro 12612
mp 604 1777 1777
intro 12614
intro 12615
mp 611 1777 12616
intro 12617
dne 12618
mp 604 1777 12619
mp 609 1777 1777
intro 12621
intro 12622
mp 611 1777 12623
intro 12624
dne 12625
+ 255 17
= 12627 12236
imp 12628 89
all 12629
imp 12630 89
= 11456 17
imp 12632 89
all 12633
+ 262 112
+ 10918 127
= 12635 12636
imp 12637 89
all 12638
imp 12639 89
* 8 9293
+ 12641 112
= 12627 12642
spec 12638 8 1777
* 18 10913
+ 12645 127
= 10616 12646
* 5 9293
+ 12648 112
= 1 262
refl 255
law 12651
subst 12650 255 12649 1777 12652
* 17 10913
+ 12654 127
+ 12655 1
= 12656 12646
* 10913 5
= 1 12658
refl 11456
law 12660
subst 12659 11456 17 1777 12661
subst 9511 17 11456 12662 9513
+ 12655 12658
= 12664 1
* 127 278
* 1 12666
* 5 12666
+ 1095 112
+ 12668 12669
+ 5 12670
+ 5346 12671
+ 12667 12672
+ 1 12673
= 1 12646
= 12646 1
+ 12668 1095
+ 5 12677
+ 5346 12678
+ 12667 12679
+ 1 12680
+ 12681 112
* 278 255
* 5 12683
* 17 12683
* 17 255
+ 12685 12686
+ 17 12687
+ 1209 12688
+ 12684 12689
+ 5 12690
+ 12691 127
= 12692 1
+ 12680 112
+ 1 12694
+ 12690 127
+ 5 12696
= 12697 8
= 12696 1
+ 12679 112
+ 12667 12700
+ 12689 127
+ 12684 12702
+ 12684 1
= 12703 12704
= 12702 1
+ 12678 112
+ 5346 12707
+ 12688 127
+ 1209 12709
+ 1209 1
= 12710 12711
= 12709 1
+ 12677 112
+ 5 12714
+ 12687 127
+ 17 12716
= 12717 25
+ 12687 1
+ 12686 1
+ 12685 12720
= 12719 12721
* 255 262
* 112 12723
+ 12724 5
+ 12725 1
+ 12724 8
= 12726 12727
all 12728
spec 23 12668 1777
spec 12729 1095 12730
spec 12722 112 12731
refl 12715
law 12733
subst 12718 12714 12670 12732 12734
+ 12688 1
+ 17 12719
= 12736 12737
+ 112 8
= 159 12739
all 12740
spec 23 5 1777
spec 12741 12677 12742
spec 12738 112 12743
subst 12713 12715 12671 12735 12744
refl 12708
law 12746
subst 12712 12707 12671 12745 12747
+ 12689 1
+ 1209 12736
= 12749 12750
* 17 262
+ 12752 5
+ 12753 1
+ 12752 8
= 12754 12755
all 12756
spec 23 5346 1777
spec 12757 12678 12758
spec 12751 112 12759
subst 12706 12708 12672 12748 12760
refl 12701
law 12762
subst 12705 12700 12672 12761 12763
+ 12690 1
+ 12684 12749
= 12765 12766
* 17 12723
+ 12768 5
+ 12769 1
+ 12768 8
= 12770 12771
all 12772
spec 23 12667 1777
spec 12773 12679 12774
spec 12767 112 12775
subst 12699 12701 12673 12764 12776
refl 12695
law 12778
subst 12698 12694 12673 12777 12779
+ 12691 1
+ 5 12765
= 12781 12782
spec 23 1 1777
spec 22 12680 12784
spec 12783 112 12785
subst 12693 12695 12674 12780 12786
= 12646 11616
= 12645 1
+ 12666 278
+ 51 12790
* 13 12791
+ 5 17
+ 12683 255
+ 51 12794
* 12793 12795
= 12796 1
+ 12667 5346
+ 1 12798
+ 12799 12678
+ 12684 1209
+ 5 12801
+ 12802 12688
= 12803 1
+ 12798 12678
+ 1 12805
+ 12801 12688
+ 5 12807
= 12808 8
+ 12801 1
+ 12684 12711
= 12810 12811
spec 12773 5346 12774
spec 12812 12678 12813
refl 12806
law 12815
subst 12809 12805 12680 12814 12816
+ 12802 1
+ 5 12810
= 12818 12819
spec 22 12798 12784
spec 12820 12678 12821
subst 12804 12806 12681 12817 12822
* 1 12791
* 5 12791
+ 12824 12825
* 5 12795
* 17 12795
+ 12827 12828
= 12829 1
+ 12799 12825
+ 12802 12828
= 12832 12818
= 12828 1
* 5 51
* 5 12790
+ 12835 12836
* 17 51
* 17 12794
+ 12838 12839
= 12840 1
+ 5 12836
+ 17 12839
= 12843 25
+ 12683 1
* 17 12845
+ 12685 70
= 12846 12847
* 112 8
+ 148 386
= 12849 12850
all 12851
spec 74 5 1777
spec 12852 12666 12853
spec 12848 278 12854
refl 12842
law 12856
subst 12844 12836 12677 12855 12857
+ 1 12839
= 12840 12859
spec 53 5 1777
refl 12837
law 12862
subst 12860 12835 5 12861 12863
subst 12841 12842 12678 12858 12864
* 17 233
+ 12838 70
= 12866 12867
spec 12852 51 12853
spec 12868 12790 12869
subst 12834 12837 12678 12865 12870
refl 12831
law 12872
subst 12833 12825 12678 12871 12873
+ 1 12828
= 12829 12875
= 12827 1
* 1 12790
+ 52 12878
* 5 12794
+ 12835 12880
= 12881 1
+ 1 12878
+ 5 12880
= 12884 8
* 5 12845
+ 12684 59
= 12886 12887
spec 74 1 1777
spec 73 12666 12889
spec 12888 278 12890
refl 12883
law 12892
subst 12885 12878 12798 12891 12893
+ 1 12880
= 12881 12895
spec 53 1 1777
refl 12879
law 12898
subst 12896 52 1 12897 12899
subst 12882 12883 12799 12894 12900
* 5 233
+ 12835 59
= 12902 12903
spec 73 51 12889
spec 12904 12790 12905
subst 12877 12879 12799 12901 12906
refl 12826
law 12908
subst 12876 12824 12799 12907 12909
subst 12830 12831 12800 12874 12910
* 12793 1
+ 59 70
= 12912 12913
spec 80 1 1777
spec 79 5 12915
spec 12914 12791 12916
subst 12797 12826 12800 12911 12917
subst 12797 12800 12681 12823 12918
* 13 9293
* 12793 10913
= 12921 12912
= 10913 1
+ 12790 51
+ 12794 51
= 12925 1
+ 51 278
+ 12666 12927
+ 12683 233
+ 51 12845
= 12929 12930
+ 12723 8
+ 12723 1
+ 5 12933
= 12932 12934
all 12935
spec 34 12666 1777
spec 12936 51 12937
spec 12931 278 12938
+ 278 51
+ 12666 12940
+ 255 51
+ 12683 12942
= 12943 12845
+ 1 255
= 3141 12945
spec 15 278 1777
spec 12946 51 12947
refl 12941
law 12949
subst 12944 12940 12927 12948 12950
+ 12794 1
+ 12683 3141
= 12952 12953
+ 12723 5
+ 12955 1
= 12956 12932
all 12957
spec 23 12666 1777
spec 12958 278 12959
spec 12954 51 12960
subst 12926 12941 12928 12951 12961
subst 12926 12928 12791 12939 12962
s 12790
= 1 12925
+ 12790 0
s 12966
+ 12794 0
s 12968
= 12969 193
add0 12790
law 12971
refl 12967
law 12973
subst 12970 12966 12790 12972 12974
addS 12790 0
law 12976
subst 12926 12967 12964 12975 12977
refl 12924
law 12979
subst 12965 12924 12964 12978 12980
= 10913 193
= 10912 1
+ 51 127
* 12984 278
* 12927 255
= 12986 1
+ 278 12666
spec 12946 12666 12947
+ 4403 12666
+ 4285 12683
+ 1 12683
= 12991 12992
spec 56 278 1777
refl 12990
law 12995
subst 12993 4403 278 12994 12996
* 12927 1
+ 55 1591
= 12998 12999
+ 51 5
* 13001 1
+ 55 59
= 13002 13003
all 13004
spec 80 51 1777
spec 13005 127 13006
spec 13000 278 13007
subst 12987 12990 12988 12997 13008
subst 12987 12988 12790 12989 13009
= 10912 1594
= 704 1
+ 127 51
= 3136 11620
spec 15 127 1777
spec 13014 51 13015
= 1 12940
= 12940 1
+ 127 0
s 13019
+ 278 0
s 13021
= 13022 193
add0 127
law 13024
refl 13020
law 13026
subst 13023 13019 127 13025 13027
addS 127 0
law 13029
subst 13018 13020 702 13028 13030
refl 13013
law 13032
subst 13017 13013 702 13031 13033
subst 13012 13013 12984 13016 13034
refl 9292
law 13036
subst 13011 702 12984 13035 13037
subst 12983 12985 12790 13010 13038
refl 9293
law 13040
subst 12982 9292 12790 13039 13041
subst 12923 12964 12924 12981 13042
subst 12923 12924 12791 12963 13043
refl 12920
law 13045
subst 12922 9293 12791 13044 13046
= 12645 10918
spec 12179 1 12180
refl 12641
law 13050
subst 13048 8 13 13049 13051
subst 12789 12920 12792 13047 13052
subst 12789 12792 12681 12919 13053
refl 12642
law 13055
subst 12788 12641 12681 13054 13056
subst 12676 12682 12674 12787 13057
subst 12675 12642 12674 13058 13056
+ 12671 12799
+ 12686 127
+ 12685 13061
+ 17 13062
+ 13063 12802
= 13064 1
+ 5346 12670
+ 12667 13066
+ 1 13067
+ 5 13068
+ 1209 13062
+ 12684 13070
+ 5 13071
+ 17 13072
= 13073 1
+ 5 13067
+ 1 13075
+ 17 13071
+ 5 13077
= 13078 8
= 13077 1
+ 5 13066
+ 12667 13081
+ 17 13070
+ 12684 13083
= 13084 12704
+ 17 12711
+ 1209 25
= 13086 13087
+ 5 113
= 12739 13089
all 13090
spec 34 5 1777
spec 13091 5346 13092
spec 13088 12670 13093
refl 13082
law 13095
subst 13085 13081 12672 13094 13096
+ 17 12704
+ 12684 25
= 13098 13099
spec 13091 12667 13092
spec 13100 13066 13101
subst 13080 13082 12673 13097 13102
refl 13076
law 13104
subst 13079 13075 12673 13103 13105
spec 13091 1 13092
spec 32 13067 13107
subst 13074 13076 12674 13106 13108
+ 12670 12799
+ 5 13110
+ 13062 12802
+ 17 13112
= 13113 25
= 13112 1
+ 5346 12669
+ 12667 13116
+ 1 13117
+ 12668 13118
+ 1209 13061
+ 12684 13120
+ 5 13121
+ 12685 13122
= 13123 1
+ 12668 13117
+ 1 13125
+ 12685 13121
+ 5 13127
= 13128 8
= 13127 1
+ 12668 13116
+ 12667 13131
+ 12685 13120
+ 12684 13133
= 13134 12704
+ 12685 12711
+ 12685 1
+ 1209 13137
= 13136 13138
+ 12724 1
+ 5 13140
= 12727 13141
all 13142
spec 34 12668 1777
spec 13143 5346 13144
spec 13139 12669 13145
refl 13132
law 13147
subst 13135 13131 13066 13146 13148
+ 12685 12704
+ 12684 13137
= 13150 13151
spec 13143 12667 13144
spec 13152 13116 13153
subst 13130 13132 13067 13149 13154
refl 13126
law 13156
subst 13129 13125 13067 13155 13157
+ 12685 8
+ 5 13137
= 13159 13160
spec 13143 1 13144
spec 13161 13117 13162
subst 13124 13126 13068 13158 13163
+ 12669 12799
+ 12668 13165
+ 13061 12802
+ 12685 13167
= 13168 13137
= 13167 1
+ 5346 112
+ 12667 13171
+ 1 13172
+ 1095 13173
+ 1209 127
+ 12684 13175
+ 5 13176
+ 12686 13177
= 13178 1
+ 1095 13172
+ 1 13180
+ 12686 13176
+ 5 13182
= 13183 8
= 13182 1
+ 1095 13171
+ 12667 13186
+ 12686 13175
+ 12684 13188
= 13189 12704
+ 12686 12711
+ 1209 12720
= 13191 13192
+ 6245 8
+ 6245 1
+ 5 13195
= 13194 13196
all 13197
spec 34 1095 1777
spec 13198 5346 13199
spec 13193 112 13200
refl 13187
law 13202
subst 13190 13186 13116 13201 13203
+ 12686 12704
+ 12684 12720
= 13205 13206
spec 13198 12667 13199
spec 13207 13171 13208
subst 13185 13187 13117 13204 13209
refl 13181
law 13211
subst 13184 13180 13117 13210 13212
+ 12686 8
+ 5 12720
= 13214 13215
spec 13198 1 13199
spec 13216 13172 13217
subst 13179 13181 13118 13213 13218
+ 112 12799
+ 1095 13220
+ 127 12802
+ 12686 13222
= 13223 12720
= 13222 1
+ 112 12798
+ 1 13226
+ 127 12801
+ 5 13228
= 13229 8
= 13228 1
+ 112 5346
+ 12667 13232
+ 127 1209
+ 12684 13234
= 13235 12704
= 128 11616
spec 15 112 1777
spec 13237 5346 13238
refl 13233
law 13240
subst 13236 13232 13171 13239 13241
+ 127 12704
+ 12684 128
= 13243 13244
+ 278 8
+ 5 3136
= 13246 13247
all 13248
spec 34 112 1777
spec 13249 12667 13250
spec 13245 5346 13251
subst 13231 13233 13172 13242 13252
refl 13227
law 13254
subst 13230 13226 13172 13253 13255
+ 127 8
+ 5 128
= 13257 13258
spec 13249 1 13250
spec 13259 12798 13260
subst 13225 13227 13173 13256 13261
refl 13221
law 13263
subst 13224 13220 13173 13262 13264
+ 13061 1
+ 12686 128
= 13266 13267
+ 6245 5
+ 13269 1
= 13270 13194
all 13271
spec 23 1095 1777
spec 13272 112 13273
spec 13268 12799 13274
subst 13170 13221 13174 13265 13275
subst 13170 13174 13118 13219 13276
refl 13166
law 13278
subst 13169 13165 13118 13277 13279
+ 13062 1
+ 12685 13266
= 13281 13282
spec 12729 12669 12730
spec 13283 12799 13284
subst 13115 13166 13119 13280 13285
subst 13115 13119 13068 13164 13286
refl 13111
law 13288
subst 13114 13110 13068 13287 13289
+ 13063 1
+ 17 13281
= 13291 13292
spec 12741 12670 12742
spec 13293 12799 13294
subst 13065 13111 13069 13290 13295
subst 13065 13069 12674 13109 13296
+ 12671 11456
+ 13063 12658
= 13299 13291
= 12658 1
* 12791 1
* 12795 5
= 13303 1
* 12790 1
+ 55 13305
* 12794 5
+ 234 13307
= 13308 1
+ 1 13305
+ 5 13307
= 13311 8
= 13307 1
* 12666 1
+ 13314 1591
* 12683 5
* 255 5
+ 13316 13317
= 13318 1
+ 12667 1591
+ 12684 13317
= 13321 12704
= 3811 1594
spec 66 278 1777
spec 13323 1 13324
refl 13320
law 13326
subst 13322 1591 5346 13325 13327
+ 1 13317
= 13318 13329
= 13316 1
* 127 5346
* 278 1209
= 13333 1
* 5324 278
* 1095 1
* 5 1591
= 13336 13337
spec 86 1 1777
spec 85 127 13339
spec 13338 278 13340
* 127 1
* 13342 278
* 278 5
* 13344 255
= 13345 1594
= 1591 5346
spec 66 127 1777
spec 13347 1 13348
refl 13343
law 13350
subst 13346 13342 5324 13349 13351
= 1 13345
* 13344 1
* 278 59
= 13354 13355
* 13317 1
* 255 59
= 13357 13358
all 13359
spec 86 127 1777
spec 13360 1 13361
spec 13356 278 13362
subst 13353 13343 13332 13363 13351
subst 13334 13343 13335 13352 13364
subst 13334 13335 12667 13341 13365
* 127 1591
* 278 13317
= 13368 1591
refl 13367
law 13370
subst 13369 1591 5346 13325 13371
* 12683 1
* 278 3811
= 13373 13374
spec 13360 278 13361
spec 13375 1 13376
subst 13331 13367 13332 13372 13377
subst 13331 13332 12667 13366 13378
refl 13315
law 13380
subst 13330 13314 12667 13379 13381
subst 13319 13320 12798 13328 13382
* 12794 1
+ 13373 3811
= 13384 13385
* 12955 1
* 12723 1
+ 13388 59
= 13387 13389
all 13390
spec 80 12666 1777
spec 13391 278 13392
spec 13386 1 13393
subst 13313 13315 12798 13383 13394
refl 13310
law 13396
subst 13312 13305 12798 13395 13397
+ 1 13307
= 13308 13399
spec 56 1 1777
refl 13306
law 13402
subst 13400 55 1 13401 13403
subst 13309 13310 12799 13398 13404
* 12795 1
+ 55 13384
= 13406 13407
spec 13005 12790 13006
spec 13408 1 13409
subst 13304 13306 12799 13405 13410
= 12658 64
subst 13412 9293 12791 13044 12661
subst 13301 13302 12799 13411 13413
refl 13298
law 13415
subst 13300 11456 12799 13414 13416
+ 1 12658
= 12664 13418
= 12655 1
= 12655 11616
= 12654 1
= 12654 70
refl 12648
law 13424
subst 13423 9293 12791 13044 13425
subst 13422 12825 12678 12871 13426
refl 12649
law 13428
subst 13421 12648 12678 13427 13429
subst 13420 12707 12671 12745 13430
+ 12649 11456
refl 13432
law 13433
subst 13419 12649 12671 13431 13434
subst 12665 13298 13060 13417 13435
subst 12665 13060 12674 13297 13436
subst 12665 12674 12642 13059 13437
subst 12657 11456 17 12663 13438
subst 12647 12649 255 12653 13439
mp 12643 12644 13440
intro 13441
mp 12640 1777 13442
intro 13443
gen 13444
mp 12634 1777 13445
intro 13446
dne 13447
mp 12631 1777 13448
intro 13449
gen 13450
mp 608 12626 13451
intro 13452
dne 13453
mp 622 12620 13454
intro 13455
intro 13456
intro 13457
gen 13458
gen 13459
gen 13460
gen 13461
gen 13462
mp 632 12613 13463
intro 13464
* 127 112
+ 13466 17
* 794 13467
+ 112 13468
= 13469 1
* 1 7166
* 17 112
* 1 13472
* 112 112
* 17 13474
* 1 13475
+ 17 13472
+ 5 13477
+ 13476 13478
+ 13473 13479
+ 13471 13480
+ 64 13481
* 5 13467
+ 13483 112
* 13484 702
+ 13485 17
= 1 13486
= 13486 1
+ 13476 13477
+ 13473 13489
+ 13471 13490
+ 64 13491
+ 13492 5
* 5 17
* 5 6374
* 112 127
* 5 13496
* 127 127
* 112 13498
* 5 13499
+ 112 13496
+ 13500 13501
+ 13497 13502
+ 13495 13503
+ 13494 13504
+ 13505 17
= 13506 1
+ 13491 5
+ 64 13508
+ 13504 17
+ 13494 13510
+ 13494 1
= 13511 13512
= 13510 1
+ 13490 5
+ 13471 13515
+ 13503 17
+ 13495 13517
+ 13495 1
= 13518 13519
= 13517 1
+ 13489 5
+ 13473 13522
+ 13502 17
+ 13497 13524
+ 13497 1
= 13525 13526
= 13524 1
+ 13477 5
+ 13476 13529
+ 13501 17
+ 13500 13531
+ 13500 1
= 13532 13533
= 13531 1
+ 5 13472
+ 17 13536
+ 112 25
+ 17 113
= 13538 13539
all 13259
spec 34 17 1777
spec 13541 5 13542
spec 13540 13472 13543
+ 13472 5
+ 17 13545
+ 13496 17
+ 112 13547
= 13548 113
+ 13496 1
+ 1 13496
= 13550 13551
spec 15 13472 1777
spec 13552 5 13553
refl 13546
law 13555
subst 13549 13545 13536 13554 13556
+ 13501 1
+ 112 13550
= 13558 13559
+ 10439 1
= 13561 13257
all 13562
spec 23 17 1777
spec 13563 13472 13564
spec 13560 5 13565
subst 13535 13546 13537 13557 13566
subst 13535 13537 13478 13544 13567
refl 13530
law 13569
subst 13534 13529 13478 13568 13570
+ 13502 1
+ 13500 13558
= 13572 13573
* 278 278
* 127 13575
* 17 13576
+ 13577 5
+ 13578 1
+ 13577 8
= 13579 13580
all 13581
spec 23 13476 1777
spec 13582 13477 13583
spec 13574 5 13584
subst 13528 13530 13479 13571 13585
refl 13523
law 13587
subst 13527 13522 13479 13586 13588
+ 13503 1
+ 13497 13572
= 13590 13591
* 17 12666
+ 13593 5
+ 13594 1
+ 13593 8
= 13595 13596
all 13597
spec 23 13473 1777
spec 13598 13489 13599
spec 13592 5 13600
subst 13521 13523 13480 13589 13601
refl 13516
law 13603
subst 13520 13515 13480 13602 13604
+ 13504 1
+ 13495 13590
= 13606 13607
* 17 1169
+ 13609 5
+ 13610 1
+ 13609 8
= 13611 13612
all 13613
spec 23 13471 1777
spec 13614 13490 13615
spec 13608 5 13616
subst 13514 13516 13481 13605 13617
refl 13509
law 13619
subst 13513 13508 13481 13618 13620
+ 13505 1
+ 13494 13606
= 13622 13623
+ 13545 1
+ 13472 8
= 13625 13626
all 13627
spec 23 64 1777
spec 13628 13491 13629
spec 13624 5 13630
subst 13507 13509 13482 13621 13631
= 13486 42
= 13485 1
+ 13473 17
+ 64 13635
+ 51 112
* 13636 13637
+ 13497 112
+ 13494 13639
* 13640 12984
= 13641 1
+ 64 13471
+ 13643 13490
+ 13494 13495
+ 13645 1
+ 13494 13519
= 13646 13647
spec 13628 13471 13629
spec 13648 13490 13649
* 64 13637
* 13635 13637
+ 13651 13652
* 13494 12984
* 13639 12984
+ 13654 13655
= 13656 1
+ 13643 13652
+ 13645 13655
= 13659 13646
= 13655 1
+ 13473 13476
+ 13662 13477
+ 13497 13500
+ 13664 1
+ 13497 13533
= 13665 13666
spec 13598 13476 13599
spec 13667 13477 13668
* 13473 13637
* 17 13637
+ 13670 13671
* 13497 12984
* 112 12984
+ 13673 13674
= 13675 1
+ 13662 13671
+ 13664 13674
= 13678 13665
= 13674 1
+ 12838 13472
* 112 51
+ 13682 13496
= 13683 13551
spec 53 17 1777
refl 13681
law 13686
subst 13684 12838 17 13685 13687
* 112 233
+ 13682 386
= 13689 13690
* 127 8
+ 3222 13342
= 13692 13693
all 13694
spec 74 17 1777
spec 13695 51 13696
spec 13691 112 13697
subst 13680 13681 13477 13688 13698
refl 13677
law 13700
subst 13679 13671 13477 13699 13701
+ 1 13674
= 13675 13703
= 13673 1
* 13473 51
* 13473 112
+ 13706 13707
* 13497 51
* 13497 127
+ 13709 13710
= 13711 1
+ 13473 13707
+ 13497 13710
= 13714 13526
= 13710 1
* 13472 112
* 1 13717
* 13496 127
* 5 13719
= 13720 59
* 13496 1
* 112 13342
= 13722 13723
* 3222 1
* 127 59
= 13725 13726
all 13727
spec 86 17 1777
spec 13728 112 13729
spec 13724 112 13730
refl 13718
law 13732
subst 13721 13717 13475 13731 13733
* 13497 1
* 5 13722
= 13735 13736
spec 85 13472 13339
spec 13737 112 13738
subst 13716 13718 13476 13734 13739
refl 13713
law 13741
subst 13715 13707 13476 13740 13742
+ 1 13710
= 13711 13744
spec 53 13473 1777
refl 13708
law 13747
subst 13745 13706 13473 13746 13748
subst 13712 13713 13662 13743 13749
* 13497 233
+ 13709 13735
= 13751 13752
* 13593 8
* 13593 5
* 13593 1
+ 13755 13756
= 13754 13757
all 13758
spec 74 13473 1777
spec 13759 51 13760
spec 13753 112 13761
subst 13705 13708 13662 13750 13762
refl 13672
law 13764
subst 13704 13670 13662 13763 13765
subst 13676 13677 13663 13702 13766
* 13639 1
+ 13735 386
= 13768 13769
* 13594 1
+ 13756 59
= 13771 13772
all 13773
spec 80 13473 1777
spec 13774 17 13775
spec 13770 13637 13776
subst 13661 13672 13663 13767 13777
subst 13661 13663 13490 13669 13778
refl 13658
law 13780
subst 13660 13652 13490 13779 13781
+ 1 13655
= 13656 13783
= 13654 1
* 64 51
* 64 112
+ 13786 13787
* 13494 51
* 13494 127
+ 13789 13790
= 13791 1
+ 64 13787
+ 13494 13790
= 13794 13512
* 13494 1
* 5 70
= 13796 13797
spec 85 5 13339
spec 13798 112 13799
refl 13793
law 13801
subst 13795 13787 13471 13800 13802
+ 1 13790
= 13791 13804
spec 53 64 1777
refl 13788
law 13807
subst 13805 13786 64 13806 13808
subst 13792 13793 13643 13803 13809
* 13494 233
+ 13789 13796
= 13811 13812
* 13472 8
* 13472 5
* 13472 1
+ 13815 13816
= 13814 13817
all 13818
spec 74 64 1777
spec 13819 51 13820
spec 13813 112 13821
subst 13785 13788 13643 13810 13822
refl 13653
law 13824
subst 13784 13651 13643 13823 13825
subst 13657 13658 13644 13782 13826
* 13640 1
+ 13796 13768
= 13828 13829
* 13545 1
+ 13816 59
= 13831 13832
all 13833
spec 80 64 1777
spec 13834 13635 13835
spec 13830 13637 13836
subst 13642 13653 13644 13827 13837
subst 13642 13644 13492 13650 13838
* 13636 249
* 13640 702
= 13841 13828
= 702 1
+ 112 51
spec 13237 51 13238
= 1 13013
= 13013 1
+ 112 0
s 13848
= 13020 193
add0 112
law 13851
refl 13849
law 13853
subst 13850 13848 112 13852 13854
addS 112 0
law 13856
subst 13847 13849 249 13855 13857
refl 13844
law 13859
subst 13846 13844 249 13858 13860
subst 13843 13844 13637 13845 13861
refl 13840
law 13863
subst 13842 249 13637 13862 13864
* 1 702
= 13485 13866
= 13484 1
+ 64 13473
+ 13869 17
+ 13494 13497
+ 13871 1
+ 13494 13526
= 13872 13873
spec 13628 13473 13629
spec 13874 17 13875
= 13484 10616
= 13483 1
* 1 13536
* 5 25
+ 13494 59
= 13880 13881
spec 73 5 12889
spec 13882 13472 13883
= 13483 59
= 13467 1
= 13467 42
= 13342 5324
spec 66 112 1777
spec 13888 17 13889
refl 589
law 13891
subst 13887 495 13472 13890 13892
subst 13886 13545 13536 13554 13893
refl 592
law 13895
subst 13885 589 13536 13894 13896
subst 13878 13879 13869 13884 13897
refl 593
law 13899
subst 13877 592 13869 13898 13900
subst 13868 13870 13636 13876 13901
refl 594
law 13903
subst 13867 593 13636 13902 13904
subst 13634 13840 13638 13865 13905
subst 13634 13638 13492 13839 13906
refl 595
law 13908
subst 13633 594 13492 13907 13909
subst 13488 13493 13482 13632 13910
subst 13487 595 13482 13911 13909
+ 13476 13536
+ 13473 13913
+ 13471 13914
+ 64 13915
+ 17 13916
+ 17 13496
+ 13500 13918
+ 13497 13919
+ 13495 13920
+ 13494 13921
+ 112 13922
= 13923 1
+ 17 13915
+ 64 13925
+ 112 13921
+ 13494 13927
= 13928 13512
= 13927 1
+ 17 13914
+ 13471 13931
+ 112 13920
+ 13495 13933
= 13934 13519
= 13933 1
+ 17 13913
+ 13473 13937
+ 112 13919
+ 13497 13939
= 13940 13526
= 13939 1
+ 13476 13537
+ 112 13918
+ 13500 13944
= 13945 13533
refl 13943
law 13947
subst 13946 13537 13478 13544 13948
+ 112 13533
+ 13500 113
= 13950 13951
spec 13541 13476 13542
spec 13952 13536 13953
subst 13942 13943 13479 13949 13954
refl 13938
law 13956
subst 13941 13937 13479 13955 13957
+ 112 13526
+ 13497 113
= 13959 13960
spec 13541 13473 13542
spec 13961 13913 13962
subst 13936 13938 13480 13958 13963
refl 13932
law 13965
subst 13935 13931 13480 13964 13966
+ 112 13519
+ 13495 113
= 13968 13969
spec 13541 13471 13542
spec 13970 13914 13971
subst 13930 13932 13481 13967 13972
refl 13926
law 13974
subst 13929 13925 13481 13973 13975
+ 112 13512
+ 13494 113
= 13977 13978
spec 13541 64 13542
spec 13979 13915 13980
subst 13924 13926 13482 13976 13981
= 13469 113
= 13468 1
+ 1 1428
+ 51 13985
* 13986 13536
+ 5 7107
+ 51 13988
* 13989 13918
= 13990 1
+ 13471 13662
+ 64 13992
+ 13536 13993
+ 13495 13664
+ 13494 13995
+ 13918 13996
= 13997 1
+ 13476 13472
+ 13473 13999
+ 13471 14000
+ 64 14001
+ 5 14002
+ 13500 13496
+ 13497 14004
+ 13495 14005
+ 13494 14006
+ 17 14007
= 14008 1
+ 5 14001
+ 64 14010
+ 17 14006
+ 13494 14012
= 14013 13512
= 14012 1
+ 5 14000
+ 13471 14016
+ 17 14005
+ 13495 14018
= 14019 13519
= 14018 1
+ 5 13999
+ 13473 14022
+ 17 14004
+ 13497 14024
= 14025 13526
+ 17 13533
+ 13500 25
= 14027 14028
spec 13091 13476 13092
spec 14029 13472 14030
refl 14023
law 14032
subst 14026 14022 13913 14031 14033
+ 17 13526
+ 13497 25
= 14035 14036
spec 13091 13473 13092
spec 14037 13999 14038
subst 14021 14023 13914 14034 14039
refl 14017
law 14041
subst 14020 14016 13914 14040 14042
+ 17 13519
+ 13495 25
= 14044 14045
spec 13091 13471 13092
spec 14046 14000 14047
subst 14015 14017 13915 14043 14048
refl 14011
law 14050
subst 14014 14010 13915 14049 14051
+ 17 13512
+ 13494 25
= 14053 14054
spec 13091 64 13092
spec 14055 14001 14056
subst 14009 14011 13916 14052 14057
+ 13472 13993
+ 5 14059
+ 13496 13996
+ 17 14061
= 14062 25
= 14061 1
+ 13472 13992
+ 64 14065
+ 13496 13995
+ 13494 14067
= 14068 13512
= 14067 1
+ 13472 13662
+ 13471 14071
+ 13496 13664
+ 13495 14073
= 14074 13519
= 14073 1
+ 13472 13476
+ 13473 14077
+ 13496 13500
+ 13497 14079
= 14080 13526
spec 13552 13476 13553
refl 14078
law 14083
subst 14081 14077 13999 14082 14084
+ 13496 13526
+ 13497 13550
= 14086 14087
+ 12666 8
+ 12666 1
+ 5 14090
= 14089 14091
all 14092
spec 34 13472 1777
spec 14093 13473 14094
spec 14088 13476 14095
subst 14076 14078 14000 14085 14096
refl 14072
law 14098
subst 14075 14071 14000 14097 14099
+ 13496 13519
+ 13495 13550
= 14101 14102
spec 14093 13471 14094
spec 14103 13662 14104
subst 14070 14072 14001 14100 14105
refl 14066
law 14107
subst 14069 14065 14001 14106 14108
+ 13496 13512
+ 13494 13550
= 14110 14111
spec 14093 64 14094
spec 14112 13992 14113
subst 14064 14066 14002 14109 14114
refl 14060
law 14116
subst 14063 14059 14002 14115 14117
+ 13918 1
+ 17 13550
= 14119 14120
spec 12741 13472 12742
spec 14121 13993 14122
subst 13998 14060 14003 14118 14123
subst 13998 14003 13916 14058 14124
* 51 13536
* 13985 13536
+ 14126 14127
* 51 13918
* 13988 13918
+ 14129 14130
= 14131 1
+ 13536 14127
+ 13918 14130
= 14134 14119
= 14130 1
+ 13471 13476
+ 13869 14137
+ 13495 13500
+ 13871 14139
= 14140 1
+ 13473 14137
+ 64 14142
+ 13497 14139
+ 13494 14144
= 14145 13512
+ 13497 13519
+ 13495 13526
= 14147 14148
+ 13593 1
+ 5 14150
= 13596 14151
all 14152
spec 34 13473 1777
spec 14153 13471 14154
spec 14149 13476 14155
refl 14143
law 14157
subst 14146 14142 13992 14156 14158
spec 13874 14137 13875
subst 14141 14143 13993 14159 14160
* 1428 13536
+ 13879 14162
* 5 13918
* 7107 13918
+ 14164 14165
= 14166 1
+ 13869 14162
+ 13871 14165
= 14169 13872
= 14165 1
* 1428 5
* 1428 13472
+ 14172 14173
* 7107 17
* 7107 13496
+ 14175 14176
= 14177 1
+ 13471 14173
+ 13495 14176
= 14180 13519
= 14176 1
* 112 13472
* 1 14183
* 127 13496
* 5 14185
= 14186 59
= 14185 1
* 495 112
* 13466 127
= 14190 5324
refl 14189
law 14192
subst 14191 495 13472 13890 14193
= 1 14190
* 13466 1
* 127 386
= 14196 14197
all 13356
spec 86 112 1777
spec 14199 17 14200
spec 14198 112 14201
subst 14195 14189 14183 14202 14193
subst 14188 14189 13717 14194 14203
subst 14188 13717 13475 13731 14204
refl 14184
law 14206
subst 14187 14183 13475 14205 14207
* 7107 1
* 5 13342
= 14209 14210
spec 85 112 13339
spec 14211 13472 14212
subst 14182 14184 13476 14208 14213
refl 14179
law 14215
subst 14181 14173 13476 14214 14216
+ 1 14176
= 14177 14218
= 14175 1
* 1 148
* 5 146
= 14222 59
spec 13888 5 13889
refl 14221
law 14225
subst 14223 148 7166 14224 14226
spec 14211 5 14212
subst 14220 14221 13471 14227 14228
refl 14174
law 14230
subst 14219 14172 13471 14229 14231
subst 14178 14179 14137 14217 14232
* 7107 25
+ 14175 14209
= 14234 14235
* 17 278
* 14237 8
* 14237 5
* 14237 1
+ 14239 14240
= 14238 14241
all 14242
spec 74 1428 1777
spec 14243 5 14244
spec 14236 13472 14245
subst 14171 14174 14137 14233 14246
refl 14168
law 14248
subst 14170 14162 14137 14247 14249
+ 1 14165
= 14166 14251
refl 14163
law 14253
subst 14252 13879 13869 13884 14254
subst 14167 14168 14138 14250 14255
* 13988 1
+ 59 14209
= 14257 14258
spec 79 1428 12915
spec 14259 13536 14260
subst 14136 14163 14138 14256 14261
subst 14136 14138 13993 14161 14262
refl 14133
law 14264
subst 14135 14127 13993 14263 14265
+ 1 14130
= 14131 14267
= 14129 1
* 51 13472
+ 234 14270
* 51 13496
+ 5447 14272
= 14273 1
+ 5 14270
+ 17 14272
= 14276 25
spec 56 13472 1777
refl 14275
law 14279
subst 14277 14270 13472 14278 14280
+ 1 14272
= 14273 14282
spec 56 5 1777
refl 14271
law 14285
subst 14283 234 5 14284 14286
subst 14274 14275 13536 14281 14287
* 51 25
+ 5447 55
= 14289 14290
* 51 8
+ 234 55
= 14292 14293
all 14294
spec 74 51 1777
spec 14295 5 14296
spec 14291 13472 14297
subst 14269 14271 13536 14288 14298
refl 14128
law 14300
subst 14268 14126 13536 14299 14301
subst 14132 14133 13994 14266 14302
* 13989 1
+ 55 14257
= 14304 14305
spec 13005 13985 13006
spec 14306 13536 14307
subst 13991 14128 13994 14303 14308
subst 13991 13994 13916 14125 14309
* 13986 589
* 13989 13467
= 14312 14304
refl 14311
law 14314
subst 14313 589 13536 13894 14315
* 1 13467
= 13468 14317
= 794 1
+ 13985 51
+ 13988 51
= 14321 1
+ 51 1428
+ 1 14323
+ 5 233
+ 51 8
= 14325 14326
spec 34 1 1777
spec 33 51 14328
spec 14327 1428 14329
+ 1428 51
+ 1 14331
+ 7107 51
+ 5 14333
= 14334 8
+ 7107 1
+ 1 7107
= 14336 14337
spec 15 1428 1777
spec 14338 51 14339
refl 14332
law 14341
subst 14335 14331 14323 14340 14342
+ 13988 1
+ 5 14336
= 14344 14345
spec 22 1428 12784
spec 14346 51 14347
subst 14322 14332 14324 14343 14348
subst 14322 14324 13986 14330 14349
s 13985
= 1 14321
+ 13985 0
s 14353
+ 13988 0
s 14355
= 14356 193
add0 13985
law 14358
refl 14354
law 14360
subst 14357 14353 13985 14359 14361
addS 13985 0
law 14363
subst 14322 14354 14351 14362 14364
refl 14320
law 14366
subst 14352 14320 14351 14365 14367
= 794 193
= 709 1
* 13637 1
* 12984 5
= 14372 1
+ 55 386
+ 234 3222
= 14375 1
+ 1 386
+ 5 3222
= 14378 8
spec 13888 1 13889
refl 14377
law 14381
subst 14379 386 1428 14380 14382
+ 1 3222
= 14375 14384
refl 14374
law 14386
subst 14385 55 1 13401 14387
subst 14376 14377 13985 14383 14388
* 12984 1
+ 55 13342
= 14390 14391
spec 13005 112 13006
spec 14392 1 14393
subst 14373 14374 13985 14389 14394
= 709 64
refl 435
law 14397
subst 14396 249 13637 13862 14398
subst 14370 14371 13985 14395 14399
refl 588
law 14401
subst 14369 435 13985 14400 14402
subst 14319 14351 14320 14368 14403
subst 14319 14320 13986 14350 14404
refl 590
law 14406
subst 14318 588 13986 14405 14407
subst 13984 14311 13987 14316 14408
subst 13984 13987 13916 14310 14409
refl 591
law 14411
subst 13983 590 13916 14410 14412
subst 13470 13917 13482 13982 14413
subst 13470 13482 595 13912 14414
gen 14415
gen 14416
gen 14417
gen 14418
mp 600 13465 14419
intro 14420
imp 569 12208
all 14422
imp 14423 89
all 14424
imp 14425 89
imp 204 14426
all 14427
spec 14427 1 1777
spec 92 1 1777
mp 92 14429 14430
intro 14431
imp 434 12208
all 14433
imp 14434 89
all 14435
imp 14436 89
imp 525 14437
imp 14427 14438
all 14439
= 7 0
imp 14441 89
all 14442
imp 14443 89
imp 14444 578
all 14445
imp 14446 89
all 14447
imp 14448 89
imp 97 14449
ind 14427
* 6 112
s 14452
* 14453 1
* 450 0
s 14455
= 14454 14456
imp 14457 89
all 14458
imp 14459 89
imp 14444 14460
all 14461
spec 14447 0 1777
spec 181 1 1777
imp 97 186
imp 1094 14465
= 250 17
imp 14467 89
all 14468
imp 14469 89
imp 108 5563
imp 14470 14471
all 14472
spec 125 193 1777
spec 14473 0 14474
spec 14466 1 14475
mp 14444 14476 1777
spec 97 1 1777
mp 97 14477 14478
mp 180 14464 14479
intro 14480
dne 14481
intro 14482
gen 14483
mp 14462 14463 14484
intro 14485
intro 14486
mp 14450 14451 14487
spec 11415 5 11416
mp 102 14489 11418
mp 525 14490 1777
mp 204 1777 14491
= 7 702
imp 14493 89
all 14494
imp 14495 89
* 10913 17
s 14497
= 12218 14498
imp 14499 89
all 14500
imp 14501 89
imp 14496 14502
all 14503
imp 14504 89
all 14505
imp 14506 89
* 530 5
= 14508 12429
imp 14509 89
all 14510
imp 14511 89
imp 14512 89
all 14513
= 113 112
imp 14515 89
all 14516
imp 14517 89
* 656 5
= 14519 12440
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
all 14524
imp 14525 89
imp 12201 14526
imp 12368 14527
imp 10911 14528
imp 10904 14529
imp 3149 10961
imp 377 14531
all 14532
* 813 5
s 12465
= 14534 14535
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
imp 525 14542
imp 11042 14543
imp 14533 14544
imp 10957 14545
all 14546
= 233 262
imp 14548 89
all 14549
imp 14550 89
= 59 290
imp 14552 89
all 14553
imp 14554 89
imp 510 14555
imp 377 14556
all 14557
* 845 5
* 4431 1
s 14560
= 14559 14561
imp 14562 89
all 14563
imp 14564 89
imp 14565 89
all 14566
imp 14567 89
imp 525 14568
imp 521 14569
imp 14558 14570
imp 14551 14571
all 14572
all 14573
spec 546 112 1777
spec 14574 17 14575
spec 14547 17 14576
spec 14530 5 14577
mp 506 14578 1777
mp 517 14579 1777
spec 92 17 1777
mp 14518 14580 14581
mp 866 14582 1777
= 7 704
imp 14584 89
all 14585
imp 14586 89
* 12551 17
s 14588
= 12581 14589
imp 14590 89
all 14591
imp 14592 89
imp 14587 14593
all 14594
imp 14595 89
all 14596
imp 14597 89
= 7 933
imp 14599 89
all 14600
imp 14601 89
* 11168 1
* 11199 17
s 14604
= 14603 14605
imp 14606 89
all 14607
imp 14608 89
imp 14602 14609
all 14610
imp 14611 89
all 14612
imp 14613 89
* 127 14589
+ 14615 17
* 12551 14616
s 14617
= 12581 14618
imp 14619 89
all 14620
imp 14621 89
imp 14587 14622
all 14623
* 17 12429
+ 14625 1
spec 14612 14626 1777
* 845 1
= 14628 5
imp 14629 89
all 14630
imp 14631 89
s 12658
* 12267 14633
* 112 14633
+ 14635 5
* 10913 14636
s 14637
= 1 14618
* 12551 1
s 14640
* 127 14641
+ 14642 1
* 12551 14643
s 14644
* 12553 14641
= 14645 14646
* 11199 1
s 14648
* 5 14649
+ 14650 1
* 11199 14651
s 14652
* 11199 5
s 14654
* 14655 14649
= 14653 14656
all 14657
spec 557 10913 1777
spec 14658 112 14659
spec 14647 5 14660
refl 14638
law 14662
subst 14639 14638 14634 14661 14663
= 1 127
imp 14665 89
* 12553 14589
= 12581 14667
imp 14668 89
all 14669
imp 14670 89
* 11199 278
s 14672
= 14628 14673
imp 14674 89
all 14675
imp 14676 89
* 14673 5
= 14628 14678
imp 14679 89
all 14680
imp 14681 89
imp 14677 14682
= 12510 17
imp 14684 89
all 14685
imp 14686 89
= 12510 69
imp 14688 89
all 14689
imp 14690 89
imp 14687 14691
all 14692
* 193 255
s 14694
spec 397 14695 1777
spec 14693 12267 14696
spec 14683 14633 14697
= 7 278
imp 14699 89
all 14700
imp 14701 89
= 14603 14673
imp 14703 89
all 14704
imp 14705 89
imp 12580 14706
spec 14707 1 1777
spec 209 127 12153
spec 400 1 1777
spec 399 127 14710
mp 14587 14711 1777
mp 10371 14709 14712
mp 14666 14713 1777
mp 14702 14708 14714
mp 12585 14698 14715
mp 14671 1777 14716
intro 14717
* 11199 112
s 14719
* 14673 14720
= 14603 14721
imp 14722 89
all 14723
imp 14724 89
subst 11634 1 127 1777 11756
* 933 290
s 14727
* 14728 1
= 14729 5
imp 14730 89
all 14731
imp 14732 89
* 14633 12267
= 1 14667
* 12553 1
* 1 12553
= 14736 14737
spec 66 12267 1777
spec 14738 14633 14739
refl 14634
law 14741
subst 14735 14634 14734 14740 14742
* 10231 1
= 14744 14589
imp 14745 89
all 14746
imp 14747 89
= 14729 14720
imp 14749 89
all 14750
imp 14751 89
* 14720 5
= 14729 14753
imp 14754 89
all 14755
imp 14756 89
imp 14752 14757
* 935 288
s 14759
* 14760 1
= 14761 17
imp 14762 89
all 14763
imp 14764 89
= 14761 69
imp 14766 89
all 14767
imp 14768 89
imp 14765 14769
all 14770
spec 397 10202 1777
spec 14771 14633 14772
spec 14758 12267 14773
* 10202 17
= 14775 14633
spec 14746 17 1777
mp 14776 14777 1777
intro 14778
mp 14748 14774 14779
subst 14733 14734 14634 14743 14780
subst 14725 127 1 14726 14781
mp 14671 1777 14782
intro 14783
mp 14666 14718 14784
intro 14785
dne 14786
subst 14632 14634 14638 14664 14787
intro 14788
gen 14789
mp 14624 14627 14790
intro 14791
mp 14614 1777 14792
intro 14793
gen 14794
mp 14511 1777 14795
intro 14796
dne 14797
mp 14598 1777 14798
intro 14799
gen 14800
mp 14514 14583 14801
intro 14802
dne 14803
mp 14507 1777 14804
intro 14805
gen 14806
mp 14425 14492 14807
intro 14808
dne 14809
intro 14810
intro 14811
gen 14812
mp 14440 14488 14813
mp 14428 14432 14814
intro 14815
intro 14816
gen 14817
gen 14818
mp 587 14421 14819
intro 14820
s 148
* 17 14822
+ 14823 5
* 112 14824
s 14825
= 14826 1
* 17 17
* 5 14828
* 1 14829
+ 6198 13494
+ 14830 14831
+ 51 14832
s 495
* 14834 14822
= 1 14835
= 14835 1
+ 51 13494
+ 51 6198
* 14838 14839
+ 51 13472
+ 51 7166
* 14841 14842
= 14843 1
+ 14830 13494
+ 14839 14845
* 5 13475
+ 14847 13472
+ 14842 14848
= 14849 1
+ 6198 14845
+ 51 14851
+ 7166 14848
+ 51 14853
= 14854 233
+ 14847 1
+ 7166 14856
+ 7166 1
+ 14847 14858
= 14857 14859
+ 6374 8
+ 6374 1
+ 5 14862
= 14861 14863
all 14864
spec 34 6198 1777
spec 14865 14830 14866
spec 14860 13494 14867
refl 14852
law 14869
subst 14855 14851 14832 14868 14870
+ 14842 1
+ 51 14858
= 14872 14873
+ 13001 1
= 14875 14326
all 14876
spec 23 51 1777
spec 14877 6198 14878
spec 14874 14845 14879
subst 14850 14852 14833 14871 14880
* 51 14839
* 13494 14839
+ 14882 14883
* 51 14842
* 13472 14842
+ 14885 14886
= 14887 1
+ 14839 14883
+ 14842 14886
= 14890 14872
= 14886 1
+ 13494 14830
+ 13472 1
+ 1 13472
= 14894 14895
spec 15 13494 1777
spec 14896 14830 14897
* 13494 6198
+ 13789 14899
* 13472 51
* 13472 7166
+ 14901 14902
= 14903 1
+ 13494 14899
+ 13472 14902
= 14906 14894
= 14902 1
* 1 14828
* 5 14909
* 5 13474
* 17 14911
= 14912 1
* 64 14828
spec 13798 14828 13799
* 59 14828
* 69 13474
* 1 13474
= 14917 14918
= 70 6198
spec 66 5 1777
spec 14920 1 14921
refl 14916
law 14923
subst 14919 59 64 14922 14924
= 1 14917
* 148 1
* 112 59
= 14927 14928
all 14929
spec 86 5 1777
spec 14930 1 14931
spec 84 14828 14932
subst 14926 14916 14910 14933 14924
subst 14913 14916 14914 14925 14934
subst 14913 14914 14830 14915 14935
* 17 6198
* 5 14937
* 112 7166
* 17 14939
= 14940 70
= 14939 1
* 6198 17
* 7166 1
* 5 386
= 14944 14945
spec 85 17 13339
spec 14946 17 14947
* 70 17
* 148 112
= 14950 1428
= 386 1428
spec 66 17 1777
spec 14952 1 14953
refl 14949
law 14955
subst 14951 70 6198 14954 14956
= 1 14950
spec 13728 1 13729
spec 14929 17 14959
subst 14958 14949 14937 14960 14956
subst 14942 14949 14943 14957 14961
subst 14942 14943 14909 14948 14962
refl 14938
law 14964
subst 14941 14937 14909 14963 14965
* 17 386
= 13816 14967
spec 14930 17 14931
spec 14968 6198 14969
subst 14908 14938 14910 14966 14970
subst 14908 14910 14830 14936 14971
refl 14905
law 14973
subst 14907 14899 14830 14972 14974
+ 1 14902
= 14903 14976
spec 53 13494 1777
refl 14900
law 14979
subst 14977 13789 13494 14978 14980
subst 14904 14905 14893 14975 14981
* 13472 233
+ 14901 13816
= 14983 14984
* 13496 8
* 13496 5
+ 14987 13722
= 14986 14988
all 14989
spec 74 13494 1777
spec 14990 51 14991
spec 14985 6198 14992
subst 14892 14900 14893 14982 14993
subst 14892 14893 14845 14898 14994
refl 14889
law 14996
subst 14891 14883 14845 14995 14997
+ 1 14886
= 14887 14999
= 14885 1
* 51 6198
+ 7136 15002
* 51 7166
+ 7136 15004
= 15005 1
+ 51 15002
+ 51 15004
= 15008 233
spec 56 6198 1777
refl 15007
law 15011
subst 15009 15002 6198 15010 15012
+ 1 15004
= 15005 15014
refl 15003
law 15016
subst 15015 7136 51 7219 15017
subst 15006 15007 14839 15013 15018
* 51 233
+ 7136 55
= 15020 15021
spec 14295 51 14296
spec 15022 6198 15023
subst 15001 15003 14839 15019 15024
refl 14884
law 15026
subst 15000 14882 14839 15025 15027
subst 14888 14889 14846 14998 15028
* 14841 1
+ 55 13816
= 15030 15031
spec 13005 13494 13006
spec 15032 14839 15033
subst 14844 14884 14846 15029 15034
subst 14844 14846 14833 14881 15035
* 14838 548
* 14841 14822
= 15038 15030
= 14822 1
+ 6198 51
+ 1 7166
= 14858 15042
spec 15 6198 1777
spec 15043 51 15044
s 6198
+ 7166 51
= 1 15047
= 15047 1
+ 6198 0
s 15050
+ 7166 0
s 15052
= 15053 193
add0 6198
law 15055
refl 15051
law 15057
subst 15054 15050 6198 15056 15058
addS 6198 0
law 15060
subst 15049 15051 15046 15059 15061
refl 15041
law 15063
subst 15048 15041 15046 15062 15064
= 14822 193
refl 548
law 15067
subst 15066 70 6198 14954 15068
subst 15040 15046 15041 15065 15069
subst 15040 15041 14839 15045 15070
refl 15037
law 15072
subst 15039 548 14839 15071 15073
* 1 14822
= 14835 15075
= 14834 1
+ 13494 51
spec 14896 51 14897
s 13494
+ 13472 51
= 1 15081
= 15081 1
+ 13494 0
s 15084
+ 13472 0
s 15086
= 15087 193
add0 13494
law 15089
refl 15085
law 15091
subst 15088 15084 13494 15090 15092
addS 13494 0
law 15094
subst 15083 15085 15080 15093 15095
refl 15078
law 15097
subst 15082 15078 15080 15096 15098
= 14834 193
spec 14952 5 14953
refl 553
law 15102
subst 15100 69 13494 15101 15103
subst 15077 15080 15078 15099 15104
subst 15077 15078 14838 15079 15105
refl 554
law 15107
subst 15076 553 14838 15106 15108
subst 14837 15037 14840 15074 15109
subst 14837 14840 14833 15036 15110
subst 14836 554 14833 15111 15108
+ 14832 51
+ 7166 13472
+ 14847 15114
+ 15115 51
= 15116 1
+ 51 14831
+ 14830 15118
+ 14847 233
+ 51 14856
= 15120 15121
* 17 13499
+ 15123 8
+ 15123 1
+ 5 15125
= 15124 15126
all 15127
spec 34 14830 1777
spec 15128 51 15129
spec 15122 14831 15130
+ 14831 51
+ 14830 15132
+ 15114 51
+ 14847 15134
= 15135 14856
= 15134 1
+ 6198 14838
+ 7166 233
= 15139 14873
spec 14865 51 14866
spec 15140 13494 15141
+ 6198 15078
+ 7166 15081
= 15144 14858
refl 15143
law 15146
subst 15145 15078 14838 15079 15147
+ 15114 1
+ 7166 14894
= 15149 15150
+ 6374 5
+ 15152 1
= 15153 14861
all 15154
spec 23 6198 1777
spec 15155 13494 15156
spec 15151 51 15157
subst 15137 15143 15138 15148 15158
subst 15137 15138 15118 15142 15159
refl 15133
law 15161
subst 15136 15132 15118 15160 15162
+ 15115 1
+ 14847 15149
= 15164 15165
+ 15123 5
+ 15167 1
= 15168 15124
all 15169
spec 23 14830 1777
spec 15170 14831 15171
spec 15166 51 15172
subst 15117 15133 15119 15163 15173
subst 15117 15119 14833 15131 15174
s 14832
= 1 15116
+ 14832 0
s 15178
+ 15115 0
s 15180
= 15181 193
add0 14832
law 15183
refl 15179
law 15185
subst 15182 15178 14832 15184 15186
addS 14832 0
law 15188
subst 15117 15179 15176 15187 15189
refl 15113
law 15191
subst 15177 15113 15176 15190 15192
= 14826 193
= 14825 1
* 1 13494
+ 15196 5
+ 1 15197
* 17 15198
* 5 13472
+ 15200 17
+ 5 15201
* 112 15202
= 15203 1
* 17 15197
+ 70 15205
* 112 15201
+ 148 15207
= 15208 1
+ 6198 15205
+ 7166 15207
= 15211 14858
= 15207 1
* 17 15196
+ 15214 69
* 112 15200
+ 15216 495
= 15217 1
+ 14830 69
+ 14847 495
= 15220 14856
refl 15219
law 15222
subst 15221 69 13494 15101 15223
+ 1 495
= 15217 15225
= 15216 1
* 17 13494
* 1 15228
* 5 14183
= 15230 59
= 14183 1
* 13494 17
spec 14968 17 14969
* 69 17
= 14189 1428
refl 15235
law 15237
subst 15236 69 13494 15101 15238
= 1 14189
* 495 1
* 112 70
= 15241 15242
spec 13728 5 13729
spec 15243 17 15244
subst 15240 15235 15228 15245 15238
subst 15232 15235 15233 15239 15246
subst 15232 15233 14829 15234 15247
refl 15229
law 15249
subst 15231 15228 14829 15248 15250
* 6198 13494
spec 14946 13494 14947
* 70 13494
* 148 13472
= 15255 13473
refl 15254
law 15257
subst 15256 70 6198 14954 15258
= 1 15255
spec 14929 13494 14959
subst 15260 15254 15214 15261 15258
subst 15227 15254 15252 15259 15262
subst 15227 15252 15229 15253 15263
subst 15227 15229 14830 15251 15264
refl 15215
law 15266
subst 15226 15214 14830 15265 15267
subst 15218 15219 14845 15224 15268
+ 15200 1
* 112 15270
+ 15216 386
= 15271 15272
spec 13695 15196 13696
spec 15273 5 15274
subst 15213 15215 14845 15269 15275
refl 15210
law 15277
subst 15212 15205 14845 15276 15278
+ 1 15207
= 15208 15280
refl 15206
law 15282
subst 15281 70 6198 14954 15283
subst 15209 15210 14851 15279 15284
spec 13695 1 13696
spec 12851 15197 15286
subst 15204 15206 14851 15285 15287
subst 15204 14851 14832 14868 15288
= 14825 386
= 14824 1
+ 15197 1
+ 15201 5
= 15293 1
+ 15196 13
+ 15200 8
+ 5 15270
= 15296 15297
* 17 13496
+ 15299 8
+ 15299 1
+ 5 15301
= 15300 15302
all 15303
spec 34 15196 1777
spec 15304 1 15305
spec 15298 5 15306
+ 15196 8
+ 15200 18
= 15309 15270
refl 15308
law 15311
subst 15310 8 13 13049 15312
+ 15201 1
+ 15200 25
= 15314 15315
+ 15299 5
+ 15317 1
= 15318 15300
all 15319
spec 23 15196 1777
spec 15320 5 15321
spec 15316 1 15322
subst 15294 15308 15295 15313 15323
subst 15294 15295 15198 15307 15324
= 14824 13
= 14823 1
* 5 14839
* 17 14842
= 15329 1
+ 5 15196
spec 12179 15196 12180
* 5 6198
+ 12835 15333
* 17 7166
+ 12838 15335
= 15336 1
+ 5 15333
+ 17 15335
= 15339 25
= 15335 1
* 64 17
spec 13798 17 13799
* 59 17
* 69 112
= 15345 1428
refl 15344
law 15347
subst 15346 59 64 14922 15348
= 1 15345
spec 84 17 14932
subst 15350 15344 15333 15351 15348
subst 15341 15344 15342 15349 15352
subst 15341 15342 15196 15343 15353
refl 15338
law 15355
subst 15340 15333 15196 15354 15356
+ 1 15335
= 15336 15358
refl 15334
law 15360
subst 15359 12835 5 12861 15361
subst 15337 15338 15331 15357 15362
spec 12868 6198 12869
subst 15330 15334 15331 15363 15364
subst 15330 15331 15197 15332 15365
= 14823 70
refl 549
law 15368
subst 15367 548 14839 15071 15369
subst 15327 15328 15197 15366 15370
refl 550
law 15372
subst 15326 549 15197 15371 15373
subst 15291 15292 15198 15325 15374
refl 551
law 15376
subst 15290 550 15198 15375 15377
subst 15195 15199 14832 15289 15378
refl 552
law 15380
subst 15194 551 14832 15379 15381
subst 14827 15176 15113 15193 15382
subst 14827 15113 14833 15175 15383
subst 14827 14833 554 15112 15384
gen 15385
gen 15386
gen 15387
mp 558 14821 15388
intro 15389
* 257 5
* 10202 1
s 15392
= 15391 15393
imp 15394 89
all 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
= 58 278
imp 15401 89
all 15402
spec 10910 193 1777
spec 368 1 1777
mp 368 15404 15405
= 113 127
imp 15407 89
all 15408
imp 15409 89
imp 764 186
imp 10787 15411
spec 14473 17 14474
spec 15412 112 15413
+ 193 5
= 15415 17
spec 567 5 1777
+ 6 17
= 15418 1
+ 51 13
+ 168 5
= 1 15421
= 15421 1
+ 51 17
+ 15424 5
= 15425 1
+ 51 18
= 15427 233
refl 14326
law 15429
subst 15428 8 13 13049 15430
+ 15424 1
+ 51 25
= 15432 15433
spec 14877 5 14878
spec 15434 1 15435
subst 15426 14326 15420 15431 15436
= 15421 13
= 168 1
+ 5 51
spec 12179 51 12180
+ 17 51
= 1 15442
= 15442 1
+ 5 0
s 15445
+ 17 0
s 15447
= 15448 193
add0 5
law 15450
refl 15446
law 15452
subst 15449 15445 5 15451 15453
addS 5 0
law 15455
subst 15444 15446 6 15454 15456
refl 15440
law 15458
subst 15443 15440 6 15457 15459
subst 15439 15440 13001 15441 15460
refl 7
law 15462
subst 15438 6 13001 15461 15463
subst 15423 14875 15420 15437 15464
subst 15422 7 15420 15465 15463
+ 233 5
spec 14877 1 14878
spec 14876 5 15468
= 15418 42
= 6 1
spec 15 1 1777
spec 14 51 15472
= 1 15440
= 15440 1
s 7228
= 15446 193
add0 1
law 15478
refl 15476
law 15480
subst 15477 7228 1 15479 15481
addS 1 0
law 15483
subst 15475 15476 193 15482 15484
refl 7246
law 15486
subst 15474 7246 193 15485 15487
subst 15471 7246 233 15473 15488
refl 15415
law 15490
subst 15470 193 233 15489 15491
subst 15419 15467 15420 15469 15492
subst 15419 15420 7 15466 15493
subst 15419 7 17 1777 15494
mp 15416 15417 15495
intro 15496
mp 569 15414 15497
mp 15410 15498 1777
mp 12201 15406 15499
* 4542 5
s 14744
= 15501 15502
imp 15503 89
all 15504
imp 15505 89
imp 15506 89
all 15507
imp 15508 89
* 257 1
* 256 256
* 256 15511
s 15512
= 15510 15513
imp 15514 89
all 15515
= 233 256
imp 15517 89
all 15518
imp 15519 89
spec 493 526 1777
= 233 709
imp 15522 89
all 15523
imp 15524 89
imp 377 15525
imp 12376 15526
spec 384 168 1777
spec 15527 278 15528
mp 12372 15529 12407
mp 10957 15530 1777
mp 15520 15521 15531
* 4619 5
s 14729
= 15533 15534
imp 15535 89
all 15536
imp 15537 89
imp 15538 89
all 15539
imp 15540 89
* 702 17
* 702 4541
* 15542 15543
+ 15544 5
* 4542 15545
= 15546 15502
imp 15547 89
all 15548
imp 15549 89
* 249 5
* 249 256
* 15551 15552
+ 15553 1
spec 15539 15554 1777
* 257 15554
* 10202 15553
s 15557
= 15556 15558
spec 15548 15553 1777
= 15546 1
* 257 15553
+ 15562 15510
* 4542 15544
+ 15564 15501
= 15565 1
+ 15562 15513
* 4541 4541
* 4541 15568
s 15569
+ 15564 15570
= 15571 1
* 655 15553
s 15573
+ 15562 15574
* 8665 15544
s 15576
+ 15564 15577
= 15578 1
+ 257 655
* 15580 15553
s 15581
+ 4542 8665
* 15583 15544
s 15584
* 1 15544
s 15586
= 15585 15587
= 1 10231
= 10231 1
+ 249 168
* 15591 255
s 15592
+ 702 249
* 15594 262
s 15595
= 15596 1
+ 256 655
s 15598
= 1 15583
+ 4542 1
+ 4541 1
s 15602
= 15601 15603
spec 11 256 1777
spec 15604 655 15605
refl 15580
law 15607
subst 15600 15580 15599 15606 15608
= 15596 193
* 15594 1
+ 712 435
= 15611 15612
+ 704 5
* 15614 1
+ 11630 59
= 15615 15616
all 15617
spec 80 249 1777
spec 15618 168 15619
spec 15613 255 15620
refl 15593
law 15622
subst 15610 15592 15598 15621 15623
subst 15597 15599 15580 15609 15624
s 2259
= 10231 15626
+ 249 17
s 15628
= 1 15594
addS 249 17
law 15631
refl 15591
law 15633
subst 15630 15591 15629 15632 15634
= 704 193
+ 702 112
= 1 15637
refl 15628
law 15639
subst 15638 15628 127 1777 15640
refl 702
law 15642
subst 15636 127 15628 15641 15643
subst 13012 15629 15591 15635 15644
refl 10202
law 15646
subst 15627 702 15591 15645 15647
subst 15590 15593 15580 15625 15648
subst 15589 10202 15580 15649 15647
refl 15582
law 15651
subst 15588 15580 10202 15650 15652
+ 15562 15573
s 15654
+ 15564 15576
s 15656
= 15657 193
= 1 15584
* 15583 1
* 4542 1
* 8665 1
+ 15661 15662
= 15660 15663
+ 4619 5
* 15665 1
* 4619 1
+ 15667 59
= 15666 15668
all 15669
spec 80 257 1777
spec 15670 655 15671
spec 15664 15553 15672
refl 15581
law 15674
subst 15659 15581 15654 15673 15675
refl 15655
law 15677
subst 15658 15654 15581 15676 15678
addS 15562 15573
law 15680
subst 15579 15655 15582 15679 15681
subst 15579 15582 15558 15653 15682
+ 15564 193
= 15571 15684
= 1 15576
= 15576 1
* 168 15551
* 255 15552
* 15688 15689
* 262 15543
* 1 15691
= 15692 15569
* 249 15542
= 1 15694
= 15694 1
* 168 5
* 249 15697
* 249 17
* 702 15699
= 15700 712
refl 15698
law 15702
subst 15701 15697 255 1777 15703
+ 15200 7166
+ 13494 15705
+ 5 15706
= 1 15700
= 15700 1
+ 5 13494
* 13637 15710
* 12984 13477
= 15712 1
+ 15710 15705
+ 13477 1
+ 17 14894
= 15715 15716
spec 12741 13494 12742
spec 15717 15705 15718
* 51 15710
* 112 15710
+ 15720 15721
* 51 13477
* 127 13477
+ 15723 15724
= 15725 1
+ 15710 15721
+ 13477 15724
= 15728 15715
= 15724 1
+ 7166 15200
+ 1 6374
= 14862 15732
spec 15 7166 1777
spec 15733 15200 15734
* 112 13494
+ 148 15736
* 127 13472
+ 146 15738
= 15739 1
+ 7166 15736
+ 6374 15738
= 15742 14862
= 15738 1
* 5 495
* 17 13466
= 15746 70
refl 15745
law 15748
subst 15747 495 13472 13890 15749
* 7166 17
* 6374 1
* 17 13342
= 15752 15753
spec 14930 112 14931
spec 15754 17 15755
* 148 17
* 146 112
= 15758 1428
refl 15757
law 15760
subst 15759 148 7166 14224 15761
= 1 15758
* 146 1
* 127 70
= 15764 15765
spec 14199 5 14200
spec 15766 17 15767
subst 15763 15757 15736 15768 15761
subst 15744 15757 15751 15762 15769
subst 15744 15751 15745 15756 15770
subst 15744 15745 15200 15750 15771
refl 15741
law 15773
subst 15743 15736 15200 15772 15774
+ 1 15738
= 15739 15776
refl 15737
law 15778
subst 15777 148 7166 14224 15779
subst 15740 15741 15731 15775 15780
* 127 25
+ 146 13342
= 15782 15783
* 278 8
+ 13344 1591
= 15785 15786
all 15787
spec 74 112 1777
spec 15788 5 15789
spec 15784 13494 15790
subst 15730 15737 15731 15781 15791
subst 15730 15731 15705 15735 15792
refl 15727
law 15794
subst 15729 15721 15705 15793 15795
+ 1 15724
= 15725 15797
= 15723 1
* 51 13494
+ 234 15800
+ 5447 14270
= 15802 1
+ 5 15800
+ 17 14270
= 15805 25
spec 56 13494 1777
refl 15804
law 15808
subst 15806 15800 13494 15807 15809
+ 1 14270
= 15802 15811
refl 15801
law 15813
subst 15812 234 5 14284 15814
subst 15803 15804 15710 15810 15815
spec 14291 13494 14297
subst 15799 15801 15710 15816 15817
refl 15722
law 15819
subst 15798 15720 15710 15818 15820
subst 15726 15727 15714 15796 15821
spec 14392 15710 14393
subst 15713 15722 15714 15822 15823
subst 15713 15714 15707 15719 15824
* 13637 15697
* 12984 15699
= 15827 14390
= 15699 1
* 15424 5
* 13637 17
= 15831 1
+ 234 69
+ 5447 495
= 15834 1
+ 5 69
+ 17 495
= 15837 25
refl 15836
law 15839
subst 15838 69 13494 15101 15840
= 15834 15225
refl 15833
law 15843
subst 15842 234 5 14284 15844
subst 15835 15836 15710 15841 15845
= 14371 14374
spec 13005 17 13006
spec 15847 5 15848
subst 15832 15833 15710 15846 15849
= 15699 6198
= 249 1
spec 10617 51 10618
= 1 13844
= 13844 1
= 13849 193
add0 17
law 15857
refl 15448
law 15859
subst 15856 15447 17 15858 15860
addS 17 0
law 15862
subst 15855 15448 168 15861 15863
refl 15442
law 15865
subst 15854 15442 168 15864 15866
subst 15852 15442 15424 15853 15867
refl 15697
law 15869
subst 15851 168 15424 15868 15870
subst 15829 15830 15710 15850 15871
refl 15826
law 15873
subst 15828 15697 15710 15872 15874
* 1 15699
= 15700 15876
subst 15877 249 13637 13862 15703
subst 15709 15826 15711 15875 15878
subst 15709 15711 15707 15825 15879
subst 15708 15698 15707 15880 15703
+ 5 7166
* 15424 15882
+ 17 6374
* 13637 15884
= 15885 1
+ 13494 15200
+ 15882 15887
+ 13472 15299
+ 15884 15889
= 15890 1
+ 7166 15887
+ 5 15892
+ 6374 15889
+ 17 15894
= 15895 25
= 15894 1
+ 13494 15731
+ 6374 15299
+ 13472 15899
= 15900 14894
refl 15898
law 15902
subst 15901 15731 15705 15735 15903
+ 6374 14894
+ 13472 14862
= 15905 15906
+ 1169 8
+ 1169 1
+ 5 15909
= 15908 15910
all 15911
spec 34 7166 1777
spec 15912 13494 15913
spec 15907 15200 15914
subst 15897 15898 15706 15904 15915
refl 15893
law 15917
subst 15896 15892 15706 15916 15918
+ 15884 1
+ 17 14862
= 15920 15921
spec 12741 7166 12742
spec 15922 15887 15923
subst 15891 15893 15707 15919 15924
* 51 15882
* 17 15882
+ 15926 15927
* 51 15884
* 112 15884
+ 15929 15930
= 15931 1
+ 15882 15927
+ 15884 15930
= 15934 15920
= 15930 1
+ 69 15335
* 112 6374
+ 495 15938
= 15939 1
+ 13494 15335
+ 13472 15938
= 15942 14894
= 15938 1
* 13494 112
spec 14968 112 14969
* 495 127
= 15947 5324
refl 15345
law 15949
subst 15948 69 13494 15101 15950
= 1 15947
spec 15243 112 15244
subst 15952 15345 15335 15953 15950
subst 15944 15345 15945 15951 15954
subst 15944 15945 15200 15946 15955
refl 15941
law 15957
subst 15943 15335 15200 15956 15958
+ 1 15938
= 15939 15960
refl 15937
law 15962
subst 15961 69 13494 15101 15963
subst 15940 15941 15887 15959 15964
* 112 25
+ 495 386
= 15966 15967
spec 13695 5 13696
spec 15968 7166 15969
subst 15936 15937 15887 15965 15970
refl 15933
law 15972
subst 15935 15927 15887 15971 15973
+ 1 15930
= 15931 15975
= 15929 1
+ 234 15004
* 51 6374
+ 5447 15979
= 15980 1
+ 5 15004
+ 17 15979
= 15983 25
spec 56 7166 1777
refl 15982
law 15986
subst 15984 15004 7166 15985 15987
+ 1 15979
= 15980 15989
refl 15978
law 15991
subst 15990 234 5 14284 15992
subst 15981 15982 15882 15988 15993
spec 14291 7166 14297
subst 15977 15978 15882 15994 15995
refl 15928
law 15997
subst 15976 15926 15882 15996 15998
subst 15932 15933 15888 15974 15999
spec 15847 15882 15848
subst 15886 15928 15888 16000 16001
subst 15886 15888 15707 15925 16002
* 15424 15551
* 13637 15542
= 16005 14371
= 15542 1
* 13637 5
* 12984 17
= 16009 1
+ 234 148
+ 5447 146
= 16012 1
+ 5 148
+ 17 146
= 16015 25
refl 16014
law 16017
subst 16016 148 7166 14224 16018
+ 1 146
= 16012 16020
refl 16011
law 16022
subst 16021 234 5 14284 16023
subst 16013 16014 15882 16019 16024
spec 14392 5 14393
subst 16010 16011 15882 16025 16026
= 15542 6198
refl 15551
law 16029
subst 16028 249 13637 13862 16030
subst 16007 16008 15882 16027 16031
refl 16004
law 16033
subst 16006 15551 15882 16032 16034
* 1 15542
= 15694 16036
refl 15688
law 16038
subst 16037 168 15424 15868 16039
subst 15696 16004 15883 16035 16040
subst 15696 15883 15707 16003 16041
subst 15696 15707 15698 15881 16042
subst 15696 15698 256 15704 16043
subst 15695 15688 256 16044 16039
* 4541 1
= 16046 15569
= 1 15691
= 15691 1
* 255 249
* 16050 256
* 262 702
* 16052 4541
* 1 4541
= 16053 16054
= 2426 2259
spec 66 255 1777
spec 16056 249 16057
refl 16051
law 16059
subst 16055 16050 256 16058 16060
= 1 16053
* 16052 1
* 262 712
= 16063 16064
* 291 1
* 290 59
= 16066 16067
all 16068
spec 86 255 1777
spec 16069 249 16070
spec 16065 256 16071
subst 16062 16051 15689 16072 16060
subst 16049 16051 15511 16061 16073
refl 15689
law 16075
subst 16048 15689 15511 16074 16076
refl 15512
law 16078
subst 16047 15511 15689 16077 16079
subst 15693 256 15688 16045 16080
* 15542 1
* 8665 16082
* 15694 2426
= 16083 16084
* 10186 59
* 709 2692
= 16086 16087
all 16088
* 5354 59
* 1401 70
= 16090 16091
all 16092
all 16093
spec 501 168 1777
spec 16094 255 16095
spec 16089 15551 16096
spec 16085 15552 16097
subst 15687 15690 15512 16081 16098
refl 15573
law 16100
subst 15686 15573 15512 16099 16101
refl 15567
law 16103
subst 15685 15512 15573 16102 16104
subst 15572 15575 15558 15683 16105
+ 15564 1
= 15565 16107
refl 15563
law 16109
subst 16108 15510 15513 1777 16110
subst 15566 15567 15558 16106 16111
+ 15544 1
* 4542 16113
+ 15564 15661
= 16114 16115
* 4619 8
+ 15533 15667
= 16117 16118
all 16119
spec 74 257 1777
spec 16120 15553 16121
spec 16116 1 16122
subst 15561 15563 15558 16112 16123
mp 15559 15560 16124
intro 16125
mp 15550 15555 16126
intro 16127
mp 15541 1777 16128
intro 16129
gen 16130
mp 15516 15532 16131
intro 16132
dne 16133
mp 15509 1777 16134
intro 16135
gen 16136
mp 15403 15500 16137
intro 16138
dne 16139
mp 15400 1777 16140
intro 16141
gen 16142
mp 524 1777 16143
intro 16144
dne 16145
intro 16146
intro 16147
intro 16148
intro 16149
gen 16150
gen 16151
gen 16152
gen 16153
mp 547 15390 16154
intro 16155
* 13466 69
= 16157 1
* 112 83
* 112 69
* 127 16160
= 16161 1
* 112 13797
* 146 148
= 1 16164
spec 15766 70 15767
refl 497
law 16167
subst 16165 497 16163 16166 16168
= 16161 13342
= 16160 1
* 17 148
= 1 16172
= 16172 1
= 16172 70
refl 13797
law 16176
subst 16175 70 6198 14954 16177
subst 16174 15333 15196 15354 16178
subst 16173 13797 15196 16179 16177
* 17 64
= 15736 1
* 1 69
= 15745 59
refl 16183
law 16185
subst 16184 69 13494 15101 16186
* 6198 5
spec 14946 5 14947
* 70 5
= 15757 6198
refl 16190
law 16192
subst 16191 70 6198 14954 16193
= 1 15757
spec 14929 5 14959
subst 16195 16190 16181 16196 16193
subst 16182 16190 16188 16194 16197
subst 16182 16188 16183 16189 16198
subst 16182 16183 15196 16187 16199
= 16160 386
refl 83
law 16202
subst 16201 59 64 14922 16203
subst 16171 16181 15196 16200 16204
subst 16171 15196 13797 16180 16205
refl 16159
law 16207
subst 16170 83 13797 16206 16208
subst 16162 16163 497 16169 16209
spec 14198 59 14201
subst 16158 16159 497 16210 16211
gen 16212
gen 16213
gen 16214
gen 16215
mp 502 16156 16216
intro 16217
spec 484 1 1777
mp 377 16219 1777
* 168 1
* 17 14828
s 16222
= 16221 16223
imp 16224 89
all 16225
imp 16226 89
s 59
* 6 16228
= 16229 488
spec 16225 16228 1777
s 64
* 193 16232
* 1 1
* 1 16234
s 16235
= 16233 16236
subst 1954 5 193 1777 2102
* 6 5
s 16239
* 6819 16240
= 16241 1
+ 16234 16235
+ 16234 16243
+ 16234 16244
+ 1 16245
+ 1 16246
+ 1 16247
+ 51 16248
+ 51 16249
* 193 193
* 193 16251
s 16252
* 6 6
* 6 16254
s 16255
= 1 16256
= 16256 1
+ 16249 51
+ 486 487
+ 486 16260
+ 486 16261
+ 5 16262
+ 5 16263
+ 5 16264
+ 51 16265
+ 16266 51
= 16267 1
+ 16248 51
+ 51 16269
+ 16265 51
+ 51 16271
= 16272 233
= 16271 1
+ 51 16247
+ 1 16275
spec 14327 16247 14329
+ 16247 51
+ 1 16278
+ 16264 51
+ 5 16280
= 16281 8
= 16280 1
+ 51 16246
+ 1 16284
spec 14327 16246 14329
+ 16246 51
+ 1 16287
+ 16263 51
+ 5 16289
= 16290 8
= 16289 1
+ 51 16245
+ 1 16293
spec 14327 16245 14329
+ 16245 51
+ 1 16296
+ 16262 51
+ 5 16298
= 16299 8
= 16298 1
+ 51 16244
+ 16234 16302
+ 486 233
+ 486 1
+ 51 16305
= 16304 16306
+ 14828 8
+ 14828 1
+ 5 16309
= 16308 16310
all 16311
spec 34 16234 1777
spec 16312 51 16313
spec 16307 16244 16314
+ 16244 51
+ 16234 16316
+ 16261 51
+ 486 16318
= 16319 16305
= 16318 1
+ 51 16243
+ 16234 16322
spec 16307 16243 16314
+ 16243 51
+ 16234 16325
+ 16260 51
+ 486 16327
= 16328 16305
= 16327 1
+ 51 16235
+ 16234 16331
spec 16307 16235 16314
+ 16235 51
+ 16234 16334
+ 487 51
+ 486 16336
= 16337 16305
+ 487 1
+ 1 487
= 16339 16340
spec 15 16235 1777
spec 16341 51 16342
refl 16335
law 16344
subst 16338 16334 16331 16343 16345
+ 16260 1
+ 486 16339
= 16347 16348
+ 14828 5
+ 16350 1
= 16351 16308
all 16352
spec 23 16234 1777
spec 16353 16235 16354
spec 16349 51 16355
subst 16330 16335 16332 16346 16356
subst 16330 16332 16322 16333 16357
refl 16326
law 16359
subst 16329 16325 16322 16358 16360
+ 16261 1
+ 486 16347
= 16362 16363
spec 16353 16243 16354
spec 16364 51 16365
subst 16321 16326 16323 16361 16366
subst 16321 16323 16302 16324 16367
refl 16317
law 16369
subst 16320 16316 16302 16368 16370
+ 16262 1
+ 486 16362
= 16372 16373
spec 16353 16244 16354
spec 16374 51 16375
subst 16301 16317 16303 16371 16376
subst 16301 16303 16293 16315 16377
refl 16297
law 16379
subst 16300 16296 16293 16378 16380
+ 16263 1
+ 5 16372
= 16382 16383
spec 22 16245 12784
spec 16384 51 16385
subst 16292 16297 16294 16381 16386
subst 16292 16294 16284 16295 16387
refl 16288
law 16389
subst 16291 16287 16284 16388 16390
+ 16264 1
+ 5 16382
= 16392 16393
spec 22 16246 12784
spec 16394 51 16395
subst 16283 16288 16285 16391 16396
subst 16283 16285 16275 16286 16397
refl 16279
law 16399
subst 16282 16278 16275 16398 16400
+ 16265 1
+ 5 16392
= 16402 16403
spec 22 16247 12784
spec 16404 51 16405
subst 16274 16279 16276 16401 16406
subst 16274 16276 16249 16277 16407
refl 16270
law 16409
subst 16273 16269 16249 16408 16410
+ 16266 1
+ 51 16402
= 16412 16413
spec 14877 16248 14878
spec 16414 51 16415
subst 16268 16270 16250 16411 16416
s 16249
= 1 16267
+ 16249 0
s 16420
+ 16266 0
s 16422
= 16423 193
add0 16249
law 16425
refl 16421
law 16427
subst 16424 16420 16249 16426 16428
addS 16249 0
law 16430
subst 16268 16421 16418 16429 16431
refl 16259
law 16433
subst 16419 16259 16418 16432 16434
= 16256 193
= 16255 1
+ 1 16234
+ 1 16438
+ 51 16439
* 233 16440
+ 5 486
+ 5 16442
+ 51 16443
* 13001 16444
= 16445 1
+ 1 16244
+ 16440 16447
+ 5 16261
+ 16444 16449
= 16450 1
+ 16439 16447
+ 51 16452
+ 16443 16449
+ 51 16454
= 16455 233
= 16454 1
+ 16438 16447
+ 1 16458
+ 16442 16449
+ 5 16460
= 16461 8
= 16460 1
+ 16234 16447
+ 1 16464
+ 486 16449
+ 5 16466
= 16467 8
+ 486 8
+ 5 16305
= 16469 16470
spec 16312 1 16313
spec 16471 16244 16472
refl 16465
law 16474
subst 16468 16464 16246 16473 16475
+ 16442 1
= 16477 16470
spec 22 16234 12784
spec 16478 16447 16479
subst 16463 16465 16247 16476 16480
refl 16459
law 16482
subst 16462 16458 16247 16481 16483
+ 16443 1
+ 5 16477
= 16485 16486
spec 22 16438 12784
spec 16487 16447 16488
subst 16457 16459 16248 16484 16489
refl 16453
law 16491
subst 16456 16452 16248 16490 16492
+ 16444 1
+ 51 16485
= 16494 16495
spec 14877 16439 14878
spec 16496 16447 16497
subst 16451 16453 16249 16493 16498
* 51 16440
* 1 16440
+ 16500 16501
* 51 16444
* 5 16444
+ 16503 16504
= 16505 1
+ 16440 16501
+ 16444 16504
= 16508 16494
= 16504 1
* 1 16439
+ 52 16511
* 5 16443
+ 12835 16513
= 16514 1
+ 1 16511
+ 5 16513
= 16517 8
= 16513 1
* 1 16438
+ 16234 16520
* 5 16442
+ 486 16522
= 16523 16305
* 5 8
+ 486 59
= 16525 16526
spec 73 1 12889
spec 16527 16234 16528
refl 16521
law 16530
subst 16524 16520 16243 16529 16531
spec 16527 16438 16528
subst 16519 16521 16244 16532 16533
refl 16516
law 16535
subst 16518 16511 16244 16534 16536
+ 1 16513
= 16514 16538
refl 16512
law 16540
subst 16539 52 1 12897 16541
subst 16515 16516 16447 16537 16542
spec 12904 16439 12905
subst 16510 16512 16447 16543 16544
refl 16507
law 16546
subst 16509 16501 16447 16545 16547
+ 1 16504
= 16505 16549
= 16503 1
* 51 16439
+ 7136 16552
* 51 16443
+ 7136 16554
= 16555 1
+ 51 16552
+ 51 16554
= 16558 233
= 16554 1
* 51 16438
+ 55 16561
* 51 16442
+ 234 16563
= 16564 1
+ 1 16561
+ 5 16563
= 16567 8
= 16563 1
* 51 16234
+ 55 16570
* 51 486
+ 234 16572
= 16573 1
+ 1 16570
+ 5 16572
= 16576 8
spec 56 16234 1777
refl 16575
law 16579
subst 16577 16570 16234 16578 16580
+ 1 16572
= 16573 16582
refl 16571
law 16584
subst 16583 55 1 13401 16585
subst 16574 16575 16438 16581 16586
spec 14295 1 14296
spec 14294 16234 16588
subst 16569 16571 16438 16587 16589
refl 16566
law 16591
subst 16568 16561 16438 16590 16592
+ 1 16563
= 16564 16594
refl 16562
law 16596
subst 16595 55 1 13401 16597
subst 16565 16566 16439 16593 16598
spec 14294 16438 16588
subst 16560 16562 16439 16599 16600
refl 16557
law 16602
subst 16559 16552 16439 16601 16603
+ 1 16554
= 16555 16605
refl 16553
law 16607
subst 16606 7136 51 7219 16608
subst 16556 16557 16440 16604 16609
spec 15022 16439 15023
subst 16551 16553 16440 16610 16611
refl 16502
law 16613
subst 16550 16500 16440 16612 16614
subst 16506 16507 16448 16548 16615
spec 13005 1 13006
spec 13004 16440 16617
subst 16446 16502 16448 16616 16618
subst 16446 16448 16249 16499 16619
* 233 16251
* 13001 16254
= 16622 13002
= 16254 1
* 233 233
* 13001 13001
= 16626 1
+ 233 16438
spec 14876 16438 15468
* 1 233
+ 15020 16630
* 51 13001
* 5 13001
+ 16632 16633
= 16634 1
+ 233 16630
+ 13001 16633
= 16637 14875
= 16633 1
+ 52 16234
+ 12835 486
+ 1 486
= 16641 16642
refl 16640
law 16644
subst 16643 52 1 12897 16645
spec 12904 1 12905
subst 16639 16640 16438 16646 16647
refl 16636
law 16649
subst 16638 16630 16438 16648 16650
+ 1 16633
= 16634 16652
= 16632 1
+ 7136 234
= 16655 1
+ 51 55
+ 51 234
= 16658 233
refl 16657
law 16660
subst 16659 55 1 13401 16661
+ 1 234
= 16655 16663
refl 15021
law 16665
subst 16664 7136 51 7219 16666
subst 16656 16657 233 16662 16667
spec 15022 1 15023
subst 16654 15021 233 16668 16669
refl 16631
law 16671
subst 16653 15020 233 16670 16672
subst 16635 16636 16628 16651 16673
spec 13004 233 16617
subst 16627 16631 16628 16674 16675
subst 16627 16628 16440 16629 16676
* 233 193
* 13001 6
= 16679 13002
refl 16678
law 16681
subst 16680 193 233 15489 16682
* 1 6
= 16254 16684
refl 16251
law 16686
subst 16685 193 233 15489 16687
subst 16624 16678 16625 16683 16688
subst 16624 16625 16440 16677 16689
refl 16621
law 16691
subst 16623 16251 16440 16690 16692
* 1 16254
= 16255 16694
refl 16252
law 16696
subst 16695 193 233 15489 16697
subst 16437 16621 16441 16693 16698
subst 16437 16441 16249 16620 16699
refl 16253
law 16701
subst 16436 16252 16249 16700 16702
subst 16258 16418 16259 16435 16703
subst 16258 16259 16250 16417 16704
subst 16257 16253 16250 16705 16702
+ 51 233
+ 51 16438
* 16707 16708
+ 51 13001
+ 51 16442
* 16710 16711
= 16712 1
+ 1 16447
+ 51 16714
+ 16708 16715
+ 5 16449
+ 51 16717
+ 16711 16718
= 16719 1
+ 16438 16715
+ 51 16721
+ 16442 16718
+ 51 16723
= 16724 233
= 16723 1
+ 16234 16715
+ 1 16727
+ 486 16718
+ 5 16729
= 16730 8
= 16729 1
+ 16234 16714
+ 51 16733
+ 486 16717
+ 51 16735
= 16736 233
= 16735 1
spec 16471 16447 16472
subst 16738 16465 16247 16476 16739
refl 16734
law 16741
subst 16737 16733 16247 16740 16742
spec 16307 16714 16314
subst 16732 16734 16275 16743 16744
refl 16728
law 16746
subst 16731 16727 16275 16745 16747
spec 16478 16715 16479
subst 16726 16728 16276 16748 16749
subst 16726 16276 16249 16277 16750
refl 16722
law 16752
subst 16725 16721 16249 16751 16753
+ 16711 1
+ 51 16477
= 16755 16756
spec 14877 16438 14878
spec 16757 16715 16758
subst 16720 16722 16250 16754 16759
* 51 16708
* 233 16708
+ 16761 16762
* 51 16711
* 13001 16711
+ 16764 16765
= 16766 1
+ 16708 16762
+ 16711 16765
= 16769 16755
= 16765 1
+ 1 16243
+ 16708 16772
+ 5 16260
+ 16711 16774
= 16775 1
+ 16438 16772
+ 51 16777
+ 16442 16774
+ 51 16779
= 16780 233
= 16779 1
+ 16234 16772
+ 1 16783
+ 486 16774
+ 5 16785
= 16786 8
spec 16471 16243 16472
refl 16784
law 16789
subst 16787 16783 16447 16788 16790
spec 16478 16772 16479
subst 16782 16784 16714 16791 16792
refl 16778
law 16794
subst 16781 16777 16714 16793 16795
spec 16757 16772 16758
subst 16776 16778 16715 16796 16797
* 1 16708
+ 16761 16799
* 5 16711
+ 16764 16801
= 16802 1
+ 16708 16799
+ 16711 16801
= 16805 16755
= 16801 1
+ 52 16520
+ 12835 16522
= 16809 1
+ 1 16520
+ 5 16522
= 16812 8
refl 16811
law 16814
subst 16813 16520 16243 16529 16815
+ 1 16522
= 16809 16817
refl 16808
law 16819
subst 16818 52 1 12897 16820
subst 16810 16811 16772 16816 16821
spec 12904 16438 12905
subst 16807 16808 16772 16822 16823
refl 16804
law 16825
subst 16806 16799 16772 16824 16826
+ 1 16801
= 16802 16828
= 16764 1
+ 7136 16561
+ 7136 16563
= 16832 1
+ 51 16561
+ 51 16563
= 16835 233
refl 16834
law 16837
subst 16836 16561 16438 16590 16838
= 16832 16594
refl 16831
law 16841
subst 16840 7136 51 7219 16842
subst 16833 16834 16708 16839 16843
spec 15022 16438 15023
subst 16830 16831 16708 16844 16845
refl 16800
law 16847
subst 16829 16761 16708 16846 16848
subst 16803 16804 16773 16827 16849
spec 13004 16708 16617
subst 16771 16800 16773 16850 16851
subst 16771 16773 16715 16798 16852
refl 16768
law 16854
subst 16770 16762 16715 16853 16855
+ 1 16765
= 16766 16857
refl 16763
law 16859
subst 16858 16761 16708 16846 16860
subst 16767 16768 16716 16856 16861
* 16710 1
+ 55 13002
= 16863 16864
spec 13005 233 13006
spec 16865 16708 16866
subst 16713 16763 16716 16862 16867
subst 16713 16716 16250 16760 16868
* 193 1
s 16870
* 16707 16871
* 16710 16240
= 16873 16863
= 16240 1
+ 16438 51
+ 16442 51
= 16877 1
+ 51 16234
+ 1 16879
spec 14327 16234 14329
+ 16234 51
+ 1 16882
+ 486 51
+ 5 16884
= 16885 8
= 16305 16642
spec 15 16234 1777
spec 16887 51 16888
refl 16883
law 16890
subst 16886 16882 16879 16889 16891
spec 16478 51 16479
subst 16878 16883 16880 16892 16893
subst 16878 16880 16708 16881 16894
s 16438
= 1 16877
+ 16438 0
s 16898
+ 16442 0
s 16900
= 16901 193
add0 16438
law 16903
refl 16899
law 16905
subst 16902 16898 16438 16904 16906
addS 16438 0
law 16908
subst 16878 16899 16896 16907 16909
refl 16876
law 16911
subst 16897 16876 16896 16910 16912
= 16240 193
= 16239 1
* 233 1
* 13001 5
= 16917 1
+ 55 16234
+ 234 486
= 16920 16642
refl 16919
law 16922
subst 16921 55 1 13401 16923
spec 13004 1 16617
subst 16918 16919 16438 16924 16925
= 16239 64
refl 16870
law 16928
subst 16927 193 233 15489 16929
subst 16915 16916 16438 16926 16930
refl 16871
law 16932
subst 16914 16870 16438 16931 16933
subst 16875 16896 16876 16913 16934
subst 16875 16876 16708 16895 16935
refl 16872
law 16937
subst 16874 16871 16708 16936 16938
* 1 16240
= 16241 16940
s 193
= 6819 1
+ 233 51
+ 13001 51
= 16945 1
+ 51 7246
+ 51 15440
= 16948 233
refl 16947
law 16950
subst 16949 7246 233 15473 16951
spec 14876 51 15468
subst 16946 16947 16707 16952 16953
s 233
= 1 16945
+ 233 0
s 16957
+ 13001 0
s 16959
= 16960 193
add0 233
law 16962
refl 16958
law 16964
subst 16961 16957 233 16963 16965
addS 233 0
law 16967
subst 16946 16958 16955 16966 16968
refl 16944
law 16970
subst 16956 16944 16955 16969 16971
= 6819 193
refl 16942
law 16974
subst 16973 193 233 15489 16975
subst 16943 16955 16944 16972 16976
subst 16943 16944 16707 16954 16977
* 16942 16871
refl 16979
law 16980
subst 16941 16942 16707 16978 16981
subst 16242 16872 16709 16939 16982
subst 16242 16709 16250 16869 16983
subst 16242 16250 16253 16706 16984
subst 16237 193 5 16238 16985
mp 16230 16231 16986
intro 16987
mp 16227 1777 16988
intro 16989
gen 16990
mp 196 16220 16991
intro 16992
dne 16993
intro 16994
gen 16995
mp 494 16218 16996
intro 16997
spec 198 1 1777
= 0 1
imp 17000 89
imp 377 17001
spec 189 0 1777
spec 17002 1 17003
mp 377 17004 1777
subst 11634 1 0 1777 11756
mp 17000 17005 17006
intro 17007
mp 192 16999 17008
intro 17009
gen 17010
mp 485 16998 17011
intro 17012
imp 463 89
all 17014
= 11436 17
imp 17016 89
all 17017
imp 17018 89
imp 17019 89
imp 277 17020
imp 17021 89
imp 17022 89
all 17023
imp 17024 89
* 193 5
spec 447 17026 1777
spec 17025 17 17027
imp 287 89
all 17029
imp 17030 89
spec 17029 1 1777
imp 11443 287
* 527 1
+ 17034 5
= 17035 255
imp 17036 89
all 17037
imp 17038 89
imp 17039 89
imp 3890 17040
imp 17041 89
imp 17042 3899
all 17043
= 456 262
imp 17045 89
all 17046
imp 17047 89
imp 17048 89
imp 454 17049
imp 17050 89
imp 17051 3909
all 17052
all 17053
spec 476 112 1777
spec 17054 17 17055
spec 17044 5 17056
spec 17033 1 17057
mp 463 17058 1777
mp 472 17032 17059
intro 17060
mp 17031 1777 17061
intro 17062
gen 17063
mp 17015 17028 17064
intro 17065
dne 17066
gen 17067
gen 17068
gen 17069
mp 483 17013 17070
intro 17071
mp 462 1777 11570
intro 17073
dne 17074
mp 454 1777 17075
mp 460 1777 1777
intro 17077
intro 17078
mp 462 1777 17079
intro 17080
dne 17081
spec 607 1 1777
= 1 11583
subst 17084 456 127 1777 11591
subst 5936 456 465 11592 17085
mp 466 17083 17086
intro 17087
mp 609 1777 17088
intro 17089
gen 17090
mp 459 17082 17091
intro 17092
dne 17093
mp 469 17076 17094
intro 17095
intro 17096
gen 17097
gen 17098
gen 17099
gen 17100
mp 477 17072 17101
intro 17102
= 436 168
imp 17104 89
all 17105
imp 17106 89
imp 17107 89
imp 434 17108
imp 17109 89
imp 17110 89
all 17111
imp 17112 89
imp 446 17113
all 17114
= 7 168
imp 17116 89
all 17117
imp 17118 89
+ 16221 5
= 17120 0
imp 17121 89
all 17122
imp 17123 89
imp 17124 89
imp 17119 17125
imp 17126 89
imp 17127 89
all 17128
imp 17129 89
ind 446
+ 58 0
= 17132 0
imp 17133 89
all 17134
imp 17135 89
imp 17136 89
imp 368 17137
imp 17138 89
spec 17128 0 1777
mp 368 1777 15405
* 193 0
+ 17142 0
= 17143 0
spec 17134 0 1777
* 6 0
+ 17146 0
= 17147 1
mul0 193
law 17149
add0 17142
law 17151
subst 17148 17142 0 17150 17152
mp 17144 17145 17153
intro 17154
mp 17136 17141 17155
intro 17156
mp 17139 17140 17157
intro 17158
mp 17130 17131 17159
+ 712 5
= 17161 249
imp 17162 89
all 17163
imp 17164 89
imp 17165 89
imp 14496 17166
imp 17167 89
imp 17168 89
all 17169
imp 17170 89
mp 440 1777 1777
intro 17172
intro 17173
mp 442 1777 17174
intro 17175
dne 17176
+ 11630 5
= 17178 702
imp 17179 89
all 17180
imp 17181 89
imp 17182 89
imp 14587 17183
imp 17184 89
imp 17185 89
all 17186
imp 17187 89
= 6 249
imp 17189 89
= 6534 702
imp 17191 89
all 17192
imp 17193 89
+ 712 168
= 17195 249
imp 17196 89
all 17197
imp 17198 89
imp 17199 89
imp 17194 17200
imp 17201 89
spec 17186 6 1777
imp 15439 89
= 6539 5
imp 17205 89
all 17206
imp 17207 89
imp 17204 17208
imp 5563 17209
spec 210 6 1777
spec 17210 249 17211
mp 10808 17212 1777
mp 17190 17213 1777
mp 17194 1777 17214
+ 435 6
= 17216 168
spec 17197 1 1777
+ 709 168
= 17219 1
s 436
s 11614
= 17222 193
refl 17221
law 17224
subst 17223 436 17 1777 17225
addS 435 5
law 17227
subst 17220 17221 168 17226 17228
mp 17217 17218 17229
intro 17230
mp 17199 17215 17231
intro 17232
mp 17202 17203 17233
intro 17234
mp 17188 1777 17235
intro 17236
+ 712 0
= 17238 249
imp 17239 89
all 17240
imp 17241 89
imp 17242 89
imp 12376 17243
imp 17244 89
spec 17186 0 1777
spec 368 112 1777
mp 12376 1777 17247
* 249 193
+ 17249 0
= 17250 168
spec 17240 193 1777
+ 12056 0
= 17253 1
+ 435 249
= 11901 1
+ 64 1
+ 64 168
= 17257 17258
= 1 702
= 1 168
refl 6
law 17262
subst 17261 6 249 1777 17263
refl 249
law 17265
subst 17260 249 6 17264 17266
+ 58 6
refl 17268
law 17269
subst 17259 6 249 17267 17270
subst 17256 17216 168 17229 17271
mulS 249 1
law 17273
add0 17249
law 17275
subst 17254 17249 17255 17274 17276
subst 17254 17255 168 17272 17277
mp 17251 17252 17278
intro 17279
mp 17242 17248 17280
intro 17281
mp 17245 17246 17282
intro 17283
mp 17188 1777 17284
intro 17285
mp 17190 17237 17286
intro 17287
dne 17288
mp 17188 1777 17289
intro 17290
gen 17291
mp 439 17177 17292
intro 17293
dne 17294
intro 17295
mp 442 1777 11791
intro 17297
dne 17298
mp 434 17296 17299
mp 17171 1777 17300
intro 17301
gen 17302
mp 445 1777 17303
intro 17304
dne 17305
intro 17306
gen 17307
mp 17115 17160 17308
gen 17309
mp 448 17103 17310
intro 17311
= 8 249
imp 17313 89
all 17314
imp 17315 89
imp 17316 416
imp 377 17317
all 17318
imp 17319 420
imp 17320 89
imp 17321 89
imp 377 17322
imp 17323 89
imp 17324 89
all 17325
imp 17326 89
imp 428 17327
all 17328
= 8 0
imp 17330 89
all 17331
imp 17332 89
imp 17333 416
imp 377 17334
all 17335
imp 17336 200
imp 17337 89
imp 17338 89
imp 377 17339
imp 17340 89
imp 17341 89
all 17342
imp 17343 89
ind 428
= 59 168
imp 17346 89
all 17347
imp 17348 89
imp 17333 17349
imp 377 17350
all 17351
imp 102 89
imp 17352 17353
imp 17354 89
imp 17355 89
imp 368 17356
imp 17357 89
spec 17342 193 1777
= 233 0
imp 17360 89
all 17361
imp 17362 89
spec 181 0 1777
imp 108 377
imp 373 17365
all 17366
spec 125 51 1777
spec 17367 1 17368
spec 17366 0 17369
mp 377 17370 1777
mp 17333 17371 1777
mp 17363 17364 17372
intro 17373
dne 17374
intro 17375
intro 17376
gen 17377
mp 17352 1777 17378
mp 102 17379 11418
intro 17380
mp 17355 17141 17381
intro 17382
mp 17358 17359 17383
intro 17384
mp 17344 17345 17385
= 8 702
imp 17387 89
all 17388
imp 17389 89
imp 17390 416
imp 377 17391
all 17392
imp 764 89
imp 17393 17394
imp 17395 89
imp 17396 89
imp 377 17397
imp 17398 89
imp 17399 89
all 17400
imp 17401 89
* 5 168
= 233 17403
imp 17404 89
all 17405
imp 17406 89
* 17 249
= 59 17408
imp 17409 89
all 17410
imp 17411 89
imp 17316 17412
imp 377 17413
all 17414
= 113 17403
imp 17416 89
all 17417
imp 17418 89
imp 17419 89
imp 17415 17420
imp 17421 89
imp 17422 89
imp 17407 17423
imp 17424 89
spec 17400 16684 1777
= 233 168
imp 17427 89
all 17428
imp 17429 89
spec 384 1 1777
spec 383 6 17431
mp 377 17432 1777
spec 368 5 1777
mp 17430 17433 17434
mp 17407 1777 17435
imp 17261 89
= 70 112
imp 17438 89
all 17439
imp 17440 89
= 70 148
imp 17442 89
all 17443
imp 17444 89
imp 17441 17445
spec 397 1 1777
spec 396 5 17447
spec 17446 168 17448
imp 510 562
imp 377 17450
spec 17451 1 1777
mp 377 17452 1777
spec 399 17 14710
spec 209 168 12153
mp 17316 17455 1777
mp 17437 17456 1777
mp 434 17454 17457
mp 412 17453 17458
mp 416 17449 17459
mp 17412 1777 17460
intro 17461
= 64 17403
spec 17410 5 1777
= 6198 17408
subst 11634 1 168 1777 11756
* 1 249
= 435 17467
spec 66 168 1777
spec 17468 5 17469
subst 17465 168 1 17466 17470
mp 17463 17464 17471
intro 17472
mp 17412 1777 17473
intro 17474
mp 17437 17462 17475
intro 17476
dne 17477
intro 17478
intro 17479
gen 17480
mp 17415 1777 17481
= 8 17403
imp 17483 89
all 17484
imp 17485 89
spec 10609 1 10610
spec 12318 16684 17487
mp 121 17488 1777
spec 407 1 1777
spec 406 6 17490
mp 17430 17491 17434
mp 17486 17489 17492
mp 17419 17482 17493
intro 17494
mp 17422 17436 17495
intro 17496
mp 17425 17426 17497
intro 17498
intro 17499
mp 121 1777 1777
intro 17501
intro 17502
mp 421 1777 17503
intro 17504
dne 17505
mp 121 17500 17506
intro 17507
mp 419 1777 1777
intro 17509
intro 17510
mp 421 1777 17511
intro 17512
dne 17513
mp 419 17508 17514
intro 17515
mp 422 1777 1777
intro 17517
intro 17518
mp 424 1777 17519
intro 17520
dne 17521
mp 422 17516 17522
intro 17523
mp 424 1777 10765
intro 17525
dne 17526
mp 377 17524 17527
intro 17528
mp 425 17529 1777
mp 17402 1777 17530
intro 17531
gen 17532
mp 427 1777 17533
intro 17534
dne 17535
intro 17536
gen 17537
mp 17329 17386 17538
gen 17539
mp 430 17312 17540
intro 17541
+ 12838 1
= 17543 69
imp 17544 89
all 17545
imp 17546 89
= 25 12838
imp 17548 89
all 17549
imp 17550 89
= 113 13682
imp 17552 89
all 17553
imp 17554 89
+ 13682 1
= 17556 5
imp 17557 89
all 17558
imp 17559 89
imp 17560 121
imp 17555 17561
spec 12319 12835 12320
spec 17562 59 17563
= 5 12835
spec 12160 12835 12161
= 1 12838
refl 12835
law 17568
subst 17567 12835 5 12861 17569
mp 17565 17566 17570
mp 17551 17564 17571
= 17556 148
imp 17573 89
all 17574
imp 17575 89
imp 377 17576
imp 14518 17577
= 147 3222
imp 17579 89
all 17580
imp 17581 89
imp 108 17582
imp 12368 17583
all 17584
= 3136 112
imp 17586 89
all 17587
imp 17588 89
= 3221 148
imp 17590 89
all 17591
imp 17592 89
imp 108 17593
imp 17589 17594
all 17595
all 17596
spec 157 5 1777
spec 17597 5 17598
spec 17585 51 17599
spec 17578 1 17600
mp 10800 17601 10802
mp 377 17602 1777
mp 17547 17572 17603
intro 17604
gen 17605
gen 17606
mp 408 17542 17607
intro 17608
+ 15442 1
= 17610 15440
imp 17611 89
all 17612
imp 17613 89
= 13561 18
imp 17615 89
all 17616
imp 17617 89
imp 17618 12316
all 17619
spec 166 5 1777
spec 17620 1 17621
spec 164 51 17622
= 169 15440
imp 17624 89
all 17625
imp 17626 89
= 17610 168
imp 17628 89
all 17629
imp 17630 89
+ 13844 1
= 17632 249
imp 17633 89
all 17634
imp 17635 89
= 17632 5
imp 17637 89
all 17638
imp 17639 89
imp 5563 17640
imp 17636 17641
+ 13013 1
= 17643 17
imp 17644 89
all 17645
imp 17646 89
= 17643 5
imp 17648 89
all 17649
imp 17650 89
imp 108 17651
imp 17647 17652
all 17653
spec 125 15440 1777
spec 17654 6 17655
spec 17642 7246 17656
= 15440 6
imp 15444 17640
spec 110 15440 1777
spec 17659 6 17660
subst 17261 6 13001 15461 17263
subst 15444 13001 6 17662 15441
mp 17658 17661 17663
mp 17631 17657 17664
= 7 15440
imp 17666 89
all 17667
imp 17668 89
= 250 168
imp 17670 89
all 17671
imp 17672 89
imp 186 5563
imp 17673 17674
spec 5572 193 5573
spec 17675 7246 17676
mp 173 17677 1777
= 193 7246
imp 15471 186
spec 110 193 1777
spec 17680 7246 17681
subst 15474 7246 233 15473 15487
subst 15471 233 7246 17683 15489
mp 17679 17682 17684
mp 17669 17678 17685
mp 17627 17665 17686
mp 17614 17623 17687
intro 17688
gen 17689
gen 17690
mp 401 17609 17691
intro 17692
= 13342 495
imp 17694 89
all 17695
imp 17696 89
* 112 64
= 17698 69
spec 17695 64 1777
* 127 13494
= 17701 1
* 386 5
* 3222 17
= 17704 6198
refl 17703
law 17706
subst 17705 386 17 1777 17707
= 1 17704
spec 14199 1 14200
spec 13727 5 17710
subst 17709 17703 17698 17711 17707
subst 17702 17703 69 17708 17712
mp 17699 17700 17713
intro 17714
mp 17697 1777 17715
intro 17716
gen 17717
mp 389 1777 17718
intro 17719
dne 17720
intro 17721
gen 17722
gen 17723
gen 17724
mp 398 17693 17725
intro 17726
+ 7136 1
= 17728 69
imp 17729 89
all 17730
imp 17731 89
= 233 7136
imp 17733 89
all 17734
imp 17735 89
= 17728 5
imp 17737 89
all 17738
imp 17739 89
imp 17740 377
imp 17736 17741
spec 17367 7136 17368
spec 17742 59 17743
= 51 7136
= 51 1
imp 17746 377
spec 110 51 1777
spec 17747 7136 17748
= 1 7136
refl 7136
law 17751
subst 17750 7136 51 7219 17752
mp 17745 17749 17753
mp 17736 17744 17754
= 17728 148
imp 17756 89
all 17757
imp 17758 89
imp 377 17759
imp 636 17760
= 12387 3222
imp 17762 89
all 17763
imp 17764 89
imp 108 17765
imp 506 17766
all 17767
spec 12402 5 12403
spec 17768 51 17769
spec 17761 1 17770
mp 373 17771 1777
mp 377 17772 1777
mp 17732 17755 17773
intro 17774
intro 17775
gen 17776
gen 17777
mp 385 17727 17778
intro 17779
imp 97 368
spec 175 0 1777
spec 17781 1 17782
mp 97 17783 14478
gen 17784
mp 369 17780 17785
intro 17786
= 51 225
imp 17788 89
all 17789
imp 17790 89
imp 17791 89
imp 223 17792
imp 17793 89
= 51 264
imp 17795 89
all 17796
imp 17797 89
imp 17798 89
imp 261 17799
imp 17800 89
* 262 5
+ 3150 17802
s 17803
+ 17804 1
= 17805 297
imp 17806 89
all 17807
imp 17808 89
+ 302 17803
= 51 17810
imp 17811 89
all 17812
imp 17813 89
imp 17814 89
imp 17809 17815
imp 17816 89
+ 17 1382
s 17818
+ 17819 1
= 17820 316
imp 17821 89
all 17822
imp 17823 89
+ 321 17818
= 278 17825
imp 17826 89
all 17827
imp 17828 89
imp 17829 89
imp 17824 17830
imp 17831 89
imp 17832 89
imp 17817 17833
imp 17834 89
imp 287 17835
imp 17801 17836
imp 254 17837
all 17838
all 17839
all 17840
imp 17794 339
imp 17842 89
imp 17843 89
imp 17841 17844
imp 17845 89
imp 17846 89
imp 248 17847
imp 17848 89
imp 17849 89
imp 17794 17850
imp 17851 89
imp 17852 89
all 17853
imp 17854 89
imp 17855 89
all 17856
imp 17857 89
imp 17858 89
all 17859
imp 17860 89
spec 360 51 1777
* 249 51
s 17863
= 169 17864
imp 17865 89
all 17866
imp 17867 89
* 1 17864
+ 17869 17
= 51 17870
imp 17871 89
all 17872
imp 17873 89
imp 17874 89
imp 17868 17875
imp 17876 89
+ 12752 13317
s 17878
+ 17879 1
* 295 51
s 17881
= 17880 17882
imp 17883 89
all 17884
imp 17885 89
* 1 17882
+ 17887 17878
= 51 17888
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
imp 17886 17893
imp 17894 89
+ 17 1131
s 17896
+ 17897 1
= 17898 316
imp 17899 89
all 17900
imp 17901 89
+ 321 17896
= 278 17903
imp 17904 89
all 17905
imp 17906 89
imp 17907 89
imp 17902 17908
imp 17909 89
imp 17910 89
imp 17895 17911
imp 17912 89
imp 287 17913
imp 17877 17914
imp 254 17915
all 17916
all 17917
all 17918
imp 7150 339
imp 17920 89
imp 17921 89
imp 17919 17922
imp 17923 89
imp 17924 89
imp 248 17925
imp 17926 89
imp 17927 89
imp 7150 17928
imp 17929 89
imp 17930 89
all 17931
imp 17932 89
imp 17933 89
all 17934
imp 17935 89
spec 17859 51 1777
= 0 241
imp 17938 89
all 17939
imp 17940 89
imp 17941 89
imp 239 17942
imp 17943 89
= 0 280
imp 17945 89
all 17946
imp 17947 89
imp 17948 89
imp 277 17949
imp 17950 89
+ 12686 13344
s 17952
+ 17953 1
= 17954 17882
imp 17955 89
all 17956
imp 17957 89
+ 17887 17952
= 51 17959
imp 17960 89
all 17961
imp 17962 89
imp 17963 89
imp 17958 17964
imp 17965 89
+ 17 1209
s 17967
+ 17968 1
= 17969 316
imp 17970 89
all 17971
imp 17972 89
+ 321 17967
= 0 17974
imp 17975 89
all 17976
imp 17977 89
imp 17978 89
imp 17973 17979
imp 17980 89
imp 17981 89
imp 17966 17982
imp 17983 89
imp 17951 17984
imp 17877 17985
imp 254 17986
all 17987
all 17988
all 17989
imp 17944 89
imp 7150 17991
imp 17992 89
imp 17993 89
imp 17990 17994
imp 17995 89
imp 17996 89
imp 17944 17997
imp 17998 89
imp 17999 89
imp 7150 18000
imp 18001 89
imp 18002 89
all 18003
imp 18004 89
spec 17934 0 1777
= 233 7137
imp 18007 89
all 18008
imp 18009 89
+ 7142 0
= 0 18011
imp 18012 89
all 18013
imp 18014 89
imp 18015 89
imp 18010 18016
imp 18017 89
= 7 17864
imp 18019 89
all 18020
imp 18021 89
+ 17869 5
= 0 18023
imp 18024 89
all 18025
imp 18026 89
imp 18027 89
imp 18022 18028
imp 18029 89
+ 14237 3222
s 18031
+ 18032 1
= 18033 17882
imp 18034 89
all 18035
imp 18036 89
+ 17887 18031
= 51 18038
imp 18039 89
all 18040
imp 18041 89
imp 18042 89
imp 18037 18043
imp 18044 89
+ 17 1095
s 18046
+ 18047 1
= 18048 17882
imp 18049 89
all 18050
imp 18051 89
+ 17887 18046
= 0 18053
imp 18054 89
all 18055
imp 18056 89
imp 18057 89
imp 18052 18058
imp 18059 89
imp 18060 89
imp 18045 18061
imp 18062 89
imp 18030 18063
imp 17877 18064
imp 254 18065
all 18066
all 18067
all 18068
imp 18018 89
imp 7150 18070
imp 18071 89
imp 18072 89
imp 18069 18073
imp 18074 89
imp 18075 89
imp 18018 18076
imp 18077 89
imp 18078 89
imp 7150 18079
imp 18080 89
spec 18003 51 1777
= 7199 7137
spec 18008 51 1777
mp 18083 18084 7224
intro 18085
mp 18010 1777 18086
+ 7238 0
= 0 18088
spec 18013 0 1777
= 1 18088
= 18088 1
+ 0 0
add0 0
law 18094
= 18088 7228
refl 18088
law 18097
subst 18096 7238 0 7255 18098
subst 18092 18093 0 18095 18099
subst 18091 18088 0 18100 18098
mp 18089 18090 18101
intro 18102
mp 18015 18087 18103
intro 18104
mp 18018 1777 18105
= 250 112
imp 18107 89
all 18108
imp 18109 89
spec 181 17 1777
= 2 112
imp 18112 89
all 18113
imp 18114 89
= 703 0
imp 18116 89
all 18117
imp 18118 89
imp 97 4757
imp 18119 18120
spec 4770 0 4771
spec 18121 17 18122
mp 254 18123 1777
spec 97 17 1777
mp 18115 18124 18125
mp 18110 18111 18126
intro 18127
dne 18128
intro 18129
intro 18130
intro 18131
gen 18132
gen 18133
gen 18134
mp 18069 1777 18135
mp 18018 7265 18105
intro 18137
mp 18072 18136 18138
intro 18139
mp 18075 18106 18140
intro 18141
mp 18078 7265 18142
intro 18143
mp 18081 18082 18144
intro 18145
mp 18005 18006 18146
intro 18147
mp 17936 17937 18148
intro 18149
mp 17861 17862 18150
intro 18151
gen 18152
gen 18153
mp 364 17787 18154
intro 18155
spec 5572 1 5573
spec 14472 5 18157
spec 6800 1 6801
mp 108 18159 1777
mp 187 18160 1777
mp 186 18158 18161
mp 204 18162 1777
mp 7269 7270 18163
intro 18164
dne 18165
intro 18166
intro 18167
gen 18168
gen 18169
mp 215 18156 18170
intro 18171
mp 192 16999 1777
= 703 112
imp 18174 89
all 18175
imp 18176 89
spec 18175 1 1777
+ 702 5
= 18179 1
= 1 133
refl 135
law 18182
subst 18181 135 17 1777 18183
subst 9511 17 135 18184 9513
= 18179 128
+ 51 10616
+ 112 193
+ 127 6
= 1 18189
= 18189 1
+ 112 233
+ 127 13001
= 18193 1
+ 51 113
+ 51 10439
= 18196 233
spec 13237 1 13238
refl 18195
law 18199
subst 18197 113 10616 18198 18200
+ 127 233
+ 51 128
= 18202 18203
spec 13249 51 13250
spec 18204 1 18205
subst 18194 18195 18187 18201 18206
= 18189 128
refl 18188
law 18209
subst 18208 193 233 15489 18210
subst 18191 18192 18187 18207 18211
subst 18190 18188 18187 18212 18210
+ 13637 1
+ 12984 5
= 18215 1
+ 12984 1
= 18217 18203
spec 14877 112 14878
spec 18218 1 18219
subst 18216 18195 18187 18201 18220
= 18179 13
refl 250
law 18223
subst 18222 249 13637 13862 18224
subst 18180 18214 18187 18221 18225
subst 18180 18187 18188 18213 18226
subst 18186 193 5 16238 18227
subst 18180 135 17 18185 18228
mp 14467 18178 18229
intro 18230
mp 18177 1777 18231
intro 18232
gen 18233
mp 196 18173 18234
intro 18235
dne 18236
mp 14470 1777 18237
intro 18238
= 112 113
= 1 13848
refl 15447
law 18242
subst 18241 15447 17 15858 18243
subst 18240 0 1 17006 18244
subst 1950 25 5 1777 18245
mp 37 1777 18246
intro 18247
dne 18248
mp 14470 1777 18249
intro 18250
mp 192 18239 18251
intro 18252
dne 18253
mp 14470 1777 18254
intro 18255
gen 18256
mp 107 1777 18257
intro 18258
dne 18259
intro 18260
intro 18261
gen 18262
gen 18263
mp 211 18172 18264
intro 18265
imp 186 89
= 8 168
imp 18268 89
all 18269
imp 18270 89
imp 18267 18271
all 18272
imp 206 18273
all 18274
imp 97 89
imp 18276 17333
all 18277
ind 206
mp 97 1777 14478
intro 18280
dne 18281
intro 18282
gen 18283
mp 18278 18279 18284
= 25 249
imp 18286 89
all 18287
imp 18288 89
spec 175 1 1777
spec 174 17 18290
imp 17394 510
spec 18292 1 1777
imp 764 9461
spec 175 17 1777
spec 18294 1 18295
mp 121 18296 1777
subst 4757 193 5 16238 18297
mp 14470 1777 18298
intro 18299
mp 420 18293 18300
mp 412 18291 18301
subst 17390 193 5 16238 18302
mp 18289 1777 18303
intro 18304
gen 18305
mp 196 18173 18306
intro 18307
dne 18308
mp 18271 1777 18309
intro 18310
spec 97 6 1777
subst 17316 0 1 17006 18312
mp 18271 1777 18313
intro 18314
mp 192 18311 18315
intro 18316
dne 18317
intro 18318
gen 18319
intro 18320
gen 18321
mp 18275 18285 18322
mp 207 18266 18323
intro 18324
= 193 0
imp 18326 89
= 6 193
imp 18328 89
all 18329
imp 18330 89
imp 18327 18331
imp 198 18332
all 18333
= 0 0
imp 18335 89
= 0 193
imp 18337 89
all 18338
imp 18339 89
imp 18336 18340
ind 198
refl 0
law 18343
mp 18335 1777 18344
intro 18345
dne 18346
intro 18347
mp 18341 18342 18348
= 193 193
spec 18329 1 1777
refl 193
law 18352
mp 18350 18351 18353
intro 18354
intro 18355
intro 18356
gen 18357
mp 18334 18349 18358
mp 199 18325 18359
intro 18360
mp 186 18158 1777
spec 110 1 1777
spec 109 5 18363
subst 1954 5 1 1777 2102
mp 11634 18364 18365
mp 204 18362 18366
mp 7269 7270 18367
intro 18368
intro 18369
gen 18370
gen 18371
mp 190 18361 18372
intro 18373
nz 1
law 18375
+ 5 193
= 18377 15445
+ 1 6
= 18379 7228
= 6 0
imp 18380 18381
+ 1 168
= 18383 13
= 168 5
imp 18384 18385
all 18386
spec 46 193 1777
spec 18387 0 18388
spec 18382 5 18389
+ 17 6
= 18391 1
= 1 15447
refl 15445
law 18394
subst 18393 15445 5 15451 18395
subst 15423 5 15445 18396 1777
+ 17 13001
= 18398 1
+ 17 233
= 18400 15433
spec 13091 51 13092
spec 18401 1 18402
subst 18399 14326 15420 15431 18403
= 18391 25
refl 18377
law 18406
subst 18405 193 233 15489 18407
subst 18392 14325 15420 18404 18408
subst 18392 15420 7 15466 18409
subst 18392 7 15445 18397 18410
mp 18378 18390 18411
mp 18326 18376 18412
mp 89 1777 18413
intro 18414
gen 18415
mp 179 1777 18416
intro 18417
dne 18418
intro 18419
gen 18420
mp 182 18374 18421
intro 18422
spec 17671 1 1777
+ 249 5
= 18425 193
= 1 135
refl 25
law 18428
subst 18427 25 5 1777 18429
subst 1954 5 25 18430 2102
= 18425 1
+ 51 42
s 25
s 135
= 1 18435
= 18435 1
+ 42 51
+ 5 112
+ 18439 51
= 18440 1
+ 1 15424
spec 14327 17 14329
+ 1 15442
+ 5 13844
= 18445 8
refl 18444
law 18447
subst 18446 15442 15424 15853 18448
+ 18439 1
= 18450 13089
spec 22 17 12784
spec 18451 51 18452
subst 18441 18444 18442 18449 18453
subst 18441 18442 18433 18443 18454
s 42
= 1 18440
+ 42 0
s 18458
+ 18439 0
s 18460
= 18461 193
add0 42
law 18463
refl 18459
law 18465
subst 18462 18458 42 18464 18466
addS 42 0
law 18468
subst 18441 18459 18456 18467 18469
refl 18438
law 18471
subst 18457 18438 18456 18470 18472
= 18435 193
spec 10617 1 10618
refl 18434
law 18476
subst 18474 25 42 18475 18477
subst 18437 18456 18438 18473 18478
subst 18437 18438 18433 18455 18479
subst 18436 18434 18433 18480 18477
+ 13637 5
= 18482 1
+ 51 135
= 18484 233
refl 15433
law 18486
subst 18485 25 42 18475 18487
= 18214 18195
spec 14877 17 14878
spec 18489 1 18490
subst 18483 15433 18433 18488 18491
= 18425 13
refl 169
law 18494
subst 18493 168 15424 15868 18495
subst 18432 15432 18433 18492 18496
subst 18432 18433 18434 18481 18497
subst 18426 25 5 18431 18498
mp 170 18424 18499
intro 18500
mp 17673 1777 18501
intro 18502
gen 18503
mp 107 1777 18504
intro 18505
dne 18506
intro 18507
gen 18508
gen 18509
mp 176 18423 18510
intro 18511
spec 130 1 1777
+ 113 5
= 18514 18
= 13561 113
= 10439 112
imp 18516 18517
= 10304 8
= 10303 5
imp 18519 18520
all 18521
spec 40 113 1777
spec 18522 17 18523
spec 18518 5 18524
+ 10439 17
= 18526 1
+ 1 18439
+ 133 5
= 1 18529
= 18529 1
+ 17 127
+ 18532 5
= 18533 1
+ 5 10616
spec 32 112 13107
+ 17 10439
= 18537 25
refl 13089
law 18539
subst 18538 113 10616 18198 18540
+ 18532 1
+ 17 128
= 18542 18543
spec 12741 112 12742
spec 18544 1 18545
subst 18534 13089 18535 18541 18546
subst 18534 18535 18528 18536 18547
= 18529 13
spec 13237 5 13238
refl 159
law 18551
subst 18549 135 18439 18550 18552
subst 18531 18450 18528 18548 18553
subst 18530 159 18528 18554 18552
+ 10616 5
+ 5 127
+ 18557 17
= 18558 1
+ 1 135
+ 5 133
= 18561 8
refl 18560
law 18563
subst 18562 135 18439 18550 18564
+ 18557 1
= 18566 13258
spec 22 112 12784
spec 18567 5 18568
subst 18559 18560 18528 18565 18569
= 18526 42
refl 18514
law 18572
subst 18571 113 10616 18198 18573
subst 18527 18556 18528 18570 18574
subst 18527 18528 159 18555 18575
subst 18527 159 18 1777 18576
mp 18515 18525 18577
mp 114 18513 18578
intro 18579
mp 132 1777 18580
intro 18581
gen 18582
mp 162 1777 18583
intro 18584
dne 18585
intro 18586
gen 18587
gen 18588
gen 18589
mp 167 18512 18590
intro 18591
* 278 112
+ 18593 1
= 18594 146
imp 18595 89
all 18596
imp 18597 89
* 255 127
+ 18599 1
= 18600 18593
imp 18601 89
all 18602
imp 18603 89
+ 7166 13342
+ 18593 18605
= 18606 146
spec 18602 18605 1777
+ 6374 64
+ 18599 18609
= 18610 1428
= 1 12627
refl 618
law 18613
subst 18612 618 127 1777 18614
subst 3161 127 618 18615 3163
* 12627 5
+ 6374 18617
+ 18599 18618
* 12627 1
= 18619 18620
= 1 10439
refl 113
law 18623
subst 18622 113 17 1777 18624
subst 9511 17 113 18625 9513
= 18619 1
+ 7166 1169
+ 5346 18628
+ 64 18629
* 618 113
* 12627 10439
= 1 18632
= 18632 1
+ 5 278
* 18635 10616
+ 17 255
* 18637 18557
= 18638 1
+ 64 7166
+ 5346 1169
+ 18640 18641
+ 13494 6374
+ 1209 6292
+ 18643 18644
= 18645 1
+ 7166 18641
+ 64 18647
+ 6374 18644
+ 13494 18649
= 18650 13512
+ 6374 12711
+ 1209 14862
= 18652 18653
spec 15912 5346 15913
spec 18654 1169 18655
refl 18648
law 18657
subst 18651 18647 18629 18656 18658
+ 18643 1
+ 13494 14862
= 18660 18661
spec 13628 7166 13629
spec 18662 18641 18663
subst 18646 18648 18630 18659 18664
* 5 10616
* 278 10616
+ 18666 18667
* 17 18557
* 255 18557
+ 18669 18670
= 18671 1
+ 18640 18667
+ 18643 18670
= 18674 18660
= 18670 1
+ 1591 18593
+ 13317 18599
= 18678 1
+ 5346 18593
+ 1209 18599
= 18681 12711
spec 13323 112 13324
refl 18680
law 18684
subst 18682 18593 1169 18683 18685
+ 1 18599
= 18678 18687
refl 18677
law 18689
subst 18688 1591 5346 13325 18690
subst 18679 18680 18641 18686 18691
* 255 8
+ 13317 3811
= 18693 18694
* 262 8
+ 17802 2426
= 18696 18697
all 18698
spec 74 278 1777
spec 18699 1 18700
spec 18695 112 18701
subst 18676 18677 18641 18692 18702
refl 18673
law 18704
subst 18675 18667 18641 18703 18705
+ 1 18670
= 18671 18707
= 18669 1
+ 59 7166
+ 69 6374
= 18711 15732
refl 18710
law 18713
subst 18712 59 64 14922 18714
spec 12852 1 12853
spec 72 112 18716
subst 18709 18710 18640 18715 18717
refl 18668
law 18719
subst 18708 18666 18640 18718 18720
subst 18672 18673 18642 18706 18721
* 18637 1
+ 70 3811
= 18723 18724
* 135 1
+ 386 59
= 18726 18727
all 18728
spec 80 5 1777
spec 18729 278 18730
spec 18725 10616 18731
subst 18639 18668 18642 18722 18732
subst 18639 18642 18630 18665 18733
* 18635 113
* 18637 10439
= 18736 18723
refl 18735
law 18738
subst 18737 113 10616 18198 18739
* 1 10439
= 18632 18741
spec 12946 5 12947
refl 18631
law 18744
subst 18742 618 18635 18743 18745
subst 18634 18735 18636 18740 18746
subst 18634 18636 18630 18734 18747
subst 18633 18631 18630 18748 18745
+ 5346 7166
+ 64 18750
+ 1169 18751
+ 1209 6374
+ 13494 18753
+ 6292 18754
= 18755 1
+ 1169 18750
+ 64 18757
+ 6292 18753
+ 13494 18759
= 18760 13512
= 18759 1
+ 1169 7166
+ 5346 18763
+ 6292 6374
+ 1209 18765
= 18766 12711
+ 6292 1
+ 1 6292
= 18768 18769
spec 15 1169 1777
spec 18770 7166 18771
refl 18764
law 18773
subst 18767 18763 18628 18772 18774
+ 6292 12711
+ 1209 18768
= 18776 18777
+ 6322 8
+ 6322 1
+ 5 18780
= 18779 18781
all 18782
spec 34 1169 1777
spec 18783 5346 18784
spec 18778 7166 18785
subst 18762 18764 18629 18775 18786
refl 18758
law 18788
subst 18761 18757 18629 18787 18789
+ 6292 13512
+ 13494 18768
= 18791 18792
spec 18783 64 18784
spec 18793 18750 18794
subst 18756 18758 18630 18790 18795
* 618 1
+ 7166 18797
+ 1169 18798
+ 6292 18618
= 18800 18768
= 18618 1
+ 64 5346
+ 7166 18803
+ 13494 1209
+ 6374 18805
= 18806 1
+ 7166 5346
+ 64 18808
+ 6374 1209
+ 13494 18810
= 18811 13512
spec 15733 5346 15734
refl 18809
law 18814
subst 18812 18808 18750 18813 18815
+ 6374 13512
= 18817 18661
spec 15912 64 15913
spec 18818 5346 18819
subst 18807 18809 18751 18816 18820
= 18618 14862
= 18617 1
* 18635 1
* 18637 5
= 18825 1
+ 59 1591
+ 69 13317
= 18828 1
+ 64 1591
+ 13494 13317
= 18831 13512
refl 18830
law 18833
subst 18832 1591 5346 13325 18834
= 18828 13329
refl 18827
law 18837
subst 18836 59 64 14922 18838
subst 18829 18830 18803 18835 18839
spec 18725 1 18731
subst 18826 18827 18803 18840 18841
= 18617 64
refl 18797
law 18844
subst 18843 618 18635 18743 18845
subst 18823 18824 18803 18842 18846
refl 18798
law 18848
subst 18822 18797 18803 18847 18849
subst 18802 18804 18751 18821 18850
refl 18799
law 18852
subst 18801 18798 18751 18851 18853
+ 1 18618
= 18619 18855
+ 18593 18798
refl 18857
law 18858
subst 18856 18593 1169 18683 18859
subst 18627 18799 18752 18854 18860
subst 18627 18752 18630 18796 18861
subst 18627 18630 18631 18749 18862
subst 18621 113 17 18626 18863
subst 18611 618 127 18616 18864
mp 18607 18608 18865
intro 18866
mp 18604 1777 18867
intro 18868
gen 18869
mp 116 1777 18870
intro 18871
dne 18872
mp 18598 1777 18873
intro 18874
gen 18875
mp 131 1777 18876
intro 18877
dne 18878
intro 18879
intro 18880
gen 18881
gen 18882
gen 18883
gen 18884
mp 158 18592 18885
intro 18886
+ 278 112
+ 18888 1
= 18889 133
imp 18890 89
all 18891
imp 18892 89
+ 255 127
+ 18894 1
= 18895 18888
imp 18896 89
all 18897
imp 18898 89
+ 18888 8
= 18900 133
spec 18897 8 1777
+ 18894 18
= 18903 10616
+ 12627 1
= 18903 18905
= 18903 1
+ 112 278
+ 5 18908
+ 1 18909
+ 618 113
+ 12627 10439
= 1 18912
= 18912 1
+ 18635 10616
+ 18637 18557
= 18916 1
+ 1 18908
+ 5 18918
spec 32 18908 13107
+ 278 10616
+ 5 18921
+ 255 18557
+ 17 18923
= 18924 25
= 18923 1
+ 1 18888
+ 5 18894
= 18928 8
spec 12946 112 12947
refl 18927
law 18931
subst 18929 18888 18908 18930 18932
+ 255 8
+ 5 3141
= 18934 18935
+ 262 8
+ 5 5546
= 18937 18938
all 18939
spec 34 278 1777
spec 18940 1 18941
spec 18936 112 18942
subst 18926 18927 18918 18933 18943
refl 18922
law 18945
subst 18925 18921 18918 18944 18946
+ 18637 1
+ 17 3141
= 18948 18949
spec 12741 278 12742
spec 18950 10616 18951
subst 18917 18922 18919 18947 18952
subst 18917 18919 18910 18920 18953
+ 18635 113
+ 18637 10439
= 18956 18948
refl 18955
law 18958
subst 18957 113 10616 18198 18959
+ 1 10439
= 18912 18961
refl 18911
law 18963
subst 18962 618 18635 18743 18964
subst 18914 18955 18915 18960 18965
subst 18914 18915 18910 18954 18966
subst 18913 18911 18910 18967 18964
+ 18908 13
+ 127 255
+ 18970 12793
= 18971 1
+ 1 18635
+ 112 18973
+ 5 18637
+ 127 18975
= 18976 1
+ 112 18635
+ 1 18978
+ 127 18637
+ 5 18980
= 18981 8
+ 127 25
= 18983 18543
spec 13249 5 13250
spec 18984 278 18985
refl 18979
law 18987
subst 18982 18978 18909 18986 18988
spec 13259 18635 13260
subst 18977 18979 18910 18989 18990
+ 278 13
+ 112 18992
+ 255 12793
+ 127 18994
= 18995 128
= 18994 1
+ 1 618
+ 5 12627
= 18999 8
refl 18998
law 19001
subst 19000 618 18635 18743 19002
spec 18936 5 18942
subst 18997 18998 18973 19003 19004
refl 18993
law 19006
subst 18996 18992 18973 19005 19007
+ 18970 1
+ 127 3141
= 19009 19010
+ 618 1
= 19012 13246
all 19013
spec 23 112 1777
spec 19014 278 19015
spec 19011 13 19016
subst 18972 18993 18974 19008 19017
subst 18972 18974 18910 18991 19018
+ 18908 8
+ 18970 18
= 19021 19009
refl 19020
law 19023
subst 19022 8 13 13049 19024
+ 1 18
= 18903 19026
refl 18900
law 19028
subst 19027 18888 18908 18930 19029
subst 18907 19020 18969 19025 19030
subst 18907 18969 18910 19019 19031
subst 18907 18910 18911 18968 19032
subst 18906 113 17 18626 19033
subst 18904 618 127 18616 19034
mp 18901 18902 19035
intro 19036
mp 18899 1777 19037
intro 19038
gen 19039
mp 116 1777 19040
intro 19041
dne 19042
mp 18893 1777 19043
intro 19044
gen 19045
mp 131 1777 19046
intro 19047
dne 19048
intro 19049
intro 19050
gen 19051
gen 19052
gen 19053
gen 19054
mp 145 18887 19055
intro 19056
= 13257 17
spec 17587 8 1777
+ 278 18
= 19060 1
= 19060 13
= 1 10303
subst 19063 10439 112 1777 10446
refl 112
law 19065
subst 14665 112 10439 19064 19066
+ 1 18557
+ 10303 5
= 1 19069
= 19069 1
+ 10613 5
= 19072 1
+ 5 11616
spec 32 127 13107
+ 17 618
= 19076 25
spec 13014 1 13015
refl 13258
law 19079
subst 19077 128 11616 19078 19080
+ 10613 1
+ 17 3136
= 19082 19083
spec 12741 127 12742
spec 19084 1 19085
subst 19073 13258 19074 19081 19086
subst 19073 19074 19068 19075 19087
= 19069 13
spec 13014 5 13015
refl 13561
law 19091
subst 19089 10439 18557 19090 19092
subst 19071 18566 19068 19088 19093
subst 19070 13561 19068 19094 19092
+ 127 13
+ 278 12793
= 19097 1
+ 5 10303
= 19099 8
refl 18961
law 19101
subst 19100 10439 18557 19090 19102
all 18936
spec 34 127 1777
spec 19104 1 19105
spec 13248 5 19106
subst 19098 18961 19068 19103 19107
= 19060 3136
refl 13257
law 19110
subst 19109 8 13 13049 19111
subst 19061 19096 19068 19108 19112
subst 19061 19068 13561 19095 19113
subst 19062 10439 112 19067 19114
subst 19061 113 17 18626 19115
mp 19058 19059 19116
intro 19117
mp 17589 1777 19118
intro 19119
gen 19120
mp 116 1777 19121
intro 19122
dne 19123
mp 12316 1777 19124
intro 19125
gen 19126
mp 116 1777 19127
intro 19128
dne 19129
intro 19130
intro 19131
gen 19132
gen 19133
gen 19134
mp 126 19057 19135
intro 19136
= 15445 1
spec 106 0 1777
= 15447 1
subst 19140 5 1 1777 15451
mp 19138 19139 19141
intro 19142
intro 19143
gen 19144
gen 19145
mp 111 19137 19146
intro 19147
= 7246 193
spec 100 51 1777
= 1 6
subst 19151 193 233 15489 18353
subst 15475 233 193 19152 15473
mp 19149 19150 19153
intro 19154
gen 19155
mp 103 19148 19156
intro 19157
spec 95 1 1777
spec 3 1 1777
mp 3 19159 19160
intro 19161
gen 19162
mp 98 19158 19163
intro 19164
= 7228 1
spec 90 0 1777
mp 19166 19167 15479
intro 19168
gen 19169
mp 93 19165 19170
intro 19171
* 69 193
* 5 193
* 17 19174
= 19173 19175
imp 84 19176
all 19177
* 59 0
* 1 0
* 5 19180
= 19179 19181
ind 84
* 69 0
= 19184 1
* 5 0
* 17 0
= 19187 70
= 1 19186
mul0 1
law 19190
refl 19180
law 19192
subst 19189 19180 0 19191 19193
refl 19186
law 19195
subst 19188 0 19180 19194 19196
= 1 19187
mul0 5
law 19199
subst 19198 19186 0 19200 19196
subst 17000 19186 19181 19197 19201
mul0 59
law 19203
subst 19185 0 19181 19202 19204
mp 19182 19183 19205
* 495 6
= 19207 1
+ 82 69
* 495 5
+ 19210 495
= 19211 1
+ 83 69
+ 16160 495
= 19214 1
+ 59 5
* 17 19216
+ 69 17
* 112 19218
= 19219 386
* 17 6
= 1 19221
mulS 5 1
law 19223
refl 19174
law 19225
subst 19222 19174 19216 19224 19226
refl 19217
law 19228
subst 19220 19216 19174 19227 19229
= 1 19219
+ 69 1
* 112 19232
+ 16160 386
= 19233 19234
spec 13695 59 13696
spec 19235 5 19236
subst 19231 19217 19213 19237 19229
subst 19215 19217 19175 19230 19238
= 19211 15225
refl 19209
law 19241
subst 19240 82 83 1777 19242
subst 19212 19213 19175 19239 19243
mulS 69 1
law 19245
subst 19208 19209 19175 19244 19246
intro 19247
gen 19248
mp 19178 19206 19249
gen 19250
gen 19251
mp 87 19172 19252
intro 19253
+ 112 17
* 19255 5
= 19256 1
* 1 18
* 5 19255
= 19259 1
+ 6198 64
+ 7166 13494
= 19262 1
+ 70 64
+ 148 13494
+ 148 1
= 19265 19266
spec 66 1 1777
spec 65 5 19268
refl 19264
law 19270
subst 19267 64 59 19269 19271
+ 1 13494
= 19262 19273
spec 65 17 19268
refl 19261
law 19276
subst 19274 6198 70 19275 19277
subst 19263 19264 77 19272 19278
* 5 113
+ 7166 59
= 19280 19281
spec 73 17 12889
spec 19282 5 19283
subst 19260 19261 77 19279 19284
* 19255 1
* 1 19255
= 19286 19287
spec 66 18 1777
spec 19288 1 19289
subst 19257 19258 77 19285 19290
gen 19291
gen 19292
gen 19293
mp 81 19254 19294
intro 19295
* 17 18377
* 17 193
+ 69 19298
= 19297 19299
imp 72 19300
all 19301
* 5 7228
+ 59 19186
= 19303 19304
ind 72
* 17 15445
= 19307 1
= 69 1
+ 59 0
+ 69 0
= 19311 19232
refl 19310
law 19313
subst 19312 0 19186 19201 19314
= 1 19311
add0 59
law 19317
subst 19316 19310 59 19318 19314
subst 19309 19310 19304 19315 19319
= 19307 70
refl 19303
law 19322
subst 19321 7228 1 15479 19323
subst 19308 59 19304 19320 19324
mp 19305 19306 19325
* 112 18391
= 19327 1
* 17 9
s 18
* 112 19330
= 19331 1
+ 68 17
* 112 18
+ 19334 112
= 19335 1
+ 71 17
+ 495 148
+ 19338 112
= 19339 1
+ 70 17
+ 69 19341
+ 148 112
+ 495 19343
+ 495 1
= 19344 19345
* 112 6
= 1 19347
mulS 17 1
law 19349
refl 19298
law 19351
subst 19348 19298 19341 19350 19352
refl 19342
law 19354
subst 19346 19341 19298 19353 19355
+ 19338 1
+ 495 19266
= 19357 19358
+ 13466 5
+ 19360 1
+ 13466 8
= 19361 19362
all 19363
spec 23 69 1777
spec 19364 70 19365
spec 19359 17 19366
subst 19340 19342 19299 19356 19367
= 19335 10616
refl 19333
law 19370
subst 19369 68 71 1777 19371
subst 19336 19337 19299 19368 19372
mulS 17 8
law 19374
subst 19332 19333 19299 19373 19375
= 19327 386
addS 5 1
law 19378
refl 19297
law 19380
subst 19377 18377 9 19379 19381
subst 19328 19329 19299 19376 19382
intro 19383
gen 19384
mp 19302 19326 19385
gen 19386
gen 19387
mp 75 19296 19388
intro 19389
= 19174 17026
imp 65 19391
all 19392
= 19180 48
ind 65
= 19186 1
* 0 5
= 1 19397
spec 49 1 1777
refl 48
law 19400
subst 19398 48 0 19399 19401
subst 19396 0 48 19402 19191
mp 19394 19395 19403
= 19221 1
= 19218 1
+ 64 5
* 6 17
= 1 19408
spec 62 1 1777
spec 61 5 19410
refl 17026
law 19412
subst 19409 17026 19407 19411 19413
= 19218 42
refl 19216
law 19416
subst 19415 59 64 1777 19417
subst 19406 19407 17026 19414 19418
subst 19405 19216 17026 19419 19224
intro 19420
gen 19421
mp 19393 19404 19422
gen 19423
mp 67 19390 19424
intro 19425
* 6 193
+ 19174 193
= 19427 19428
imp 61 19429
all 19430
+ 19180 0
= 17142 19432
ind 61
= 17146 1
+ 19186 0
= 1 19436
add0 19180
law 19438
refl 19432
law 19440
subst 19437 19432 19180 19439 19441
subst 17000 19180 19432 19442 19194
subst 19435 0 19432 19443 17150
mp 19433 19434 19444
* 168 6
= 19446 1
+ 15697 168
= 19448 1
+ 60 6
+ 69 5
+ 19451 168
= 19452 1
+ 60 5
s 19454
+ 19451 17
s 19456
= 19457 1
+ 19216 1
s 19459
+ 19218 5
s 19461
= 19462 1
+ 19216 193
+ 19218 6
= 19465 18379
refl 19464
law 19467
subst 19466 19216 19174 19227 19468
= 1 19465
addS 19216 1
law 19471
subst 19470 19464 19460 19472 19468
subst 19463 19464 19428 19469 19473
= 19457 193
+ 19451 1
+ 19232 5
= 19476 19477
+ 589 1
+ 19345 5
= 19479 19480
all 19481
spec 29 59 1777
spec 19482 1 19483
spec 19478 5 19484
refl 19455
law 19486
subst 19475 19454 19459 19485 19487
subst 19458 19460 19428 19474 19488
addS 60 5
law 19490
subst 19453 19455 19428 19489 19491
= 19448 18383
subst 19493 58 60 1777 17270
subst 19449 19450 19428 19492 19494
mulS 6 1
law 19496
subst 19447 17268 19428 19495 19497
intro 19498
gen 19499
mp 19431 19445 19500
gen 19501
mp 63 19426 19502
intro 19503
* 51 193
= 19505 193
imp 56 19506
all 19507
* 51 0
= 19509 0
ind 56
mul0 51
law 19512
mp 19510 19511 19513
* 51 6
= 19515 1
+ 55 51
+ 234 51
= 19518 1
+ 55 0
s 19520
+ 234 0
s 19522
= 19523 1
s 55
= 235 193
refl 19525
law 19527
subst 19526 55 1 1777 19528
= 19523 193
add0 55
law 19531
refl 19521
law 19533
subst 19530 19520 55 19532 19534
subst 19524 19525 193 19529 19535
addS 55 0
law 19537
subst 19519 19521 193 19536 19538
mulS 51 1
law 19540
subst 19516 19517 193 19539 19541
intro 19542
gen 19543
mp 19508 19514 19544
mp 57 19504 19545
intro 19546
= 12835 1
+ 19180 1
+ 19186 5
= 19550 1
= 19550 13
refl 19549
law 19553
subst 19552 19180 0 19191 19554
subst 19551 2 1 19160 19555
mulS 1 0
law 19557
subst 19548 19549 1 19556 19558
gen 19559
mp 54 19547 19560
intro 19561
* 0 193
= 19563 0
imp 49 19564
all 19565
* 0 0
= 19567 0
ind 49
mul0 0
law 19570
mp 19568 19569 19571
* 0 6
= 19573 1
+ 48 0
+ 19397 0
= 19576 1
add0 48
law 19578
subst 19577 48 0 1777 19579
mulS 0 1
law 19581
subst 19574 19575 0 19580 19582
intro 19583
gen 19584
mp 19566 19572 19585
mp 50 19562 19586
intro 19587
= 113 25
imp 19589 11613
= 128 8
= 127 5
imp 19591 19592
all 19593
spec 40 17 1777
spec 19594 5 19595
spec 19590 1 19596
= 135 1
= 18439 1
spec 14 5 15472
subst 19599 13 8 19600 1777
subst 19598 42 8 19601 18475
mp 36 19597 19602
intro 19603
gen 19604
gen 19605
gen 19606
mp 47 19588 19607
intro 19608
+ 17 193
= 19610 18377
imp 19611 37
imp 38 19612
all 19613
= 15445 7228
imp 19615 104
ind 38
subst 19140 7228 1 15479 1777
subst 6797 15445 1 19618 18396
intro 19619
mp 19616 19617 19620
= 18434 9
inj 25 8
law 19623
+ 112 6
= 19625 1
subst 19626 18377 9 19379 1777
= 1 19625
addS 17 1
law 19629
refl 19610
law 19631
subst 19628 19610 18434 19630 19632
subst 18437 19610 9 19627 19633
mp 19622 19624 19634
mp 36 1777 19635
intro 19636
intro 19637
gen 19638
mp 19614 19621 19639
gen 19640
gen 19641
mp 41 19609 19642
intro 19643
+ 112 18
= 19645 1
+ 19255 5
= 19647 1
+ 12793 1
+ 17 112
+ 19650 1
= 19651 13539
spec 12741 17 12742
spec 19652 1 19653
= 19647 13
spec 10617 5 10618
refl 19
law 19657
subst 19655 18 12793 19656 19658
subst 19648 19649 31 19654 19659
= 1 19647
+ 19255 1
= 19662 13538
spec 13563 5 13564
spec 19663 1 19664
subst 19661 19 20 19665 19658
subst 19646 19 31 19660 19666
gen 19667
gen 19668
gen 19669
mp 35 19644 19670
intro 19671
+ 17 13
+ 135 17
= 1 19674
spec 13563 1 13564
spec 12740 5 19676
refl 26
law 19678
subst 19675 26 19673 19677 19679
= 19645 113
refl 20
law 19682
subst 19681 8 13 13049 19683
subst 19646 19673 26 19680 19684
subst 19648 20 26 19685 19665
gen 19686
gen 19687
gen 19688
mp 30 19672 19689
intro 19690
+ 18 193
+ 17 18377
= 19692 19693
imp 21 19694
all 19695
+ 8 0
+ 5 7228
= 19697 19698
ind 21
+ 18 0
= 19701 1
= 18 25
= 1 15445
refl 7228
law 19705
subst 19704 7228 1 15479 19706
refl 8
law 19708
subst 19703 1 7228 19707 19709
add0 8
law 19711
subst 19702 8 19698 19710 19712
mp 19699 19700 19713
+ 19255 6
= 19715 1
s 19
s 19647
= 19718 1
s 20
s 19645
= 19721 1
+ 17 9
+ 112 19330
= 19724 113
= 1 18391
subst 19726 18377 9 19379 18407
refl 19723
law 19728
subst 19725 9 18377 19727 19729
= 1 19724
addS 17 8
law 19732
subst 19731 19723 19720 19733 19729
subst 19722 19723 19693 19730 19734
= 19718 193
refl 19717
law 19737
subst 19736 19 20 1777 19738
subst 19719 19720 19693 19735 19739
addS 18 1
law 19741
subst 19716 19717 19693 19740 19742
intro 19743
gen 19744
mp 19696 19714 19745
gen 19746
gen 19747
mp 24 19691 19748
intro 19749
= 18377 15415
imp 14 19751
all 19752
= 7228 2
ind 14
+ 0 5
= 1 19756
refl 2
law 19758
subst 19757 2 1 19160 19759
subst 19138 1 2 19760 15479
mp 19754 19755 19761
= 19330 1
s 13
= 1 15418
spec 11 1 1777
spec 10 5 19766
subst 19765 15415 19764 19767 15491
= 19330 193
refl 9
law 19770
subst 19769 8 13 1777 19771
subst 19763 19764 15415 19768 19772
subst 18392 9 15415 19773 19379
intro 19774
gen 19775
mp 19753 19762 19776
gen 19777
mp 16 19750 19778
intro 19779
+ 6 193
s 18377
= 19781 19782
imp 10 19783
all 19784
+ 193 0
= 19786 15476
ind 10
+ 6 0
= 19789 1
subst 18328 1 7228 19707 18353
add0 193
law 19792
subst 19790 193 15476 19791 19793
mp 19787 19788 19794
+ 168 6
= 19796 1
s 7
s 15421
= 19799 1
s 9
s 19330
= 19802 193
refl 19801
law 19804
subst 19803 9 18377 19727 19805
= 19799 193
refl 19798
law 19808
subst 19807 7 9 1777 19809
subst 19800 19801 19782 19806 19810
addS 6 1
law 19812
subst 19797 19798 19782 19811 19813
intro 19814
gen 19815
mp 19785 19795 19816
gen 19817
mp 12 19780 19818
intro 19819
+ 0 193
= 19821 193
imp 3 19822
all 19823
= 18093 0
ind 3
mp 19825 19826 18095
+ 0 6
= 19828 1
s 2
s 19756
= 19831 193
refl 19830
law 19833
subst 19832 2 1 1777 19834
addS 0 1
law 19836
subst 19829 19830 193 19835 19837
intro 19838
gen 19839
mp 19824 19827 19840
mp 4 19820 19841"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ ((n11 * n0) + (n1 * n12))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + ((n11 * n0) + (n1 * n12)))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + (n12 * n0))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + (n12 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n3 + n6) = n4) → False)) → False))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ ((n11 * n0) + (n1 * n12))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + ((n11 * n0) + (n1 * n12)))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + (n12 * n0))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + (n12 * n0))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n5)))))))))))) → (∃ n6 : Nat, ((n3 + n6) = n4)))))))))))) :=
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
