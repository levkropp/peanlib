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
= 42 0
imp 43 9
all 44
imp 45 9
s 31
+ 47 3
v n6
* 41 49
s 50
= 48 51
imp 52 9
all 53
imp 54 9
v n7
* 3 51
+ 57 31
= 56 58
imp 59 9
all 60
imp 61 9
imp 62 9
imp 55 63
imp 64 9
s 24
+ 66 3
* 41 13
s 68
= 67 69
imp 70 9
all 71
imp 72 9
v n5
* 3 69
+ 75 24
= 74 76
imp 77 9
all 78
imp 79 9
imp 80 9
imp 73 81
imp 82 9
v n9
* 31 84
v n8
* 86 24
+ 85 87
s 88
+ 89 3
s 41
* 91 49
s 92
= 90 93
imp 94 9
all 95
imp 96 9
* 3 93
+ 98 88
= 56 99
imp 100 9
all 101
imp 102 9
imp 103 9
imp 97 104
imp 105 9
* 24 84
+ 31 107
s 108
+ 109 3
* 91 13
s 111
= 110 112
imp 113 9
all 114
imp 115 9
* 3 112
+ 117 108
= 74 118
imp 119 9
all 120
imp 121 9
imp 122 9
imp 116 123
imp 124 9
imp 125 9
imp 106 126
imp 127 9
imp 83 128
imp 65 129
imp 46 130
all 131
all 132
all 133
imp 40 9
imp 22 135
imp 136 9
imp 137 9
imp 134 138
imp 139 9
imp 140 9
imp 40 141
imp 142 9
imp 143 9
imp 22 144
imp 145 9
imp 146 9
all 147
imp 148 9
imp 149 9
all 150
imp 151 9
imp 152 9
all 153
imp 154 9
imp 155 9
all 156
imp 157 9
all 158
all 159
v n11
* 31 161
v n10
* 163 24
+ 162 164
s 165
+ 166 3
= 167 93
imp 168 9
all 169
imp 170 9
+ 98 165
= 56 172
imp 173 9
all 174
imp 175 9
imp 176 9
imp 171 177
imp 178 9
* 24 161
+ 31 180
s 181
+ 182 3
= 183 112
imp 184 9
all 185
imp 186 9
+ 117 181
= 74 188
imp 189 9
all 190
imp 191 9
imp 192 9
imp 187 193
imp 194 9
imp 195 9
imp 179 196
imp 197 9
imp 83 198
imp 65 199
imp 46 200
all 201
all 202
all 203
s 49
+ 205 3
= 206 7
imp 207 9
all 208
imp 209 9
+ 14 49
= 13 211
imp 212 9
all 213
imp 214 9
imp 215 9
imp 210 216
imp 217 9
s 74
+ 219 3
= 220 26
imp 221 9
all 222
imp 223 9
+ 32 74
= 31 225
imp 226 9
all 227
imp 228 9
imp 229 9
imp 224 230
imp 231 9
imp 232 9
imp 218 233
imp 234 9
imp 235 9
imp 204 236
imp 237 9
imp 238 9
imp 40 239
imp 240 9
imp 241 9
imp 22 242
imp 243 9
imp 244 9
all 245
imp 246 9
imp 247 9
all 248
imp 249 9
imp 250 9
all 251
imp 252 9
imp 253 9
all 254
imp 255 9
= 24 1
= 3 0
imp 258 9
imp 257 259
imp 260 9
imp 256 261
all 262
all 263
all 264
all 265
= 42 163
imp 267 9
all 268
imp 269 9
v n12
* 31 271
* 161 24
+ 272 273
s 274
+ 275 3
= 276 93
imp 277 9
all 278
imp 279 9
+ 98 274
= 56 281
imp 282 9
all 283
imp 284 9
imp 285 9
imp 280 286
imp 287 9
* 24 271
+ 31 289
s 290
+ 291 3
= 292 112
imp 293 9
all 294
imp 295 9
+ 117 290
= 74 297
imp 298 9
all 299
imp 300 9
imp 301 9
imp 296 302
imp 303 9
imp 304 9
imp 288 305
imp 306 9
imp 83 307
imp 65 308
imp 270 309
all 310
all 311
all 312
s 56
* 314 5
s 315
= 206 316
imp 317 9
all 318
imp 319 9
* 3 316
+ 321 49
= 13 322
imp 323 9
all 324
imp 325 9
imp 326 9
imp 320 327
imp 328 9
* 314 24
s 330
= 220 331
imp 332 9
all 333
imp 334 9
* 3 331
+ 336 74
= 31 337
imp 338 9
all 339
imp 340 9
imp 341 9
imp 335 342
imp 343 9
imp 344 9
imp 329 345
imp 346 9
imp 347 9
imp 313 348
imp 349 9
imp 350 9
imp 40 351
imp 352 9
imp 353 9
imp 22 354
imp 355 9
imp 356 9
all 357
imp 358 9
imp 359 9
all 360
imp 361 9
imp 362 9
all 363
imp 364 9
imp 365 9
all 366
imp 367 9
s 163
= 42 369
imp 370 9
all 371
imp 372 9
imp 373 309
all 374
all 375
all 376
* 49 84
* 86 74
+ 378 379
s 380
+ 381 3
s 314
* 383 5
s 384
= 382 385
imp 386 9
all 387
imp 388 9
* 3 385
+ 390 380
= 13 391
imp 392 9
all 393
imp 394 9
imp 395 9
imp 389 396
imp 397 9
* 74 84
+ 49 399
s 400
+ 401 3
* 383 24
s 403
= 402 404
imp 405 9
all 406
imp 407 9
* 3 404
+ 409 400
= 31 410
imp 411 9
all 412
imp 413 9
imp 414 9
imp 408 415
imp 416 9
imp 417 9
imp 398 418
imp 419 9
imp 420 9
imp 377 421
imp 422 9
imp 423 9
imp 40 424
imp 425 9
imp 426 9
imp 22 427
imp 428 9
imp 429 9
all 430
imp 431 9
imp 432 9
all 433
imp 434 9
imp 435 9
all 436
imp 437 9
imp 438 9
all 439
imp 440 9
imp 368 441
all 442
all 443
all 444
all 445
all 446
imp 368 9
all 448
imp 449 9
imp 450 9
all 451
imp 452 9
all 453
all 454
all 455
= 42 271
imp 457 9
all 458
imp 459 9
v n14
* 31 461
v n13
* 463 24
+ 462 464
s 465
+ 466 3
= 467 93
imp 468 9
all 469
imp 470 9
+ 98 465
= 56 472
imp 473 9
all 474
imp 475 9
imp 476 9
imp 471 477
imp 478 9
* 24 461
+ 31 480
s 481
+ 482 3
= 483 112
imp 484 9
all 485
imp 486 9
+ 117 481
= 74 488
imp 489 9
all 490
imp 491 9
imp 492 9
imp 487 493
imp 494 9
imp 495 9
imp 479 496
imp 497 9
imp 83 498
imp 65 499
imp 460 500
all 501
all 502
all 503
s 86
+ 505 3
s 84
* 507 5
s 508
= 506 509
imp 510 9
all 511
imp 512 9
* 3 509
+ 514 86
= 13 515
imp 516 9
all 517
imp 518 9
imp 519 9
imp 513 520
imp 521 9
+ 314 3
* 507 24
s 524
= 523 525
imp 526 9
all 527
imp 528 9
* 3 525
+ 530 56
= 31 531
imp 532 9
all 533
imp 534 9
imp 535 9
imp 529 536
imp 537 9
imp 538 9
imp 522 539
imp 540 9
imp 541 9
imp 504 542
imp 543 9
imp 544 9
imp 40 545
imp 546 9
imp 547 9
imp 22 548
imp 549 9
imp 550 9
all 551
imp 552 9
imp 553 9
all 554
imp 555 9
imp 556 9
all 557
imp 558 9
imp 559 9
all 560
imp 561 9
= 206 509
imp 563 9
all 564
imp 565 9
+ 514 49
= 13 567
imp 568 9
all 569
imp 570 9
imp 571 9
imp 566 572
imp 573 9
= 220 525
imp 575 9
all 576
imp 577 9
+ 530 74
= 31 579
imp 580 9
all 581
imp 582 9
imp 583 9
imp 578 584
imp 585 9
imp 586 9
imp 574 587
imp 588 9
imp 589 9
imp 504 590
imp 591 9
imp 592 9
imp 40 593
imp 594 9
imp 595 9
imp 22 596
imp 597 9
imp 598 9
all 599
imp 600 9
imp 601 9
all 602
imp 603 9
imp 604 9
all 605
imp 606 9
imp 607 9
all 608
imp 609 9
= 5 24
= 31 3
imp 612 9
imp 611 613
imp 614 9
imp 610 615
imp 562 616
all 617
all 618
all 619
all 620
all 621
all 622
all 623
s 271
= 42 625
imp 626 9
all 627
imp 628 9
imp 629 500
all 630
all 631
all 632
s 507
* 634 5
s 635
= 206 636
imp 637 9
all 638
imp 639 9
* 3 636
+ 641 49
= 13 642
imp 643 9
all 644
imp 645 9
imp 646 9
imp 640 647
imp 648 9
* 634 24
s 650
= 220 651
imp 652 9
all 653
imp 654 9
* 3 651
+ 656 74
= 31 657
imp 658 9
all 659
imp 660 9
imp 661 9
imp 655 662
imp 663 9
imp 664 9
imp 649 665
imp 666 9
imp 667 9
imp 633 668
imp 669 9
imp 670 9
imp 40 671
imp 672 9
imp 673 9
imp 22 674
imp 675 9
imp 676 9
all 677
imp 678 9
imp 679 9
all 680
imp 681 9
imp 682 9
all 683
imp 684 9
imp 685 9
all 686
imp 687 9
* 5 49
* 74 31
+ 689 690
= 24 691
* 31 49
+ 5 693
= 3 694
imp 695 9
imp 692 696
imp 697 9
imp 688 698
imp 562 699
all 700
all 701
all 702
all 703
all 704
all 705
all 706
imp 707 9
imp 624 708
imp 709 9
imp 710 9
imp 456 711
imp 712 9
imp 713 9
imp 447 714
imp 715 9
imp 716 9
imp 266 717
imp 718 9
imp 719 9
imp 160 720
imp 721 9"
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
= 7 17
imp 365 89
all 366
imp 367 89
imp 200 368
all 369
all 370
s 127
+ 372 1
s 278
= 373 374
imp 375 89
all 376
imp 377 89
* 372 5
+ 379 112
= 380 278
* 372 1
+ 382 17
= 383 278
imp 384 204
imp 381 385
imp 378 386
all 387
all 388
all 389
all 390
all 391
all 392
= 169 249
imp 394 89
all 395
imp 396 89
* 249 1
+ 398 17
= 399 127
imp 400 89
all 401
imp 402 89
imp 403 89
imp 397 404
imp 405 89
= 7 249
imp 407 89
all 408
imp 409 89
+ 398 5
= 411 127
imp 412 89
all 413
imp 414 89
imp 415 89
imp 410 416
imp 417 89
imp 418 104
imp 406 419
all 420
all 421
all 422
all 423
* 168 112
s 425
= 7 426
imp 427 89
all 428
imp 429 89
* 1 426
+ 431 5
= 127 432
imp 433 89
all 434
imp 435 89
imp 436 89
imp 430 437
imp 438 89
* 426 1
+ 440 5
= 441 127
imp 442 89
all 443
imp 444 89
imp 445 89
imp 430 446
imp 447 89
imp 439 448
all 449
all 450
all 451
all 452
= 169 273
imp 454 89
all 455
imp 456 89
+ 279 17
= 278 458
imp 459 89
all 460
imp 461 89
imp 462 89
imp 457 463
imp 464 89
imp 287 104
imp 465 466
all 467
all 468
all 469
all 470
all 471
v n11
* 17 473
v n10
* 475 5
+ 474 476
s 477
+ 478 1
= 479 297
imp 480 89
all 481
imp 482 89
+ 302 477
= 262 484
imp 485 89
all 486
imp 487 89
imp 488 89
imp 483 489
imp 490 89
* 5 473
+ 17 492
s 493
+ 494 1
= 495 316
imp 496 89
all 497
imp 498 89
+ 321 493
= 278 500
imp 501 89
all 502
imp 503 89
imp 504 89
imp 499 505
imp 506 89
imp 507 89
imp 491 508
imp 509 89
imp 287 510
imp 271 511
imp 254 512
all 513
all 514
all 515
s 255
+ 517 1
= 518 219
imp 519 89
all 520
imp 521 89
+ 224 255
= 127 523
imp 524 89
all 525
imp 526 89
imp 527 89
imp 522 528
imp 529 89
+ 374 1
= 531 235
imp 532 89
all 533
imp 534 89
+ 240 278
= 17 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 535 541
imp 542 89
imp 543 89
imp 530 544
imp 545 89
imp 546 89
imp 516 547
imp 548 89
imp 549 89
imp 248 550
imp 551 89
imp 552 89
imp 232 553
imp 554 89
imp 555 89
all 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 561 89
all 562
imp 563 89
imp 564 89
all 565
imp 566 89
= 5 51
imp 568 192
imp 569 89
imp 567 570
all 571
all 572
all 573
all 574
= 233 6
imp 576 89
all 577
imp 578 89
all 579
= 233 17
imp 581 89
all 582
imp 583 89
= 233 5
imp 585 89
all 586
imp 587 89
= 233 69
imp 589 89
all 590
imp 591 89
imp 588 592
imp 584 593
all 594
all 595
* 112 1
= 597 17
imp 598 89
all 599
imp 600 89
= 597 69
imp 602 89
all 603
imp 604 89
imp 601 605
all 606
all 607
all 608
imp 173 108
all 610
all 611
= 25 69
imp 613 89
all 614
imp 615 89
imp 588 616
all 617
all 618
= 8 112
imp 620 89
all 621
imp 622 89
= 59 17
imp 624 89
all 625
imp 626 89
imp 623 627
imp 588 628
all 629
imp 121 89
imp 630 631
imp 632 89
imp 633 89
imp 588 634
imp 635 89
imp 636 89
all 637
imp 638 89
all 639
all 640
= 411 17
imp 642 89
all 643
imp 644 89
imp 645 89
imp 410 646
imp 647 89
imp 648 89
all 649
imp 650 89
all 651
all 652
imp 448 439
all 654
all 655
all 656
all 657
imp 439 89
all 659
imp 660 89
all 661
all 662
all 663
imp 588 197
all 665
* 5 5
* 5 667
s 668
= 58 669
imp 670 89
all 671
imp 672 89
imp 588 673
all 674
* 112 17
* 676 59
* 148 70
= 677 678
all 679
all 680
all 681
all 682
= 233 127
imp 684 89
all 685
imp 686 89
= 8 127
imp 688 89
all 689
imp 690 89
= 59 278
imp 692 89
all 693
imp 694 89
imp 691 695
imp 588 696
all 697
= 25 112
imp 699 89
all 700
imp 701 89
* 168 278
s 703
* 704 5
* 249 278
s 706
* 707 1
s 708
= 705 709
imp 710 89
all 711
imp 712 89
imp 713 89
all 714
imp 715 89
imp 368 716
imp 702 717
imp 698 718
imp 687 719
all 720
all 721
all 722
all 723
s 70
* 5 725
+ 726 1
* 17 727
s 728
s 69
* 730 725
= 729 731
all 732
all 733
all 734
= 59 112
imp 736 89
all 737
imp 738 89
imp 204 739
imp 588 740
all 741
= 7 112
imp 743 89
all 744
imp 745 89
* 6 127
s 747
* 748 1
* 273 17
s 750
= 749 751
imp 752 89
all 753
imp 754 89
imp 746 755
all 756
imp 757 89
all 758
imp 759 89
imp 742 760
imp 584 761
all 762
all 763
s 398
+ 676 5
* 765 766
+ 17 767
* 1 766
+ 769 17
* 770 249
+ 771 5
= 768 772
all 773
all 774
all 775
all 776
* 273 1
= 778 5
imp 779 89
all 780
imp 781 89
+ 278 5
= 783 458
imp 784 89
all 785
imp 786 89
imp 787 89
imp 457 788
imp 789 89
imp 782 790
imp 465 791
all 792
all 793
all 794
all 795
all 796
= 233 112
imp 798 89
all 799
imp 800 89
= 59 127
imp 802 89
all 803
imp 804 89
imp 623 805
imp 588 806
all 807
= 5 458
imp 809 89
all 810
imp 811 89
imp 812 89
imp 457 813
imp 814 89
= 169 278
imp 816 89
all 817
imp 818 89
* 168 255
s 820
= 7 821
imp 822 89
all 823
imp 824 89
* 1 821
+ 826 5
= 262 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 825 832
imp 833 89
= 112 827
imp 835 89
all 836
imp 837 89
imp 838 89
imp 825 839
imp 840 89
imp 834 841
imp 819 842
all 843
all 844
imp 845 89
imp 815 846
imp 847 89
imp 848 89
all 849
imp 850 89
imp 623 851
imp 808 852
imp 801 853
all 854
all 855
all 856
all 857
imp 439 691
all 859
all 860
all 861
all 862
= 128 5
imp 864 89
all 865
imp 866 89
* 168 127
s 868
= 7 869
imp 870 89
all 871
imp 872 89
* 1 869
+ 874 5
= 112 875
imp 876 89
all 877
imp 878 89
imp 879 89
imp 873 880
imp 881 89
imp 834 882
imp 819 883
all 884
all 885
imp 886 89
all 887
imp 888 89
imp 867 889
imp 630 890
imp 588 891
all 892
all 893
all 894
all 895
s 379
= 250 897
imp 898 89
all 899
imp 900 89
* 1 897
+ 902 112
= 17 903
imp 904 89
all 905
imp 906 89
imp 907 89
imp 901 908
imp 909 89
= 169 255
imp 911 89
all 912
imp 913 89
* 168 262
s 915
= 7 916
imp 917 89
all 918
imp 919 89
* 1 916
+ 921 5
= 290 922
imp 923 89
all 924
imp 925 89
imp 926 89
imp 920 927
imp 928 89
imp 929 439
imp 914 930
all 931
all 932
imp 933 89
imp 910 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 939 89
all 940
imp 941 89
all 942
all 943
all 944
all 945
* 168 290
s 947
= 7 948
imp 949 89
all 950
imp 951 89
* 1 948
+ 953 5
= 288 954
imp 955 89
all 956
imp 957 89
imp 958 89
imp 952 959
imp 960 89
imp 961 834
imp 819 962
all 963
all 964
= 169 112
imp 966 89
all 967
imp 968 89
= 278 875
imp 970 89
all 971
imp 972 89
imp 973 89
imp 873 974
imp 975 89
imp 976 834
imp 969 977
imp 965 978
all 979
all 980
all 981
all 982
all 983
all 984
all 985
= 250 475
imp 987 89
all 988
imp 989 89
v n12
* 17 991
* 473 5
+ 992 993
s 994
+ 995 1
= 996 297
imp 997 89
all 998
imp 999 89
+ 302 994
= 262 1001
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
imp 1000 1006
imp 1007 89
* 5 991
+ 17 1009
s 1010
+ 1011 1
= 1012 316
imp 1013 89
all 1014
imp 1015 89
+ 321 1010
= 278 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1016 1022
imp 1023 89
imp 1024 89
imp 1008 1025
imp 1026 89
imp 287 1027
imp 271 1028
imp 990 1029
all 1030
all 1031
all 1032
s 262
* 1034 112
s 1035
= 518 1036
imp 1037 89
all 1038
imp 1039 89
* 1 1036
+ 1041 255
= 127 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
imp 1040 1047
imp 1048 89
* 1034 5
s 1050
= 531 1051
imp 1052 89
all 1053
imp 1054 89
* 1 1051
+ 1056 278
= 17 1057
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
imp 1055 1062
imp 1063 89
imp 1064 89
imp 1049 1065
imp 1066 89
imp 1067 89
imp 1033 1068
imp 1069 89
imp 1070 89
imp 248 1071
imp 1072 89
imp 1073 89
imp 232 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
s 475
= 250 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 1029
all 1094
all 1095
all 1096
* 255 288
* 290 278
+ 1098 1099
s 1100
+ 1101 1
s 1034
* 1103 112
s 1104
= 1102 1105
imp 1106 89
all 1107
imp 1108 89
* 1 1105
+ 1110 1100
= 127 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 1109 1116
imp 1117 89
* 278 288
+ 255 1119
s 1120
+ 1121 1
* 1103 5
s 1123
= 1122 1124
imp 1125 89
all 1126
imp 1127 89
* 1 1124
+ 1129 1120
= 17 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 1128 1135
imp 1136 89
imp 1137 89
imp 1118 1138
imp 1139 89
imp 1140 89
imp 1097 1141
imp 1142 89
imp 1143 89
imp 248 1144
imp 1145 89
imp 1146 89
imp 232 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1088 1161
all 1162
all 1163
all 1164
all 1165
all 1166
imp 1088 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
all 1173
all 1174
all 1175
= 518 1105
imp 1177 89
all 1178
imp 1179 89
+ 1110 255
= 127 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1180 1186
imp 1187 89
= 531 1124
imp 1189 89
all 1190
imp 1191 89
+ 1129 278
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
imp 1097 1204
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
= 250 991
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
= 518 1275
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
= 531 1290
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
+ 1034 1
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
s 991
= 250 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 1268
all 1423
all 1424
all 1425
s 1273
* 1427 112
s 1428
= 518 1429
imp 1430 89
all 1431
imp 1432 89
* 1 1429
+ 1434 255
= 127 1435
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
imp 1433 1440
imp 1441 89
* 1427 5
s 1443
= 531 1444
imp 1445 89
all 1446
imp 1447 89
* 1 1444
+ 1449 278
= 17 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
imp 1448 1455
imp 1456 89
imp 1457 89
imp 1442 1458
imp 1459 89
imp 1460 89
imp 1426 1461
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
* 112 255
* 278 17
+ 1482 1483
= 5 1484
* 17 255
+ 112 1486
= 1 1487
imp 1488 89
imp 1485 1489
imp 1490 89
imp 1481 1491
imp 1403 1492
all 1493
all 1494
all 1495
all 1496
all 1497
all 1498
all 1499
imp 1500 89
imp 1417 1501
imp 1502 89
imp 1503 89
imp 1176 1504
imp 1505 89
imp 1506 89
imp 1167 1507
imp 1508 89
imp 1509 89
imp 575 1510
imp 1511 89
hyp
mp 364 1513 1513
mp 575 1513 1513
mp 1167 1513 1513
mp 1176 1513 1513
mp 1417 1513 1513
mp 1500 1518 1513
intro 1519
mp 1503 1517 1520
intro 1521
mp 1506 1516 1522
intro 1523
mp 1509 1515 1524
intro 1525
mp 1512 1514 1526
intro 1527
intro 1528
= 250 1229
imp 1530 89
all 1531
imp 1532 89
v n16
* 17 1534
v n15
* 1536 5
+ 1535 1537
s 1538
+ 1539 1
= 1540 297
imp 1541 89
all 1542
imp 1543 89
+ 302 1538
= 262 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1544 1550
imp 1551 89
* 5 1534
+ 17 1553
s 1554
+ 1555 1
= 1556 316
imp 1557 89
all 1558
imp 1559 89
+ 321 1554
= 278 1561
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 1560 1566
imp 1567 89
imp 1568 89
imp 1552 1569
imp 1570 89
imp 287 1571
imp 271 1572
imp 1533 1573
all 1574
all 1575
all 1576
s 473
* 1578 112
s 1579
= 518 1580
imp 1581 89
all 1582
imp 1583 89
* 1 1580
+ 1585 255
= 127 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 1584 1591
imp 1592 89
* 1578 5
s 1594
= 531 1595
imp 1596 89
all 1597
imp 1598 89
* 1 1595
+ 1600 278
= 17 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1599 1606
imp 1607 89
imp 1608 89
imp 1593 1609
imp 1610 89
imp 1611 89
imp 1577 1612
imp 1613 89
imp 1614 89
imp 248 1615
imp 1616 89
imp 1617 89
imp 232 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
* 5 290
* 262 1
+ 1633 1634
= 112 1635
* 1 290
+ 5 1637
= 17 1638
imp 1639 89
imp 1636 1640
imp 1641 89
imp 1642 89
imp 1632 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
all 1649
s 1231
= 250 1651
imp 1652 89
all 1653
imp 1654 89
* 17 1536
* 1229 5
+ 1656 1657
s 1658
+ 1659 1
= 1660 297
imp 1661 89
all 1662
imp 1663 89
+ 302 1658
= 262 1665
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
imp 1664 1670
imp 1671 89
* 5 1536
+ 17 1673
s 1674
+ 1675 1
= 1676 316
imp 1677 89
all 1678
imp 1679 89
+ 321 1674
= 278 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1680 1686
imp 1687 89
imp 1688 89
imp 1672 1689
imp 1690 89
imp 287 1691
imp 271 1692
imp 1655 1693
all 1694
all 1695
all 1696
s 1089
* 1698 112
s 1699
= 1367 1700
imp 1701 89
all 1702
imp 1703 89
* 1 1700
+ 1705 262
= 127 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 1704 1711
imp 1712 89
* 1698 5
s 1714
= 531 1715
imp 1716 89
all 1717
imp 1718 89
* 1 1715
+ 1720 278
= 17 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1719 1726
imp 1727 89
imp 1728 89
imp 1713 1729
imp 1730 89
imp 1731 89
imp 1697 1732
imp 1733 89
imp 1734 89
imp 248 1735
imp 1736 89
imp 1737 89
imp 232 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
= 250 1536
imp 1753 89
all 1754
imp 1755 89
v n17
* 17 1757
* 1534 5
+ 1758 1759
s 1760
+ 1761 1
= 1762 297
imp 1763 89
all 1764
imp 1765 89
+ 302 1760
= 262 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
imp 1766 1772
imp 1773 89
* 5 1757
+ 17 1775
s 1776
+ 1777 1
= 1778 316
imp 1779 89
all 1780
imp 1781 89
+ 321 1776
= 278 1783
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1782 1788
imp 1789 89
imp 1790 89
imp 1774 1791
imp 1792 89
imp 287 1793
imp 271 1794
imp 1756 1795
all 1796
all 1797
all 1798
* 1418 112
s 1800
= 518 1801
imp 1802 89
all 1803
imp 1804 89
* 1 1801
+ 1806 255
= 127 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1805 1812
imp 1813 89
* 1418 5
s 1815
= 531 1816
imp 1817 89
all 1818
imp 1819 89
* 1 1816
+ 1821 278
= 17 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 1820 1827
imp 1828 89
imp 1829 89
imp 1814 1830
imp 1831 89
imp 1832 89
imp 1799 1833
imp 1834 89
imp 1835 89
imp 248 1836
imp 1837 89
imp 1838 89
imp 232 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
* 290 1
+ 311 1854
= 127 1855
* 1 288
+ 5 1857
= 17 1858
imp 1859 89
imp 1856 1860
imp 1861 89
imp 1862 89
imp 1853 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1752 1871
s 1229
= 250 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 1573
all 1878
all 1879
all 1880
s 1578
* 1882 112
s 1883
= 518 1884
imp 1885 89
all 1886
imp 1887 89
* 1 1884
+ 1889 255
= 127 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 1888 1895
imp 1896 89
* 1882 5
s 1898
= 531 1899
imp 1900 89
all 1901
imp 1902 89
* 1 1899
+ 1904 278
= 17 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1903 1910
imp 1911 89
imp 1912 89
imp 1897 1913
imp 1914 89
imp 1915 89
imp 1881 1916
imp 1917 89
imp 1918 89
imp 248 1919
imp 1920 89
imp 1921 89
imp 232 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
= 250 1534
imp 1937 89
all 1938
imp 1939 89
v n18
* 17 1941
* 1757 5
+ 1942 1943
s 1944
+ 1945 1
= 1946 297
imp 1947 89
all 1948
imp 1949 89
+ 302 1944
= 262 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1950 1956
imp 1957 89
* 5 1941
+ 17 1959
s 1960
+ 1961 1
= 1962 316
imp 1963 89
all 1964
imp 1965 89
+ 321 1960
= 278 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1966 1972
imp 1973 89
imp 1974 89
imp 1958 1975
imp 1976 89
imp 287 1977
imp 271 1978
imp 1940 1979
all 1980
all 1981
all 1982
* 1651 112
s 1984
= 518 1985
imp 1986 89
all 1987
imp 1988 89
* 1 1985
+ 1990 255
= 127 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1989 1996
imp 1997 89
* 1651 5
s 1999
= 531 2000
imp 2001 89
all 2002
imp 2003 89
* 1 2000
+ 2005 278
= 17 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2004 2011
imp 2012 89
imp 2013 89
imp 1998 2014
imp 2015 89
imp 2016 89
imp 1983 2017
imp 2018 89
imp 2019 89
imp 248 2020
imp 2021 89
imp 2022 89
imp 232 2023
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
imp 2034 89
all 2035
imp 2036 89
* 5 475
* 288 1
+ 2038 2039
= 112 2040
* 1 475
+ 5 2042
= 17 2043
imp 2044 89
imp 2041 2045
imp 2046 89
imp 2047 89
imp 2037 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 1936 2056
all 2057
imp 1093 1795
all 2059
all 2060
all 2061
imp 2062 1204
imp 2063 89
imp 2064 89
imp 248 2065
imp 2066 89
imp 2067 89
imp 232 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
v n19
* 17 2083
* 1941 5
+ 2084 2085
s 2086
+ 2087 1
= 2088 297
imp 2089 89
all 2090
imp 2091 89
+ 302 2086
= 262 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2092 2098
imp 2099 89
* 5 2083
+ 17 2101
s 2102
+ 2103 1
= 2104 316
imp 2105 89
all 2106
imp 2107 89
+ 321 2102
= 278 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 2108 2114
imp 2115 89
imp 2116 89
imp 2100 2117
imp 2118 89
imp 287 2119
imp 271 2120
imp 1228 2121
all 2122
all 2123
all 2124
imp 2125 1307
imp 2126 89
imp 2127 89
imp 248 2128
imp 2129 89
imp 2130 89
imp 232 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
* 475 1
+ 492 2146
= 112 2147
* 1 473
+ 5 2149
= 17 2150
imp 2151 89
imp 2148 2152
imp 2153 89
imp 2154 89
imp 2145 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2082 2163
all 2164
all 2165
+ 1942 993
s 2167
+ 2168 1
= 2169 297
imp 2170 89
all 2171
imp 2172 89
+ 302 2167
= 262 2174
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2173 2179
imp 2180 89
imp 2181 1975
imp 2182 89
imp 287 2183
imp 271 2184
imp 1093 2185
all 2186
all 2187
all 2188
imp 2189 1204
imp 2190 89
imp 2191 89
imp 248 2192
imp 2193 89
imp 2194 89
imp 232 2195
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
imp 2206 89
all 2207
imp 2208 89
v n20
* 17 2210
+ 2211 1232
s 2212
+ 2213 1
= 2214 297
imp 2215 89
all 2216
imp 2217 89
+ 302 2212
= 262 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2218 2224
imp 2225 89
* 5 2210
+ 17 2227
s 2228
+ 2229 1
= 2230 316
imp 2231 89
all 2232
imp 2233 89
+ 321 2228
= 278 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2234 2240
imp 2241 89
imp 2242 89
imp 2226 2243
imp 2244 89
imp 287 2245
imp 271 2246
imp 1228 2247
all 2248
all 2249
all 2250
imp 2251 1307
imp 2252 89
imp 2253 89
imp 248 2254
imp 2255 89
imp 2256 89
imp 232 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
+ 1009 1329
= 112 2272
* 1 991
+ 5 2274
= 17 2275
imp 2276 89
imp 2273 2277
imp 2278 89
imp 2279 89
imp 2271 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2209 2288
all 2289
all 2290
all 2291
spec 1351 255 1513
spec 2292 278 2293
spec 2166 127 2294
spec 2058 5 2295
spec 1872 1 2296
mp 1481 2297 1513
* 127 262
* 255 112
+ 2299 2300
= 17 2301
* 112 262
+ 127 2303
= 5 2304
imp 2305 89
imp 2302 2306
imp 2307 89
* 278 290
* 262 127
+ 2309 2310
= 112 2311
* 127 290
+ 278 2313
= 17 2314
imp 2315 89
imp 2312 2316
imp 2317 89
= 127 1
+ 1857 291
= 2320 1100
= 1 17
= 5 278
= 1 127
imp 2324 89
imp 2323 2325
+ 1089 1
= 2327 1580
imp 2328 89
all 2329
imp 2330 89
+ 1585 475
= 127 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2331 2337
imp 2338 89
+ 1273 1
= 2340 1595
imp 2341 89
all 2342
imp 2343 89
+ 1600 288
= 17 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2344 2350
imp 2351 89
imp 2352 89
imp 2339 2353
imp 2354 89
imp 2355 89
imp 1577 2356
imp 2357 89
imp 2358 89
imp 248 2359
imp 2360 89
imp 2361 89
imp 232 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
= 1367 1801
imp 2377 89
all 2378
imp 2379 89
+ 1806 262
= 127 2381
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
imp 2380 2386
imp 2387 89
= 518 1816
imp 2389 89
all 2390
imp 2391 89
+ 1821 255
= 17 2393
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 2392 2398
imp 2399 89
imp 2400 89
imp 2388 2401
imp 2402 89
imp 2403 89
imp 1799 2404
imp 2405 89
imp 2406 89
imp 248 2407
imp 2408 89
imp 2409 89
imp 232 2410
imp 2411 89
imp 2412 89
all 2413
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
+ 1578 1
= 2425 1801
imp 2426 89
all 2427
imp 2428 89
+ 1806 473
= 127 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 2429 2435
imp 2436 89
imp 2437 1830
imp 2438 89
imp 2439 89
imp 1799 2440
imp 2441 89
imp 2442 89
imp 248 2443
imp 2444 89
imp 2445 89
imp 232 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
= 17 255
imp 2461 187
imp 2462 89
imp 2460 2463
imp 2424 2464
= 1354 1985
imp 2466 89
all 2467
imp 2468 89
+ 1990 290
= 127 2470
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 2469 2475
imp 2476 89
= 1367 2000
imp 2478 89
all 2479
imp 2480 89
+ 2005 262
= 17 2482
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 2481 2487
imp 2488 89
imp 2489 89
imp 2477 2490
imp 2491 89
imp 2492 89
imp 1983 2493
imp 2494 89
imp 2495 89
imp 248 2496
imp 2497 89
imp 2498 89
imp 232 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2037 1408
imp 2513 2514
all 2515
= 250 1757
imp 2517 89
all 2518
imp 2519 89
imp 2520 2121
all 2521
all 2522
all 2523
* 1873 112
s 2525
= 2340 2526
imp 2527 89
all 2528
imp 2529 89
* 1 2526
+ 2531 288
= 127 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2530 2537
imp 2538 89
* 1873 5
s 2540
= 1367 2541
imp 2542 89
all 2543
imp 2544 89
* 1 2541
+ 2546 262
= 17 2547
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
imp 2545 2552
imp 2553 89
imp 2554 89
imp 2539 2555
imp 2556 89
imp 2557 89
imp 2524 2558
imp 2559 89
imp 2560 89
imp 248 2561
imp 2562 89
imp 2563 89
imp 232 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
= 518 2526
imp 2579 89
all 2580
imp 2581 89
+ 2531 255
= 127 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 2582 2588
imp 2589 89
= 531 2541
imp 2591 89
all 2592
imp 2593 89
+ 2546 278
= 17 2595
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 2594 2600
imp 2601 89
imp 2602 89
imp 2590 2603
imp 2604 89
imp 2605 89
imp 2524 2606
imp 2607 89
imp 2608 89
imp 248 2609
imp 2610 89
imp 2611 89
imp 232 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
= 127 5
imp 2627 1406
imp 2628 89
imp 2626 2629
imp 2578 2630
all 2631
all 2632
= 250 1941
imp 2634 89
all 2635
imp 2636 89
* 2083 5
+ 2211 2638
s 2639
+ 2640 1
= 2641 297
imp 2642 89
all 2643
imp 2644 89
+ 302 2639
= 262 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2645 2651
imp 2652 89
imp 2653 2243
imp 2654 89
imp 287 2655
imp 271 2656
imp 2637 2657
all 2658
all 2659
all 2660
s 1536
* 2662 112
s 2663
= 1354 2664
imp 2665 89
all 2666
imp 2667 89
* 1 2664
+ 2669 290
= 127 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2668 2675
imp 2676 89
* 2662 5
s 2678
= 1367 2679
imp 2680 89
all 2681
imp 2682 89
* 1 2679
+ 2684 262
= 17 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2683 2690
imp 2691 89
imp 2692 89
imp 2677 2693
imp 2694 89
imp 2695 89
imp 2661 2696
imp 2697 89
imp 2698 89
imp 248 2699
imp 2700 89
imp 2701 89
imp 232 2702
imp 2703 89
imp 2704 89
all 2705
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
= 518 2664
imp 2717 89
all 2718
imp 2719 89
+ 2669 255
= 127 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2720 2726
imp 2727 89
= 531 2679
imp 2729 89
all 2730
imp 2731 89
+ 2684 278
= 17 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2732 2738
imp 2739 89
imp 2740 89
imp 2728 2741
imp 2742 89
imp 2743 89
imp 2661 2744
imp 2745 89
imp 2746 89
imp 248 2747
imp 2748 89
imp 2749 89
imp 232 2750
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
imp 2764 1408
imp 2716 2765
all 2766
all 2767
all 2768
v n21
* 17 2770
* 2210 5
+ 2771 2772
s 2773
+ 2774 1
= 2775 297
imp 2776 89
all 2777
imp 2778 89
+ 302 2773
= 262 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2779 2785
imp 2786 89
* 5 2770
+ 17 2788
s 2789
+ 2790 1
= 2791 316
imp 2792 89
all 2793
imp 2794 89
+ 321 2789
= 278 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 2795 2801
imp 2802 89
imp 2803 89
imp 2787 2804
imp 2805 89
imp 287 2806
imp 271 2807
imp 1228 2808
all 2809
all 2810
all 2811
imp 2812 1383
imp 2813 89
imp 2814 89
imp 248 2815
imp 2816 89
imp 2817 89
imp 232 2818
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
imp 2812 1307
imp 2833 89
imp 2834 89
imp 248 2835
imp 2836 89
imp 2837 89
imp 232 2838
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
imp 2849 89
all 2850
imp 2851 89
imp 2852 1408
imp 2832 2853
all 2854
all 2855
all 2856
all 2857
v n22
* 17 2859
+ 2860 1232
s 2861
+ 2862 1
= 2863 297
imp 2864 89
all 2865
imp 2866 89
+ 302 2861
= 262 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2867 2873
imp 2874 89
* 5 2859
+ 17 2876
s 2877
+ 2878 1
= 2879 316
imp 2880 89
all 2881
imp 2882 89
+ 321 2877
= 278 2884
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 2883 2889
imp 2890 89
imp 2891 89
imp 2875 2892
imp 2893 89
imp 287 2894
imp 271 2895
imp 1228 2896
all 2897
all 2898
all 2899
imp 2900 1383
imp 2901 89
imp 2902 89
imp 248 2903
imp 2904 89
imp 2905 89
imp 232 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2900 1307
imp 2921 89
imp 2922 89
imp 248 2923
imp 2924 89
imp 2925 89
imp 232 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 1408
imp 2920 2941
all 2942
all 2943
all 2944
all 2945
all 2946
spec 1416 290 1513
spec 2947 262 2948
spec 2858 255 2949
spec 2769 5 2950
spec 2633 1 2951
spec 2516 278 2952
spec 2465 127 2953
mp 1632 2954 1513
mp 2376 2955 1513
mp 2323 1513 1513
intro 2957
intro 2958
mp 2326 2956 2959
intro 2960
dne 2961
refl 5
law 2963
subst 2322 5 278 2962 2964
+ 1098 1854
= 2966 1100
= 1 5
mp 2324 1513 1513
intro 2969
intro 2970
mp 2326 2956 2971
intro 2972
dne 2973
refl 1
law 2975
subst 2968 1 127 2974 2976
refl 2311
law 2978
subst 2967 127 1 2977 2979
subst 2321 278 5 2965 2980
subst 2319 1635 2311 2981 1513
mp 2312 1513 2982
= 112 1
+ 1 311
= 2985 1120
+ 255 1857
= 2987 1120
refl 2314
law 2989
subst 2988 127 1 2977 2990
subst 2986 278 5 2965 2991
subst 2984 1638 2314 2992 1513
mp 2315 2983 2993
intro 2994
intro 2995
mp 1639 1513 1513
intro 2997
intro 2998
mp 1641 1513 2999
intro 3000
dne 3001
mp 1639 2996 3002
intro 3003
mp 1636 1513 1513
intro 3005
intro 3006
mp 1641 1513 3007
intro 3008
dne 3009
mp 1636 3004 3010
intro 3011
mp 1642 1513 1513
intro 3013
intro 3014
mp 1644 1513 3015
intro 3016
dne 3017
mp 1642 3012 3018
intro 3019
mp 1632 1513 1513
intro 3021
intro 3022
mp 1644 1513 3023
intro 3024
dne 3025
mp 1632 3020 3026
intro 3027
mp 1645 3028 1513
mp 2318 1513 3029
intro 3030
gen 3031
mp 1647 1513 3032
intro 3033
dne 3034
mp 2308 1513 3035
intro 3036
gen 3037
mp 1650 2298 3038
intro 3039
dne 3040
intro 3041
intro 3042
gen 3043
gen 3044
gen 3045
gen 3046
gen 3047
gen 3048
gen 3049
mp 1500 1529 3050
intro 3051
= 1354 1429
imp 3053 89
all 3054
imp 3055 89
+ 1434 290
= 127 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3056 3062
imp 3063 89
= 1367 1444
imp 3065 89
all 3066
imp 3067 89
+ 1449 262
= 17 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 3068 3074
imp 3075 89
imp 3076 89
imp 3064 3077
imp 3078 89
imp 3079 89
imp 1426 3080
imp 3081 89
imp 3082 89
imp 248 3083
imp 3084 89
imp 3085 89
imp 232 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 1481 1408
imp 3100 3101
all 3102
all 3103
all 3104
all 3105
imp 1414 3106
all 3107
* 17 1231
* 991 5
+ 3109 3110
s 3111
+ 3112 1
= 3113 297
imp 3114 89
all 3115
imp 3116 89
+ 302 3111
= 262 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3117 3123
imp 3124 89
* 5 1231
+ 17 3126
s 3127
+ 3128 1
= 3129 316
imp 3130 89
all 3131
imp 3132 89
+ 321 3127
= 278 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 3133 3139
imp 3140 89
imp 3141 89
imp 3125 3142
imp 3143 89
imp 287 3144
imp 271 3145
imp 254 3146
all 3147
all 3148
all 3149
= 1354 219
imp 3151 89
all 3152
imp 3153 89
+ 224 290
= 127 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3154 3160
imp 3161 89
= 1367 235
imp 3163 89
all 3164
imp 3165 89
+ 240 262
= 17 3167
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 3166 3172
imp 3173 89
imp 3174 89
imp 3162 3175
imp 3176 89
imp 3177 89
imp 3150 3178
imp 3179 89
imp 3180 89
imp 248 3181
imp 3182 89
imp 3183 89
imp 232 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3150 547
imp 3199 89
imp 3200 89
imp 248 3201
imp 3202 89
imp 3203 89
imp 232 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 1408
imp 3198 3219
all 3220
all 3221
all 3222
all 3223
ind 1414
imp 254 1268
all 3226
all 3227
all 3228
= 1367 219
imp 3230 89
all 3231
imp 3232 89
+ 224 262
= 127 3234
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
imp 3233 3239
imp 3240 89
imp 3241 544
imp 3242 89
imp 3243 89
imp 3229 3244
imp 3245 89
imp 3246 89
imp 248 3247
imp 3248 89
imp 3249 89
imp 232 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
= 17 51
imp 3265 192
imp 3266 89
imp 3264 3267
imp 254 1693
all 3269
all 3270
all 3271
imp 3272 547
imp 3273 89
imp 3274 89
imp 248 3275
imp 3276 89
imp 3277 89
imp 232 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 570
all 3293
+ 1535 476
s 3295
+ 3296 1
= 3297 297
imp 3298 89
all 3299
imp 3300 89
+ 302 3295
= 262 3302
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
imp 3301 3307
imp 3308 89
imp 3309 1569
imp 3310 89
imp 287 3311
imp 271 3312
imp 254 3313
all 3314
all 3315
all 3316
imp 3317 547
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
imp 3337 570
all 3338
all 3339
spec 574 278 1513
spec 3340 127 3341
spec 3294 5 3342
spec 3268 1 3343
mp 3218 3344 1513
mp 568 1513 1513
intro 3346
intro 3347
mp 569 3345 3348
intro 3349
dne 3350
subst 2322 5 51 3351 2964
= 112 51
= 17 0
imp 3354 89
imp 3353 3355
= 2340 219
imp 3357 89
all 3358
imp 3359 89
+ 224 288
= 127 3361
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 3360 3366
imp 3367 89
imp 3368 544
imp 3369 89
imp 3370 89
imp 3229 3371
imp 3372 89
imp 3373 89
imp 248 3374
imp 3375 89
imp 3376 89
imp 232 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
= 127 51
imp 3392 192
imp 3393 89
imp 3391 3394
spec 3294 112 3342
spec 3395 17 3396
mp 3198 3397 1513
mp 3353 1513 1513
intro 3399
intro 3400
mp 3356 3398 3401
intro 3402
dne 3403
subst 2319 51 5 3352 3404
mp 1404 1513 3405
mp 191 1513 1513
intro 3407
intro 3408
mp 569 3345 3409
intro 3410
dne 3411
subst 2968 1 0 3412 2976
mp 3354 1513 1513
intro 3414
intro 3415
mp 3356 3398 3416
intro 3417
dne 3418
subst 2984 0 1 3413 3419
mp 1405 3406 3420
intro 3421
intro 3422
intro 3423
gen 3424
gen 3425
gen 3426
gen 3427
mp 3224 3225 3428
= 278 1635
= 127 1638
imp 3431 89
imp 3430 3432
imp 3433 89
imp 3434 89
imp 1632 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
= 2340 1700
imp 3443 89
all 3444
imp 3445 89
+ 1705 288
= 127 3447
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 3446 3452
imp 3453 89
imp 3454 1729
imp 3455 89
imp 3456 89
imp 1697 3457
imp 3458 89
imp 3459 89
imp 248 3460
imp 3461 89
imp 3462 89
imp 232 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
= 255 1855
imp 3478 1860
imp 3479 89
imp 3480 89
imp 1853 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3477 3489
spec 2058 112 2295
spec 3490 17 3491
mp 3100 3492 1513
= 127 17
imp 1404 89
imp 3494 3495
imp 3496 89
= 278 112
imp 3494 89
imp 3498 3499
imp 3500 89
= 278 2040
= 127 2043
imp 3503 89
imp 3502 3504
imp 3505 89
imp 3506 89
imp 2037 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
= 1354 1884
imp 3515 89
all 3516
imp 3517 89
+ 1889 290
= 127 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 3518 3524
imp 3525 89
= 1367 1899
imp 3527 89
all 3528
imp 3529 89
+ 1904 262
= 17 3531
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
imp 3530 3536
imp 3537 89
imp 3538 89
imp 3526 3539
imp 3540 89
imp 3541 89
imp 1881 3542
imp 3543 89
imp 3544 89
imp 248 3545
imp 3546 89
imp 3547 89
imp 232 3548
imp 3549 89
imp 3550 89
all 3551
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
= 250 2662
imp 3563 89
all 3564
imp 3565 89
imp 3566 1795
all 3567
all 3568
all 3569
s 1418
* 3571 112
s 3572
= 2340 3573
imp 3574 89
all 3575
imp 3576 89
* 1 3573
+ 3578 288
= 127 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3577 3584
imp 3585 89
* 3571 5
s 3587
= 531 3588
imp 3589 89
all 3590
imp 3591 89
* 1 3588
+ 3593 278
= 17 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3592 3599
imp 3600 89
imp 3601 89
imp 3586 3602
imp 3603 89
imp 3604 89
imp 3570 3605
imp 3606 89
imp 3607 89
imp 248 3608
imp 3609 89
imp 3610 89
imp 232 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
= 255 2147
imp 3626 2152
imp 3627 89
imp 3628 89
imp 2626 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3625 3637
s 1534
= 250 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 1979
all 3644
all 3645
all 3646
s 1651
* 3648 112
s 3649
= 518 3650
imp 3651 89
all 3652
imp 3653 89
* 1 3650
+ 3655 255
= 127 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3654 3661
imp 3662 89
* 3648 5
s 3664
= 531 3665
imp 3666 89
all 3667
imp 3668 89
* 1 3665
+ 3670 278
= 17 3671
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 3669 3676
imp 3677 89
imp 3678 89
imp 3663 3679
imp 3680 89
imp 3681 89
imp 3647 3682
imp 3683 89
imp 3684 89
imp 248 3685
imp 3686 89
imp 3687 89
imp 232 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
* 473 1
+ 1009 3703
= 112 3704
imp 3705 2277
imp 3706 89
imp 3707 89
imp 2764 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3702 3716
all 3717
imp 1093 2121
all 3719
all 3720
all 3721
imp 3722 1204
imp 3723 89
imp 3724 89
imp 248 3725
imp 3726 89
imp 3727 89
imp 232 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
* 991 1
+ 3126 3743
= 112 3744
* 1 1231
+ 5 3746
= 17 3747
imp 3748 89
imp 3745 3749
imp 3750 89
imp 3751 89
imp 2852 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3742 3760
all 3761
all 3762
+ 2211 993
s 3764
+ 3765 1
= 3766 297
imp 3767 89
all 3768
imp 3769 89
+ 302 3764
= 262 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3770 3776
imp 3777 89
imp 3778 2243
imp 3779 89
imp 287 3780
imp 271 3781
imp 1093 3782
all 3783
all 3784
all 3785
imp 3786 1204
imp 3787 89
imp 3788 89
imp 248 3789
imp 3790 89
imp 3791 89
imp 232 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
+ 1248 1329
= 112 3807
* 1 1229
+ 5 3809
= 17 3810
imp 3811 89
imp 3808 3812
imp 3813 89
imp 3814 89
imp 2940 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3806 3823
all 3824
all 3825
all 3826
spec 1351 290 1513
spec 3827 262 3828
spec 3763 255 3829
spec 3718 112 3830
spec 3638 17 3831
mp 3562 3832 1513
= 255 127
imp 3498 89
imp 3834 3835
imp 3836 89
= 262 278
imp 3834 89
imp 3838 3839
imp 3840 89
= 290 1
* 112 475
* 288 17
+ 3843 3844
* 127 473
* 475 112
+ 3846 3847
= 3848 1
= 1 255
refl 278
law 3851
subst 3850 278 2040 1513 3852
+ 2149 3847
= 3854 477
= 1354 2541
imp 3856 89
all 3857
imp 3858 89
+ 2546 290
= 17 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
imp 3859 3865
imp 3866 89
imp 3867 89
imp 2539 3868
imp 3869 89
imp 3870 89
imp 2524 3871
imp 3872 89
imp 3873 89
imp 248 3874
imp 3875 89
imp 3876 89
imp 232 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
= 1367 2526
imp 3892 89
all 3893
imp 3894 89
+ 2531 262
= 127 3896
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 3895 3901
imp 3902 89
imp 3903 2603
imp 3904 89
imp 3905 89
imp 2524 3906
imp 3907 89
imp 3908 89
imp 248 3909
imp 3910 89
imp 3911 89
imp 232 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 2984 89
imp 3494 3927
imp 3928 89
imp 3926 3929
imp 3891 3930
= 2327 2664
imp 3932 89
all 3933
imp 3934 89
+ 2669 475
= 127 3936
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
imp 3935 3941
imp 3942 89
= 2340 2679
imp 3944 89
all 3945
imp 3946 89
+ 2684 288
= 17 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 3947 3953
imp 3954 89
imp 3955 89
imp 3943 3956
imp 3957 89
imp 3958 89
imp 2661 3959
imp 3960 89
imp 3961 89
imp 248 3962
imp 3963 89
imp 3964 89
imp 232 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
= 278 5
imp 2319 89
imp 3980 3981
imp 3982 89
imp 2764 3983
imp 3979 3984
all 3985
= 250 2083
imp 3987 89
all 3988
imp 3989 89
imp 3990 2808
all 3991
all 3992
all 3993
* 3639 112
s 3995
= 2425 3996
imp 3997 89
all 3998
imp 3999 89
* 1 3996
+ 4001 473
= 127 4002
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 4000 4007
imp 4008 89
* 3639 5
s 4010
= 1367 4011
imp 4012 89
all 4013
imp 4014 89
* 1 4011
+ 4016 262
= 17 4017
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 4015 4022
imp 4023 89
imp 4024 89
imp 4009 4025
imp 4026 89
imp 4027 89
imp 3994 4028
imp 4029 89
imp 4030 89
imp 248 4031
imp 4032 89
imp 4033 89
imp 232 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
= 518 3996
imp 4049 89
all 4050
imp 4051 89
+ 4001 255
= 127 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 4052 4058
imp 4059 89
= 531 4011
imp 4061 89
all 4062
imp 4063 89
+ 4016 278
= 17 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 4064 4070
imp 4071 89
imp 4072 89
imp 4060 4073
imp 4074 89
imp 4075 89
imp 3994 4076
imp 4077 89
imp 4078 89
imp 248 4079
imp 4080 89
imp 4081 89
imp 232 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
= 255 5
imp 4097 1406
imp 4098 89
imp 4096 4099
imp 4048 4100
all 4101
all 4102
= 250 2210
imp 4104 89
all 4105
imp 4106 89
* 2770 5
+ 2860 4108
s 4109
+ 4110 1
= 4111 297
imp 4112 89
all 4113
imp 4114 89
+ 302 4109
= 262 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
imp 4115 4121
imp 4122 89
imp 4123 2892
imp 4124 89
imp 287 4125
imp 271 4126
imp 4107 4127
all 4128
all 4129
all 4130
s 1757
* 4132 112
s 4133
= 1354 4134
imp 4135 89
all 4136
imp 4137 89
* 1 4134
+ 4139 290
= 127 4140
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
imp 4138 4145
imp 4146 89
* 4132 5
s 4148
= 1367 4149
imp 4150 89
all 4151
imp 4152 89
* 1 4149
+ 4154 262
= 17 4155
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 4153 4160
imp 4161 89
imp 4162 89
imp 4147 4163
imp 4164 89
imp 4165 89
imp 4131 4166
imp 4167 89
imp 4168 89
imp 248 4169
imp 4170 89
imp 4171 89
imp 232 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
= 518 4134
imp 4187 89
all 4188
imp 4189 89
+ 4139 255
= 127 4191
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
imp 4190 4196
imp 4197 89
= 531 4149
imp 4199 89
all 4200
imp 4201 89
+ 4154 278
= 17 4203
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 4202 4208
imp 4209 89
imp 4210 89
imp 4198 4211
imp 4212 89
imp 4213 89
imp 4131 4214
imp 4215 89
imp 4216 89
imp 248 4217
imp 4218 89
imp 4219 89
imp 232 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 1408
imp 4186 4235
all 4236
all 4237
all 4238
spec 4239 112 1513
spec 4103 17 4240
spec 3986 5 4241
spec 3931 1 4242
mp 2513 4243 1513
mp 2037 4244 1513
mp 1404 1513 1513
intro 4246
intro 4247
mp 1407 4245 4248
intro 4249
dne 4250
refl 112
law 4252
subst 2324 112 5 4251 4253
+ 474 2146
= 4255 477
= 1 112
mp 1405 1513 1513
intro 4258
intro 4259
mp 1407 4245 4260
intro 4261
dne 4262
refl 17
law 4264
subst 4257 17 1 4263 4265
refl 2040
law 4267
subst 4256 1 17 4266 4268
subst 3855 5 112 4254 4269
subst 3849 2040 278 3853 4270
subst 3842 3845 278 4271 1513
mp 3838 1513 4272
= 262 1
* 17 475
+ 112 4275
* 112 473
+ 127 4277
= 4278 1
= 1 278
refl 127
law 4281
subst 4280 127 2043 1513 4282
+ 1 4277
= 4284 493
+ 17 2149
= 4286 493
refl 2043
law 4288
subst 4287 1 17 4266 4289
subst 4285 5 112 4254 4290
subst 4279 2043 127 4283 4291
subst 4274 4276 127 4292 1513
mp 3834 4273 4293
intro 4294
intro 4295
mp 3503 1513 1513
intro 4297
intro 4298
mp 3505 1513 4299
intro 4300
dne 4301
mp 3503 4296 4302
intro 4303
mp 3502 1513 1513
intro 4305
intro 4306
mp 3505 1513 4307
intro 4308
dne 4309
mp 3502 4304 4310
intro 4311
mp 3506 1513 1513
intro 4313
intro 4314
mp 3508 1513 4315
intro 4316
dne 4317
mp 3506 4312 4318
intro 4319
mp 2037 1513 1513
intro 4321
intro 4322
mp 3508 1513 4323
intro 4324
dne 4325
mp 2037 4320 4326
intro 4327
mp 3509 4328 1513
mp 3841 1513 4329
intro 4330
gen 4331
mp 3511 1513 4332
intro 4333
dne 4334
mp 3837 1513 4335
intro 4336
gen 4337
mp 3514 3833 4338
intro 4339
dne 4340
intro 4341
mp 3431 1513 1513
intro 4343
intro 4344
mp 3433 1513 4345
intro 4346
dne 4347
mp 3431 4342 4348
intro 4349
mp 3430 1513 1513
intro 4351
intro 4352
mp 3433 1513 4353
intro 4354
dne 4355
mp 3430 4350 4356
intro 4357
mp 3434 1513 1513
intro 4359
intro 4360
mp 3436 1513 4361
intro 4362
dne 4363
mp 3434 4358 4364
intro 4365
mp 3436 1513 3023
intro 4367
dne 4368
mp 1632 4366 4369
intro 4370
mp 3437 4371 1513
mp 3501 1513 4372
intro 4373
gen 4374
mp 3439 1513 4375
intro 4376
dne 4377
mp 3497 1513 4378
intro 4379
gen 4380
mp 3442 3493 4381
intro 4382
dne 4383
intro 4384
intro 4385
gen 4386
gen 4387
gen 4388
gen 4389
intro 4390
gen 4391
mp 3108 3429 4392
gen 4393
gen 4394
mp 1417 3052 4395
intro 4396
= 250 1231
imp 4398 89
all 4399
imp 4400 89
imp 4401 1693
all 4402
all 4403
all 4404
* 1089 112
s 4406
= 518 4407
imp 4408 89
all 4409
imp 4410 89
* 1 4407
+ 4412 255
= 127 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4411 4418
imp 4419 89
* 1089 5
s 4421
= 531 4422
imp 4423 89
all 4424
imp 4425 89
* 1 4422
+ 4427 278
= 17 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
imp 4426 4433
imp 4434 89
imp 4435 89
imp 4420 4436
imp 4437 89
imp 4438 89
imp 4405 4439
imp 4440 89
imp 4441 89
imp 248 4442
imp 4443 89
imp 4444 89
imp 232 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
* 5 262
* 255 1
+ 4460 4461
= 127 4462
* 1 262
+ 5 4464
= 112 4465
imp 4466 89
imp 4463 4467
imp 4468 89
imp 4469 89
imp 4459 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 3442 89
= 278 1858
imp 4480 89
imp 3478 4481
imp 4482 89
imp 4483 89
imp 1853 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
= 262 2040
= 255 2043
imp 4494 89
imp 4493 4495
imp 4496 89
imp 4497 89
imp 2037 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
* 1353 127
s 4507
= 7 4508
imp 4509 89
all 4510
imp 4511 89
* 1 4508
+ 4513 5
= 278 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 4512 4519
imp 4520 89
imp 4521 89
all 4522
= 7 704
imp 4524 89
all 4525
imp 4526 89
* 1 704
+ 4528 5
= 255 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 4527 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
= 262 432
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
imp 430 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
all 4549
spec 663 112 1513
spec 4550 17 4551
spec 4539 255 4552
= 290 2147
= 262 2150
imp 4555 89
imp 4554 4556
imp 4557 89
imp 4558 89
imp 2626 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
= 7 1275
imp 4568 89
all 4569
imp 4570 89
+ 1280 5
= 127 4572
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
imp 4571 4577
imp 4578 89
imp 4579 89
all 4580
imp 976 89
all 4582
imp 4583 89
= 255 432
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
imp 430 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
all 4594
spec 663 17 1513
spec 4595 5 4596
spec 4584 262 4597
= 288 3704
= 290 2275
imp 4600 89
imp 4599 4601
imp 4602 89
imp 4603 89
imp 2764 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
= 290 4255
= 262 4286
imp 4614 89
imp 4613 4615
imp 4616 89
imp 4617 89
imp 3926 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
spec 4610 5 1513
spec 4621 1 1513
= 288 225
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 223 4630
imp 4631 89
= 991 264
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 261 4637
imp 4638 89
= 991 1767
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 1766 4644
imp 4645 89
imp 4646 1791
imp 4647 89
imp 287 4648
imp 4639 4649
imp 1756 4650
all 4651
all 4652
all 4653
= 531 1801
imp 4655 89
all 4656
imp 4657 89
+ 1806 278
= 288 4659
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
imp 4658 4664
imp 4665 89
= 373 1816
imp 4667 89
all 4668
imp 4669 89
+ 1821 127
= 17 4671
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 4670 4676
imp 4677 89
imp 4678 89
imp 4666 4679
imp 4680 89
imp 4681 89
imp 4654 4682
imp 4683 89
imp 4684 89
imp 248 4685
imp 4686 89
imp 4687 89
imp 4632 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
spec 2035 278 1513
* 51 262
s 4701
= 217 4702
imp 4703 89
all 4704
imp 4705 89
* 1 4702
+ 4707 51
= 290 4708
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
imp 4706 4713
imp 4714 89
* 249 475
s 4716
= 169 4717
imp 4718 89
all 4719
imp 4720 89
* 1 4717
+ 4722 17
= 473 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 4721 4728
imp 4729 89
* 295 475
s 4731
= 1540 4732
imp 4733 89
all 4734
imp 4735 89
* 1 4732
+ 4737 1538
= 473 4738
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 4736 4743
imp 4744 89
imp 4745 1569
imp 4746 89
imp 287 4747
imp 4730 4748
imp 1533 4749
all 4750
all 4751
all 4752
* 1578 262
s 4754
= 373 4755
imp 4756 89
all 4757
imp 4758 89
* 1 4755
+ 4760 127
= 290 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 4759 4766
imp 4767 89
= 250 1595
imp 4769 89
all 4770
imp 4771 89
+ 1600 112
= 17 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 4772 4778
imp 4779 89
imp 4780 89
imp 4768 4781
imp 4782 89
imp 4783 89
imp 4753 4784
imp 4785 89
imp 4786 89
imp 248 4787
imp 4788 89
imp 4789 89
imp 4715 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
spec 4697 127 1513
* 51 255
s 4800
= 217 4801
imp 4802 89
all 4803
imp 4804 89
* 1 4801
+ 4806 51
= 262 4807
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 4805 4812
imp 4813 89
= 278 241
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
imp 239 4819
imp 4820 89
* 249 288
s 4822
= 169 4823
imp 4824 89
all 4825
imp 4826 89
* 1 4823
+ 4828 17
= 475 4829
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
imp 4827 4834
imp 4835 89
= 290 280
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 277 4841
imp 4842 89
* 295 288
s 4844
= 1660 4845
imp 4846 89
all 4847
imp 4848 89
* 1 4845
+ 4850 1658
= 475 4851
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
imp 4849 4856
imp 4857 89
= 290 1681
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
imp 1680 4863
imp 4864 89
imp 4865 89
imp 4858 4866
imp 4867 89
imp 4843 4868
imp 4836 4869
imp 4401 4870
all 4871
all 4872
all 4873
* 1089 255
s 4875
= 250 4876
imp 4877 89
all 4878
imp 4879 89
* 1 4876
+ 4881 112
= 262 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4880 4887
imp 4888 89
= 169 4422
imp 4890 89
all 4891
imp 4892 89
+ 4427 17
= 278 4894
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
imp 4893 4899
imp 4900 89
imp 4901 89
imp 4889 4902
imp 4903 89
imp 4904 89
imp 4874 4905
imp 4906 89
imp 4907 89
imp 4821 4908
imp 4909 89
imp 4910 89
imp 4814 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
spec 4796 112 1513
* 51 278
s 4918
= 217 4919
imp 4920 89
all 4921
imp 4922 89
* 1 4919
+ 4924 51
= 255 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 4923 4930
imp 4931 89
= 233 219
imp 4933 89
all 4934
imp 4935 89
+ 224 0
= 127 4937
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
imp 4936 4942
imp 4943 89
* 249 290
s 4945
= 169 4946
imp 4947 89
all 4948
imp 4949 89
* 1 4946
+ 4951 17
= 288 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4950 4957
imp 4958 89
= 7 257
imp 4960 89
all 4961
imp 4962 89
+ 263 5
= 262 4964
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 4963 4969
imp 4970 89
* 295 290
s 4972
= 1235 4973
imp 4974 89
all 4975
imp 4976 89
* 1 4973
+ 4978 1233
= 288 4979
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 4977 4984
imp 4985 89
= 1251 297
imp 4987 89
all 4988
imp 4989 89
+ 302 1249
= 262 4991
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 4990 4996
imp 4997 89
imp 4998 89
imp 4986 4999
imp 5000 89
imp 4971 5001
imp 4959 5002
imp 1228 5003
all 5004
all 5005
all 5006
* 1273 278
s 5008
= 169 5009
imp 5010 89
all 5011
imp 5012 89
* 1 5009
+ 5014 17
= 255 5015
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
imp 5013 5020
imp 5021 89
imp 5022 4580
imp 5023 89
imp 5024 89
imp 5007 5025
imp 5026 89
imp 5027 89
imp 4944 5028
imp 5029 89
imp 5030 89
imp 4932 5031
imp 5032 89
spec 4914 17 1513
mp 4932 1513 1513
mp 4944 1513 1513
= 373 1651
imp 5037 89
all 5038
imp 5039 89
* 372 288
s 5041
= 250 5042
imp 5043 89
all 5044
imp 5045 89
* 1 5042
+ 5047 112
= 475 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5046 5053
imp 5054 89
* 372 262
s 5056
= 7 5057
imp 5058 89
all 5059
imp 5060 89
* 1 5057
+ 5062 5
= 290 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 5061 5068
imp 5069 89
* 112 1536
+ 5071 1657
s 5072
+ 5073 1
s 372
* 5075 288
s 5076
= 5074 5077
imp 5078 89
all 5079
imp 5080 89
* 1 5077
+ 5082 5072
= 475 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5081 5088
imp 5089 89
+ 112 1673
s 5091
+ 5092 1
* 5075 262
s 5094
= 5093 5095
imp 5096 89
all 5097
imp 5098 89
* 1 5095
+ 5100 5091
= 290 5101
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
imp 5099 5106
imp 5107 89
imp 5108 89
imp 5090 5109
imp 5110 89
imp 5070 5111
imp 5055 5112
imp 5040 5113
= 531 1873
imp 5115 89
all 5116
imp 5117 89
* 374 475
s 5119
= 169 5120
imp 5121 89
all 5122
imp 5123 89
* 1 5120
+ 5125 17
= 473 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 5124 5131
imp 5132 89
* 374 290
s 5134
= 7 5135
imp 5136 89
all 5137
imp 5138 89
* 1 5135
+ 5140 5
= 288 5141
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
imp 5139 5146
imp 5147 89
s 374
* 5149 475
s 5150
= 1540 5151
imp 5152 89
all 5153
imp 5154 89
* 1 5151
+ 5156 1538
= 473 5157
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
imp 5155 5162
imp 5163 89
* 5149 290
s 5165
= 1556 5166
imp 5167 89
all 5168
imp 5169 89
* 1 5166
+ 5171 1554
= 288 5172
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
imp 5170 5177
imp 5178 89
imp 5179 89
imp 5164 5180
imp 5181 89
imp 5148 5182
imp 5133 5183
imp 5118 5184
all 5185
* 249 473
s 5187
= 169 5188
imp 5189 89
all 5190
imp 5191 89
* 1 5188
+ 5193 17
= 991 5194
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 5192 5199
imp 5200 89
= 7 4823
imp 5202 89
all 5203
imp 5204 89
+ 4828 5
= 475 5206
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
imp 5205 5211
imp 5212 89
* 295 473
s 5214
= 1762 5215
imp 5216 89
all 5217
imp 5218 89
* 1 5215
+ 5220 1760
= 991 5221
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 5219 5226
imp 5227 89
= 1778 4845
imp 5229 89
all 5230
imp 5231 89
+ 4850 1776
= 475 5233
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
imp 5232 5238
imp 5239 89
imp 5240 89
imp 5228 5241
imp 5242 89
imp 5213 5243
imp 5201 5244
imp 3566 5245
all 5246
all 5247
spec 5248 17 1513
spec 5186 5 5249
spec 5114 1 5250
+ 991 1
= 5252 1418
imp 5253 89
all 5254
imp 5255 89
= 373 1231
imp 5257 89
all 5258
imp 5259 89
+ 1231 1
= 5261 5
imp 5262 89
all 5263
imp 5264 89
= 373 5
imp 5266 89
all 5267
imp 5268 89
imp 5265 5269
imp 5260 5270
= 531 17
imp 5272 89
all 5273
imp 5274 89
= 531 5
imp 5276 89
all 5277
imp 5278 89
imp 108 5279
imp 5275 5280
all 5281
spec 125 168 1513
spec 5282 473 5283
spec 5271 1578 5284
mp 1228 5285 1513
spec 102 473 1513
mp 5256 5286 5287
mp 1422 5251 5288
mp 4959 5289 1513
mp 4971 5290 1513
intro 5291
intro 5292
intro 5293
gen 5294
gen 5295
gen 5296
mp 5007 1513 5297
mp 5022 1513 1513
mp 4579 5299 1513
intro 5300
mp 5024 5298 5301
intro 5302
mp 5027 5036 5303
intro 5304
mp 5030 5035 5305
intro 5306
mp 5033 5034 5307
intro 5308
mp 4916 4917 5309
intro 5310
mp 4798 4799 5311
intro 5312
mp 4699 4700 5313
intro 5314
mp 2037 1513 5315
* 1427 278
s 5317
= 479 5318
imp 5319 89
all 5320
imp 5321 89
* 1 5318
+ 5323 477
= 255 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 5322 5329
imp 5330 89
= 1354 5318
imp 5332 89
all 5333
imp 5334 89
+ 5323 290
= 255 5336
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
imp 5335 5341
imp 5342 89
* 1698 255
s 5344
= 2340 5345
imp 5346 89
all 5347
imp 5348 89
* 1 5345
+ 5350 288
= 262 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5349 5356
imp 5357 89
= 7 5345
imp 5359 89
all 5360
imp 5361 89
+ 5350 5
= 262 5363
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 5362 5368
imp 5369 89
imp 5370 3842
imp 5358 5371
* 1882 262
s 5373
= 169 5374
imp 5375 89
all 5376
imp 5377 89
* 1 5374
+ 5379 17
= 290 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 5378 5385
imp 5386 89
= 7 5374
imp 5388 89
all 5389
imp 5390 89
+ 5379 5
= 290 5392
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
imp 5391 5397
imp 5398 89
imp 5399 104
imp 5387 5400
all 5401
= 7 4946
imp 5403 89
all 5404
imp 5405 89
+ 4951 5
= 288 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 5406 5412
imp 5413 89
imp 5414 104
imp 4959 5415
all 5416
all 5417
= 475 458
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 457 5423
imp 5424 89
= 475 280
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
imp 277 5430
imp 5431 89
imp 5432 104
imp 5425 5433
all 5434
all 5435
all 5436
spec 471 278 1513
spec 5437 127 5438
spec 5418 1353 5439
spec 5402 262 5440
spec 5372 2040 5441
mp 5343 5442 1513
= 495 1429
imp 5444 89
all 5445
imp 5446 89
+ 1434 493
= 127 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 5447 5453
imp 5454 89
imp 5455 89
imp 5331 5456
= 2340 1273
imp 5458 89
all 5459
imp 5460 89
= 2327 1089
imp 5462 89
all 5463
imp 5464 89
* 1089 127
s 5466
= 7 5467
imp 5468 89
all 5469
imp 5470 89
* 1 5467
+ 5472 5
= 278 5473
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
imp 5471 5478
imp 5479 89
* 112 991
+ 5481 993
s 5482
+ 5483 1
= 5484 5345
imp 5485 89
all 5486
imp 5487 89
+ 5350 5482
= 262 5489
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 5488 5494
imp 5495 89
+ 112 1009
s 5497
+ 5498 1
* 1698 127
s 5500
= 5499 5501
imp 5502 89
all 5503
imp 5504 89
* 1 5501
+ 5506 5497
= 278 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5505 5512
imp 5513 89
imp 5514 89
imp 5496 5515
imp 5516 89
imp 5480 5517
imp 4889 5518
imp 5465 5519
= 2425 1578
imp 5521 89
all 5522
imp 5523 89
= 169 4755
imp 5525 89
all 5526
imp 5527 89
+ 4760 17
= 290 5529
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 5528 5534
imp 5535 89
* 1578 278
s 5537
= 7 5538
imp 5539 89
all 5540
imp 5541 89
* 1 5538
+ 5543 5
= 255 5544
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
imp 5542 5549
imp 5550 89
= 3113 5374
imp 5552 89
all 5553
imp 5554 89
+ 5379 3111
= 290 5556
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
imp 5555 5561
imp 5562 89
* 1882 278
s 5564
= 3129 5565
imp 5566 89
all 5567
imp 5568 89
* 1 5565
+ 5570 3127
= 255 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5569 5576
imp 5577 89
imp 5578 89
imp 5563 5579
imp 5580 89
imp 5551 5581
imp 5536 5582
imp 5524 5583
all 5584
imp 1422 5003
all 5586
all 5587
spec 5588 290 1513
spec 5585 5 5589
spec 5520 1 5590
spec 92 1353 1513
mp 5461 5591 5592
mp 5022 5593 1513
mp 4579 5594 1513
mp 5331 1513 1513
intro 5596
intro 5597
mp 5457 5595 5598
intro 5599
dne 5600
mp 5331 5443 5601
mp 4493 1513 5602
= 1367 1429
imp 5604 89
all 5605
imp 5606 89
+ 1434 262
= 127 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 5607 5613
imp 5614 89
= 1354 5501
imp 5616 89
all 5617
imp 5618 89
+ 5506 290
= 278 5620
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 5619 5625
imp 5626 89
= 7 5501
imp 5628 89
all 5629
imp 5630 89
+ 5506 5
= 278 5632
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 5631 5637
imp 5638 89
imp 5639 4274
imp 5627 5640
= 169 5565
imp 5642 89
all 5643
imp 5644 89
+ 5570 17
= 255 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 5645 5651
imp 5652 89
= 7 5565
imp 5654 89
all 5655
imp 5656 89
+ 5570 5
= 255 5658
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
imp 5657 5663
imp 5664 89
imp 5665 104
imp 5653 5666
all 5667
imp 4971 104
imp 271 5669
all 5670
all 5671
= 290 458
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 457 5677
imp 5678 89
imp 4843 104
imp 5679 5680
all 5681
all 5682
all 5683
spec 471 112 1513
spec 5684 17 5685
spec 5672 1353 5686
spec 5668 255 5687
spec 5641 2043 5688
mp 5615 5689 1513
mp 5455 1513 1513
intro 5691
intro 5692
mp 5457 5595 5693
intro 5694
dne 5695
mp 5455 5690 5696
mp 4494 5603 5697
intro 5698
mp 4497 5316 5699
intro 5700
mp 4500 4625 5701
intro 5702
mp 4623 4624 5703
intro 5704
mp 4612 1513 5705
intro 5706
gen 5707
mp 4581 4598 5708
intro 5709
dne 5710
mp 4567 1513 5711
intro 5712
gen 5713
mp 4523 4553 5714
intro 5715
dne 5716
intro 5717
mp 1200 1513 1513
intro 5719
intro 5720
mp 1202 1513 5721
intro 5722
dne 5723
mp 1200 5718 5724
intro 5725
mp 1188 1513 1513
intro 5727
intro 5728
mp 1202 1513 5729
intro 5730
dne 5731
mp 1188 5726 5732
intro 5733
mp 1203 1513 1513
intro 5735
intro 5736
mp 1205 1513 5737
intro 5738
dne 5739
mp 1203 5734 5740
intro 5741
mp 1097 1513 1513
intro 5743
intro 5744
mp 1205 1513 5745
intro 5746
dne 5747
mp 1097 5742 5748
intro 5749
mp 1206 1513 1513
intro 5751
intro 5752
mp 1208 1513 5753
intro 5754
dne 5755
mp 1206 5750 5756
intro 5757
mp 248 1513 1513
intro 5759
intro 5760
mp 1208 1513 5761
intro 5762
dne 5763
mp 248 5758 5764
intro 5765
mp 1209 1513 1513
intro 5767
intro 5768
mp 1211 1513 5769
intro 5770
dne 5771
mp 1209 5766 5772
intro 5773
mp 232 1513 1513
intro 5775
intro 5776
mp 1211 1513 5777
intro 5778
dne 5779
mp 232 5774 5780
intro 5781
mp 1212 5782 1513
mp 4506 1513 5783
intro 5784
gen 5785
mp 1214 1513 5786
intro 5787
dne 5788
mp 4492 1513 5789
intro 5790
gen 5791
mp 1217 1513 5792
intro 5793
dne 5794
mp 4479 1513 5795
intro 5796
gen 5797
mp 1220 1513 5798
intro 5799
dne 5800
mp 4478 1513 5801
intro 5802
gen 5803
mp 1223 1513 5804
intro 5805
dne 5806
intro 5807
gen 5808
gen 5809
gen 5810
gen 5811
gen 5812
mp 1352 4397 5813
intro 5814
imp 1224 89
all 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 1173 5821
all 5822
imp 567 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
ind 1173
* 288 5
+ 4275 5831
s 5832
+ 5833 1
= 5834 297
imp 5835 89
all 5836
imp 5837 89
+ 302 5832
= 262 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 5838 5844
imp 5845 89
+ 17 2038
s 5847
+ 5848 1
= 5849 316
imp 5850 89
all 5851
imp 5852 89
+ 321 5847
= 278 5854
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 5853 5859
imp 5860 89
imp 5861 89
imp 5846 5862
imp 5863 89
imp 287 5864
imp 271 5865
imp 254 5866
all 5867
all 5868
all 5869
imp 232 544
imp 5871 89
imp 5872 89
imp 5870 5873
imp 5874 89
imp 5875 89
imp 248 5876
imp 5877 89
imp 5878 89
imp 232 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
spec 5827 51 1513
spec 5894 0 1513
+ 4275 291
s 5899
+ 5900 1
= 5901 297
imp 5902 89
all 5903
imp 5904 89
+ 302 5899
= 262 5906
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
imp 5905 5911
imp 5912 89
imp 5913 5862
imp 5914 89
imp 287 5915
imp 271 5916
imp 254 5917
all 5918
all 5919
all 5920
imp 5921 342
imp 5922 89
imp 5923 89
imp 248 5924
imp 5925 89
imp 5926 89
imp 232 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
spec 363 5 1513
spec 5941 1 5942
mp 362 5898 5943
intro 5944
mp 5896 5897 5945
intro 5946
mp 5829 5830 5947
= 250 1578
imp 5949 89
all 5950
imp 5951 89
imp 5952 3146
all 5953
all 5954
all 5955
s 1353
* 5957 112
s 5958
= 518 5959
imp 5960 89
all 5961
imp 5962 89
* 1 5959
+ 5964 255
= 127 5965
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
imp 5963 5970
imp 5971 89
* 5957 5
s 5973
= 531 5974
imp 5975 89
all 5976
imp 5977 89
* 1 5974
+ 5979 278
= 17 5980
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
imp 5978 5985
imp 5986 89
imp 5987 89
imp 5972 5988
imp 5989 89
imp 5990 89
imp 5956 5991
imp 5992 89
imp 5993 89
imp 248 5994
imp 5995 89
imp 5996 89
imp 232 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
all 6003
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
imp 1481 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
* 262 475
* 288 255
+ 6024 6025
s 6026
+ 6027 1
= 6028 5959
imp 6029 89
all 6030
imp 6031 89
+ 5964 6026
= 127 6033
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 6032 6038
imp 6039 89
imp 6040 5988
imp 6041 89
imp 6042 89
imp 5956 6043
imp 6044 89
imp 6045 89
imp 248 6046
imp 6047 89
imp 6048 89
imp 232 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
* 5 127
+ 6067 597
spec 6021 6068 1513
* 1 127
+ 5 6070
spec 6064 6071 1513
= 250 473
imp 6073 89
all 6074
imp 6075 89
imp 6076 3146
all 6077
all 6078
all 6079
* 1353 112
s 6081
= 1367 6082
imp 6083 89
all 6084
imp 6085 89
* 1 6082
+ 6087 262
= 127 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6086 6093
imp 6094 89
* 1353 5
s 6096
= 531 6097
imp 6098 89
all 6099
imp 6100 89
* 1 6097
+ 6102 278
= 17 6103
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 6101 6108
imp 6109 89
imp 6110 89
imp 6095 6111
imp 6112 89
imp 6113 89
imp 6080 6114
imp 6115 89
imp 6116 89
imp 248 6117
imp 6118 89
imp 6119 89
imp 232 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
* 288 278
+ 6024 6135
s 6136
+ 6137 1
= 6138 5959
imp 6139 89
all 6140
imp 6141 89
+ 5964 6136
= 127 6143
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
imp 6142 6148
imp 6149 89
* 278 475
+ 262 6151
s 6152
+ 6153 1
= 6154 5974
imp 6155 89
all 6156
imp 6157 89
+ 5979 6152
= 17 6159
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
imp 6158 6164
imp 6165 89
imp 6166 89
imp 6150 6167
imp 6168 89
imp 6169 89
imp 5956 6170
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
imp 6134 6190
* 255 473
* 475 278
+ 6192 6193
s 6194
+ 6195 1
= 6196 1429
imp 6197 89
all 6198
imp 6199 89
+ 1434 6194
= 127 6201
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 6200 6206
imp 6207 89
* 278 473
+ 255 6209
s 6210
+ 6211 1
= 6212 1444
imp 6213 89
all 6214
imp 6215 89
+ 1449 6210
= 17 6217
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
imp 6216 6222
imp 6223 89
imp 6224 89
imp 6208 6225
imp 6226 89
imp 6227 89
imp 1426 6228
imp 6229 89
imp 6230 89
imp 248 6231
imp 6232 89
imp 6233 89
imp 232 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 1327 6248
all 6249
imp 990 1693
all 6251
all 6252
all 6253
imp 6254 1068
imp 6255 89
imp 6256 89
imp 248 6257
imp 6258 89
imp 6259 89
imp 232 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 1093 1693
all 6275
all 6276
all 6277
* 255 991
* 473 278
+ 6279 6280
s 6281
+ 6282 1
= 6283 1105
imp 6284 89
all 6285
imp 6286 89
+ 1110 6281
= 127 6288
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 6287 6293
imp 6294 89
* 278 991
+ 255 6296
s 6297
+ 6298 1
= 6299 1124
imp 6300 89
all 6301
imp 6302 89
+ 1129 6297
= 17 6304
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
imp 6303 6309
imp 6310 89
imp 6311 89
imp 6295 6312
imp 6313 89
imp 6314 89
imp 6278 6315
imp 6316 89
imp 6317 89
imp 248 6318
imp 6319 89
imp 6320 89
imp 232 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6274 6335
all 6336
all 6337
+ 1535 993
s 6339
+ 6340 1
= 6341 297
imp 6342 89
all 6343
imp 6344 89
+ 302 6339
= 262 6346
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
imp 6345 6351
imp 6352 89
imp 6353 1569
imp 6354 89
imp 287 6355
imp 271 6356
imp 990 6357
all 6358
all 6359
all 6360
imp 6361 1068
imp 6362 89
imp 6363 89
imp 248 6364
imp 6365 89
imp 6366 89
imp 232 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 1093 6357
all 6382
all 6383
all 6384
* 255 1231
+ 6386 1099
s 6387
+ 6388 1
= 6389 1105
imp 6390 89
all 6391
imp 6392 89
+ 1110 6387
= 127 6394
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
imp 6393 6399
imp 6400 89
* 278 1231
+ 255 6402
s 6403
+ 6404 1
= 6405 1124
imp 6406 89
all 6407
imp 6408 89
+ 1129 6403
= 17 6410
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 6409 6415
imp 6416 89
imp 6417 89
imp 6401 6418
imp 6419 89
imp 6420 89
imp 6385 6421
imp 6422 89
imp 6423 89
imp 248 6424
imp 6425 89
imp 6426 89
imp 232 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6381 6441
all 6442
all 6443
all 6444
spec 1166 127 1513
spec 6445 112 6446
spec 6338 17 6447
spec 6250 5 6448
spec 6191 1 6449
mp 1088 6450 1513
mp 1161 6072 6451
intro 6452
mp 6066 6069 6453
intro 6454
mp 6023 1513 6455
intro 6456
gen 6457
mp 1169 1513 6458
intro 6459
dne 6460
mp 6017 1513 6461
intro 6462
gen 6463
mp 1172 1513 6464
intro 6465
dne 6466
intro 6467
gen 6468
mp 5823 5948 6469
gen 6470
gen 6471
mp 1176 5815 6472
intro 6473
* 255 475
+ 262 6475
s 6476
+ 6477 1
= 6478 5974
imp 6479 89
all 6480
imp 6481 89
+ 5979 6476
= 17 6483
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 6482 6488
imp 6489 89
imp 6490 89
imp 6040 6491
imp 6492 89
imp 6493 89
imp 5956 6494
imp 6495 89
imp 6496 89
imp 248 6497
imp 6498 89
imp 6499 89
imp 232 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
* 290 473
* 475 262
+ 6515 6516
s 6517
+ 6518 1
= 6519 1429
imp 6520 89
all 6521
imp 6522 89
+ 1434 6517
= 127 6524
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 6523 6529
imp 6530 89
* 262 473
+ 290 6532
s 6533
+ 6534 1
= 6535 1444
imp 6536 89
all 6537
imp 6538 89
+ 1449 6533
= 17 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 6539 6545
imp 6546 89
imp 6547 89
imp 6531 6548
imp 6549 89
imp 6550 89
imp 1426 6551
imp 6552 89
imp 6553 89
imp 248 6554
imp 6555 89
imp 6556 89
imp 232 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
* 288 991
* 473 290
+ 6572 6573
s 6574
+ 6575 1
= 6576 1700
imp 6577 89
all 6578
imp 6579 89
+ 1705 6574
= 127 6581
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 6580 6586
imp 6587 89
* 290 991
+ 288 6589
s 6590
+ 6591 1
= 6592 1715
imp 6593 89
all 6594
imp 6595 89
+ 1720 6590
= 17 6597
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
imp 6596 6602
imp 6603 89
imp 6604 89
imp 6588 6605
imp 6606 89
imp 6607 89
imp 1697 6608
imp 6609 89
imp 6610 89
imp 248 6611
imp 6612 89
imp 6613 89
imp 232 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
* 475 1231
* 991 288
+ 6629 6630
s 6631
+ 6632 1
= 6633 1884
imp 6634 89
all 6635
imp 6636 89
+ 1889 6631
= 127 6638
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 6637 6643
imp 6644 89
* 288 1231
+ 475 6646
s 6647
+ 6648 1
= 6649 1899
imp 6650 89
all 6651
imp 6652 89
+ 1904 6647
= 17 6654
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
imp 6653 6659
imp 6660 89
imp 6661 89
imp 6645 6662
imp 6663 89
imp 6664 89
imp 1881 6665
imp 6666 89
imp 6667 89
imp 248 6668
imp 6669 89
imp 6670 89
imp 232 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
= 6519 1444
imp 6686 89
all 6687
imp 6688 89
+ 1449 6517
= 17 6690
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 6689 6695
imp 6696 89
= 169 1578
imp 6698 89
all 6699
imp 6700 89
imp 6701 930
all 6702
all 6703
imp 6704 89
imp 6697 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
= 250 1715
imp 6713 89
all 6714
imp 6715 89
+ 1720 112
= 17 6717
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
imp 6716 6722
imp 6723 89
= 169 1418
imp 6725 89
all 6726
imp 6727 89
imp 961 439
imp 6728 6729
all 6730
all 6731
imp 6732 89
imp 6724 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
* 168 288
s 6742
= 7 6743
imp 6744 89
all 6745
imp 6746 89
* 1 6743
+ 6748 5
= 475 6749
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 6747 6754
imp 6755 89
imp 6756 439
imp 914 6757
all 6758
all 6759
imp 6760 89
imp 910 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
all 6769
= 473 922
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
imp 920 6775
imp 6776 89
imp 6777 439
imp 914 6778
all 6779
all 6780
imp 6781 89
imp 910 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
all 6790
all 6791
spec 945 112 1513
spec 6792 17 6793
spec 6770 517 6794
spec 6741 2311 6795
* 473 1229
* 1231 475
+ 6797 6798
s 6799
+ 6800 1
= 6801 3573
imp 6802 89
all 6803
imp 6804 89
+ 3578 6799
= 127 6806
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 6805 6811
imp 6812 89
* 475 1229
+ 473 6814
s 6815
+ 6816 1
= 6817 3588
imp 6818 89
all 6819
imp 6820 89
+ 3593 6815
= 17 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6821 6827
imp 6828 89
imp 6829 89
imp 6813 6830
imp 6831 89
imp 6832 89
imp 3570 6833
imp 6834 89
imp 6835 89
imp 248 6836
imp 6837 89
imp 6838 89
imp 232 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
* 991 1536
* 1229 473
+ 6854 6855
s 6856
+ 6857 1
= 6858 3650
imp 6859 89
all 6860
imp 6861 89
+ 3655 6856
= 127 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 6862 6868
imp 6869 89
* 473 1536
+ 991 6871
s 6872
+ 6873 1
= 6874 3665
imp 6875 89
all 6876
imp 6877 89
+ 3670 6872
= 17 6879
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 6878 6884
imp 6885 89
imp 6886 89
imp 6870 6887
imp 6888 89
imp 6889 89
imp 3647 6890
imp 6891 89
imp 6892 89
imp 248 6893
imp 6894 89
imp 6895 89
imp 232 6896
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
= 169 1651
imp 6911 89
all 6912
imp 6913 89
imp 6914 930
all 6915
all 6916
imp 6917 89
imp 6661 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
all 6924
= 250 3588
imp 6926 89
all 6927
imp 6928 89
+ 3593 112
= 17 6930
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 6929 6935
imp 6936 89
= 169 1873
imp 6938 89
all 6939
imp 6940 89
imp 6941 6729
all 6942
all 6943
imp 6944 89
imp 6937 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
spec 6770 1353 6794
spec 6953 6476 6954
= 250 4132
imp 6956 89
all 6957
imp 6958 89
imp 6959 2121
all 6960
all 6961
all 6962
* 1231 1534
* 1536 991
+ 6964 6965
s 6966
+ 6967 1
s 1873
* 6969 112
s 6970
= 6968 6971
imp 6972 89
all 6973
imp 6974 89
* 1 6971
+ 6976 6966
= 127 6977
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
imp 6975 6982
imp 6983 89
* 991 1534
+ 1231 6985
s 6986
+ 6987 1
* 6969 5
s 6989
= 6988 6990
imp 6991 89
all 6992
imp 6993 89
* 1 6990
+ 6995 6986
= 17 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6994 7001
imp 7002 89
imp 7003 89
imp 6984 7004
imp 7005 89
imp 7006 89
imp 6963 7007
imp 7008 89
imp 7009 89
imp 248 7010
imp 7011 89
imp 7012 89
imp 232 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
s 1941
= 250 7028
imp 7029 89
all 7030
imp 7031 89
imp 7032 2657
all 7033
all 7034
all 7035
* 1229 1757
* 1534 1231
+ 7037 7038
s 7039
+ 7040 1
s 2662
* 7042 112
s 7043
= 7041 7044
imp 7045 89
all 7046
imp 7047 89
* 1 7044
+ 7049 7039
= 127 7050
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 7048 7055
imp 7056 89
* 1231 1757
+ 1229 7058
s 7059
+ 7060 1
* 7042 5
s 7062
= 7061 7063
imp 7064 89
all 7065
imp 7066 89
* 1 7063
+ 7068 7059
= 17 7069
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
imp 7067 7074
imp 7075 89
imp 7076 89
imp 7057 7077
imp 7078 89
imp 7079 89
imp 7036 7080
imp 7081 89
imp 7082 89
imp 248 7083
imp 7084 89
imp 7085 89
imp 232 7086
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
imp 7097 89
all 7098
imp 7099 89
= 262 225
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 223 7105
imp 7106 89
= 475 264
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 261 7112
imp 7113 89
= 475 2093
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
imp 2092 7119
imp 7120 89
imp 7121 2117
imp 7122 89
imp 287 7123
imp 7114 7124
imp 6959 7125
all 7126
all 7127
all 7128
= 262 6977
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 6975 7134
imp 7135 89
imp 7136 7004
imp 7137 89
imp 7138 89
imp 7129 7139
imp 7140 89
imp 7141 89
imp 248 7142
imp 7143 89
imp 7144 89
imp 7107 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
spec 7098 112 1513
= 1946 4973
imp 7158 89
all 7159
imp 7160 89
+ 4978 1944
= 288 7162
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 7161 7167
imp 7168 89
imp 7169 1975
imp 7170 89
imp 287 7171
imp 4959 7172
imp 3643 7173
all 7174
all 7175
all 7176
* 3648 278
s 7178
= 6858 7179
imp 7180 89
all 7181
imp 7182 89
* 1 7179
+ 7184 6856
= 255 7185
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
imp 7183 7190
imp 7191 89
imp 7192 6887
imp 7193 89
imp 7194 89
imp 7177 7195
imp 7196 89
imp 7197 89
imp 248 7198
imp 7199 89
imp 7200 89
imp 4932 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
spec 7154 17 1513
* 51 127
s 7211
= 217 7212
imp 7213 89
all 7214
imp 7215 89
* 1 7212
+ 7217 51
= 278 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7216 7223
imp 7224 89
= 112 241
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
imp 239 7230
imp 7231 89
* 249 262
s 7233
= 169 7234
imp 7235 89
all 7236
imp 7237 89
* 1 7234
+ 7239 17
= 290 7240
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 7238 7245
imp 7246 89
= 255 280
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
imp 277 7252
imp 7253 89
* 295 262
s 7255
= 1762 7256
imp 7257 89
all 7258
imp 7259 89
* 1 7256
+ 7261 1760
= 290 7262
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
imp 7260 7267
imp 7268 89
= 255 1783
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
imp 1782 7274
imp 7275 89
imp 7276 89
imp 7269 7277
imp 7278 89
imp 7254 7279
imp 7247 7280
imp 3566 7281
all 7282
all 7283
all 7284
* 3571 127
s 7286
= 6801 7287
imp 7288 89
all 7289
imp 7290 89
* 1 7287
+ 7292 6799
= 278 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 7291 7298
imp 7299 89
= 112 6822
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 6821 7305
imp 7306 89
imp 7307 89
imp 7300 7308
imp 7309 89
imp 7310 89
imp 7285 7311
imp 7312 89
imp 7313 89
imp 7232 7314
imp 7315 89
imp 7316 89
imp 7225 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
spec 7207 5 1513
spec 7320 1 1513
= 233 1578
imp 7325 89
all 7326
imp 7327 89
= 233 1418
imp 7329 89
all 7330
imp 7331 89
* 51 290
s 7333
= 7 7334
imp 7335 89
all 7336
imp 7337 89
* 1 7334
+ 7339 5
= 288 7340
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
imp 7338 7345
imp 7346 89
= 7 7212
imp 7348 89
all 7349
imp 7350 89
+ 7217 5
= 278 7352
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 7351 7357
imp 7358 89
imp 7347 7359
imp 7332 7360
imp 6756 4536
imp 6914 7362
all 7363
spec 7364 0 1513
spec 7361 51 7365
spec 579 475 1513
mp 7328 7366 7367
mp 4715 7368 1513
mp 232 1513 7369
= 233 4919
imp 7371 89
all 7372
imp 7373 89
+ 4924 0
= 255 7375
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
imp 7374 7380
imp 7381 89
= 7 4801
imp 7383 89
all 7384
imp 7385 89
+ 4806 5
= 262 7387
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
imp 7386 7392
imp 7393 89
* 51 17
s 7395
= 7 7396
imp 7397 89
all 7398
imp 7399 89
* 1 7396
+ 7401 5
= 112 7402
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
imp 7400 7407
imp 7408 89
imp 7394 7409
imp 7332 7410
spec 6916 0 1513
spec 7411 0 7412
mp 7328 7413 7367
mp 7382 7414 1513
mp 248 1513 7415
= 17 1231
imp 7417 89
+ 295 1
= 7419 1873
imp 7420 89
all 7421
imp 7422 89
+ 5075 1
= 7424 2662
imp 7425 89
all 7426
imp 7427 89
* 5075 473
s 7429
= 7 7430
imp 7431 89
all 7432
imp 7433 89
* 1 7430
+ 7435 5
= 991 7436
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 7434 7441
imp 7442 89
= 7 5095
imp 7444 89
all 7445
imp 7446 89
+ 5100 5
= 290 7448
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
imp 7447 7453
imp 7454 89
imp 7443 7455
imp 7428 7456
* 1229 1
+ 1673 7458
= 169 3639
imp 7460 89
all 7461
imp 7462 89
* 168 991
s 7464
= 7 7465
imp 7466 89
all 7467
imp 7468 89
* 1 7465
+ 7470 5
= 1231 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7469 7476
imp 7477 89
imp 7478 961
imp 7463 7479
all 7480
spec 7481 168 1513
spec 7457 7459 7482
= 7424 6
imp 7484 89
all 7485
imp 7486 89
imp 5269 7487
spec 175 168 1513
spec 7488 1231 7489
mp 1533 7490 1513
mp 7423 7483 7491
= 1556 4973
imp 7493 89
all 7494
imp 7495 89
+ 4978 1554
= 288 7497
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 7496 7502
imp 7503 89
imp 7504 89
imp 4745 7505
= 373 1536
imp 7507 89
all 7508
imp 7509 89
* 372 473
s 7511
= 250 7512
imp 7513 89
all 7514
imp 7515 89
* 1 7512
+ 7517 112
= 991 7518
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7516 7523
imp 7524 89
= 7 5042
imp 7526 89
all 7527
imp 7528 89
+ 5047 5
= 475 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7529 7535
imp 7536 89
* 112 1757
+ 7538 1759
s 7539
+ 7540 1
= 7541 7430
imp 7542 89
all 7543
imp 7544 89
+ 7435 7539
= 991 7546
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
imp 7545 7551
imp 7552 89
+ 112 1775
s 7554
+ 7555 1
= 7556 5077
imp 7557 89
all 7558
imp 7559 89
+ 5082 7554
= 475 7561
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 7560 7566
imp 7567 89
imp 7568 89
imp 7553 7569
imp 7570 89
imp 7537 7571
imp 7525 7572
imp 7510 7573
= 531 1534
imp 7575 89
all 7576
imp 7577 89
* 374 991
s 7579
= 169 7580
imp 7581 89
all 7582
imp 7583 89
* 1 7580
+ 7585 17
= 1231 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 7584 7591
imp 7592 89
= 7 5120
imp 7594 89
all 7595
imp 7596 89
+ 5125 5
= 473 7598
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
imp 7597 7603
imp 7604 89
* 5149 991
s 7606
= 1946 7607
imp 7608 89
all 7609
imp 7610 89
* 1 7607
+ 7612 1944
= 1231 7613
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
imp 7611 7618
imp 7619 89
= 1962 5151
imp 7621 89
all 7622
imp 7623 89
+ 5156 1960
= 473 7625
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
imp 7624 7630
imp 7631 89
imp 7632 89
imp 7620 7633
imp 7634 89
imp 7605 7635
imp 7593 7636
imp 7578 7637
all 7638
* 249 1231
s 7640
= 169 7641
imp 7642 89
all 7643
imp 7644 89
* 1 7641
+ 7646 17
= 1229 7647
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
imp 7645 7652
imp 7653 89
= 7 5188
imp 7655 89
all 7656
imp 7657 89
+ 5193 5
= 991 7659
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
imp 7658 7664
imp 7665 89
* 295 1231
s 7667
= 2088 7668
imp 7669 89
all 7670
imp 7671 89
* 1 7668
+ 7673 2086
= 1229 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 7672 7679
imp 7680 89
= 2104 5215
imp 7682 89
all 7683
imp 7684 89
+ 5220 2102
= 991 7686
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
imp 7685 7691
imp 7692 89
imp 7693 89
imp 7681 7694
imp 7695 89
imp 7666 7696
imp 7654 7697
imp 2520 7698
all 7699
all 7700
spec 7701 17 1513
spec 7639 5 7702
spec 7574 1 7703
mp 1533 7704 1513
all 7481
= 169 4132
imp 7707 89
all 7708
imp 7709 89
* 168 1231
s 7711
= 7 7712
imp 7713 89
all 7714
imp 7715 89
* 1 7712
+ 7717 5
= 1229 7718
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
imp 7716 7723
imp 7724 89
imp 7725 6756
imp 7710 7726
all 7727
all 7728
= 373 2662
imp 7730 89
all 7731
imp 7732 89
= 7 7512
imp 7734 89
all 7735
imp 7736 89
+ 7517 5
= 991 7738
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 7737 7743
imp 7744 89
imp 5070 7745
imp 7733 7746
imp 7729 7747
= 169 7028
imp 7749 89
all 7750
imp 7751 89
* 168 1229
s 7753
= 7 7754
imp 7755 89
all 7756
imp 7757 89
* 1 7754
+ 7759 5
= 1536 7760
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
imp 7758 7765
imp 7766 89
* 168 475
s 7768
= 7 7769
imp 7770 89
all 7771
imp 7772 89
* 1 7769
+ 7774 5
= 473 7775
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
imp 7773 7780
imp 7781 89
imp 7767 7782
imp 7752 7783
all 7784
all 7785
imp 961 7478
imp 7463 7787
imp 7786 7788
all 7789
* 168 1536
s 7791
= 7 7792
imp 7793 89
all 7794
imp 7795 89
* 1 7792
+ 7797 5
= 1534 7798
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
imp 7796 7803
imp 7804 89
* 168 473
s 7806
= 7 7807
imp 7808 89
all 7809
imp 7810 89
* 1 7807
+ 7812 5
= 991 7813
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
imp 7811 7818
imp 7819 89
imp 7805 7820
imp 819 7821
all 7822
all 7823
imp 6756 7725
imp 969 7825
imp 7824 7826
all 7827
all 7828
* 168 1534
s 7830
= 7 7831
imp 7832 89
all 7833
imp 7834 89
* 1 7831
+ 7836 5
= 1757 7837
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 7835 7842
imp 7843 89
= 1231 827
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
imp 825 7849
imp 7850 89
imp 7844 7851
imp 819 7852
all 7853
all 7854
= 473 875
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 873 7860
imp 7861 89
imp 7862 7767
imp 969 7863
imp 7855 7864
all 7865
all 7866
all 7867
* 168 1757
s 7869
= 7 7870
imp 7871 89
all 7872
imp 7873 89
* 1 7870
+ 7875 5
= 1941 7876
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
imp 7874 7881
imp 7882 89
imp 7883 834
imp 819 7884
all 7885
all 7886
imp 976 7805
imp 969 7888
imp 7887 7889
all 7890
all 7891
all 7892
all 7893
= 2083 954
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
imp 952 7899
imp 7900 89
imp 7901 834
imp 819 7902
all 7903
all 7904
= 1757 827
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
imp 825 7910
imp 7911 89
imp 976 7912
imp 969 7913
imp 7905 7914
all 7915
all 7916
all 7917
all 7918
all 7919
spec 985 475 1513
spec 7920 288 7921
spec 7894 255 7922
spec 7868 278 7923
spec 7829 1651 7924
spec 7790 17 7925
spec 7748 5 7926
mp 7706 7927 1513
mp 1877 7928 1513
mp 271 7929 1513
mp 4730 7705 7930
imp 7782 834
imp 7463 7932
all 7933
all 7934
imp 7820 929
imp 7710 7936
all 7937
all 7938
* 372 278
s 7940
= 7 7941
imp 7942 89
all 7943
imp 7944 89
* 1 7941
+ 7946 5
= 255 7947
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 7945 7952
imp 7953 89
imp 7954 7537
imp 7733 7955
imp 7939 7956
imp 7752 7479
all 7958
all 7959
imp 834 7782
imp 7463 7961
imp 7960 7962
all 7963
imp 819 7726
all 7965
all 7966
imp 929 7820
imp 969 7968
imp 7967 7969
all 7970
all 7971
= 473 827
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
imp 825 7977
imp 7978 89
imp 7767 7979
imp 819 7980
all 7981
all 7982
= 288 875
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
imp 873 7988
imp 7989 89
imp 7990 7478
imp 969 7991
imp 7983 7992
all 7993
all 7994
all 7995
imp 7805 834
imp 819 7997
all 7998
all 7999
imp 976 7725
imp 969 8001
imp 8000 8002
all 8003
all 8004
all 8005
all 8006
= 1757 954
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
imp 952 8012
imp 8013 89
imp 8014 834
imp 819 8015
all 8016
all 8017
= 1536 827
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 825 8023
imp 8024 89
imp 976 8025
imp 969 8026
imp 8018 8027
all 8028
all 8029
all 8030
all 8031
all 8032
spec 985 290 1513
spec 8033 262 8034
spec 8007 127 8035
spec 7996 112 8036
spec 7972 1651 8037
spec 7964 17 8038
spec 7957 1 8039
mp 7935 8040 1513
mp 1877 8041 1513
mp 287 8042 1513
mp 5414 7931 8043
mp 4745 1513 1513
intro 8045
intro 8046
mp 7506 8044 8047
intro 8048
dne 8049
mp 4745 7492 8050
mp 1552 1513 8051
= 7 5077
imp 8053 89
all 8054
imp 8055 89
+ 5082 5
= 475 8057
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
imp 8056 8062
imp 8063 89
* 5075 278
s 8065
= 7 8066
imp 8067 89
all 8068
imp 8069 89
* 1 8066
+ 8071 5
= 255 8072
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
imp 8070 8077
imp 8078 89
imp 8064 8079
imp 7428 8080
* 1 1536
+ 5 8082
spec 7934 168 1513
spec 8081 8083 8084
mp 7423 8085 7491
mp 7504 1513 1513
intro 8087
intro 8088
mp 7506 8044 8089
intro 8090
dne 8091
mp 7504 8086 8092
mp 1568 8052 8093
intro 8094
intro 8095
= 113 1229
imp 8097 89
all 8098
imp 8099 89
imp 3927 5269
imp 867 8101
spec 210 17 1513
spec 8102 1231 8103
= 373 6
imp 8105 89
all 8106
imp 8107 89
imp 8108 867
spec 611 17 1513
spec 8109 1231 8110
mp 1877 8111 1513
mp 8100 8104 8112
mp 7418 8113 1513
mp 1533 8096 8114
mp 1571 1513 8115
intro 8116
* 1534 17
+ 7538 8118
s 8119
+ 8120 1
s 6
* 8122 262
s 8123
= 8121 8124
imp 8125 89
all 8126
imp 8127 89
* 1 8124
+ 8129 8119
= 290 8130
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
imp 8128 8135
imp 8136 89
+ 112 1758
s 8138
+ 8139 1
* 8122 278
s 8141
= 8140 8142
imp 8143 89
all 8144
imp 8145 89
* 1 8142
+ 8147 8138
= 255 8148
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 8146 8153
imp 8154 89
imp 8155 89
imp 8137 8156
imp 8157 89
subst 4257 17 1231 1513 4265
+ 1775 8118
s 8160
+ 8161 1
* 7042 262
s 8163
= 8162 8164
imp 8165 89
all 8166
imp 8167 89
* 1 8164
+ 8169 8160
= 290 8170
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 8168 8175
imp 8176 89
+ 5 1758
s 8178
+ 8179 1
* 7042 278
s 8181
= 8180 8182
imp 8183 89
all 8184
imp 8185 89
* 1 8182
+ 8187 8178
= 255 8188
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 8186 8193
imp 8194 89
imp 8195 89
imp 8177 8196
imp 8197 89
* 1873 255
s 8199
= 169 8200
imp 8201 89
all 8202
imp 8203 89
* 1 8200
+ 8205 17
= 262 8206
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
imp 8204 8211
imp 8212 89
+ 1651 1
= 8214 8200
imp 8215 89
all 8216
imp 8217 89
+ 8205 1231
= 262 8219
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
imp 8218 8224
imp 8225 89
+ 1873 1
* 2662 262
s 8228
= 8227 8229
imp 8230 89
all 8231
imp 8232 89
* 1 8229
+ 8234 1229
= 290 8235
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
imp 8233 8240
imp 8241 89
= 7 8229
imp 8243 89
all 8244
imp 8245 89
+ 8234 5
= 290 8247
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 8246 8252
imp 8253 89
= 1231 1
imp 8254 8255
imp 8242 8256
* 3639 290
s 8258
= 169 8259
imp 8260 89
all 8261
imp 8262 89
* 1 8259
+ 8264 17
= 288 8265
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 8263 8270
imp 8271 89
= 7 8259
imp 8273 89
all 8274
imp 8275 89
+ 8264 5
= 288 8277
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
imp 8276 8282
imp 8283 89
imp 8284 104
imp 8272 8285
all 8286
imp 5213 104
imp 4836 8288
all 8289
all 8290
= 473 458
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
imp 457 8296
imp 8297 89
= 473 280
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
imp 277 8303
imp 8304 89
imp 8305 104
imp 8298 8306
all 8307
all 8308
all 8309
spec 471 255 1513
spec 8310 278 8311
spec 8291 1231 8312
spec 8287 991 8313
spec 8257 5 8314
* 1873 475
s 8316
= 8214 8317
imp 8318 89
all 8319
imp 8320 89
* 1 8317
+ 8322 1231
= 473 8323
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
imp 8321 8328
imp 8329 89
= 8227 1873
imp 8331 89
all 8332
imp 8333 89
+ 2662 1
= 8335 2662
imp 8336 89
all 8337
imp 8338 89
* 2662 473
s 8340
= 7 8341
imp 8342 89
all 8343
imp 8344 89
* 1 8341
+ 8346 5
= 991 8347
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 8345 8352
imp 8353 89
imp 8354 8254
imp 8339 8355
spec 7481 1231 1513
spec 8356 991 8357
spec 92 1651 1513
mp 8334 8358 8359
mp 8330 8360 1513
mp 8226 8315 8361
* 6 262
s 8363
= 250 8364
imp 8365 89
all 8366
imp 8367 89
* 1 8364
+ 8369 112
= 290 8370
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 8368 8375
imp 8376 89
subst 8377 17 1231 1513 1513
mp 8213 8362 8378
+ 7037 1759
s 8380
+ 8381 1
= 8382 8164
imp 8383 89
all 8384
imp 8385 89
+ 8169 8380
= 290 8387
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
imp 8386 8392
imp 8393 89
+ 1229 1775
s 8395
+ 8396 1
= 8397 8182
imp 8398 89
all 8399
imp 8400 89
+ 8187 8395
= 255 8402
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 8401 8407
imp 8408 89
imp 8409 89
imp 8394 8410
imp 8411 89
* 1873 127
s 8413
= 7 8414
imp 8415 89
all 8416
imp 8417 89
* 1 8414
+ 8419 5
= 278 8420
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
imp 8418 8425
imp 8426 89
+ 1418 1
= 8428 8414
imp 8429 89
all 8430
imp 8431 89
+ 8419 991
= 278 8433
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
imp 8432 8438
imp 8439 89
* 2662 278
s 8441
= 8214 8442
imp 8443 89
all 8444
imp 8445 89
* 1 8442
+ 8447 1231
= 255 8448
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 8446 8453
imp 8454 89
= 7 8442
imp 8456 89
all 8457
imp 8458 89
+ 8447 5
= 255 8460
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
imp 8459 8465
imp 8466 89
= 991 1
imp 8467 8468
imp 8455 8469
* 3639 255
s 8471
= 169 8472
imp 8473 89
all 8474
imp 8475 89
* 1 8472
+ 8477 17
= 262 8478
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
imp 8476 8483
imp 8484 89
= 7 8472
imp 8486 89
all 8487
imp 8488 89
+ 8477 5
= 262 8490
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 8489 8495
imp 8496 89
imp 8497 104
imp 8485 8498
all 8499
= 7 7234
imp 8501 89
all 8502
imp 8503 89
+ 7239 5
= 290 8505
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
imp 8504 8510
imp 8511 89
imp 8512 104
imp 7247 8513
all 8514
all 8515
= 288 458
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
imp 457 8521
imp 8522 89
= 288 280
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
imp 277 8528
imp 8529 89
imp 8530 104
imp 8523 8531
all 8532
all 8533
all 8534
spec 471 127 1513
spec 8535 112 8536
spec 8516 1231 8537
spec 8500 473 8538
spec 8470 1 8539
* 1873 290
s 8541
= 8428 8542
imp 8543 89
all 8544
imp 8545 89
* 1 8542
+ 8547 991
= 288 8548
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
imp 8546 8553
imp 8554 89
* 2662 288
s 8556
= 7 8557
imp 8558 89
all 8559
imp 8560 89
* 1 8557
+ 8562 5
= 475 8563
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 8561 8568
imp 8569 89
imp 8570 8467
imp 8339 8571
spec 7934 1231 1513
spec 8572 473 8573
mp 8334 8574 8359
mp 8555 8575 1513
mp 8440 8540 8576
* 6 278
s 8578
= 169 8579
imp 8580 89
all 8581
imp 8582 89
* 1 8579
+ 8584 17
= 255 8585
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
imp 8583 8590
imp 8591 89
subst 8592 17 1231 1513 1513
mp 8427 8577 8593
* 6969 127
s 8595
= 6988 8596
imp 8597 89
all 8598
imp 8599 89
* 1 8596
+ 8601 6986
= 278 8602
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
imp 8600 8607
imp 8608 89
* 6969 255
s 8610
= 6968 8611
imp 8612 89
all 8613
imp 8614 89
* 1 8611
+ 8616 6966
= 262 8617
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
imp 8615 8622
imp 8623 89
mp 8624 1513 1513
mp 8609 8625 1513
intro 8626
subst 8412 473 1 8594 8627
subst 8198 991 5 8379 8628
subst 8158 1231 17 8159 8629
mp 1571 1513 8630
intro 8631
mp 7418 8117 8632
intro 8633
dne 8634
intro 8635
intro 8636
intro 8637
gen 8638
gen 8639
gen 8640
mp 1881 1513 8641
mp 6645 1513 1513
mp 6661 8643 1513
intro 8644
mp 6664 8642 8645
intro 8646
mp 6667 7416 8647
intro 8648
mp 6670 7370 8649
intro 8650
mp 6673 7324 8651
intro 8652
mp 7322 7323 8653
intro 8654
mp 7209 7210 8655
intro 8656
mp 7156 7157 8657
intro 8658
intro 8659
mp 6917 1513 1513
intro 8661
intro 8662
mp 6919 1513 8663
intro 8664
dne 8665
mp 6917 8660 8666
intro 8667
mp 6661 1513 1513
intro 8669
intro 8670
mp 6919 1513 8671
intro 8672
dne 8673
mp 6661 8668 8674
intro 8675
mp 6920 8676 1513
mp 7100 1513 8677
intro 8678
gen 8679
mp 6922 1513 8680
intro 8681
dne 8682
mp 7027 1513 8683
intro 8684
gen 8685
mp 6925 6955 8686
intro 8687
dne 8688
intro 8689
mp 6704 1513 1513
intro 8691
intro 8692
mp 6706 1513 8693
intro 8694
dne 8695
mp 6704 8690 8696
intro 8697
mp 6697 1513 1513
intro 8699
intro 8700
mp 6706 1513 8701
intro 8702
dne 8703
mp 6697 8698 8704
intro 8705
mp 6707 8706 1513
mp 6910 1513 8707
intro 8708
gen 8709
mp 6709 1513 8710
intro 8711
dne 8712
mp 6853 1513 8713
intro 8714
gen 8715
mp 6712 6796 8716
intro 8717
dne 8718
intro 8719
mp 1064 1513 1513
intro 8721
intro 8722
mp 1066 1513 8723
intro 8724
dne 8725
mp 1064 8720 8726
intro 8727
mp 1049 1513 1513
intro 8729
intro 8730
mp 1066 1513 8731
intro 8732
dne 8733
mp 1049 8728 8734
intro 8735
mp 1067 1513 1513
intro 8737
intro 8738
mp 1069 1513 8739
intro 8740
dne 8741
mp 1067 8736 8742
intro 8743
mp 1033 1513 1513
intro 8745
intro 8746
mp 1069 1513 8747
intro 8748
dne 8749
mp 1033 8744 8750
intro 8751
mp 1070 1513 1513
intro 8753
intro 8754
mp 1072 1513 8755
intro 8756
dne 8757
mp 1070 8752 8758
intro 8759
mp 1072 1513 5761
intro 8761
dne 8762
mp 248 8760 8763
intro 8764
mp 1073 1513 1513
intro 8766
intro 8767
mp 1075 1513 8768
intro 8769
dne 8770
mp 1073 8765 8771
intro 8772
mp 1075 1513 5777
intro 8774
dne 8775
mp 232 8773 8776
intro 8777
mp 1076 8778 1513
mp 6685 1513 8779
intro 8780
gen 8781
mp 1078 1513 8782
intro 8783
dne 8784
mp 6628 1513 8785
intro 8786
gen 8787
mp 1081 1513 8788
intro 8789
dne 8790
mp 6571 1513 8791
intro 8792
gen 8793
mp 1084 1513 8794
intro 8795
dne 8796
mp 6514 1513 8797
intro 8798
gen 8799
mp 1087 1513 8800
intro 8801
dne 8802
intro 8803
gen 8804
gen 8805
gen 8806
gen 8807
gen 8808
mp 1167 6474 8809
intro 8810
imp 8512 89
all 8812
imp 961 89
all 8814
imp 8815 89
= 475 432
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
imp 430 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
all 8826
spec 663 255 1513
spec 8827 278 8828
spec 8816 5 8829
* 372 290
s 8831
= 7 8832
imp 8833 89
all 8834
imp 8835 89
* 1 8832
+ 8837 5
= 288 8838
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 8836 8843
imp 8844 89
= 169 707
imp 8846 89
all 8847
imp 8848 89
* 1 707
+ 8850 17
= 255 8851
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
imp 8849 8856
imp 8857 89
= 7 707
imp 8859 89
all 8860
imp 8861 89
+ 8850 5
= 255 8863
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
imp 8862 8868
imp 8869 89
* 372 255
s 8871
= 169 8872
imp 8873 89
all 8874
imp 8875 89
* 1 8872
+ 8877 17
= 262 8878
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
imp 8876 8883
imp 8884 89
= 7 8872
imp 8886 89
all 8887
imp 8888 89
+ 8877 5
= 262 8890
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
imp 8889 8895
imp 8896 89
imp 8897 104
imp 8885 8898
* 374 262
s 8900
= 169 8901
imp 8902 89
all 8903
imp 8904 89
* 1 8901
+ 8906 17
= 290 8907
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
imp 8905 8912
imp 8913 89
= 7 8901
imp 8915 89
all 8916
imp 8917 89
+ 8906 5
= 290 8919
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
imp 8918 8924
imp 8925 89
imp 8926 104
imp 8914 8927
all 8928
spec 5418 17 5439
spec 8929 1 8930
spec 8899 5 8931
= 250 127
imp 8933 89
all 8934
imp 8935 89
= 373 278
imp 8937 89
all 8938
imp 8939 89
imp 8845 8897
imp 8940 8941
imp 6756 929
imp 914 8943
all 8944
spec 8945 17 1513
spec 8942 1 8946
mp 8936 8947 1513
mp 8512 8948 1513
mp 8870 8932 8949
mp 8858 8950 1513
subst 8845 1 5 8951 1513
mp 7247 1513 8952
intro 8953
gen 8954
mp 8813 8830 8955
intro 8956
dne 8957
intro 8958
intro 8959
intro 8960
gen 8961
gen 8962
gen 8963
gen 8964
gen 8965
gen 8966
gen 8967
mp 986 8811 8968
intro 8969
imp 691 627
imp 588 8971
all 8972
+ 278 17
+ 8974 1
= 8975 5
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
imp 8973 8980
imp 8981 89
imp 8982 89
imp 588 8983
imp 8984 89
imp 8985 89
all 8986
+ 255 112
+ 8988 1
= 8989 5
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
imp 630 8994
imp 8995 89
imp 8996 89
imp 588 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
spec 640 113 1513
spec 9002 5 9003
* 374 5
s 9005
= 373 9006
imp 9007 89
all 9008
imp 9009 89
* 1 9006
+ 9011 127
= 17 9012
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
imp 9010 9017
imp 9018 89
= 169 262
imp 9020 89
all 9021
imp 9022 89
imp 9023 6729
all 9024
all 9025
imp 9026 89
imp 9019 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 929 882
imp 914 9036
all 9037
all 9038
imp 9039 89
all 9040
+ 278 1
= 9042 5
imp 9043 89
all 9044
imp 9045 89
= 8 278
imp 9047 89
all 9048
imp 9049 89
imp 9050 627
imp 588 9051
all 9052
+ 255 1
= 9054 5
imp 9055 89
all 9056
imp 9057 89
imp 961 882
imp 9023 9059
all 9060
all 9061
imp 9062 89
all 9063
imp 9064 89
imp 9058 9065
imp 9053 9066
imp 588 9067
+ 262 1
= 9069 5
imp 9070 89
all 9071
imp 9072 89
imp 6756 882
imp 819 9074
all 9075
all 9076
imp 9077 89
all 9078
imp 9079 89
imp 9073 9080
imp 630 9081
imp 588 9082
all 9083
+ 290 1
= 9085 5
imp 9086 89
all 9087
imp 9088 89
imp 7979 882
imp 819 9090
all 9091
all 9092
imp 9093 89
all 9094
imp 9095 89
imp 9089 9096
imp 630 9097
imp 588 9098
all 9099
all 9100
spec 895 127 1513
spec 9101 112 9102
spec 9084 17 9103
spec 9068 1 9104
mp 588 9105 1513
mp 8973 9106 1513
= 9042 8974
imp 9108 89
all 9109
imp 9110 89
= 9054 8988
imp 9112 89
all 9113
imp 9114 89
imp 8993 9058
imp 9115 9116
= 9069 17
imp 9118 89
all 9119
imp 9120 89
imp 108 9073
imp 9121 9122
all 9123
+ 127 5
spec 125 127 1513
spec 9124 9125 9126
spec 9117 1 9127
= 9125 9125
spec 9109 5 1513
refl 9125
law 9131
mp 9129 9130 9132
intro 9133
mp 9111 9128 9134
mp 8979 9135 1513
mp 9046 9107 9136
* 517 5
s 9138
= 531 9139
imp 9140 89
all 9141
imp 9142 89
* 1 9139
+ 9144 278
= 17 9145
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
imp 9143 9150
imp 9151 89
= 169 290
imp 9153 89
all 9154
imp 9155 89
imp 9156 6757
all 9157
all 9158
imp 9159 89
imp 9152 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
* 374 112
s 9169
= 373 9170
imp 9171 89
all 9172
imp 9173 89
* 1 9170
+ 9175 127
= 5 9176
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
imp 9174 9181
imp 9182 89
= 127 4529
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
imp 4527 9188
imp 9189 89
= 112 4529
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
imp 4527 9195
imp 9196 89
imp 9190 9197
imp 9023 9198
all 9199
all 9200
imp 9201 89
imp 9183 9202
imp 9203 89
imp 9204 89
all 9205
imp 9050 739
imp 588 9207
all 9208
= 8 255
imp 9210 89
all 9211
imp 9212 89
imp 9213 805
imp 588 9214
all 9215
* 517 127
s 9217
= 169 9218
imp 9219 89
all 9220
imp 9221 89
* 1 9218
+ 9223 17
= 5 9224
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
imp 9222 9229
imp 9230 89
= 278 827
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
imp 825 9236
imp 9237 89
imp 9238 841
imp 9156 9239
all 9240
all 9241
imp 9242 89
imp 9231 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 623 9248
imp 9216 9249
imp 801 9250
imp 623 695
imp 588 9252
all 9253
= 5 8851
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
imp 8849 9259
imp 9260 89
= 255 922
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
imp 920 9266
imp 9267 89
= 112 922
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
imp 920 9273
imp 9274 89
imp 9268 9275
imp 819 9276
all 9277
all 9278
imp 9279 89
imp 9261 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 691 9285
imp 9254 9286
imp 687 9287
all 9288
spec 857 1 1513
spec 856 5 9290
spec 9289 112 9291
spec 9251 17 9292
mp 584 9293 1513
mp 9209 9294 1513
= 8989 17
imp 9296 89
all 9297
imp 9298 89
= 113 8988
imp 9300 89
all 9301
imp 9302 89
+ 262 127
= 128 9304
imp 9305 89
all 9306
imp 9307 89
+ 9304 1
= 9309 5
imp 9310 89
all 9311
imp 9312 89
imp 9313 867
imp 9308 9314
= 9042 17
imp 9316 89
all 9317
imp 9318 89
imp 108 9046
imp 9319 9320
all 9321
spec 125 17 1513
spec 9322 8974 9323
spec 9315 5 9324
+ 17 278
= 9326 8974
spec 9301 278 1513
+ 1 112
= 113 9329
spec 15 17 1513
spec 9330 278 9331
mp 9327 9328 9332
intro 9333
mp 9303 9325 9334
mp 9299 9335 1513
mp 117 9295 9336
= 518 1051
imp 9338 89
all 9339
imp 9340 89
+ 1056 255
= 17 9342
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
imp 9341 9347
imp 9348 89
= 169 288
imp 9350 89
all 9351
imp 9352 89
imp 7782 439
imp 9353 9354
all 9355
all 9356
imp 9357 89
imp 9349 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
spec 9364 1 1513
imp 961 9197
imp 9023 9368
all 9369
all 9370
imp 9371 89
imp 9183 9372
imp 9373 89
spec 9163 17 1513
mp 9183 1513 1513
= 250 290
imp 9377 89
all 9378
imp 9379 89
= 278 4964
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
imp 4963 9385
imp 9386 89
= 127 4964
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 4963 9392
imp 9393 89
imp 9387 9394
imp 9380 9395
= 278 922
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
imp 920 9401
imp 9402 89
imp 9268 9403
imp 9353 9404
all 9405
spec 9406 5 1513
spec 9396 1 9407
mp 9023 9408 1513
imp 5213 9387
imp 9380 9410
imp 7782 9268
imp 9353 9412
all 9413
spec 9414 5 1513
spec 9411 1 9415
mp 9023 9416 1513
mp 961 9417 1513
mp 9190 9409 9418
intro 9419
intro 9420
gen 9421
gen 9422
mp 9371 9376 9423
intro 9424
mp 9374 9375 9425
intro 9426
mp 9165 9367 9427
intro 9428
intro 9429
mp 9201 1513 1513
intro 9431
intro 9432
mp 9203 1513 9433
intro 9434
dne 9435
mp 9201 9430 9436
intro 9437
intro 9376
intro 9439
mp 9203 1513 9440
intro 9441
dne 9442
mp 9183 9438 9443
intro 9444
mp 9204 9445 1513
mp 9366 1513 9446
intro 9447
gen 9448
mp 9206 9337 9449
intro 9450
dne 9451
mp 9168 1513 9452
intro 9453
gen 9454
mp 9041 9137 9455
intro 9456
dne 9457
intro 9458
mp 8979 1513 1513
intro 9460
intro 9461
mp 8981 1513 9462
intro 9463
dne 9464
mp 8979 9459 9465
intro 9466
mp 8973 1513 1513
intro 9468
intro 9469
mp 8981 1513 9470
intro 9471
dne 9472
mp 8973 9467 9473
intro 9474
mp 8982 1513 1513
intro 9476
intro 9477
mp 8984 1513 9478
intro 9479
dne 9480
mp 8982 9475 9481
intro 9482
mp 588 1513 1513
intro 9484
intro 9485
mp 8984 1513 9486
intro 9487
dne 9488
mp 588 9483 9489
intro 9490
mp 8985 9491 1513
mp 9035 1513 9492
intro 9493
gen 9494
mp 8987 9004 9495
intro 9496
dne 9497
gen 9498
gen 9499
gen 9500
gen 9501
mp 946 8970 9502
intro 9503
= 169 127
imp 9505 89
all 9506
imp 9507 89
imp 929 9197
imp 9508 9509
all 9510
all 9511
imp 9512 89
all 9513
imp 9514 89
imp 623 9515
all 9516
= 25 17
imp 9518 89
all 9519
imp 9520 89
spec 9516 5 1513
spec 92 5 1513
mp 9521 9522 9523
intro 9524
= 169 372
imp 9526 89
all 9527
imp 9528 89
imp 9529 9509
all 9530
all 9531
imp 9532 89
all 9533
imp 9534 89
imp 746 9535
imp 9516 9536
all 9537
= 2 17
imp 9539 89
all 9540
imp 9541 89
= 169 0
imp 9543 89
all 9544
imp 9545 89
imp 9546 883
all 9547
all 9548
imp 9549 89
all 9550
imp 9551 89
imp 9542 9552
ind 9516
= 0 432
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
imp 430 9559
imp 9560 89
imp 4536 9561
imp 9546 9562
all 9563
all 9564
spec 9550 0 1513
= 169 17
imp 9567 89
all 9568
imp 9569 89
spec 181 5 1513
= 250 5
imp 9572 89
all 9573
imp 9574 89
imp 97 9575
imp 254 9576
= 373 17
imp 9578 89
all 9579
imp 9580 89
imp 108 5269
imp 9581 9582
all 9583
spec 125 6 1513
spec 9584 0 9585
spec 9577 5 9586
mp 9546 9587 1513
spec 97 5 1513
mp 9542 9588 9589
mp 9570 9571 9590
intro 9591
dne 9592
intro 9593
intro 9594
gen 9595
gen 9596
mp 9565 9566 9597
intro 9598
intro 9599
mp 9553 9554 9600
mp 623 1513 1513
= 169 374
imp 9603 89
all 9604
imp 9605 89
imp 961 841
imp 9606 9607
all 9608
all 9609
imp 9610 89
all 9611
imp 9612 89
imp 4971 89
all 9614
imp 929 89
all 9616
imp 9617 89
= 288 432
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
imp 430 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
all 9628
spec 663 278 1513
spec 9629 127 9630
spec 9618 5 9631
= 169 517
imp 9633 89
all 9634
imp 9635 89
imp 6756 9275
imp 9636 9637
all 9638
all 9639
imp 9640 89
all 9641
imp 9642 89
= 169 7941
imp 9644 89
all 9645
imp 9646 89
+ 7946 17
= 5 9648
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
imp 9647 9653
imp 9654 89
imp 9403 9275
imp 914 9656
all 9657
all 9658
imp 9659 89
imp 9655 9660
imp 9661 89
imp 9662 89
all 9663
= 233 278
imp 9665 89
all 9666
imp 9667 89
= 59 255
imp 9669 89
all 9670
imp 9671 89
imp 9050 9672
imp 588 9673
all 9674
* 374 255
s 9676
= 169 9677
imp 9678 89
all 9679
imp 9680 89
* 1 9677
+ 9682 17
= 5 9683
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
imp 9681 9688
imp 9689 89
= 255 954
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
imp 952 9695
imp 9696 89
= 112 954
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
imp 952 9702
imp 9703 89
imp 9697 9704
imp 9023 9705
all 9706
all 9707
imp 9708 89
imp 9690 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9050 9714
imp 9675 9715
imp 9668 9716
= 233 255
imp 9718 89
all 9719
imp 9720 89
= 59 262
imp 9722 89
all 9723
imp 9724 89
imp 623 9725
imp 588 9726
all 9727
= 5 7240
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
imp 7238 9733
imp 9734 89
= 262 6749
imp 9736 89
all 9737
imp 9738 89
imp 9739 89
imp 6747 9740
imp 9741 89
= 112 6749
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
imp 6747 9747
imp 9748 89
imp 9742 9749
imp 819 9750
all 9751
all 9752
imp 9753 89
imp 9735 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9213 9759
imp 9728 9760
imp 9721 9761
all 9762
= 290 827
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
imp 825 9768
imp 9769 89
imp 9770 841
imp 819 9771
all 9772
all 9773
imp 9774 89
imp 815 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
imp 623 9780
imp 808 9781
imp 801 9782
all 9783
all 9784
spec 857 5 1513
spec 9785 112 9786
spec 9763 17 9787
spec 9717 1 9788
mp 687 9789 1513
= 8 262
imp 9791 89
all 9792
imp 9793 89
imp 9794 9672
imp 588 9795
spec 9796 1 1513
mp 588 9797 1513
= 128 255
imp 9799 89
all 9800
imp 9801 89
= 25 278
imp 9803 89
all 9804
imp 9805 89
imp 9046 108
imp 9806 9807
spec 125 1 1513
spec 124 112 9809
spec 9808 278 9810
mp 691 9811 1513
mp 9802 9812 1513
mp 9213 9798 9813
intro 9814
intro 9815
gen 9816
mp 698 9790 9817
= 9069 127
imp 9819 89
all 9820
imp 9821 89
= 25 290
imp 9823 89
all 9824
imp 9825 89
imp 9089 108
imp 9826 9827
spec 124 255 9809
spec 9828 112 9829
= 8 290
imp 9831 89
all 9832
imp 9833 89
imp 5070 9834
= 8 288
imp 9836 89
all 9837
imp 9838 89
imp 961 9839
all 9840
= 8 475
imp 9842 89
all 9843
imp 9844 89
imp 8823 9845
all 9846
all 9847
spec 862 255 1513
spec 9848 278 9849
spec 9841 17 9850
spec 9835 1 9851
mp 4971 9852 1513
mp 9794 9830 9853
mp 9822 9854 1513
mp 691 9818 9855
= 169 1034
imp 9857 89
all 9858
imp 9859 89
imp 7782 9704
imp 9860 9861
all 9862
all 9863
imp 9864 89
all 9865
imp 9866 89
spec 9865 1 1513
imp 2323 89
= 250 262
imp 9870 89
all 9871
imp 9872 89
= 255 5407
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
imp 5406 9878
imp 9879 89
= 127 5407
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
imp 5406 9885
imp 9886 89
imp 9880 9887
imp 9873 9888
= 278 6749
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
imp 6747 9894
imp 9895 89
imp 9742 9896
imp 9156 9897
all 9898
spec 9899 5 1513
spec 9889 1 9900
mp 914 9901 1513
= 7 4717
imp 9903 89
all 9904
imp 9905 89
+ 4722 5
= 473 9907
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
imp 9906 9912
imp 9913 89
imp 9914 9880
imp 9873 9915
imp 7820 9742
imp 9156 9917
all 9918
spec 9919 5 1513
spec 9916 1 9920
mp 914 9921 1513
mp 6756 9922 1513
mp 9403 9902 9923
intro 9924
= 25 255
imp 9926 89
all 9927
imp 9928 89
imp 1406 9575
imp 121 9930
spec 210 5 1513
spec 9931 278 9932
= 250 6
imp 9934 89
all 9935
imp 9936 89
imp 9937 121
spec 611 5 1513
spec 9938 278 9939
mp 9636 9940 1513
mp 9929 9933 9941
mp 9869 9942 1513
mp 914 9925 9943
mp 9275 1513 9944
intro 9945
* 6 290
s 9947
= 169 9948
imp 9949 89
all 9950
imp 9951 89
* 1 9948
+ 9953 17
= 127 9954
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
imp 9952 9959
imp 9960 89
subst 2322 5 278 1513 2964
* 517 288
s 9963
= 7 9964
imp 9965 89
all 9966
imp 9967 89
* 1 9964
+ 9969 5
= 475 9970
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
imp 9968 9975
imp 9976 89
* 1034 290
s 9978
= 7 9979
imp 9980 89
all 9981
imp 9982 89
* 1 9979
+ 9984 5
= 127 9985
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
imp 9983 9990
imp 9991 89
= 373 9964
imp 9993 89
all 9994
imp 9995 89
+ 9969 127
= 475 9997
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
imp 9996 10002
imp 10003 89
* 1034 475
s 10005
= 531 10006
imp 10007 89
all 10008
imp 10009 89
* 1 10006
+ 10011 278
= 473 10012
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
imp 10010 10017
imp 10018 89
= 7 10006
imp 10020 89
all 10021
imp 10022 89
+ 10011 5
= 473 10024
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
imp 10023 10029
imp 10030 89
imp 10031 2319
imp 10019 10032
* 1353 473
s 10034
= 169 10035
imp 10036 89
all 10037
imp 10038 89
* 1 10035
+ 10040 17
= 991 10041
imp 10042 89
all 10043
imp 10044 89
imp 10045 89
imp 10039 10046
imp 10047 89
= 7 10035
imp 10049 89
all 10050
imp 10051 89
+ 10040 5
= 991 10053
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
imp 10052 10058
imp 10059 89
imp 10060 104
imp 10048 10061
all 10062
* 249 991
s 10064
= 169 10065
imp 10066 89
all 10067
imp 10068 89
* 1 10065
+ 10070 17
= 1231 10071
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
imp 10069 10076
imp 10077 89
= 7 10065
imp 10079 89
all 10080
imp 10081 89
+ 10070 5
= 1231 10083
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
imp 10082 10088
imp 10089 89
imp 10090 104
imp 10078 10091
all 10092
all 10093
= 1229 458
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
imp 457 10099
imp 10100 89
= 1229 280
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
imp 277 10106
imp 10107 89
imp 10108 104
imp 10101 10109
all 10110
all 10111
all 10112
spec 471 288 1513
spec 10113 290 10114
spec 10094 278 10115
spec 10063 112 10116
spec 10033 1 10117
mp 10004 10118 1513
mp 9977 10119 1513
subst 9992 112 1 10120 1513
intro 10121
* 6 475
s 10123
= 169 10124
imp 10125 89
all 10126
imp 10127 89
* 1 10124
+ 10129 17
= 473 10130
imp 10131 89
all 10132
imp 10133 89
imp 10134 89
imp 10128 10135
imp 10136 89
subst 3850 278 5 9962 3852
subst 10137 5 278 10138 1513
mp 9977 10122 10139
subst 9961 278 5 9962 10140
mp 9275 1513 10141
intro 10142
mp 9869 9946 10143
intro 10144
dne 10145
intro 10146
intro 10147
gen 10148
gen 10149
mp 9640 9868 10150
intro 10151
intro 10152
mp 9659 1513 1513
intro 10154
intro 10155
mp 9661 1513 10156
intro 10157
dne 10158
mp 9659 10153 10159
intro 10160
mp 9655 1513 1513
intro 10162
intro 10163
mp 9661 1513 10164
intro 10165
dne 10166
mp 9655 10161 10167
intro 10168
mp 9662 10169 1513
mp 9867 1513 10170
intro 10171
gen 10172
mp 9664 9856 10173
intro 10174
dne 10175
mp 9643 1513 10176
intro 10177
gen 10178
mp 9615 9632 10179
intro 10180
dne 10181
mp 9613 1513 10182
intro 10183
gen 10184
mp 9514 9602 10185
intro 10186
dne 10187
intro 10188
= 25 168
imp 10190 89
all 10191
imp 10192 89
imp 186 108
imp 10193 10194
spec 124 193 9809
spec 10195 17 10196
spec 102 1 1513
mp 102 10197 10198
mp 746 10199 1513
mp 623 10189 10200
intro 10201
intro 10202
gen 10203
mp 9538 9601 10204
mp 9517 9525 10205
intro 10206
intro 10207
intro 10208
gen 10209
gen 10210
gen 10211
gen 10212
mp 896 9504 10213
intro 10214
mp 436 1513 1513
intro 10216
intro 10217
mp 438 1513 10218
intro 10219
dne 10220
+ 5 431
= 10222 127
spec 9804 431 1513
* 5 273
+ 17 10225
= 10226 1
subst 4280 127 432 1513 4282
= 25 42
spec 15 5 1513
spec 10229 431 10230
subst 10227 432 127 10228 10231
mp 10223 10224 10232
intro 10233
mp 9806 1513 10234
intro 10235
gen 10236
mp 435 10221 10237
intro 10238
dne 10239
intro 10240
gen 10241
gen 10242
gen 10243
gen 10244
mp 863 10215 10245
intro 10246
= 7 127
imp 10248 89
all 10249
imp 10250 89
* 8579 1
* 7941 17
s 10253
= 10252 10254
imp 10255 89
all 10256
imp 10257 89
imp 10251 10258
all 10259
imp 10260 89
all 10261
imp 204 695
imp 588 10263
all 10264
* 6 255
s 10266
* 10267 1
* 257 17
s 10269
= 10268 10270
imp 10271 89
all 10272
imp 10273 89
imp 746 10274
all 10275
imp 10276 89
all 10277
imp 10278 89
imp 10265 10279
imp 687 10280
spec 763 17 1513
spec 10281 5 10282
mp 801 10283 1513
mp 808 10284 1513
= 250 7941
imp 10286 89
all 10287
imp 10288 89
+ 7946 112
= 5 10290
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
imp 10289 10295
imp 10296 89
imp 929 9275
imp 914 10298
all 10299
all 10300
imp 10301 89
imp 10297 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
* 273 5
s 10308
* 272 278
+ 10310 17
* 10309 10311
+ 278 10312
= 10313 458
imp 10314 89
all 10315
imp 10316 89
imp 10317 89
imp 457 10318
imp 10319 89
* 9677 112
s 10321
* 9676 262
+ 10323 127
* 10322 10324
+ 262 10325
= 10326 827
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
imp 825 10331
imp 10332 89
imp 834 10333
imp 819 10334
all 10335
all 10336
imp 10337 89
imp 10320 10338
imp 10339 89
s 440
* 425 127
+ 10342 5
* 10341 10343
+ 127 10344
spec 10305 10345 1513
= 25 272
imp 10347 89
all 10348
imp 10349 89
imp 121 9937
spec 175 5 1513
spec 10351 425 10352
= 128 272
imp 10354 89
all 10355
imp 10356 89
= 25 127
imp 10358 89
all 10359
imp 10360 89
= 113 278
imp 10362 89
all 10363
imp 10364 89
imp 9046 121
imp 10365 10366
= 128 17
imp 10368 89
all 10369
imp 10370 89
imp 108 867
imp 10371 10372
all 10373
spec 125 5 1513
spec 10374 112 10375
spec 10367 425 10376
mp 10361 10377 1513
+ 7211 1
= 10379 272
imp 10380 89
all 10381
imp 10382 89
= 128 7211
imp 10384 89
all 10385
imp 10386 89
= 9042 4918
imp 10388 89
all 10389
imp 10390 89
+ 4918 1
= 10392 5
imp 10393 89
all 10394
imp 10395 89
imp 10396 9046
imp 10391 10397
= 9054 17
imp 10399 89
all 10400
imp 10401 89
imp 108 9058
imp 10402 10403
all 10404
spec 125 112 1513
spec 10405 218 10406
spec 10398 425 10407
= 112 218
imp 2319 9046
spec 110 112 1513
spec 10410 218 10411
= 1 7211
spec 56 112 1513
refl 218
law 10415
subst 10413 218 112 10414 10416
mp 10409 10412 10417
mp 10387 10408 10418
= 128 127
imp 10420 89
all 10421
imp 10422 89
= 233 249
imp 10424 89
all 10425
imp 10426 89
= 233 372
imp 10428 89
all 10429
imp 10430 89
= 10392 379
imp 10432 89
all 10433
imp 10434 89
imp 9046 10435
imp 10431 10436
= 233 374
imp 10438 89
all 10439
imp 10440 89
+ 7395 1
= 10442 9005
imp 10443 89
all 10444
imp 10445 89
imp 108 10446
imp 10441 10447
all 10448
= 10442 148
imp 10450 89
all 10451
imp 10452 89
imp 108 10453
imp 801 10454
all 10455
all 10456
spec 157 51 1513
spec 10457 168 10458
spec 10449 112 10459
spec 10437 112 10460
spec 579 17 1513
mp 10427 10461 10462
spec 92 112 1513
mp 10423 10463 10464
mp 10383 10419 10465
mp 10357 10378 10466
mp 10350 10353 10467
mp 457 1513 10468
* 1 10343
+ 10470 127
* 10471 426
+ 10472 5
= 10345 10473
spec 10315 10471 1513
s 778
* 10476 10311
+ 278 10477
* 1 10311
+ 10479 278
* 10480 273
+ 10481 17
= 10478 10482
* 7941 1
s 10484
* 7940 255
+ 10486 5
* 10485 10487
+ 255 10488
* 1 10487
+ 10490 255
* 10491 7941
+ 10492 5
= 10489 10493
all 10494
* 9677 1
s 10496
* 9676 17
+ 10498 5
* 10497 10499
+ 17 10500
* 1 10499
+ 10502 17
* 10503 9677
+ 10504 5
= 10501 10505
all 10506
all 10507
spec 776 425 1513
spec 10508 127 10509
spec 10495 5 10510
spec 10483 1 10511
mp 10474 10475 10512
intro 10513
mp 10317 10469 10514
intro 10515
mp 10320 1513 10516
* 821 1
= 10518 10325
imp 10519 89
all 10520
imp 10521 89
* 7234 1
= 10523 5
imp 10524 89
all 10525
imp 10526 89
+ 290 5
= 10528 7240
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
imp 7238 10533
imp 10534 89
imp 10527 10535
imp 7247 10536
+ 10486 112
* 10254 10538
= 169 8832
imp 10540 89
all 10541
imp 10542 89
+ 8837 17
= 288 10544
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
imp 10543 10549
imp 10550 89
* 8832 1
= 10552 5
imp 10553 89
all 10554
imp 10555 89
+ 288 5
= 10557 10544
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
imp 10543 10562
imp 10563 89
imp 10556 10564
imp 10551 10565
all 10566
* 4823 1
= 10568 5
imp 10569 89
all 10570
imp 10571 89
+ 475 5
= 10573 4829
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
imp 4827 10578
imp 10579 89
imp 10572 10580
imp 4836 10581
all 10582
all 10583
+ 473 5
= 10585 458
imp 10586 89
all 10587
imp 10588 89
imp 10589 89
imp 457 10590
imp 10591 89
imp 782 10592
imp 8298 10593
all 10594
all 10595
all 10596
spec 796 255 1513
spec 10597 278 10598
spec 10584 5 10599
spec 10567 1 10600
spec 10537 10539 10601
mp 834 10602 1513
= 10518 10322
imp 10604 89
all 10605
imp 10606 89
* 517 262
s 10608
* 10609 127
s 10610
= 10523 10611
imp 10612 89
all 10613
imp 10614 89
* 10611 5
= 10523 10616
imp 10617 89
all 10618
imp 10619 89
imp 10615 10620
= 10552 17
imp 10622 89
all 10623
imp 10624 89
= 10552 69
imp 10626 89
all 10627
imp 10628 89
imp 10625 10629
all 10630
spec 608 8579 1513
spec 10631 10254 10632
spec 10621 10538 10633
= 7 255
imp 10635 89
all 10636
imp 10637 89
* 8364 1
= 10639 10611
imp 10640 89
all 10641
imp 10642 89
imp 10638 10643
spec 10644 5 1513
mp 819 10645 1513
mp 10607 10634 10646
mp 10522 10603 10647
intro 10648
intro 10649
gen 10650
gen 10651
mp 10337 10517 10652
intro 10653
mp 10340 10346 10654
intro 10655
mp 10307 1513 10656
intro 10657
gen 10658
mp 10262 10285 10659
intro 10660
dne 10661
intro 10662
intro 10663
intro 10664
gen 10665
gen 10666
gen 10667
gen 10668
mp 858 10247 10669
intro 10670
mp 457 1513 1513
intro 10672
intro 10673
mp 464 1513 10674
intro 10675
dne 10676
mp 457 1513 10677
mp 462 1513 1513
intro 10679
intro 10680
mp 464 1513 10681
intro 10682
dne 10683
+ 255 17
= 10685 10290
imp 10686 89
all 10687
imp 10688 89
= 10484 17
imp 10690 89
all 10691
+ 262 112
+ 9682 127
= 10693 10694
imp 10695 89
all 10696
imp 10697 89
* 8 7941
+ 10699 112
= 10685 10700
spec 10696 8 1513
* 18 9677
+ 10703 127
= 9329 10704
* 5 7941
+ 10706 112
= 1 262
refl 255
law 10709
subst 10708 255 10707 1513 10710
* 17 9677
+ 10712 127
+ 10713 1
= 10714 10704
* 9677 5
= 1 10716
refl 10484
law 10718
subst 10717 10484 17 1513 10719
subst 4257 17 10484 10720 4265
+ 10713 10716
= 10722 1
* 127 278
* 1 10724
* 1 278
* 5 10724
* 5 278
+ 10728 112
+ 10727 10729
+ 5 10730
+ 10726 10731
+ 10725 10732
+ 1 10733
= 1 10704
= 10704 1
+ 10727 10728
+ 5 10737
+ 10726 10738
+ 10725 10739
+ 1 10740
+ 10741 112
* 278 255
* 5 10743
* 17 10743
+ 10745 1486
+ 17 10746
+ 1328 10747
+ 10744 10748
+ 5 10749
+ 10750 127
= 10751 1
+ 10740 112
+ 1 10753
+ 10749 127
+ 5 10755
= 10756 8
= 10755 1
+ 10739 112
+ 10725 10759
+ 10748 127
+ 10744 10761
+ 10744 1
= 10762 10763
= 10761 1
+ 10738 112
+ 10726 10766
+ 10747 127
+ 1328 10768
+ 1328 1
= 10769 10770
= 10768 1
+ 10737 112
+ 5 10773
+ 10746 127
+ 17 10775
= 10776 25
+ 10746 1
+ 1486 1
+ 10745 10779
= 10778 10780
* 255 262
* 112 10782
+ 10783 5
+ 10784 1
+ 10783 8
= 10785 10786
all 10787
spec 23 10727 1513
spec 10788 10728 10789
spec 10781 112 10790
refl 10774
law 10792
subst 10777 10773 10730 10791 10793
+ 10747 1
+ 17 10778
= 10795 10796
+ 112 8
= 159 10798
all 10799
spec 23 5 1513
spec 10800 10737 10801
spec 10797 112 10802
subst 10772 10774 10731 10794 10803
refl 10767
law 10805
subst 10771 10766 10731 10804 10806
+ 10748 1
+ 1328 10795
= 10808 10809
* 17 262
+ 10811 5
+ 10812 1
+ 10811 8
= 10813 10814
all 10815
spec 23 10726 1513
spec 10816 10738 10817
spec 10810 112 10818
subst 10765 10767 10732 10807 10819
refl 10760
law 10821
subst 10764 10759 10732 10820 10822
+ 10749 1
+ 10744 10808
= 10824 10825
* 17 10782
+ 10827 5
+ 10828 1
+ 10827 8
= 10829 10830
all 10831
spec 23 10725 1513
spec 10832 10739 10833
spec 10826 112 10834
subst 10758 10760 10733 10823 10835
refl 10754
law 10837
subst 10757 10753 10733 10836 10838
+ 10750 1
+ 5 10824
= 10840 10841
spec 23 1 1513
spec 22 10740 10843
spec 10842 112 10844
subst 10752 10754 10734 10839 10845
+ 1 127
= 10704 10847
= 10703 1
+ 10724 278
+ 51 10850
* 13 10851
+ 5 17
+ 10743 255
+ 51 10854
* 10853 10855
= 10856 1
+ 10725 10726
+ 1 10858
+ 10859 10738
+ 10744 1328
+ 5 10861
+ 10862 10747
= 10863 1
+ 10858 10738
+ 1 10865
+ 10861 10747
+ 5 10867
= 10868 8
+ 10861 1
+ 10744 10770
= 10870 10871
spec 10832 10726 10833
spec 10872 10738 10873
refl 10866
law 10875
subst 10869 10865 10740 10874 10876
+ 10862 1
+ 5 10870
= 10878 10879
spec 22 10858 10843
spec 10880 10738 10881
subst 10864 10866 10741 10877 10882
* 1 10851
* 5 10851
+ 10884 10885
* 5 10855
* 17 10855
+ 10887 10888
= 10889 1
+ 10859 10885
+ 10862 10888
= 10892 10878
= 10888 1
* 5 51
* 5 10850
+ 10895 10896
* 17 51
* 17 10854
+ 10898 10899
= 10900 1
+ 5 10896
+ 17 10899
= 10903 25
+ 10743 1
* 17 10905
+ 10745 70
= 10906 10907
* 112 8
+ 148 597
= 10909 10910
all 10911
spec 74 5 1513
spec 10912 10724 10913
spec 10908 278 10914
refl 10902
law 10916
subst 10904 10896 10737 10915 10917
+ 1 10899
= 10900 10919
spec 53 5 1513
refl 10897
law 10922
subst 10920 10895 5 10921 10923
subst 10901 10902 10738 10918 10924
* 17 233
+ 10898 70
= 10926 10927
spec 10912 51 10913
spec 10928 10850 10929
subst 10894 10897 10738 10925 10930
refl 10891
law 10932
subst 10893 10885 10738 10931 10933
+ 1 10888
= 10889 10935
= 10887 1
* 1 10850
+ 52 10938
* 5 10854
+ 10895 10940
= 10941 1
+ 1 10938
+ 5 10940
= 10944 8
* 5 10905
+ 10744 59
= 10946 10947
spec 74 1 1513
spec 73 10724 10949
spec 10948 278 10950
refl 10943
law 10952
subst 10945 10938 10858 10951 10953
+ 1 10940
= 10941 10955
spec 53 1 1513
refl 10939
law 10958
subst 10956 52 1 10957 10959
subst 10942 10943 10859 10954 10960
* 5 233
+ 10895 59
= 10962 10963
spec 73 51 10949
spec 10964 10850 10965
subst 10937 10939 10859 10961 10966
refl 10886
law 10968
subst 10936 10884 10859 10967 10969
subst 10890 10891 10860 10934 10970
* 10853 1
+ 59 70
= 10972 10973
spec 80 1 1513
spec 79 5 10975
spec 10974 10851 10976
subst 10857 10886 10860 10971 10977
subst 10857 10860 10741 10883 10978
* 13 7941
* 10853 9677
= 10981 10972
= 9677 1
+ 10850 51
+ 10854 51
= 10985 1
+ 51 278
+ 10724 10987
+ 10743 233
+ 51 10905
= 10989 10990
+ 10782 8
+ 10782 1
+ 5 10993
= 10992 10994
all 10995
spec 34 10724 1513
spec 10996 51 10997
spec 10991 278 10998
+ 278 51
+ 10724 11000
+ 255 51
+ 10743 11002
= 11003 10905
+ 1 255
= 9054 11005
spec 15 278 1513
spec 11006 51 11007
refl 11001
law 11009
subst 11004 11000 10987 11008 11010
+ 10854 1
+ 10743 9054
= 11012 11013
+ 10782 5
+ 11015 1
= 11016 10992
all 11017
spec 23 10724 1513
spec 11018 278 11019
spec 11014 51 11020
subst 10986 11001 10988 11011 11021
subst 10986 10988 10851 10999 11022
s 10850
= 1 10985
+ 10850 0
s 11026
+ 10854 0
s 11028
= 11029 193
add0 10850
law 11031
refl 11027
law 11033
subst 11030 11026 10850 11032 11034
addS 10850 0
law 11036
subst 10986 11027 11024 11035 11037
refl 10984
law 11039
subst 11025 10984 11024 11038 11040
= 9677 193
= 9676 1
+ 51 127
* 11044 278
* 10987 255
= 11046 1
+ 278 10724
spec 11006 10724 11007
+ 4918 10724
+ 4800 10743
+ 1 10743
= 11051 11052
spec 56 278 1513
refl 11050
law 11055
subst 11053 4918 278 11054 11056
* 10987 1
+ 55 1329
= 11058 11059
+ 51 5
* 11061 1
+ 55 59
= 11062 11063
all 11064
spec 80 51 1513
spec 11065 127 11066
spec 11060 278 11067
subst 11047 11050 11048 11057 11068
subst 11047 11048 10850 11049 11069
= 9676 1332
= 374 1
+ 127 51
+ 1 278
= 9042 11074
spec 15 127 1513
spec 11075 51 11076
= 1 11000
= 11000 1
+ 127 0
s 11080
+ 278 0
s 11082
= 11083 193
add0 127
law 11085
refl 11081
law 11087
subst 11084 11080 127 11086 11088
addS 127 0
law 11090
subst 11079 11081 372 11089 11091
refl 11073
law 11093
subst 11078 11073 372 11092 11094
subst 11072 11073 11044 11077 11095
refl 7940
law 11097
subst 11071 372 11044 11096 11098
subst 11043 11045 10850 11070 11099
refl 7941
law 11101
subst 11042 7940 10850 11100 11102
subst 10983 11024 10984 11041 11103
subst 10983 10984 10851 11023 11104
refl 10980
law 11106
subst 10982 7941 10851 11105 11107
= 10703 9682
spec 10229 1 10230
refl 10699
law 11111
subst 11109 8 13 11110 11112
subst 10849 10980 10852 11108 11113
subst 10849 10852 10741 10979 11114
refl 10700
law 11116
subst 10848 10699 10741 11115 11117
subst 10736 10742 10734 10846 11118
subst 10735 10700 10734 11119 11117
+ 10731 10859
+ 1486 127
+ 10745 11122
+ 17 11123
+ 11124 10862
= 11125 1
+ 10726 10730
+ 10725 11127
+ 1 11128
+ 5 11129
+ 1328 11123
+ 10744 11131
+ 5 11132
+ 17 11133
= 11134 1
+ 5 11128
+ 1 11136
+ 17 11132
+ 5 11138
= 11139 8
= 11138 1
+ 5 11127
+ 10725 11142
+ 17 11131
+ 10744 11144
= 11145 10763
+ 17 10770
+ 1328 25
= 11147 11148
+ 5 113
= 10798 11150
all 11151
spec 34 5 1513
spec 11152 10726 11153
spec 11149 10730 11154
refl 11143
law 11156
subst 11146 11142 10732 11155 11157
+ 17 10763
+ 10744 25
= 11159 11160
spec 11152 10725 11153
spec 11161 11127 11162
subst 11141 11143 10733 11158 11163
refl 11137
law 11165
subst 11140 11136 10733 11164 11166
spec 11152 1 11153
spec 32 11128 11168
subst 11135 11137 10734 11167 11169
+ 10730 10859
+ 5 11171
+ 11123 10862
+ 17 11173
= 11174 25
= 11173 1
+ 10726 10729
+ 10725 11177
+ 1 11178
+ 10727 11179
+ 1328 11122
+ 10744 11181
+ 5 11182
+ 10745 11183
= 11184 1
+ 10727 11178
+ 1 11186
+ 10745 11182
+ 5 11188
= 11189 8
= 11188 1
+ 10727 11177
+ 10725 11192
+ 10745 11181
+ 10744 11194
= 11195 10763
+ 10745 10770
+ 10745 1
+ 1328 11198
= 11197 11199
+ 10783 1
+ 5 11201
= 10786 11202
all 11203
spec 34 10727 1513
spec 11204 10726 11205
spec 11200 10729 11206
refl 11193
law 11208
subst 11196 11192 11127 11207 11209
+ 10745 10763
+ 10744 11198
= 11211 11212
spec 11204 10725 11205
spec 11213 11177 11214
subst 11191 11193 11128 11210 11215
refl 11187
law 11217
subst 11190 11186 11128 11216 11218
+ 10745 8
+ 5 11198
= 11220 11221
spec 11204 1 11205
spec 11222 11178 11223
subst 11185 11187 11129 11219 11224
+ 10729 10859
+ 10727 11226
+ 11122 10862
+ 10745 11228
= 11229 11198
= 11228 1
+ 10726 112
+ 10725 11232
+ 1 11233
+ 10728 11234
+ 1328 127
+ 10744 11236
+ 5 11237
+ 1486 11238
= 11239 1
+ 10728 11233
+ 1 11241
+ 1486 11237
+ 5 11243
= 11244 8
= 11243 1
+ 10728 11232
+ 10725 11247
+ 1486 11236
+ 10744 11249
= 11250 10763
+ 1486 10770
+ 1328 10779
= 11252 11253
+ 2303 8
+ 2303 1
+ 5 11256
= 11255 11257
all 11258
spec 34 10728 1513
spec 11259 10726 11260
spec 11254 112 11261
refl 11248
law 11263
subst 11251 11247 11177 11262 11264
+ 1486 10763
+ 10744 10779
= 11266 11267
spec 11259 10725 11260
spec 11268 11232 11269
subst 11246 11248 11178 11265 11270
refl 11242
law 11272
subst 11245 11241 11178 11271 11273
+ 1486 8
+ 5 10779
= 11275 11276
spec 11259 1 11260
spec 11277 11233 11278
subst 11240 11242 11179 11274 11279
+ 112 10859
+ 10728 11281
+ 127 10862
+ 1486 11283
= 11284 10779
= 11283 1
+ 112 10858
+ 1 11287
+ 127 10861
+ 5 11289
= 11290 8
= 11289 1
+ 112 10726
+ 10725 11293
+ 127 1328
+ 10744 11295
= 11296 10763
= 128 10847
spec 15 112 1513
spec 11298 10726 11299
refl 11294
law 11301
subst 11297 11293 11232 11300 11302
+ 127 10763
+ 10744 128
= 11304 11305
+ 278 8
+ 5 9042
= 11307 11308
all 11309
spec 34 112 1513
spec 11310 10725 11311
spec 11306 10726 11312
subst 11292 11294 11233 11303 11313
refl 11288
law 11315
subst 11291 11287 11233 11314 11316
+ 127 8
+ 5 128
= 11318 11319
spec 11310 1 11311
spec 11320 10858 11321
subst 11286 11288 11234 11317 11322
refl 11282
law 11324
subst 11285 11281 11234 11323 11325
+ 11122 1
+ 1486 128
= 11327 11328
+ 2303 5
+ 11330 1
= 11331 11255
all 11332
spec 23 10728 1513
spec 11333 112 11334
spec 11329 10859 11335
subst 11231 11282 11235 11326 11336
subst 11231 11235 11179 11280 11337
refl 11227
law 11339
subst 11230 11226 11179 11338 11340
+ 11123 1
+ 10745 11327
= 11342 11343
spec 10788 10729 10789
spec 11344 10859 11345
subst 11176 11227 11180 11341 11346
subst 11176 11180 11129 11225 11347
refl 11172
law 11349
subst 11175 11171 11129 11348 11350
+ 11124 1
+ 17 11342
= 11352 11353
spec 10800 10730 10801
spec 11354 10859 11355
subst 11126 11172 11130 11351 11356
subst 11126 11130 10734 11170 11357
+ 10731 10484
+ 11124 10716
= 11360 11352
= 10716 1
* 10851 1
* 10855 5
= 11364 1
* 10850 1
+ 55 11366
* 10854 5
+ 234 11368
= 11369 1
+ 1 11366
+ 5 11368
= 11372 8
= 11368 1
* 10724 1
+ 11375 1329
* 10743 5
* 255 5
+ 11377 11378
= 11379 1
+ 10725 1329
+ 10744 11378
= 11382 10763
= 4461 1332
spec 66 278 1513
spec 11384 1 11385
refl 11381
law 11387
subst 11383 1329 10726 11386 11388
+ 1 11378
= 11379 11390
= 11377 1
* 127 10726
* 278 1328
= 11394 1
* 6070 278
* 10728 1
* 5 1329
= 11397 11398
spec 86 1 1513
spec 85 127 11400
spec 11399 278 11401
* 127 1
* 11403 278
* 278 5
* 11405 255
= 11406 1332
= 1329 10726
spec 66 127 1513
spec 11408 1 11409
refl 11404
law 11411
subst 11407 11403 6070 11410 11412
= 1 11406
* 11405 1
* 278 59
= 11415 11416
* 11378 1
* 255 59
= 11418 11419
all 11420
spec 86 127 1513
spec 11421 1 11422
spec 11417 278 11423
subst 11414 11404 11393 11424 11412
subst 11395 11404 11396 11413 11425
subst 11395 11396 10725 11402 11426
* 127 1329
* 278 11378
= 11429 1329
refl 11428
law 11431
subst 11430 1329 10726 11386 11432
* 10743 1
* 278 4461
= 11434 11435
spec 11421 278 11422
spec 11436 1 11437
subst 11392 11428 11393 11433 11438
subst 11392 11393 10725 11427 11439
refl 11376
law 11441
subst 11391 11375 10725 11440 11442
subst 11380 11381 10858 11389 11443
* 10854 1
+ 11434 4461
= 11445 11446
* 11015 1
* 10782 1
+ 11449 59
= 11448 11450
all 11451
spec 80 10724 1513
spec 11452 278 11453
spec 11447 1 11454
subst 11374 11376 10858 11444 11455
refl 11371
law 11457
subst 11373 11366 10858 11456 11458
+ 1 11368
= 11369 11460
spec 56 1 1513
refl 11367
law 11463
subst 11461 55 1 11462 11464
subst 11370 11371 10859 11459 11465
* 10855 1
+ 55 11445
= 11467 11468
spec 11065 10850 11066
spec 11469 1 11470
subst 11365 11367 10859 11466 11471
= 10716 64
subst 11473 7941 10851 11105 10719
subst 11362 11363 10859 11472 11474
refl 11359
law 11476
subst 11361 10484 10859 11475 11477
+ 1 10716
= 10722 11479
= 10713 1
= 10713 10847
= 10712 1
= 10712 70
refl 10706
law 11485
subst 11484 7941 10851 11105 11486
subst 11483 10885 10738 10931 11487
refl 10707
law 11489
subst 11482 10706 10738 11488 11490
subst 11481 10766 10731 10804 11491
+ 10707 10484
refl 11493
law 11494
subst 11480 10707 10731 11492 11495
subst 10723 11359 11121 11478 11496
subst 10723 11121 10734 11358 11497
subst 10723 10734 10700 11120 11498
subst 10715 10484 17 10721 11499
subst 10705 10707 255 10711 11500
mp 10701 10702 11501
intro 11502
mp 10698 1513 11503
intro 11504
gen 11505
mp 10692 1513 11506
intro 11507
dne 11508
mp 10689 1513 11509
intro 11510
gen 11511
mp 461 10684 11512
intro 11513
dne 11514
mp 787 10678 11515
intro 11516
intro 11517
intro 11518
gen 11519
gen 11520
gen 11521
gen 11522
gen 11523
mp 797 10671 11524
intro 11525
* 127 112
+ 11527 17
* 897 11528
+ 112 11529
= 11530 1
* 5 112
* 1 11532
* 17 112
* 1 11534
* 112 112
* 17 11536
* 1 11537
+ 17 11534
+ 5 11539
+ 11538 11540
+ 11535 11541
+ 11533 11542
+ 64 11543
* 5 11528
+ 11545 112
* 11546 372
+ 11547 17
= 1 11548
= 11548 1
+ 11538 11539
+ 11535 11551
+ 11533 11552
+ 64 11553
+ 11554 5
* 5 17
* 17 127
* 5 11557
* 112 127
* 5 11559
* 127 127
* 112 11561
* 5 11562
+ 112 11559
+ 11563 11564
+ 11560 11565
+ 11558 11566
+ 11556 11567
+ 11568 17
= 11569 1
+ 11553 5
+ 64 11571
+ 11567 17
+ 11556 11573
+ 11556 1
= 11574 11575
= 11573 1
+ 11552 5
+ 11533 11578
+ 11566 17
+ 11558 11580
+ 11558 1
= 11581 11582
= 11580 1
+ 11551 5
+ 11535 11585
+ 11565 17
+ 11560 11587
+ 11560 1
= 11588 11589
= 11587 1
+ 11539 5
+ 11538 11592
+ 11564 17
+ 11563 11594
+ 11563 1
= 11595 11596
= 11594 1
+ 5 11534
+ 17 11599
+ 112 25
+ 17 113
= 11601 11602
all 11320
spec 34 17 1513
spec 11604 5 11605
spec 11603 11534 11606
+ 11534 5
+ 17 11608
+ 11559 17
+ 112 11610
= 11611 113
+ 11559 1
+ 1 11559
= 11613 11614
spec 15 11534 1513
spec 11615 5 11616
refl 11609
law 11618
subst 11612 11608 11599 11617 11619
+ 11564 1
+ 112 11613
= 11621 11622
+ 9125 1
= 11624 11318
all 11625
spec 23 17 1513
spec 11626 11534 11627
spec 11623 5 11628
subst 11598 11609 11600 11620 11629
subst 11598 11600 11540 11607 11630
refl 11593
law 11632
subst 11597 11592 11540 11631 11633
+ 11565 1
+ 11563 11621
= 11635 11636
* 278 278
* 127 11638
* 17 11639
+ 11640 5
+ 11641 1
+ 11640 8
= 11642 11643
all 11644
spec 23 11538 1513
spec 11645 11539 11646
spec 11637 5 11647
subst 11591 11593 11541 11634 11648
refl 11586
law 11650
subst 11590 11585 11541 11649 11651
+ 11566 1
+ 11560 11635
= 11653 11654
* 17 10724
+ 11656 5
+ 11657 1
+ 11656 8
= 11658 11659
all 11660
spec 23 11535 1513
spec 11661 11551 11662
spec 11655 5 11663
subst 11584 11586 11542 11652 11664
refl 11579
law 11666
subst 11583 11578 11542 11665 11667
+ 11567 1
+ 11558 11653
= 11669 11670
* 112 278
* 17 11672
+ 11673 5
+ 11674 1
+ 11673 8
= 11675 11676
all 11677
spec 23 11533 1513
spec 11678 11552 11679
spec 11671 5 11680
subst 11577 11579 11543 11668 11681
refl 11572
law 11683
subst 11576 11571 11543 11682 11684
+ 11568 1
+ 11556 11669
= 11686 11687
+ 11608 1
+ 11534 8
= 11689 11690
all 11691
spec 23 64 1513
spec 11692 11553 11693
spec 11688 5 11694
subst 11570 11572 11544 11685 11695
= 11548 42
= 11547 1
+ 11535 17
+ 64 11699
+ 51 112
* 11700 11701
+ 11560 112
+ 11556 11703
* 11704 11044
= 11705 1
+ 64 11533
+ 11707 11552
+ 11556 11558
+ 11709 1
+ 11556 11582
= 11710 11711
spec 11692 11533 11693
spec 11712 11552 11713
* 64 11701
* 11699 11701
+ 11715 11716
* 11556 11044
* 11703 11044
+ 11718 11719
= 11720 1
+ 11707 11716
+ 11709 11719
= 11723 11710
= 11719 1
+ 11535 11538
+ 11726 11539
+ 11560 11563
+ 11728 1
+ 11560 11596
= 11729 11730
spec 11661 11538 11662
spec 11731 11539 11732
* 11535 11701
* 17 11701
+ 11734 11735
* 11560 11044
* 112 11044
+ 11737 11738
= 11739 1
+ 11726 11735
+ 11728 11738
= 11742 11729
= 11738 1
+ 10898 11534
* 112 51
+ 11746 11559
= 11747 11614
spec 53 17 1513
refl 11745
law 11750
subst 11748 10898 17 11749 11751
* 112 233
+ 11746 597
= 11753 11754
* 127 8
* 127 5
+ 11757 11403
= 11756 11758
all 11759
spec 74 17 1513
spec 11760 51 11761
spec 11755 112 11762
subst 11744 11745 11539 11752 11763
refl 11741
law 11765
subst 11743 11735 11539 11764 11766
+ 1 11738
= 11739 11768
= 11737 1
* 11535 51
* 11535 112
+ 11771 11772
* 11560 51
* 11560 127
+ 11774 11775
= 11776 1
+ 11535 11772
+ 11560 11775
= 11779 11589
= 11775 1
* 11534 112
* 1 11782
* 11559 127
* 5 11784
= 11785 59
* 11559 1
* 112 11403
= 11787 11788
* 11757 1
* 127 59
= 11790 11791
all 11792
spec 86 17 1513
spec 11793 112 11794
spec 11789 112 11795
refl 11783
law 11797
subst 11786 11782 11537 11796 11798
* 11560 1
* 5 11787
= 11800 11801
spec 85 11534 11400
spec 11802 112 11803
subst 11781 11783 11538 11799 11804
refl 11778
law 11806
subst 11780 11772 11538 11805 11807
+ 1 11775
= 11776 11809
spec 53 11535 1513
refl 11773
law 11812
subst 11810 11771 11535 11811 11813
subst 11777 11778 11726 11808 11814
* 11560 233
+ 11774 11800
= 11816 11817
* 11656 8
* 11656 5
* 11656 1
+ 11820 11821
= 11819 11822
all 11823
spec 74 11535 1513
spec 11824 51 11825
spec 11818 112 11826
subst 11770 11773 11726 11815 11827
refl 11736
law 11829
subst 11769 11734 11726 11828 11830
subst 11740 11741 11727 11767 11831
* 11703 1
+ 11800 597
= 11833 11834
* 11657 1
+ 11821 59
= 11836 11837
all 11838
spec 80 11535 1513
spec 11839 17 11840
spec 11835 11701 11841
subst 11725 11736 11727 11832 11842
subst 11725 11727 11552 11733 11843
refl 11722
law 11845
subst 11724 11716 11552 11844 11846
+ 1 11719
= 11720 11848
= 11718 1
* 64 51
* 64 112
+ 11851 11852
* 11556 51
* 11556 127
+ 11854 11855
= 11856 1
+ 64 11852
+ 11556 11855
= 11859 11575
* 11556 1
* 5 70
= 11861 11862
spec 85 5 11400
spec 11863 112 11864
refl 11858
law 11866
subst 11860 11852 11533 11865 11867
+ 1 11855
= 11856 11869
spec 53 64 1513
refl 11853
law 11872
subst 11870 11851 64 11871 11873
subst 11857 11858 11707 11868 11874
* 11556 233
+ 11854 11861
= 11876 11877
* 11534 8
* 11534 5
* 11534 1
+ 11880 11881
= 11879 11882
all 11883
spec 74 64 1513
spec 11884 51 11885
spec 11878 112 11886
subst 11850 11853 11707 11875 11887
refl 11717
law 11889
subst 11849 11715 11707 11888 11890
subst 11721 11722 11708 11847 11891
* 11704 1
+ 11861 11833
= 11893 11894
* 11608 1
+ 11881 59
= 11896 11897
all 11898
spec 80 64 1513
spec 11899 11699 11900
spec 11895 11701 11901
subst 11706 11717 11708 11892 11902
subst 11706 11708 11554 11714 11903
* 11700 249
* 11704 372
= 11906 11893
= 372 1
+ 112 51
spec 11298 51 11299
= 1 11073
= 11073 1
+ 112 0
s 11913
= 11081 193
add0 112
law 11916
refl 11914
law 11918
subst 11915 11913 112 11917 11919
addS 112 0
law 11921
subst 11912 11914 249 11920 11922
refl 11909
law 11924
subst 11911 11909 249 11923 11925
subst 11908 11909 11701 11910 11926
refl 11905
law 11928
subst 11907 249 11701 11927 11929
* 1 372
= 11547 11931
= 11546 1
+ 64 11535
+ 11934 17
+ 11556 11560
+ 11936 1
+ 11556 11589
= 11937 11938
spec 11692 11535 11693
spec 11939 17 11940
= 11546 9329
= 11545 1
* 1 11599
* 5 25
+ 11556 59
= 11945 11946
spec 73 5 10949
spec 11947 11534 11948
= 11545 59
= 11528 1
= 11528 42
= 11403 6070
spec 66 112 1513
spec 11953 17 11954
refl 766
law 11956
subst 11952 676 11534 11955 11957
subst 11951 11608 11599 11617 11958
refl 769
law 11960
subst 11950 766 11599 11959 11961
subst 11943 11944 11934 11949 11962
refl 770
law 11964
subst 11942 769 11934 11963 11965
subst 11933 11935 11700 11941 11966
refl 771
law 11968
subst 11932 770 11700 11967 11969
subst 11698 11905 11702 11930 11970
subst 11698 11702 11554 11904 11971
refl 772
law 11973
subst 11697 771 11554 11972 11974
subst 11550 11555 11544 11696 11975
subst 11549 772 11544 11976 11974
+ 11538 11599
+ 11535 11978
+ 11533 11979
+ 64 11980
+ 17 11981
+ 17 11559
+ 11563 11983
+ 11560 11984
+ 11558 11985
+ 11556 11986
+ 112 11987
= 11988 1
+ 17 11980
+ 64 11990
+ 112 11986
+ 11556 11992
= 11993 11575
= 11992 1
+ 17 11979
+ 11533 11996
+ 112 11985
+ 11558 11998
= 11999 11582
= 11998 1
+ 17 11978
+ 11535 12002
+ 112 11984
+ 11560 12004
= 12005 11589
= 12004 1
+ 11538 11600
+ 112 11983
+ 11563 12009
= 12010 11596
refl 12008
law 12012
subst 12011 11600 11540 11607 12013
+ 112 11596
+ 11563 113
= 12015 12016
spec 11604 11538 11605
spec 12017 11599 12018
subst 12007 12008 11541 12014 12019
refl 12003
law 12021
subst 12006 12002 11541 12020 12022
+ 112 11589
+ 11560 113
= 12024 12025
spec 11604 11535 11605
spec 12026 11978 12027
subst 12001 12003 11542 12023 12028
refl 11997
law 12030
subst 12000 11996 11542 12029 12031
+ 112 11582
+ 11558 113
= 12033 12034
spec 11604 11533 11605
spec 12035 11979 12036
subst 11995 11997 11543 12032 12037
refl 11991
law 12039
subst 11994 11990 11543 12038 12040
+ 112 11575
+ 11556 113
= 12042 12043
spec 11604 64 11605
spec 12044 11980 12045
subst 11989 11991 11544 12041 12046
= 11530 113
= 11529 1
* 1 112
+ 1 12050
+ 51 12051
* 12052 11599
+ 5 6067
+ 51 12054
* 12055 11983
= 12056 1
+ 11533 11726
+ 64 12058
+ 11599 12059
+ 11558 11728
+ 11556 12061
+ 11983 12062
= 12063 1
+ 11538 11534
+ 11535 12065
+ 11533 12066
+ 64 12067
+ 5 12068
+ 11563 11559
+ 11560 12070
+ 11558 12071
+ 11556 12072
+ 17 12073
= 12074 1
+ 5 12067
+ 64 12076
+ 17 12072
+ 11556 12078
= 12079 11575
= 12078 1
+ 5 12066
+ 11533 12082
+ 17 12071
+ 11558 12084
= 12085 11582
= 12084 1
+ 5 12065
+ 11535 12088
+ 17 12070
+ 11560 12090
= 12091 11589
+ 17 11596
+ 11563 25
= 12093 12094
spec 11152 11538 11153
spec 12095 11534 12096
refl 12089
law 12098
subst 12092 12088 11978 12097 12099
+ 17 11589
+ 11560 25
= 12101 12102
spec 11152 11535 11153
spec 12103 12065 12104
subst 12087 12089 11979 12100 12105
refl 12083
law 12107
subst 12086 12082 11979 12106 12108
+ 17 11582
+ 11558 25
= 12110 12111
spec 11152 11533 11153
spec 12112 12066 12113
subst 12081 12083 11980 12109 12114
refl 12077
law 12116
subst 12080 12076 11980 12115 12117
+ 17 11575
+ 11556 25
= 12119 12120
spec 11152 64 11153
spec 12121 12067 12122
subst 12075 12077 11981 12118 12123
+ 11534 12059
+ 5 12125
+ 11559 12062
+ 17 12127
= 12128 25
= 12127 1
+ 11534 12058
+ 64 12131
+ 11559 12061
+ 11556 12133
= 12134 11575
= 12133 1
+ 11534 11726
+ 11533 12137
+ 11559 11728
+ 11558 12139
= 12140 11582
= 12139 1
+ 11534 11538
+ 11535 12143
+ 11559 11563
+ 11560 12145
= 12146 11589
spec 11615 11538 11616
refl 12144
law 12149
subst 12147 12143 12065 12148 12150
+ 11559 11589
+ 11560 11613
= 12152 12153
+ 10724 8
+ 10724 1
+ 5 12156
= 12155 12157
all 12158
spec 34 11534 1513
spec 12159 11535 12160
spec 12154 11538 12161
subst 12142 12144 12066 12151 12162
refl 12138
law 12164
subst 12141 12137 12066 12163 12165
+ 11559 11582
+ 11558 11613
= 12167 12168
spec 12159 11533 12160
spec 12169 11726 12170
subst 12136 12138 12067 12166 12171
refl 12132
law 12173
subst 12135 12131 12067 12172 12174
+ 11559 11575
+ 11556 11613
= 12176 12177
spec 12159 64 12160
spec 12178 12058 12179
subst 12130 12132 12068 12175 12180
refl 12126
law 12182
subst 12129 12125 12068 12181 12183
+ 11983 1
+ 17 11613
= 12185 12186
spec 10800 11534 10801
spec 12187 12059 12188
subst 12064 12126 12069 12184 12189
subst 12064 12069 11981 12124 12190
* 51 11599
* 12051 11599
+ 12192 12193
* 51 11983
* 12054 11983
+ 12195 12196
= 12197 1
+ 11599 12193
+ 11983 12196
= 12200 12185
= 12196 1
+ 11533 11538
+ 11934 12203
+ 11558 11563
+ 11936 12205
= 12206 1
+ 11535 12203
+ 64 12208
+ 11560 12205
+ 11556 12210
= 12211 11575
+ 11560 11582
+ 11558 11589
= 12213 12214
+ 11656 1
+ 5 12216
= 11659 12217
all 12218
spec 34 11535 1513
spec 12219 11533 12220
spec 12215 11538 12221
refl 12209
law 12223
subst 12212 12208 12058 12222 12224
spec 11939 12203 11940
subst 12207 12209 12059 12225 12226
* 12050 11599
+ 11944 12228
* 5 11983
* 6067 11983
+ 12230 12231
= 12232 1
+ 11934 12228
+ 11936 12231
= 12235 11937
= 12231 1
* 12050 5
* 12050 11534
+ 12238 12239
* 6067 17
* 6067 11559
+ 12241 12242
= 12243 1
+ 11533 12239
+ 11558 12242
= 12246 11582
= 12242 1
* 112 11534
* 1 12249
* 127 11559
* 5 12251
= 12252 59
= 12251 1
* 676 112
* 11527 127
= 12256 6070
refl 12255
law 12258
subst 12257 676 11534 11955 12259
= 1 12256
* 11527 1
* 127 597
= 12262 12263
all 11417
spec 86 112 1513
spec 12265 17 12266
spec 12264 112 12267
subst 12261 12255 12249 12268 12259
subst 12254 12255 11782 12260 12269
subst 12254 11782 11537 11796 12270
refl 12250
law 12272
subst 12253 12249 11537 12271 12273
* 6067 1
* 5 11403
= 12275 12276
spec 85 112 11400
spec 12277 11534 12278
subst 12248 12250 11538 12274 12279
refl 12245
law 12281
subst 12247 12239 11538 12280 12282
+ 1 12242
= 12243 12284
= 12241 1
* 1 148
* 5 146
= 12288 59
spec 11953 5 11954
refl 12287
law 12291
subst 12289 148 11532 12290 12292
spec 12277 5 12278
subst 12286 12287 11533 12293 12294
refl 12240
law 12296
subst 12285 12238 11533 12295 12297
subst 12244 12245 12203 12283 12298
* 6067 25
+ 12241 12275
= 12300 12301
* 17 278
* 12303 8
* 12303 5
* 12303 1
+ 12305 12306
= 12304 12307
all 12308
spec 74 12050 1513
spec 12309 5 12310
spec 12302 11534 12311
subst 12237 12240 12203 12299 12312
refl 12234
law 12314
subst 12236 12228 12203 12313 12315
+ 1 12231
= 12232 12317
refl 12229
law 12319
subst 12318 11944 11934 11949 12320
subst 12233 12234 12204 12316 12321
* 12054 1
+ 59 12275
= 12323 12324
spec 79 12050 10975
spec 12325 11599 12326
subst 12202 12229 12204 12322 12327
subst 12202 12204 12059 12227 12328
refl 12199
law 12330
subst 12201 12193 12059 12329 12331
+ 1 12196
= 12197 12333
= 12195 1
* 51 11534
+ 234 12336
* 51 11559
+ 7395 12338
= 12339 1
+ 5 12336
+ 17 12338
= 12342 25
spec 56 11534 1513
refl 12341
law 12345
subst 12343 12336 11534 12344 12346
+ 1 12338
= 12339 12348
spec 56 5 1513
refl 12337
law 12351
subst 12349 234 5 12350 12352
subst 12340 12341 11599 12347 12353
* 51 25
+ 7395 55
= 12355 12356
* 51 8
+ 234 55
= 12358 12359
all 12360
spec 74 51 1513
spec 12361 5 12362
spec 12357 11534 12363
subst 12335 12337 11599 12354 12364
refl 12194
law 12366
subst 12334 12192 11599 12365 12367
subst 12198 12199 12060 12332 12368
* 12055 1
+ 55 12323
= 12370 12371
spec 11065 12051 11066
spec 12372 11599 12373
subst 12057 12194 12060 12369 12374
subst 12057 12060 11981 12191 12375
* 12052 766
* 12055 11528
= 12378 12370
refl 12377
law 12380
subst 12379 766 11599 11959 12381
* 1 11528
= 11529 12383
= 897 1
+ 12051 51
+ 12054 51
= 12387 1
+ 51 12050
+ 1 12389
+ 5 233
+ 51 8
= 12391 12392
spec 34 1 1513
spec 33 51 12394
spec 12393 12050 12395
+ 12050 51
+ 1 12397
+ 6067 51
+ 5 12399
= 12400 8
+ 6067 1
+ 1 6067
= 12402 12403
spec 15 12050 1513
spec 12404 51 12405
refl 12398
law 12407
subst 12401 12397 12389 12406 12408
+ 12054 1
+ 5 12402
= 12410 12411
spec 22 12050 10843
spec 12412 51 12413
subst 12388 12398 12390 12409 12414
subst 12388 12390 12052 12396 12415
s 12051
= 1 12387
+ 12051 0
s 12419
+ 12054 0
s 12421
= 12422 193
add0 12051
law 12424
refl 12420
law 12426
subst 12423 12419 12051 12425 12427
addS 12051 0
law 12429
subst 12388 12420 12417 12428 12430
refl 12386
law 12432
subst 12418 12386 12417 12431 12433
= 897 193
= 379 1
* 11701 1
* 11044 5
= 12438 1
+ 55 597
+ 234 11757
= 12441 1
+ 1 597
+ 5 11757
= 12444 8
spec 11953 1 11954
refl 12443
law 12447
subst 12445 597 12050 12446 12448
+ 1 11757
= 12441 12450
refl 12440
law 12452
subst 12451 55 1 11462 12453
subst 12442 12443 12051 12449 12454
* 11044 1
+ 55 11403
= 12456 12457
spec 11065 112 11066
spec 12458 1 12459
subst 12439 12440 12051 12455 12460
= 379 64
refl 398
law 12463
subst 12462 249 11701 11927 12464
subst 12436 12437 12051 12461 12465
refl 765
law 12467
subst 12435 398 12051 12466 12468
subst 12385 12417 12386 12434 12469
subst 12385 12386 12052 12416 12470
refl 767
law 12472
subst 12384 765 12052 12471 12473
subst 12049 12377 12053 12382 12474
subst 12049 12053 11981 12376 12475
refl 768
law 12477
subst 12048 767 11981 12476 12478
subst 11531 11982 11544 12047 12479
subst 11531 11544 772 11977 12480
gen 12481
gen 12482
gen 12483
gen 12484
mp 777 11526 12485
intro 12486
imp 746 10258
all 12488
imp 12489 89
all 12490
imp 12491 89
imp 204 12492
all 12493
spec 12493 1 1513
spec 92 1 1513
mp 92 12495 12496
intro 12497
imp 410 10258
all 12499
imp 12500 89
all 12501
imp 12502 89
imp 368 12503
imp 12493 12504
all 12505
= 7 0
imp 12507 89
all 12508
imp 12509 89
imp 12510 755
all 12511
imp 12512 89
all 12513
imp 12514 89
imp 97 12515
ind 12493
* 6 112
s 12518
* 12519 1
* 426 0
s 12521
= 12520 12522
imp 12523 89
all 12524
imp 12525 89
imp 12510 12526
all 12527
spec 12513 0 1513
spec 181 1 1513
imp 97 186
imp 9546 12531
= 250 17
imp 12533 89
all 12534
imp 12535 89
imp 108 9575
imp 12536 12537
all 12538
spec 125 193 1513
spec 12539 0 12540
spec 12532 1 12541
mp 12510 12542 1513
spec 97 1 1513
mp 97 12543 12544
mp 180 12530 12545
intro 12546
dne 12547
intro 12548
gen 12549
mp 12528 12529 12550
intro 12551
intro 12552
mp 12516 12517 12553
spec 10195 5 10196
mp 102 12555 10198
mp 368 12556 1513
mp 204 1513 12557
= 7 372
imp 12559 89
all 12560
imp 12561 89
* 9677 17
s 12563
= 10268 12564
imp 12565 89
all 12566
imp 12567 89
imp 12562 12568
all 12569
imp 12570 89
all 12571
imp 12572 89
* 707 5
= 12574 10485
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
all 12579
= 113 112
imp 12581 89
all 12582
imp 12583 89
* 821 5
= 12585 10497
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
all 12590
imp 12591 89
imp 10251 12592
imp 10423 12593
imp 9675 12594
imp 9668 12595
imp 9213 9725
imp 588 12597
all 12598
* 916 5
s 10523
= 12600 12601
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
all 12606
imp 12607 89
imp 368 12608
imp 9806 12609
imp 12599 12610
imp 9721 12611
all 12612
= 233 262
imp 12614 89
all 12615
imp 12616 89
= 59 290
imp 12618 89
all 12619
imp 12620 89
imp 691 12621
imp 588 12622
all 12623
* 948 5
* 4946 1
s 12626
= 12625 12627
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
all 12632
imp 12633 89
imp 368 12634
imp 702 12635
imp 12624 12636
imp 12617 12637
all 12638
all 12639
spec 723 112 1513
spec 12640 17 12641
spec 12613 17 12642
spec 12596 5 12643
mp 687 12644 1513
mp 698 12645 1513
spec 92 17 1513
mp 12584 12646 12647
mp 969 12648 1513
= 7 374
imp 12650 89
all 12651
imp 12652 89
* 10609 17
s 12654
= 10639 12655
imp 12656 89
all 12657
imp 12658 89
imp 12653 12659
all 12660
imp 12661 89
all 12662
imp 12663 89
= 7 517
imp 12665 89
all 12666
imp 12667 89
* 9948 1
* 9979 17
s 12670
= 12669 12671
imp 12672 89
all 12673
imp 12674 89
imp 12668 12675
all 12676
imp 12677 89
all 12678
imp 12679 89
* 127 12655
+ 12681 17
* 10609 12682
s 12683
= 10639 12684
imp 12685 89
all 12686
imp 12687 89
imp 12653 12688
all 12689
* 17 10485
+ 12691 1
spec 12678 12692 1513
* 948 1
= 12694 5
imp 12695 89
all 12696
imp 12697 89
s 10716
* 10322 12699
* 112 12699
+ 12701 5
* 9677 12702
s 12703
= 1 12684
* 10609 1
s 12706
* 127 12707
+ 12708 1
* 10609 12709
s 12710
* 10611 12707
= 12711 12712
* 9979 1
s 12714
* 5 12715
+ 12716 1
* 9979 12717
s 12718
* 9979 5
s 12720
* 12721 12715
= 12719 12722
all 12723
spec 734 9677 1513
spec 12724 112 12725
spec 12713 5 12726
refl 12704
law 12728
subst 12705 12704 12700 12727 12729
* 10611 12655
= 10639 12731
imp 12732 89
all 12733
imp 12734 89
* 9979 278
s 12736
= 12694 12737
imp 12738 89
all 12739
imp 12740 89
* 12737 5
= 12694 12742
imp 12743 89
all 12744
imp 12745 89
imp 12741 12746
= 10568 17
imp 12748 89
all 12749
imp 12750 89
= 10568 69
imp 12752 89
all 12753
imp 12754 89
imp 12751 12755
all 12756
* 193 255
s 12758
spec 608 12759 1513
spec 12757 10322 12760
spec 12747 12699 12761
= 7 278
imp 12763 89
all 12764
imp 12765 89
= 12669 12737
imp 12767 89
all 12768
imp 12769 89
imp 10638 12770
spec 12771 1 1513
spec 210 1 1513
spec 209 127 12773
spec 611 1 1513
spec 610 127 12775
mp 12653 12776 1513
mp 9050 12774 12777
mp 2325 12778 1513
mp 12766 12772 12779
mp 10643 12762 12780
mp 12735 1513 12781
intro 12782
* 9979 112
s 12784
* 12737 12785
= 12669 12786
imp 12787 89
all 12788
imp 12789 89
subst 2968 1 127 1513 2976
* 517 290
s 12792
* 12793 1
= 12794 5
imp 12795 89
all 12796
imp 12797 89
* 12699 10322
= 1 12731
* 10611 1
* 1 10611
= 12801 12802
spec 66 10322 1513
spec 12803 12699 12804
refl 12700
law 12806
subst 12800 12700 12799 12805 12807
* 8901 1
= 12809 12655
imp 12810 89
all 12811
imp 12812 89
= 12794 12785
imp 12814 89
all 12815
imp 12816 89
* 12785 5
= 12794 12818
imp 12819 89
all 12820
imp 12821 89
imp 12817 12822
* 1034 288
s 12824
* 12825 1
= 12826 17
imp 12827 89
all 12828
imp 12829 89
= 12826 69
imp 12831 89
all 12832
imp 12833 89
imp 12830 12834
all 12835
spec 608 8872 1513
spec 12836 12699 12837
spec 12823 10322 12838
* 8872 17
= 12840 12699
spec 12811 17 1513
mp 12841 12842 1513
intro 12843
mp 12813 12839 12844
subst 12798 12799 12700 12808 12845
subst 12790 127 1 12791 12846
mp 12735 1513 12847
intro 12848
mp 2325 12783 12849
intro 12850
dne 12851
subst 12698 12700 12704 12730 12852
intro 12853
gen 12854
mp 12690 12693 12855
intro 12856
mp 12680 1513 12857
intro 12858
gen 12859
mp 12577 1513 12860
intro 12861
dne 12862
mp 12664 1513 12863
intro 12864
gen 12865
mp 12580 12649 12866
intro 12867
dne 12868
mp 12573 1513 12869
intro 12870
gen 12871
mp 12491 12558 12872
intro 12873
dne 12874
intro 12875
intro 12876
gen 12877
mp 12506 12554 12878
mp 12494 12498 12879
intro 12880
intro 12881
gen 12882
gen 12883
mp 764 12487 12884
intro 12885
s 148
* 17 12887
+ 12888 5
* 112 12889
s 12890
= 12891 1
* 17 17
* 5 12893
* 1 12894
* 1 17
+ 12896 11556
+ 12895 12897
+ 51 12898
s 676
* 12900 12887
= 1 12901
= 12901 1
+ 51 11556
+ 51 12896
* 12904 12905
+ 51 11534
+ 51 11532
* 12907 12908
= 12909 1
+ 12895 11556
+ 12905 12911
* 5 11537
+ 12913 11534
+ 12908 12914
= 12915 1
+ 12896 12911
+ 51 12917
+ 11532 12914
+ 51 12919
= 12920 233
+ 12913 1
+ 11532 12922
+ 11532 1
+ 12913 12924
= 12923 12925
+ 11557 8
+ 11557 1
+ 5 12928
= 12927 12929
all 12930
spec 34 12896 1513
spec 12931 12895 12932
spec 12926 11556 12933
refl 12918
law 12935
subst 12921 12917 12898 12934 12936
+ 12908 1
+ 51 12924
= 12938 12939
+ 11061 1
= 12941 12392
all 12942
spec 23 51 1513
spec 12943 12896 12944
spec 12940 12911 12945
subst 12916 12918 12899 12937 12946
* 51 12905
* 11556 12905
+ 12948 12949
* 51 12908
* 11534 12908
+ 12951 12952
= 12953 1
+ 12905 12949
+ 12908 12952
= 12956 12938
= 12952 1
+ 11556 12895
+ 11534 1
+ 1 11534
= 12960 12961
spec 15 11556 1513
spec 12962 12895 12963
* 11556 12896
+ 11854 12965
* 11534 51
* 11534 11532
+ 12967 12968
= 12969 1
+ 11556 12965
+ 11534 12968
= 12972 12960
= 12968 1
* 1 12893
* 5 12975
* 5 11536
* 17 12977
= 12978 1
* 64 12893
spec 11863 12893 11864
* 59 12893
* 69 11536
* 1 11536
= 12983 12984
= 70 12896
spec 66 5 1513
spec 12986 1 12987
refl 12982
law 12989
subst 12985 59 64 12988 12990
= 1 12983
* 148 1
* 112 59
= 12993 12994
all 12995
spec 86 5 1513
spec 12996 1 12997
spec 84 12893 12998
subst 12992 12982 12976 12999 12990
subst 12979 12982 12980 12991 13000
subst 12979 12980 12895 12981 13001
* 17 12896
* 5 13003
* 112 11532
* 17 13005
= 13006 70
= 13005 1
* 12896 17
* 11532 1
* 5 597
= 13010 13011
spec 85 17 11400
spec 13012 17 13013
* 70 17
* 148 112
= 13016 12050
= 597 12050
spec 66 17 1513
spec 13018 1 13019
refl 13015
law 13021
subst 13017 70 12896 13020 13022
= 1 13016
spec 11793 1 11794
spec 12995 17 13025
subst 13024 13015 13003 13026 13022
subst 13008 13015 13009 13023 13027
subst 13008 13009 12975 13014 13028
refl 13004
law 13030
subst 13007 13003 12975 13029 13031
* 17 597
= 11881 13033
spec 12996 17 12997
spec 13034 12896 13035
subst 12974 13004 12976 13032 13036
subst 12974 12976 12895 13002 13037
refl 12971
law 13039
subst 12973 12965 12895 13038 13040
+ 1 12968
= 12969 13042
spec 53 11556 1513
refl 12966
law 13045
subst 13043 11854 11556 13044 13046
subst 12970 12971 12959 13041 13047
* 11534 233
+ 12967 11881
= 13049 13050
* 11559 8
* 11559 5
+ 13053 11787
= 13052 13054
all 13055
spec 74 11556 1513
spec 13056 51 13057
spec 13051 12896 13058
subst 12958 12966 12959 13048 13059
subst 12958 12959 12911 12964 13060
refl 12955
law 13062
subst 12957 12949 12911 13061 13063
+ 1 12952
= 12953 13065
= 12951 1
* 51 51
* 51 12896
+ 13068 13069
* 51 11532
+ 13068 13071
= 13072 1
+ 51 13069
+ 51 13071
= 13075 233
spec 56 12896 1513
refl 13074
law 13078
subst 13076 13069 12896 13077 13079
+ 1 13071
= 13072 13081
spec 56 51 1513
refl 13070
law 13084
subst 13082 13068 51 13083 13085
subst 13073 13074 12905 13080 13086
* 51 233
+ 13068 55
= 13088 13089
spec 12361 51 12362
spec 13090 12896 13091
subst 13067 13070 12905 13087 13092
refl 12950
law 13094
subst 13066 12948 12905 13093 13095
subst 12954 12955 12912 13064 13096
* 12907 1
+ 55 11881
= 13098 13099
spec 11065 11556 11066
spec 13100 12905 13101
subst 12910 12950 12912 13097 13102
subst 12910 12912 12899 12947 13103
* 12904 725
* 12907 12887
= 13106 13098
= 12887 1
+ 12896 51
+ 1 11532
= 12924 13110
spec 15 12896 1513
spec 13111 51 13112
s 12896
+ 11532 51
= 1 13115
= 13115 1
+ 12896 0
s 13118
+ 11532 0
s 13120
= 13121 193
add0 12896
law 13123
refl 13119
law 13125
subst 13122 13118 12896 13124 13126
addS 12896 0
law 13128
subst 13117 13119 13114 13127 13129
refl 13109
law 13131
subst 13116 13109 13114 13130 13132
= 12887 193
refl 725
law 13135
subst 13134 70 12896 13020 13136
subst 13108 13114 13109 13133 13137
subst 13108 13109 12905 13113 13138
refl 13105
law 13140
subst 13107 725 12905 13139 13141
* 1 12887
= 12901 13143
= 12900 1
+ 11556 51
spec 12962 51 12963
s 11556
+ 11534 51
= 1 13149
= 13149 1
+ 11556 0
s 13152
+ 11534 0
s 13154
= 13155 193
add0 11556
law 13157
refl 13153
law 13159
subst 13156 13152 11556 13158 13160
addS 11556 0
law 13162
subst 13151 13153 13148 13161 13163
refl 13146
law 13165
subst 13150 13146 13148 13164 13166
= 12900 193
spec 13018 5 13019
refl 730
law 13170
subst 13168 69 11556 13169 13171
subst 13145 13148 13146 13167 13172
subst 13145 13146 12904 13147 13173
refl 731
law 13175
subst 13144 730 12904 13174 13176
subst 12903 13105 12906 13142 13177
subst 12903 12906 12899 13104 13178
subst 12902 731 12899 13179 13176
+ 12898 51
+ 11532 11534
+ 12913 13182
+ 13183 51
= 13184 1
+ 51 12897
+ 12895 13186
+ 12913 233
+ 51 12922
= 13188 13189
* 17 11562
+ 13191 8
+ 13191 1
+ 5 13193
= 13192 13194
all 13195
spec 34 12895 1513
spec 13196 51 13197
spec 13190 12897 13198
+ 12897 51
+ 12895 13200
+ 13182 51
+ 12913 13202
= 13203 12922
= 13202 1
+ 12896 12904
+ 11532 233
= 13207 12939
spec 12931 51 12932
spec 13208 11556 13209
+ 12896 13146
+ 11532 13149
= 13212 12924
refl 13211
law 13214
subst 13213 13146 12904 13147 13215
+ 13182 1
+ 11532 12960
= 13217 13218
+ 11557 5
+ 13220 1
= 13221 12927
all 13222
spec 23 12896 1513
spec 13223 11556 13224
spec 13219 51 13225
subst 13205 13211 13206 13216 13226
subst 13205 13206 13186 13210 13227
refl 13201
law 13229
subst 13204 13200 13186 13228 13230
+ 13183 1
+ 12913 13217
= 13232 13233
+ 13191 5
+ 13235 1
= 13236 13192
all 13237
spec 23 12895 1513
spec 13238 12897 13239
spec 13234 51 13240
subst 13185 13201 13187 13231 13241
subst 13185 13187 12899 13199 13242
s 12898
= 1 13184
+ 12898 0
s 13246
+ 13183 0
s 13248
= 13249 193
add0 12898
law 13251
refl 13247
law 13253
subst 13250 13246 12898 13252 13254
addS 12898 0
law 13256
subst 13185 13247 13244 13255 13257
refl 13181
law 13259
subst 13245 13181 13244 13258 13260
= 12891 193
= 12890 1
* 1 11556
+ 13264 5
+ 1 13265
* 17 13266
* 5 11534
+ 13268 17
+ 5 13269
* 112 13270
= 13271 1
* 17 13265
+ 70 13273
* 112 13269
+ 148 13275
= 13276 1
+ 12896 13273
+ 11532 13275
= 13279 12924
= 13275 1
* 17 13264
+ 13282 69
* 112 13268
+ 13284 676
= 13285 1
+ 12895 69
+ 12913 676
= 13288 12922
refl 13287
law 13290
subst 13289 69 11556 13169 13291
+ 1 676
= 13285 13293
= 13284 1
* 17 11556
* 1 13296
* 5 12249
= 13298 59
= 12249 1
* 11556 17
spec 13034 17 13035
* 69 17
= 12255 12050
refl 13303
law 13305
subst 13304 69 11556 13169 13306
= 1 12255
* 676 1
* 112 70
= 13309 13310
spec 11793 5 11794
spec 13311 17 13312
subst 13308 13303 13296 13313 13306
subst 13300 13303 13301 13307 13314
subst 13300 13301 12894 13302 13315
refl 13297
law 13317
subst 13299 13296 12894 13316 13318
* 12896 11556
spec 13012 11556 13013
* 70 11556
* 148 11534
= 13323 11535
refl 13322
law 13325
subst 13324 70 12896 13020 13326
= 1 13323
spec 12995 11556 13025
subst 13328 13322 13282 13329 13326
subst 13295 13322 13320 13327 13330
subst 13295 13320 13297 13321 13331
subst 13295 13297 12895 13319 13332
refl 13283
law 13334
subst 13294 13282 12895 13333 13335
subst 13286 13287 12911 13292 13336
+ 13268 1
* 112 13338
+ 13284 597
= 13339 13340
spec 11760 13264 11761
spec 13341 5 13342
subst 13281 13283 12911 13337 13343
refl 13278
law 13345
subst 13280 13273 12911 13344 13346
+ 1 13275
= 13276 13348
refl 13274
law 13350
subst 13349 70 12896 13020 13351
subst 13277 13278 12917 13347 13352
spec 11760 1 11761
spec 10911 13265 13354
subst 13272 13274 12917 13353 13355
subst 13272 12917 12898 12934 13356
= 12890 597
= 12889 1
+ 13265 1
+ 13269 5
= 13361 1
+ 13264 13
+ 13268 8
+ 5 13338
= 13364 13365
* 17 11559
+ 13367 8
+ 13367 1
+ 5 13369
= 13368 13370
all 13371
spec 34 13264 1513
spec 13372 1 13373
spec 13366 5 13374
+ 13264 8
+ 13268 18
= 13377 13338
refl 13376
law 13379
subst 13378 8 13 11110 13380
+ 13269 1
+ 13268 25
= 13382 13383
+ 13367 5
+ 13385 1
= 13386 13368
all 13387
spec 23 13264 1513
spec 13388 5 13389
spec 13384 1 13390
subst 13362 13376 13363 13381 13391
subst 13362 13363 13266 13375 13392
= 12889 13
= 12888 1
* 5 12905
* 17 12908
= 13397 1
+ 5 13264
spec 10229 13264 10230
* 5 12896
+ 10895 13401
* 17 11532
+ 10898 13403
= 13404 1
+ 5 13401
+ 17 13403
= 13407 25
= 13403 1
* 64 17
spec 11863 17 11864
* 59 17
* 69 112
= 13413 12050
refl 13412
law 13415
subst 13414 59 64 12988 13416
= 1 13413
spec 84 17 12998
subst 13418 13412 13401 13419 13416
subst 13409 13412 13410 13417 13420
subst 13409 13410 13264 13411 13421
refl 13406
law 13423
subst 13408 13401 13264 13422 13424
+ 1 13403
= 13404 13426
refl 13402
law 13428
subst 13427 10895 5 10921 13429
subst 13405 13406 13399 13425 13430
spec 10928 12896 10929
subst 13398 13402 13399 13431 13432
subst 13398 13399 13265 13400 13433
= 12888 70
refl 726
law 13436
subst 13435 725 12905 13139 13437
subst 13395 13396 13265 13434 13438
refl 727
law 13440
subst 13394 726 13265 13439 13441
subst 13359 13360 13266 13393 13442
refl 728
law 13444
subst 13358 727 13266 13443 13445
subst 13263 13267 12898 13357 13446
refl 729
law 13448
subst 13262 728 12898 13447 13449
subst 12892 13244 13181 13261 13450
subst 12892 13181 12899 13243 13451
subst 12892 12899 731 13180 13452
gen 13453
gen 13454
gen 13455
mp 735 12886 13456
intro 13457
* 257 5
* 8872 1
s 13460
= 13459 13461
imp 13462 89
all 13463
imp 13464 89
imp 13465 89
all 13466
imp 13467 89
= 58 278
imp 13469 89
all 13470
spec 9674 193 1513
spec 579 1 1513
mp 579 13472 13473
= 113 127
imp 13475 89
all 13476
imp 13477 89
imp 867 186
imp 9508 13479
spec 12539 17 12540
spec 13480 112 13481
+ 193 5
= 13483 17
spec 744 5 1513
+ 6 17
= 13486 1
+ 51 13
+ 168 5
= 1 13489
= 13489 1
+ 51 17
+ 13492 5
= 13493 1
+ 51 18
= 13495 233
refl 12392
law 13497
subst 13496 8 13 11110 13498
+ 13492 1
+ 51 25
= 13500 13501
spec 12943 5 12944
spec 13502 1 13503
subst 13494 12392 13488 13499 13504
= 13489 13
= 168 1
+ 5 51
spec 10229 51 10230
+ 17 51
= 1 13510
= 13510 1
+ 5 0
s 13513
+ 17 0
s 13515
= 13516 193
add0 5
law 13518
refl 13514
law 13520
subst 13517 13513 5 13519 13521
addS 5 0
law 13523
subst 13512 13514 6 13522 13524
refl 13508
law 13526
subst 13511 13508 6 13525 13527
subst 13507 13508 11061 13509 13528
refl 7
law 13530
subst 13506 6 11061 13529 13531
subst 13491 12941 13488 13505 13532
subst 13490 7 13488 13533 13531
+ 233 5
spec 12943 1 12944
spec 12942 5 13536
= 13486 42
= 6 1
+ 1 51
spec 15 1 1513
spec 14 51 13541
= 1 13508
= 13508 1
+ 1 0
s 13545
= 13514 193
add0 1
law 13548
refl 13546
law 13550
subst 13547 13545 1 13549 13551
addS 1 0
law 13553
subst 13544 13546 193 13552 13554
refl 13540
law 13556
subst 13543 13540 193 13555 13557
subst 13539 13540 233 13542 13558
refl 13483
law 13560
subst 13538 193 233 13559 13561
subst 13487 13535 13488 13537 13562
subst 13487 13488 7 13534 13563
subst 13487 7 17 1513 13564
mp 13484 13485 13565
intro 13566
mp 746 13482 13567
mp 13478 13568 1513
mp 10251 13474 13569
* 5057 5
s 12809
= 13571 13572
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
all 13577
imp 13578 89
* 257 1
* 256 256
* 256 13581
s 13582
= 13580 13583
imp 13584 89
all 13585
= 233 256
imp 13587 89
all 13588
imp 13589 89
spec 674 703 1513
= 233 379
imp 13592 89
all 13593
imp 13594 89
imp 588 13595
imp 10431 13596
spec 595 168 1513
spec 13597 278 13598
mp 10427 13599 10462
mp 9721 13600 1513
mp 13590 13591 13601
* 5135 5
s 12794
= 13603 13604
imp 13605 89
all 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
* 372 17
* 372 5056
* 13612 13613
+ 13614 5
* 5057 13615
= 13616 13572
imp 13617 89
all 13618
imp 13619 89
* 249 5
* 249 256
* 13621 13622
+ 13623 1
spec 13609 13624 1513
* 257 13624
* 8872 13623
s 13627
= 13626 13628
spec 13618 13623 1513
= 13616 1
* 257 13623
+ 13632 13580
* 5057 13614
+ 13634 13571
= 13635 1
+ 13632 13583
* 5056 5056
* 5056 13638
s 13639
+ 13634 13640
= 13641 1
* 820 13623
s 13643
+ 13632 13644
* 7233 13614
s 13646
+ 13634 13647
= 13648 1
+ 257 820
* 13650 13623
s 13651
+ 5057 7233
* 13653 13614
s 13654
* 1 13614
s 13656
= 13655 13657
= 1 8901
= 8901 1
+ 249 168
* 13661 255
s 13662
+ 372 249
* 13664 262
s 13665
= 13666 1
+ 256 820
s 13668
= 1 13653
+ 5057 1
+ 5056 1
s 13672
= 13671 13673
spec 11 256 1513
spec 13674 820 13675
refl 13650
law 13677
subst 13670 13650 13669 13676 13678
= 13666 193
* 13664 1
+ 382 398
= 13681 13682
+ 374 5
* 13684 1
* 374 1
+ 13686 59
= 13685 13687
all 13688
spec 80 249 1513
spec 13689 168 13690
spec 13683 255 13691
refl 13663
law 13693
subst 13680 13662 13668 13692 13694
subst 13667 13669 13650 13679 13695
s 4464
= 8901 13697
+ 249 17
s 13699
= 1 13664
addS 249 17
law 13702
refl 13661
law 13704
subst 13701 13661 13700 13703 13705
= 374 193
+ 372 112
= 1 13708
refl 13699
law 13710
subst 13709 13699 127 1513 13711
refl 372
law 13713
subst 13707 127 13699 13712 13714
subst 11072 13700 13661 13706 13715
refl 8872
law 13717
subst 13698 372 13661 13716 13718
subst 13660 13663 13650 13696 13719
subst 13659 8872 13650 13720 13718
refl 13652
law 13722
subst 13658 13650 8872 13721 13723
+ 13632 13643
s 13725
+ 13634 13646
s 13727
= 13728 193
= 1 13654
* 13653 1
* 5057 1
* 7233 1
+ 13732 13733
= 13731 13734
+ 5135 5
* 13736 1
* 5135 1
+ 13738 59
= 13737 13739
all 13740
spec 80 257 1513
spec 13741 820 13742
spec 13735 13623 13743
refl 13651
law 13745
subst 13730 13651 13725 13744 13746
refl 13726
law 13748
subst 13729 13725 13651 13747 13749
addS 13632 13643
law 13751
subst 13649 13726 13652 13750 13752
subst 13649 13652 13628 13724 13753
+ 13634 193
= 13641 13755
= 1 13646
= 13646 1
* 168 13621
* 255 13622
* 13759 13760
* 262 13613
* 1 13762
= 13763 13639
* 249 13612
= 1 13765
= 13765 1
* 168 5
* 249 13768
* 249 17
* 372 13770
= 13771 382
refl 13769
law 13773
subst 13772 13768 255 1513 13774
+ 13268 11532
+ 11556 13776
+ 5 13777
= 1 13771
= 13771 1
+ 5 11556
* 11701 13781
* 11044 11539
= 13783 1
+ 13781 13776
+ 11539 1
+ 17 12960
= 13786 13787
spec 10800 11556 10801
spec 13788 13776 13789
* 51 13781
* 112 13781
+ 13791 13792
* 51 11539
* 127 11539
+ 13794 13795
= 13796 1
+ 13781 13792
+ 11539 13795
= 13799 13786
= 13795 1
+ 11532 13268
+ 1 11557
= 12928 13803
spec 15 11532 1513
spec 13804 13268 13805
* 112 11556
+ 148 13807
* 127 11534
+ 146 13809
= 13810 1
+ 11532 13807
+ 11557 13809
= 13813 12928
= 13809 1
* 5 676
* 17 11527
= 13817 70
refl 13816
law 13819
subst 13818 676 11534 11955 13820
* 11532 17
* 11557 1
* 17 11403
= 13823 13824
spec 12996 112 12997
spec 13825 17 13826
* 148 17
* 146 112
= 13829 12050
refl 13828
law 13831
subst 13830 148 11532 12290 13832
= 1 13829
* 146 1
* 127 70
= 13835 13836
spec 12265 5 12266
spec 13837 17 13838
subst 13834 13828 13807 13839 13832
subst 13815 13828 13822 13833 13840
subst 13815 13822 13816 13827 13841
subst 13815 13816 13268 13821 13842
refl 13812
law 13844
subst 13814 13807 13268 13843 13845
+ 1 13809
= 13810 13847
refl 13808
law 13849
subst 13848 148 11532 12290 13850
subst 13811 13812 13802 13846 13851
* 127 25
+ 146 11403
= 13853 13854
* 278 8
+ 11405 1329
= 13856 13857
all 13858
spec 74 112 1513
spec 13859 5 13860
spec 13855 11556 13861
subst 13801 13808 13802 13852 13862
subst 13801 13802 13776 13806 13863
refl 13798
law 13865
subst 13800 13792 13776 13864 13866
+ 1 13795
= 13796 13868
= 13794 1
* 51 11556
+ 234 13871
+ 7395 12336
= 13873 1
+ 5 13871
+ 17 12336
= 13876 25
spec 56 11556 1513
refl 13875
law 13879
subst 13877 13871 11556 13878 13880
+ 1 12336
= 13873 13882
refl 13872
law 13884
subst 13883 234 5 12350 13885
subst 13874 13875 13781 13881 13886
spec 12357 11556 12363
subst 13870 13872 13781 13887 13888
refl 13793
law 13890
subst 13869 13791 13781 13889 13891
subst 13797 13798 13785 13867 13892
spec 12458 13781 12459
subst 13784 13793 13785 13893 13894
subst 13784 13785 13778 13790 13895
* 11701 13768
* 11044 13770
= 13898 12456
= 13770 1
* 13492 5
* 11701 17
= 13902 1
+ 234 69
+ 7395 676
= 13905 1
+ 5 69
+ 17 676
= 13908 25
refl 13907
law 13910
subst 13909 69 11556 13169 13911
= 13905 13293
refl 13904
law 13914
subst 13913 234 5 12350 13915
subst 13906 13907 13781 13912 13916
= 12437 12440
spec 11065 17 11066
spec 13918 5 13919
subst 13903 13904 13781 13917 13920
= 13770 12896
= 249 1
spec 9330 51 9331
= 1 11909
= 11909 1
= 11914 193
add0 17
law 13928
refl 13516
law 13930
subst 13927 13515 17 13929 13931
addS 17 0
law 13933
subst 13926 13516 168 13932 13934
refl 13510
law 13936
subst 13925 13510 168 13935 13937
subst 13923 13510 13492 13924 13938
refl 13768
law 13940
subst 13922 168 13492 13939 13941
subst 13900 13901 13781 13921 13942
refl 13897
law 13944
subst 13899 13768 13781 13943 13945
* 1 13770
= 13771 13947
subst 13948 249 11701 11927 13774
subst 13780 13897 13782 13946 13949
subst 13780 13782 13778 13896 13950
subst 13779 13769 13778 13951 13774
+ 5 11532
* 13492 13953
+ 17 11557
* 11701 13955
= 13956 1
+ 11556 13268
+ 13953 13958
+ 11534 13367
+ 13955 13960
= 13961 1
+ 11532 13958
+ 5 13963
+ 11557 13960
+ 17 13965
= 13966 25
= 13965 1
+ 11556 13802
+ 11557 13367
+ 11534 13970
= 13971 12960
refl 13969
law 13973
subst 13972 13802 13776 13806 13974
+ 11557 12960
+ 11534 12928
= 13976 13977
+ 11672 8
+ 11672 1
+ 5 13980
= 13979 13981
all 13982
spec 34 11532 1513
spec 13983 11556 13984
spec 13978 13268 13985
subst 13968 13969 13777 13975 13986
refl 13964
law 13988
subst 13967 13963 13777 13987 13989
+ 13955 1
+ 17 12928
= 13991 13992
spec 10800 11532 10801
spec 13993 13958 13994
subst 13962 13964 13778 13990 13995
* 51 13953
* 17 13953
+ 13997 13998
* 51 13955
* 112 13955
+ 14000 14001
= 14002 1
+ 13953 13998
+ 13955 14001
= 14005 13991
= 14001 1
+ 69 13403
* 112 11557
+ 676 14009
= 14010 1
+ 11556 13403
+ 11534 14009
= 14013 12960
= 14009 1
* 11556 112
spec 13034 112 13035
* 676 127
= 14018 6070
refl 13413
law 14020
subst 14019 69 11556 13169 14021
= 1 14018
spec 13311 112 13312
subst 14023 13413 13403 14024 14021
subst 14015 13413 14016 14022 14025
subst 14015 14016 13268 14017 14026
refl 14012
law 14028
subst 14014 13403 13268 14027 14029
+ 1 14009
= 14010 14031
refl 14008
law 14033
subst 14032 69 11556 13169 14034
subst 14011 14012 13958 14030 14035
* 112 25
+ 676 597
= 14037 14038
spec 11760 5 11761
spec 14039 11532 14040
subst 14007 14008 13958 14036 14041
refl 14004
law 14043
subst 14006 13998 13958 14042 14044
+ 1 14001
= 14002 14046
= 14000 1
+ 234 13071
* 51 11557
+ 7395 14050
= 14051 1
+ 5 13071
+ 17 14050
= 14054 25
spec 56 11532 1513
refl 14053
law 14057
subst 14055 13071 11532 14056 14058
+ 1 14050
= 14051 14060
refl 14049
law 14062
subst 14061 234 5 12350 14063
subst 14052 14053 13953 14059 14064
spec 12357 11532 12363
subst 14048 14049 13953 14065 14066
refl 13999
law 14068
subst 14047 13997 13953 14067 14069
subst 14003 14004 13959 14045 14070
spec 13918 13953 13919
subst 13957 13999 13959 14071 14072
subst 13957 13959 13778 13996 14073
* 13492 13621
* 11701 13612
= 14076 12437
= 13612 1
* 11701 5
* 11044 17
= 14080 1
+ 234 148
+ 7395 146
= 14083 1
+ 5 148
+ 17 146
= 14086 25
refl 14085
law 14088
subst 14087 148 11532 12290 14089
+ 1 146
= 14083 14091
refl 14082
law 14093
subst 14092 234 5 12350 14094
subst 14084 14085 13953 14090 14095
spec 12458 5 12459
subst 14081 14082 13953 14096 14097
= 13612 12896
refl 13621
law 14100
subst 14099 249 11701 11927 14101
subst 14078 14079 13953 14098 14102
refl 14075
law 14104
subst 14077 13621 13953 14103 14105
* 1 13612
= 13765 14107
refl 13759
law 14109
subst 14108 168 13492 13939 14110
subst 13767 14075 13954 14106 14111
subst 13767 13954 13778 14074 14112
subst 13767 13778 13769 13952 14113
subst 13767 13769 256 13775 14114
subst 13766 13759 256 14115 14110
* 5056 1
= 14117 13639
= 1 13762
= 13762 1
* 255 249
* 14121 256
* 262 372
* 14123 5056
* 1 5056
= 14124 14125
= 1634 4464
spec 66 255 1513
spec 14127 249 14128
refl 14122
law 14130
subst 14126 14121 256 14129 14131
= 1 14124
* 14123 1
* 262 382
= 14134 14135
* 291 1
* 290 59
= 14137 14138
all 14139
spec 86 255 1513
spec 14140 249 14141
spec 14136 256 14142
subst 14133 14122 13760 14143 14131
subst 14120 14122 13581 14132 14144
refl 13760
law 14146
subst 14119 13760 13581 14145 14147
refl 13582
law 14149
subst 14118 13581 13760 14148 14150
subst 13764 256 13759 14116 14151
* 13612 1
* 7233 14153
* 13765 1634
= 14154 14155
* 8831 59
* 379 1854
= 14157 14158
all 14159
* 374 17
* 14161 59
* 9005 70
= 14162 14163
all 14164
all 14165
spec 682 168 1513
spec 14166 255 14167
spec 14160 13621 14168
spec 14156 13622 14169
subst 13758 13761 13582 14152 14170
refl 13643
law 14172
subst 13757 13643 13582 14171 14173
refl 13637
law 14175
subst 13756 13582 13643 14174 14176
subst 13642 13645 13628 13754 14177
+ 13634 1
= 13635 14179
refl 13633
law 14181
subst 14180 13580 13583 1513 14182
subst 13636 13637 13628 14178 14183
+ 13614 1
* 5057 14185
+ 13634 13732
= 14186 14187
* 5135 8
+ 13603 13738
= 14189 14190
all 14191
spec 74 257 1513
spec 14192 13623 14193
spec 14188 1 14194
subst 13631 13633 13628 14184 14195
mp 13629 13630 14196
intro 14197
mp 13620 13625 14198
intro 14199
mp 13611 1513 14200
intro 14201
gen 14202
mp 13586 13602 14203
intro 14204
dne 14205
mp 13579 1513 14206
intro 14207
gen 14208
mp 13471 13570 14209
intro 14210
dne 14211
mp 13468 1513 14212
intro 14213
gen 14214
mp 367 1513 14215
intro 14216
dne 14217
intro 14218
intro 14219
intro 14220
intro 14221
gen 14222
gen 14223
gen 14224
gen 14225
mp 724 13458 14226
intro 14227
* 11527 69
= 14229 1
* 112 83
* 112 69
* 127 14232
= 14233 1
* 112 11862
* 146 148
= 1 14236
spec 13837 70 13838
refl 678
law 14239
subst 14237 678 14235 14238 14240
= 14233 11403
= 14232 1
* 17 148
= 1 14244
= 14244 1
= 14244 70
refl 11862
law 14248
subst 14247 70 12896 13020 14249
subst 14246 13401 13264 13422 14250
subst 14245 11862 13264 14251 14249
* 17 64
= 13807 1
* 1 69
= 13816 59
refl 14255
law 14257
subst 14256 69 11556 13169 14258
* 12896 5
spec 13012 5 13013
* 70 5
= 13828 12896
refl 14262
law 14264
subst 14263 70 12896 13020 14265
= 1 13828
spec 12995 5 13025
subst 14267 14262 14253 14268 14265
subst 14254 14262 14260 14266 14269
subst 14254 14260 14255 14261 14270
subst 14254 14255 13264 14259 14271
= 14232 597
refl 83
law 14274
subst 14273 59 64 12988 14275
subst 14243 14253 13264 14272 14276
subst 14243 13264 11862 14252 14277
refl 14231
law 14279
subst 14242 83 11862 14278 14280
subst 14234 14235 678 14241 14281
spec 12264 59 12267
subst 14230 14231 678 14282 14283
gen 14284
gen 14285
gen 14286
gen 14287
mp 683 14228 14288
intro 14289
spec 665 1 1513
mp 588 14291 1513
* 168 1
* 17 12893
s 14294
= 14293 14295
imp 14296 89
all 14297
imp 14298 89
s 59
* 6 14300
= 14301 669
spec 14297 14300 1513
s 64
* 193 14304
* 1 1
* 1 14306
s 14307
= 14305 14308
subst 2322 5 193 1513 2964
* 6 5
s 14311
* 8122 14312
= 14313 1
+ 14306 14307
+ 14306 14315
+ 14306 14316
+ 1 14317
+ 1 14318
+ 1 14319
+ 51 14320
+ 51 14321
* 193 193
* 193 14323
s 14324
* 6 6
* 6 14326
s 14327
= 1 14328
= 14328 1
+ 14321 51
+ 667 668
+ 667 14332
+ 667 14333
+ 5 14334
+ 5 14335
+ 5 14336
+ 51 14337
+ 14338 51
= 14339 1
+ 14320 51
+ 51 14341
+ 14337 51
+ 51 14343
= 14344 233
= 14343 1
+ 51 14319
+ 1 14347
spec 12393 14319 12395
+ 14319 51
+ 1 14350
+ 14336 51
+ 5 14352
= 14353 8
= 14352 1
+ 51 14318
+ 1 14356
spec 12393 14318 12395
+ 14318 51
+ 1 14359
+ 14335 51
+ 5 14361
= 14362 8
= 14361 1
+ 51 14317
+ 1 14365
spec 12393 14317 12395
+ 14317 51
+ 1 14368
+ 14334 51
+ 5 14370
= 14371 8
= 14370 1
+ 51 14316
+ 14306 14374
+ 667 233
+ 667 1
+ 51 14377
= 14376 14378
+ 12893 8
+ 12893 1
+ 5 14381
= 14380 14382
all 14383
spec 34 14306 1513
spec 14384 51 14385
spec 14379 14316 14386
+ 14316 51
+ 14306 14388
+ 14333 51
+ 667 14390
= 14391 14377
= 14390 1
+ 51 14315
+ 14306 14394
spec 14379 14315 14386
+ 14315 51
+ 14306 14397
+ 14332 51
+ 667 14399
= 14400 14377
= 14399 1
+ 51 14307
+ 14306 14403
spec 14379 14307 14386
+ 14307 51
+ 14306 14406
+ 668 51
+ 667 14408
= 14409 14377
+ 668 1
+ 1 668
= 14411 14412
spec 15 14307 1513
spec 14413 51 14414
refl 14407
law 14416
subst 14410 14406 14403 14415 14417
+ 14332 1
+ 667 14411
= 14419 14420
+ 12893 5
+ 14422 1
= 14423 14380
all 14424
spec 23 14306 1513
spec 14425 14307 14426
spec 14421 51 14427
subst 14402 14407 14404 14418 14428
subst 14402 14404 14394 14405 14429
refl 14398
law 14431
subst 14401 14397 14394 14430 14432
+ 14333 1
+ 667 14419
= 14434 14435
spec 14425 14315 14426
spec 14436 51 14437
subst 14393 14398 14395 14433 14438
subst 14393 14395 14374 14396 14439
refl 14389
law 14441
subst 14392 14388 14374 14440 14442
+ 14334 1
+ 667 14434
= 14444 14445
spec 14425 14316 14426
spec 14446 51 14447
subst 14373 14389 14375 14443 14448
subst 14373 14375 14365 14387 14449
refl 14369
law 14451
subst 14372 14368 14365 14450 14452
+ 14335 1
+ 5 14444
= 14454 14455
spec 22 14317 10843
spec 14456 51 14457
subst 14364 14369 14366 14453 14458
subst 14364 14366 14356 14367 14459
refl 14360
law 14461
subst 14363 14359 14356 14460 14462
+ 14336 1
+ 5 14454
= 14464 14465
spec 22 14318 10843
spec 14466 51 14467
subst 14355 14360 14357 14463 14468
subst 14355 14357 14347 14358 14469
refl 14351
law 14471
subst 14354 14350 14347 14470 14472
+ 14337 1
+ 5 14464
= 14474 14475
spec 22 14319 10843
spec 14476 51 14477
subst 14346 14351 14348 14473 14478
subst 14346 14348 14321 14349 14479
refl 14342
law 14481
subst 14345 14341 14321 14480 14482
+ 14338 1
+ 51 14474
= 14484 14485
spec 12943 14320 12944
spec 14486 51 14487
subst 14340 14342 14322 14483 14488
s 14321
= 1 14339
+ 14321 0
s 14492
+ 14338 0
s 14494
= 14495 193
add0 14321
law 14497
refl 14493
law 14499
subst 14496 14492 14321 14498 14500
addS 14321 0
law 14502
subst 14340 14493 14490 14501 14503
refl 14331
law 14505
subst 14491 14331 14490 14504 14506
= 14328 193
= 14327 1
+ 1 14306
+ 1 14510
+ 51 14511
* 233 14512
+ 5 667
+ 5 14514
+ 51 14515
* 11061 14516
= 14517 1
+ 1 14316
+ 14512 14519
+ 5 14333
+ 14516 14521
= 14522 1
+ 14511 14519
+ 51 14524
+ 14515 14521
+ 51 14526
= 14527 233
= 14526 1
+ 14510 14519
+ 1 14530
+ 14514 14521
+ 5 14532
= 14533 8
= 14532 1
+ 14306 14519
+ 1 14536
+ 667 14521
+ 5 14538
= 14539 8
+ 667 8
+ 5 14377
= 14541 14542
spec 14384 1 14385
spec 14543 14316 14544
refl 14537
law 14546
subst 14540 14536 14318 14545 14547
+ 14514 1
= 14549 14542
spec 22 14306 10843
spec 14550 14519 14551
subst 14535 14537 14319 14548 14552
refl 14531
law 14554
subst 14534 14530 14319 14553 14555
+ 14515 1
+ 5 14549
= 14557 14558
spec 22 14510 10843
spec 14559 14519 14560
subst 14529 14531 14320 14556 14561
refl 14525
law 14563
subst 14528 14524 14320 14562 14564
+ 14516 1
+ 51 14557
= 14566 14567
spec 12943 14511 12944
spec 14568 14519 14569
subst 14523 14525 14321 14565 14570
* 51 14512
* 1 14512
+ 14572 14573
* 51 14516
* 5 14516
+ 14575 14576
= 14577 1
+ 14512 14573
+ 14516 14576
= 14580 14566
= 14576 1
* 1 14511
+ 52 14583
* 5 14515
+ 10895 14585
= 14586 1
+ 1 14583
+ 5 14585
= 14589 8
= 14585 1
* 1 14510
+ 14306 14592
* 5 14514
+ 667 14594
= 14595 14377
* 5 8
+ 667 59
= 14597 14598
spec 73 1 10949
spec 14599 14306 14600
refl 14593
law 14602
subst 14596 14592 14315 14601 14603
spec 14599 14510 14600
subst 14591 14593 14316 14604 14605
refl 14588
law 14607
subst 14590 14583 14316 14606 14608
+ 1 14585
= 14586 14610
refl 14584
law 14612
subst 14611 52 1 10957 14613
subst 14587 14588 14519 14609 14614
spec 10964 14511 10965
subst 14582 14584 14519 14615 14616
refl 14579
law 14618
subst 14581 14573 14519 14617 14619
+ 1 14576
= 14577 14621
= 14575 1
* 51 14511
+ 13068 14624
* 51 14515
+ 13068 14626
= 14627 1
+ 51 14624
+ 51 14626
= 14630 233
= 14626 1
* 51 14510
+ 55 14633
* 51 14514
+ 234 14635
= 14636 1
+ 1 14633
+ 5 14635
= 14639 8
= 14635 1
* 51 14306
+ 55 14642
* 51 667
+ 234 14644
= 14645 1
+ 1 14642
+ 5 14644
= 14648 8
spec 56 14306 1513
refl 14647
law 14651
subst 14649 14642 14306 14650 14652
+ 1 14644
= 14645 14654
refl 14643
law 14656
subst 14655 55 1 11462 14657
subst 14646 14647 14510 14653 14658
spec 12361 1 12362
spec 12360 14306 14660
subst 14641 14643 14510 14659 14661
refl 14638
law 14663
subst 14640 14633 14510 14662 14664
+ 1 14635
= 14636 14666
refl 14634
law 14668
subst 14667 55 1 11462 14669
subst 14637 14638 14511 14665 14670
spec 12360 14510 14660
subst 14632 14634 14511 14671 14672
refl 14629
law 14674
subst 14631 14624 14511 14673 14675
+ 1 14626
= 14627 14677
refl 14625
law 14679
subst 14678 13068 51 13083 14680
subst 14628 14629 14512 14676 14681
spec 13090 14511 13091
subst 14623 14625 14512 14682 14683
refl 14574
law 14685
subst 14622 14572 14512 14684 14686
subst 14578 14579 14520 14620 14687
spec 11065 1 11066
spec 11064 14512 14689
subst 14518 14574 14520 14688 14690
subst 14518 14520 14321 14571 14691
* 233 14323
* 11061 14326
= 14694 11062
= 14326 1
* 233 233
* 11061 11061
= 14698 1
+ 233 14510
spec 12942 14510 13536
* 1 233
+ 13088 14702
* 51 11061
* 5 11061
+ 14704 14705
= 14706 1
+ 233 14702
+ 11061 14705
= 14709 12941
= 14705 1
+ 52 14306
+ 10895 667
+ 1 667
= 14713 14714
refl 14712
law 14716
subst 14715 52 1 10957 14717
spec 10964 1 10965
subst 14711 14712 14510 14718 14719
refl 14708
law 14721
subst 14710 14702 14510 14720 14722
+ 1 14705
= 14706 14724
= 14704 1
+ 13068 234
= 14727 1
+ 51 55
+ 51 234
= 14730 233
refl 14729
law 14732
subst 14731 55 1 11462 14733
+ 1 234
= 14727 14735
refl 13089
law 14737
subst 14736 13068 51 13083 14738
subst 14728 14729 233 14734 14739
spec 13090 1 13091
subst 14726 13089 233 14740 14741
refl 14703
law 14743
subst 14725 13088 233 14742 14744
subst 14707 14708 14700 14723 14745
spec 11064 233 14689
subst 14699 14703 14700 14746 14747
subst 14699 14700 14512 14701 14748
* 233 193
* 11061 6
= 14751 11062
refl 14750
law 14753
subst 14752 193 233 13559 14754
* 1 6
= 14326 14756
refl 14323
law 14758
subst 14757 193 233 13559 14759
subst 14696 14750 14697 14755 14760
subst 14696 14697 14512 14749 14761
refl 14693
law 14763
subst 14695 14323 14512 14762 14764
* 1 14326
= 14327 14766
refl 14324
law 14768
subst 14767 193 233 13559 14769
subst 14509 14693 14513 14765 14770
subst 14509 14513 14321 14692 14771
refl 14325
law 14773
subst 14508 14324 14321 14772 14774
subst 14330 14490 14331 14507 14775
subst 14330 14331 14322 14489 14776
subst 14329 14325 14322 14777 14774
+ 51 233
+ 51 14510
* 14779 14780
+ 51 11061
+ 51 14514
* 14782 14783
= 14784 1
+ 1 14519
+ 51 14786
+ 14780 14787
+ 5 14521
+ 51 14789
+ 14783 14790
= 14791 1
+ 14510 14787
+ 51 14793
+ 14514 14790
+ 51 14795
= 14796 233
= 14795 1
+ 14306 14787
+ 1 14799
+ 667 14790
+ 5 14801
= 14802 8
= 14801 1
+ 14306 14786
+ 51 14805
+ 667 14789
+ 51 14807
= 14808 233
= 14807 1
spec 14543 14519 14544
subst 14810 14537 14319 14548 14811
refl 14806
law 14813
subst 14809 14805 14319 14812 14814
spec 14379 14786 14386
subst 14804 14806 14347 14815 14816
refl 14800
law 14818
subst 14803 14799 14347 14817 14819
spec 14550 14787 14551
subst 14798 14800 14348 14820 14821
subst 14798 14348 14321 14349 14822
refl 14794
law 14824
subst 14797 14793 14321 14823 14825
+ 14783 1
+ 51 14549
= 14827 14828
spec 12943 14510 12944
spec 14829 14787 14830
subst 14792 14794 14322 14826 14831
* 51 14780
* 233 14780
+ 14833 14834
* 51 14783
* 11061 14783
+ 14836 14837
= 14838 1
+ 14780 14834
+ 14783 14837
= 14841 14827
= 14837 1
+ 1 14315
+ 14780 14844
+ 5 14332
+ 14783 14846
= 14847 1
+ 14510 14844
+ 51 14849
+ 14514 14846
+ 51 14851
= 14852 233
= 14851 1
+ 14306 14844
+ 1 14855
+ 667 14846
+ 5 14857
= 14858 8
spec 14543 14315 14544
refl 14856
law 14861
subst 14859 14855 14519 14860 14862
spec 14550 14844 14551
subst 14854 14856 14786 14863 14864
refl 14850
law 14866
subst 14853 14849 14786 14865 14867
spec 14829 14844 14830
subst 14848 14850 14787 14868 14869
* 1 14780
+ 14833 14871
* 5 14783
+ 14836 14873
= 14874 1
+ 14780 14871
+ 14783 14873
= 14877 14827
= 14873 1
+ 52 14592
+ 10895 14594
= 14881 1
+ 1 14592
+ 5 14594
= 14884 8
refl 14883
law 14886
subst 14885 14592 14315 14601 14887
+ 1 14594
= 14881 14889
refl 14880
law 14891
subst 14890 52 1 10957 14892
subst 14882 14883 14844 14888 14893
spec 10964 14510 10965
subst 14879 14880 14844 14894 14895
refl 14876
law 14897
subst 14878 14871 14844 14896 14898
+ 1 14873
= 14874 14900
= 14836 1
+ 13068 14633
+ 13068 14635
= 14904 1
+ 51 14633
+ 51 14635
= 14907 233
refl 14906
law 14909
subst 14908 14633 14510 14662 14910
= 14904 14666
refl 14903
law 14913
subst 14912 13068 51 13083 14914
subst 14905 14906 14780 14911 14915
spec 13090 14510 13091
subst 14902 14903 14780 14916 14917
refl 14872
law 14919
subst 14901 14833 14780 14918 14920
subst 14875 14876 14845 14899 14921
spec 11064 14780 14689
subst 14843 14872 14845 14922 14923
subst 14843 14845 14787 14870 14924
refl 14840
law 14926
subst 14842 14834 14787 14925 14927
+ 1 14837
= 14838 14929
refl 14835
law 14931
subst 14930 14833 14780 14918 14932
subst 14839 14840 14788 14928 14933
* 14782 1
+ 55 11062
= 14935 14936
spec 11065 233 11066
spec 14937 14780 14938
subst 14785 14835 14788 14934 14939
subst 14785 14788 14322 14832 14940
* 193 1
s 14942
* 14779 14943
* 14782 14312
= 14945 14935
= 14312 1
+ 14510 51
+ 14514 51
= 14949 1
+ 51 14306
+ 1 14951
spec 12393 14306 12395
+ 14306 51
+ 1 14954
+ 667 51
+ 5 14956
= 14957 8
= 14377 14714
spec 15 14306 1513
spec 14959 51 14960
refl 14955
law 14962
subst 14958 14954 14951 14961 14963
spec 14550 51 14551
subst 14950 14955 14952 14964 14965
subst 14950 14952 14780 14953 14966
s 14510
= 1 14949
+ 14510 0
s 14970
+ 14514 0
s 14972
= 14973 193
add0 14510
law 14975
refl 14971
law 14977
subst 14974 14970 14510 14976 14978
addS 14510 0
law 14980
subst 14950 14971 14968 14979 14981
refl 14948
law 14983
subst 14969 14948 14968 14982 14984
= 14312 193
= 14311 1
* 233 1
* 11061 5
= 14989 1
+ 55 14306
+ 234 667
= 14992 14714
refl 14991
law 14994
subst 14993 55 1 11462 14995
spec 11064 1 14689
subst 14990 14991 14510 14996 14997
= 14311 64
refl 14942
law 15000
subst 14999 193 233 13559 15001
subst 14987 14988 14510 14998 15002
refl 14943
law 15004
subst 14986 14942 14510 15003 15005
subst 14947 14968 14948 14985 15006
subst 14947 14948 14780 14967 15007
refl 14944
law 15009
subst 14946 14943 14780 15008 15010
* 1 14312
= 14313 15012
s 193
= 8122 1
+ 233 51
+ 11061 51
= 15017 1
+ 51 13540
+ 51 13508
= 15020 233
refl 15019
law 15022
subst 15021 13540 233 13542 15023
spec 12942 51 13536
subst 15018 15019 14779 15024 15025
s 233
= 1 15017
+ 233 0
s 15029
+ 11061 0
s 15031
= 15032 193
add0 233
law 15034
refl 15030
law 15036
subst 15033 15029 233 15035 15037
addS 233 0
law 15039
subst 15018 15030 15027 15038 15040
refl 15016
law 15042
subst 15028 15016 15027 15041 15043
= 8122 193
refl 15014
law 15046
subst 15045 193 233 13559 15047
subst 15015 15027 15016 15044 15048
subst 15015 15016 14779 15026 15049
* 15014 14943
refl 15051
law 15052
subst 15013 15014 14779 15050 15053
subst 14314 14944 14781 15011 15054
subst 14314 14781 14322 14941 15055
subst 14314 14322 14325 14778 15056
subst 14309 193 5 14310 15057
mp 14302 14303 15058
intro 15059
mp 14299 1513 15060
intro 15061
gen 15062
mp 196 14292 15063
intro 15064
dne 15065
intro 15066
gen 15067
mp 675 14290 15068
intro 15069
spec 198 1 1513
= 0 1
imp 15072 89
imp 588 15073
spec 189 0 1513
spec 15074 1 15075
mp 588 15076 1513
subst 2968 1 0 1513 2976
mp 15072 15077 15078
intro 15079
mp 192 15071 15080
intro 15081
gen 15082
mp 666 15070 15083
intro 15084
imp 448 89
all 15086
+ 778 5
= 15088 17
imp 15089 89
all 15090
imp 15091 89
imp 15092 89
imp 277 15093
imp 15094 89
imp 15095 89
all 15096
imp 15097 89
* 193 5
spec 652 15099 1513
spec 15098 17 15100
imp 287 89
all 15102
imp 15103 89
spec 15102 1 1513
= 15088 278
imp 15106 89
all 15107
imp 15108 89
imp 15109 89
imp 277 15110
imp 15111 89
imp 15112 287
* 704 1
+ 15114 5
= 15115 255
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
imp 4527 15120
imp 15121 89
imp 15122 4536
all 15123
= 441 262
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
imp 430 15129
imp 15130 89
imp 15131 4546
all 15132
all 15133
spec 657 112 1513
spec 15134 17 15135
spec 15124 5 15136
spec 15113 1 15137
mp 448 15138 1513
mp 439 15105 15139
intro 15140
mp 15104 1513 15141
intro 15142
gen 15143
mp 15087 15101 15144
intro 15145
dne 15146
gen 15147
gen 15148
gen 15149
mp 664 15085 15150
intro 15151
mp 430 1513 1513
intro 15153
intro 15154
mp 447 1513 15155
intro 15156
dne 15157
mp 430 1513 15158
mp 445 1513 1513
intro 15160
intro 15161
mp 447 1513 15162
intro 15163
dne 15164
spec 460 1 1513
= 278 1
+ 10308 17
= 15168 42
= 778 279
spec 66 426 1513
spec 15170 1 15171
refl 441
law 15173
subst 15169 440 431 15172 15174
= 1 15168
subst 15176 441 127 1513 15174
subst 15167 441 432 15175 15177
mp 433 15166 15178
intro 15179
mp 462 1513 15180
intro 15181
gen 15182
mp 444 15165 15183
intro 15184
dne 15185
mp 436 15159 15186
intro 15187
intro 15188
gen 15189
gen 15190
gen 15191
gen 15192
mp 658 15152 15193
intro 15194
= 411 168
imp 15196 89
all 15197
imp 15198 89
imp 15199 89
imp 410 15200
imp 15201 89
imp 15202 89
all 15203
imp 15204 89
imp 651 15205
all 15206
= 7 168
imp 15208 89
all 15209
imp 15210 89
+ 14293 5
= 15212 0
imp 15213 89
all 15214
imp 15215 89
imp 15216 89
imp 15211 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
ind 651
+ 58 0
= 15224 0
imp 15225 89
all 15226
imp 15227 89
imp 15228 89
imp 579 15229
imp 15230 89
spec 15220 0 1513
mp 579 1513 13473
* 193 0
+ 15234 0
= 15235 0
spec 15226 0 1513
* 6 0
+ 15238 0
= 15239 1
mul0 193
law 15241
add0 15234
law 15243
subst 15240 15234 0 15242 15244
mp 15236 15237 15245
intro 15246
mp 15228 15233 15247
intro 15248
mp 15231 15232 15249
intro 15250
mp 15222 15223 15251
+ 382 5
= 15253 249
imp 15254 89
all 15255
imp 15256 89
imp 15257 89
imp 12562 15258
imp 15259 89
imp 15260 89
all 15261
imp 15262 89
mp 645 1513 1513
intro 15264
intro 15265
mp 647 1513 15266
intro 15267
dne 15268
+ 13686 5
= 15270 372
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
imp 12653 15275
imp 15276 89
imp 15277 89
all 15278
imp 15279 89
= 6 249
imp 15281 89
s 168
+ 15283 1
= 15284 372
imp 15285 89
all 15286
imp 15287 89
+ 382 168
= 15289 249
imp 15290 89
all 15291
imp 15292 89
imp 15293 89
imp 15288 15294
imp 15295 89
spec 15278 6 1513
imp 13507 89
= 7419 5
imp 15299 89
all 15300
imp 15301 89
imp 15298 15302
imp 9575 15303
spec 210 6 1513
spec 15304 249 15305
mp 9529 15306 1513
mp 15282 15307 1513
mp 15288 1513 15308
+ 398 6
= 15310 168
spec 15291 1 1513
+ 379 168
= 15313 1
s 411
+ 379 17
s 15316
= 15317 193
refl 15315
law 15319
subst 15318 411 17 1513 15320
addS 398 5
law 15322
subst 15314 15315 168 15321 15323
mp 15311 15312 15324
intro 15325
mp 15293 15309 15326
intro 15327
mp 15296 15297 15328
intro 15329
mp 15280 1513 15330
intro 15331
+ 382 0
= 15333 249
imp 15334 89
all 15335
imp 15336 89
imp 15337 89
imp 10431 15338
imp 15339 89
spec 15278 0 1513
spec 579 112 1513
mp 10431 1513 15342
* 249 193
+ 15344 0
= 15345 168
spec 15335 193 1513
* 372 6
+ 15348 0
= 15349 1
+ 398 249
+ 379 372
= 15352 1
+ 64 1
+ 64 168
= 15354 15355
= 1 372
= 1 168
refl 6
law 15359
subst 15358 6 249 1513 15360
refl 249
law 15362
subst 15357 249 6 15361 15363
+ 58 6
refl 15365
law 15366
subst 15356 6 249 15364 15367
subst 15353 15310 168 15324 15368
mulS 249 1
law 15370
add0 15344
law 15372
subst 15350 15344 15351 15371 15373
subst 15350 15351 168 15369 15374
mp 15346 15347 15375
intro 15376
mp 15337 15343 15377
intro 15378
mp 15340 15341 15379
intro 15380
mp 15280 1513 15381
intro 15382
mp 15282 15332 15383
intro 15384
dne 15385
mp 15280 1513 15386
intro 15387
gen 15388
mp 644 15269 15389
intro 15390
dne 15391
intro 15392
mp 410 1513 1513
intro 15394
intro 15395
mp 647 1513 15396
intro 15397
dne 15398
mp 410 15393 15399
mp 15263 1513 15400
intro 15401
gen 15402
mp 650 1513 15403
intro 15404
dne 15405
intro 15406
gen 15407
mp 15207 15252 15408
gen 15409
mp 653 15195 15410
intro 15411
= 8 249
imp 15413 89
all 15414
imp 15415 89
imp 15416 627
imp 588 15417
all 15418
imp 15419 631
imp 15420 89
imp 15421 89
imp 588 15422
imp 15423 89
imp 15424 89
all 15425
imp 15426 89
imp 639 15427
all 15428
= 8 0
imp 15430 89
all 15431
imp 15432 89
imp 15433 627
imp 588 15434
all 15435
imp 15436 200
imp 15437 89
imp 15438 89
imp 588 15439
imp 15440 89
imp 15441 89
all 15442
imp 15443 89
ind 639
= 59 168
imp 15446 89
all 15447
imp 15448 89
imp 15433 15449
imp 588 15450
all 15451
imp 102 89
imp 15452 15453
imp 15454 89
imp 15455 89
imp 579 15456
imp 15457 89
spec 15442 193 1513
= 233 0
imp 15460 89
all 15461
imp 15462 89
spec 181 0 1513
imp 108 588
imp 584 15465
all 15466
spec 125 51 1513
spec 15467 1 15468
spec 15466 0 15469
mp 588 15470 1513
mp 15433 15471 1513
mp 15463 15464 15472
intro 15473
dne 15474
intro 15475
intro 15476
gen 15477
mp 15452 1513 15478
mp 102 15479 10198
intro 15480
mp 15455 15233 15481
intro 15482
mp 15458 15459 15483
intro 15484
mp 15444 15445 15485
= 8 372
imp 15487 89
all 15488
imp 15489 89
imp 15490 627
imp 588 15491
all 15492
imp 867 89
imp 15493 15494
imp 15495 89
imp 15496 89
imp 588 15497
imp 15498 89
imp 15499 89
all 15500
imp 15501 89
* 5 168
= 233 15503
imp 15504 89
all 15505
imp 15506 89
* 17 249
= 59 15508
imp 15509 89
all 15510
imp 15511 89
imp 15416 15512
imp 588 15513
all 15514
= 113 15503
imp 15516 89
all 15517
imp 15518 89
imp 15519 89
imp 15515 15520
imp 15521 89
imp 15522 89
imp 15507 15523
imp 15524 89
spec 15500 14756 1513
= 233 168
imp 15527 89
all 15528
imp 15529 89
spec 595 1 1513
spec 594 6 15531
mp 588 15532 1513
spec 579 5 1513
mp 15530 15533 15534
mp 15507 1513 15535
imp 15358 89
= 70 112
imp 15538 89
all 15539
imp 15540 89
= 70 148
imp 15542 89
all 15543
imp 15544 89
imp 15541 15545
spec 608 1 1513
spec 607 5 15547
spec 15546 168 15548
imp 691 739
imp 588 15550
spec 15551 1 1513
mp 588 15552 1513
spec 610 17 12775
spec 209 168 12773
mp 15416 15555 1513
mp 15537 15556 1513
mp 410 15554 15557
mp 623 15553 15558
mp 627 15549 15559
mp 15512 1513 15560
intro 15561
= 64 15503
spec 15510 5 1513
= 12896 15508
subst 2968 1 168 1513 2976
* 1 249
= 398 15567
spec 66 168 1513
spec 15568 5 15569
subst 15565 168 1 15566 15570
mp 15563 15564 15571
intro 15572
mp 15512 1513 15573
intro 15574
mp 15537 15562 15575
intro 15576
dne 15577
intro 15578
intro 15579
gen 15580
mp 15515 1513 15581
= 8 15503
imp 15583 89
all 15584
imp 15585 89
spec 9322 1 9323
spec 10373 14756 15587
mp 121 15588 1513
spec 618 1 1513
spec 617 6 15590
mp 15530 15591 15534
mp 15586 15589 15592
mp 15519 15582 15593
intro 15594
mp 15522 15536 15595
intro 15596
mp 15525 15526 15597
intro 15598
intro 15599
mp 121 1513 1513
intro 15601
intro 15602
mp 632 1513 15603
intro 15604
dne 15605
mp 121 15600 15606
intro 15607
mp 630 1513 1513
intro 15609
intro 15610
mp 632 1513 15611
intro 15612
dne 15613
mp 630 15608 15614
intro 15615
mp 633 1513 1513
intro 15617
intro 15618
mp 635 1513 15619
intro 15620
dne 15621
mp 633 15616 15622
intro 15623
mp 635 1513 9486
intro 15625
dne 15626
mp 588 15624 15627
intro 15628
mp 636 15629 1513
mp 15502 1513 15630
intro 15631
gen 15632
mp 638 1513 15633
intro 15634
dne 15635
intro 15636
gen 15637
mp 15429 15486 15638
gen 15639
mp 641 15412 15640
intro 15641
+ 10898 1
= 15643 69
imp 15644 89
all 15645
imp 15646 89
= 25 10898
imp 15648 89
all 15649
imp 15650 89
= 113 11746
imp 15652 89
all 15653
imp 15654 89
+ 11746 1
= 15656 5
imp 15657 89
all 15658
imp 15659 89
imp 15660 121
imp 15655 15661
spec 10374 10895 10375
spec 15662 59 15663
= 5 10895
imp 1405 121
spec 110 5 1513
spec 15666 10895 15667
= 1 10898
refl 10895
law 15670
subst 15669 10895 5 10921 15671
mp 15665 15668 15672
mp 15651 15664 15673
= 15656 148
imp 15675 89
all 15676
imp 15677 89
imp 588 15678
imp 12584 15679
= 147 11757
imp 15681 89
all 15682
imp 15683 89
imp 108 15684
imp 10423 15685
all 15686
= 9042 112
imp 15688 89
all 15689
imp 15690 89
+ 1483 1
= 15692 148
imp 15693 89
all 15694
imp 15695 89
imp 108 15696
imp 15691 15697
all 15698
all 15699
spec 157 5 1513
spec 15700 5 15701
spec 15687 51 15702
spec 15680 1 15703
mp 9521 15704 9523
mp 588 15705 1513
mp 15647 15674 15706
intro 15707
gen 15708
gen 15709
mp 619 15642 15710
intro 15711
+ 13510 1
= 15713 13508
imp 15714 89
all 15715
imp 15716 89
= 11624 18
imp 15718 89
all 15719
imp 15720 89
imp 15721 10371
all 15722
spec 166 5 1513
spec 15723 1 15724
spec 164 51 15725
= 169 13508
imp 15727 89
all 15728
imp 15729 89
= 15713 168
imp 15731 89
all 15732
imp 15733 89
+ 11909 1
= 15735 249
imp 15736 89
all 15737
imp 15738 89
= 15735 5
imp 15740 89
all 15741
imp 15742 89
imp 9575 15743
imp 15739 15744
+ 11073 1
= 15746 17
imp 15747 89
all 15748
imp 15749 89
= 15746 5
imp 15751 89
all 15752
imp 15753 89
imp 108 15754
imp 15750 15755
all 15756
spec 125 13508 1513
spec 15757 6 15758
spec 15745 13540 15759
= 13508 6
imp 13512 15743
spec 110 13508 1513
spec 15762 6 15763
subst 15358 6 11061 13529 15360
subst 13512 11061 6 15765 13509
mp 15761 15764 15766
mp 15734 15760 15767
= 7 13508
imp 15769 89
all 15770
imp 15771 89
= 250 168
imp 15773 89
all 15774
imp 15775 89
imp 186 9575
imp 15776 15777
spec 9584 193 9585
spec 15778 13540 15779
mp 173 15780 1513
= 193 13540
imp 13539 186
spec 110 193 1513
spec 15783 13540 15784
subst 13543 13540 233 13542 13557
subst 13539 233 13540 15786 13559
mp 15782 15785 15787
mp 15772 15781 15788
mp 15730 15768 15789
mp 15717 15726 15790
intro 15791
gen 15792
gen 15793
mp 612 15712 15794
intro 15795
= 11403 676
imp 15797 89
all 15798
imp 15799 89
* 112 64
= 15801 69
spec 15798 64 1513
* 127 11556
= 15804 1
* 597 5
* 11757 17
= 15807 12896
refl 15806
law 15809
subst 15808 597 17 1513 15810
= 1 15807
spec 12265 1 12266
spec 11792 5 15813
subst 15812 15806 15801 15814 15810
subst 15805 15806 69 15811 15815
mp 15802 15803 15816
intro 15817
mp 15800 1513 15818
intro 15819
gen 15820
mp 600 1513 15821
intro 15822
dne 15823
intro 15824
gen 15825
gen 15826
gen 15827
mp 609 15796 15828
intro 15829
+ 13068 1
= 15831 69
imp 15832 89
all 15833
imp 15834 89
= 233 13068
imp 15836 89
all 15837
imp 15838 89
= 15831 5
imp 15840 89
all 15841
imp 15842 89
imp 15843 588
imp 15839 15844
spec 15467 13068 15468
spec 15845 59 15846
= 51 13068
= 51 1
imp 15849 588
spec 110 51 1513
spec 15850 13068 15851
= 1 13068
refl 13068
law 15854
subst 15853 13068 51 13083 15855
mp 15848 15852 15856
mp 15839 15847 15857
= 15831 148
imp 15859 89
all 15860
imp 15861 89
imp 588 15862
imp 801 15863
= 10442 11757
imp 15865 89
all 15866
imp 15867 89
imp 108 15868
imp 687 15869
all 15870
spec 10457 5 10458
spec 15871 51 15872
spec 15864 1 15873
mp 584 15874 1513
mp 588 15875 1513
mp 15835 15858 15876
intro 15877
intro 15878
gen 15879
gen 15880
mp 596 15830 15881
intro 15882
imp 97 579
spec 175 0 1513
spec 15884 1 15885
mp 97 15886 12544
gen 15887
mp 580 15883 15888
intro 15889
= 5 0
imp 15891 89
imp 3265 15892
imp 15893 89
imp 3356 89
= 112 0
imp 15896 89
imp 3392 15897
imp 15898 89
= 278 51
= 127 0
imp 15901 89
imp 15900 15902
imp 15903 89
= 1367 7212
imp 15905 89
all 15906
imp 15907 89
+ 7217 262
= 278 15909
imp 15910 89
all 15911
imp 15912 89
imp 15913 89
imp 15908 15914
imp 15915 89
= 255 1
imp 7359 15917
imp 15916 15918
= 169 4919
imp 15920 89
all 15921
imp 15922 89
+ 4924 17
= 255 15924
imp 15925 89
all 15926
imp 15927 89
imp 15928 89
imp 15923 15929
imp 15930 89
= 7 4919
imp 15932 89
all 15933
imp 15934 89
+ 4924 5
= 255 15936
imp 15937 89
all 15938
imp 15939 89
imp 15940 89
imp 15935 15941
imp 15942 89
imp 15943 104
imp 15931 15944
all 15945
spec 5672 0 5686
spec 15946 278 15947
spec 15919 51 15948
mp 530 15949 1513
mp 232 15950 1513
mp 15900 1513 15951
= 518 7396
imp 15953 89
all 15954
imp 15955 89
+ 7401 255
= 112 15957
imp 15958 89
all 15959
imp 15960 89
imp 15961 89
imp 15956 15962
imp 15963 89
imp 7409 15167
imp 15964 15965
= 169 219
imp 15967 89
all 15968
imp 15969 89
+ 224 17
= 127 15971
imp 15972 89
all 15973
imp 15974 89
imp 15975 89
imp 15970 15976
imp 15977 89
= 7 219
imp 15979 89
all 15980
imp 15981 89
+ 224 5
= 127 15983
imp 15984 89
all 15985
imp 15986 89
imp 15987 89
imp 15982 15988
imp 15989 89
imp 15990 104
imp 15978 15991
all 15992
= 255 458
imp 15994 89
all 15995
imp 15996 89
imp 15997 89
imp 457 15998
imp 15999 89
imp 7254 104
imp 16000 16001
all 16002
all 16003
all 16004
spec 471 5 1513
spec 16005 1 16006
spec 469 0 16007
spec 15993 127 16008
spec 15966 0 16009
mp 543 16010 1513
mp 248 16011 1513
mp 15901 15952 16012
intro 16013
intro 16014
mp 543 1513 1513
intro 16016
intro 16017
mp 545 1513 16018
intro 16019
dne 16020
mp 543 16015 16021
intro 16022
mp 530 1513 1513
intro 16024
intro 16025
mp 545 1513 16026
intro 16027
dne 16028
mp 530 16023 16029
intro 16030
mp 546 1513 1513
intro 16032
intro 16033
mp 548 1513 16034
intro 16035
dne 16036
mp 546 16031 16037
intro 16038
mp 516 1513 1513
intro 16040
intro 16041
mp 548 1513 16042
intro 16043
dne 16044
mp 516 16039 16045
intro 16046
mp 549 1513 1513
intro 16048
intro 16049
mp 551 1513 16050
intro 16051
dne 16052
mp 549 16047 16053
intro 16054
mp 551 1513 5761
intro 16056
dne 16057
mp 248 16055 16058
intro 16059
mp 552 1513 1513
intro 16061
intro 16062
mp 554 1513 16063
intro 16064
dne 16065
mp 552 16060 16066
intro 16067
mp 554 1513 5777
intro 16069
dne 16070
mp 232 16068 16071
intro 16072
mp 555 16073 1513
mp 15904 1513 16074
intro 16075
gen 16076
mp 557 1513 16077
intro 16078
dne 16079
mp 15899 1513 16080
intro 16081
gen 16082
mp 560 1513 16083
intro 16084
dne 16085
mp 15895 1513 16086
intro 16087
gen 16088
mp 563 1513 16089
intro 16090
dne 16091
mp 15894 1513 16092
intro 16093
gen 16094
mp 566 1513 16095
intro 16096
dne 16097
intro 16098
gen 16099
gen 16100
gen 16101
gen 16102
mp 575 15890 16103
intro 16104
+ 778 17
= 16106 278
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
imp 457 16111
imp 16112 89
+ 10484 112
= 16114 255
imp 16115 89
all 16116
imp 16117 89
imp 16118 89
imp 10289 16119
imp 16120 89
+ 10484 5
= 16122 255
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 7945 16127
imp 16128 89
imp 16129 1405
imp 16121 16130
+ 10496 17
= 16132 262
imp 16133 89
all 16134
imp 16135 89
imp 16136 89
imp 9681 16137
imp 16138 89
= 7 9677
imp 16140 89
all 16141
imp 16142 89
+ 10496 5
= 16144 262
imp 16145 89
all 16146
imp 16147 89
imp 16148 89
imp 16143 16149
imp 16150 89
imp 16151 104
imp 16139 16152
all 16153
= 399 290
imp 16155 89
all 16156
imp 16157 89
imp 16158 89
imp 397 16159
imp 16160 89
= 411 290
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
imp 410 16166
imp 16167 89
imp 16168 104
imp 16161 16169
all 16170
all 16171
spec 423 127 1513
spec 16172 425 16173
spec 16154 5 16174
spec 16131 1 16175
imp 7954 16129
+ 10518 5
= 16178 262
imp 16179 89
all 16180
imp 16181 89
imp 16182 89
imp 825 16183
imp 16184 89
imp 834 16185
all 16186
= 290 432
imp 16188 89
all 16189
imp 16190 89
imp 16191 89
imp 430 16192
imp 16193 89
= 441 290
imp 16195 89
all 16196
imp 16197 89
imp 16198 89
imp 430 16199
imp 16200 89
imp 16194 16201
all 16202
all 16203
spec 452 127 1513
spec 16204 112 16205
spec 16187 17 16206
spec 16177 5 16207
mp 465 16208 1513
mp 16113 16176 16209
spec 16177 1 16207
mp 287 16211 1513
mp 15112 16210 16212
intro 16213
intro 16214
gen 16215
gen 16216
gen 16217
gen 16218
gen 16219
mp 472 16105 16220
intro 16221
mp 438 1513 15155
intro 16223
dne 16224
mp 430 1513 16225
spec 16108 1 1513
= 15168 1
subst 16228 432 127 10228 15175
mp 442 16227 16229
intro 16230
mp 16110 1513 16231
intro 16232
gen 16233
mp 435 10221 16234
intro 16235
dne 16236
mp 445 16226 16237
intro 16238
intro 16239
gen 16240
gen 16241
gen 16242
gen 16243
mp 453 16222 16244
intro 16245
imp 384 89
all 16247
= 112 17
= 380 15316
= 10847 9329
= 127 112
imp 16251 16252
= 11074 13
imp 16254 3980
all 16255
spec 46 112 1513
spec 16256 17 16257
spec 16253 379 16258
+ 14161 127
= 16260 1
+ 13686 112
+ 14161 112
= 16262 16263
imp 623 1405
imp 121 16265
spec 214 5 1513
spec 16266 1 16267
= 250 374
imp 16269 89
all 16270
imp 16271 89
= 373 517
imp 16273 89
all 16274
imp 16275 89
+ 9005 112
= 16277 255
+ 13686 127
= 16279 255
imp 16280 204
imp 16278 16281
imp 16276 16282
= 531 1034
imp 16284 89
all 16285
imp 16286 89
+ 9138 127
= 16288 262
* 517 1
+ 16290 278
= 16291 262
imp 16292 204
imp 16289 16293
imp 16287 16294
all 16295
= 518 1353
imp 16297 89
all 16298
imp 16299 89
+ 1050 278
= 16301 290
* 1034 1
+ 16303 17
= 16304 290
imp 16305 204
imp 16302 16306
imp 16300 16307
all 16308
all 16309
= 373 1273
imp 16311 89
all 16312
imp 16313 89
+ 6096 112
= 16315 288
* 1353 1
+ 16317 17
= 16318 288
imp 16319 204
imp 16316 16320
imp 16314 16321
all 16322
all 16323
all 16324
= 380 475
= 383 475
imp 16327 204
imp 16326 16328
imp 378 16329
all 16330
all 16331
all 16332
all 16333
spec 392 278 1513
spec 16334 127 16335
spec 16325 17 16336
spec 16310 112 16337
spec 16296 1 16338
spec 16283 5 16339
mp 16272 16340 1513
mp 384 16341 1513
mp 381 16342 1513
mp 108 16268 16343
= 531 517
imp 16345 89
all 16346
imp 16347 89
= 16260 255
= 16262 255
imp 16350 623
imp 16349 16351
imp 16348 16352
= 518 1034
imp 16354 89
all 16355
imp 16356 89
+ 9138 278
= 16358 262
+ 16290 127
= 16360 262
imp 16361 204
imp 16359 16362
imp 16357 16363
all 16364
= 1367 1353
imp 16366 89
all 16367
imp 16368 89
+ 1050 255
= 16370 290
imp 16371 16306
imp 16369 16372
all 16373
all 16374
spec 16325 112 16336
spec 16375 17 16376
spec 16365 5 16377
spec 16353 1 16378
mp 378 16379 1513
mp 381 16380 1513
mp 384 16381 1513
mp 204 16344 16382
subst 2322 5 1 16383 2964
subst 2968 1 5 16384 2976
refl 15316
law 16386
subst 16264 5 1 16385 16387
= 1 16277
refl 383
law 16390
subst 16389 383 278 1513 16391
subst 15917 383 15316 16388 16392
subst 16261 278 15316 16393 1513
mp 16250 16259 16394
mp 16249 1513 16395
intro 16396
gen 16397
mp 16248 1513 16398
intro 16399
dne 16400
mp 37 1513 16401
intro 16402
gen 16403
mp 402 1513 16404
intro 16405
dne 16406
intro 16407
mp 415 1513 1513
intro 16409
intro 16410
mp 417 1513 16411
intro 16412
dne 16413
mp 415 16408 16414
intro 16415
mp 417 1513 15396
intro 16417
dne 16418
mp 410 16416 16419
intro 16420
mp 418 16421 1513
intro 16422
mp 403 1513 1513
intro 16424
intro 16425
mp 405 1513 16426
intro 16427
dne 16428
mp 403 16423 16429
intro 16430
mp 397 1513 1513
intro 16432
intro 16433
mp 405 1513 16434
intro 16435
dne 16436
mp 397 16431 16437
intro 16438
mp 406 16439 1513
intro 16440
intro 16441
gen 16442
gen 16443
gen 16444
gen 16445
mp 424 16246 16446
intro 16447
s 16260
+ 16449 1
= 16450 16260
imp 16451 89
all 16452
imp 16453 89
spec 181 380 1513
+ 16277 1
= 16456 16260
imp 16457 89
all 16458
imp 16459 89
= 16450 16277
imp 16461 89
all 16462
imp 16463 89
* 517 112
+ 16465 278
s 16466
+ 16467 1
* 517 17
+ 16469 127
= 16468 16470
imp 16471 89
all 16472
imp 16473 89
+ 16470 1
= 16475 5
imp 16476 89
all 16477
imp 16478 89
= 16468 5
imp 16480 89
all 16481
imp 16482 89
imp 16479 16483
imp 16474 16484
* 1034 127
+ 16486 255
s 16487
+ 16488 1
= 16489 17
imp 16490 89
all 16491
imp 16492 89
= 16489 5
imp 16494 89
all 16495
imp 16496 89
imp 108 16497
imp 16493 16498
all 16499
s 380
spec 125 16501 1513
spec 16500 383 16502
spec 16485 380 16503
+ 14161 374
+ 16505 1
= 16506 16277
imp 16507 89
all 16508
imp 16509 89
= 16450 16505
imp 16511 89
all 16512
imp 16513 89
+ 16465 517
= 16468 16515
imp 16516 89
all 16517
imp 16518 89
+ 16515 1
= 16520 5
imp 16521 89
all 16522
imp 16523 89
imp 16524 16483
imp 16519 16525
spec 16500 15352 16502
spec 16526 383 16527
+ 14161 372
+ 16529 1
= 16530 16505
imp 16531 89
all 16532
imp 16533 89
= 16450 16529
imp 16535 89
all 16536
imp 16537 89
+ 16465 374
= 16468 16539
imp 16540 89
all 16541
imp 16542 89
+ 16539 1
= 16544 5
imp 16545 89
all 16546
imp 16547 89
imp 16548 16483
imp 16543 16549
+ 379 249
spec 16500 16551 16502
spec 16550 15352 16552
= 16501 16551
= 16449 1
imp 16555 16483
spec 110 16501 1513
spec 16556 16551 16557
= 1 16529
addS 379 112
law 16560
refl 16551
law 16562
subst 16559 16551 16501 16561 16563
mp 16554 16558 16564
mp 16538 16553 16565
+ 14161 1
= 16567 14161
imp 16568 89
all 16569
imp 16570 89
+ 16465 1
= 16572 16465
imp 16573 89
all 16574
imp 16575 89
+ 16465 5
= 16544 16577
imp 16578 89
all 16579
imp 16580 89
imp 5279 16581
imp 16576 16582
+ 16486 1
= 16584 16486
imp 16585 89
all 16586
imp 16587 89
+ 16486 17
+ 16589 1
+ 16486 5
= 16590 16591
imp 16592 89
all 16593
imp 16594 89
imp 108 16595
imp 16588 16596
all 16597
* 1353 278
+ 16599 1
= 16600 112
imp 16601 89
all 16602
imp 16603 89
+ 16599 17
+ 16605 1
= 16606 135
imp 16607 89
all 16608
imp 16609 89
imp 108 16610
imp 16604 16611
all 16612
all 16613
spec 144 379 1513
spec 16614 379 16615
spec 16598 249 16616
spec 16583 372 16617
spec 92 379 1513
mp 16571 16618 16619
mp 378 16620 1513
mp 16534 16566 16621
mp 16514 16528 16622
+ 9005 1
= 16624 16277
imp 16625 89
all 16626
imp 16627 89
= 16506 9005
imp 16629 89
all 16630
imp 16631 89
= 16520 16469
imp 16633 89
all 16634
imp 16635 89
+ 16469 1
= 16637 5
imp 16638 89
all 16639
imp 16640 89
imp 16641 16524
imp 16636 16642
+ 16486 1034
+ 16644 1
= 16645 17
imp 16646 89
all 16647
imp 16648 89
= 16645 5
imp 16650 89
all 16651
imp 16652 89
imp 108 16653
imp 16649 16654
all 16655
spec 125 15352 1513
spec 16656 382 16657
spec 16643 383 16658
* 374 168
+ 16660 1
= 16661 9005
imp 16662 89
all 16663
imp 16664 89
= 16506 16660
imp 16666 89
all 16667
imp 16668 89
* 517 249
= 16520 16670
imp 16671 89
all 16672
imp 16673 89
+ 16670 1
= 16675 5
imp 16676 89
all 16677
imp 16678 89
imp 16679 16524
imp 16674 16680
spec 16656 15348 16657
spec 16681 382 16682
= 15352 15348
= 16505 1
imp 16685 16524
spec 110 15352 1513
spec 16686 15348 16687
= 1 16660
mulS 372 5
law 16690
refl 15348
law 16692
subst 16689 15348 15352 16691 16693
mp 16684 16688 16694
mp 16669 16683 16695
= 531 374
imp 16697 89
all 16698
imp 16699 89
= 518 517
imp 16701 89
all 16702
imp 16703 89
= 16675 9138
imp 16705 89
all 16706
imp 16707 89
imp 9575 16708
imp 16704 16709
= 1367 1034
imp 16711 89
all 16712
imp 16713 89
* 1034 17
+ 16715 1
= 16716 1050
imp 16717 89
all 16718
imp 16719 89
imp 108 16720
imp 16714 16721
all 16722
= 1354 112
imp 16724 89
all 16725
imp 16726 89
* 1353 17
+ 16728 1
= 16729 148
imp 16730 89
all 16731
imp 16732 89
imp 108 16733
imp 16727 16734
all 16735
all 16736
spec 157 372 1513
spec 16737 372 16738
spec 16723 6 16739
spec 16710 1 16740
spec 92 372 1513
mp 16700 16741 16742
mp 186 16743 1513
mp 16665 16696 16744
mp 16632 16659 16745
= 383 383
spec 16626 17 1513
mp 16747 16748 16391
intro 16749
mp 16628 16746 16750
mp 16510 16623 16751
mp 16464 16504 16752
= 383 380
= 16277 1
imp 16755 16479
spec 110 383 1513
spec 16756 380 16757
= 1 16260
refl 380
law 16760
subst 16759 380 278 1513 16761
subst 16755 278 380 16762 1513
mp 16754 16758 16763
mp 16460 16753 16764
mp 16454 16455 16765
intro 16766
imp 204 89
spec 370 1 1513
spec 369 5 16769
mp 16768 16770 1513
mp 186 16767 16771
intro 16772
dne 16773
intro 16774
intro 16775
intro 16776
gen 16777
gen 16778
gen 16779
gen 16780
gen 16781
gen 16782
mp 393 16448 16783
intro 16784
imp 2968 89
spec 209 5 12773
imp 631 623
spec 206 5 1513
spec 16788 1 16789
mp 200 16790 1513
mp 204 16787 16791
spec 15666 1 15667
subst 2968 1 5 1513 2976
mp 104 16793 16794
mp 108 1513 16795
intro 16796
mp 16786 16792 16797
intro 16798
gen 16799
gen 16800
mp 371 16785 16801
intro 16802
= 51 225
imp 16804 89
all 16805
imp 16806 89
imp 16807 89
imp 223 16808
imp 16809 89
= 51 264
imp 16811 89
all 16812
imp 16813 89
imp 16814 89
imp 261 16815
imp 16816 89
* 17 290
* 262 5
+ 16818 16819
s 16820
+ 16821 1
= 16822 297
imp 16823 89
all 16824
imp 16825 89
+ 302 16820
= 51 16827
imp 16828 89
all 16829
imp 16830 89
imp 16831 89
imp 16826 16832
imp 16833 89
+ 17 1633
s 16835
+ 16836 1
= 16837 316
imp 16838 89
all 16839
imp 16840 89
+ 321 16835
= 278 16842
imp 16843 89
all 16844
imp 16845 89
imp 16846 89
imp 16841 16847
imp 16848 89
imp 16849 89
imp 16834 16850
imp 16851 89
imp 287 16852
imp 16817 16853
imp 254 16854
all 16855
all 16856
all 16857
imp 16810 339
imp 16859 89
imp 16860 89
imp 16858 16861
imp 16862 89
imp 16863 89
imp 248 16864
imp 16865 89
imp 16866 89
imp 16810 16867
imp 16868 89
imp 16869 89
all 16870
imp 16871 89
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
all 16876
imp 16877 89
spec 360 51 1513
s 13068
= 217 16880
imp 16881 89
all 16882
imp 16883 89
* 1 16880
+ 16885 51
= 51 16886
imp 16887 89
all 16888
imp 16889 89
imp 16890 89
imp 16884 16891
imp 16892 89
* 249 51
s 16894
= 169 16895
imp 16896 89
all 16897
imp 16898 89
* 1 16895
+ 16900 17
= 51 16901
imp 16902 89
all 16903
imp 16904 89
imp 16905 89
imp 16899 16906
imp 16907 89
+ 10811 11378
s 16909
+ 16910 1
* 295 51
s 16912
= 16911 16913
imp 16914 89
all 16915
imp 16916 89
* 1 16913
+ 16918 16909
= 51 16919
imp 16920 89
all 16921
imp 16922 89
imp 16923 89
imp 16917 16924
imp 16925 89
+ 17 4460
s 16927
+ 16928 1
= 16929 316
imp 16930 89
all 16931
imp 16932 89
+ 321 16927
= 278 16934
imp 16935 89
all 16936
imp 16937 89
imp 16938 89
imp 16933 16939
imp 16940 89
imp 16941 89
imp 16926 16942
imp 16943 89
imp 287 16944
imp 16908 16945
imp 254 16946
all 16947
all 16948
all 16949
imp 16893 339
imp 16951 89
imp 16952 89
imp 16950 16953
imp 16954 89
imp 16955 89
imp 248 16956
imp 16957 89
imp 16958 89
imp 16893 16959
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
all 16965
imp 16966 89
spec 16876 51 1513
= 0 241
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
imp 239 16973
imp 16974 89
= 0 280
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
imp 277 16980
imp 16981 89
+ 1486 11405
s 16983
+ 16984 1
= 16985 16913
imp 16986 89
all 16987
imp 16988 89
+ 16918 16983
= 51 16990
imp 16991 89
all 16992
imp 16993 89
imp 16994 89
imp 16989 16995
imp 16996 89
+ 17 1328
s 16998
+ 16999 1
= 17000 316
imp 17001 89
all 17002
imp 17003 89
+ 321 16998
= 0 17005
imp 17006 89
all 17007
imp 17008 89
imp 17009 89
imp 17004 17010
imp 17011 89
imp 17012 89
imp 16997 17013
imp 17014 89
imp 16982 17015
imp 16908 17016
imp 254 17017
all 17018
all 17019
all 17020
imp 16975 89
imp 16893 17022
imp 17023 89
imp 17024 89
imp 17021 17025
imp 17026 89
imp 17027 89
imp 16975 17028
imp 17029 89
imp 17030 89
imp 16893 17031
imp 17032 89
imp 17033 89
all 17034
imp 17035 89
spec 16965 0 1513
= 233 16880
imp 17038 89
all 17039
imp 17040 89
+ 16885 0
= 0 17042
imp 17043 89
all 17044
imp 17045 89
imp 17046 89
imp 17041 17047
imp 17048 89
= 7 16895
imp 17050 89
all 17051
imp 17052 89
+ 16900 5
= 0 17054
imp 17055 89
all 17056
imp 17057 89
imp 17058 89
imp 17053 17059
imp 17060 89
+ 12303 11757
s 17062
+ 17063 1
= 17064 16913
imp 17065 89
all 17066
imp 17067 89
+ 16918 17062
= 51 17069
imp 17070 89
all 17071
imp 17072 89
imp 17073 89
imp 17068 17074
imp 17075 89
+ 17 10728
s 17077
+ 17078 1
= 17079 16913
imp 17080 89
all 17081
imp 17082 89
+ 16918 17077
= 0 17084
imp 17085 89
all 17086
imp 17087 89
imp 17088 89
imp 17083 17089
imp 17090 89
imp 17091 89
imp 17076 17092
imp 17093 89
imp 17061 17094
imp 16908 17095
imp 254 17096
all 17097
all 17098
all 17099
imp 17049 89
imp 16893 17101
imp 17102 89
imp 17103 89
imp 17100 17104
imp 17105 89
imp 17106 89
imp 17049 17107
imp 17108 89
imp 17109 89
imp 16893 17110
imp 17111 89
spec 17034 51 1513
+ 216 0
= 17114 16880
spec 16882 0 1513
= 17114 1
+ 51 51
= 1 16880
= 16880 1
= 1 17118
= 17118 1
+ 51 0
s 17123
= 17124 193
add0 51
law 17126
refl 17124
law 17128
subst 17125 17123 51 17127 17129
addS 51 0
law 17131
subst 17122 17124 216 17130 17132
refl 17118
law 17134
subst 17121 17118 216 17133 17135
= 16880 193
refl 16880
law 17138
subst 17137 13068 51 13083 17139
subst 17120 216 17118 17136 17140
subst 17119 16880 17118 17141 17139
+ 17118 0
add0 17118
law 17144
= 17114 13545
refl 17114
law 17147
subst 17146 216 17118 17136 17148
subst 17117 17143 17118 17145 17149
subst 17117 17118 16880 17142 17150
mp 17115 17116 17151
intro 17152
mp 16884 1513 17153
* 0 16880
+ 17155 51
= 51 17156
spec 16888 0 1513
= 1 17156
= 17156 1
+ 0 51
spec 3 51 1513
= 17156 13540
= 17155 1
* 0 17118
spec 49 17118 1513
= 17155 48
refl 17155
law 17168
subst 17167 16880 17118 17141 17169
subst 17164 17165 0 17166 17170
refl 17156
law 17172
subst 17163 17155 0 17171 17173
subst 17160 17161 51 17162 17174
subst 17159 17156 51 17175 17173
mp 17157 17158 17176
intro 17177
mp 16890 17154 17178
intro 17179
mp 16893 1513 17180
= 17118 16880
spec 17039 51 1513
mp 17182 17183 17142
intro 17184
mp 17041 1513 17185
+ 17155 0
= 0 17187
spec 17044 0 1513
= 1 17187
= 17187 1
+ 0 0
add0 0
law 17193
= 17187 13545
refl 17187
law 17196
subst 17195 17155 0 17171 17197
subst 17191 17192 0 17194 17198
subst 17190 17187 0 17199 17197
mp 17188 17189 17200
intro 17201
mp 17046 17186 17202
intro 17203
mp 17049 1513 17204
= 250 112
imp 17206 89
all 17207
imp 17208 89
spec 181 17 1513
= 2 112
imp 17211 89
all 17212
imp 17213 89
= 373 0
imp 17215 89
all 17216
imp 17217 89
imp 97 5269
imp 17218 17219
spec 5282 0 5283
spec 17220 17 17221
mp 254 17222 1513
spec 97 17 1513
mp 17214 17223 17224
mp 17209 17210 17225
intro 17226
dne 17227
intro 17228
intro 17229
intro 17230
gen 17231
gen 17232
gen 17233
mp 17100 1513 17234
mp 17049 17181 17204
intro 17236
mp 17103 17235 17237
intro 17238
mp 17106 17205 17239
intro 17240
mp 17109 17181 17241
intro 17242
mp 17112 17113 17243
intro 17244
mp 17036 17037 17245
intro 17246
mp 16967 16968 17247
intro 17248
mp 16878 16879 17249
intro 17250
gen 17251
gen 17252
mp 364 16803 17253
intro 17254
spec 9584 1 9585
spec 12538 5 17256
spec 9931 1 9932
mp 108 17258 1513
mp 187 17259 1513
mp 186 17257 17260
mp 204 17261 1513
mp 9570 9571 17262
intro 17263
dne 17264
intro 17265
intro 17266
gen 17267
gen 17268
mp 215 17255 17269
intro 17270
mp 192 15071 1513
= 373 112
imp 17273 89
all 17274
imp 17275 89
spec 17274 1 1513
+ 372 5
= 17278 1
= 1 133
refl 135
law 17281
subst 17280 135 17 1513 17282
subst 4257 17 135 17283 4265
= 17278 128
+ 51 9329
+ 112 193
+ 127 6
= 1 17288
= 17288 1
+ 112 233
+ 127 11061
= 17292 1
+ 51 113
+ 51 9125
= 17295 233
spec 11298 1 11299
refl 17294
law 17298
subst 17296 113 9329 17297 17299
+ 127 233
+ 51 128
= 17301 17302
spec 11310 51 11311
spec 17303 1 17304
subst 17293 17294 17286 17300 17305
= 17288 128
refl 17287
law 17308
subst 17307 193 233 13559 17309
subst 17290 17291 17286 17306 17310
subst 17289 17287 17286 17311 17309
+ 11701 1
+ 11044 5
= 17314 1
+ 11044 1
= 17316 17302
spec 12943 112 12944
spec 17317 1 17318
subst 17315 17294 17286 17300 17319
= 17278 13
refl 250
law 17322
subst 17321 249 11701 11927 17323
subst 17279 17313 17286 17320 17324
subst 17279 17286 17287 17312 17325
subst 17285 193 5 14310 17326
subst 17279 135 17 17284 17327
mp 12533 17277 17328
intro 17329
mp 17276 1513 17330
intro 17331
gen 17332
mp 196 17272 17333
intro 17334
dne 17335
mp 12536 1513 17336
intro 17337
= 112 113
= 1 11913
refl 13515
law 17341
subst 17340 13515 17 13929 17342
subst 17339 0 1 15078 17343
subst 2984 25 5 1513 17344
mp 37 1513 17345
intro 17346
dne 17347
mp 12536 1513 17348
intro 17349
mp 192 17338 17350
intro 17351
dne 17352
mp 12536 1513 17353
intro 17354
gen 17355
mp 107 1513 17356
intro 17357
dne 17358
intro 17359
intro 17360
gen 17361
gen 17362
mp 211 17271 17363
intro 17364
imp 186 89
= 8 168
imp 17367 89
all 17368
imp 17369 89
imp 17366 17370
all 17371
imp 206 17372
all 17373
imp 97 89
imp 17375 15433
all 17376
ind 206
mp 97 1513 12544
intro 17379
dne 17380
intro 17381
gen 17382
mp 17377 17378 17383
= 25 249
imp 17385 89
all 17386
imp 17387 89
spec 175 1 1513
spec 174 17 17389
imp 15494 691
spec 17391 1 1513
imp 867 8108
spec 175 17 1513
spec 17393 1 17394
mp 121 17395 1513
subst 5269 193 5 14310 17396
mp 12536 1513 17397
intro 17398
mp 631 17392 17399
mp 623 17390 17400
subst 15490 193 5 14310 17401
mp 17388 1513 17402
intro 17403
gen 17404
mp 196 17272 17405
intro 17406
dne 17407
mp 17370 1513 17408
intro 17409
spec 97 6 1513
subst 15416 0 1 15078 17411
mp 17370 1513 17412
intro 17413
mp 192 17410 17414
intro 17415
dne 17416
intro 17417
gen 17418
intro 17419
gen 17420
mp 17374 17384 17421
mp 207 17365 17422
intro 17423
= 193 0
imp 17425 89
= 6 193
imp 17427 89
all 17428
imp 17429 89
imp 17426 17430
imp 198 17431
all 17432
= 0 0
imp 17434 89
= 0 193
imp 17436 89
all 17437
imp 17438 89
imp 17435 17439
ind 198
refl 0
law 17442
mp 17434 1513 17443
intro 17444
dne 17445
intro 17446
mp 17440 17441 17447
= 193 193
spec 17428 1 1513
refl 193
law 17451
mp 17449 17450 17452
intro 17453
intro 17454
intro 17455
gen 17456
mp 17433 17448 17457
mp 199 17424 17458
intro 17459
mp 186 17257 1513
spec 110 1 1513
spec 109 5 17462
subst 2322 5 1 1513 2964
mp 2968 17463 17464
mp 204 17461 17465
mp 9570 9571 17466
intro 17467
intro 17468
gen 17469
gen 17470
mp 190 17460 17471
intro 17472
nz 1
law 17474
+ 5 193
= 17476 13513
+ 1 6
= 17478 13545
= 6 0
imp 17479 17480
+ 1 168
= 17482 13
= 168 5
imp 17483 17484
all 17485
spec 46 193 1513
spec 17486 0 17487
spec 17481 5 17488
+ 17 6
= 17490 1
= 1 13515
refl 13513
law 17493
subst 17492 13513 5 13519 17494
subst 13491 5 13513 17495 1513
+ 17 11061
= 17497 1
+ 17 233
= 17499 13501
spec 11152 51 11153
spec 17500 1 17501
subst 17498 12392 13488 13499 17502
= 17490 25
refl 17476
law 17505
subst 17504 193 233 13559 17506
subst 17491 12391 13488 17503 17507
subst 17491 13488 7 13534 17508
subst 17491 7 13513 17496 17509
mp 17477 17489 17510
mp 17425 17475 17511
mp 89 1513 17512
intro 17513
gen 17514
mp 179 1513 17515
intro 17516
dne 17517
intro 17518
gen 17519
mp 182 17473 17520
intro 17521
spec 15774 1 1513
+ 249 5
= 17524 193
= 1 135
refl 25
law 17527
subst 17526 25 5 1513 17528
subst 2322 5 25 17529 2964
= 17524 1
+ 51 42
s 25
s 135
= 1 17534
= 17534 1
+ 42 51
+ 5 112
+ 17538 51
= 17539 1
+ 1 13492
spec 12393 17 12395
+ 1 13510
+ 5 11909
= 17544 8
refl 17543
law 17546
subst 17545 13510 13492 13924 17547
+ 17538 1
= 17549 11150
spec 22 17 10843
spec 17550 51 17551
subst 17540 17543 17541 17548 17552
subst 17540 17541 17532 17542 17553
s 42
= 1 17539
+ 42 0
s 17557
+ 17538 0
s 17559
= 17560 193
add0 42
law 17562
refl 17558
law 17564
subst 17561 17557 42 17563 17565
addS 42 0
law 17567
subst 17540 17558 17555 17566 17568
refl 17537
law 17570
subst 17556 17537 17555 17569 17571
= 17534 193
spec 9330 1 9331
refl 17533
law 17575
subst 17573 25 42 17574 17576
subst 17536 17555 17537 17572 17577
subst 17536 17537 17532 17554 17578
subst 17535 17533 17532 17579 17576
+ 11701 5
= 17581 1
+ 51 135
= 17583 233
refl 13501
law 17585
subst 17584 25 42 17574 17586
= 17313 17294
spec 12943 17 12944
spec 17588 1 17589
subst 17582 13501 17532 17587 17590
= 17524 13
refl 169
law 17593
subst 17592 168 13492 13939 17594
subst 17531 13500 17532 17591 17595
subst 17531 17532 17533 17580 17596
subst 17525 25 5 17530 17597
mp 170 17523 17598
intro 17599
mp 15776 1513 17600
intro 17601
gen 17602
mp 107 1513 17603
intro 17604
dne 17605
intro 17606
gen 17607
gen 17608
mp 176 17522 17609
intro 17610
spec 130 1 1513
+ 113 5
= 17613 18
= 11624 113
= 9125 112
imp 17615 17616
= 8975 8
= 8974 5
imp 17618 17619
all 17620
spec 40 113 1513
spec 17621 17 17622
spec 17617 5 17623
+ 9125 17
= 17625 1
+ 1 17538
+ 133 5
= 1 17628
= 17628 1
+ 17 127
+ 17631 5
= 17632 1
+ 5 9329
spec 32 112 11168
+ 17 9125
= 17636 25
refl 11150
law 17638
subst 17637 113 9329 17297 17639
+ 17631 1
+ 17 128
= 17641 17642
spec 10800 112 10801
spec 17643 1 17644
subst 17633 11150 17634 17640 17645
subst 17633 17634 17627 17635 17646
= 17628 13
spec 11298 5 11299
refl 159
law 17650
subst 17648 135 17538 17649 17651
subst 17630 17549 17627 17647 17652
subst 17629 159 17627 17653 17651
+ 9329 5
+ 5 127
+ 17656 17
= 17657 1
+ 1 135
+ 5 133
= 17660 8
refl 17659
law 17662
subst 17661 135 17538 17649 17663
+ 17656 1
= 17665 11319
spec 22 112 10843
spec 17666 5 17667
subst 17658 17659 17627 17664 17668
= 17625 42
refl 17613
law 17671
subst 17670 113 9329 17297 17672
subst 17626 17655 17627 17669 17673
subst 17626 17627 159 17654 17674
subst 17626 159 18 1513 17675
mp 17614 17624 17676
mp 114 17612 17677
intro 17678
mp 132 1513 17679
intro 17680
gen 17681
mp 162 1513 17682
intro 17683
dne 17684
intro 17685
gen 17686
gen 17687
gen 17688
mp 167 17611 17689
intro 17690
* 278 112
+ 17692 1
= 17693 146
imp 17694 89
all 17695
imp 17696 89
* 255 127
+ 17698 1
= 17699 17692
imp 17700 89
all 17701
imp 17702 89
+ 11532 11403
+ 17692 17704
= 17705 146
spec 17701 17704 1513
+ 11557 64
+ 17698 17708
= 17709 12050
= 1 10685
refl 783
law 17712
subst 17711 783 127 1513 17713
subst 4280 127 783 17714 4282
* 10685 5
+ 11557 17716
+ 17698 17717
* 10685 1
= 17718 17719
= 1 9125
refl 113
law 17722
subst 17721 113 17 1513 17723
subst 4257 17 113 17724 4265
= 17718 1
+ 11532 11672
+ 10726 17727
+ 64 17728
* 783 113
* 10685 9125
= 1 17731
= 17731 1
+ 5 278
* 17734 9329
+ 17 255
* 17736 17656
= 17737 1
+ 64 11532
+ 10726 11672
+ 17739 17740
+ 11556 11557
* 127 255
+ 1328 17743
+ 17742 17744
= 17745 1
+ 11532 17740
+ 64 17747
+ 11557 17744
+ 11556 17749
= 17750 11575
+ 11557 10770
+ 1328 12928
= 17752 17753
spec 13983 10726 13984
spec 17754 11672 17755
refl 17748
law 17757
subst 17751 17747 17728 17756 17758
+ 17742 1
+ 11556 12928
= 17760 17761
spec 11692 11532 11693
spec 17762 17740 17763
subst 17746 17748 17729 17759 17764
* 5 9329
* 278 9329
+ 17766 17767
* 17 17656
* 255 17656
+ 17769 17770
= 17771 1
+ 17739 17767
+ 17742 17770
= 17774 17760
= 17770 1
+ 1329 17692
+ 11378 17698
= 17778 1
+ 10726 17692
+ 1328 17698
= 17781 10770
spec 11384 112 11385
refl 17780
law 17784
subst 17782 17692 11672 17783 17785
+ 1 17698
= 17778 17787
refl 17777
law 17789
subst 17788 1329 10726 11386 17790
subst 17779 17780 17740 17786 17791
* 255 8
+ 11378 4461
= 17793 17794
* 262 8
+ 16819 1634
= 17796 17797
all 17798
spec 74 278 1513
spec 17799 1 17800
spec 17795 112 17801
subst 17776 17777 17740 17792 17802
refl 17773
law 17804
subst 17775 17767 17740 17803 17805
+ 1 17770
= 17771 17807
= 17769 1
+ 59 11532
+ 69 11557
= 17811 13803
refl 17810
law 17813
subst 17812 59 64 12988 17814
spec 10912 1 10913
spec 72 112 17816
subst 17809 17810 17739 17815 17817
refl 17768
law 17819
subst 17808 17766 17739 17818 17820
subst 17772 17773 17741 17806 17821
* 17736 1
+ 70 4461
= 17823 17824
* 135 1
+ 597 59
= 17826 17827
all 17828
spec 80 5 1513
spec 17829 278 17830
spec 17825 9329 17831
subst 17738 17768 17741 17822 17832
subst 17738 17741 17729 17765 17833
* 17734 113
* 17736 9125
= 17836 17823
refl 17835
law 17838
subst 17837 113 9329 17297 17839
* 1 9125
= 17731 17841
spec 11006 5 11007
refl 17730
law 17844
subst 17842 783 17734 17843 17845
subst 17733 17835 17735 17840 17846
subst 17733 17735 17729 17834 17847
subst 17732 17730 17729 17848 17845
+ 10726 11532
+ 64 17850
+ 11672 17851
+ 1328 11557
+ 11556 17853
+ 17743 17854
= 17855 1
+ 11672 17850
+ 64 17857
+ 17743 17853
+ 11556 17859
= 17860 11575
= 17859 1
+ 11672 11532
+ 10726 17863
+ 17743 11557
+ 1328 17865
= 17866 10770
+ 17743 1
+ 1 17743
= 17868 17869
spec 15 11672 1513
spec 17870 11532 17871
refl 17864
law 17873
subst 17867 17863 17727 17872 17874
+ 17743 10770
+ 1328 17868
= 17876 17877
* 278 262
+ 17879 8
+ 17879 1
+ 5 17881
= 17880 17882
all 17883
spec 34 11672 1513
spec 17884 10726 17885
spec 17878 11532 17886
subst 17862 17864 17728 17875 17887
refl 17858
law 17889
subst 17861 17857 17728 17888 17890
+ 17743 11575
+ 11556 17868
= 17892 17893
spec 17884 64 17885
spec 17894 17850 17895
subst 17856 17858 17729 17891 17896
* 783 1
+ 11532 17898
+ 11672 17899
+ 17743 17717
= 17901 17868
= 17717 1
+ 64 10726
+ 11532 17904
+ 11556 1328
+ 11557 17906
= 17907 1
+ 11532 10726
+ 64 17909
+ 11557 1328
+ 11556 17911
= 17912 11575
spec 13804 10726 13805
refl 17910
law 17915
subst 17913 17909 17850 17914 17916
+ 11557 11575
= 17918 17761
spec 13983 64 13984
spec 17919 10726 17920
subst 17908 17910 17851 17917 17921
= 17717 12928
= 17716 1
* 17734 1
* 17736 5
= 17926 1
+ 59 1329
+ 69 11378
= 17929 1
+ 64 1329
+ 11556 11378
= 17932 11575
refl 17931
law 17934
subst 17933 1329 10726 11386 17935
= 17929 11390
refl 17928
law 17938
subst 17937 59 64 12988 17939
subst 17930 17931 17904 17936 17940
spec 17825 1 17831
subst 17927 17928 17904 17941 17942
= 17716 64
refl 17898
law 17945
subst 17944 783 17734 17843 17946
subst 17924 17925 17904 17943 17947
refl 17899
law 17949
subst 17923 17898 17904 17948 17950
subst 17903 17905 17851 17922 17951
refl 17900
law 17953
subst 17902 17899 17851 17952 17954
+ 1 17717
= 17718 17956
+ 17692 17899
refl 17958
law 17959
subst 17957 17692 11672 17783 17960
subst 17726 17900 17852 17955 17961
subst 17726 17852 17729 17897 17962
subst 17726 17729 17730 17849 17963
subst 17720 113 17 17725 17964
subst 17710 783 127 17715 17965
mp 17706 17707 17966
intro 17967
mp 17703 1513 17968
intro 17969
gen 17970
mp 116 1513 17971
intro 17972
dne 17973
mp 17697 1513 17974
intro 17975
gen 17976
mp 131 1513 17977
intro 17978
dne 17979
intro 17980
intro 17981
gen 17982
gen 17983
gen 17984
gen 17985
mp 158 17691 17986
intro 17987
+ 278 112
+ 17989 1
= 17990 133
imp 17991 89
all 17992
imp 17993 89
+ 255 127
+ 17995 1
= 17996 17989
imp 17997 89
all 17998
imp 17999 89
+ 17989 8
= 18001 133
spec 17998 8 1513
+ 17995 18
= 18004 9329
+ 10685 1
= 18004 18006
= 18004 1
+ 112 278
+ 5 18009
+ 1 18010
+ 783 113
+ 10685 9125
= 1 18013
= 18013 1
+ 17734 9329
+ 17736 17656
= 18017 1
+ 1 18009
+ 5 18019
spec 32 18009 11168
+ 278 9329
+ 5 18022
+ 255 17656
+ 17 18024
= 18025 25
= 18024 1
+ 1 17989
+ 5 17995
= 18029 8
spec 11006 112 11007
refl 18028
law 18032
subst 18030 17989 18009 18031 18033
+ 255 8
+ 5 9054
= 18035 18036
+ 262 8
+ 5 9069
= 18038 18039
all 18040
spec 34 278 1513
spec 18041 1 18042
spec 18037 112 18043
subst 18027 18028 18019 18034 18044
refl 18023
law 18046
subst 18026 18022 18019 18045 18047
+ 17736 1
+ 17 9054
= 18049 18050
spec 10800 278 10801
spec 18051 9329 18052
subst 18018 18023 18020 18048 18053
subst 18018 18020 18011 18021 18054
+ 17734 113
+ 17736 9125
= 18057 18049
refl 18056
law 18059
subst 18058 113 9329 17297 18060
+ 1 9125
= 18013 18062
refl 18012
law 18064
subst 18063 783 17734 17843 18065
subst 18015 18056 18016 18061 18066
subst 18015 18016 18011 18055 18067
subst 18014 18012 18011 18068 18065
+ 18009 13
+ 127 255
+ 18071 10853
= 18072 1
+ 1 17734
+ 112 18074
+ 5 17736
+ 127 18076
= 18077 1
+ 112 17734
+ 1 18079
+ 127 17736
+ 5 18081
= 18082 8
+ 127 25
= 18084 17642
spec 11310 5 11311
spec 18085 278 18086
refl 18080
law 18088
subst 18083 18079 18010 18087 18089
spec 11320 17734 11321
subst 18078 18080 18011 18090 18091
+ 278 13
+ 112 18093
+ 255 10853
+ 127 18095
= 18096 128
= 18095 1
+ 1 783
+ 5 10685
= 18100 8
refl 18099
law 18102
subst 18101 783 17734 17843 18103
spec 18037 5 18043
subst 18098 18099 18074 18104 18105
refl 18094
law 18107
subst 18097 18093 18074 18106 18108
+ 18071 1
+ 127 9054
= 18110 18111
+ 783 1
= 18113 11307
all 18114
spec 23 112 1513
spec 18115 278 18116
spec 18112 13 18117
subst 18073 18094 18075 18109 18118
subst 18073 18075 18011 18092 18119
+ 18009 8
+ 18071 18
= 18122 18110
refl 18121
law 18124
subst 18123 8 13 11110 18125
+ 1 18
= 18004 18127
refl 18001
law 18129
subst 18128 17989 18009 18031 18130
subst 18008 18121 18070 18126 18131
subst 18008 18070 18011 18120 18132
subst 18008 18011 18012 18069 18133
subst 18007 113 17 17725 18134
subst 18005 783 127 17715 18135
mp 18002 18003 18136
intro 18137
mp 18000 1513 18138
intro 18139
gen 18140
mp 116 1513 18141
intro 18142
dne 18143
mp 17994 1513 18144
intro 18145
gen 18146
mp 131 1513 18147
intro 18148
dne 18149
intro 18150
intro 18151
gen 18152
gen 18153
gen 18154
gen 18155
mp 145 17988 18156
intro 18157
= 11318 17
spec 15689 8 1513
+ 278 18
= 18161 1
= 18161 13
= 1 8974
subst 18164 9125 112 1513 9132
subst 2324 112 9125 18165 4253
+ 1 17656
+ 8974 5
= 1 18168
= 18168 1
+ 9326 5
= 18171 1
+ 5 10847
spec 32 127 11168
+ 17 783
= 18175 25
spec 11075 1 11076
refl 11319
law 18178
subst 18176 128 10847 18177 18179
+ 9326 1
+ 17 9042
= 18181 18182
spec 10800 127 10801
spec 18183 1 18184
subst 18172 11319 18173 18180 18185
subst 18172 18173 18167 18174 18186
= 18168 13
spec 11075 5 11076
refl 11624
law 18190
subst 18188 9125 17656 18189 18191
subst 18170 17665 18167 18187 18192
subst 18169 11624 18167 18193 18191
+ 127 13
+ 278 10853
= 18196 1
+ 5 8974
= 18198 8
refl 18062
law 18200
subst 18199 9125 17656 18189 18201
all 18037
spec 34 127 1513
spec 18203 1 18204
spec 11309 5 18205
subst 18197 18062 18167 18202 18206
= 18161 9042
refl 11318
law 18209
subst 18208 8 13 11110 18210
subst 18162 18195 18167 18207 18211
subst 18162 18167 11624 18194 18212
subst 18163 9125 112 18166 18213
subst 18162 113 17 17725 18214
mp 18159 18160 18215
intro 18216
mp 15691 1513 18217
intro 18218
gen 18219
mp 116 1513 18220
intro 18221
dne 18222
mp 10371 1513 18223
intro 18224
gen 18225
mp 116 1513 18226
intro 18227
dne 18228
intro 18229
intro 18230
gen 18231
gen 18232
gen 18233
mp 126 18158 18234
intro 18235
= 13513 1
spec 106 0 1513
= 13515 1
subst 18239 5 1 1513 13519
mp 18237 18238 18240
intro 18241
intro 18242
gen 18243
gen 18244
mp 111 18236 18245
intro 18246
= 13540 193
spec 100 51 1513
= 1 6
subst 18250 193 233 13559 17452
subst 13544 233 193 18251 13542
mp 18248 18249 18252
intro 18253
gen 18254
mp 103 18247 18255
intro 18256
spec 95 1 1513
spec 3 1 1513
mp 3 18258 18259
intro 18260
gen 18261
mp 98 18257 18262
intro 18263
= 13545 1
spec 90 0 1513
mp 18265 18266 13549
intro 18267
gen 18268
mp 93 18264 18269
intro 18270
* 69 193
* 5 193
* 17 18273
= 18272 18274
imp 84 18275
all 18276
* 59 0
* 1 0
* 5 18279
= 18278 18280
ind 84
* 69 0
= 18283 1
* 5 0
* 17 0
= 18286 70
= 1 18285
mul0 1
law 18289
refl 18279
law 18291
subst 18288 18279 0 18290 18292
refl 18285
law 18294
subst 18287 0 18279 18293 18295
= 1 18286
mul0 5
law 18298
subst 18297 18285 0 18299 18295
subst 15072 18285 18280 18296 18300
mul0 59
law 18302
subst 18284 0 18280 18301 18303
mp 18281 18282 18304
* 676 6
= 18306 1
+ 82 69
* 676 5
+ 18309 676
= 18310 1
+ 83 69
+ 14232 676
= 18313 1
+ 59 5
* 17 18315
+ 69 17
* 112 18317
= 18318 597
* 17 6
= 1 18320
mulS 5 1
law 18322
refl 18273
law 18324
subst 18321 18273 18315 18323 18325
refl 18316
law 18327
subst 18319 18315 18273 18326 18328
= 1 18318
+ 69 1
* 112 18331
+ 14232 597
= 18332 18333
spec 11760 59 11761
spec 18334 5 18335
subst 18330 18316 18312 18336 18328
subst 18314 18316 18274 18329 18337
= 18310 13293
refl 18308
law 18340
subst 18339 82 83 1513 18341
subst 18311 18312 18274 18338 18342
mulS 69 1
law 18344
subst 18307 18308 18274 18343 18345
intro 18346
gen 18347
mp 18277 18305 18348
gen 18349
gen 18350
mp 87 18271 18351
intro 18352
+ 112 17
* 18354 5
= 18355 1
* 1 18
* 5 18354
= 18358 1
+ 12896 64
+ 11532 11556
= 18361 1
+ 70 64
+ 148 11556
+ 148 1
= 18364 18365
spec 66 1 1513
spec 65 5 18367
refl 18363
law 18369
subst 18366 64 59 18368 18370
+ 1 11556
= 18361 18372
spec 65 17 18367
refl 18360
law 18375
subst 18373 12896 70 18374 18376
subst 18362 18363 77 18371 18377
* 5 113
+ 11532 59
= 18379 18380
spec 73 17 10949
spec 18381 5 18382
subst 18359 18360 77 18378 18383
* 18354 1
* 1 18354
= 18385 18386
spec 66 18 1513
spec 18387 1 18388
subst 18356 18357 77 18384 18389
gen 18390
gen 18391
gen 18392
mp 81 18353 18393
intro 18394
* 17 17476
* 17 193
+ 69 18397
= 18396 18398
imp 72 18399
all 18400
* 5 13545
+ 59 18285
= 18402 18403
ind 72
* 17 13513
= 18406 1
= 69 1
+ 59 0
+ 69 0
= 18410 18331
refl 18409
law 18412
subst 18411 0 18285 18300 18413
= 1 18410
add0 59
law 18416
subst 18415 18409 59 18417 18413
subst 18408 18409 18403 18414 18418
= 18406 70
refl 18402
law 18421
subst 18420 13545 1 13549 18422
subst 18407 59 18403 18419 18423
mp 18404 18405 18424
* 112 17490
= 18426 1
* 17 9
s 18
* 112 18429
= 18430 1
+ 68 17
* 112 18
+ 18433 112
= 18434 1
+ 71 17
+ 676 148
+ 18437 112
= 18438 1
+ 70 17
+ 69 18440
+ 148 112
+ 676 18442
+ 676 1
= 18443 18444
* 112 6
= 1 18446
mulS 17 1
law 18448
refl 18397
law 18450
subst 18447 18397 18440 18449 18451
refl 18441
law 18453
subst 18445 18440 18397 18452 18454
+ 18437 1
+ 676 18365
= 18456 18457
+ 11527 5
+ 18459 1
+ 11527 8
= 18460 18461
all 18462
spec 23 69 1513
spec 18463 70 18464
spec 18458 17 18465
subst 18439 18441 18398 18455 18466
= 18434 9329
refl 18432
law 18469
subst 18468 68 71 1513 18470
subst 18435 18436 18398 18467 18471
mulS 17 8
law 18473
subst 18431 18432 18398 18472 18474
= 18426 597
addS 5 1
law 18477
refl 18396
law 18479
subst 18476 17476 9 18478 18480
subst 18427 18428 18398 18475 18481
intro 18482
gen 18483
mp 18401 18425 18484
gen 18485
gen 18486
mp 75 18395 18487
intro 18488
= 18273 15099
imp 65 18490
all 18491
= 18279 48
ind 65
= 18285 1
* 0 5
= 1 18496
spec 49 1 1513
refl 48
law 18499
subst 18497 48 0 18498 18500
subst 18495 0 48 18501 18290
mp 18493 18494 18502
= 18320 1
= 18317 1
+ 64 5
* 6 17
= 1 18507
spec 62 1 1513
spec 61 5 18509
refl 15099
law 18511
subst 18508 15099 18506 18510 18512
= 18317 42
refl 18315
law 18515
subst 18514 59 64 1513 18516
subst 18505 18506 15099 18513 18517
subst 18504 18315 15099 18518 18323
intro 18519
gen 18520
mp 18492 18503 18521
gen 18522
mp 67 18489 18523
intro 18524
* 6 193
+ 18273 193
= 18526 18527
imp 61 18528
all 18529
+ 18279 0
= 15234 18531
ind 61
= 15238 1
+ 18285 0
= 1 18535
add0 18279
law 18537
refl 18531
law 18539
subst 18536 18531 18279 18538 18540
subst 15072 18279 18531 18541 18293
subst 18534 0 18531 18542 15242
mp 18532 18533 18543
* 168 6
= 18545 1
+ 13768 168
= 18547 1
+ 60 6
+ 69 5
+ 18550 168
= 18551 1
+ 60 5
s 18553
+ 18550 17
s 18555
= 18556 1
+ 18315 1
s 18558
+ 18317 5
s 18560
= 18561 1
+ 18315 193
+ 18317 6
= 18564 17478
refl 18563
law 18566
subst 18565 18315 18273 18326 18567
= 1 18564
addS 18315 1
law 18570
subst 18569 18563 18559 18571 18567
subst 18562 18563 18527 18568 18572
= 18556 193
+ 18550 1
+ 18331 5
= 18575 18576
+ 766 1
+ 18444 5
= 18578 18579
all 18580
spec 29 59 1513
spec 18581 1 18582
spec 18577 5 18583
refl 18554
law 18585
subst 18574 18553 18558 18584 18586
subst 18557 18559 18527 18573 18587
addS 60 5
law 18589
subst 18552 18554 18527 18588 18590
= 18547 17482
subst 18592 58 60 1513 15367
subst 18548 18549 18527 18591 18593
mulS 6 1
law 18595
subst 18546 15365 18527 18594 18596
intro 18597
gen 18598
mp 18530 18544 18599
gen 18600
mp 63 18525 18601
intro 18602
* 51 193
= 18604 193
imp 56 18605
all 18606
* 51 0
= 18608 0
ind 56
mul0 51
law 18611
mp 18609 18610 18612
* 51 6
= 18614 1
+ 55 51
+ 234 51
= 18617 1
+ 55 0
s 18619
+ 234 0
s 18621
= 18622 1
s 55
= 235 193
refl 18624
law 18626
subst 18625 55 1 1513 18627
= 18622 193
add0 55
law 18630
refl 18620
law 18632
subst 18629 18619 55 18631 18633
subst 18623 18624 193 18628 18634
addS 55 0
law 18636
subst 18618 18620 193 18635 18637
mulS 51 1
law 18639
subst 18615 18616 193 18638 18640
intro 18641
gen 18642
mp 18607 18613 18643
mp 57 18603 18644
intro 18645
= 10895 1
+ 18279 1
+ 18285 5
= 18649 1
= 18649 13
refl 18648
law 18652
subst 18651 18279 0 18290 18653
subst 18650 2 1 18259 18654
mulS 1 0
law 18656
subst 18647 18648 1 18655 18657
gen 18658
mp 54 18646 18659
intro 18660
* 0 193
= 18662 0
imp 49 18663
all 18664
* 0 0
= 18666 0
ind 49
mul0 0
law 18669
mp 18667 18668 18670
* 0 6
= 18672 1
+ 48 0
+ 18496 0
= 18675 1
add0 48
law 18677
subst 18676 48 0 1513 18678
mulS 0 1
law 18680
subst 18673 18674 0 18679 18681
intro 18682
gen 18683
mp 18665 18671 18684
mp 50 18661 18685
intro 18686
= 113 25
imp 18688 16249
= 128 8
imp 18690 2627
all 18691
spec 40 17 1513
spec 18692 5 18693
spec 18689 1 18694
= 135 1
= 17538 1
spec 14 5 13541
subst 18697 13 8 18698 1513
subst 18696 42 8 18699 17574
mp 36 18695 18700
intro 18701
gen 18702
gen 18703
gen 18704
mp 47 18687 18705
intro 18706
+ 17 193
= 18708 17476
imp 18709 37
imp 38 18710
all 18711
= 13513 13545
imp 18713 104
ind 38
subst 18239 13545 1 13549 1513
subst 1405 13513 1 18716 17495
intro 18717
mp 18714 18715 18718
= 17533 9
inj 25 8
law 18721
+ 112 6
= 18723 1
subst 18724 17476 9 18478 1513
= 1 18723
addS 17 1
law 18727
refl 18708
law 18729
subst 18726 18708 17533 18728 18730
subst 17536 18708 9 18725 18731
mp 18720 18722 18732
mp 36 1513 18733
intro 18734
intro 18735
gen 18736
mp 18712 18719 18737
gen 18738
gen 18739
mp 41 18707 18740
intro 18741
+ 112 18
= 18743 1
+ 18354 5
= 18745 1
+ 10853 1
+ 17 112
+ 18748 1
= 18749 11602
spec 10800 17 10801
spec 18750 1 18751
= 18745 13
spec 9330 5 9331
refl 19
law 18755
subst 18753 18 10853 18754 18756
subst 18746 18747 31 18752 18757
= 1 18745
+ 18354 1
= 18760 11601
spec 11626 5 11627
spec 18761 1 18762
subst 18759 19 20 18763 18756
subst 18744 19 31 18758 18764
gen 18765
gen 18766
gen 18767
mp 35 18742 18768
intro 18769
+ 17 13
+ 135 17
= 1 18772
spec 11626 1 11627
spec 10799 5 18774
refl 26
law 18776
subst 18773 26 18771 18775 18777
= 18743 113
refl 20
law 18780
subst 18779 8 13 11110 18781
subst 18744 18771 26 18778 18782
subst 18746 20 26 18783 18763
gen 18784
gen 18785
gen 18786
mp 30 18770 18787
intro 18788
+ 18 193
+ 17 17476
= 18790 18791
imp 21 18792
all 18793
+ 8 0
+ 5 13545
= 18795 18796
ind 21
+ 18 0
= 18799 1
= 18 25
= 1 13513
refl 13545
law 18803
subst 18802 13545 1 13549 18804
refl 8
law 18806
subst 18801 1 13545 18805 18807
add0 8
law 18809
subst 18800 8 18796 18808 18810
mp 18797 18798 18811
+ 18354 6
= 18813 1
s 19
s 18745
= 18816 1
s 20
s 18743
= 18819 1
+ 17 9
+ 112 18429
= 18822 113
= 1 17490
subst 18824 17476 9 18478 17506
refl 18821
law 18826
subst 18823 9 17476 18825 18827
= 1 18822
addS 17 8
law 18830
subst 18829 18821 18818 18831 18827
subst 18820 18821 18791 18828 18832
= 18816 193
refl 18815
law 18835
subst 18834 19 20 1513 18836
subst 18817 18818 18791 18833 18837
addS 18 1
law 18839
subst 18814 18815 18791 18838 18840
intro 18841
gen 18842
mp 18794 18812 18843
gen 18844
gen 18845
mp 24 18789 18846
intro 18847
= 17476 13483
imp 14 18849
all 18850
= 13545 2
ind 14
+ 0 5
= 1 18854
refl 2
law 18856
subst 18855 2 1 18259 18857
subst 18237 1 2 18858 13549
mp 18852 18853 18859
= 18429 1
s 13
= 1 13486
spec 11 1 1513
spec 10 5 18864
subst 18863 13483 18862 18865 13561
= 18429 193
refl 9
law 18868
subst 18867 8 13 1513 18869
subst 18861 18862 13483 18866 18870
subst 17491 9 13483 18871 18478
intro 18872
gen 18873
mp 18851 18860 18874
gen 18875
mp 16 18848 18876
intro 18877
+ 6 193
s 17476
= 18879 18880
imp 10 18881
all 18882
+ 193 0
= 18884 13546
ind 10
+ 6 0
= 18887 1
subst 17427 1 13545 18805 17452
add0 193
law 18890
subst 18888 193 13546 18889 18891
mp 18885 18886 18892
+ 168 6
= 18894 1
s 7
s 13489
= 18897 1
s 9
s 18429
= 18900 193
refl 18899
law 18902
subst 18901 9 17476 18825 18903
= 18897 193
refl 18896
law 18906
subst 18905 7 9 1513 18907
subst 18898 18899 18880 18904 18908
addS 6 1
law 18910
subst 18895 18896 18880 18909 18911
intro 18912
gen 18913
mp 18883 18893 18914
gen 18915
mp 12 18878 18916
intro 18917
+ 0 193
= 18919 193
imp 3 18920
all 18921
= 17192 0
ind 3
mp 18923 18924 17194
+ 0 6
= 18926 1
s 2
s 18854
= 18929 193
refl 18928
law 18931
subst 18930 2 1 1513 18932
addS 0 1
law 18934
subst 18927 18928 193 18933 18935
intro 18936
gen 18937
mp 18922 18925 18938
mp 4 18918 18939"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = 0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n8)) → False)) → False) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ ((n7 * n0) + (n1 * n8))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + ((n7 * n0) + (n1 * n8)))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 + (n8 * n0))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + (n8 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = 0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ ((n9 * n0) + (n1 * n10))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + ((n9 * n0) + (n1 * n10)))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + (n10 * n0))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + (n10 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + n2)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n2 = (Nat.succ 0)) → ((n3 = 0) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ n2)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ ((n3 * n0) + (n1 * n4))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + ((n3 * n0) + (n1 * n4)))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n3 + (n4 * n0))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n8))) + (n3 + (n4 * n0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ ((n12 * n0) + (n1 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * n0) + (n1 * n13)))) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + (n13 * n0))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n11 : Nat, ((((Nat.succ n3) + n11) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n2) * n8))) + n3)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ ((n12 * n0) + (n1 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * n0) + (n1 * n13)))) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + (n13 * n0))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n11 : Nat, ((((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n2) * n8))) + n5)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 = n5) → ((n4 = n6) → False)) → False)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ ((n12 * n0) + (n1 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * n0) + (n1 * n13)))) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + (n13 * n0))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n11 : Nat, ((((Nat.succ n3) + n11) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n2) * n8))) + n3)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ n2)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ ((n12 * n0) + (n1 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * n0) + (n1 * n13)))) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + (n13 * n0))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n11 : Nat, ((((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n8))) + n5)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 = ((n3 * n0) + (n1 * n4))) → ((n6 = (n3 + (n4 * n0))) → False)) → False)))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = 0)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n8)))) → (((∃ n9 : Nat, (((Nat.succ ((n7 * n0) + (n1 * n8))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + ((n7 * n0) + (n1 * n8)))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 + (n8 * n0))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + (n8 * n0))))))))))))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = 0)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ ((n9 * n0) + (n1 * n10))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + ((n9 * n0) + (n1 * n10)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + (n10 * n0))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + (n10 * n0))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + n2)))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n3)))))))))))) → ((n2 = (Nat.succ 0)) ∧ (n3 = 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ n2))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ ((n3 * n0) + (n1 * n4))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + ((n3 * n0) + (n1 * n4)))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n3 + (n4 * n0))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n8))) + (n3 + (n4 * n0)))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ ((n12 * n0) + (n1 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * n0) + (n1 * n13)))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + (n13 * n0))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * n0))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n3) + n11) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n2) * n8))) + n3)))) ∧ ((∃ n11 : Nat, (((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n4)))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ ((n12 * n0) + (n1 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * n0) + (n1 * n13)))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + (n13 * n0))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * n0))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n2) * n8))) + n5)))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n6)))))))))))) → ((n3 = n5) ∧ (n4 = n6))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ ((n12 * n0) + (n1 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * n0) + (n1 * n13)))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + (n13 * n0))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * n0))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n3) + n11) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n2) * n8))) + n3)))) ∧ ((∃ n11 : Nat, (((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n4)))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ n2))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ ((n12 * n0) + (n1 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * n0) + (n1 * n13)))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + (n13 * n0))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * n0))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n8))) + n5)))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n10))) + n6)))))))))))) → ((n5 = ((n3 * n0) + (n1 * n4))) ∧ (n6 = (n3 + (n4 * n0)))))))))))))))))) :=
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
