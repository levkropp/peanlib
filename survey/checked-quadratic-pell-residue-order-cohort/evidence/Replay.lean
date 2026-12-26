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
= 4 204
imp 205 9
all 206
imp 207 9
* 85 85
+ 87 1
= 209 210
v n9
= 23 212
imp 213 9
all 214
imp 215 9
s 87
+ 217 3
= 218 43
imp 219 9
all 220
imp 221 9
+ 43 3
* 2 212
= 223 224
imp 225 9
all 226
imp 227 9
v n8
= 212 229
imp 230 9
= 85 2
= 229 1
= 43 0
= 212 2
imp 235 9
imp 234 236
imp 237 9
imp 238 9
imp 233 239
imp 240 9
imp 241 9
imp 232 242
imp 243 9
imp 244 9
v n18
= 42 246
imp 247 9
all 248
imp 249 9
v n20
* 31 251
v n19
* 253 24
+ 252 254
s 255
+ 256 3
= 257 94
imp 258 9
all 259
imp 260 9
+ 99 255
= 57 262
imp 263 9
all 264
imp 265 9
imp 266 9
imp 261 267
imp 268 9
* 24 251
+ 31 270
s 271
+ 272 3
= 273 113
imp 274 9
all 275
imp 276 9
+ 118 271
= 75 278
imp 279 9
all 280
imp 281 9
imp 282 9
imp 277 283
imp 284 9
imp 285 9
imp 269 286
imp 287 9
imp 84 288
imp 66 289
imp 250 290
all 291
all 292
all 293
s 85
+ 295 3
v n15
s 297
* 298 5
s 299
= 296 300
imp 301 9
all 302
imp 303 9
* 3 300
+ 305 85
= 13 306
imp 307 9
all 308
imp 309 9
imp 310 9
imp 304 311
imp 312 9
* 298 24
s 314
= 218 315
imp 316 9
all 317
imp 318 9
* 3 315
+ 320 87
= 31 321
imp 322 9
all 323
imp 324 9
imp 325 9
imp 319 326
imp 327 9
imp 328 9
imp 313 329
imp 330 9
imp 331 9
imp 294 332
imp 333 9
imp 334 9
imp 40 335
imp 336 9
imp 337 9
imp 22 338
imp 339 9
imp 340 9
all 341
imp 342 9
imp 343 9
all 344
imp 345 9
imp 346 9
all 347
imp 348 9
imp 349 9
all 350
imp 351 9
v n17
= 42 353
imp 354 9
all 355
imp 356 9
imp 357 290
all 358
all 359
all 360
s 43
+ 362 3
v n14
s 364
* 365 5
s 366
= 363 367
imp 368 9
all 369
imp 370 9
* 3 367
+ 372 43
= 13 373
imp 374 9
all 375
imp 376 9
imp 377 9
imp 371 378
imp 379 9
s 212
+ 381 3
* 365 24
s 383
= 382 384
imp 385 9
all 386
imp 387 9
* 3 384
+ 389 212
= 31 390
imp 391 9
all 392
imp 393 9
imp 394 9
imp 388 395
imp 396 9
imp 397 9
imp 380 398
imp 399 9
imp 400 9
imp 361 401
imp 402 9
imp 403 9
imp 40 404
imp 405 9
imp 406 9
imp 22 407
imp 408 9
imp 409 9
all 410
imp 411 9
imp 412 9
all 413
imp 414 9
imp 415 9
all 416
imp 417 9
imp 418 9
all 419
imp 420 9
v n16
= 42 422
imp 423 9
all 424
imp 425 9
imp 426 290
all 427
all 428
all 429
s 229
+ 431 3
s 204
* 433 5
s 434
= 432 435
imp 436 9
all 437
imp 438 9
* 3 435
+ 440 229
= 13 441
imp 442 9
all 443
imp 444 9
imp 445 9
imp 439 446
imp 447 9
+ 138 3
* 433 24
s 450
= 449 451
imp 452 9
all 453
imp 454 9
* 3 451
+ 456 57
= 31 457
imp 458 9
all 459
imp 460 9
imp 461 9
imp 455 462
imp 463 9
imp 464 9
imp 448 465
imp 466 9
imp 467 9
imp 430 468
imp 469 9
imp 470 9
imp 40 471
imp 472 9
imp 473 9
imp 22 474
imp 475 9
imp 476 9
all 477
imp 478 9
imp 479 9
all 480
imp 481 9
imp 482 9
all 483
imp 484 9
imp 485 9
all 486
imp 487 9
= 5 0
= 24 57
imp 489 490
= 23 13
imp 492 9
all 493
imp 494 9
= 49 13
imp 496 9
all 497
imp 498 9
* 13 3
+ 500 31
= 501 229
imp 502 9
all 503
imp 504 9
imp 505 9
imp 499 506
imp 507 9
imp 495 508
imp 509 9
imp 491 510
imp 511 9
= 3 75
imp 489 513
= 68 13
imp 515 9
all 516
imp 517 9
+ 500 24
= 519 50
imp 520 9
all 521
imp 522 9
imp 523 9
imp 518 524
imp 525 9
imp 495 526
imp 527 9
imp 514 528
imp 529 9
= 49 24
imp 531 9
all 532
imp 533 9
imp 530 534
imp 512 535
imp 488 536
imp 421 537
imp 352 538
imp 245 539
imp 231 540
imp 228 541
imp 222 542
imp 216 543
imp 211 544
imp 208 545
all 546
all 547
all 548
all 549
all 550
all 551
all 552
all 553
all 554
all 555
all 556
all 557
all 558
imp 559 9
imp 203 560
imp 561 9"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
s 51
+ 221 1
* 51 117
s 223
= 222 224
imp 225 89
all 226
imp 227 89
* 1 224
+ 229 51
= 132 230
imp 231 89
all 232
imp 233 89
imp 234 89
imp 228 235
imp 236 89
+ 51 1
* 51 5
s 239
= 238 240
imp 241 89
all 242
imp 243 89
* 1 240
+ 245 0
= 17 246
imp 247 89
all 248
imp 249 89
imp 250 89
imp 244 251
imp 252 89
s 117
+ 254 1
= 255 0
imp 256 89
all 257
imp 258 89
v n6
* 254 260
s 261
= 174 262
imp 263 89
all 264
imp 265 89
v n7
* 1 262
+ 268 17
= 267 269
imp 270 89
all 271
imp 272 89
imp 273 89
imp 266 274
imp 275 89
* 254 132
s 277
= 7 278
imp 279 89
all 280
imp 281 89
v n5
* 1 278
+ 284 5
= 283 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 282 290
imp 291 89
v n9
* 17 293
v n8
* 295 5
+ 294 296
s 297
+ 298 1
s 254
* 300 260
s 301
= 299 302
imp 303 89
all 304
imp 305 89
* 1 302
+ 307 297
= 267 308
imp 309 89
all 310
imp 311 89
imp 312 89
imp 306 313
imp 314 89
* 5 293
+ 17 316
s 317
+ 318 1
* 300 132
s 320
= 319 321
imp 322 89
all 323
imp 324 89
* 1 321
+ 326 317
= 283 327
imp 328 89
all 329
imp 330 89
imp 331 89
imp 325 332
imp 333 89
imp 334 89
imp 315 335
imp 336 89
imp 292 337
imp 276 338
imp 259 339
all 340
all 341
all 342
imp 253 89
imp 237 344
imp 345 89
imp 346 89
imp 343 347
imp 348 89
imp 349 89
imp 253 350
imp 351 89
imp 352 89
imp 237 353
imp 354 89
imp 355 89
all 356
imp 357 89
imp 358 89
all 359
imp 360 89
imp 361 89
all 362
imp 363 89
imp 364 89
all 365
imp 366 89
all 367
all 368
= 238 6
imp 370 89
all 371
imp 372 89
all 373
= 238 17
imp 375 89
all 376
imp 377 89
= 238 5
imp 379 89
all 380
imp 381 89
= 238 69
imp 383 89
all 384
imp 385 89
imp 382 386
imp 378 387
all 388
all 389
* 117 1
= 391 17
imp 392 89
all 393
imp 394 89
= 391 69
imp 396 89
all 397
imp 398 89
imp 395 399
all 400
all 401
all 402
imp 178 113
all 404
all 405
= 25 69
imp 407 89
all 408
imp 409 89
imp 382 410
all 411
all 412
= 8 117
imp 414 89
all 415
imp 416 89
= 59 17
imp 418 89
all 419
imp 420 89
imp 417 421
imp 382 422
all 423
imp 126 89
imp 424 425
imp 426 89
imp 427 89
imp 382 428
imp 429 89
imp 430 89
all 431
imp 432 89
all 433
all 434
= 7 254
imp 436 89
all 437
imp 438 89
* 254 1
+ 440 5
= 441 17
imp 442 89
all 443
imp 444 89
imp 445 89
imp 439 446
imp 447 89
imp 448 89
all 449
imp 450 89
all 451
all 452
* 173 117
s 454
= 7 455
imp 456 89
all 457
imp 458 89
* 455 1
+ 460 5
= 461 132
imp 462 89
all 463
imp 464 89
imp 465 89
imp 459 466
imp 467 89
* 1 455
+ 469 5
= 132 470
imp 471 89
all 472
imp 473 89
imp 474 89
imp 459 475
imp 476 89
imp 468 477
all 478
all 479
all 480
all 481
imp 477 89
all 483
imp 484 89
all 485
all 486
all 487
imp 382 202
all 489
* 5 5
* 5 491
s 492
= 58 493
imp 494 89
all 495
imp 496 89
imp 382 497
all 498
* 117 17
* 500 59
* 153 70
= 501 502
all 503
all 504
all 505
all 506
= 238 132
imp 508 89
all 509
imp 510 89
= 8 132
imp 512 89
all 513
imp 514 89
= 59 283
imp 516 89
all 517
imp 518 89
imp 515 519
imp 382 520
all 521
= 25 117
imp 523 89
all 524
imp 525 89
= 7 17
imp 527 89
all 528
imp 529 89
* 173 283
s 531
* 532 5
* 254 283
s 534
* 535 1
s 536
= 533 537
imp 538 89
all 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 530 544
imp 526 545
imp 522 546
imp 511 547
all 548
all 549
all 550
all 551
s 70
* 5 553
+ 554 1
* 17 555
s 556
s 69
* 558 553
= 557 559
all 560
all 561
all 562
= 59 117
imp 564 89
all 565
imp 566 89
imp 209 567
imp 382 568
all 569
= 7 117
imp 571 89
all 572
imp 573 89
* 6 132
s 575
* 576 1
* 278 17
s 578
= 577 579
imp 580 89
all 581
imp 582 89
imp 574 583
all 584
imp 585 89
all 586
imp 587 89
imp 570 588
imp 378 589
all 590
all 591
s 440
+ 500 5
* 593 594
+ 17 595
* 1 594
+ 597 17
* 598 254
+ 599 5
= 596 600
all 601
all 602
all 603
all 604
= 174 278
imp 606 89
all 607
imp 608 89
+ 284 17
= 283 610
imp 611 89
all 612
imp 613 89
imp 614 89
imp 609 615
imp 616 89
* 278 1
= 618 5
imp 619 89
all 620
imp 621 89
+ 283 5
= 623 610
imp 624 89
all 625
imp 626 89
imp 627 89
imp 609 628
imp 629 89
imp 622 630
imp 617 631
all 632
all 633
all 634
all 635
all 636
= 238 117
imp 638 89
all 639
imp 640 89
= 59 132
imp 642 89
all 643
imp 644 89
imp 417 645
imp 382 646
all 647
= 5 610
imp 649 89
all 650
imp 651 89
imp 652 89
imp 609 653
imp 654 89
= 174 283
imp 656 89
all 657
imp 658 89
* 173 260
s 660
= 7 661
imp 662 89
all 663
imp 664 89
* 1 661
+ 666 5
= 267 667
imp 668 89
all 669
imp 670 89
imp 671 89
imp 665 672
imp 673 89
= 117 667
imp 675 89
all 676
imp 677 89
imp 678 89
imp 665 679
imp 680 89
imp 674 681
imp 659 682
all 683
all 684
imp 685 89
imp 655 686
imp 687 89
imp 688 89
all 689
imp 690 89
imp 417 691
imp 648 692
imp 641 693
all 694
all 695
all 696
all 697
imp 477 515
all 699
all 700
all 701
all 702
imp 205 530
all 704
all 705
s 132
+ 707 1
s 283
= 708 709
imp 710 89
all 711
imp 712 89
* 707 5
+ 714 117
= 715 283
* 707 1
+ 717 17
= 718 283
imp 719 209
imp 716 720
imp 713 721
all 722
all 723
all 724
all 725
all 726
all 727
= 174 254
imp 729 89
all 730
imp 731 89
+ 440 17
= 733 132
imp 734 89
all 735
imp 736 89
imp 737 89
imp 732 738
imp 739 89
= 441 132
imp 741 89
all 742
imp 743 89
imp 744 89
imp 439 745
imp 746 89
imp 747 109
imp 740 748
all 749
all 750
all 751
all 752
imp 477 468
all 754
all 755
all 756
all 757
imp 292 109
imp 617 759
all 760
all 761
all 762
all 763
all 764
= 133 5
imp 766 89
all 767
imp 768 89
* 173 132
s 770
= 7 771
imp 772 89
all 773
imp 774 89
* 1 771
+ 776 5
= 117 777
imp 778 89
all 779
imp 780 89
imp 781 89
imp 775 782
imp 783 89
imp 674 784
imp 659 785
all 786
all 787
imp 788 89
all 789
imp 790 89
imp 769 791
imp 424 792
imp 382 793
all 794
all 795
all 796
all 797
s 714
= 255 799
imp 800 89
all 801
imp 802 89
* 1 799
+ 804 117
= 17 805
imp 806 89
all 807
imp 808 89
imp 809 89
imp 803 810
imp 811 89
= 174 260
imp 813 89
all 814
imp 815 89
* 173 267
s 817
= 7 818
imp 819 89
all 820
imp 821 89
* 1 818
+ 823 5
= 295 824
imp 825 89
all 826
imp 827 89
imp 828 89
imp 822 829
imp 830 89
imp 831 477
imp 816 832
all 833
all 834
imp 835 89
imp 812 836
imp 837 89
imp 838 89
all 839
imp 840 89
imp 841 89
all 842
imp 843 89
all 844
all 845
all 846
all 847
* 173 295
s 849
= 7 850
imp 851 89
all 852
imp 853 89
* 1 850
+ 855 5
= 293 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 854 861
imp 862 89
imp 863 674
imp 659 864
all 865
all 866
= 174 117
imp 868 89
all 869
imp 870 89
= 283 777
imp 872 89
all 873
imp 874 89
imp 875 89
imp 775 876
imp 877 89
imp 878 674
imp 871 879
imp 867 880
all 881
all 882
all 883
all 884
all 885
all 886
all 887
v n10
= 255 889
imp 890 89
all 891
imp 892 89
v n12
* 17 894
v n11
* 896 5
+ 895 897
s 898
+ 899 1
= 900 302
imp 901 89
all 902
imp 903 89
+ 307 898
= 267 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 904 910
imp 911 89
* 5 894
+ 17 913
s 914
+ 915 1
= 916 321
imp 917 89
all 918
imp 919 89
+ 326 914
= 283 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 920 926
imp 927 89
imp 928 89
imp 912 929
imp 930 89
imp 292 931
imp 276 932
imp 893 933
all 934
all 935
all 936
s 260
+ 938 1
s 267
* 940 117
s 941
= 939 942
imp 943 89
all 944
imp 945 89
* 1 942
+ 947 260
= 132 948
imp 949 89
all 950
imp 951 89
imp 952 89
imp 946 953
imp 954 89
+ 709 1
* 940 5
s 957
= 956 958
imp 959 89
all 960
imp 961 89
* 1 958
+ 963 283
= 17 964
imp 965 89
all 966
imp 967 89
imp 968 89
imp 962 969
imp 970 89
imp 971 89
imp 955 972
imp 973 89
imp 974 89
imp 937 975
imp 976 89
imp 977 89
imp 253 978
imp 979 89
imp 980 89
imp 237 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
s 889
= 255 996
imp 997 89
all 998
imp 999 89
imp 1000 933
all 1001
all 1002
all 1003
* 260 293
* 295 283
+ 1005 1006
s 1007
+ 1008 1
s 940
* 1010 117
s 1011
= 1009 1012
imp 1013 89
all 1014
imp 1015 89
* 1 1012
+ 1017 1007
= 132 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1016 1023
imp 1024 89
* 283 293
+ 260 1026
s 1027
+ 1028 1
* 1010 5
s 1030
= 1029 1031
imp 1032 89
all 1033
imp 1034 89
* 1 1031
+ 1036 1027
= 17 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1035 1042
imp 1043 89
imp 1044 89
imp 1025 1045
imp 1046 89
imp 1047 89
imp 1004 1048
imp 1049 89
imp 1050 89
imp 253 1051
imp 1052 89
imp 1053 89
imp 237 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
imp 995 1068
all 1069
all 1070
all 1071
all 1072
all 1073
imp 995 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
all 1080
all 1081
all 1082
s 140
+ 1084 1
= 1085 18
imp 1086 89
all 1087
imp 1088 89
= 255 17
imp 1090 89
all 1091
imp 1092 89
imp 1089 1093
all 1094
all 1095
all 1096
= 939 1012
imp 1098 89
all 1099
imp 1100 89
+ 1017 260
= 132 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1101 1107
imp 1108 89
= 956 1031
imp 1110 89
all 1111
imp 1112 89
+ 1036 283
= 17 1114
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
imp 1113 1119
imp 1120 89
imp 1121 89
imp 1109 1122
imp 1123 89
imp 1124 89
imp 1004 1125
imp 1126 89
imp 1127 89
imp 253 1128
imp 1129 89
imp 1130 89
imp 237 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
= 255 894
imp 1146 89
all 1147
imp 1148 89
v n14
* 17 1150
v n13
* 1152 5
+ 1151 1153
s 1154
+ 1155 1
= 1156 302
imp 1157 89
all 1158
imp 1159 89
+ 307 1154
= 267 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
imp 1160 1166
imp 1167 89
* 5 1150
+ 17 1169
s 1170
+ 1171 1
= 1172 321
imp 1173 89
all 1174
imp 1175 89
+ 326 1170
= 283 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1176 1182
imp 1183 89
imp 1184 89
imp 1168 1185
imp 1186 89
imp 292 1187
imp 276 1188
imp 1149 1189
all 1190
all 1191
all 1192
s 293
* 1194 117
s 1195
= 939 1196
imp 1197 89
all 1198
imp 1199 89
* 1 1196
+ 1201 260
= 132 1202
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 1200 1207
imp 1208 89
* 1194 5
s 1210
= 956 1211
imp 1212 89
all 1213
imp 1214 89
* 1 1211
+ 1216 283
= 17 1217
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
imp 1215 1222
imp 1223 89
imp 1224 89
imp 1209 1225
imp 1226 89
imp 1227 89
imp 1193 1228
imp 1229 89
imp 1230 89
imp 253 1231
imp 1232 89
imp 1233 89
imp 237 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
* 5 260
* 283 1
+ 1249 1250
= 117 1251
* 1 260
+ 5 1253
= 17 1254
imp 1255 89
imp 1252 1256
imp 1257 89
imp 1258 89
imp 1248 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1145 1267
all 1268
all 1269
all 1270
all 1271
all 1272
* 17 896
* 889 5
+ 1274 1275
s 1276
+ 1277 1
= 1278 302
imp 1279 89
all 1280
imp 1281 89
+ 307 1276
= 267 1283
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
* 5 896
+ 17 1291
s 1292
+ 1293 1
= 1294 321
imp 1295 89
all 1296
imp 1297 89
+ 326 1292
= 283 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1298 1304
imp 1305 89
imp 1306 89
imp 1290 1307
imp 1308 89
imp 292 1309
imp 276 1310
imp 259 1311
all 1312
all 1313
all 1314
= 939 224
imp 1316 89
all 1317
imp 1318 89
+ 229 260
= 132 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1319 1325
imp 1326 89
= 956 240
imp 1328 89
all 1329
imp 1330 89
+ 245 283
= 17 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1331 1337
imp 1338 89
imp 1339 89
imp 1327 1340
imp 1341 89
imp 1342 89
imp 1315 1343
imp 1344 89
imp 1345 89
imp 253 1346
imp 1347 89
imp 1348 89
imp 237 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
= 5 51
imp 1364 197
imp 1365 89
imp 1363 1366
all 1367
all 1368
all 1369
all 1370
= 222 17
imp 1372 89
all 1373
imp 1374 89
imp 995 378
all 1376
all 1377
all 1378
imp 1375 1379
all 1380
all 1381
= 222 283
imp 1383 89
all 1384
imp 1385 89
* 17 283
* 132 5
+ 1387 1388
= 174 1389
imp 1390 89
all 1391
imp 1392 89
* 5 283
+ 17 1394
= 7 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1393 1400
imp 1401 89
imp 995 1402
imp 1386 1403
all 1404
all 1405
all 1406
all 1407
all 1408
s 295
+ 1410 1
= 1411 1196
imp 1412 89
all 1413
imp 1414 89
+ 1201 295
= 132 1416
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 1415 1421
imp 1422 89
+ 940 1
= 1424 1211
imp 1425 89
all 1426
imp 1427 89
+ 1216 267
= 17 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
imp 1428 1434
imp 1435 89
imp 1436 89
imp 1423 1437
imp 1438 89
imp 1439 89
imp 1193 1440
imp 1441 89
imp 1442 89
imp 253 1443
imp 1444 89
imp 1445 89
imp 237 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
= 117 5
= 17 1
imp 1462 89
imp 1461 1463
imp 1464 89
imp 1248 1465
imp 1460 1466
all 1467
all 1468
all 1469
all 1470
all 1471
all 1472
all 1473
= 956 260
imp 1475 89
all 1476
imp 1477 89
v n15
* 17 1479
* 1150 5
+ 1480 1481
s 1482
+ 1483 1
= 1484 302
imp 1485 89
all 1486
imp 1487 89
+ 307 1482
= 267 1489
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 1488 1494
imp 1495 89
* 5 1479
+ 17 1497
s 1498
+ 1499 1
= 1500 321
imp 1501 89
all 1502
imp 1503 89
+ 326 1498
= 283 1505
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
imp 1504 1510
imp 1511 89
imp 1512 89
imp 1496 1513
imp 1514 89
imp 292 1515
imp 276 1516
imp 1149 1517
all 1518
all 1519
all 1520
imp 1521 1440
imp 1522 89
imp 1523 89
imp 253 1524
imp 1525 89
imp 1526 89
imp 237 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 255 1152
imp 1542 89
all 1543
imp 1544 89
imp 1545 1517
all 1546
all 1547
all 1548
* 996 117
s 1550
= 939 1551
imp 1552 89
all 1553
imp 1554 89
* 1 1551
+ 1556 260
= 132 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1555 1562
imp 1563 89
* 996 5
s 1565
= 956 1566
imp 1567 89
all 1568
imp 1569 89
* 1 1566
+ 1571 283
= 17 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1570 1577
imp 1578 89
imp 1579 89
imp 1564 1580
imp 1581 89
imp 1582 89
imp 1549 1583
imp 1584 89
imp 1585 89
imp 253 1586
imp 1587 89
imp 1588 89
imp 237 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
= 708 17
imp 1604 89
all 1605
imp 1606 89
= 255 5
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 1607 1612
imp 1613 89
imp 1603 1614
imp 1541 1615
imp 1478 1616
all 1617
all 1618
all 1619
all 1620
all 1621
all 1622
imp 1375 1623
all 1624
all 1625
= 708 117
imp 1627 89
all 1628
imp 1629 89
s 138
+ 1631 1
= 1632 140
imp 1633 89
all 1634
imp 1635 89
imp 113 1636
imp 1630 1637
all 1638
all 1639
all 1640
all 1641
* 221 17
= 13 1643
imp 1644 574
imp 1093 1645
all 1646
all 1647
all 1648
= 70 5
imp 1650 89
all 1651
imp 1652 89
imp 197 113
imp 1653 1654
all 1655
all 1656
= 8 0
imp 1658 89
all 1659
imp 1660 89
imp 1661 196
all 1662
= 391 18
imp 1664 89
all 1665
imp 1666 89
= 391 5
imp 1668 89
all 1669
imp 1670 89
imp 1667 1671
imp 395 1672
all 1673
all 1674
all 1675
imp 1667 395
imp 1671 1677
all 1678
all 1679
all 1680
+ 17 153
+ 0 391
= 1682 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 1653
all 1691
all 1692
+ 17 132
* 283 5
+ 1694 1695
+ 17 117
+ 1697 1250
= 1696 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
+ 132 1695
+ 117 1250
= 1706 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1705 1714
all 1715
all 1716
all 1717
all 1718
+ 117 1388
* 132 1
+ 17 1721
= 1720 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
+ 17 1388
+ 117 1721
= 1730 1731
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1729 1738
all 1739
all 1740
all 1741
imp 1714 1705
all 1743
all 1744
all 1745
all 1746
imp 1653 1690
all 1748
all 1749
+ 117 17
+ 1751 1721
= 1720 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 1671
imp 1671 1759
imp 1761 89
imp 1760 1762
imp 1763 89
all 1764
all 1765
all 1766
+ 1697 1
= 1768 5
imp 1769 89
all 1770
imp 1771 89
imp 191 1772
imp 1729 1773
all 1774
all 1775
all 1776
+ 5 117
= 174 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 113
imp 1729 1783
all 1784
all 1785
all 1786
imp 574 109
imp 871 1788
imp 1729 1789
all 1790
all 1791
all 1792
+ 117 1695
+ 17 1250
= 1794 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
= 1706 1795
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1802 1809
imp 1714 1810
all 1811
all 1812
all 1813
all 1814
+ 69 1
= 1816 117
imp 1817 89
imp 574 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 382 1826
all 1827
all 1828
= 17 0
= 5 0
imp 1830 1831
= 7 132
imp 1833 89
all 1834
imp 1835 89
+ 500 1
= 1837 132
imp 1838 89
imp 1836 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 641 1844
imp 1845 89
imp 1832 1846
imp 1847 89
imp 1820 1848
all 1849
all 1850
all 1851
all 1852
imp 1831 196
imp 378 1823
imp 1855 89
imp 1854 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
all 1861
all 1862
= 255 283
imp 1864 89
all 1865
imp 1866 89
* 132 117
+ 1868 17
= 1869 283
imp 1870 89
imp 1867 1871
imp 1872 89
= 7 283
imp 1874 89
all 1875
imp 1876 89
+ 1388 1
= 1878 283
imp 1879 89
imp 1877 1880
imp 1881 89
imp 1882 1465
imp 1873 1883
all 1884
all 1885
all 1886
all 1887
all 1888
all 1889
= 1 117
imp 1830 1891
+ 391 5
= 1893 132
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 574 1898
imp 1899 89
imp 641 1900
imp 1901 89
imp 1892 1902
imp 1903 89
imp 1904 1820
imp 1848 1905
imp 641 1906
all 1907
all 1908
all 1909
all 1910
imp 1904 1817
imp 1848 1912
all 1913
all 1914
all 1915
all 1916
= 1 17
imp 1831 1918
+ 70 5
= 1920 117
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 530 1925
imp 1926 89
imp 378 1927
imp 1928 89
imp 1919 1929
imp 1930 89
+ 132 391
= 1682 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1931 1939
all 1940
all 1941
all 1942
+ 132 69
+ 117 70
= 1944 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1831 1891
= 1920 132
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 530 1958
imp 1959 89
imp 378 1960
imp 1961 89
imp 1953 1962
imp 1963 89
imp 1964 1918
all 1965
imp 191 1966
imp 1952 1967
all 1968
all 1969
all 1970
+ 138 1695
+ 1751 1250
= 1972 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 1714
all 1981
all 1982
all 1983
all 1984
* 117 117
+ 17 51
= 1986 1987
* 1 1
* 17 1989
+ 1990 51
= 491 1991
* 5 117
+ 1993 70
* 1994 1994
* 1 117
+ 5 1996
* 1997 1997
* 17 1998
+ 1999 51
= 1995 2000
imp 1992 2001
imp 1988 2002
all 2003
all 2004
all 2005
all 2006
+ 1 51
= 491 2008
* 117 1989
+ 2010 51
= 491 2011
imp 995 2012
all 2013
all 2014
all 2015
imp 2009 2016
all 2017
all 2018
v n17
* 17 2020
v n16
* 2022 5
+ 2021 2023
s 2024
+ 2025 1
= 2026 302
imp 2027 89
all 2028
imp 2029 89
+ 307 2024
= 267 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2030 2036
imp 2037 89
* 5 2020
+ 17 2039
s 2040
+ 2041 1
= 2042 321
imp 2043 89
all 2044
imp 2045 89
+ 326 2040
= 283 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2046 2052
imp 2053 89
imp 2054 89
imp 2038 2055
imp 2056 89
imp 292 2057
imp 276 2058
imp 1149 2059
all 2060
all 2061
all 2062
imp 2063 1440
imp 2064 89
imp 2065 89
imp 253 2066
imp 2067 89
imp 2068 89
imp 237 2069
imp 2070 89
imp 2071 89
all 2072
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
+ 1479 894
= 255 2084
imp 2085 89
all 2086
imp 2087 89
imp 2088 2059
all 2089
all 2090
all 2091
+ 894 293
s 2093
* 2094 117
s 2095
= 939 2096
imp 2097 89
all 2098
imp 2099 89
* 1 2096
+ 2101 260
= 132 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 2100 2107
imp 2108 89
* 2094 5
s 2110
= 956 2111
imp 2112 89
all 2113
imp 2114 89
* 1 2111
+ 2116 283
= 17 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2115 2122
imp 2123 89
imp 2124 89
imp 2109 2125
imp 2126 89
imp 2127 89
imp 2092 2128
imp 2129 89
imp 2130 89
imp 253 2131
imp 2132 89
imp 2133 89
imp 237 2134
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
imp 2145 89
all 2146
imp 2147 89
* 260 117
* 1006 17
+ 2149 2150
= 5 2151
* 260 17
* 283 117
+ 2153 2154
= 1 2155
imp 2156 89
imp 2152 2157
imp 2158 89
imp 2148 2159
imp 2083 2160
all 2161
all 2162
all 2163
all 2164
all 2165
imp 995 2166
all 2167
all 2168
all 2169
all 2170
all 2171
* 260 260
+ 283 51
= 2173 2174
* 221 894
= 255 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 1189
all 2181
all 2182
all 2183
* 221 293
s 2185
* 2186 117
s 2187
= 939 2188
imp 2189 89
all 2190
imp 2191 89
* 1 2188
+ 2193 260
= 132 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
imp 2192 2199
imp 2200 89
* 2186 5
s 2202
= 956 2203
imp 2204 89
all 2205
imp 2206 89
* 1 2203
+ 2208 283
= 17 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2207 2214
imp 2215 89
imp 2216 89
imp 2201 2217
imp 2218 89
imp 2219 89
imp 2184 2220
imp 2221 89
imp 2222 89
imp 253 2223
imp 2224 89
imp 2225 89
imp 237 2226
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
imp 2237 89
all 2238
imp 2239 89
= 1721 1987
imp 2241 89
all 2242
imp 2243 89
= 1721 5
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2244 2249
imp 2250 89
imp 2240 2251
imp 1460 2252
imp 2175 2253
all 2254
all 2255
all 2256
all 2257
all 2258
all 2259
all 2260
* 889 889
+ 293 51
= 2262 2263
+ 260 267
= 2265 295
= 255 1150
imp 2267 89
all 2268
imp 2269 89
v n18
* 17 2271
* 2020 5
+ 2272 2273
s 2274
+ 2275 1
= 2276 302
imp 2277 89
all 2278
imp 2279 89
+ 307 2274
= 267 2281
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
imp 2280 2286
imp 2287 89
* 5 2271
+ 17 2289
s 2290
+ 2291 1
= 2292 321
imp 2293 89
all 2294
imp 2295 89
+ 326 2290
= 283 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2296 2302
imp 2303 89
imp 2304 89
imp 2288 2305
imp 2306 89
imp 292 2307
imp 276 2308
imp 2270 2309
all 2310
all 2311
all 2312
+ 996 1
s 896
* 2315 117
s 2316
= 2314 2317
imp 2318 89
all 2319
imp 2320 89
* 1 2317
+ 2322 889
= 132 2323
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
imp 2321 2328
imp 2329 89
+ 1194 1
* 2315 5
s 2332
= 2331 2333
imp 2334 89
all 2335
imp 2336 89
* 1 2333
+ 2338 293
= 17 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2337 2344
imp 2345 89
imp 2346 89
imp 2330 2347
imp 2348 89
imp 2349 89
imp 2313 2350
imp 2351 89
imp 2352 89
imp 253 2353
imp 2354 89
imp 2355 89
imp 237 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
= 255 1479
imp 2371 89
all 2372
imp 2373 89
imp 2374 2309
all 2375
all 2376
all 2377
s 894
* 2379 117
s 2380
= 1411 2381
imp 2382 89
all 2383
imp 2384 89
* 1 2381
+ 2386 295
= 132 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2385 2392
imp 2393 89
* 2379 5
s 2395
= 1424 2396
imp 2397 89
all 2398
imp 2399 89
* 1 2396
+ 2401 267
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
imp 253 2416
imp 2417 89
imp 2418 89
imp 237 2419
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
= 255 2022
imp 2434 89
all 2435
imp 2436 89
imp 2437 2309
all 2438
all 2439
all 2440
s 1152
* 2442 117
s 2443
= 939 2444
imp 2445 89
all 2446
imp 2447 89
* 1 2444
+ 2449 260
= 132 2450
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 2448 2455
imp 2456 89
* 2442 5
s 2458
= 956 2459
imp 2460 89
all 2461
imp 2462 89
* 1 2459
+ 2464 283
= 17 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2463 2470
imp 2471 89
imp 2472 89
imp 2457 2473
imp 2474 89
imp 2475 89
imp 2441 2476
imp 2477 89
imp 2478 89
imp 253 2479
imp 2480 89
imp 2481 89
imp 237 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
* 293 1
* 2497 17
+ 283 2498
= 2499 1993
* 5 17
+ 132 2501
= 2502 391
imp 2503 89
imp 2500 2504
imp 2505 89
imp 2496 2506
imp 2433 2507
imp 2370 2508
imp 2266 2509
imp 2264 2510
all 2511
all 2512
all 2513
all 2514
all 2515
all 2516
all 2517
all 2518
all 2519
all 2520
all 2521
* 221 295
= 2265 2523
= 2314 2444
imp 2525 89
all 2526
imp 2527 89
+ 2449 889
= 132 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
imp 2528 2534
imp 2535 89
= 2331 2459
imp 2537 89
all 2538
imp 2539 89
+ 2464 293
= 17 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2540 2546
imp 2547 89
imp 2548 89
imp 2536 2549
imp 2550 89
imp 2551 89
imp 2441 2552
imp 2553 89
imp 2554 89
imp 253 2555
imp 2556 89
imp 2557 89
imp 237 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
= 939 2317
imp 2573 89
all 2574
imp 2575 89
+ 2322 260
= 132 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2576 2582
imp 2583 89
= 956 2333
imp 2585 89
all 2586
imp 2587 89
+ 2338 283
= 17 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2588 2594
imp 2595 89
imp 2596 89
imp 2584 2597
imp 2598 89
imp 2599 89
imp 2313 2600
imp 2601 89
imp 2602 89
imp 253 2603
imp 2604 89
imp 2605 89
imp 237 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
+ 117 283
* 267 5
+ 2621 2622
* 267 1
+ 0 2624
= 2623 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2620 2632
imp 2433 2633
imp 2572 2634
imp 2524 2635
imp 2264 2636
all 2637
all 2638
all 2639
all 2640
all 2641
all 2642
all 2643
all 2644
all 2645
all 2646
all 2647
+ 17 69
+ 0 70
= 2649 2650
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
all 2657
= 222 894
imp 2659 89
all 2660
imp 2661 89
* 896 896
+ 889 51
= 2663 2664
= 2314 293
imp 2666 89
all 2667
imp 2668 89
+ 267 295
= 2670 2185
= 255 2020
imp 2672 89
all 2673
imp 2674 89
v n19
* 17 2676
* 2271 5
+ 2677 2678
s 2679
+ 2680 1
= 2681 302
imp 2682 89
all 2683
imp 2684 89
+ 307 2679
= 267 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2685 2691
imp 2692 89
* 5 2676
+ 17 2694
s 2695
+ 2696 1
= 2697 321
imp 2698 89
all 2699
imp 2700 89
+ 326 2695
= 283 2702
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2701 2707
imp 2708 89
imp 2709 89
imp 2693 2710
imp 2711 89
imp 292 2712
imp 276 2713
imp 2675 2714
all 2715
all 2716
all 2717
+ 2315 1
s 1150
* 2720 117
s 2721
= 2719 2722
imp 2723 89
all 2724
imp 2725 89
* 1 2722
+ 2727 896
= 132 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2726 2733
imp 2734 89
* 2720 5
s 2736
= 2314 2737
imp 2738 89
all 2739
imp 2740 89
* 1 2737
+ 2742 889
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
imp 2718 2754
imp 2755 89
imp 2756 89
imp 253 2757
imp 2758 89
imp 2759 89
imp 237 2760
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
imp 2437 2714
all 2775
all 2776
all 2777
= 2331 2444
imp 2779 89
all 2780
imp 2781 89
+ 2449 293
= 132 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2782 2788
imp 2789 89
= 1411 2459
imp 2791 89
all 2792
imp 2793 89
+ 2464 295
= 17 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2794 2800
imp 2801 89
imp 2802 89
imp 2790 2803
imp 2804 89
imp 2805 89
imp 2778 2806
imp 2807 89
imp 2808 89
imp 253 2809
imp 2810 89
imp 2811 89
imp 237 2812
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
imp 2374 2714
all 2827
all 2828
all 2829
= 1424 2381
imp 2831 89
all 2832
imp 2833 89
+ 2386 267
= 132 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 2834 2840
imp 2841 89
= 939 2396
imp 2843 89
all 2844
imp 2845 89
+ 2401 260
= 17 2847
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
imp 2846 2852
imp 2853 89
imp 2854 89
imp 2842 2855
imp 2856 89
imp 2857 89
imp 2830 2858
imp 2859 89
imp 2860 89
imp 253 2861
imp 2862 89
imp 2863 89
imp 237 2864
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
imp 2875 89
all 2876
imp 2877 89
= 260 0
= 1 132
imp 2879 2880
= 238 267
imp 2882 89
all 2883
imp 2884 89
= 7 267
imp 2886 89
all 2887
imp 2888 89
+ 2624 5
= 2890 283
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
imp 2889 2895
imp 2896 89
imp 2885 2897
imp 2898 89
imp 2881 2899
imp 2900 89
= 42 260
imp 2901 2902
imp 2878 2903
imp 2826 2904
imp 2774 2905
imp 2671 2906
imp 2669 2907
imp 2665 2908
imp 2662 2909
all 2910
all 2911
all 2912
all 2913
all 2914
all 2915
all 2916
all 2917
all 2918
all 2919
all 2920
all 2921
imp 191 89
imp 2923 209
all 2924
all 2925
+ 17 391
= 1682 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
all 2934
all 2935
= 222 295
imp 2937 89
all 2938
imp 2939 89
+ 260 1
= 2941 283
imp 2942 89
all 2943
imp 2944 89
= 1411 1551
imp 2946 89
all 2947
imp 2948 89
+ 1556 295
= 132 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2949 2955
imp 2956 89
= 1424 1566
imp 2958 89
all 2959
imp 2960 89
+ 1571 267
= 17 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 2961 2967
imp 2968 89
imp 2969 89
imp 2957 2970
imp 2971 89
imp 2972 89
imp 1549 2973
imp 2974 89
imp 2975 89
imp 253 2976
imp 2977 89
imp 2978 89
imp 237 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 1521 1228
imp 2994 89
imp 2995 89
imp 253 2996
imp 2997 89
imp 2998 89
imp 237 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
= 133 17
imp 3014 89
all 3015
imp 3016 89
imp 3013 3017
imp 2993 3018
imp 2945 3019
imp 2940 3020
all 3021
all 3022
all 3023
all 3024
all 3025
all 3026
all 3027
all 3028
= 255 2379
imp 3030 89
all 3031
imp 3032 89
imp 3033 1189
all 3034
all 3035
all 3036
s 1194
* 3038 117
s 3039
= 939 3040
imp 3041 89
all 3042
imp 3043 89
* 1 3040
+ 3045 260
= 132 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3044 3051
imp 3052 89
* 3038 5
s 3054
= 956 3055
imp 3056 89
all 3057
imp 3058 89
* 1 3055
+ 3060 283
= 17 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3059 3066
imp 3067 89
imp 3068 89
imp 3053 3069
imp 3070 89
imp 3071 89
imp 3037 3072
imp 3073 89
imp 3074 89
imp 253 3075
imp 3076 89
imp 3077 89
imp 237 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
* 117 260
* 283 17
+ 3093 3094
= 5 3095
* 17 260
+ 117 3097
= 1 3098
imp 3099 89
imp 3096 3100
imp 3101 89
imp 3092 3102
imp 1460 3103
all 3104
all 3105
all 3106
all 3107
all 3108
all 3109
all 3110
imp 995 126
all 3112
all 3113
all 3114
imp 1375 3115
all 3116
all 3117
= 222 267
imp 3119 89
all 3120
imp 3121 89
* 221 117
= 3123 5
= 260 221
= 132 0
imp 3126 89
imp 3125 3127
imp 3128 89
imp 3124 3129
imp 3092 3130
imp 1460 3131
imp 2175 3132
imp 3122 3133
all 3134
all 3135
all 3136
all 3137
all 3138
all 3139
all 3140
= 222 1152
imp 3142 89
all 3143
imp 3144 89
= 2719 889
imp 3146 89
all 3147
imp 3148 89
= 255 2271
imp 3150 89
all 3151
imp 3152 89
v n20
* 17 3154
* 2676 5
+ 3155 3156
s 3157
+ 3158 1
= 3159 302
imp 3160 89
all 3161
imp 3162 89
+ 307 3157
= 267 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3163 3169
imp 3170 89
* 5 3154
+ 17 3172
s 3173
+ 3174 1
= 3175 321
imp 3176 89
all 3177
imp 3178 89
+ 326 3173
= 283 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3179 3185
imp 3186 89
imp 3187 89
imp 3171 3188
imp 3189 89
imp 292 3190
imp 276 3191
imp 3153 3192
all 3193
all 3194
all 3195
+ 2379 1
s 1479
* 3198 117
s 3199
= 3197 3200
imp 3201 89
all 3202
imp 3203 89
* 1 3200
+ 3205 894
= 132 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3204 3211
imp 3212 89
* 3198 5
s 3214
= 2719 3215
imp 3216 89
all 3217
imp 3218 89
* 1 3215
+ 3220 896
= 17 3221
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
imp 3219 3226
imp 3227 89
imp 3228 89
imp 3213 3229
imp 3230 89
imp 3231 89
imp 3196 3232
imp 3233 89
imp 3234 89
imp 253 3235
imp 3236 89
imp 3237 89
imp 237 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 2675 3192
all 3253
all 3254
all 3255
= 2314 2722
imp 3257 89
all 3258
imp 3259 89
+ 2727 889
= 132 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 3260 3266
imp 3267 89
= 2331 2737
imp 3269 89
all 3270
imp 3271 89
+ 2742 293
= 17 3273
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
imp 3272 3278
imp 3279 89
imp 3280 89
imp 3268 3281
imp 3282 89
imp 3283 89
imp 3256 3284
imp 3285 89
imp 3286 89
imp 253 3287
imp 3288 89
imp 3289 89
imp 237 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 2437 3192
all 3305
all 3306
all 3307
= 1411 2444
imp 3309 89
all 3310
imp 3311 89
+ 2449 295
= 132 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 3312 3318
imp 3319 89
= 1424 2459
imp 3321 89
all 3322
imp 3323 89
+ 2464 267
= 17 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3324 3330
imp 3331 89
imp 3332 89
imp 3320 3333
imp 3334 89
imp 3335 89
imp 3308 3336
imp 3337 89
imp 3338 89
imp 253 3339
imp 3340 89
imp 3341 89
imp 237 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
= 117 0
= 5 267
imp 3357 3358
= 174 132
imp 3360 89
all 3361
imp 3362 89
+ 1721 17
= 3364 295
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 3363 3369
imp 3370 89
imp 511 3371
imp 3372 89
imp 3359 3373
imp 3374 89
= 1 283
imp 3357 3376
+ 1721 5
= 3378 260
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 1836 3383
imp 3384 89
imp 511 3385
imp 3386 89
imp 3377 3387
imp 3388 89
imp 3389 191
imp 3375 3390
imp 3356 3391
imp 3304 3392
imp 3252 3393
imp 2669 3394
imp 3149 3395
imp 3145 3396
all 3397
all 3398
all 3399
all 3400
all 3401
all 3402
all 3403
all 3404
all 3405
all 3406
all 3407
all 3408
all 3409
* 894 894
+ 896 51
= 3411 3412
= 238 293
imp 3414 89
all 3415
imp 3416 89
+ 889 1
= 3418 2185
imp 3419 89
all 3420
imp 3421 89
= 293 295
imp 3423 89
= 894 221
= 295 51
= 889 0
= 293 221
imp 3428 89
imp 3427 3429
imp 3430 89
imp 3431 89
imp 3426 3432
imp 3433 89
imp 3434 89
imp 3425 3435
imp 3436 89
imp 3437 89
imp 3438 3394
imp 3424 3439
imp 3422 3440
imp 3149 3441
imp 3417 3442
imp 3413 3443
imp 3145 3444
all 3445
all 3446
all 3447
all 3448
all 3449
all 3450
all 3451
all 3452
all 3453
all 3454
all 3455
all 3456
all 3457
hyp
mp 1083 3459 3459
mp 3458 3460 3459
intro 3461
intro 3462
imp 2669 89
v n23
* 17 3465
v n22
* 3467 5
+ 3466 3468
s 3469
+ 3470 1
= 3471 302
imp 3472 89
all 3473
imp 3474 89
+ 307 3469
= 267 3476
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 3475 3481
imp 3482 89
* 5 3465
+ 17 3484
s 3485
+ 3486 1
= 3487 321
imp 3488 89
all 3489
imp 3490 89
+ 326 3485
= 283 3492
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 3491 3497
imp 3498 89
imp 3499 89
imp 3483 3500
imp 3501 89
imp 292 3502
imp 276 3503
imp 893 3504
all 3505
all 3506
all 3507
imp 3508 975
imp 3509 89
imp 3510 89
imp 253 3511
imp 3512 89
imp 3513 89
imp 237 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
v n24
* 17 3534
* 3465 5
+ 3535 3536
s 3537
+ 3538 1
= 3539 302
imp 3540 89
all 3541
imp 3542 89
+ 307 3537
= 267 3544
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
imp 3543 3549
imp 3550 89
* 5 3534
+ 17 3552
s 3553
+ 3554 1
= 3555 321
imp 3556 89
all 3557
imp 3558 89
+ 326 3553
= 283 3560
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 3559 3565
imp 3566 89
imp 3567 89
imp 3551 3568
imp 3569 89
imp 292 3570
imp 276 3571
imp 893 3572
all 3573
all 3574
all 3575
imp 3576 975
imp 3577 89
imp 3578 89
imp 253 3579
imp 3580 89
imp 3581 89
imp 237 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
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
v n25
* 17 3603
+ 3604 897
s 3605
+ 3606 1
= 3607 302
imp 3608 89
all 3609
imp 3610 89
+ 307 3605
= 267 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 3611 3617
imp 3618 89
* 5 3603
+ 17 3620
s 3621
+ 3622 1
= 3623 321
imp 3624 89
all 3625
imp 3626 89
+ 326 3621
= 283 3628
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
imp 3627 3633
imp 3634 89
imp 3635 89
imp 3619 3636
imp 3637 89
imp 292 3638
imp 276 3639
imp 893 3640
all 3641
all 3642
all 3643
imp 3644 975
imp 3645 89
imp 3646 89
imp 253 3647
imp 3648 89
imp 3649 89
imp 237 3650
imp 3651 89
imp 3652 89
all 3653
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
imp 3667 89
all 3668
imp 3669 89
all 3670
spec 1082 1152 3459
spec 3671 894 3672
spec 3602 1 3673
= 956 132
imp 3675 89
all 3676
imp 3677 89
+ 2720 1
= 3679 894
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
= 1152 896
imp 3685 89
+ 1150 1
= 3687 2176
imp 3688 89
all 3689
+ 1152 1
= 3691 2176
imp 3692 89
all 3693
imp 3694 89
= 3687 1152
imp 3696 89
all 3697
imp 3698 89
+ 1479 1
= 3700 1150
imp 3701 89
all 3702
imp 3703 89
= 3687 5
imp 3705 89
all 3706
imp 3707 89
= 3700 5
imp 3709 89
all 3710
imp 3711 89
imp 3708 3712
imp 3704 3713
* 221 896
+ 2022 1
= 3716 17
imp 3717 89
all 3718
imp 3719 89
= 3716 5
imp 3721 89
all 3722
imp 3723 89
imp 113 3724
imp 3720 3725
all 3726
spec 130 1152 3459
spec 3727 894 3728
spec 3714 3715 3729
= 3679 1152
imp 3731 89
all 3732
imp 3733 89
= 3687 2720
imp 3735 89
all 3736
imp 3737 89
= 3700 3198
imp 3739 89
all 3740
imp 3741 89
+ 3198 1
= 3743 5
imp 3744 89
all 3745
imp 3746 89
imp 3747 3712
imp 3742 3748
spec 3727 2442 3728
spec 3749 894 3750
spec 107 1152 3459
mp 3738 3751 3752
mp 3734 3753 3459
mp 3699 3730 3754
mp 3695 3755 3459
= 939 283
imp 3757 89
all 3758
imp 3759 89
v n26
* 17 3761
* 3603 5
+ 3762 3763
s 3764
+ 3765 1
= 3766 302
imp 3767 89
all 3768
imp 3769 89
+ 307 3764
= 267 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3770 3776
imp 3777 89
* 5 3761
+ 17 3779
s 3780
+ 3781 1
= 3782 321
imp 3783 89
all 3784
imp 3785 89
+ 326 3780
= 283 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
imp 3786 3792
imp 3793 89
imp 3794 89
imp 3778 3795
imp 3796 89
imp 292 3797
imp 276 3798
imp 893 3799
all 3800
all 3801
all 3802
imp 3803 975
imp 3804 89
imp 3805 89
imp 253 3806
imp 3807 89
imp 3808 89
imp 237 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
v n27
* 17 3829
* 3761 5
+ 3830 3831
s 3832
+ 3833 1
= 3834 302
imp 3835 89
all 3836
imp 3837 89
+ 307 3832
= 267 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 3838 3844
imp 3845 89
* 5 3829
+ 17 3847
s 3848
+ 3849 1
= 3850 321
imp 3851 89
all 3852
imp 3853 89
+ 326 3848
= 283 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 3854 3860
imp 3861 89
imp 3862 89
imp 3846 3863
imp 3864 89
imp 292 3865
imp 276 3866
imp 893 3867
all 3868
all 3869
all 3870
imp 3871 975
imp 3872 89
imp 3873 89
imp 253 3874
imp 3875 89
imp 3876 89
imp 237 3877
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
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
v n28
* 17 3898
+ 3899 897
s 3900
+ 3901 1
= 3902 302
imp 3903 89
all 3904
imp 3905 89
+ 307 3900
= 267 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 3906 3912
imp 3913 89
* 5 3898
+ 17 3915
s 3916
+ 3917 1
= 3918 321
imp 3919 89
all 3920
imp 3921 89
+ 326 3916
= 283 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
imp 3922 3928
imp 3929 89
imp 3930 89
imp 3914 3931
imp 3932 89
imp 292 3933
imp 276 3934
imp 893 3935
all 3936
all 3937
all 3938
imp 3939 975
imp 3940 89
imp 3941 89
imp 253 3942
imp 3943 89
imp 3944 89
imp 237 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
all 3965
spec 1082 2022 3459
spec 3966 1479 3967
spec 3897 1 3968
= 1424 260
imp 3970 89
all 3971
imp 3972 89
= 1411 267
imp 3974 89
all 3975
imp 3976 89
+ 295 283
s 3978
+ 3979 1
+ 267 283
= 3980 3981
imp 3982 89
all 3983
imp 3984 89
+ 293 5
s 3986
+ 3987 1
+ 295 5
= 3988 3989
imp 3990 89
all 3991
imp 3992 89
= 2331 295
imp 3994 89
all 3995
imp 3996 89
imp 3993 3997
+ 889 5
s 3999
+ 4000 1
= 4001 18
imp 4002 89
all 4003
imp 4004 89
= 2314 17
imp 4006 89
all 4007
imp 4008 89
imp 4005 4009
all 4010
spec 1096 267 3459
spec 4011 260 4012
spec 3998 132 4013
+ 293 260
s 4015
+ 4016 1
= 4017 5
imp 4018 89
all 4019
imp 4020 89
+ 267 5
+ 260 132
+ 295 17
= 4024 1
= 1 3981
= 293 0
= 260 896
imp 4027 4028
= 238 889
imp 4030 89
all 4031
imp 4032 89
= 1424 889
imp 4034 89
all 4035
imp 4036 89
* 889 1
+ 4038 267
= 4039 894
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 4037 4044
imp 4045 89
imp 4033 4046
imp 4047 89
imp 4029 4048
imp 4049 89
imp 1545 3799
all 4051
all 4052
all 4053
= 2331 1551
imp 4055 89
all 4056
imp 4057 89
+ 1556 293
= 132 4059
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
imp 4058 4064
imp 4065 89
= 1411 1566
imp 4067 89
all 4068
imp 4069 89
+ 1571 295
= 17 4071
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 4070 4076
imp 4077 89
imp 4078 89
imp 4066 4079
imp 4080 89
imp 4081 89
imp 4054 4082
imp 4083 89
imp 4084 89
imp 253 4085
imp 4086 89
imp 4087 89
imp 237 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
= 255 3465
imp 4103 89
all 4104
imp 4105 89
imp 4106 3799
all 4107
all 4108
all 4109
s 2022
+ 4111 1
s 3154
* 4113 117
s 4114
= 4112 4115
imp 4116 89
all 4117
imp 4118 89
* 1 4115
+ 4120 2022
= 132 4121
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 4119 4126
imp 4127 89
* 4113 5
s 4129
= 3743 4130
imp 4131 89
all 4132
imp 4133 89
* 1 4130
+ 4135 1479
= 17 4136
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
imp 4134 4141
imp 4142 89
imp 4143 89
imp 4128 4144
imp 4145 89
imp 4146 89
imp 4110 4147
imp 4148 89
imp 4149 89
imp 253 4150
imp 4151 89
imp 4152 89
imp 237 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
= 255 3467
imp 4168 89
all 4169
imp 4170 89
imp 4171 3799
all 4172
all 4173
all 4174
s 2676
* 4176 117
s 4177
= 3679 4178
imp 4179 89
all 4180
imp 4181 89
* 1 4178
+ 4183 1150
= 132 4184
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 4182 4189
imp 4190 89
+ 2442 1
* 4176 5
s 4193
= 4192 4194
imp 4195 89
all 4196
imp 4197 89
* 1 4194
+ 4199 1152
= 17 4200
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 4198 4205
imp 4206 89
imp 4207 89
imp 4191 4208
imp 4209 89
imp 4210 89
imp 4175 4211
imp 4212 89
imp 4213 89
imp 253 4214
imp 4215 89
imp 4216 89
imp 237 4217
imp 4218 89
imp 4219 89
all 4220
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
+ 283 1479
* 221 1150
= 4232 4233
= 3743 2022
imp 4235 89
all 4236
imp 4237 89
* 2271 2271
+ 2020 51
= 4239 4240
= 222 2676
imp 4242 89
all 4243
imp 4244 89
= 222 3154
imp 4246 89
all 4247
imp 4248 89
* 2676 2676
+ 2271 51
= 4250 4251
= 4112 2020
imp 4253 89
all 4254
imp 4255 89
+ 260 2022
* 221 1479
= 4257 4258
imp 4106 3867
all 4260
all 4261
all 4262
= 3743 4115
imp 4264 89
all 4265
imp 4266 89
+ 4120 1479
= 132 4268
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 4267 4273
imp 4274 89
= 3679 4130
imp 4276 89
all 4277
imp 4278 89
+ 4135 1150
= 17 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 4279 4285
imp 4286 89
imp 4287 89
imp 4275 4288
imp 4289 89
imp 4290 89
imp 4263 4291
imp 4292 89
imp 4293 89
imp 253 4294
imp 4295 89
imp 4296 89
imp 237 4297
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
imp 4308 89
all 4309
imp 4310 89
= 255 3534
imp 4312 89
all 4313
imp 4314 89
imp 4315 3867
all 4316
all 4317
all 4318
s 2020
+ 4320 1
v n21
s 4322
* 4323 117
s 4324
= 4321 4325
imp 4326 89
all 4327
imp 4328 89
* 1 4325
+ 4330 2020
= 132 4331
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 4329 4336
imp 4337 89
* 4323 5
s 4339
= 4112 4340
imp 4341 89
all 4342
imp 4343 89
* 1 4340
+ 4345 2022
= 17 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
imp 4344 4351
imp 4352 89
imp 4353 89
imp 4338 4354
imp 4355 89
imp 4356 89
imp 4319 4357
imp 4358 89
imp 4359 89
imp 253 4360
imp 4361 89
imp 4362 89
imp 237 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 2270 3867
all 4378
all 4379
all 4380
imp 4381 2350
imp 4382 89
imp 4383 89
imp 253 4384
imp 4385 89
imp 4386 89
imp 237 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
= 1 894
imp 3427 4402
= 238 896
imp 4404 89
all 4405
imp 4406 89
= 7 896
imp 4408 89
all 4409
imp 4410 89
* 896 1
+ 4412 5
= 4413 1152
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4411 4418
imp 4419 89
imp 4407 4420
imp 4421 89
imp 4403 4422
imp 4423 89
+ 1 283
= 4425 889
imp 4424 4426
imp 4401 4427
imp 4377 4428
imp 4311 4429
imp 4259 4430
imp 4256 4431
imp 4252 4432
imp 4249 4433
= 222 4322
imp 4435 89
all 4436
imp 4437 89
* 3154 3154
+ 2676 51
= 4439 4440
= 4321 2271
imp 4442 89
all 4443
imp 4444 89
+ 267 2020
* 221 2022
= 4446 4447
* 3829 5
+ 3899 4449
s 4450
+ 4451 1
= 4452 302
imp 4453 89
all 4454
imp 4455 89
+ 307 4450
= 267 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4456 4462
imp 4463 89
imp 4464 3931
imp 4465 89
imp 292 4466
imp 276 4467
imp 4315 4468
all 4469
all 4470
all 4471
= 4112 4325
imp 4473 89
all 4474
imp 4475 89
+ 4330 2022
= 132 4477
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 4476 4482
imp 4483 89
= 3743 4340
imp 4485 89
all 4486
imp 4487 89
+ 4345 1479
= 17 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4488 4494
imp 4495 89
imp 4496 89
imp 4484 4497
imp 4498 89
imp 4499 89
imp 4472 4500
imp 4501 89
imp 4502 89
imp 253 4503
imp 4504 89
imp 4505 89
imp 237 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
= 255 3603
imp 4521 89
all 4522
imp 4523 89
imp 4524 4468
all 4525
all 4526
all 4527
s 2271
+ 4529 1
s 3467
* 4531 117
s 4532
= 4530 4533
imp 4534 89
all 4535
imp 4536 89
* 1 4533
+ 4538 2271
= 132 4539
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
imp 4537 4544
imp 4545 89
* 4531 5
s 4547
= 4321 4548
imp 4549 89
all 4550
imp 4551 89
* 1 4548
+ 4553 2020
= 17 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 4552 4559
imp 4560 89
imp 4561 89
imp 4546 4562
imp 4563 89
imp 4564 89
imp 4528 4565
imp 4566 89
imp 4567 89
imp 253 4568
imp 4569 89
imp 4570 89
imp 237 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 2374 4468
all 4586
all 4587
all 4588
= 2719 2381
imp 4590 89
all 4591
imp 4592 89
+ 2386 896
= 132 4594
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4593 4599
imp 4600 89
imp 4601 2855
imp 4602 89
imp 4603 89
imp 4589 4604
imp 4605 89
imp 4606 89
imp 253 4607
imp 4608 89
imp 4609 89
imp 237 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
= 896 0
= 1 1152
imp 4625 4626
= 238 894
imp 4628 89
all 4629
imp 4630 89
= 7 894
imp 4632 89
all 4633
imp 4634 89
* 894 1
+ 4636 5
= 4637 1150
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 4635 4642
imp 4643 89
imp 4631 4644
imp 4645 89
imp 4627 4646
imp 4647 89
+ 1 260
= 4649 896
imp 4648 4650
imp 4624 4651
imp 4585 4652
imp 4520 4653
imp 4448 4654
imp 4445 4655
imp 4441 4656
imp 4438 4657
all 4658
= 222 3467
imp 4660 89
all 4661
imp 4662 89
* 4322 4322
+ 3154 51
= 4664 4665
= 4530 2676
imp 4667 89
all 4668
imp 4669 89
+ 295 2271
* 221 2020
= 4671 4672
v n29
* 17 4674
* 3898 5
+ 4675 4676
s 4677
+ 4678 1
= 4679 302
imp 4680 89
all 4681
imp 4682 89
+ 307 4677
= 267 4684
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
imp 4683 4689
imp 4690 89
* 5 4674
+ 17 4692
s 4693
+ 4694 1
= 4695 321
imp 4696 89
all 4697
imp 4698 89
+ 326 4693
= 283 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4699 4705
imp 4706 89
imp 4707 89
imp 4691 4708
imp 4709 89
imp 292 4710
imp 276 4711
imp 4524 4712
all 4713
all 4714
all 4715
= 4321 4533
imp 4717 89
all 4718
imp 4719 89
+ 4538 2020
= 132 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 4720 4726
imp 4727 89
= 4112 4548
imp 4729 89
all 4730
imp 4731 89
+ 4553 2022
= 17 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4732 4738
imp 4739 89
imp 4740 89
imp 4728 4741
imp 4742 89
imp 4743 89
imp 4716 4744
imp 4745 89
imp 4746 89
imp 253 4747
imp 4748 89
imp 4749 89
imp 237 4750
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
imp 4761 89
all 4762
imp 4763 89
= 255 3761
imp 4765 89
all 4766
imp 4767 89
imp 4768 4712
all 4769
all 4770
all 4771
+ 4176 1
s 3465
* 4774 117
s 4775
= 4773 4776
imp 4777 89
all 4778
imp 4779 89
* 1 4776
+ 4781 2676
= 132 4782
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
imp 4780 4787
imp 4788 89
* 4774 5
s 4790
= 4530 4791
imp 4792 89
all 4793
imp 4794 89
* 1 4791
+ 4796 2271
= 17 4797
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
imp 4795 4802
imp 4803 89
imp 4804 89
imp 4789 4805
imp 4806 89
imp 4807 89
imp 4772 4808
imp 4809 89
imp 4810 89
imp 253 4811
imp 4812 89
imp 4813 89
imp 237 4814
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
imp 4825 89
all 4826
imp 4827 89
imp 2437 4712
all 4829
all 4830
all 4831
= 1424 2444
imp 4833 89
all 4834
imp 4835 89
+ 2449 267
= 132 4837
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 4836 4842
imp 4843 89
= 939 2459
imp 4845 89
all 4846
imp 4847 89
+ 2464 260
= 17 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 4848 4854
imp 4855 89
imp 4856 89
imp 4844 4857
imp 4858 89
imp 4859 89
imp 4832 4860
imp 4861 89
imp 4862 89
imp 253 4863
imp 4864 89
imp 4865 89
imp 237 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
= 894 0
= 1 1150
imp 4881 4882
= 238 1152
imp 4884 89
all 4885
imp 4886 89
= 7 1152
imp 4888 89
all 4889
imp 4890 89
* 1152 1
+ 4892 5
= 4893 1479
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
imp 4891 4898
imp 4899 89
imp 4887 4900
imp 4901 89
imp 4883 4902
imp 4903 89
= 42 894
imp 4904 4905
imp 4880 4906
imp 4828 4907
imp 4764 4908
imp 4673 4909
imp 4670 4910
imp 4666 4911
imp 4663 4912
all 4913
all 4914
= 222 3465
imp 4916 89
all 4917
imp 4918 89
* 3467 3467
+ 4322 51
= 4920 4921
= 4773 3154
imp 4923 89
all 4924
imp 4925 89
+ 293 2676
* 221 2271
= 4927 4928
v n30
* 17 4930
* 4674 5
+ 4931 4932
s 4933
+ 4934 1
= 4935 302
imp 4936 89
all 4937
imp 4938 89
+ 307 4933
= 267 4940
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 4939 4945
imp 4946 89
* 5 4930
+ 17 4948
s 4949
+ 4950 1
= 4951 321
imp 4952 89
all 4953
imp 4954 89
+ 326 4949
= 283 4956
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 4955 4961
imp 4962 89
imp 4963 89
imp 4947 4964
imp 4965 89
imp 292 4966
imp 276 4967
imp 4768 4968
all 4969
all 4970
all 4971
= 4530 4776
imp 4973 89
all 4974
imp 4975 89
+ 4781 2271
= 132 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 4976 4982
imp 4983 89
= 4321 4791
imp 4985 89
all 4986
imp 4987 89
+ 4796 2020
= 17 4989
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
imp 4988 4994
imp 4995 89
imp 4996 89
imp 4984 4997
imp 4998 89
imp 4999 89
imp 4972 5000
imp 5001 89
imp 5002 89
imp 253 5003
imp 5004 89
imp 5005 89
imp 237 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
= 255 3829
imp 5021 89
all 5022
imp 5023 89
imp 5024 4968
all 5025
all 5026
all 5027
+ 4113 1
s 3534
* 5030 117
s 5031
= 5029 5032
imp 5033 89
all 5034
imp 5035 89
* 1 5032
+ 5037 3154
= 132 5038
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
imp 5036 5043
imp 5044 89
* 5030 5
s 5046
= 1411 5047
imp 5048 89
all 5049
imp 5050 89
* 1 5047
+ 5052 295
= 17 5053
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
imp 5051 5058
imp 5059 89
imp 5060 89
imp 5045 5061
imp 5062 89
imp 5063 89
imp 5028 5064
imp 5065 89
imp 5066 89
imp 253 5067
imp 5068 89
imp 5069 89
imp 237 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 2675 4968
all 5085
all 5086
all 5087
= 1424 2722
imp 5089 89
all 5090
imp 5091 89
+ 2727 267
= 132 5093
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
imp 5092 5098
imp 5099 89
= 939 2737
imp 5101 89
all 5102
imp 5103 89
+ 2742 260
= 17 5105
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
imp 5104 5110
imp 5111 89
imp 5112 89
imp 5100 5113
imp 5114 89
imp 5115 89
imp 5088 5116
imp 5117 89
imp 5118 89
imp 253 5119
imp 5120 89
imp 5121 89
imp 237 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
= 1152 0
= 1 1479
imp 5137 5138
= 238 1150
imp 5140 89
all 5141
imp 5142 89
= 7 1150
imp 5144 89
all 5145
imp 5146 89
* 1150 1
+ 5148 5
= 5149 2022
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
imp 5147 5154
imp 5155 89
imp 5143 5156
imp 5157 89
imp 5139 5158
imp 5159 89
= 42 1152
imp 5160 5161
imp 5136 5162
imp 5084 5163
imp 5020 5164
imp 4929 5165
imp 4926 5166
imp 4922 5167
imp 4919 5168
all 5169
all 5170
all 5171
= 222 3534
imp 5173 89
all 5174
imp 5175 89
* 3465 3465
+ 3467 51
= 5177 5178
= 5029 4322
imp 5180 89
all 5181
imp 5182 89
+ 889 3154
* 221 2676
= 5184 5185
v n31
* 17 5187
* 4930 5
+ 5188 5189
s 5190
+ 5191 1
= 5192 302
imp 5193 89
all 5194
imp 5195 89
+ 307 5190
= 267 5197
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
imp 5196 5202
imp 5203 89
* 5 5187
+ 17 5205
s 5206
+ 5207 1
= 5208 321
imp 5209 89
all 5210
imp 5211 89
+ 326 5206
= 283 5213
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
imp 5212 5218
imp 5219 89
imp 5220 89
imp 5204 5221
imp 5222 89
imp 292 5223
imp 276 5224
imp 5024 5225
all 5226
all 5227
all 5228
= 4773 5032
imp 5230 89
all 5231
imp 5232 89
+ 5037 2676
= 132 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 5233 5239
imp 5240 89
= 4530 5047
imp 5242 89
all 5243
imp 5244 89
+ 5052 2271
= 17 5246
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
imp 5245 5251
imp 5252 89
imp 5253 89
imp 5241 5254
imp 5255 89
imp 5256 89
imp 5229 5257
imp 5258 89
imp 5259 89
imp 253 5260
imp 5261 89
imp 5262 89
imp 237 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
= 255 3898
imp 5278 89
all 5279
imp 5280 89
imp 5281 5225
all 5282
all 5283
all 5284
s 3603
* 5286 117
s 5287
= 2331 5288
imp 5289 89
all 5290
imp 5291 89
* 1 5288
+ 5293 293
= 132 5294
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
imp 5292 5299
imp 5300 89
* 5286 5
s 5302
= 1411 5303
imp 5304 89
all 5305
imp 5306 89
* 1 5303
+ 5308 295
= 17 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 5307 5314
imp 5315 89
imp 5316 89
imp 5301 5317
imp 5318 89
imp 5319 89
imp 5285 5320
imp 5321 89
imp 5322 89
imp 253 5323
imp 5324 89
imp 5325 89
imp 237 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 3153 5225
all 5341
all 5342
all 5343
= 1424 3200
imp 5345 89
all 5346
imp 5347 89
+ 3205 267
= 132 5349
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
imp 5348 5354
imp 5355 89
= 939 3215
imp 5357 89
all 5358
imp 5359 89
+ 3220 260
= 17 5361
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
imp 5360 5366
imp 5367 89
imp 5368 89
imp 5356 5369
imp 5370 89
imp 5371 89
imp 5344 5372
imp 5373 89
imp 5374 89
imp 253 5375
imp 5376 89
imp 5377 89
imp 237 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
= 1150 0
imp 5393 2880
= 238 1479
imp 5395 89
all 5396
imp 5397 89
= 7 1479
imp 5399 89
all 5400
imp 5401 89
* 1479 1
+ 5403 5
= 5404 283
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 5402 5409
imp 5410 89
imp 5398 5411
imp 5412 89
imp 5394 5413
imp 5414 89
= 42 1150
imp 5415 5416
imp 5392 5417
imp 5340 5418
imp 5277 5419
imp 5186 5420
imp 5183 5421
imp 5179 5422
imp 5176 5423
all 5424
all 5425
all 5426
all 5427
= 222 3603
imp 5429 89
all 5430
imp 5431 89
* 3534 3534
+ 3465 51
= 5433 5434
+ 4323 1
= 5436 3467
imp 5437 89
all 5438
imp 5439 89
+ 896 4322
* 221 3154
= 5441 5442
v n32
* 17 5444
* 5187 5
+ 5445 5446
s 5447
+ 5448 1
= 5449 302
imp 5450 89
all 5451
imp 5452 89
+ 307 5447
= 267 5454
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
imp 5453 5459
imp 5460 89
* 5 5444
+ 17 5462
s 5463
+ 5464 1
= 5465 321
imp 5466 89
all 5467
imp 5468 89
+ 326 5463
= 283 5470
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
imp 5469 5475
imp 5476 89
imp 5477 89
imp 5461 5478
imp 5479 89
imp 292 5480
imp 276 5481
imp 5281 5482
all 5483
all 5484
all 5485
= 5029 5288
imp 5487 89
all 5488
imp 5489 89
+ 5293 3154
= 132 5491
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 5490 5496
imp 5497 89
= 2314 5303
imp 5499 89
all 5500
imp 5501 89
+ 5308 889
= 17 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 5502 5508
imp 5509 89
imp 5510 89
imp 5498 5511
imp 5512 89
imp 5513 89
imp 5486 5514
imp 5515 89
imp 5516 89
imp 253 5517
imp 5518 89
imp 5519 89
imp 237 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
= 255 4674
imp 5535 89
all 5536
imp 5537 89
imp 5538 5482
all 5539
all 5540
all 5541
s 3761
* 5543 117
s 5544
= 2331 5545
imp 5546 89
all 5547
imp 5548 89
* 1 5545
+ 5550 293
= 132 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5549 5556
imp 5557 89
* 5543 5
s 5559
= 1411 5560
imp 5561 89
all 5562
imp 5563 89
* 1 5560
+ 5565 295
= 17 5566
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 5564 5571
imp 5572 89
imp 5573 89
imp 5558 5574
imp 5575 89
imp 5576 89
imp 5542 5577
imp 5578 89
imp 5579 89
imp 253 5580
imp 5581 89
imp 5582 89
imp 237 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
= 255 2676
imp 5598 89
all 5599
imp 5600 89
imp 5601 5482
all 5602
all 5603
all 5604
* 4111 117
s 5606
= 1424 5607
imp 5608 89
all 5609
imp 5610 89
* 1 5607
+ 5612 267
= 132 5613
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 5611 5618
imp 5619 89
* 4111 5
s 5621
= 939 5622
imp 5623 89
all 5624
imp 5625 89
* 1 5622
+ 5627 260
= 17 5628
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
imp 5626 5633
imp 5634 89
imp 5635 89
imp 5620 5636
imp 5637 89
imp 5638 89
imp 5605 5639
imp 5640 89
imp 5641 89
imp 253 5642
imp 5643 89
imp 5644 89
imp 237 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
= 1479 0
imp 5660 2880
= 238 2022
imp 5662 89
all 5663
imp 5664 89
= 7 2022
imp 5666 89
all 5667
imp 5668 89
* 2022 1
+ 5670 5
= 5671 283
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 5669 5676
imp 5677 89
imp 5665 5678
imp 5679 89
imp 5661 5680
imp 5681 89
= 42 1479
imp 5682 5683
imp 5659 5684
imp 5597 5685
imp 5534 5686
imp 5443 5687
imp 5440 5688
imp 5435 5689
imp 5432 5690
all 5691
all 5692
all 5693
all 5694
all 5695
= 222 3761
imp 5697 89
all 5698
imp 5699 89
* 3603 3603
+ 3534 51
= 5701 5702
+ 4531 1
= 5704 3465
imp 5705 89
all 5706
imp 5707 89
+ 894 3467
* 221 4322
= 5709 5710
v n33
* 17 5712
* 5444 5
+ 5713 5714
s 5715
+ 5716 1
= 5717 302
imp 5718 89
all 5719
imp 5720 89
+ 307 5715
= 267 5722
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 5721 5727
imp 5728 89
* 5 5712
+ 17 5730
s 5731
+ 5732 1
= 5733 321
imp 5734 89
all 5735
imp 5736 89
+ 326 5731
= 283 5738
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
imp 5737 5743
imp 5744 89
imp 5745 89
imp 5729 5746
imp 5747 89
imp 292 5748
imp 276 5749
imp 5538 5750
all 5751
all 5752
all 5753
= 2719 5545
imp 5755 89
all 5756
imp 5757 89
+ 5550 896
= 132 5759
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
imp 5758 5764
imp 5765 89
= 2314 5560
imp 5767 89
all 5768
imp 5769 89
+ 5565 889
= 17 5771
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
imp 5770 5776
imp 5777 89
imp 5778 89
imp 5766 5779
imp 5780 89
imp 5781 89
imp 5754 5782
imp 5783 89
imp 5784 89
imp 253 5785
imp 5786 89
imp 5787 89
imp 237 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
= 255 4930
imp 5803 89
all 5804
imp 5805 89
imp 5806 5750
all 5807
all 5808
all 5809
s 3829
* 5811 117
s 5812
= 2331 5813
imp 5814 89
all 5815
imp 5816 89
* 1 5813
+ 5818 293
= 132 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 5817 5824
imp 5825 89
* 5811 5
s 5827
= 1411 5828
imp 5829 89
all 5830
imp 5831 89
* 1 5828
+ 5833 295
= 17 5834
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 5832 5839
imp 5840 89
imp 5841 89
imp 5826 5842
imp 5843 89
imp 5844 89
imp 5810 5845
imp 5846 89
imp 5847 89
imp 253 5848
imp 5849 89
imp 5850 89
imp 237 5851
imp 5852 89
imp 5853 89
all 5854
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
= 255 3154
imp 5866 89
all 5867
imp 5868 89
imp 5869 5750
all 5870
all 5871
all 5872
* 4320 117
s 5874
= 1424 5875
imp 5876 89
all 5877
imp 5878 89
* 1 5875
+ 5880 267
= 132 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5879 5886
imp 5887 89
* 4320 5
s 5889
= 939 5890
imp 5891 89
all 5892
imp 5893 89
* 1 5890
+ 5895 260
= 17 5896
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 5894 5901
imp 5902 89
imp 5903 89
imp 5888 5904
imp 5905 89
imp 5906 89
imp 5873 5907
imp 5908 89
imp 5909 89
imp 253 5910
imp 5911 89
imp 5912 89
imp 237 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5927 2903
imp 5865 5928
imp 5802 5929
imp 5711 5930
imp 5708 5931
imp 5703 5932
imp 5700 5933
all 5934
all 5935
all 5936
all 5937
all 5938
all 5939
= 222 3829
imp 5941 89
all 5942
imp 5943 89
* 3761 3761
+ 3603 51
= 5945 5946
+ 4774 1
= 5948 3534
imp 5949 89
all 5950
imp 5951 89
+ 267 3465
* 221 3467
= 5953 5954
v n34
* 17 5956
* 5712 5
+ 5957 5958
s 5959
+ 5960 1
= 5961 302
imp 5962 89
all 5963
imp 5964 89
+ 307 5959
= 267 5966
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
imp 5965 5971
imp 5972 89
* 5 5956
+ 17 5974
s 5975
+ 5976 1
= 5977 321
imp 5978 89
all 5979
imp 5980 89
+ 326 5975
= 283 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5981 5987
imp 5988 89
imp 5989 89
imp 5973 5990
imp 5991 89
imp 292 5992
imp 276 5993
imp 5806 5994
all 5995
all 5996
all 5997
= 2719 5813
imp 5999 89
all 6000
imp 6001 89
+ 5818 896
= 132 6003
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6002 6008
imp 6009 89
= 2314 5828
imp 6011 89
all 6012
imp 6013 89
+ 5833 889
= 17 6015
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
imp 6014 6020
imp 6021 89
imp 6022 89
imp 6010 6023
imp 6024 89
imp 6025 89
imp 5998 6026
imp 6027 89
imp 6028 89
imp 253 6029
imp 6030 89
imp 6031 89
imp 237 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
= 255 5187
imp 6047 89
all 6048
imp 6049 89
imp 6050 5994
all 6051
all 6052
all 6053
s 3898
* 6055 117
s 6056
= 2331 6057
imp 6058 89
all 6059
imp 6060 89
* 1 6057
+ 6062 293
= 132 6063
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 6061 6068
imp 6069 89
* 6055 5
s 6071
= 1411 6072
imp 6073 89
all 6074
imp 6075 89
* 1 6072
+ 6077 295
= 17 6078
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 6076 6083
imp 6084 89
imp 6085 89
imp 6070 6086
imp 6087 89
imp 6088 89
imp 6054 6089
imp 6090 89
imp 6091 89
imp 253 6092
imp 6093 89
imp 6094 89
imp 237 6095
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
imp 6106 89
all 6107
imp 6108 89
imp 2374 5994
all 6110
all 6111
all 6112
imp 6113 2858
imp 6114 89
imp 6115 89
imp 253 6116
imp 6117 89
imp 6118 89
imp 237 6119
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
imp 6130 89
all 6131
imp 6132 89
imp 6133 2903
imp 6109 6134
imp 6046 6135
imp 5955 6136
imp 5952 6137
imp 5947 6138
imp 5944 6139
all 6140
all 6141
all 6142
all 6143
all 6144
all 6145
all 6146
= 222 3898
imp 6148 89
all 6149
imp 6150 89
* 3829 3829
+ 3761 51
= 6152 6153
+ 5030 1
= 6155 293
imp 6156 89
all 6157
imp 6158 89
* 221 3465
= 2670 6160
v n35
* 17 6162
* 5956 5
+ 6163 6164
s 6165
+ 6166 1
= 6167 302
imp 6168 89
all 6169
imp 6170 89
+ 307 6165
= 267 6172
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 6171 6177
imp 6178 89
* 5 6162
+ 17 6180
s 6181
+ 6182 1
= 6183 321
imp 6184 89
all 6185
imp 6186 89
+ 326 6181
= 283 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
imp 6187 6193
imp 6194 89
imp 6195 89
imp 6179 6196
imp 6197 89
imp 292 6198
imp 276 6199
imp 6050 6200
all 6201
all 6202
all 6203
= 2719 6057
imp 6205 89
all 6206
imp 6207 89
+ 6062 896
= 132 6209
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 6208 6214
imp 6215 89
= 2314 6072
imp 6217 89
all 6218
imp 6219 89
+ 6077 889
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
imp 6204 6232
imp 6233 89
imp 6234 89
imp 253 6235
imp 6236 89
imp 6237 89
imp 237 6238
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
imp 2437 6200
all 6253
all 6254
all 6255
imp 6256 2806
imp 6257 89
imp 6258 89
imp 253 6259
imp 6260 89
imp 6261 89
imp 237 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 2374 6200
all 6277
all 6278
all 6279
imp 6280 2858
imp 6281 89
imp 6282 89
imp 253 6283
imp 6284 89
imp 6285 89
imp 237 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 6300 2903
imp 6276 6301
imp 6252 6302
imp 6161 6303
imp 6159 6304
imp 6154 6305
imp 6151 6306
all 6307
all 6308
all 6309
all 6310
all 6311
all 6312
all 6313
all 6314
= 222 4674
imp 6316 89
all 6317
imp 6318 89
* 3898 3898
+ 3829 51
= 6320 6321
v n36
* 17 6323
* 6162 5
+ 6324 6325
s 6326
+ 6327 1
= 6328 302
imp 6329 89
all 6330
imp 6331 89
+ 307 6326
= 267 6333
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 6332 6338
imp 6339 89
* 5 6323
+ 17 6341
s 6342
+ 6343 1
= 6344 321
imp 6345 89
all 6346
imp 6347 89
+ 326 6342
= 283 6349
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
imp 6348 6354
imp 6355 89
imp 6356 89
imp 6340 6357
imp 6358 89
imp 292 6359
imp 276 6360
imp 2675 6361
all 6362
all 6363
all 6364
imp 6365 2754
imp 6366 89
imp 6367 89
imp 253 6368
imp 6369 89
imp 6370 89
imp 237 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 2437 6361
all 6386
all 6387
all 6388
imp 6389 2806
imp 6390 89
imp 6391 89
imp 253 6392
imp 6393 89
imp 6394 89
imp 237 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 2374 6361
all 6410
all 6411
all 6412
imp 6413 2858
imp 6414 89
imp 6415 89
imp 253 6416
imp 6417 89
imp 6418 89
imp 237 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 2903
imp 6409 6434
imp 6385 6435
imp 2671 6436
imp 2669 6437
imp 6322 6438
imp 6319 6439
all 6440
all 6441
all 6442
all 6443
all 6444
all 6445
all 6446
all 6447
all 6448
= 222 4930
imp 6450 89
all 6451
imp 6452 89
* 4674 4674
= 6454 2664
v n37
* 17 6456
+ 6457 2678
s 6458
+ 6459 1
= 6460 302
imp 6461 89
all 6462
imp 6463 89
+ 307 6458
= 267 6465
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 6464 6470
imp 6471 89
* 5 6456
+ 17 6473
s 6474
+ 6475 1
= 6476 321
imp 6477 89
all 6478
imp 6479 89
+ 326 6474
= 283 6481
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 6480 6486
imp 6487 89
imp 6488 89
imp 6472 6489
imp 6490 89
imp 292 6491
imp 276 6492
imp 2675 6493
all 6494
all 6495
all 6496
imp 6497 2754
imp 6498 89
imp 6499 89
imp 253 6500
imp 6501 89
imp 6502 89
imp 237 6503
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
imp 6514 89
all 6515
imp 6516 89
imp 2437 6493
all 6518
all 6519
all 6520
imp 6521 2806
imp 6522 89
imp 6523 89
imp 253 6524
imp 6525 89
imp 6526 89
imp 237 6527
imp 6528 89
imp 6529 89
all 6530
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
imp 2374 6493
all 6542
all 6543
all 6544
imp 6545 2858
imp 6546 89
imp 6547 89
imp 253 6548
imp 6549 89
imp 6550 89
imp 237 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 6565 2903
imp 6541 6566
imp 6517 6567
imp 2671 6568
imp 2669 6569
imp 6455 6570
imp 6453 6571
all 6572
all 6573
all 6574
all 6575
all 6576
all 6577
all 6578
all 6579
all 6580
all 6581
spec 2921 2271 3459
spec 6582 2020 6583
spec 6449 1150 6584
spec 6315 1479 6585
spec 6147 283 6586
spec 5940 293 6587
spec 5696 295 6588
spec 5428 896 6589
spec 5172 889 6590
spec 4915 132 6591
spec 4659 117 6592
spec 4434 260 6593
mp 4245 6594 3459
mp 4241 6595 3459
= 1150 1479
imp 6597 89
= 3700 2022
imp 6599 89
all 6600
imp 6601 89
= 1479 1
imp 6603 89
= 4112 5
imp 6605 89
all 6606
imp 6607 89
imp 6604 6608
imp 3724 6609
spec 215 1150 3459
spec 6610 1479 6611
= 4112 1479
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
= 4321 5
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
= 8 2020
imp 6623 89
all 6624
imp 6625 89
imp 6622 6626
spec 2925 1479 3459
spec 6627 1150 6628
mp 6617 6629 3459
mp 6602 6612 6630
= 1479 1150
refl 1150
law 6633
subst 5138 1150 1479 3459 6634
mp 6632 3459 6635
intro 6636
mp 6598 6631 6637
mp 4238 6596 6638
= 4257 1
+ 1479 283
+ 2022 260
= 1 6642
+ 1 2022
= 3716 6644
spec 15 1479 3459
spec 6645 283 6646
refl 6641
law 6648
subst 6643 6641 4232 6647 6649
subst 6640 6641 4233 3459 6650
mp 4234 6639 6651
mp 4231 6652 3459
mp 4167 6653 3459
mp 4102 6654 3459
mp 4050 6655 3459
refl 4023
law 6657
subst 4026 4023 293 6656 6658
= 267 1152
imp 4027 6660
= 1411 889
imp 6662 89
all 6663
imp 6664 89
+ 4038 295
= 6666 1150
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
imp 6665 6671
imp 6672 89
imp 4033 6673
imp 6674 89
imp 6661 6675
imp 6676 89
imp 4315 3799
all 6678
all 6679
all 6680
= 4530 4325
imp 6682 89
all 6683
imp 6684 89
+ 4330 2271
= 132 6686
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
imp 6685 6691
imp 6692 89
= 4321 4340
imp 6694 89
all 6695
imp 6696 89
+ 4345 2020
= 17 6698
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
imp 6697 6703
imp 6704 89
imp 6705 89
imp 6693 6706
imp 6707 89
imp 6708 89
imp 6681 6709
imp 6710 89
imp 6711 89
imp 253 6712
imp 6713 89
imp 6714 89
imp 237 6715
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
+ 17 2022
= 6730 4233
= 3743 2020
imp 6732 89
all 6733
imp 6734 89
= 4112 2271
imp 6736 89
all 6737
imp 6738 89
+ 117 2020
= 6740 4258
imp 4524 3867
all 6742
all 6743
all 6744
= 4773 4533
imp 6746 89
all 6747
imp 6748 89
+ 4538 2676
= 132 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6749 6755
imp 6756 89
= 4530 4548
imp 6758 89
all 6759
imp 6760 89
+ 4553 2271
= 17 6762
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
imp 6761 6767
imp 6768 89
imp 6769 89
imp 6757 6770
imp 6771 89
imp 6772 89
imp 6745 6773
imp 6774 89
imp 6775 89
imp 253 6776
imp 6777 89
imp 6778 89
imp 237 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
= 255 896
imp 6794 89
all 6795
imp 6796 89
imp 6797 3867
all 6798
all 6799
all 6800
* 1410 117
s 6802
= 1424 6803
imp 6804 89
all 6805
imp 6806 89
* 1 6803
+ 6808 267
= 132 6809
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 6807 6814
imp 6815 89
* 1410 5
s 6817
= 939 6818
imp 6819 89
all 6820
imp 6821 89
* 1 6818
+ 6823 260
= 17 6824
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
imp 6822 6829
imp 6830 89
imp 6831 89
imp 6816 6832
imp 6833 89
imp 6834 89
imp 6801 6835
imp 6836 89
imp 6837 89
imp 253 6838
imp 6839 89
imp 6840 89
imp 237 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 3427 4882
= 4413 1479
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 4411 6861
imp 6862 89
imp 4407 6863
imp 6864 89
imp 6856 6865
imp 6866 89
= 42 889
imp 6867 6868
imp 6855 6869
imp 6793 6870
imp 4311 6871
imp 6741 6872
imp 6739 6873
imp 4252 6874
imp 4249 6875
= 4321 2676
imp 6877 89
all 6878
imp 6879 89
+ 132 2271
= 6881 4447
imp 4768 4468
all 6883
all 6884
all 6885
= 5029 4776
imp 6887 89
all 6888
imp 6889 89
+ 4781 3154
= 132 6891
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 6890 6896
imp 6897 89
= 4773 4791
imp 6899 89
all 6900
imp 6901 89
+ 4796 2676
= 17 6903
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
imp 6902 6908
imp 6909 89
imp 6910 89
imp 6898 6911
imp 6912 89
imp 6913 89
imp 6886 6914
imp 6915 89
imp 6916 89
imp 253 6917
imp 6918 89
imp 6919 89
imp 237 6920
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
imp 6931 89
all 6932
imp 6933 89
imp 1149 4468
all 6935
all 6936
all 6937
= 939 1211
imp 6939 89
all 6940
imp 6941 89
+ 1216 260
= 17 6943
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 6942 6948
imp 6949 89
imp 6950 89
imp 1423 6951
imp 6952 89
imp 6953 89
imp 6938 6954
imp 6955 89
imp 6956 89
imp 253 6957
imp 6958 89
imp 6959 89
imp 237 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 4625 5138
= 4637 2022
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 4635 6980
imp 6981 89
imp 4631 6982
imp 6983 89
imp 6975 6984
imp 6985 89
+ 1 117
= 6987 896
imp 6986 6988
imp 6974 6989
imp 6934 6990
imp 4520 6991
imp 6882 6992
imp 6880 6993
imp 4441 6994
imp 4438 6995
all 6996
= 4530 3154
imp 6998 89
all 6999
imp 7000 89
+ 283 2676
= 7002 4672
imp 5024 4712
all 7004
all 7005
all 7006
= 5436 5032
imp 7008 89
all 7009
imp 7010 89
+ 5037 4322
= 132 7012
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
imp 7011 7017
imp 7018 89
= 5029 5047
imp 7020 89
all 7021
imp 7022 89
+ 5052 3154
= 17 7024
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
imp 7023 7029
imp 7030 89
imp 7031 89
imp 7019 7032
imp 7033 89
imp 7034 89
imp 7007 7035
imp 7036 89
imp 7037 89
imp 253 7038
imp 7039 89
imp 7040 89
imp 237 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 1545 4712
all 7056
all 7057
all 7058
= 1424 1551
imp 7060 89
all 7061
imp 7062 89
+ 1556 267
= 132 7064
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 7063 7069
imp 7070 89
= 939 1566
imp 7072 89
all 7073
imp 7074 89
+ 1571 260
= 17 7076
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
imp 7075 7081
imp 7082 89
imp 7083 89
imp 7071 7084
imp 7085 89
imp 7086 89
imp 7059 7087
imp 7088 89
imp 7089 89
imp 253 7090
imp 7091 89
imp 7092 89
imp 237 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
= 1 2022
imp 4881 7108
= 4893 2020
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 4891 7114
imp 7115 89
imp 4887 7116
imp 7117 89
imp 7109 7118
imp 7119 89
imp 7120 4905
imp 7107 7121
imp 7055 7122
imp 4764 7123
imp 7003 7124
imp 7001 7125
imp 4666 7126
imp 4663 7127
all 7128
all 7129
= 4773 4322
imp 7131 89
all 7132
imp 7133 89
+ 260 3154
= 7135 4928
imp 5281 4968
all 7137
all 7138
all 7139
= 5704 5288
imp 7141 89
all 7142
imp 7143 89
+ 5293 3467
= 132 7145
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
imp 7144 7150
imp 7151 89
imp 7152 5317
imp 7153 89
imp 7154 89
imp 7140 7155
imp 7156 89
imp 7157 89
imp 253 7158
imp 7159 89
imp 7160 89
imp 237 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 2270 4968
all 7176
all 7177
all 7178
= 1424 2317
imp 7180 89
all 7181
imp 7182 89
+ 2322 267
= 132 7184
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 7183 7189
imp 7190 89
= 939 2333
imp 7192 89
all 7193
imp 7194 89
+ 2338 260
= 17 7196
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 7195 7201
imp 7202 89
imp 7203 89
imp 7191 7204
imp 7205 89
imp 7206 89
imp 7179 7207
imp 7208 89
imp 7209 89
imp 253 7210
imp 7211 89
imp 7212 89
imp 237 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
= 1 2020
imp 5137 7228
= 5149 2271
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 5147 7234
imp 7235 89
imp 5143 7236
imp 7237 89
imp 7229 7238
imp 7239 89
imp 7240 5161
imp 7227 7241
imp 7175 7242
imp 5020 7243
imp 7136 7244
imp 7134 7245
imp 4922 7246
imp 4919 7247
all 7248
all 7249
all 7250
= 5029 3467
imp 7252 89
all 7253
imp 7254 89
+ 267 4322
= 7256 5185
imp 5538 5225
all 7258
all 7259
all 7260
imp 7261 5577
imp 7262 89
imp 7263 89
imp 253 7264
imp 7265 89
imp 7266 89
imp 237 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 2374 5225
all 7282
all 7283
all 7284
imp 7285 2858
imp 7286 89
imp 7287 89
imp 253 7288
imp 7289 89
imp 7290 89
imp 237 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 5417
imp 7281 7306
imp 5277 7307
imp 7257 7308
imp 7255 7309
imp 5179 7310
imp 5176 7311
all 7312
all 7313
all 7314
all 7315
= 5436 3465
imp 7317 89
all 7318
imp 7319 89
+ 295 3467
= 7321 5442
imp 5806 5482
all 7323
all 7324
all 7325
imp 7326 5845
imp 7327 89
imp 7328 89
imp 253 7329
imp 7330 89
imp 7331 89
imp 237 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 2437 5482
all 7347
all 7348
all 7349
imp 7350 4860
imp 7351 89
imp 7352 89
imp 253 7353
imp 7354 89
imp 7355 89
imp 237 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7370 5684
imp 7346 7371
imp 5534 7372
imp 7322 7373
imp 7320 7374
imp 5435 7375
imp 5432 7376
all 7377
all 7378
all 7379
all 7380
all 7381
= 5704 3534
imp 7383 89
all 7384
imp 7385 89
+ 293 3465
= 7387 5710
imp 6050 5750
all 7389
all 7390
all 7391
imp 7392 6089
imp 7393 89
imp 7394 89
imp 253 7395
imp 7396 89
imp 7397 89
imp 237 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 2675 5750
all 7413
all 7414
all 7415
imp 7416 5116
imp 7417 89
imp 7418 89
imp 253 7419
imp 7420 89
imp 7421 89
imp 237 7422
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
imp 7433 89
all 7434
imp 7435 89
imp 7436 2903
imp 7412 7437
imp 5802 7438
imp 7388 7439
imp 7386 7440
imp 5703 7441
imp 5700 7442
all 7443
all 7444
all 7445
all 7446
all 7447
all 7448
= 5948 3603
imp 7450 89
all 7451
imp 7452 89
+ 267 3534
= 7454 5954
= 255 5444
imp 7456 89
all 7457
imp 7458 89
imp 7459 5994
all 7460
all 7461
all 7462
s 4674
* 7464 117
s 7465
= 2331 7466
imp 7467 89
all 7468
imp 7469 89
* 1 7466
+ 7471 293
= 132 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 7470 7477
imp 7478 89
* 7464 5
s 7480
= 1411 7481
imp 7482 89
all 7483
imp 7484 89
* 1 7481
+ 7486 295
= 17 7487
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
imp 7485 7492
imp 7493 89
imp 7494 89
imp 7479 7495
imp 7496 89
imp 7497 89
imp 7463 7498
imp 7499 89
imp 7500 89
imp 253 7501
imp 7502 89
imp 7503 89
imp 237 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
imp 7518 6134
imp 6046 7519
imp 7455 7520
imp 7453 7521
imp 5947 7522
imp 5944 7523
all 7524
all 7525
all 7526
all 7527
all 7528
all 7529
all 7530
spec 6315 2022 6585
spec 7531 17 7532
spec 7449 293 7533
spec 7382 295 7534
spec 7316 1152 7535
spec 7251 894 7536
spec 7130 5 7537
spec 6997 1 7538
spec 6876 267 7539
mp 4245 7540 3459
mp 4241 7541 3459
= 1150 2022
imp 7543 89
= 3700 2020
imp 7545 89
all 7546
imp 7547 89
spec 6610 2022 6611
= 4321 1479
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
= 4530 5
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
= 8 2271
imp 7560 89
all 7561
imp 7562 89
imp 7559 7563
spec 2925 2022 3459
spec 7564 1150 7565
mp 7554 7566 3459
mp 7548 7549 7567
= 2022 1150
subst 5138 1150 2022 3459 6634
mp 7569 3459 7570
intro 7571
mp 7544 7568 7572
mp 6735 7542 7573
= 6740 1
+ 2022 17
+ 2020 117
= 1 7577
+ 2020 1
+ 1 2020
= 7579 7580
spec 15 2022 3459
spec 7581 17 7582
refl 7576
law 7584
subst 7578 7576 6730 7583 7585
subst 7575 7576 4233 3459 7586
mp 6731 7574 7587
mp 4231 7588 3459
mp 6729 7589 3459
mp 3823 7590 3459
mp 6677 7591 3459
subst 4025 293 4023 6659 7592
+ 293 117
= 7 7594
imp 7595 89
all 7596
imp 7597 89
+ 132 267
+ 267 132
= 1 3978
+ 295 1
+ 1 295
= 7602 7603
spec 15 267 3459
spec 7604 132 7605
refl 7600
law 7607
subst 7601 7600 7599 7606 7608
+ 260 293
s 7610
+ 7611 1
= 7612 5
imp 7613 89
all 7614
imp 7615 89
+ 5 267
= 1 4024
spec 7604 5 7605
refl 4022
law 7620
subst 7618 4022 7617 7619 7621
= 7602 295
imp 7623 89
all 7624
imp 7625 89
= 956 17
imp 7627 89
all 7628
imp 7629 89
= 939 117
imp 7631 89
all 7632
imp 7633 89
+ 293 1
= 7635 5
imp 7636 89
all 7637
imp 7638 89
= 7612 140
imp 7640 89
all 7641
imp 7642 89
imp 7639 7643
imp 7634 7644
= 1424 132
imp 7646 89
all 7647
imp 7648 89
+ 267 17
s 7650
+ 7651 1
+ 132 5
= 7652 7653
imp 7654 89
all 7655
imp 7656 89
imp 113 7657
imp 7649 7658
all 7659
= 1411 117
imp 7661 89
all 7662
imp 7663 89
s 4024
+ 7665 1
= 7666 140
imp 7667 89
all 7668
imp 7669 89
imp 113 7670
imp 7664 7671
all 7672
all 7673
spec 1641 132 3459
spec 7674 5 7675
spec 7660 267 7676
spec 7645 267 7677
= 708 5
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
imp 7630 7683
= 956 6818
imp 7685 89
all 7686
imp 7687 89
+ 6823 283
= 17 7689
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
imp 7688 7694
imp 7695 89
imp 7696 89
imp 6816 7697
imp 7698 89
imp 7699 89
imp 6801 7700
imp 7701 89
imp 7702 89
imp 253 7703
imp 7704 89
imp 7705 89
imp 237 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
= 956 5
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
imp 7634 7725
imp 7726 89
imp 7720 7727
imp 4401 7728
imp 7649 7729
= 1411 283
imp 7731 89
all 7732
imp 7733 89
= 2314 2396
imp 7735 89
all 7736
imp 7737 89
+ 2401 889
= 17 7739
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
imp 7738 7744
imp 7745 89
imp 7746 89
imp 4601 7747
imp 7748 89
imp 7749 89
imp 4589 7750
imp 7751 89
imp 7752 89
imp 253 7753
imp 7754 89
imp 7755 89
imp 237 7756
imp 7757 89
imp 7758 89
all 7759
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
imp 6938 1228
imp 7771 89
imp 7772 89
imp 253 7773
imp 7774 89
imp 7775 89
imp 237 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
= 1424 17
imp 7791 89
all 7792
imp 7793 89
= 939 5
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
imp 7794 7799
imp 7800 89
imp 7790 7801
imp 7770 7802
imp 7734 7803
all 7804
= 2331 260
imp 7806 89
all 7807
imp 7808 89
= 3197 2444
imp 7810 89
all 7811
imp 7812 89
+ 2449 894
= 132 7814
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
imp 7813 7819
imp 7820 89
imp 7821 3333
imp 7822 89
imp 7823 89
imp 4832 7824
imp 7825 89
imp 7826 89
imp 253 7827
imp 7828 89
imp 7829 89
imp 237 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 7059 1583
imp 7845 89
imp 7846 89
imp 253 7847
imp 7848 89
imp 7849 89
imp 237 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
= 1411 17
imp 7865 89
all 7866
imp 7867 89
imp 7868 1612
imp 7869 89
imp 7864 7870
imp 7844 7871
imp 7809 7872
all 7873
all 7874
= 2314 267
imp 7876 89
all 7877
imp 7878 89
= 1411 2722
imp 7880 89
all 7881
imp 7882 89
+ 2727 295
= 132 7884
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
imp 7883 7889
imp 7890 89
= 1424 2737
imp 7892 89
all 7893
imp 7894 89
+ 2742 267
= 17 7896
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
imp 7895 7901
imp 7902 89
imp 7903 89
imp 7891 7904
imp 7905 89
imp 7906 89
imp 5088 7907
imp 7908 89
imp 7909 89
imp 253 7910
imp 7911 89
imp 7912 89
imp 237 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
imp 7179 2600
imp 7928 89
imp 7929 89
imp 253 7930
imp 7931 89
imp 7932 89
imp 237 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
imp 7947 1614
imp 7927 7948
imp 7879 7949
all 7950
all 7951
all 7952
= 956 295
imp 7954 89
all 7955
imp 7956 89
imp 1149 5225
all 7958
all 7959
all 7960
imp 7961 1440
imp 7962 89
imp 7963 89
imp 253 7964
imp 7965 89
imp 7966 89
imp 237 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
= 939 2381
imp 7982 89
all 7983
imp 7984 89
+ 2386 260
= 132 7986
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
imp 7985 7991
imp 7992 89
= 956 2396
imp 7994 89
all 7995
imp 7996 89
+ 2401 283
= 17 7998
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
imp 7997 8003
imp 8004 89
imp 8005 89
imp 7993 8006
imp 8007 89
imp 8008 89
imp 7285 8009
imp 8010 89
imp 8011 89
imp 253 8012
imp 8013 89
imp 8014 89
imp 237 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
imp 8029 1614
imp 7981 8030
imp 7957 8031
all 8032
all 8033
all 8034
all 8035
imp 1149 5482
all 8037
all 8038
all 8039
imp 8040 1440
imp 8041 89
imp 8042 89
imp 253 8043
imp 8044 89
imp 8045 89
imp 237 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 1545 5482
all 8061
all 8062
all 8063
imp 8064 1583
imp 8065 89
imp 8066 89
imp 253 8067
imp 8068 89
imp 8069 89
imp 237 8070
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
imp 8084 1614
imp 8060 8085
imp 1478 8086
all 8087
all 8088
all 8089
all 8090
all 8091
+ 5713 1481
s 8093
+ 8094 1
= 8095 302
imp 8096 89
all 8097
imp 8098 89
+ 307 8093
= 267 8100
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
imp 8099 8105
imp 8106 89
imp 8107 5746
imp 8108 89
imp 292 8109
imp 276 8110
imp 1149 8111
all 8112
all 8113
all 8114
imp 8115 1440
imp 8116 89
imp 8117 89
imp 253 8118
imp 8119 89
imp 8120 89
imp 237 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 1545 8111
all 8136
all 8137
all 8138
imp 8139 1583
imp 8140 89
imp 8141 89
imp 253 8142
imp 8143 89
imp 8144 89
imp 237 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 8159 1614
imp 8135 8160
imp 1478 8161
all 8162
all 8163
all 8164
all 8165
all 8166
all 8167
imp 4249 8168
spec 1625 2271 3459
spec 8169 2020 8170
mp 4245 8171 3459
spec 8092 17 8172
spec 8036 283 8173
spec 7953 132 8174
spec 7875 117 8175
spec 7805 5 8176
spec 7730 1 8177
+ 260 2020
s 8179
+ 8180 1
= 8181 6740
imp 8182 89
all 8183
imp 8184 89
s 4022
+ 8186 1
= 8187 7653
imp 8188 89
all 8189
imp 8190 89
imp 8191 7649
s 3989
+ 8193 1
= 8194 18
imp 8195 89
all 8196
imp 8197 89
imp 8198 7868
all 8199
spec 1096 283 3459
spec 8200 17 8201
spec 8192 2022 8202
+ 267 2271
s 8204
+ 8205 1
= 8206 5
imp 8207 89
all 8208
imp 8209 89
= 6642 1
= 4258 1
subst 7578 7576 4233 3459 7585
subst 8212 7576 6730 7583 8213
subst 8211 4233 6730 8214 3459
subst 6640 6641 6730 8215 6650
= 7 4446
imp 8217 89
all 8218
imp 8219 89
+ 2022 283
+ 283 2022
spec 7581 283 7582
+ 2271 267
s 8224
+ 8225 1
= 8226 5
imp 8227 89
all 8228
imp 8229 89
= 2941 260
imp 8231 89
all 8232
imp 8233 89
= 4321 2022
imp 8235 89
all 8236
imp 8237 89
= 4530 2020
imp 8239 89
all 8240
imp 8241 89
+ 267 1
= 8243 5
imp 8244 89
all 8245
imp 8246 89
+ 2020 5
= 8226 8248
imp 8249 89
all 8250
imp 8251 89
imp 8247 8252
imp 8242 8253
= 4773 2271
imp 8255 89
all 8256
imp 8257 89
+ 2676 17
s 8259
+ 8260 1
+ 2271 5
= 8261 8262
imp 8263 89
all 8264
imp 8265 89
imp 113 8266
imp 8258 8267
all 8268
= 5029 117
imp 8270 89
all 8271
imp 8272 89
+ 3154 17
s 8274
+ 8275 1
= 8276 140
imp 8277 89
all 8278
imp 8279 89
imp 113 8280
imp 8273 8281
all 8282
all 8283
spec 1641 2022 3459
spec 8284 1479 8285
spec 8269 283 8286
spec 8254 283 8287
mp 8238 8288 3459
spec 97 283 3459
mp 8234 8289 8290
subst 8230 6641 4232 6647 8291
subst 8220 8221 8222 8223 8292
subst 8210 4232 6730 8216 8293
mp 8185 8203 8294
mp 7634 8178 8295
mp 4102 8296 3459
mp 3823 8297 3459
mp 7630 3459 3459
intro 8299
intro 8300
mp 7684 8298 8301
intro 8302
dne 8303
mp 7630 7678 8304
spec 97 267 3459
mp 7626 8305 8306
subst 7616 7617 4022 7622 8307
subst 7598 7599 7600 7609 8308
subst 4021 4022 4023 7593 8309
mp 3985 4014 8310
mp 3977 3459 8311
intro 8312
gen 8313
mp 3825 3459 8314
intro 8315
dne 8316
mp 3973 3459 8317
intro 8318
gen 8319
mp 3828 3969 8320
intro 8321
dne 8322
mp 3760 3459 8323
intro 8324
gen 8325
mp 3690 3756 8326
intro 8327
dne 8328
mp 3678 3459 8329
intro 8330
= 132 889
imp 2879 8332
= 956 267
imp 8334 89
all 8335
imp 8336 89
+ 2624 283
= 8338 896
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
imp 8337 8343
imp 8344 89
imp 2885 8345
imp 8346 89
imp 8333 8347
imp 8348 89
= 267 0
= 1 896
imp 8350 8351
= 238 295
imp 8353 89
all 8354
imp 8355 89
= 7 295
imp 8357 89
all 8358
imp 8359 89
* 295 1
+ 8361 5
= 8362 894
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 8360 8367
imp 8368 89
imp 8356 8369
imp 8370 89
imp 8352 8371
imp 8372 89
imp 8373 196
+ 894 296
+ 0 8361
= 8375 8376
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
+ 1152 69
= 8384 2650
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
imp 1831 4402
= 1920 1152
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
imp 530 8397
imp 8398 89
imp 378 8399
imp 8400 89
imp 8392 8401
imp 8402 89
imp 8403 196
all 8404
imp 382 8405
imp 8391 8406
+ 1150 69
= 8408 1945
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 1831 4626
= 1920 1150
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
imp 530 8421
imp 8422 89
imp 378 8423
imp 8424 89
imp 8416 8425
imp 8426 89
imp 8427 1918
all 8428
imp 191 8429
imp 8415 8430
all 8431
spec 1970 889 3459
spec 8432 0 8433
spec 8407 260 8434
* 293 5
+ 17 8436
+ 0 2497
= 8437 8438
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
= 889 260
= 293 283
imp 8447 89
imp 8446 8448
imp 5601 3504
all 8450
all 8451
all 8452
= 2719 5607
imp 8454 89
all 8455
imp 8456 89
+ 5612 896
= 132 8458
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 8457 8463
imp 8464 89
= 2314 5622
imp 8466 89
all 8467
imp 8468 89
+ 5627 889
= 17 8470
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
imp 8469 8475
imp 8476 89
imp 8477 89
imp 8465 8478
imp 8479 89
imp 8480 89
imp 8453 8481
imp 8482 89
imp 8483 89
imp 253 8484
imp 8485 89
imp 8486 89
imp 237 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
= 3743 5607
imp 8502 89
all 8503
imp 8504 89
+ 5612 1479
= 132 8506
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 8505 8511
imp 8512 89
= 3679 5622
imp 8514 89
all 8515
imp 8516 89
+ 5627 1150
= 17 8518
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
imp 8517 8523
imp 8524 89
imp 8525 89
imp 8513 8526
imp 8527 89
imp 8528 89
imp 8453 8529
imp 8530 89
imp 8531 89
imp 253 8532
imp 8533 89
imp 8534 89
imp 237 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 5869 3572
all 8550
all 8551
all 8552
= 4112 5875
imp 8554 89
all 8555
imp 8556 89
+ 5880 2022
= 132 8558
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
imp 8557 8563
imp 8564 89
= 3743 5890
imp 8566 89
all 8567
imp 8568 89
+ 5895 1479
= 17 8570
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
imp 8569 8575
imp 8576 89
imp 8577 89
imp 8565 8578
imp 8579 89
imp 8580 89
imp 8553 8581
imp 8582 89
imp 8583 89
imp 253 8584
imp 8585 89
imp 8586 89
imp 237 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
= 3197 5875
imp 8602 89
all 8603
imp 8604 89
+ 5880 894
= 132 8606
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 8605 8611
imp 8612 89
= 956 5890
imp 8614 89
all 8615
imp 8616 89
+ 5895 283
= 17 8618
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
imp 8617 8623
imp 8624 89
imp 8625 89
imp 8613 8626
imp 8627 89
imp 8628 89
imp 8553 8629
imp 8630 89
imp 8631 89
imp 253 8632
imp 8633 89
imp 8634 89
imp 237 8635
imp 8636 89
imp 8637 89
all 8638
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
= 896 267
= 889 1
imp 8651 89
imp 8650 8652
imp 8653 89
imp 8649 8654
imp 8601 8655
= 255 4322
imp 8657 89
all 8658
imp 8659 89
* 3534 5
+ 3604 8661
s 8662
+ 8663 1
= 8664 302
imp 8665 89
all 8666
imp 8667 89
+ 307 8662
= 267 8669
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
imp 8668 8674
imp 8675 89
imp 8676 3636
imp 8677 89
imp 292 8678
imp 276 8679
imp 8660 8680
all 8681
all 8682
all 8683
* 4529 117
s 8685
= 4321 8686
imp 8687 89
all 8688
imp 8689 89
* 1 8686
+ 8691 2020
= 132 8692
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 8690 8697
imp 8698 89
* 4529 5
s 8700
= 4112 8701
imp 8702 89
all 8703
imp 8704 89
* 1 8701
+ 8706 2022
= 17 8707
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
imp 8705 8712
imp 8713 89
imp 8714 89
imp 8699 8715
imp 8716 89
imp 8717 89
imp 8684 8718
imp 8719 89
imp 8720 89
imp 253 8721
imp 8722 89
imp 8723 89
imp 237 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
= 939 8686
imp 8739 89
all 8740
imp 8741 89
+ 8691 260
= 132 8743
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
imp 8742 8748
imp 8749 89
= 956 8701
imp 8751 89
all 8752
imp 8753 89
+ 8706 283
= 17 8755
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
imp 8754 8760
imp 8761 89
imp 8762 89
imp 8750 8763
imp 8764 89
imp 8765 89
imp 8684 8766
imp 8767 89
imp 8768 89
imp 253 8769
imp 8770 89
imp 8771 89
imp 237 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
= 894 5
= 896 1
imp 8788 89
imp 8787 8789
imp 8790 89
imp 8786 8791
imp 8738 8792
all 8793
= 4530 4178
imp 8795 89
all 8796
imp 8797 89
+ 4183 2271
= 132 8799
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 8798 8804
imp 8805 89
= 1424 4194
imp 8807 89
all 8808
imp 8809 89
+ 4199 267
= 17 8811
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
imp 8810 8816
imp 8817 89
imp 8818 89
imp 8806 8819
imp 8820 89
imp 8821 89
imp 4175 8822
imp 8823 89
imp 8824 89
imp 253 8825
imp 8826 89
imp 8827 89
imp 237 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
= 939 4178
imp 8843 89
all 8844
imp 8845 89
+ 4183 260
= 132 8847
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
imp 8846 8852
imp 8853 89
= 956 4194
imp 8855 89
all 8856
imp 8857 89
+ 4199 283
= 17 8859
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 8858 8864
imp 8865 89
imp 8866 89
imp 8854 8867
imp 8868 89
imp 8869 89
imp 4175 8870
imp 8871 89
imp 8872 89
imp 253 8873
imp 8874 89
imp 8875 89
imp 237 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
= 1152 5
imp 8891 1463
imp 8892 89
imp 8890 8893
imp 8842 8894
all 8895
all 8896
= 1411 4115
imp 8898 89
all 8899
imp 8900 89
+ 4120 295
= 132 8902
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
imp 8901 8907
imp 8908 89
= 1424 4130
imp 8910 89
all 8911
imp 8912 89
+ 4135 267
= 17 8914
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
imp 8913 8919
imp 8920 89
imp 8921 89
imp 8909 8922
imp 8923 89
imp 8924 89
imp 4263 8925
imp 8926 89
imp 8927 89
imp 253 8928
imp 8929 89
imp 8930 89
imp 237 8931
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
= 939 4115
imp 8946 89
all 8947
imp 8948 89
+ 4120 260
= 132 8950
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
imp 8949 8955
imp 8956 89
= 956 4130
imp 8958 89
all 8959
imp 8960 89
+ 4135 283
= 17 8962
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 8961 8967
imp 8968 89
imp 8969 89
imp 8957 8970
imp 8971 89
imp 8972 89
imp 4263 8973
imp 8974 89
imp 8975 89
imp 253 8976
imp 8977 89
imp 8978 89
imp 237 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 8993 1465
imp 8945 8994
all 8995
all 8996
all 8997
imp 6938 1440
imp 8999 89
imp 9000 89
imp 253 9001
imp 9002 89
imp 9003 89
imp 237 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
imp 7790 1465
imp 9018 9019
all 9020
all 9021
all 9022
all 9023
+ 4675 1153
s 9025
+ 9026 1
= 9027 302
imp 9028 89
all 9029
imp 9030 89
+ 307 9025
= 267 9032
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
imp 9031 9037
imp 9038 89
imp 9039 4708
imp 9040 89
imp 292 9041
imp 276 9042
imp 1149 9043
all 9044
all 9045
all 9046
imp 9047 1440
imp 9048 89
imp 9049 89
imp 253 9050
imp 9051 89
imp 9052 89
imp 237 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
imp 9047 1228
imp 9068 89
imp 9069 89
imp 253 9070
imp 9071 89
imp 9072 89
imp 237 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9087 1465
imp 9067 9088
all 9089
all 9090
all 9091
all 9092
all 9093
spec 1473 1479 3459
spec 9094 1150 9095
spec 9024 896 9096
spec 8998 889 9097
spec 8897 293 9098
spec 8794 260 9099
spec 8656 283 9100
= 255 295
imp 9102 89
all 9103
imp 9104 89
imp 9105 3572
all 9106
all 9107
all 9108
* 709 117
s 9110
= 4112 9111
imp 9112 89
all 9113
imp 9114 89
* 1 9111
+ 9116 2022
= 132 9117
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
imp 9115 9122
imp 9123 89
* 709 5
s 9125
= 3743 9126
imp 9127 89
all 9128
imp 9129 89
* 1 9126
+ 9131 1479
= 17 9132
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
imp 9130 9137
imp 9138 89
imp 9139 89
imp 9124 9140
imp 9141 89
imp 9142 89
imp 9109 9143
imp 9144 89
imp 9145 89
imp 253 9146
imp 9147 89
imp 9148 89
imp 237 9149
imp 9150 89
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
all 9161
imp 9162 89
subst 9163 1152 896 3459 3459
mp 8549 9101 9164
mp 8501 9165 3459
mp 8446 3459 3459
intro 9167
intro 9168
mp 8449 9166 9169
intro 9170
dne 9171
refl 889
law 9173
subst 8351 889 260 9172 9174
spec 2657 260 3459
subst 8445 260 889 9175 9176
mp 8383 8435 9177
imp 8649 8356
imp 8786 378
all 9180
imp 3823 378
all 9182
all 9183
= 222 2022
imp 9185 89
all 9186
imp 9187 89
= 222 2020
imp 9189 89
all 9190
imp 9191 89
+ 3830 897
s 9193
+ 9194 1
= 9195 302
imp 9196 89
all 9197
imp 9198 89
+ 307 9193
= 267 9200
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
imp 9199 9205
imp 9206 89
imp 9207 3863
imp 9208 89
imp 292 9209
imp 276 9210
imp 893 9211
all 9212
all 9213
all 9214
imp 9215 975
imp 9216 89
imp 9217 89
imp 253 9218
imp 9219 89
imp 9220 89
imp 237 9221
imp 9222 89
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9235 378
all 9236
all 9237
all 9238
imp 9192 9239
spec 1381 1479 3459
spec 9240 1150 9241
mp 9188 9242 3459
spec 9184 896 9243
spec 9181 260 9244
spec 9179 283 9245
mp 8501 9246 3459
mp 2885 9178 9247
spec 8374 132 9248
mp 8349 9249 3459
refl 132
law 9251
subst 3376 132 0 9250 9252
= 0 117
imp 9254 89
= 2 132
imp 9256 89
all 9257
imp 9258 89
= 0 1
imp 9260 89
imp 9261 382
imp 102 9262
spec 215 0 3459
spec 9263 117 9264
spec 102 117 3459
mp 9259 9265 9266
= 174 17
imp 9268 89
all 9269
imp 9270 89
spec 186 5 3459
= 8243 17
imp 9273 89
all 9274
imp 9275 89
= 174 267
imp 9277 89
all 9278
imp 9279 89
= 7602 5
imp 9281 89
all 9282
imp 9283 89
imp 9284 1611
imp 9105 9285
imp 113 7682
imp 1607 9287
all 9288
spec 130 6 3459
spec 9289 260 9290
spec 9286 5 9291
= 7 260
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
imp 9280 9297
= 708 1152
imp 9299 89
all 9300
imp 9301 89
imp 6797 3572
all 9303
all 9304
all 9305
imp 9306 6835
imp 9307 89
imp 9308 89
imp 253 9309
imp 9310 89
imp 9311 89
imp 237 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
imp 9105 2923
imp 9327 89
imp 8649 9328
imp 9326 9329
imp 9302 9330
= 956 1150
imp 9332 89
all 9333
imp 9334 89
imp 1149 8680
all 9336
all 9337
all 9338
imp 9339 1440
imp 9340 89
imp 9341 89
imp 253 9342
imp 9343 89
imp 9344 89
imp 237 9345
imp 9346 89
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
all 9351
imp 9352 89
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
imp 8786 1614
imp 9359 9360
imp 9335 9361
all 9362
= 939 1479
imp 9364 89
all 9365
imp 9366 89
imp 4066 2970
imp 9368 89
imp 9369 89
imp 4054 9370
imp 9371 89
imp 9372 89
imp 253 9373
imp 9374 89
imp 9375 89
imp 237 9376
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
imp 9387 89
all 9388
imp 9389 89
imp 7630 1612
imp 9391 89
imp 8890 9392
imp 9390 9393
imp 9367 9394
all 9395
all 9396
= 1424 2022
imp 9398 89
all 9399
imp 9400 89
= 1411 2317
imp 9402 89
all 9403
imp 9404 89
+ 2322 295
= 132 9406
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
imp 9405 9411
imp 9412 89
= 1424 2333
imp 9414 89
all 9415
imp 9416 89
+ 2338 267
= 17 9418
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
imp 9417 9423
imp 9424 89
imp 9425 89
imp 9413 9426
imp 9427 89
imp 9428 89
imp 4381 9429
imp 9430 89
imp 9431 89
imp 253 9432
imp 9433 89
imp 9434 89
imp 237 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 8993 1614
imp 9449 9450
imp 9401 9451
all 9452
all 9453
all 9454
= 956 2020
imp 9456 89
all 9457
imp 9458 89
= 939 4325
imp 9460 89
all 9461
imp 9462 89
+ 4330 260
= 132 9464
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
imp 9463 9469
imp 9470 89
= 956 4340
imp 9472 89
all 9473
imp 9474 89
+ 4345 283
= 17 9476
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
imp 9475 9481
imp 9482 89
imp 9483 89
imp 9471 9484
imp 9485 89
imp 9486 89
imp 4472 9487
imp 9488 89
imp 9489 89
imp 253 9490
imp 9491 89
imp 9492 89
imp 237 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9507 1614
imp 9018 9508
imp 9459 9509
all 9510
all 9511
all 9512
all 9513
imp 1149 4712
all 9515
all 9516
all 9517
imp 9518 1440
imp 9519 89
imp 9520 89
imp 253 9521
imp 9522 89
imp 9523 89
imp 237 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 7864 1614
imp 9538 9539
imp 1478 9540
all 9541
all 9542
all 9543
all 9544
all 9545
+ 4931 1481
s 9547
+ 9548 1
= 9549 302
imp 9550 89
all 9551
imp 9552 89
+ 307 9547
= 267 9554
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
imp 9553 9559
imp 9560 89
imp 9561 4964
imp 9562 89
imp 292 9563
imp 276 9564
imp 1149 9565
all 9566
all 9567
all 9568
imp 9569 1440
imp 9570 89
imp 9571 89
imp 253 9572
imp 9573 89
imp 9574 89
imp 237 9575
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
imp 9586 89
all 9587
imp 9588 89
imp 1545 9565
all 9590
all 9591
all 9592
imp 9593 1583
imp 9594 89
imp 9595 89
imp 253 9596
imp 9597 89
imp 9598 89
imp 237 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
imp 9613 1614
imp 9589 9614
imp 1478 9615
all 9616
all 9617
all 9618
all 9619
all 9620
all 9621
imp 9192 9622
spec 1625 1479 3459
spec 9623 1150 9624
mp 9188 9625 3459
spec 9546 896 9626
spec 9514 17 9627
spec 9455 5 9628
spec 9397 1 9629
spec 9363 260 9630
spec 9331 283 9631
+ 17 894
= 9633 3715
= 3197 1152
imp 9635 89
all 9636
imp 9637 89
= 4192 1150
imp 9639 89
all 9640
imp 9641 89
+ 1 1152
= 9643 2176
imp 9644 4891
imp 9642 9645
= 3679 17
imp 9647 89
all 9648
imp 9649 89
* 221 1152
= 13 9651
imp 9652 5147
imp 9650 9653
all 9654
spec 1648 896 3459
spec 9655 894 9656
spec 9646 17 9657
= 896 894
imp 9659 89
+ 894 1
= 9661 1152
imp 9662 89
all 9663
imp 9664 89
= 3691 5
imp 9666 89
all 9667
imp 9668 89
= 894 1
imp 9670 89
= 4192 5
imp 9672 89
all 9673
imp 9674 89
imp 9671 9675
imp 9669 9676
spec 215 896 3459
spec 9677 894 9678
= 4192 894
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
= 3679 5
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
= 8 1150
imp 9690 89
all 9691
imp 9692 89
imp 9689 9693
spec 2925 894 3459
spec 9694 896 9695
mp 9684 9696 3459
mp 9665 9679 9697
= 894 896
refl 896
law 9700
subst 4402 896 894 3459 9701
mp 9699 3459 9702
intro 9703
mp 9660 9698 9704
mp 9638 9658 9705
+ 117 1152
= 9707 1
+ 894 17
+ 1152 117
= 1 9710
= 3691 9643
spec 15 894 3459
spec 9712 17 9713
refl 9709
law 9715
subst 9711 9709 9633 9714 9716
subst 9708 9709 3715 3459 9717
mp 9634 9706 9718
mp 1149 9632 9719
mp 3528 9720 3459
mp 8501 9721 3459
mp 9280 3459 3459
intro 9723
intro 9724
mp 9298 9722 9725
intro 9726
dne 9727
mp 9280 9292 9728
= 260 5
= 267 1
imp 9731 9284
spec 115 260 3459
spec 9732 5 9733
= 117 295
imp 2879 9735
= 708 267
imp 9737 89
all 9738
imp 9739 89
+ 2624 132
= 9741 293
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
imp 9740 9746
imp 9747 89
imp 2885 9748
imp 9749 89
imp 9736 9750
imp 9751 89
imp 5869 3504
all 9753
all 9754
all 9755
= 4192 5875
imp 9757 89
all 9758
imp 9759 89
+ 5880 1152
= 132 9761
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
imp 9760 9766
imp 9767 89
= 3197 5890
imp 9769 89
all 9770
imp 9771 89
+ 5895 894
= 17 9773
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
imp 9772 9778
imp 9779 89
imp 9780 89
imp 9768 9781
imp 9782 89
imp 9783 89
imp 9756 9784
imp 9785 89
imp 9786 89
imp 253 9787
imp 9788 89
imp 9789 89
imp 237 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
* 1479 1479
+ 1150 51
= 9805 9806
* 2022 2022
+ 1479 51
= 9808 9809
= 9707 2176
= 2719 5890
imp 9812 89
all 9813
imp 9814 89
+ 5895 896
= 17 9816
imp 9817 89
all 9818
imp 9819 89
imp 9820 89
imp 9815 9821
imp 9822 89
imp 9823 89
imp 8613 9824
imp 9825 89
imp 9826 89
imp 8553 9827
imp 9828 89
imp 9829 89
imp 253 9830
imp 9831 89
imp 9832 89
imp 237 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 8660 3572
all 9848
all 9849
all 9850
= 3679 8686
imp 9852 89
all 9853
imp 9854 89
+ 8691 1150
= 132 9856
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
imp 9855 9861
imp 9862 89
= 4192 8701
imp 9864 89
all 9865
imp 9866 89
+ 8706 1152
= 17 9868
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
imp 9867 9873
imp 9874 89
imp 9875 89
imp 9863 9876
imp 9877 89
imp 9878 89
imp 9851 9879
imp 9880 89
imp 9881 89
imp 253 9882
imp 9883 89
imp 9884 89
imp 237 9885
imp 9886 89
imp 9887 89
all 9888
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
= 1 293
imp 8350 9900
= 8362 889
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
imp 8360 9906
imp 9907 89
imp 8356 9908
imp 9909 89
imp 9901 9910
imp 9911 89
= 42 267
imp 9912 9913
imp 9326 9914
imp 9899 9915
imp 9847 9916
imp 9811 9917
imp 9642 9918
imp 9810 9919
imp 9192 9920
= 222 2271
imp 9922 89
all 9923
imp 9924 89
* 2020 2020
+ 2022 51
= 9926 9927
= 3679 1479
imp 9929 89
all 9930
imp 9931 89
+ 132 1150
= 9933 9651
= 4192 8686
imp 9935 89
all 9936
imp 9937 89
+ 8691 1152
= 132 9939
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
imp 9938 9944
imp 9945 89
= 3197 8701
imp 9947 89
all 9948
imp 9949 89
+ 8706 894
= 17 9951
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
imp 9950 9956
imp 9957 89
imp 9958 89
imp 9946 9959
imp 9960 89
imp 9961 89
imp 8684 9962
imp 9963 89
imp 9964 89
imp 253 9965
imp 9966 89
imp 9967 89
imp 237 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
imp 4171 8680
all 9983
all 9984
all 9985
= 3743 4178
imp 9987 89
all 9988
imp 9989 89
+ 4183 1479
= 132 9991
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
imp 9990 9996
imp 9997 89
= 3679 4194
imp 9999 89
all 10000
imp 10001 89
+ 4199 1150
= 17 10003
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
imp 10002 10008
imp 10009 89
imp 10010 89
imp 9998 10011
imp 10012 89
imp 10013 89
imp 9986 10014
imp 10015 89
imp 10016 89
imp 253 10017
imp 10018 89
imp 10019 89
imp 237 10020
imp 10021 89
imp 10022 89
all 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 9339 6954
imp 10035 89
imp 10036 89
imp 253 10037
imp 10038 89
imp 10039 89
imp 237 10040
imp 10041 89
imp 10042 89
all 10043
imp 10044 89
imp 10045 89
all 10046
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
= 295 0
= 1 889
imp 10055 10056
= 7 293
imp 10058 89
all 10059
imp 10060 89
+ 2497 5
= 10062 896
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
imp 10061 10067
imp 10068 89
imp 3417 10069
imp 10070 89
imp 10057 10071
imp 10072 89
= 6987 295
imp 10073 10074
imp 10054 10075
imp 10034 10076
imp 9982 10077
imp 9934 10078
imp 9932 10079
imp 9928 10080
imp 9925 10081
all 10082
imp 4054 7087
imp 10084 89
imp 10085 89
imp 253 10086
imp 10087 89
imp 10088 89
imp 237 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
imp 4027 8351
= 7 889
imp 10105 89
all 10106
imp 10107 89
+ 4038 5
= 10109 894
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 10108 10114
imp 10115 89
imp 4033 10116
imp 10117 89
imp 10104 10118
imp 10119 89
= 42 293
imp 10120 10121
imp 10103 10122
imp 4167 10123
imp 4231 10124
imp 4234 10125
imp 4238 10126
imp 4241 10127
imp 4245 10128
all 10129
all 10130
= 1411 4340
imp 10132 89
all 10133
imp 10134 89
+ 4345 295
= 17 10136
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
imp 10135 10141
imp 10142 89
imp 10143 89
imp 4338 10144
imp 10145 89
imp 10146 89
imp 4319 10147
imp 10148 89
imp 10149 89
imp 253 10150
imp 10151 89
imp 10152 89
imp 237 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 4381 7207
imp 10168 89
imp 10169 89
imp 253 10170
imp 10171 89
imp 10172 89
imp 237 10173
imp 10174 89
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 4424 6868
imp 10187 10188
imp 10167 10189
imp 4311 10190
imp 4259 10191
imp 4256 10192
imp 4252 10193
imp 4249 10194
all 10195
all 10196
all 10197
= 2331 4533
imp 10199 89
all 10200
imp 10201 89
+ 4538 293
= 132 10203
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
imp 10202 10208
imp 10209 89
= 1411 4548
imp 10211 89
all 10212
imp 10213 89
+ 4553 295
= 17 10215
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
imp 10214 10220
imp 10221 89
imp 10222 89
imp 10210 10223
imp 10224 89
imp 10225 89
imp 4528 10226
imp 10227 89
imp 10228 89
imp 253 10229
imp 10230 89
imp 10231 89
imp 237 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 4589 2858
imp 10247 89
imp 10248 89
imp 253 10249
imp 10250 89
imp 10251 89
imp 237 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 4625 2880
= 4637 283
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
imp 4635 10272
imp 10273 89
imp 4631 10274
imp 10275 89
imp 10267 10276
imp 10277 89
= 42 896
imp 10278 10279
imp 10266 10280
imp 10246 10281
imp 4520 10282
imp 4448 10283
imp 4445 10284
imp 4441 10285
imp 4438 10286
all 10287
all 10288
all 10289
all 10290
= 2314 4548
imp 10292 89
all 10293
imp 10294 89
+ 4553 889
= 17 10296
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
imp 10295 10301
imp 10302 89
imp 10303 89
imp 4728 10304
imp 10305 89
imp 10306 89
imp 4716 10307
imp 10308 89
imp 10309 89
imp 253 10310
imp 10311 89
imp 10312 89
imp 237 10313
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
= 2331 4776
imp 10328 89
all 10329
imp 10330 89
+ 4781 293
= 132 10332
imp 10333 89
all 10334
imp 10335 89
imp 10336 89
imp 10331 10337
imp 10338 89
= 1411 4791
imp 10340 89
all 10341
imp 10342 89
+ 4796 295
= 17 10344
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
imp 10343 10349
imp 10350 89
imp 10351 89
imp 10339 10352
imp 10353 89
imp 10354 89
imp 4772 10355
imp 10356 89
imp 10357 89
imp 253 10358
imp 10359 89
imp 10360 89
imp 237 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
all 10373
imp 10374 89
imp 4881 2880
= 4893 283
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
imp 4891 10381
imp 10382 89
imp 4887 10383
imp 10384 89
imp 10376 10385
imp 10386 89
imp 10387 4905
imp 4880 10388
imp 10375 10389
imp 10327 10390
imp 4673 10391
imp 4670 10392
imp 4666 10393
imp 4663 10394
all 10395
all 10396
all 10397
all 10398
all 10399
= 2719 4776
imp 10401 89
all 10402
imp 10403 89
+ 4781 896
= 132 10405
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
imp 10404 10410
imp 10411 89
= 2314 4791
imp 10413 89
all 10414
imp 10415 89
+ 4796 889
= 17 10417
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
imp 10416 10422
imp 10423 89
imp 10424 89
imp 10412 10425
imp 10426 89
imp 10427 89
imp 4972 10428
imp 10429 89
imp 10430 89
imp 253 10431
imp 10432 89
imp 10433 89
imp 237 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
= 2331 5032
imp 10449 89
all 10450
imp 10451 89
+ 5037 293
= 132 10453
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
imp 10452 10458
imp 10459 89
imp 10460 5061
imp 10461 89
imp 10462 89
imp 5028 10463
imp 10464 89
imp 10465 89
imp 253 10466
imp 10467 89
imp 10468 89
imp 237 10469
imp 10470 89
imp 10471 89
all 10472
imp 10473 89
imp 10474 89
all 10475
imp 10476 89
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
imp 5136 2903
imp 10483 10484
imp 10448 10485
imp 4929 10486
imp 4926 10487
imp 4922 10488
imp 4919 10489
all 10490
all 10491
all 10492
all 10493
all 10494
all 10495
+ 267 3154
= 10497 5185
= 2719 5032
imp 10499 89
all 10500
imp 10501 89
+ 5037 896
= 132 10503
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
imp 10502 10508
imp 10509 89
= 2314 5047
imp 10511 89
all 10512
imp 10513 89
+ 5052 889
= 17 10515
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
imp 10514 10520
imp 10521 89
imp 10522 89
imp 10510 10523
imp 10524 89
imp 10525 89
imp 5229 10526
imp 10527 89
imp 10528 89
imp 253 10529
imp 10530 89
imp 10531 89
imp 237 10532
imp 10533 89
imp 10534 89
all 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
imp 7305 2903
imp 5340 10547
imp 10546 10548
imp 10498 10549
imp 5183 10550
imp 5179 10551
imp 5176 10552
all 10553
all 10554
all 10555
all 10556
all 10557
all 10558
all 10559
= 5436 293
imp 10561 89
all 10562
imp 10563 89
= 2670 5442
= 2719 5288
imp 10566 89
all 10567
imp 10568 89
+ 5293 896
= 132 10570
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
imp 10569 10575
imp 10576 89
imp 10577 5511
imp 10578 89
imp 10579 89
imp 5486 10580
imp 10581 89
imp 10582 89
imp 253 10583
imp 10584 89
imp 10585 89
imp 237 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
imp 7350 2806
imp 10601 89
imp 10602 89
imp 253 10603
imp 10604 89
imp 10605 89
imp 237 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 2374 5482
all 10621
all 10622
all 10623
imp 10624 2858
imp 10625 89
imp 10626 89
imp 253 10627
imp 10628 89
imp 10629 89
imp 237 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 10644 2903
imp 10620 10645
imp 10600 10646
imp 10565 10647
imp 10564 10648
imp 5435 10649
imp 5432 10650
all 10651
all 10652
all 10653
all 10654
all 10655
all 10656
all 10657
all 10658
imp 7416 2754
imp 10660 89
imp 10661 89
imp 253 10662
imp 10663 89
imp 10664 89
imp 237 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
imp 2437 5750
all 10680
all 10681
all 10682
imp 10683 2806
imp 10684 89
imp 10685 89
imp 253 10686
imp 10687 89
imp 10688 89
imp 237 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
all 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
imp 2374 5750
all 10704
all 10705
all 10706
imp 10707 2858
imp 10708 89
imp 10709 89
imp 253 10710
imp 10711 89
imp 10712 89
imp 237 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
imp 10727 2903
imp 10703 10728
imp 10679 10729
imp 2671 10730
imp 2669 10731
imp 5703 10732
imp 5700 10733
all 10734
all 10735
all 10736
all 10737
all 10738
all 10739
all 10740
all 10741
all 10742
= 5945 2664
+ 5957 2678
s 10745
+ 10746 1
= 10747 302
imp 10748 89
all 10749
imp 10750 89
+ 307 10745
= 267 10752
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
imp 10751 10757
imp 10758 89
imp 10759 5990
imp 10760 89
imp 292 10761
imp 276 10762
imp 2675 10763
all 10764
all 10765
all 10766
imp 10767 2754
imp 10768 89
imp 10769 89
imp 253 10770
imp 10771 89
imp 10772 89
imp 237 10773
imp 10774 89
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
all 10782
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
imp 2437 10763
all 10788
all 10789
all 10790
imp 10791 2806
imp 10792 89
imp 10793 89
imp 253 10794
imp 10795 89
imp 10796 89
imp 237 10797
imp 10798 89
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
all 10809
imp 10810 89
imp 2374 10763
all 10812
all 10813
all 10814
imp 10815 2858
imp 10816 89
imp 10817 89
imp 253 10818
imp 10819 89
imp 10820 89
imp 237 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
imp 10835 2903
imp 10811 10836
imp 10787 10837
imp 2671 10838
imp 2669 10839
imp 10744 10840
imp 5944 10841
all 10842
all 10843
all 10844
all 10845
all 10846
all 10847
all 10848
all 10849
all 10850
all 10851
spec 2921 1479 3459
spec 10852 1150 10853
spec 10743 896 10854
spec 10659 894 10855
spec 10560 17 10856
spec 10496 260 10857
spec 10400 283 10858
spec 10291 295 10859
spec 10198 267 10860
spec 10131 5 10861
spec 10083 1 10862
spec 9921 117 10863
mp 9188 10864 3459
mp 9807 10865 3459
mp 9638 10866 9705
mp 9634 10867 9718
mp 8501 10868 3459
mp 9804 10869 3459
mp 3528 10870 3459
mp 9752 10871 3459
= 17 42
refl 117
law 10874
subst 2880 117 0 3459 10875
+ 0 17
= 1 10877
+ 0 5
spec 3 5 3459
refl 10879
law 10881
subst 10878 10879 5 10880 10882
subst 10873 0 117 10876 10883
subst 1462 140 260 10872 10884
refl 5
law 10886
subst 1918 5 260 10885 10887
mp 9730 9734 10888
mp 9276 9729 10889
mp 9271 9272 10890
intro 10891
refl 0
law 10893
subst 196 0 117 3459 10894
mp 3357 10892 10895
intro 10896
mp 9255 9267 10897
subst 1877 0 132 9253 10898
mp 3678 3459 10899
intro 10900
mp 3686 8331 10901
intro 10902
dne 10903
mp 3678 3459 10904
intro 10905
= 894 198
imp 10907 89
all 10908
spec 489 896 3459
mp 4631 10910 3459
+ 295 260
= 7 10912
imp 10913 89
all 10914
imp 10915 89
+ 1152 132
= 4425 3978
= 1 295
imp 6867 4882
= 3679 889
imp 10921 89
all 10922
imp 10923 89
+ 1479 897
+ 1479 4412
= 10925 10926
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
+ 2022 69
+ 2022 70
= 10934 10935
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
all 10940
imp 10941 89
imp 1831 5138
= 1920 2022
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 530 10948
imp 10949 89
imp 378 10950
imp 10951 89
imp 10943 10952
imp 10953 89
imp 10954 5138
all 10955
imp 3747 10956
imp 10942 10957
+ 2020 69
= 10959 1945
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 1831 7108
= 1920 2020
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
imp 530 10972
imp 10973 89
imp 378 10974
imp 10975 89
imp 10967 10976
imp 10977 89
imp 10978 1918
all 10979
imp 191 10980
imp 10966 10981
all 10982
spec 1970 1152 3459
spec 10983 1152 10984
spec 10958 293 10985
* 894 5
+ 17 10987
+ 17 4636
= 10988 10989
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
all 10994
imp 10995 89
spec 2935 293 3459
spec 10996 1152 10997
mp 10933 10986 10998
= 4192 293
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
imp 10924 11004
= 4530 2022
imp 11006 89
all 11007
imp 11008 89
imp 4275 8970
imp 11010 89
imp 11011 89
imp 4263 11012
imp 11013 89
imp 11014 89
imp 253 11015
imp 11016 89
imp 11017 89
imp 237 11018
imp 11019 89
imp 11020 89
all 11021
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
= 3743 896
imp 11033 89
all 11034
imp 11035 89
imp 11036 9689
imp 11037 89
imp 11032 11038
imp 6793 11039
imp 11009 11040
= 4773 2020
imp 11042 89
all 11043
imp 11044 89
= 4112 17
imp 11046 89
all 11047
imp 11048 89
imp 3747 89
imp 11049 11050
imp 11051 89
imp 9507 11052
imp 6934 11053
imp 11045 11054
all 11055
= 5029 2271
imp 11057 89
all 11058
imp 11059 89
= 1424 5047
imp 11061 89
all 11062
imp 11063 89
+ 5052 267
= 17 11065
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
imp 11064 11070
imp 11071 89
imp 11072 89
imp 7019 11073
imp 11074 89
imp 11075 89
imp 7007 11076
imp 11077 89
imp 11078 89
imp 253 11079
imp 11080 89
imp 11081 89
imp 237 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
= 939 4533
imp 11097 89
all 11098
imp 11099 89
+ 4538 260
= 132 11101
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
imp 11100 11106
imp 11107 89
= 956 4548
imp 11109 89
all 11110
imp 11111 89
+ 4553 283
= 17 11113
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
imp 11112 11118
imp 11119 89
imp 11120 89
imp 11108 11121
imp 11122 89
imp 11123 89
imp 4716 11124
imp 11125 89
imp 11126 89
imp 253 11127
imp 11128 89
imp 11129 89
imp 237 11130
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
= 4321 17
imp 11145 89
all 11146
imp 11147 89
imp 11148 1612
imp 11149 89
imp 11144 11150
imp 11096 11151
imp 11060 11152
all 11153
all 11154
= 5436 2676
imp 11156 89
all 11157
imp 11158 89
= 1411 5288
imp 11160 89
all 11161
imp 11162 89
+ 5293 295
= 132 11164
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
imp 11163 11169
imp 11170 89
= 1424 5303
imp 11172 89
all 11173
imp 11174 89
+ 5308 267
= 17 11176
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
imp 11175 11181
imp 11182 89
imp 11183 89
imp 11171 11184
imp 11185 89
imp 11186 89
imp 7140 11187
imp 11188 89
imp 11189 89
imp 253 11190
imp 11191 89
imp 11192 89
imp 237 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
= 939 4776
imp 11208 89
all 11209
imp 11210 89
+ 4781 260
= 132 11212
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
imp 11211 11217
imp 11218 89
= 956 4791
imp 11220 89
all 11221
imp 11222 89
+ 4796 283
= 17 11224
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
imp 11223 11229
imp 11230 89
imp 11231 89
imp 11219 11232
imp 11233 89
imp 11234 89
imp 4972 11235
imp 11236 89
imp 11237 89
imp 253 11238
imp 11239 89
imp 11240 89
imp 237 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
all 11247
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
all 11253
imp 11254 89
imp 11255 1614
imp 11207 11256
imp 11159 11257
all 11258
all 11259
all 11260
= 956 3154
imp 11262 89
all 11263
imp 11264 89
= 939 5032
imp 11266 89
all 11267
imp 11268 89
+ 5037 260
= 132 11270
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
imp 11269 11275
imp 11276 89
= 956 5047
imp 11278 89
all 11279
imp 11280 89
+ 5052 283
= 17 11282
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
imp 11281 11287
imp 11288 89
imp 11289 89
imp 11277 11290
imp 11291 89
imp 11292 89
imp 5229 11293
imp 11294 89
imp 11295 89
imp 253 11296
imp 11297 89
imp 11298 89
imp 237 11299
imp 11300 89
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
all 11311
imp 11312 89
imp 11313 1614
imp 7981 11314
imp 11265 11315
all 11316
all 11317
all 11318
all 11319
spec 8092 1150 8172
spec 11320 2022 11321
spec 11261 1152 11322
spec 11155 894 11323
spec 11056 293 11324
spec 11041 295 11325
mp 7553 11326 3459
mp 6729 11327 3459
mp 4231 11328 3459
mp 10924 3459 3459
intro 11330
intro 11331
mp 11005 11329 11332
intro 11333
dne 11334
mp 10924 10999 11335
spec 10920 267 11336
mp 6677 11337 3459
refl 267
law 11339
subst 10919 267 1152 11338 11340
refl 1152
law 11342
subst 4882 1152 267 11341 11343
subst 10918 267 1152 11344 7608
+ 1479 260
s 11346
+ 11347 1
= 11348 5
imp 11349 89
all 11350
imp 11351 89
s 1643
+ 11353 1
= 11354 889
imp 11355 89
all 11356
imp 11357 89
+ 1150 283
s 11359
+ 11360 1
= 11361 11353
imp 11362 89
all 11363
imp 11364 89
s 3123
= 11348 11366
imp 11367 89
all 11368
imp 11369 89
+ 11366 1
= 11371 5
imp 11372 89
all 11373
imp 11374 89
imp 11375 11352
imp 11370 11376
+ 2022 267
s 11378
+ 11379 1
= 11380 17
imp 11381 89
all 11382
imp 11383 89
= 11380 5
imp 11385 89
all 11386
imp 11387 89
imp 113 11388
imp 11384 11389
all 11390
* 221 5
s 11392
s 10917
spec 130 11394 3459
spec 11391 11393 11395
spec 11377 293 11396
+ 11359 1
= 11398 1643
imp 11399 89
all 11400
imp 11401 89
+ 11346 1
= 11403 5
imp 11404 89
all 11405
imp 11406 89
= 11348 6
imp 11408 89
all 11409
imp 11410 89
imp 11407 11411
spec 180 10917 3459
spec 11412 11392 11413
= 11398 11359
imp 11415 89
all 11416
imp 11417 89
= 11403 11346
imp 11419 89
all 11420
imp 11421 89
imp 11407 11407
imp 11422 11423
+ 11378 1
= 11425 17
imp 11426 89
all 11427
imp 11428 89
= 11425 5
imp 11430 89
all 11431
imp 11432 89
imp 113 11433
imp 11429 11434
all 11435
spec 130 10917 3459
spec 11436 10917 11437
spec 11424 11392 11438
= 10917 10917
= 11359 1
imp 11441 11407
spec 115 10917 3459
spec 11442 10917 11443
refl 10917
law 11445
mp 11440 11444 11446
mp 11418 11439 11447
+ 17 17
+ 11449 1
= 11450 1643
imp 11451 89
all 11452
imp 11453 89
= 11398 11449
imp 11455 89
all 11456
imp 11457 89
+ 117 117
= 11403 11459
imp 11460 89
all 11461
imp 11462 89
+ 11459 1
= 11464 5
imp 11465 89
all 11466
imp 11467 89
imp 11468 11407
imp 11463 11469
+ 5 5
spec 11436 11471 11437
spec 11470 11392 11472
+ 283 1
= 11474 17
imp 11475 89
all 11476
imp 11477 89
= 3687 17
imp 11479 89
all 11480
imp 11481 89
= 3700 117
imp 11483 89
all 11484
imp 11485 89
= 2941 5
imp 11487 89
all 11488
imp 11489 89
= 11403 140
imp 11491 89
all 11492
imp 11493 89
imp 11490 11494
imp 11486 11495
= 3716 132
imp 11497 89
all 11498
imp 11499 89
+ 7576 1
= 11501 7653
imp 11502 89
all 11503
imp 11504 89
imp 113 11505
imp 11500 11506
all 11507
= 7579 117
imp 11509 89
all 11510
imp 11511 89
+ 2020 17
+ 11513 1
= 11514 140
imp 11515 89
all 11516
imp 11517 89
imp 113 11518
imp 11512 11519
all 11520
all 11521
spec 149 1152 3459
spec 11522 5 11523
spec 11508 132 11524
spec 11496 5 11525
+ 2271 1
= 11527 132
imp 11528 89
all 11529
imp 11530 89
imp 7720 11486
imp 6793 11532
imp 11531 11533
imp 4249 11534
+ 2676 1
= 11536 283
imp 11537 89
all 11538
imp 11539 89
imp 7790 3720
imp 6934 11541
imp 11540 11542
imp 4438 11543
all 11544
+ 3154 1
= 11546 260
imp 11547 89
all 11548
imp 11549 89
= 7579 17
imp 11551 89
all 11552
imp 11553 89
imp 7864 11554
imp 11096 11555
imp 11550 11556
imp 4663 11557
all 11558
all 11559
+ 4322 1
= 11561 267
imp 11562 89
all 11563
imp 11564 89
imp 7947 3017
imp 11207 11566
imp 11565 11567
imp 4919 11568
all 11569
all 11570
all 11571
+ 3467 1
= 11573 283
imp 11574 89
all 11575
imp 11576 89
= 1411 5545
imp 11578 89
all 11579
imp 11580 89
+ 5550 295
= 132 11582
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
imp 11581 11587
imp 11588 89
= 1424 5560
imp 11590 89
all 11591
imp 11592 89
+ 5565 267
= 17 11594
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
imp 11593 11599
imp 11600 89
imp 11601 89
imp 11589 11602
imp 11603 89
imp 11604 89
imp 7261 11605
imp 11606 89
imp 11607 89
imp 253 11608
imp 11609 89
imp 11610 89
imp 237 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 7961 1228
imp 11626 89
imp 11627 89
imp 253 11628
imp 11629 89
imp 11630 89
imp 237 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
all 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
imp 11645 3017
imp 11625 11646
imp 11577 11647
imp 5176 11648
all 11649
all 11650
all 11651
all 11652
imp 8064 2973
imp 11654 89
imp 11655 89
imp 253 11656
imp 11657 89
imp 11658 89
imp 237 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
all 11671
imp 11672 89
imp 8040 1228
imp 11674 89
imp 11675 89
imp 253 11676
imp 11677 89
imp 11678 89
imp 237 11679
imp 11680 89
imp 11681 89
all 11682
imp 11683 89
imp 11684 89
all 11685
imp 11686 89
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
all 11691
imp 11692 89
imp 11693 3017
imp 11673 11694
imp 2945 11695
imp 5432 11696
all 11697
all 11698
all 11699
all 11700
all 11701
imp 8139 2973
imp 11703 89
imp 11704 89
imp 253 11705
imp 11706 89
imp 11707 89
imp 237 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
all 11720
imp 11721 89
imp 8115 1228
imp 11723 89
imp 11724 89
imp 253 11725
imp 11726 89
imp 11727 89
imp 237 11728
imp 11729 89
imp 11730 89
all 11731
imp 11732 89
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
all 11737
imp 11738 89
imp 11739 89
all 11740
imp 11741 89
imp 11742 3017
imp 11722 11743
imp 2945 11744
imp 5700 11745
all 11746
all 11747
all 11748
all 11749
all 11750
all 11751
spec 3028 2271 3459
spec 11752 2020 11753
spec 11702 2022 11754
spec 11653 17 11755
spec 11572 1152 11756
spec 11560 894 11757
spec 11545 5 11758
spec 11535 1 11759
mp 4245 11760 3459
= 4321 254
imp 11762 89
all 11763
imp 11764 89
= 4530 6
imp 11766 89
all 11767
imp 11768 89
= 11527 5
imp 11770 89
all 11771
imp 11772 89
imp 11769 11773
spec 405 2022 3459
spec 11774 17 11775
subst 7558 1150 173 3459 3459
mp 11765 11776 11777
mp 11512 11761 11778
mp 6729 11779 3459
mp 3823 11780 3459
mp 11482 11526 11781
= 2941 117
imp 11783 89
all 11784
imp 11785 89
= 8243 132
imp 11787 89
all 11788
imp 11789 89
imp 7720 11786
imp 4401 11791
imp 11790 11792
imp 4249 11793
= 7602 283
imp 11795 89
all 11796
imp 11797 89
imp 7790 9276
imp 7770 11799
imp 11798 11800
imp 4438 11801
all 11802
= 7635 260
imp 11804 89
all 11805
imp 11806 89
= 7602 17
imp 11808 89
all 11809
imp 11810 89
imp 7864 11811
imp 7844 11812
imp 11807 11813
imp 4663 11814
all 11815
all 11816
= 3418 267
imp 11818 89
all 11819
imp 11820 89
imp 7927 11566
imp 11821 11822
imp 4919 11823
all 11824
all 11825
all 11826
+ 896 1
= 11828 283
imp 11829 89
all 11830
imp 11831 89
= 1411 3200
imp 11833 89
all 11834
imp 11835 89
+ 3205 295
= 132 11837
imp 11838 89
all 11839
imp 11840 89
imp 11841 89
imp 11836 11842
imp 11843 89
= 1424 3215
imp 11845 89
all 11846
imp 11847 89
+ 3220 267
= 17 11849
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
imp 11848 11854
imp 11855 89
imp 11856 89
imp 11844 11857
imp 11858 89
imp 11859 89
imp 5344 11860
imp 11861 89
imp 11862 89
imp 253 11863
imp 11864 89
imp 11865 89
imp 237 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
all 11878
imp 11879 89
imp 11880 11646
imp 11832 11881
imp 5176 11882
all 11883
all 11884
all 11885
all 11886
spec 11702 283 11754
spec 11887 17 11888
spec 11827 132 11889
spec 11817 117 11890
spec 11803 5 11891
spec 11794 1 11892
mp 4245 11893 3459
= 939 254
imp 11895 89
all 11896
imp 11897 89
= 1424 6
imp 11899 89
all 11900
imp 11901 89
imp 11902 8247
spec 405 283 3459
spec 11903 17 11904
= 1424 5
imp 11906 89
all 11907
imp 11908 89
= 6644 4258
imp 11910 5669
imp 4256 11911
= 13 4447
= 7 2020
imp 11914 89
all 11915
imp 11916 89
imp 11913 11917
imp 11148 11918
all 11919
spec 1648 1150 3459
spec 11920 1479 11921
spec 11912 283 11922
mp 4238 11923 6638
mp 4234 11924 6651
subst 11909 1150 173 3459 11925
mp 11898 11905 11926
mp 11786 11894 11927
mp 4102 11928 3459
mp 3823 11929 3459
mp 11478 11782 11930
mp 11458 11473 11931
= 11471 11392
= 11449 1
imp 11934 11468
spec 115 11471 3459
spec 11935 11392 11936
= 1 1643
= 1643 1
+ 51 51
* 11940 5
* 11940 17
= 11942 1
+ 239 239
* 51 17
+ 11945 11945
= 11946 1
+ 5 239
+ 17 11945
= 11949 25
spec 56 5 3459
refl 11948
law 11952
subst 11950 239 5 11951 11953
+ 1 11945
= 11946 11955
refl 11944
law 11957
subst 11956 239 5 11951 11958
subst 11947 11948 11471 11954 11959
* 11940 1
+ 55 55
= 11961 11962
+ 51 5
* 11964 1
+ 55 59
= 11965 11966
all 11967
spec 80 51 3459
spec 11968 51 11969
spec 11963 5 11970
subst 11943 11944 11471 11960 11971
* 1 17
= 1643 11973
= 1 11940
= 11940 1
+ 51 0
s 11977
= 11978 198
add0 51
law 11980
refl 11978
law 11982
subst 11979 11977 51 11981 11983
addS 51 0
law 11985
subst 11976 11978 221 11984 11986
refl 11940
law 11988
subst 11975 11940 221 11987 11989
refl 11392
law 11991
subst 11974 221 11940 11990 11992
subst 11939 11941 11471 11972 11993
subst 11938 11392 11471 11994 11992
mp 11933 11937 11995
mp 11454 11932 11996
mp 11402 11448 11997
mp 11402 11414 11998
mp 11365 11397 11999
= 11392 293
imp 12001 89
+ 1643 1
= 12003 889
imp 12004 89
all 12005
imp 12006 89
+ 3123 1
= 12008 5
imp 12009 89
all 12010
imp 12011 89
imp 11939 89
imp 12013 11375
imp 12012 12014
spec 215 11392 3459
spec 12015 293 12016
* 2020 1
+ 2289 12018
= 293 12019
* 1 2271
+ 5 12021
= 295 12022
imp 12023 89
imp 12020 12024
imp 1000 3799
all 12026
all 12027
all 12028
= 3679 1012
imp 12030 89
all 12031
imp 12032 89
+ 1017 1150
= 132 12034
imp 12035 89
all 12036
imp 12037 89
imp 12038 89
imp 12033 12039
imp 12040 89
= 4192 1031
imp 12042 89
all 12043
imp 12044 89
+ 1036 1152
= 17 12046
imp 12047 89
all 12048
imp 12049 89
imp 12050 89
imp 12045 12051
imp 12052 89
imp 12053 89
imp 12041 12054
imp 12055 89
imp 12056 89
imp 12029 12057
imp 12058 89
imp 12059 89
imp 253 12060
imp 12061 89
imp 12062 89
imp 237 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
all 12072
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
= 255 2315
imp 12078 89
all 12079
imp 12080 89
imp 12081 3867
all 12082
all 12083
all 12084
s 1410
* 12086 117
s 12087
= 3743 12088
imp 12089 89
all 12090
imp 12091 89
* 1 12088
+ 12093 1479
= 132 12094
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
imp 12092 12099
imp 12100 89
* 12086 5
s 12102
= 956 12103
imp 12104 89
all 12105
imp 12106 89
* 1 12103
+ 12108 283
= 17 12109
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
imp 12107 12114
imp 12115 89
imp 12116 89
imp 12101 12117
imp 12118 89
imp 12119 89
imp 12085 12120
imp 12121 89
imp 12122 89
imp 253 12123
imp 12124 89
imp 12125 89
imp 237 12126
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
= 889 2679
= 1 2695
imp 12142 89
imp 12141 12143
imp 12144 89
imp 12140 12145
imp 6855 12146
imp 3033 4468
all 12148
all 12149
all 12150
imp 12151 3072
imp 12152 89
imp 12153 89
imp 253 12154
imp 12155 89
imp 12156 89
imp 237 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
* 117 3154
* 2676 17
+ 12172 12173
= 5 12174
+ 117 3155
= 1 12176
imp 12177 89
imp 12175 12178
imp 12179 89
imp 12171 12180
imp 9018 12181
all 12182
imp 7059 9370
imp 12184 89
imp 12185 89
imp 253 12186
imp 12187 89
imp 12188 89
imp 237 12189
imp 12190 89
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
= 255 2442
imp 12204 89
all 12205
imp 12206 89
imp 12207 4712
all 12208
all 12209
all 12210
s 996
* 12212 117
s 12213
= 939 12214
imp 12215 89
all 12216
imp 12217 89
* 1 12214
+ 12219 260
= 132 12220
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
imp 12218 12225
imp 12226 89
* 12212 5
s 12228
= 956 12229
imp 12230 89
all 12231
imp 12232 89
* 1 12229
+ 12234 283
= 17 12235
imp 12236 89
all 12237
imp 12238 89
imp 12239 89
imp 12233 12240
imp 12241 89
imp 12242 89
imp 12227 12243
imp 12244 89
imp 12245 89
imp 12211 12246
imp 12247 89
imp 12248 89
imp 253 12249
imp 12250 89
imp 12251 89
imp 237 12252
imp 12253 89
imp 12254 89
all 12255
imp 12256 89
imp 12257 89
all 12258
imp 12259 89
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
all 12264
imp 12265 89
* 132 4322
* 3154 17
+ 12267 12268
= 5 12269
* 17 4322
+ 132 12271
= 1 12272
imp 12273 89
imp 12270 12274
imp 12275 89
imp 12266 12276
imp 12203 12277
all 12278
all 12279
imp 7179 9429
imp 12281 89
imp 12282 89
imp 253 12283
imp 12284 89
imp 12285 89
imp 237 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
all 12295
imp 12296 89
imp 12297 89
all 12298
imp 12299 89
= 255 2720
imp 12301 89
all 12302
imp 12303 89
imp 12304 4968
all 12305
all 12306
all 12307
s 2315
* 12309 117
s 12310
= 939 12311
imp 12312 89
all 12313
imp 12314 89
* 1 12311
+ 12316 260
= 132 12317
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
imp 12315 12322
imp 12323 89
* 12309 5
s 12325
= 956 12326
imp 12327 89
all 12328
imp 12329 89
* 1 12326
+ 12331 283
= 17 12332
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
imp 12330 12337
imp 12338 89
imp 12339 89
imp 12324 12340
imp 12341 89
imp 12342 89
imp 12308 12343
imp 12344 89
imp 12345 89
imp 253 12346
imp 12347 89
imp 12348 89
imp 237 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
all 12358
imp 12359 89
imp 12360 89
all 12361
imp 12362 89
* 117 3467
* 4322 17
+ 12364 12365
= 5 12366
* 17 3467
+ 117 12368
= 1 12369
imp 12370 89
imp 12367 12371
imp 12372 89
imp 12363 12373
imp 12300 12374
all 12375
all 12376
all 12377
imp 3033 5225
all 12379
all 12380
all 12381
imp 12382 3072
imp 12383 89
imp 12384 89
imp 253 12385
imp 12386 89
imp 12387 89
imp 237 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
imp 12399 89
all 12400
imp 12401 89
* 117 3465
* 3467 17
+ 12403 12404
= 5 12405
+ 117 3466
= 1 12407
imp 12408 89
imp 12406 12409
imp 12410 89
imp 12402 12411
imp 7981 12412
all 12413
all 12414
all 12415
all 12416
+ 5445 1153
s 12418
+ 12419 1
= 12420 302
imp 12421 89
all 12422
imp 12423 89
+ 307 12418
= 267 12425
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
imp 12424 12430
imp 12431 89
imp 12432 5478
imp 12433 89
imp 292 12434
imp 276 12435
imp 1149 12436
all 12437
all 12438
all 12439
imp 12440 1440
imp 12441 89
imp 12442 89
imp 253 12443
imp 12444 89
imp 12445 89
imp 237 12446
imp 12447 89
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
imp 12457 89
all 12458
imp 12459 89
imp 3033 12436
all 12461
all 12462
all 12463
imp 12464 3072
imp 12465 89
imp 12466 89
imp 253 12467
imp 12468 89
imp 12469 89
imp 237 12470
imp 12471 89
imp 12472 89
all 12473
imp 12474 89
imp 12475 89
all 12476
imp 12477 89
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
all 12482
imp 12483 89
* 117 3534
+ 12485 3094
= 5 12486
+ 117 3535
= 1 12488
imp 12489 89
imp 12487 12490
imp 12491 89
imp 12484 12492
imp 12460 12493
all 12494
all 12495
all 12496
all 12497
all 12498
spec 3110 2271 3459
spec 12499 2020 12500
spec 12417 17 12501
spec 12378 5 12502
spec 12280 1 12503
spec 12183 293 12504
spec 12147 295 12505
mp 3823 12506 3459
imp 9105 3867
all 12508
all 12509
all 12510
= 3743 9111
imp 12512 89
all 12513
imp 12514 89
+ 9116 1479
= 132 12516
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
imp 12515 12521
imp 12522 89
= 3679 9126
imp 12524 89
all 12525
imp 12526 89
+ 9131 1150
= 17 12528
imp 12529 89
all 12530
imp 12531 89
imp 12532 89
imp 12527 12533
imp 12534 89
imp 12535 89
imp 12523 12536
imp 12537 89
imp 12538 89
imp 12511 12539
imp 12540 89
imp 12541 89
imp 253 12542
imp 12543 89
imp 12544 89
imp 237 12545
imp 12546 89
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
imp 12553 89
all 12554
imp 12555 89
imp 12556 89
all 12557
imp 12558 89
subst 12559 1150 173 3459 3459
mp 12077 12507 12560
mp 12020 3459 3459
intro 12562
intro 12563
mp 12025 12561 12564
intro 12565
dne 12566
refl 293
law 12568
subst 10056 293 12019 12567 12569
+ 2677 1
= 12571 2679
imp 12572 89
all 12573
imp 12574 89
= 12003 2677
imp 12576 89
all 12577
imp 12578 89
= 12008 12172
imp 12580 89
all 12581
imp 12582 89
+ 12172 1
= 12584 5
imp 12585 89
all 12586
imp 12587 89
imp 12588 12012
imp 12583 12589
* 221 132
+ 12591 1
= 12592 17
imp 12593 89
all 12594
imp 12595 89
= 12592 5
imp 12597 89
all 12598
imp 12599 89
imp 113 12600
imp 12596 12601
all 12602
spec 130 11392 3459
spec 12603 2289 12604
spec 12590 12019 12605
= 12003 1643
imp 12607 89
all 12608
imp 12609 89
= 12008 3123
imp 12611 89
all 12612
imp 12613 89
imp 12012 12012
imp 12614 12615
spec 12603 11392 12604
spec 12616 2289 12617
= 11392 11392
imp 11939 12012
spec 115 11392 3459
spec 12620 11392 12621
mp 12619 12622 11992
mp 12610 12618 12623
+ 12173 1
= 12625 2677
imp 12626 89
all 12627
imp 12628 89
= 12003 12173
imp 12630 89
all 12631
imp 12632 89
* 3154 117
= 12008 12634
imp 12635 89
all 12636
imp 12637 89
+ 12634 1
= 12639 5
imp 12640 89
all 12641
imp 12642 89
imp 12643 12012
imp 12638 12644
spec 12603 2678 12604
spec 12645 2289 12646
= 25 17
imp 12648 89
all 12649
imp 12650 89
* 3154 5
= 12008 12652
imp 12653 89
all 12654
imp 12655 89
imp 126 12656
imp 4249 12657
* 4322 5
= 12003 12659
imp 12660 89
all 12661
imp 12662 89
imp 113 12663
imp 4438 12664
all 12665
= 222 117
imp 12667 89
all 12668
imp 12669 89
= 12003 153
imp 12671 89
all 12672
imp 12673 89
imp 113 12674
imp 12670 12675
all 12676
all 12677
spec 162 221 3459
spec 12678 2271 12679
spec 12666 5 12680
spec 12658 5 12681
mp 4245 12682 3459
spec 97 5 3459
mp 12651 12683 12684
mp 12633 12647 12685
= 2678 2289
= 12173 1
imp 12688 12643
spec 115 2678 3459
spec 12689 2289 12690
* 2676 1
* 1 2676
= 12692 12693
spec 66 2271 3459
spec 12694 5 12695
mp 12687 12691 12696
mp 12629 12686 12697
mp 12579 12624 12698
mp 12579 12606 12699
+ 2677 0
+ 12701 1
= 12702 2679
imp 12703 89
all 12704
imp 12705 89
= 12571 12701
imp 12707 89
all 12708
imp 12709 89
+ 12172 0
= 12584 12711
imp 12712 89
all 12713
imp 12714 89
+ 12711 1
= 12716 5
imp 12717 89
all 12718
imp 12719 89
imp 12720 12588
imp 12715 12721
+ 12267 1
= 12723 17
imp 12724 89
all 12725
imp 12726 89
= 12723 5
imp 12728 89
all 12729
imp 12730 89
imp 113 12731
imp 12727 12732
all 12733
+ 2289 0
spec 130 2289 3459
spec 12734 12735 12736
spec 12722 12019 12737
= 2289 12735
= 2677 1
imp 12740 12588
spec 115 2289 3459
spec 12741 12735 12742
= 1 12701
add0 2289
law 12745
refl 12735
law 12747
subst 12744 12735 2289 12746 12748
mp 12739 12743 12749
mp 12710 12738 12750
+ 2679 1
= 12752 2679
imp 12753 89
all 12754
imp 12755 89
= 12716 12174
imp 12757 89
all 12758
imp 12759 89
+ 12174 1
= 12761 5
imp 12762 89
all 12763
imp 12764 89
imp 12765 12720
imp 12760 12766
+ 12267 0
+ 12768 1
= 12769 17
imp 12770 89
all 12771
imp 12772 89
= 12769 5
imp 12774 89
all 12775
imp 12776 89
imp 113 12777
imp 12773 12778
all 12779
spec 130 12735 3459
spec 12780 12019 12781
spec 12767 12019 12782
= 2 2678
imp 12784 89
all 12785
imp 12786 89
= 12571 2677
imp 12788 89
all 12789
imp 12790 89
= 12584 12172
imp 12792 89
all 12793
imp 12794 89
+ 12172 5
= 12716 12796
imp 12797 89
all 12798
imp 12799 89
imp 102 12800
imp 12795 12801
= 12723 12267
imp 12803 89
all 12804
imp 12805 89
+ 12267 17
+ 12807 1
+ 12267 5
= 12808 12809
imp 12810 89
all 12811
imp 12812 89
imp 113 12813
imp 12806 12814
all 12815
* 283 3467
+ 12817 1
= 12818 117
imp 12819 89
all 12820
imp 12821 89
+ 12817 17
+ 12823 1
= 12824 140
imp 12825 89
all 12826
imp 12827 89
imp 113 12828
imp 12822 12829
all 12830
all 12831
spec 149 2289 3459
spec 12832 2289 12833
spec 12816 0 12834
spec 12802 12018 12835
spec 97 2289 3459
mp 12791 12836 12837
spec 102 12018 3459
mp 12787 12838 12839
mp 12706 12783 12840
= 12019 12019
= 2679 1
imp 12843 12765
spec 115 12019 3459
spec 12844 12019 12845
refl 12019
law 12847
mp 12842 12846 12848
mp 12756 12841 12849
mp 12706 12751 12850
mp 12575 12700 12851
subst 12012 12019 293 12570 12852
mp 12007 12017 12853
= 2271 221
= 1150 51
= 2022 0
= 1479 221
imp 12858 89
imp 12857 12859
imp 12860 89
imp 12861 89
imp 12856 12862
imp 12863 89
imp 12864 89
imp 12855 12865
imp 12866 89
imp 1830 89
imp 12855 12868
= 1643 889
= 2676 221
imp 3357 89
imp 12871 12872
imp 12873 89
imp 12870 12874
imp 12140 12875
imp 6855 12876
imp 4252 12877
imp 4249 12878
= 3154 221
imp 12880 3127
imp 12881 89
imp 3124 12882
imp 12171 12883
imp 9018 12884
imp 4441 12885
imp 4438 12886
all 12887
= 12591 5
= 4322 221
= 283 0
imp 12891 89
imp 12890 12892
imp 12893 89
imp 12889 12894
imp 12266 12895
imp 12203 12896
imp 4666 12897
imp 4663 12898
all 12899
all 12900
= 3467 221
imp 2879 89
imp 12902 12903
imp 12904 89
imp 3124 12905
imp 12363 12906
imp 12300 12907
imp 4922 12908
imp 4919 12909
all 12910
all 12911
all 12912
= 3465 221
imp 12914 3127
imp 12915 89
imp 3124 12916
imp 12402 12917
imp 7981 12918
imp 5179 12919
imp 5176 12920
all 12921
all 12922
all 12923
all 12924
= 5433 2174
= 3534 221
imp 12927 3127
imp 12928 89
imp 3124 12929
imp 12484 12930
imp 12460 12931
imp 12926 12932
imp 5432 12933
all 12934
all 12935
all 12936
all 12937
all 12938
spec 3140 2271 3459
spec 12939 2020 12940
spec 12925 17 12941
spec 12913 5 12942
spec 12901 1 12943
spec 12888 293 12944
spec 12879 295 12945
mp 4245 12946 3459
mp 4241 12947 3459
mp 3823 12948 3459
mp 12077 12949 12560
mp 12001 12950 3459
mp 12855 3459 3459
intro 12952
intro 12953
mp 12869 12951 12954
intro 12955
dne 12956
mp 12855 3459 12957
= 198 51
mp 1830 3459 3459
intro 12960
intro 12961
mp 12869 12951 12962
intro 12963
dne 12964
refl 17
law 12966
subst 1891 17 0 12965 12967
refl 51
law 12969
subst 12959 0 17 12968 12970
subst 6603 173 51 12971 3459
mp 12856 3459 12972
= 7579 0
imp 12974 89
all 12975
imp 12976 89
spec 1662 2022 3459
subst 11773 17 0 12965 11778
mp 12977 12978 12979
mp 12857 3459 12980
= 2022 1
* 221 1
= 12983 221
subst 5138 1150 51 12972 6634
* 221 51
= 12986 1
= 1 221
refl 221
law 12989
subst 12988 221 11940 11990 12990
* 11940 51
= 12992 1
* 51 51
+ 12994 12994
= 12995 1
+ 51 12994
= 12997 238
spec 56 51 3459
refl 12997
law 13000
subst 12998 12994 51 12999 13001
+ 1 12994
= 12995 13003
refl 12995
law 13005
subst 13004 12994 51 12999 13006
subst 12996 12997 11940 13002 13007
spec 11963 51 11970
subst 12993 12995 11940 13008 13009
= 12986 52
refl 12986
law 13012
subst 13011 221 11940 11990 13013
subst 12987 12992 11940 13010 13014
subst 12987 11940 221 12991 13015
subst 12984 51 1150 12985 13016
subst 8211 4233 221 13017 3459
= 2022 3716
= 1 260
= 2941 0
imp 13021 89
all 13022
imp 13023 89
spec 1662 283 3459
subst 8247 17 0 12965 11927
mp 13024 13025 13026
refl 283
law 13028
subst 13020 283 0 13027 13029
+ 2022 0
= 1 13031
+ 1479 0
add0 1479
law 13034
refl 13033
law 13036
subst 13032 13033 1479 13035 13037
subst 13019 0 283 13030 13038
subst 12982 6641 221 13018 13039
mp 12858 12981 13040
intro 13041
mp 12861 12973 13042
intro 13043
mp 12864 12958 13044
intro 13045
mp 12867 3459 13046
intro 13047
mp 12002 12854 13048
mp 11358 12000 13049
subst 11352 293 4023 6659 13050
subst 10916 10917 7600 11345 13051
mp 3985 4014 13052
mp 3977 3459 13053
intro 13054
gen 13055
mp 3825 3459 13056
intro 13057
dne 13058
mp 3973 3459 13059
intro 13060
gen 13061
mp 3828 3969 13062
intro 13063
dne 13064
mp 3760 3459 13065
intro 13066
gen 13067
mp 10909 10911 13068
intro 13069
dne 13070
mp 3678 3459 13071
intro 13072
mp 3684 10906 13073
intro 13074
dne 13075
mp 3678 3459 13076
intro 13077
gen 13078
mp 3530 3459 13079
intro 13080
dne 13081
mp 1630 3459 13082
intro 13083
gen 13084
mp 3533 3674 13085
intro 13086
dne 13087
mp 1093 3459 13088
intro 13089
gen 13090
mp 3421 3459 13091
intro 13092
dne 13093
mp 191 3459 13094
intro 13095
= 222 1150
imp 13097 89
all 13098
imp 13099 89
= 3197 896
imp 13101 89
all 13102
imp 13103 89
+ 12271 12652
s 13105
+ 13106 1
= 13107 302
imp 13108 89
all 13109
imp 13110 89
+ 307 13105
= 267 13112
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
imp 13111 13117
imp 13118 89
* 5 4322
+ 17 13120
s 13121
+ 13122 1
= 13123 321
imp 13124 89
all 13125
imp 13126 89
+ 326 13121
= 283 13128
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
imp 13127 13133
imp 13134 89
imp 13135 89
imp 13119 13136
imp 13137 89
imp 292 13138
imp 276 13139
imp 5601 13140
all 13141
all 13142
all 13143
= 4192 5607
imp 13145 89
all 13146
imp 13147 89
+ 5612 1152
= 132 13149
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
imp 13148 13154
imp 13155 89
= 3197 5622
imp 13157 89
all 13158
imp 13159 89
+ 5627 894
= 17 13161
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
imp 13160 13166
imp 13167 89
imp 13168 89
imp 13156 13169
imp 13170 89
imp 13171 89
imp 13144 13172
imp 13173 89
imp 13174 89
imp 253 13175
imp 13176 89
imp 13177 89
imp 237 13178
imp 13179 89
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
all 13187
imp 13188 89
imp 13189 89
all 13190
imp 13191 89
imp 3153 13140
all 13193
all 13194
all 13195
= 2719 3200
imp 13197 89
all 13198
imp 13199 89
+ 3205 896
= 132 13201
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
imp 13200 13206
imp 13207 89
= 2314 3215
imp 13209 89
all 13210
imp 13211 89
+ 3220 889
= 17 13213
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
imp 13212 13218
imp 13219 89
imp 13220 89
imp 13208 13221
imp 13222 89
imp 13223 89
imp 13196 13224
imp 13225 89
imp 13226 89
imp 253 13227
imp 13228 89
imp 13229 89
imp 237 13230
imp 13231 89
imp 13232 89
all 13233
imp 13234 89
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
all 13242
imp 13243 89
imp 2675 13140
all 13245
all 13246
all 13247
= 2331 2722
imp 13249 89
all 13250
imp 13251 89
+ 2727 293
= 132 13253
imp 13254 89
all 13255
imp 13256 89
imp 13257 89
imp 13252 13258
imp 13259 89
= 1411 2737
imp 13261 89
all 13262
imp 13263 89
+ 2742 295
= 17 13265
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
imp 13264 13270
imp 13271 89
imp 13272 89
imp 13260 13273
imp 13274 89
imp 13275 89
imp 13248 13276
imp 13277 89
imp 13278 89
imp 253 13279
imp 13280 89
imp 13281 89
imp 237 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
imp 13290 89
all 13291
imp 13292 89
imp 13293 89
all 13294
imp 13295 89
= 17 295
imp 3126 13297
= 238 283
imp 13299 89
all 13300
imp 13301 89
+ 1250 117
= 13303 293
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
imp 1867 13308
imp 13309 89
imp 13302 13310
imp 13311 89
imp 13298 13312
imp 13313 89
imp 3126 13020
+ 1250 5
= 13316 267
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
imp 1877 13321
imp 13322 89
imp 13302 13323
imp 13324 89
imp 13315 13325
imp 13326 89
imp 13327 1611
imp 13314 13328
imp 13296 13329
imp 13244 13330
imp 13192 13331
imp 3149 13332
imp 13104 13333
imp 13100 13334
= 222 1479
imp 13336 89
all 13337
imp 13338 89
+ 12368 12659
s 13340
+ 13341 1
= 13342 302
imp 13343 89
all 13344
imp 13345 89
+ 307 13340
= 267 13347
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
imp 13346 13352
imp 13353 89
* 5 3467
+ 17 13355
s 13356
+ 13357 1
= 13358 321
imp 13359 89
all 13360
imp 13361 89
+ 326 13356
= 283 13363
imp 13364 89
all 13365
imp 13366 89
imp 13367 89
imp 13362 13368
imp 13369 89
imp 13370 89
imp 13354 13371
imp 13372 89
imp 292 13373
imp 276 13374
imp 5869 13375
all 13376
all 13377
all 13378
= 3679 5875
imp 13380 89
all 13381
imp 13382 89
+ 5880 1150
= 132 13384
imp 13385 89
all 13386
imp 13387 89
imp 13388 89
imp 13383 13389
imp 13390 89
= 4192 5890
imp 13392 89
all 13393
imp 13394 89
+ 5895 1152
= 17 13396
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
imp 13395 13401
imp 13402 89
imp 13403 89
imp 13391 13404
imp 13405 89
imp 13406 89
imp 13379 13407
imp 13408 89
imp 13409 89
imp 253 13410
imp 13411 89
imp 13412 89
imp 237 13413
imp 13414 89
imp 13415 89
all 13416
imp 13417 89
imp 13418 89
all 13419
imp 13420 89
imp 13421 89
all 13422
imp 13423 89
imp 13424 89
all 13425
imp 13426 89
imp 5601 13375
all 13428
all 13429
all 13430
= 3197 5607
imp 13432 89
all 13433
imp 13434 89
+ 5612 894
= 132 13436
imp 13437 89
all 13438
imp 13439 89
imp 13440 89
imp 13435 13441
imp 13442 89
= 2719 5622
imp 13444 89
all 13445
imp 13446 89
+ 5627 896
= 17 13448
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
imp 13447 13453
imp 13454 89
imp 13455 89
imp 13443 13456
imp 13457 89
imp 13458 89
imp 13431 13459
imp 13460 89
imp 13461 89
imp 253 13462
imp 13463 89
imp 13464 89
imp 237 13465
imp 13466 89
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
all 13477
imp 13478 89
imp 3153 13375
all 13480
all 13481
all 13482
= 2314 3200
imp 13484 89
all 13485
imp 13486 89
+ 3205 889
= 132 13488
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
imp 13487 13493
imp 13494 89
= 2331 3215
imp 13496 89
all 13497
imp 13498 89
+ 3220 293
= 17 13500
imp 13501 89
all 13502
imp 13503 89
imp 13504 89
imp 13499 13505
imp 13506 89
imp 13507 89
imp 13495 13508
imp 13509 89
imp 13510 89
imp 13483 13511
imp 13512 89
imp 13513 89
imp 253 13514
imp 13515 89
imp 13516 89
imp 237 13517
imp 13518 89
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
all 13529
imp 13530 89
= 5 293
imp 12891 13532
= 238 260
imp 13534 89
all 13535
imp 13536 89
* 260 1
+ 13538 17
= 13539 889
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
imp 816 13544
imp 13545 89
imp 13537 13546
imp 13547 89
imp 13533 13548
imp 13549 89
= 1 267
imp 12891 13551
+ 13538 5
= 13553 295
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
imp 9296 13558
imp 13559 89
imp 13537 13560
imp 13561 89
imp 13552 13562
imp 13563 89
imp 13564 191
imp 13550 13565
imp 13531 13566
imp 13479 13567
imp 13427 13568
imp 13104 13569
imp 9683 13570
imp 13339 13571
all 13572
imp 8660 3504
all 13574
all 13575
all 13576
= 3743 8686
imp 13578 89
all 13579
imp 13580 89
+ 8691 1479
= 132 13582
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
imp 13581 13587
imp 13588 89
= 3679 8701
imp 13590 89
all 13591
imp 13592 89
+ 8706 1150
= 17 13594
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
imp 13593 13599
imp 13600 89
imp 13601 89
imp 13589 13602
imp 13603 89
imp 13604 89
imp 13577 13605
imp 13606 89
imp 13607 89
imp 253 13608
imp 13609 89
imp 13610 89
imp 237 13611
imp 13612 89
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
all 13617
imp 13618 89
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
= 1424 5622
imp 13626 89
all 13627
imp 13628 89
+ 5627 267
= 17 13630
imp 13631 89
all 13632
imp 13633 89
imp 13634 89
imp 13629 13635
imp 13636 89
imp 13637 89
imp 8465 13638
imp 13639 89
imp 13640 89
imp 8453 13641
imp 13642 89
imp 13643 89
imp 253 13644
imp 13645 89
imp 13646 89
imp 237 13647
imp 13648 89
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
= 5 889
imp 2879 13662
+ 2624 17
= 13664 896
imp 13665 89
all 13666
imp 13667 89
imp 13668 89
imp 9280 13669
imp 13670 89
imp 2885 13671
imp 13672 89
imp 13663 13673
imp 13674 89
imp 2879 10919
= 2890 293
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
imp 2889 13681
imp 13682 89
imp 2885 13683
imp 13684 89
imp 13676 13685
imp 13686 89
imp 13687 191
imp 13675 13688
imp 13661 13689
imp 9804 13690
imp 13625 13691
imp 9683 13692
imp 3734 13693
imp 9188 13694
all 13695
all 13696
= 3743 1150
imp 13698 89
all 13699
imp 13700 89
imp 4171 3572
all 13702
all 13703
all 13704
= 4112 4178
imp 13706 89
all 13707
imp 13708 89
+ 4183 2022
= 132 13710
imp 13711 89
all 13712
imp 13713 89
imp 13714 89
imp 13709 13715
imp 13716 89
= 3743 4194
imp 13718 89
all 13719
imp 13720 89
+ 4199 1479
= 17 13722
imp 13723 89
all 13724
imp 13725 89
imp 13726 89
imp 13721 13727
imp 13728 89
imp 13729 89
imp 13717 13730
imp 13731 89
imp 13732 89
imp 13705 13733
imp 13734 89
imp 13735 89
imp 253 13736
imp 13737 89
imp 13738 89
imp 237 13739
imp 13740 89
imp 13741 89
all 13742
imp 13743 89
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
all 13748
imp 13749 89
imp 13750 89
all 13751
imp 13752 89
= 1411 5875
imp 13754 89
all 13755
imp 13756 89
+ 5880 295
= 132 13758
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
imp 13757 13763
imp 13764 89
= 1424 5890
imp 13766 89
all 13767
imp 13768 89
+ 5895 267
= 17 13770
imp 13771 89
all 13772
imp 13773 89
imp 13774 89
imp 13769 13775
imp 13776 89
imp 13777 89
imp 13765 13778
imp 13779 89
imp 13780 89
imp 8553 13781
imp 13782 89
imp 13783 89
imp 253 13784
imp 13785 89
imp 13786 89
imp 237 13787
imp 13788 89
imp 13789 89
all 13790
imp 13791 89
imp 13792 89
all 13793
imp 13794 89
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
= 5 896
imp 3357 13802
= 3364 894
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
imp 3363 13808
imp 13809 89
imp 511 13810
imp 13811 89
imp 13803 13812
imp 13813 89
imp 3357 9900
= 3378 889
imp 13816 89
all 13817
imp 13818 89
imp 13819 89
imp 1836 13820
imp 13821 89
imp 511 13822
imp 13823 89
imp 13815 13824
imp 13825 89
imp 13826 191
imp 13814 13827
imp 13801 13828
imp 9899 13829
imp 13753 13830
imp 3734 13831
imp 13701 13832
imp 9192 13833
all 13834
all 13835
all 13836
imp 4106 8680
all 13838
all 13839
all 13840
= 4321 4115
imp 13842 89
all 13843
imp 13844 89
+ 4120 2020
= 132 13846
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
imp 13845 13851
imp 13852 89
= 4112 4130
imp 13854 89
all 13855
imp 13856 89
+ 4135 2022
= 17 13858
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
imp 13857 13863
imp 13864 89
imp 13865 89
imp 13853 13866
imp 13867 89
imp 13868 89
imp 13841 13869
imp 13870 89
imp 13871 89
imp 253 13872
imp 13873 89
imp 13874 89
imp 237 13875
imp 13876 89
imp 13877 89
all 13878
imp 13879 89
imp 13880 89
all 13881
imp 13882 89
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
all 13887
imp 13888 89
= 2331 4194
imp 13890 89
all 13891
imp 13892 89
+ 4199 293
= 17 13894
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
imp 13893 13899
imp 13900 89
imp 13901 89
imp 9998 13902
imp 13903 89
imp 13904 89
imp 9986 13905
imp 13906 89
imp 13907 89
imp 253 13908
imp 13909 89
imp 13910 89
imp 237 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
= 1411 8686
imp 13926 89
all 13927
imp 13928 89
+ 8691 295
= 132 13930
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
imp 13929 13935
imp 13936 89
= 1424 8701
imp 13938 89
all 13939
imp 13940 89
+ 8706 267
= 17 13942
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
imp 13941 13947
imp 13948 89
imp 13949 89
imp 13937 13950
imp 13951 89
imp 13952 89
imp 8684 13953
imp 13954 89
imp 13955 89
imp 253 13956
imp 13957 89
imp 13958 89
imp 237 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
imp 13967 89
all 13968
imp 13969 89
imp 13970 89
all 13971
imp 13972 89
= 5 894
imp 3357 13974
= 3364 1152
imp 13976 89
all 13977
imp 13978 89
imp 13979 89
imp 3363 13980
imp 13981 89
imp 511 13982
imp 13983 89
imp 13975 13984
imp 13985 89
imp 3357 10056
= 3378 896
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
imp 1836 13992
imp 13993 89
imp 511 13994
imp 13995 89
imp 13987 13996
imp 13997 89
imp 13998 191
imp 13986 13999
imp 13973 14000
imp 13925 14001
imp 13889 14002
imp 13701 14003
imp 6616 14004
imp 9925 14005
all 14006
all 14007
all 14008
all 14009
= 2314 4115
imp 14011 89
all 14012
imp 14013 89
+ 4120 889
= 132 14015
imp 14016 89
all 14017
imp 14018 89
imp 14019 89
imp 14014 14020
imp 14021 89
= 2331 4130
imp 14023 89
all 14024
imp 14025 89
+ 4135 293
= 17 14027
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
imp 14026 14032
imp 14033 89
imp 14034 89
imp 14022 14035
imp 14036 89
imp 14037 89
imp 4110 14038
imp 14039 89
imp 14040 89
imp 253 14041
imp 14042 89
imp 14043 89
imp 237 14044
imp 14045 89
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
all 14053
imp 14054 89
imp 14055 89
all 14056
imp 14057 89
= 1411 4178
imp 14059 89
all 14060
imp 14061 89
+ 4183 295
= 132 14063
imp 14064 89
all 14065
imp 14066 89
imp 14067 89
imp 14062 14068
imp 14069 89
imp 14070 8819
imp 14071 89
imp 14072 89
imp 4175 14073
imp 14074 89
imp 14075 89
imp 253 14076
imp 14077 89
imp 14078 89
imp 237 14079
imp 14080 89
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
all 14088
imp 14089 89
imp 14090 89
all 14091
imp 14092 89
= 5 1152
imp 3357 14094
= 3364 1150
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
imp 3363 14100
imp 14101 89
imp 511 14102
imp 14103 89
imp 14095 14104
imp 14105 89
imp 14106 3390
imp 14093 14107
imp 14058 14108
imp 6729 14109
imp 6616 14110
imp 8238 14111
imp 4245 14112
all 14113
all 14114
all 14115
all 14116
all 14117
= 2719 4548
imp 14119 89
all 14120
imp 14121 89
+ 4553 896
= 17 14123
imp 14124 89
all 14125
imp 14126 89
imp 14127 89
imp 14122 14128
imp 14129 89
imp 14130 89
imp 6757 14131
imp 14132 89
imp 14133 89
imp 6745 14134
imp 14135 89
imp 14136 89
imp 253 14137
imp 14138 89
imp 14139 89
imp 237 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
imp 14145 89
all 14146
imp 14147 89
imp 14148 89
all 14149
imp 14150 89
imp 14151 89
all 14152
imp 14153 89
= 2314 4325
imp 14155 89
all 14156
imp 14157 89
+ 4330 889
= 132 14159
imp 14160 89
all 14161
imp 14162 89
imp 14163 89
imp 14158 14164
imp 14165 89
= 2331 4340
imp 14167 89
all 14168
imp 14169 89
+ 4345 293
= 17 14171
imp 14172 89
all 14173
imp 14174 89
imp 14175 89
imp 14170 14176
imp 14177 89
imp 14178 89
imp 14166 14179
imp 14180 89
imp 14181 89
imp 4319 14182
imp 14183 89
imp 14184 89
imp 253 14185
imp 14186 89
imp 14187 89
imp 237 14188
imp 14189 89
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
all 14200
imp 14201 89
= 5 1150
imp 3357 14203
= 3364 1479
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
imp 3363 14209
imp 14210 89
imp 511 14211
imp 14212 89
imp 14204 14213
imp 14214 89
imp 14215 3390
imp 8945 14216
imp 14202 14217
imp 14154 14218
imp 8238 14219
imp 8242 14220
imp 4249 14221
all 14222
all 14223
all 14224
all 14225
all 14226
all 14227
= 3197 4776
imp 14229 89
all 14230
imp 14231 89
+ 4781 894
= 132 14233
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
imp 14232 14238
imp 14239 89
= 2719 4791
imp 14241 89
all 14242
imp 14243 89
+ 4796 896
= 17 14245
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
imp 14244 14250
imp 14251 89
imp 14252 89
imp 14240 14253
imp 14254 89
imp 14255 89
imp 6886 14256
imp 14257 89
imp 14258 89
imp 253 14259
imp 14260 89
imp 14261 89
imp 237 14262
imp 14263 89
imp 14264 89
all 14265
imp 14266 89
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
all 14271
imp 14272 89
imp 14273 89
all 14274
imp 14275 89
= 2314 4533
imp 14277 89
all 14278
imp 14279 89
+ 4538 889
= 132 14281
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
imp 14280 14286
imp 14287 89
= 2331 4548
imp 14289 89
all 14290
imp 14291 89
+ 4553 293
= 17 14293
imp 14294 89
all 14295
imp 14296 89
imp 14297 89
imp 14292 14298
imp 14299 89
imp 14300 89
imp 14288 14301
imp 14302 89
imp 14303 89
imp 4528 14304
imp 14305 89
imp 14306 89
imp 253 14307
imp 14308 89
imp 14309 89
imp 237 14310
imp 14311 89
imp 14312 89
all 14313
imp 14314 89
imp 14315 89
all 14316
imp 14317 89
imp 14318 89
all 14319
imp 14320 89
imp 14321 89
all 14322
imp 14323 89
= 1411 4325
imp 14325 89
all 14326
imp 14327 89
+ 4330 295
= 132 14329
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
imp 14328 14334
imp 14335 89
= 1424 4340
imp 14337 89
all 14338
imp 14339 89
+ 4345 267
= 17 14341
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
imp 14340 14346
imp 14347 89
imp 14348 89
imp 14336 14349
imp 14350 89
imp 14351 89
imp 4472 14352
imp 14353 89
imp 14354 89
imp 253 14355
imp 14356 89
imp 14357 89
imp 237 14358
imp 14359 89
imp 14360 89
all 14361
imp 14362 89
imp 14363 89
all 14364
imp 14365 89
imp 14366 89
all 14367
imp 14368 89
imp 14369 89
all 14370
imp 14371 89
imp 14372 3391
imp 14324 14373
imp 14276 14374
imp 8242 14375
imp 8258 14376
imp 4438 14377
all 14378
all 14379
all 14380
all 14381
all 14382
all 14383
all 14384
= 5029 2676
imp 14386 89
all 14387
imp 14388 89
= 4773 293
imp 14390 89
all 14391
imp 14392 89
= 3197 5032
imp 14394 89
all 14395
imp 14396 89
+ 5037 894
= 132 14398
imp 14399 89
all 14400
imp 14401 89
imp 14402 89
imp 14397 14403
imp 14404 89
= 2719 5047
imp 14406 89
all 14407
imp 14408 89
+ 5052 896
= 17 14410
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
imp 14409 14415
imp 14416 89
imp 14417 89
imp 14405 14418
imp 14419 89
imp 14420 89
imp 7007 14421
imp 14422 89
imp 14423 89
imp 253 14424
imp 14425 89
imp 14426 89
imp 237 14427
imp 14428 89
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
all 14433
imp 14434 89
imp 14435 89
all 14436
imp 14437 89
imp 14438 89
all 14439
imp 14440 89
= 2314 4776
imp 14442 89
all 14443
imp 14444 89
+ 4781 889
= 132 14446
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
imp 14445 14451
imp 14452 89
= 2331 4791
imp 14454 89
all 14455
imp 14456 89
+ 4796 293
= 17 14458
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
imp 14457 14463
imp 14464 89
imp 14465 89
imp 14453 14466
imp 14467 89
imp 14468 89
imp 4772 14469
imp 14470 89
imp 14471 89
imp 253 14472
imp 14473 89
imp 14474 89
imp 237 14475
imp 14476 89
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
all 14481
imp 14482 89
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
all 14487
imp 14488 89
imp 4832 3336
imp 14490 89
imp 14491 89
imp 253 14492
imp 14493 89
imp 14494 89
imp 237 14495
imp 14496 89
imp 14497 89
all 14498
imp 14499 89
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
all 14507
imp 14508 89
imp 14509 3391
imp 14489 14510
imp 14441 14511
imp 14393 14512
imp 14389 14513
imp 4663 14514
all 14515
all 14516
all 14517
all 14518
all 14519
all 14520
all 14521
all 14522
= 5436 889
imp 14524 89
all 14525
imp 14526 89
= 3197 5288
imp 14528 89
all 14529
imp 14530 89
+ 5293 894
= 132 14532
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
imp 14531 14537
imp 14538 89
= 2719 5303
imp 14540 89
all 14541
imp 14542 89
+ 5308 896
= 17 14544
imp 14545 89
all 14546
imp 14547 89
imp 14548 89
imp 14543 14549
imp 14550 89
imp 14551 89
imp 14539 14552
imp 14553 89
imp 14554 89
imp 7140 14555
imp 14556 89
imp 14557 89
imp 253 14558
imp 14559 89
imp 14560 89
imp 237 14561
imp 14562 89
imp 14563 89
all 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
imp 5088 3284
imp 14576 89
imp 14577 89
imp 253 14578
imp 14579 89
imp 14580 89
imp 237 14581
imp 14582 89
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
all 14587
imp 14588 89
imp 14589 89
all 14590
imp 14591 89
imp 14592 89
all 14593
imp 14594 89
imp 2437 4968
all 14596
all 14597
all 14598
imp 14599 3336
imp 14600 89
imp 14601 89
imp 253 14602
imp 14603 89
imp 14604 89
imp 237 14605
imp 14606 89
imp 14607 89
all 14608
imp 14609 89
imp 14610 89
all 14611
imp 14612 89
imp 14613 89
all 14614
imp 14615 89
imp 14616 89
all 14617
imp 14618 89
imp 14619 3391
imp 14595 14620
imp 14575 14621
imp 2669 14622
imp 14527 14623
imp 4919 14624
all 14625
all 14626
all 14627
all 14628
all 14629
all 14630
all 14631
all 14632
all 14633
imp 5344 3232
imp 14635 89
imp 14636 89
imp 253 14637
imp 14638 89
imp 14639 89
imp 237 14640
imp 14641 89
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
all 14646
imp 14647 89
imp 14648 89
all 14649
imp 14650 89
imp 14651 89
all 14652
imp 14653 89
imp 2675 5225
all 14655
all 14656
all 14657
imp 14658 3284
imp 14659 89
imp 14660 89
imp 253 14661
imp 14662 89
imp 14663 89
imp 237 14664
imp 14665 89
imp 14666 89
all 14667
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
imp 14672 89
all 14673
imp 14674 89
imp 14675 89
all 14676
imp 14677 89
imp 2437 5225
all 14679
all 14680
all 14681
imp 14682 3336
imp 14683 89
imp 14684 89
imp 253 14685
imp 14686 89
imp 14687 89
imp 237 14688
imp 14689 89
imp 14690 89
all 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
imp 14702 3391
imp 14678 14703
imp 14654 14704
imp 2669 14705
imp 3149 14706
imp 5176 14707
all 14708
all 14709
all 14710
all 14711
all 14712
all 14713
all 14714
all 14715
all 14716
all 14717
+ 5445 3156
s 14719
+ 14720 1
= 14721 302
imp 14722 89
all 14723
imp 14724 89
+ 307 14719
= 267 14726
imp 14727 89
all 14728
imp 14729 89
imp 14730 89
imp 14725 14731
imp 14732 89
imp 14733 5478
imp 14734 89
imp 292 14735
imp 276 14736
imp 3153 14737
all 14738
all 14739
all 14740
imp 14741 3232
imp 14742 89
imp 14743 89
imp 253 14744
imp 14745 89
imp 14746 89
imp 237 14747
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
imp 2675 14737
all 14762
all 14763
all 14764
imp 14765 3284
imp 14766 89
imp 14767 89
imp 253 14768
imp 14769 89
imp 14770 89
imp 237 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
all 14780
imp 14781 89
imp 14782 89
all 14783
imp 14784 89
imp 2437 14737
all 14786
all 14787
all 14788
imp 14789 3336
imp 14790 89
imp 14791 89
imp 253 14792
imp 14793 89
imp 14794 89
imp 237 14795
imp 14796 89
imp 14797 89
all 14798
imp 14799 89
imp 14800 89
all 14801
imp 14802 89
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
all 14807
imp 14808 89
imp 14809 3391
imp 14785 14810
imp 14761 14811
imp 2669 14812
imp 3149 14813
imp 5432 14814
all 14815
all 14816
all 14817
all 14818
all 14819
all 14820
all 14821
all 14822
all 14823
all 14824
all 14825
spec 3409 894 3459
spec 14826 896 14827
spec 14718 889 14828
spec 14634 293 14829
spec 14523 295 14830
spec 14385 267 14831
spec 14228 260 14832
spec 14118 283 14833
spec 14010 132 14834
spec 13837 117 14835
spec 13697 17 14836
spec 13573 5 14837
spec 13335 1 14838
mp 3145 14839 3459
mp 3149 14840 3459
mp 2669 14841 3459
mp 3252 14842 3459
mp 3304 14843 3459
mp 3356 14844 3459
mp 3375 14845 3459
mp 3389 14846 3459
mp 191 3459 14847
intro 14848
mp 3464 13096 14849
intro 14850
dne 14851
intro 14852
intro 14853
intro 14854
intro 14855
intro 14856
intro 14857
intro 14858
intro 14859
intro 14860
intro 14861
intro 14862
intro 14863
gen 14864
gen 14865
gen 14866
gen 14867
gen 14868
gen 14869
gen 14870
gen 14871
gen 14872
gen 14873
gen 14874
gen 14875
gen 14876
mp 3458 3463 14877
intro 14878
imp 3126 10919
= 13316 293
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
imp 1877 14885
imp 14886 89
imp 13302 14887
imp 14888 89
imp 14880 14889
imp 14890 89
imp 14891 10919
= 1411 132
imp 14893 89
all 14894
imp 14895 89
+ 293 1695
+ 293 1250
= 14897 14898
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
all 14903
imp 14904 89
+ 889 69
+ 889 70
= 14906 14907
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
all 14912
imp 14913 89
= 2331 5
imp 14915 89
all 14916
imp 14917 89
imp 1831 9900
= 1920 889
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
imp 530 14924
imp 14925 89
imp 378 14926
imp 14927 89
imp 14919 14928
imp 14929 89
imp 14930 9900
all 14931
imp 14918 14932
imp 14914 14933
+ 896 69
= 14935 1945
imp 14936 89
all 14937
imp 14938 89
imp 14939 89
all 14940
imp 14941 89
imp 1831 10056
= 1920 896
imp 14944 89
all 14945
imp 14946 89
imp 14947 89
imp 530 14948
imp 14949 89
imp 378 14950
imp 14951 89
imp 14943 14952
imp 14953 89
imp 14954 1918
all 14955
imp 191 14956
imp 14942 14957
all 14958
spec 1970 267 3459
spec 14959 267 14960
spec 14934 117 14961
* 260 5
+ 17 14963
+ 17 13538
= 14964 14965
imp 14966 89
all 14967
imp 14968 89
imp 14969 89
all 14970
imp 14971 89
spec 2935 117 3459
spec 14972 267 14973
mp 14905 14962 14974
= 2941 132
imp 14976 89
all 14977
imp 14978 89
= 1411 260
imp 14980 89
all 14981
imp 14982 89
= 2331 267
imp 14984 89
all 14985
imp 14986 89
imp 8247 14918
imp 14987 14988
= 2314 5
imp 14990 89
all 14991
imp 14992 89
imp 113 14993
imp 4009 14994
all 14995
spec 130 940 3459
spec 14996 283 14997
spec 14989 117 14998
= 1424 283
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
imp 14983 15004
= 956 3215
imp 15006 89
all 15007
imp 15008 89
+ 3220 283
= 17 15010
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 15009 15015
imp 15016 89
imp 15017 89
imp 13208 15018
imp 15019 89
imp 15020 89
imp 13196 15021
imp 15022 89
imp 15023 89
imp 253 15024
imp 15025 89
imp 15026 89
imp 237 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
all 15033
imp 15034 89
imp 15035 89
all 15036
imp 15037 89
imp 15038 89
all 15039
imp 15040 89
= 1411 5
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
imp 14987 15046
imp 15047 89
imp 15041 15048
imp 13192 15049
imp 13104 15050
= 939 5607
imp 15052 89
all 15053
imp 15054 89
+ 5612 260
= 132 15056
imp 15057 89
all 15058
imp 15059 89
imp 15060 89
imp 15055 15061
imp 15062 89
= 956 5622
imp 15064 89
all 15065
imp 15066 89
+ 5627 283
= 17 15068
imp 15069 89
all 15070
imp 15071 89
imp 15072 89
imp 15067 15073
imp 15074 89
imp 15075 89
imp 15063 15076
imp 15077 89
imp 15078 89
imp 13431 15079
imp 15080 89
imp 15081 89
imp 253 15082
imp 15083 89
imp 15084 89
imp 237 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
all 15097
imp 15098 89
imp 14918 89
imp 4009 15100
imp 15101 89
imp 15099 15102
imp 13427 15103
imp 9683 15104
all 15105
imp 13589 13950
imp 15107 89
imp 15108 89
imp 13577 15109
imp 15110 89
imp 15111 89
imp 253 15112
imp 15113 89
imp 15114 89
imp 237 15115
imp 15116 89
imp 15117 89
all 15118
imp 15119 89
imp 15120 89
all 15121
imp 15122 89
imp 15123 89
all 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
= 939 5875
imp 15130 89
all 15131
imp 15132 89
+ 5880 260
= 132 15134
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
imp 15133 15139
imp 15140 89
imp 15141 8626
imp 15142 89
imp 15143 89
imp 9756 15144
imp 15145 89
imp 15146 89
imp 253 15147
imp 15148 89
imp 15149 89
imp 237 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
all 15162
imp 15163 89
= 2719 17
imp 15165 89
all 15166
imp 15167 89
imp 15168 1612
imp 15169 89
imp 15164 15170
imp 15129 15171
imp 3734 15172
all 15173
all 15174
imp 13705 14073
imp 15176 89
imp 15177 89
imp 253 15178
imp 15179 89
imp 15180 89
imp 237 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
all 15187
imp 15188 89
imp 15189 89
all 15190
imp 15191 89
imp 15192 89
all 15193
imp 15194 89
imp 9851 8766
imp 15196 89
imp 15197 89
imp 253 15198
imp 15199 89
imp 15200 89
imp 237 15201
imp 15202 89
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
all 15210
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
imp 15215 1614
imp 15195 15216
imp 13701 15217
all 15218
all 15219
all 15220
= 956 1479
imp 15222 89
all 15223
imp 15224 89
imp 9986 8870
imp 15226 89
imp 15227 89
imp 253 15228
imp 15229 89
imp 15230 89
imp 237 15231
imp 15232 89
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
imp 15242 89
all 15243
imp 15244 89
imp 15245 1614
imp 9359 15246
imp 15225 15247
all 15248
all 15249
all 15250
all 15251
imp 1149 3799
all 15253
all 15254
all 15255
imp 15256 1440
imp 15257 89
imp 15258 89
imp 253 15259
imp 15260 89
imp 15261 89
imp 237 15262
imp 15263 89
imp 15264 89
all 15265
imp 15266 89
imp 15267 89
all 15268
imp 15269 89
imp 15270 89
all 15271
imp 15272 89
imp 15273 89
all 15274
imp 15275 89
imp 4054 1583
imp 15277 89
imp 15278 89
imp 253 15279
imp 15280 89
imp 15281 89
imp 237 15282
imp 15283 89
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
all 15291
imp 15292 89
imp 15293 89
all 15294
imp 15295 89
imp 15296 1614
imp 15276 15297
imp 1478 15298
all 15299
all 15300
all 15301
all 15302
all 15303
+ 3830 1481
s 15305
+ 15306 1
= 15307 302
imp 15308 89
all 15309
imp 15310 89
+ 307 15305
= 267 15312
imp 15313 89
all 15314
imp 15315 89
imp 15316 89
imp 15311 15317
imp 15318 89
imp 15319 3863
imp 15320 89
imp 292 15321
imp 276 15322
imp 1149 15323
all 15324
all 15325
all 15326
imp 15327 1440
imp 15328 89
imp 15329 89
imp 253 15330
imp 15331 89
imp 15332 89
imp 237 15333
imp 15334 89
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
all 15339
imp 15340 89
imp 15341 89
all 15342
imp 15343 89
imp 15344 89
all 15345
imp 15346 89
imp 1545 15323
all 15348
all 15349
all 15350
imp 15351 1583
imp 15352 89
imp 15353 89
imp 253 15354
imp 15355 89
imp 15356 89
imp 237 15357
imp 15358 89
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
imp 15365 89
all 15366
imp 15367 89
imp 15368 89
all 15369
imp 15370 89
imp 15371 1614
imp 15347 15372
imp 1478 15373
all 15374
all 15375
all 15376
all 15377
all 15378
all 15379
imp 13100 15380
spec 1625 894 3459
spec 15381 896 15382
mp 3145 15383 3459
spec 15304 293 15384
spec 15252 889 15385
spec 15221 267 15386
spec 15175 260 15387
spec 15106 283 15388
spec 15051 132 15389
mp 3149 15390 3459
mp 3252 15391 3459
mp 3304 15392 3459
mp 14983 3459 3459
intro 15394
intro 15395
mp 15005 15393 15396
intro 15397
dne 15398
mp 14983 14999 15399
= 939 132
imp 15401 89
all 15402
imp 15403 89
= 2941 938
imp 15405 89
all 15406
imp 15407 89
= 8243 940
imp 15409 89
all 15410
imp 15411 89
imp 11909 8247
imp 15412 15413
imp 113 9284
imp 11811 15415
all 15416
spec 130 283 3459
spec 15417 709 15418
spec 15414 117 15419
spec 107 283 3459
mp 15408 15420 15421
= 956 117
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
imp 15404 15427
= 956 2737
imp 15429 89
all 15430
imp 15431 89
+ 2742 283
= 17 15433
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
imp 15432 15438
imp 15439 89
imp 15440 89
imp 13260 15441
imp 15442 89
imp 15443 89
imp 13248 15444
imp 15445 89
imp 15446 89
imp 253 15447
imp 15448 89
imp 15449 89
imp 237 15450
imp 15451 89
imp 15452 89
all 15453
imp 15454 89
imp 15455 89
all 15456
imp 15457 89
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
all 15462
imp 15463 89
imp 15003 7799
imp 15465 89
imp 15464 15466
imp 13244 15467
imp 3149 15468
= 939 3200
imp 15470 89
all 15471
imp 15472 89
+ 3205 260
= 132 15474
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
imp 15473 15479
imp 15480 89
imp 15481 15018
imp 15482 89
imp 15483 89
imp 13483 15484
imp 15485 89
imp 15486 89
imp 253 15487
imp 15488 89
imp 15489 89
imp 237 15490
imp 15491 89
imp 15492 89
all 15493
imp 15494 89
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
all 15499
imp 15500 89
imp 15501 89
all 15502
imp 15503 89
imp 11909 89
imp 7868 15505
imp 15506 89
imp 15504 15507
imp 13479 15508
imp 13104 15509
all 15510
imp 9768 13778
imp 15512 89
imp 15513 89
imp 9756 15514
imp 15515 89
imp 15516 89
imp 253 15517
imp 15518 89
imp 15519 89
imp 237 15520
imp 15521 89
imp 15522 89
all 15523
imp 15524 89
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
all 15529
imp 15530 89
imp 15531 89
all 15532
imp 15533 89
imp 8453 15079
imp 15535 89
imp 15536 89
imp 253 15537
imp 15538 89
imp 15539 89
imp 237 15540
imp 15541 89
imp 15542 89
all 15543
imp 15544 89
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
all 15552
imp 15553 89
= 2331 17
imp 15555 89
all 15556
imp 15557 89
imp 15558 1612
imp 15559 89
imp 15554 15560
imp 15534 15561
imp 9683 15562
all 15563
all 15564
imp 9851 13953
imp 15566 89
imp 15567 89
imp 253 15568
imp 15569 89
imp 15570 89
imp 237 15571
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
all 15577
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
imp 15582 89
all 15583
imp 15584 89
imp 8553 15144
imp 15586 89
imp 15587 89
imp 253 15588
imp 15589 89
imp 15590 89
imp 237 15591
imp 15592 89
imp 15593 89
all 15594
imp 15595 89
imp 15596 89
all 15597
imp 15598 89
imp 15599 89
all 15600
imp 15601 89
imp 15602 89
all 15603
imp 15604 89
imp 15605 1614
imp 15585 15606
imp 3734 15607
all 15608
all 15609
all 15610
all 9363
all 15612
all 15613
spec 15304 295 15384
spec 15614 293 15615
spec 15611 283 15616
spec 15565 132 15617
spec 15511 117 15618
spec 15469 17 15619
mp 2669 15620 3459
mp 3304 15621 3459
mp 3356 15622 3459
mp 15404 3459 3459
intro 15624
intro 15625
mp 15428 15623 15626
intro 15627
dne 15628
mp 15404 15422 15629
mp 14979 15400 15630
mp 14896 14975 15631
spec 14892 5 15632
mp 3375 15633 3459
subst 1918 5 267 15634 10887
= 1 5
imp 13327 13020
+ 267 1695
+ 267 1250
= 15638 15639
imp 15640 89
all 15641
imp 15642 89
imp 15643 89
all 15644
imp 15645 89
+ 295 69
+ 295 70
= 15647 15648
imp 15649 89
all 15650
imp 15651 89
imp 15652 89
all 15653
imp 15654 89
imp 1831 13551
= 1920 295
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
imp 530 15661
imp 15662 89
imp 378 15663
imp 15664 89
imp 15656 15665
imp 15666 89
imp 15667 13551
all 15668
imp 11909 15669
imp 15655 15670
+ 293 69
= 15672 1945
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
all 15677
imp 15678 89
imp 1831 10919
= 1920 293
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
imp 530 15685
imp 15686 89
imp 378 15687
imp 15688 89
imp 15680 15689
imp 15690 89
imp 15691 1918
all 15692
imp 191 15693
imp 15679 15694
all 15695
spec 1970 283 3459
spec 15696 283 15697
spec 15671 117 15698
spec 14972 283 14973
mp 15646 15699 15700
mp 15404 15701 15629
spec 15637 1 15702
mp 3389 15703 3459
refl 1
law 15705
subst 15636 1 283 15704 15706
subst 14918 283 1 15707 15399
subst 530 267 5 15635 15708
intro 15709
intro 15710
intro 15711
intro 15712
intro 15713
intro 15714
intro 15715
intro 15716
gen 15717
gen 15718
gen 15719
gen 15720
gen 15721
gen 15722
gen 15723
gen 15724
gen 15725
gen 15726
gen 15727
gen 15728
gen 15729
mp 3410 14879 15730
intro 15731
s 12591
+ 15733 1
= 15734 12591
imp 15735 89
all 15736
imp 15737 89
spec 186 3123 3459
= 25 12591
imp 15740 89
all 15741
imp 15742 89
= 15734 17
imp 15744 89
all 15745
imp 15746 89
* 221 283
s 15748
+ 15749 1
= 15750 117
imp 15751 89
all 15752
imp 15753 89
= 15750 5
imp 15755 89
all 15756
imp 15757 89
imp 126 15758
imp 15754 15759
* 221 260
s 15761
+ 15762 1
= 15763 17
imp 15764 89
all 15765
imp 15766 89
= 15763 5
imp 15768 89
all 15769
imp 15770 89
imp 113 15771
imp 15767 15772
all 15773
spec 130 11366 3459
spec 15774 5 15775
spec 15760 3123 15776
imp 1549 4082
imp 15778 89
imp 15779 89
imp 253 15780
imp 15781 89
imp 15782 89
imp 237 15783
imp 15784 89
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
all 15789
imp 15790 89
imp 15791 89
all 15792
imp 15793 89
imp 15794 89
all 15795
imp 15796 89
imp 12207 1517
all 15798
all 15799
all 15800
= 1424 12214
imp 15802 89
all 15803
imp 15804 89
+ 12219 267
= 132 15806
imp 15807 89
all 15808
imp 15809 89
imp 15810 89
imp 15805 15811
imp 15812 89
imp 15813 12243
imp 15814 89
imp 15815 89
imp 15801 15816
imp 15817 89
imp 15818 89
imp 253 15819
imp 15820 89
imp 15821 89
imp 237 15822
imp 15823 89
imp 15824 89
all 15825
imp 15826 89
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
imp 15833 89
all 15834
imp 15835 89
* 132 267
+ 15837 2149
= 17 15838
* 117 267
+ 132 15840
= 1 15841
imp 15842 89
imp 15839 15843
imp 15844 89
imp 15836 15845
imp 15797 15846
* 17 2022
* 1479 5
+ 15848 15849
s 15850
+ 15851 1
= 15852 302
imp 15853 89
all 15854
imp 15855 89
+ 307 15850
= 267 15857
imp 15858 89
all 15859
imp 15860 89
imp 15861 89
imp 15856 15862
imp 15863 89
* 5 2022
+ 17 15865
s 15866
+ 15867 1
= 15868 321
imp 15869 89
all 15870
imp 15871 89
+ 326 15866
= 283 15873
imp 15874 89
all 15875
imp 15876 89
imp 15877 89
imp 15872 15878
imp 15879 89
imp 15880 89
imp 15864 15881
imp 15882 89
imp 292 15883
imp 276 15884
imp 2270 15885
all 15886
all 15887
all 15888
imp 15889 2350
imp 15890 89
imp 15891 89
imp 253 15892
imp 15893 89
imp 15894 89
imp 237 15895
imp 15896 89
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
all 15901
imp 15902 89
imp 15903 89
all 15904
imp 15905 89
imp 15906 89
all 15907
imp 15908 89
imp 12304 15885
all 15910
all 15911
all 15912
imp 15913 12343
imp 15914 89
imp 15915 89
imp 253 15916
imp 15917 89
imp 15918 89
imp 237 15919
imp 15920 89
imp 15921 89
all 15922
imp 15923 89
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
all 15928
imp 15929 89
imp 15930 89
all 15931
imp 15932 89
* 283 295
* 267 132
+ 15934 15935
= 5 15936
* 132 295
+ 283 15938
= 1 15939
imp 15940 89
imp 15937 15941
imp 15942 89
imp 15933 15943
imp 15909 15944
all 15945
imp 2374 2059
all 15947
all 15948
all 15949
imp 4601 2410
imp 15951 89
imp 15952 89
imp 15950 15953
imp 15954 89
imp 15955 89
imp 253 15956
imp 15957 89
imp 15958 89
imp 237 15959
imp 15960 89
imp 15961 89
all 15962
imp 15963 89
imp 15964 89
all 15965
imp 15966 89
imp 15967 89
all 15968
imp 15969 89
imp 15970 89
all 15971
imp 15972 89
= 255 3198
imp 15974 89
all 15975
imp 15976 89
imp 15977 2059
all 15978
all 15979
all 15980
s 2379
* 15982 117
s 15983
= 939 15984
imp 15985 89
all 15986
imp 15987 89
* 1 15984
+ 15989 260
= 132 15990
imp 15991 89
all 15992
imp 15993 89
imp 15994 89
imp 15988 15995
imp 15996 89
* 15982 5
s 15998
= 956 15999
imp 16000 89
all 16001
imp 16002 89
* 1 15999
+ 16004 283
= 17 16005
imp 16006 89
all 16007
imp 16008 89
imp 16009 89
imp 16003 16010
imp 16011 89
imp 16012 89
imp 15997 16013
imp 16014 89
imp 16015 89
imp 15981 16016
imp 16017 89
imp 16018 89
imp 253 16019
imp 16020 89
imp 16021 89
imp 237 16022
imp 16023 89
imp 16024 89
all 16025
imp 16026 89
imp 16027 89
all 16028
imp 16029 89
imp 16030 89
all 16031
imp 16032 89
imp 16033 89
all 16034
imp 16035 89
* 295 17
+ 1005 16037
= 5 16038
+ 260 294
= 1 16040
imp 16041 89
imp 16039 16042
imp 16043 89
imp 16036 16044
imp 15973 16045
all 16046
all 16047
imp 2441 3336
imp 16049 89
imp 16050 89
imp 253 16051
imp 16052 89
imp 16053 89
imp 237 16054
imp 16055 89
imp 16056 89
all 16057
imp 16058 89
imp 16059 89
all 16060
imp 16061 89
imp 16062 89
all 16063
imp 16064 89
imp 16065 89
all 16066
imp 16067 89
= 255 4111
imp 16069 89
all 16070
imp 16071 89
imp 16072 2309
all 16073
all 16074
all 16075
s 2442
* 16077 117
s 16078
= 939 16079
imp 16080 89
all 16081
imp 16082 89
* 1 16079
+ 16084 260
= 132 16085
imp 16086 89
all 16087
imp 16088 89
imp 16089 89
imp 16083 16090
imp 16091 89
* 16077 5
s 16093
= 956 16094
imp 16095 89
all 16096
imp 16097 89
* 1 16094
+ 16099 283
= 17 16100
imp 16101 89
all 16102
imp 16103 89
imp 16104 89
imp 16098 16105
imp 16106 89
imp 16107 89
imp 16092 16108
imp 16109 89
imp 16110 89
imp 16076 16111
imp 16112 89
imp 16113 89
imp 253 16114
imp 16115 89
imp 16116 89
imp 237 16117
imp 16118 89
imp 16119 89
all 16120
imp 16121 89
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
all 16126
imp 16127 89
imp 16128 89
all 16129
imp 16130 89
* 117 889
* 293 17
+ 16132 16133
= 5 16134
* 17 889
+ 117 16136
= 1 16137
imp 16138 89
imp 16135 16139
imp 16140 89
imp 16131 16141
imp 16068 16142
all 16143
all 16144
all 16145
imp 1149 2714
all 16147
all 16148
all 16149
imp 16150 1440
imp 16151 89
imp 16152 89
imp 253 16153
imp 16154 89
imp 16155 89
imp 237 16156
imp 16157 89
imp 16158 89
all 16159
imp 16160 89
imp 16161 89
all 16162
imp 16163 89
imp 16164 89
all 16165
imp 16166 89
imp 16167 89
all 16168
imp 16169 89
imp 3033 2714
all 16171
all 16172
all 16173
imp 16174 3072
imp 16175 89
imp 16176 89
imp 253 16177
imp 16178 89
imp 16179 89
imp 237 16180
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
* 117 896
* 889 17
+ 16195 16196
= 5 16197
+ 117 1274
= 1 16199
imp 16200 89
imp 16198 16201
imp 16202 89
imp 16194 16203
imp 16170 16204
all 16205
all 16206
all 16207
all 16208
+ 3155 1153
s 16210
+ 16211 1
= 16212 302
imp 16213 89
all 16214
imp 16215 89
+ 307 16210
= 267 16217
imp 16218 89
all 16219
imp 16220 89
imp 16221 89
imp 16216 16222
imp 16223 89
imp 16224 3188
imp 16225 89
imp 292 16226
imp 276 16227
imp 1149 16228
all 16229
all 16230
all 16231
imp 16232 1440
imp 16233 89
imp 16234 89
imp 253 16235
imp 16236 89
imp 16237 89
imp 237 16238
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
imp 16249 89
all 16250
imp 16251 89
imp 3033 16228
all 16253
all 16254
all 16255
imp 16256 3072
imp 16257 89
imp 16258 89
imp 253 16259
imp 16260 89
imp 16261 89
imp 237 16262
imp 16263 89
imp 16264 89
all 16265
imp 16266 89
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
all 16271
imp 16272 89
imp 16273 89
all 16274
imp 16275 89
* 117 894
+ 16277 3094
= 5 16278
+ 117 895
= 1 16280
imp 16281 89
imp 16279 16282
imp 16283 89
imp 16276 16284
imp 16252 16285
all 16286
all 16287
all 16288
all 16289
all 16290
spec 3110 260 3459
spec 16291 283 16292
spec 16209 132 16293
spec 16146 117 16294
spec 16048 17 16295
spec 15946 5 16296
spec 15847 1 16297
mp 1460 16298 3459
mp 3092 16299 3459
mp 3096 3459 3459
intro 16301
intro 16302
mp 3101 16300 16303
intro 16304
dne 16305
subst 1918 5 3095 16306 10887
s 15837
+ 16308 1
= 16309 15838
imp 16310 89
all 16311
imp 16312 89
= 15734 16308
imp 16314 89
all 16315
imp 16316 89
s 15934
= 15750 16318
imp 16319 89
all 16320
imp 16321 89
+ 16318 1
= 16323 5
imp 16324 89
all 16325
imp 16326 89
imp 16327 15758
imp 16322 16328
s 3093
spec 15774 16330 15775
spec 16329 3095 16331
= 12592 15837
imp 16333 89
all 16334
imp 16335 89
+ 15748 1
= 16337 5
imp 16338 89
all 16339
imp 16340 89
= 15750 6
imp 16342 89
all 16343
imp 16344 89
imp 16341 16345
spec 180 3123 3459
spec 16346 3093 16347
= 12592 12591
imp 16349 89
all 16350
imp 16351 89
= 16337 15748
imp 16353 89
all 16354
imp 16355 89
imp 16341 16341
imp 16356 16357
+ 15761 1
= 16359 17
imp 16360 89
all 16361
imp 16362 89
= 16359 5
imp 16364 89
all 16365
imp 16366 89
imp 113 16367
imp 16363 16368
all 16369
spec 130 3123 3459
spec 16370 3123 16371
spec 16358 3093 16372
= 3123 3123
= 12591 1
imp 16375 16341
spec 115 3123 3459
spec 16376 3123 16377
refl 3123
law 16379
mp 16374 16378 16380
mp 16352 16373 16381
+ 15935 1
= 16383 15837
imp 16384 89
all 16385
imp 16386 89
= 12592 15935
imp 16388 89
all 16389
imp 16390 89
= 16337 1006
imp 16392 89
all 16393
imp 16394 89
+ 1006 1
= 16396 5
imp 16397 89
all 16398
imp 16399 89
imp 16400 16341
imp 16395 16401
spec 16370 2149 16371
spec 16402 3093 16403
= 133 132
imp 16405 89
all 16406
imp 16407 89
= 11474 5
imp 16409 89
all 16410
imp 16411 89
= 16337 296
imp 16413 89
all 16414
imp 16415 89
imp 16412 16416
imp 2940 16417
= 222 293
imp 16419 89
all 16420
imp 16421 89
= 12003 8436
imp 16423 89
all 16424
imp 16425 89
imp 113 16426
imp 16422 16427
all 16428
spec 12678 260 12679
spec 16429 117 16430
spec 16418 117 16431
mp 3122 16432 3459
spec 97 117 3459
mp 16408 16433 16434
mp 16391 16404 16435
= 2149 3093
= 15935 1
imp 16438 16400
spec 115 2149 3459
spec 16439 3093 16440
* 1 267
= 2624 16442
spec 66 260 3459
spec 16443 117 16444
mp 16437 16441 16445
mp 16387 16436 16446
mp 16336 16382 16447
mp 16336 16348 16448
mp 16317 16332 16449
+ 15837 51
+ 16451 1
= 16452 15838
imp 16453 89
all 16454
imp 16455 89
= 16309 16451
imp 16457 89
all 16458
imp 16459 89
+ 15934 51
= 16323 16461
imp 16462 89
all 16463
imp 16464 89
+ 16461 1
= 16466 5
imp 16467 89
all 16468
imp 16469 89
imp 16470 16327
imp 16465 16471
s 1005
+ 16473 1
= 16474 17
imp 16475 89
all 16476
imp 16477 89
= 16474 5
imp 16479 89
all 16480
imp 16481 89
imp 113 16482
imp 16478 16483
all 16484
+ 3093 51
spec 130 16330 3459
spec 16485 16486 16487
spec 16472 3095 16488
= 16330 16486
= 16308 1
imp 16491 16327
spec 115 16330 3459
spec 16492 16486 16493
+ 51 3093
= 1 16451
+ 15837 1
+ 1 15837
= 16497 16498
spec 15 3093 3459
spec 16499 51 16500
refl 16486
law 16502
subst 16496 16486 16495 16501 16503
= 16451 1
+ 3093 0
s 16506
+ 15837 0
s 16508
= 16509 198
add0 3093
law 16511
refl 16507
law 16513
subst 16510 16506 3093 16512 16514
addS 3093 0
law 16516
subst 16505 16507 16330 16515 16517
subst 16496 16486 16330 16518 16503
subst 16491 16486 16495 16501 16519
subst 16491 16495 16486 16504 16520
mp 16490 16494 16521
mp 16460 16489 16522
+ 15838 1
= 16524 15838
imp 16525 89
all 16526
imp 16527 89
= 16466 15936
imp 16529 89
all 16530
imp 16531 89
+ 15936 1
= 16533 5
imp 16534 89
all 16535
imp 16536 89
imp 16537 16470
imp 16532 16538
+ 1005 51
+ 16540 1
= 16541 17
imp 16542 89
all 16543
imp 16544 89
= 16541 5
imp 16546 89
all 16547
imp 16548 89
imp 113 16549
imp 16545 16550
all 16551
spec 130 16486 3459
spec 16552 3095 16553
spec 16539 3095 16554
= 238 2149
imp 16556 89
all 16557
imp 16558 89
= 16497 15837
imp 16560 89
all 16561
imp 16562 89
+ 15934 1
= 16564 15934
imp 16565 89
all 16566
imp 16567 89
+ 15934 5
= 16466 16569
imp 16570 89
all 16571
imp 16572 89
imp 382 16573
imp 16568 16574
+ 1005 1
= 16576 1005
imp 16577 89
all 16578
imp 16579 89
+ 1005 17
+ 16581 1
+ 1005 5
= 16582 16583
imp 16584 89
all 16585
imp 16586 89
imp 113 16587
imp 16580 16588
all 16589
* 267 889
+ 16591 1
= 16592 117
imp 16593 89
all 16594
imp 16595 89
+ 16591 17
+ 16597 1
= 16598 140
imp 16599 89
all 16600
imp 16601 89
imp 113 16602
imp 16596 16603
all 16604
all 16605
spec 149 3093 3459
spec 16606 3093 16607
spec 16590 51 16608
spec 16575 3094 16609
spec 97 3093 3459
mp 16563 16610 16611
= 238 2622
imp 16613 89
all 16614
imp 16615 89
imp 382 16616
imp 2885 16617
spec 389 283 3459
spec 16618 17 16619
+ 11940 1
+ 260 51
= 16621 16622
imp 16623 89
all 16624
imp 16625 89
+ 11964 1
= 16627 4022
imp 16628 89
all 16629
imp 16630 89
imp 16631 2885
= 16627 18
imp 16633 89
all 16634
imp 16635 89
imp 16636 378
all 16637
spec 171 51 3459
spec 16638 283 16639
spec 16632 51 16640
= 222 16622
imp 16642 89
all 16643
imp 16644 89
= 16621 221
imp 16646 89
all 16647
imp 16648 89
= 222 5
imp 16650 89
all 16651
imp 16652 89
= 16621 5
imp 16654 89
all 16655
imp 16656 89
imp 16653 16657
imp 16649 16658
= 16621 17
imp 16660 89
all 16661
imp 16662 89
imp 113 16657
imp 16663 16664
all 16665
spec 130 11940 3459
spec 16666 221 16667
spec 16659 2174 16668
= 11940 221
imp 11976 16657
spec 115 11940 3459
spec 16671 221 16672
mp 16670 16673 12991
mp 16649 16669 16674
* 267 267
+ 16676 1
= 16677 16622
imp 16678 89
all 16679
imp 16680 89
= 222 16676
imp 16682 89
all 16683
imp 16684 89
* 295 295
= 222 16686
imp 16687 89
all 16688
imp 16689 89
+ 16686 1
= 16691 5
imp 16692 89
all 16693
imp 16694 89
imp 16695 16653
imp 16690 16696
imp 113 16653
imp 1375 16698
all 16699
spec 130 221 3459
spec 16700 2173 16701
spec 16697 2174 16702
s 221
s 16704
+ 16705 1
= 16706 16676
imp 16707 89
all 16708
imp 16709 89
= 222 16705
imp 16711 89
all 16712
imp 16713 89
= 16706 5
imp 16715 89
all 16716
imp 16717 89
imp 16718 16653
imp 16714 16719
spec 16700 16705 16701
spec 16720 2173 16721
+ 221 221
= 16723 16705
spec 16712 221 3459
= 16723 1
+ 51 11940
+ 51 16727
= 1 16705
= 16705 1
+ 16727 51
= 16731 1
+ 11940 51
+ 51 16733
= 16734 238
+ 51 238
= 16621 16736
+ 51 8
= 16627 16738
all 16739
spec 23 51 3459
spec 16740 51 16741
spec 16737 51 16742
refl 16734
law 16744
subst 16735 16733 16727 16743 16745
+ 16727 1
+ 51 16621
= 16747 16748
spec 16740 11940 16741
spec 16749 51 16750
subst 16732 16734 16728 16746 16751
s 16727
= 1 16731
+ 16727 0
s 16755
= 16756 198
add0 16727
law 16758
refl 16756
law 16760
subst 16757 16755 16727 16759 16761
addS 16727 0
law 16763
subst 16732 16756 16753 16762 16764
refl 16731
law 16766
subst 16754 16731 16753 16765 16767
= 16705 198
= 16704 1
s 11940
= 1 16733
= 16733 1
+ 11940 0
s 16774
= 16775 198
add0 11940
law 16777
refl 16775
law 16779
subst 16776 16774 11940 16778 16780
addS 11940 0
law 16782
subst 16773 16775 16771 16781 16783
refl 16733
law 16785
subst 16772 16733 16771 16784 16786
= 16704 198
refl 16704
law 16789
subst 16788 221 11940 11990 16790
subst 16770 16771 16733 16787 16791
subst 16770 16733 16727 16743 16792
refl 16705
law 16794
subst 16769 16704 16727 16793 16795
subst 16730 16753 16731 16768 16796
subst 16730 16731 16728 16752 16797
subst 16729 16705 16728 16798 16795
+ 11940 11940
spec 16737 11940 16742
+ 11940 221
= 16802 16621
refl 16802
law 16804
subst 16803 221 11940 11990 16805
+ 1 221
= 16723 16807
refl 16723
law 16809
subst 16808 221 11940 11990 16810
subst 16726 16802 16800 16806 16811
subst 16726 16800 16728 16801 16812
subst 16726 16728 16705 16799 16813
mp 16724 16725 16814
intro 16815
mp 16714 16722 16816
* 221 221
+ 16818 1
= 16819 16676
imp 16820 89
all 16821
imp 16822 89
= 16706 16818
imp 16824 89
all 16825
imp 16826 89
= 16819 5
imp 16828 89
all 16829
imp 16830 89
imp 16831 16718
imp 16827 16832
= 16706 17
imp 16834 89
all 16835
imp 16836 89
imp 113 16718
imp 16837 16838
all 16839
spec 130 16705 3459
spec 16840 16818 16841
spec 16833 2173 16842
= 16705 16818
imp 16730 16718
spec 115 16705 3459
spec 16845 16818 16846
= 1 16818
= 16818 1
* 11940 11940
= 16850 1
* 51 11940
+ 16852 16852
= 16853 1
+ 11940 16852
= 16855 16621
= 16852 1
* 51 238
+ 12994 55
= 16858 16859
* 51 8
+ 239 55
= 16861 16862
all 16863
spec 74 51 3459
spec 16864 51 16865
spec 16860 51 16866
subst 16857 12995 11940 13008 16867
refl 16855
law 16869
subst 16856 16852 11940 16868 16870
+ 1 16852
= 16853 16872
refl 16853
law 16874
subst 16873 16852 11940 16868 16875
subst 16854 16855 16800 16871 16876
spec 11963 11940 11970
subst 16851 16853 16800 16877 16878
subst 16851 16800 16728 16801 16879
* 11940 221
= 16881 11961
refl 16881
law 16883
subst 16882 221 11940 11990 16884
* 1 221
= 16818 16886
refl 16818
law 16888
subst 16887 221 11940 11990 16889
subst 16849 16881 16850 16885 16890
subst 16849 16850 16728 16880 16891
subst 16848 16818 16728 16892 16889
subst 16730 16728 16818 16893 16798
mp 16844 16847 16894
mp 16827 16843 16895
= 16677 16676
imp 16897 89
all 16898
imp 16899 89
= 16819 16686
imp 16901 89
all 16902
imp 16903 89
imp 16695 16831
imp 16904 16905
= 16819 17
imp 16907 89
all 16908
imp 16909 89
imp 113 16831
imp 16910 16911
all 16912
spec 130 16818 3459
spec 16913 2173 16914
spec 16906 2173 16915
= 16819 296
imp 16917 89
all 16918
imp 16919 89
imp 16653 16920
imp 2940 16921
spec 16429 221 16430
spec 16922 260 16923
mp 3122 16924 3459
mp 3122 16925 3459
mp 16823 16916 16926
= 2173 2173
= 16676 1
imp 16929 16695
spec 115 2173 3459
spec 16930 2173 16931
refl 2173
law 16933
mp 16928 16932 16934
mp 16900 16927 16935
mp 16823 16896 16936
mp 16710 16817 16937
mp 16685 16703 16938
spec 16930 2174 16931
mp 2175 16940 3459
mp 16681 16939 16941
mp 16645 16675 16942
mp 16626 16641 16943
mp 13537 16620 16944
= 11474 117
imp 16946 89
all 16947
imp 16948 89
imp 11490 382
imp 13537 16950
imp 113 382
imp 378 16952
all 16953
spec 130 51 3459
spec 16954 132 16955
spec 16951 17 16956
= 0 132
imp 16958 89
= 2 283
imp 16960 89
all 16961
imp 16962 89
spec 9263 132 9264
spec 102 132 3459
mp 16963 16964 16965
subst 196 0 132 3459 10894
mp 3126 3459 16967
intro 16968
mp 16959 16966 16969
mp 13302 16957 16970
imp 4066 1580
imp 16972 89
imp 16973 89
imp 1549 16974
imp 16975 89
imp 16976 89
imp 253 16977
imp 16978 89
imp 16979 89
imp 237 16980
imp 16981 89
imp 16982 89
all 16983
imp 16984 89
imp 16985 89
all 16986
imp 16987 89
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
all 16992
imp 16993 89
imp 16994 11490
imp 15889 2600
imp 16996 89
imp 16997 89
imp 253 16998
imp 16999 89
imp 17000 89
imp 237 17001
imp 17002 89
imp 17003 89
all 17004
imp 17005 89
imp 17006 89
all 17007
imp 17008 89
imp 17009 89
all 17010
imp 17011 89
imp 17012 89
all 17013
imp 17014 89
imp 17015 8247
all 17016
imp 893 2059
all 17018
all 17019
all 17020
imp 17021 975
imp 17022 89
imp 17023 89
imp 253 17024
imp 17025 89
imp 17026 89
imp 237 17027
imp 17028 89
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
all 17033
imp 17034 89
imp 17035 89
all 17036
imp 17037 89
imp 17038 89
all 17039
imp 17040 89
imp 17041 126
all 17042
all 17043
+ 2272 897
s 17045
+ 17046 1
= 17047 302
imp 17048 89
all 17049
imp 17050 89
+ 307 17045
= 267 17052
imp 17053 89
all 17054
imp 17055 89
imp 17056 89
imp 17051 17057
imp 17058 89
imp 17059 2305
imp 17060 89
imp 292 17061
imp 276 17062
imp 893 17063
all 17064
all 17065
all 17066
imp 17067 975
imp 17068 89
imp 17069 89
imp 253 17070
imp 17071 89
imp 17072 89
imp 237 17073
imp 17074 89
imp 17075 89
all 17076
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
imp 17087 126
all 17088
all 17089
all 17090
imp 2940 17091
spec 3117 260 3459
spec 17092 283 17093
mp 3122 17094 3459
spec 17044 132 17095
spec 17017 117 17096
spec 16995 17 17097
mp 1460 17098 3459
mp 16949 16971 17099
mp 641 16945 17100
mp 16559 16612 17101
mp 16456 16555 17102
= 3095 3095
= 15838 1
imp 17105 16537
spec 115 3095 3459
spec 17106 3095 17107
refl 3095
law 17109
mp 17104 17108 17110
mp 16528 17103 17111
mp 16456 16523 17112
mp 16313 16450 17113
subst 15758 3095 5 16307 17114
mp 15747 15777 17115
= 5 3123
imp 1462 126
spec 115 5 3459
spec 17118 3123 17119
= 1 12591
subst 17121 3123 5 3459 16380
mp 17117 17120 17122
mp 15743 17116 17123
mp 15738 15739 17124
intro 17125
dne 17126
mp 3129 3459 17127
intro 17128
= 117 51
imp 17130 12868
imp 259 1189
all 17132
all 17133
all 17134
= 1411 224
imp 17136 89
all 17137
imp 17138 89
+ 229 295
= 132 17140
imp 17141 89
all 17142
imp 17143 89
imp 17144 89
imp 17139 17145
imp 17146 89
= 1424 240
imp 17148 89
all 17149
imp 17150 89
+ 245 267
= 17 17152
imp 17153 89
all 17154
imp 17155 89
imp 17156 89
imp 17151 17157
imp 17158 89
imp 17159 89
imp 17147 17160
imp 17161 89
imp 17162 89
imp 17135 17163
imp 17164 89
imp 17165 89
imp 253 17166
imp 17167 89
imp 17168 89
imp 237 17169
imp 17170 89
imp 17171 89
all 17172
imp 17173 89
imp 17174 89
all 17175
imp 17176 89
imp 17177 89
all 17178
imp 17179 89
imp 17180 89
all 17181
imp 17182 89
imp 259 1517
all 17184
all 17185
all 17186
= 2331 224
imp 17188 89
all 17189
imp 17190 89
+ 229 293
= 132 17192
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
imp 17191 17197
imp 17198 89
imp 17199 1340
imp 17200 89
imp 17201 89
imp 17187 17202
imp 17203 89
imp 17204 89
imp 253 17205
imp 17206 89
imp 17207 89
imp 237 17208
imp 17209 89
imp 17210 89
all 17211
imp 17212 89
imp 17213 89
all 17214
imp 17215 89
imp 17216 89
all 17217
imp 17218 89
imp 17219 89
all 17220
imp 17221 89
= 132 51
imp 17223 197
imp 17224 89
imp 17222 17225
imp 259 15885
all 17227
all 17228
all 17229
imp 17230 1343
imp 17231 89
imp 17232 89
imp 253 17233
imp 17234 89
imp 17235 89
imp 237 17236
imp 17237 89
imp 17238 89
all 17239
imp 17240 89
imp 17241 89
all 17242
imp 17243 89
imp 17244 89
all 17245
imp 17246 89
imp 17247 89
all 17248
imp 17249 89
imp 17250 1366
all 17251
+ 2021 1275
s 17253
+ 17254 1
= 17255 302
imp 17256 89
all 17257
imp 17258 89
+ 307 17253
= 267 17260
imp 17261 89
all 17262
imp 17263 89
imp 17264 89
imp 17259 17265
imp 17266 89
imp 17267 2055
imp 17268 89
imp 292 17269
imp 276 17270
imp 259 17271
all 17272
all 17273
all 17274
imp 17275 1343
imp 17276 89
imp 17277 89
imp 253 17278
imp 17279 89
imp 17280 89
imp 237 17281
imp 17282 89
imp 17283 89
all 17284
imp 17285 89
imp 17286 89
all 17287
imp 17288 89
imp 17289 89
all 17290
imp 17291 89
imp 17292 89
all 17293
imp 17294 89
imp 17295 1366
all 17296
all 17297
spec 1370 260 3459
spec 17298 283 17299
spec 17252 117 17300
spec 17226 17 17301
imp 9105 1517
all 17303
all 17304
all 17305
= 2331 9111
imp 17307 89
all 17308
imp 17309 89
+ 9116 293
= 132 17311
imp 17312 89
all 17313
imp 17314 89
imp 17315 89
imp 17310 17316
imp 17317 89
= 1411 9126
imp 17319 89
all 17320
imp 17321 89
+ 9131 295
= 17 17323
imp 17324 89
all 17325
imp 17326 89
imp 17327 89
imp 17322 17328
imp 17329 89
imp 17330 89
imp 17318 17331
imp 17332 89
imp 17333 89
imp 17306 17334
imp 17335 89
imp 17336 89
imp 253 17337
imp 17338 89
imp 17339 89
imp 237 17340
imp 17341 89
imp 17342 89
all 17343
imp 17344 89
imp 17345 89
all 17346
imp 17347 89
imp 17348 89
all 17349
imp 17350 89
imp 17351 89
all 17352
imp 17353 89
subst 17354 132 0 3459 3459
mp 17183 17302 17355
mp 17130 3459 3459
intro 17357
intro 17358
mp 17131 17356 17359
intro 17360
dne 17361
subst 2880 117 51 17362 10875
subst 12984 51 117 17363 13016
subst 1462 3123 221 17364 17122
subst 17105 5 221 17365 16307
+ 16442 2149
= 267 17367
* 51 267
+ 17369 13538
= 267 17370
mp 17131 17356 12962
intro 17372
dne 17373
subst 1891 17 0 17374 12967
* 260 0
+ 17369 17376
= 1 17377
* 51 260
* 283 0
+ 17379 17380
= 17377 1
+ 260 0
add0 260
law 17384
+ 260 17380
+ 267 17376
= 17387 8243
mul0 283
law 17389
refl 17386
law 17391
subst 17388 17380 0 17390 17392
+ 1 17376
= 17377 17394
spec 56 260 3459
refl 17381
law 17397
subst 17395 17379 260 17396 17398
subst 17382 17386 17383 17393 17399
subst 17382 17383 260 17385 17400
subst 17378 17381 260 17401 17398
subst 17371 0 17 17375 17402
subst 17368 51 117 17363 17403
subst 9731 3095 221 17366 17404
mp 3125 3459 17405
mp 3126 17406 3459
intro 17407
mp 3129 3459 17408
intro 17409
mp 3127 17129 17410
intro 17411
dne 17412
intro 17413
intro 17414
intro 17415
intro 17416
intro 17417
gen 17418
gen 17419
gen 17420
gen 17421
gen 17422
gen 17423
gen 17424
mp 3141 15732 17425
intro 17426
imp 1145 1611
all 17428
all 17429
imp 3114 17430
all 17431
imp 1363 102
all 17433
all 17434
ind 3114
spec 102 1 3459
intro 17437
gen 17438
gen 17439
mp 17435 17436 17440
* 17 1152
+ 17442 10987
s 17443
+ 17444 1
= 17445 302
imp 17446 89
all 17447
imp 17448 89
+ 307 17443
= 267 17450
imp 17451 89
all 17452
imp 17453 89
imp 17454 89
imp 17449 17455
imp 17456 89
* 5 1152
+ 17 17458
s 17459
+ 17460 1
= 17461 321
imp 17462 89
all 17463
imp 17464 89
+ 326 17459
= 283 17466
imp 17467 89
all 17468
imp 17469 89
imp 17470 89
imp 17465 17471
imp 17472 89
imp 17473 89
imp 17457 17474
imp 17475 89
imp 292 17476
imp 276 17477
imp 12081 17478
all 17479
all 17480
all 17481
= 1424 12088
imp 17483 89
all 17484
imp 17485 89
+ 12093 267
= 132 17487
imp 17488 89
all 17489
imp 17490 89
imp 17491 89
imp 17486 17492
imp 17493 89
imp 17494 12117
imp 17495 89
imp 17496 89
imp 17482 17497
imp 17498 89
imp 17499 89
imp 253 17500
imp 17501 89
imp 17502 89
imp 237 17503
imp 17504 89
imp 17505 89
all 17506
imp 17507 89
imp 17508 89
all 17509
imp 17510 89
imp 17511 89
all 17512
imp 17513 89
imp 17514 89
all 17515
imp 17516 89
* 5 267
+ 17518 13538
= 132 17519
+ 5 16442
= 17 17521
imp 17522 89
imp 17520 17523
imp 17524 89
imp 17525 89
imp 1603 17526
imp 17527 89
imp 17528 89
all 17529
imp 17530 89
imp 17531 89
all 17532
imp 17533 89
imp 17517 17534
* 5 295
+ 17536 2624
= 117 17537
* 1 295
+ 5 17539
= 17 17540
imp 17541 89
imp 17538 17542
imp 17543 89
imp 17544 89
imp 17015 17545
imp 17546 89
imp 17547 89
all 17548
imp 17549 89
imp 17550 89
all 17551
imp 17552 89
imp 3092 17553
all 17554
imp 1000 1517
all 17556
all 17557
all 17558
imp 17559 1125
imp 17560 89
imp 17561 89
imp 253 17562
imp 17563 89
imp 17564 89
imp 237 17565
imp 17566 89
imp 17567 89
all 17568
imp 17569 89
imp 17570 89
all 17571
imp 17572 89
imp 17573 89
all 17574
imp 17575 89
imp 17576 89
all 17577
imp 17578 89
imp 2063 1228
imp 17580 89
imp 17581 89
imp 253 17582
imp 17583 89
imp 17584 89
imp 237 17585
imp 17586 89
imp 17587 89
all 17588
imp 17589 89
imp 17590 89
all 17591
imp 17592 89
imp 17593 89
all 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
+ 316 8361
= 117 17600
* 1 293
+ 5 17602
= 17 17603
imp 17604 89
imp 17601 17605
imp 17606 89
imp 17607 89
imp 17599 17608
imp 17609 89
imp 17610 89
all 17611
imp 17612 89
imp 17613 89
all 17614
imp 17615 89
imp 17579 17616
all 17617
all 17618
+ 15848 897
s 17620
+ 17621 1
= 17622 302
imp 17623 89
all 17624
imp 17625 89
+ 307 17620
= 267 17627
imp 17628 89
all 17629
imp 17630 89
imp 17631 89
imp 17626 17632
imp 17633 89
imp 17634 15881
imp 17635 89
imp 292 17636
imp 276 17637
imp 1000 17638
all 17639
all 17640
all 17641
imp 17642 1125
imp 17643 89
imp 17644 89
imp 253 17645
imp 17646 89
imp 17647 89
imp 237 17648
imp 17649 89
imp 17650 89
all 17651
imp 17652 89
imp 17653 89
all 17654
imp 17655 89
imp 17656 89
all 17657
imp 17658 89
imp 17659 89
all 17660
imp 17661 89
+ 2272 1153
s 17663
+ 17664 1
= 17665 302
imp 17666 89
all 17667
imp 17668 89
+ 307 17663
= 267 17670
imp 17671 89
all 17672
imp 17673 89
imp 17674 89
imp 17669 17675
imp 17676 89
imp 17677 2305
imp 17678 89
imp 292 17679
imp 276 17680
imp 1149 17681
all 17682
all 17683
all 17684
imp 17685 1228
imp 17686 89
imp 17687 89
imp 253 17688
imp 17689 89
imp 17690 89
imp 237 17691
imp 17692 89
imp 17693 89
all 17694
imp 17695 89
imp 17696 89
all 17697
imp 17698 89
imp 17699 89
all 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
* 5 889
+ 17706 1250
= 117 17707
* 1 889
+ 5 17709
= 17 17710
imp 17711 89
imp 17708 17712
imp 17713 89
imp 17714 89
imp 17705 17715
imp 17716 89
imp 17717 89
all 17718
imp 17719 89
imp 17720 89
all 17721
imp 17722 89
imp 17662 17723
all 17724
all 17725
all 17726
spec 1272 132 3459
spec 17727 117 17728
spec 17619 17 17729
spec 17555 5 17730
spec 17535 1 17731
mp 1145 17732 3459
subst 1891 17 1254 3459 12967
+ 17 17518
= 7 17735
imp 17736 89
all 17737
imp 17738 89
= 956 6
imp 17740 89
all 17741
imp 17742 89
= 939 173
imp 17744 89
all 17745
imp 17746 89
imp 191 7798
imp 17747 17748
imp 113 11909
imp 7794 17750
all 17751
spec 130 707 3459
spec 17752 198 17753
spec 17749 1254 17754
= 939 6
imp 17756 89
all 17757
imp 17758 89
imp 11490 17759
spec 180 132 3459
spec 17760 1 17761
imp 7071 1580
imp 17763 89
imp 17764 89
imp 1549 17765
imp 17766 89
imp 17767 89
imp 253 17768
imp 17769 89
imp 17770 89
imp 237 17771
imp 17772 89
imp 17773 89
all 17774
imp 17775 89
imp 17776 89
all 17777
imp 17778 89
imp 17779 89
all 17780
imp 17781 89
imp 17782 89
all 17783
imp 17784 89
imp 17785 11490
spec 17017 5 3459
spec 17786 1 17787
mp 1248 17788 3459
mp 16412 17762 17789
mp 17743 17755 17790
* 17 267
+ 17792 14963
= 174 17793
imp 17794 89
all 17795
imp 17796 89
imp 17739 89
imp 17797 17798
* 117 295
+ 17800 2622
= 255 17801
imp 17802 89
all 17803
imp 17804 89
+ 117 17536
= 7 17806
imp 17807 89
all 17808
imp 17809 89
imp 17810 89
imp 17805 17811
imp 17812 89
imp 17785 17813
imp 2940 17814
= 174 297
imp 17816 89
all 17817
imp 17818 89
= 7 317
imp 17820 89
all 17821
imp 17822 89
imp 17823 89
imp 17819 17824
imp 17825 89
imp 17015 17826
imp 16422 17827
all 17828
= 222 889
imp 17830 89
all 17831
imp 17832 89
+ 16136 8436
= 174 17834
imp 17835 89
all 17836
imp 17837 89
+ 17 17706
= 7 17839
imp 17840 89
all 17841
imp 17842 89
imp 17843 89
imp 17838 17844
imp 17845 89
imp 17041 17846
imp 17833 17847
all 17848
all 17849
= 222 896
imp 17851 89
all 17852
imp 17853 89
+ 1274 1388
= 174 17855
imp 17856 89
all 17857
imp 17858 89
= 7 1292
imp 17860 89
all 17861
imp 17862 89
imp 17863 89
imp 17859 17864
imp 17865 89
imp 17087 17866
imp 17854 17867
all 17868
all 17869
all 17870
spec 1408 260 3459
spec 17871 283 17872
spec 17850 132 17873
spec 17829 5 17874
spec 17815 1 17875
mp 3122 17876 3459
mp 1248 17877 3459
mp 17739 3459 3459
intro 17879
intro 17880
mp 17799 17878 17881
intro 17882
dne 17883
mp 17739 17791 17884
subst 7798 1254 17 17734 17885
intro 17886
mp 1255 3459 3459
intro 17888
intro 17889
mp 1257 3459 17890
intro 17891
dne 17892
mp 1255 17887 17893
intro 17894
mp 1252 3459 3459
intro 17896
intro 17897
mp 1257 3459 17898
intro 17899
dne 17900
mp 1252 17895 17901
intro 17902
mp 1258 3459 3459
intro 17904
intro 17905
mp 1260 3459 17906
intro 17907
dne 17908
mp 1258 17903 17909
intro 17910
mp 1248 3459 3459
intro 17912
intro 17913
mp 1260 3459 17914
intro 17915
dne 17916
mp 1248 17911 17917
intro 17918
mp 1261 17919 3459
mp 15426 3459 17920
intro 17921
gen 17922
mp 1263 3459 17923
intro 17924
dne 17925
mp 1607 3459 17926
intro 17927
gen 17928
mp 1266 17733 17929
intro 17930
dne 17931
intro 17932
gen 17933
gen 17934
intro 17935
gen 17936
mp 17432 17441 17937
intro 17938
gen 17939
gen 17940
mp 3118 17427 17941
intro 17942
imp 15950 8009
imp 17944 89
imp 17945 89
imp 253 17946
imp 17947 89
imp 17948 89
imp 237 17949
imp 17950 89
imp 17951 89
all 17952
imp 17953 89
imp 17954 89
all 17955
imp 17956 89
imp 17957 89
all 17958
imp 17959 89
imp 17960 89
all 17961
imp 17962 89
= 132 17600
imp 17964 17605
imp 17965 89
imp 17966 89
imp 17963 17967
imp 17968 89
imp 17969 89
all 17970
imp 17971 89
imp 17972 89
all 17973
imp 17974 89
imp 15836 17975
+ 17706 2497
= 117 17977
imp 17978 17712
imp 17979 89
imp 17980 89
imp 2496 17981
imp 17982 89
imp 17983 89
all 17984
imp 17985 89
imp 17986 89
all 17987
imp 17988 89
imp 15933 17989
all 17990
imp 1000 2059
all 17992
all 17993
all 17994
imp 17995 1125
imp 17996 89
imp 17997 89
imp 253 17998
imp 17999 89
imp 18000 89
imp 237 18001
imp 18002 89
imp 18003 89
all 18004
imp 18005 89
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
all 18010
imp 18011 89
imp 18012 89
all 18013
imp 18014 89
imp 16150 1228
imp 18016 89
imp 18017 89
imp 253 18018
imp 18019 89
imp 18020 89
imp 237 18021
imp 18022 89
imp 18023 89
all 18024
imp 18025 89
imp 18026 89
all 18027
imp 18028 89
imp 18029 89
all 18030
imp 18031 89
imp 18032 89
all 18033
imp 18034 89
+ 1291 4038
= 117 18036
* 1 896
+ 5 18038
= 17 18039
imp 18040 89
imp 18037 18041
imp 18042 89
imp 18043 89
imp 18035 18044
imp 18045 89
imp 18046 89
all 18047
imp 18048 89
imp 18049 89
all 18050
imp 18051 89
imp 18015 18052
all 18053
all 18054
imp 1000 17063
all 18056
all 18057
all 18058
imp 18059 1125
imp 18060 89
imp 18061 89
imp 253 18062
imp 18063 89
imp 18064 89
imp 237 18065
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
imp 18076 89
all 18077
imp 18078 89
imp 16232 1228
imp 18080 89
imp 18081 89
imp 253 18082
imp 18083 89
imp 18084 89
imp 237 18085
imp 18086 89
imp 18087 89
all 18088
imp 18089 89
imp 18090 89
all 18091
imp 18092 89
imp 18093 89
all 18094
imp 18095 89
imp 18096 89
all 18097
imp 18098 89
+ 913 1250
= 117 18100
* 1 894
+ 5 18102
= 17 18103
imp 18104 89
imp 18101 18105
imp 18106 89
imp 18107 89
imp 18099 18108
imp 18109 89
imp 18110 89
all 18111
imp 18112 89
imp 18113 89
all 18114
imp 18115 89
imp 18079 18116
all 18117
all 18118
all 18119
spec 1272 260 3459
spec 18120 283 18121
spec 18055 132 18122
spec 17991 5 18123
spec 17976 1 18124
mp 3092 18125 3459
= 5 15841
imp 18127 89
imp 15839 18128
imp 18129 89
= 117 15936
= 17 15939
imp 18132 89
imp 18131 18133
imp 18134 89
= 132 1
+ 17602 296
= 18137 1007
= 5 283
imp 2880 89
imp 18139 18140
imp 15950 2858
imp 18142 89
imp 18143 89
imp 253 18144
imp 18145 89
imp 18146 89
imp 237 18147
imp 18148 89
imp 18149 89
all 18150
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
imp 4601 8006
imp 18162 89
imp 18163 89
imp 15950 18164
imp 18165 89
imp 18166 89
imp 253 18167
imp 18168 89
imp 18169 89
imp 237 18170
imp 18171 89
imp 18172 89
all 18173
imp 18174 89
imp 18175 89
all 18176
imp 18177 89
imp 18178 89
all 18179
imp 18180 89
imp 18181 89
all 18182
imp 18183 89
= 17 260
imp 18185 192
imp 18186 89
imp 18184 18187
imp 18161 18188
imp 2496 1465
imp 16068 18190
all 18191
imp 13260 7904
imp 18193 89
imp 18194 89
imp 2718 18195
imp 18196 89
imp 18197 89
imp 253 18198
imp 18199 89
imp 18200 89
imp 237 18201
imp 18202 89
imp 18203 89
all 18204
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
= 939 2722
imp 18216 89
all 18217
imp 18218 89
+ 2727 260
= 132 18220
imp 18221 89
all 18222
imp 18223 89
imp 18224 89
imp 18219 18225
imp 18226 89
imp 18227 15441
imp 18228 89
imp 18229 89
imp 2718 18230
imp 18231 89
imp 18232 89
imp 253 18233
imp 18234 89
imp 18235 89
imp 237 18236
imp 18237 89
imp 18238 89
all 18239
imp 18240 89
imp 18241 89
all 18242
imp 18243 89
imp 18244 89
all 18245
imp 18246 89
imp 18247 89
all 18248
imp 18249 89
= 132 5
imp 18251 1463
imp 18252 89
imp 18250 18253
imp 18215 18254
all 18255
all 18256
imp 3196 11860
imp 18258 89
imp 18259 89
imp 253 18260
imp 18261 89
imp 18262 89
imp 237 18263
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
imp 18274 89
all 18275
imp 18276 89
imp 3196 15484
imp 18278 89
imp 18279 89
imp 253 18280
imp 18281 89
imp 18282 89
imp 237 18283
imp 18284 89
imp 18285 89
all 18286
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
imp 18297 1465
imp 18277 18298
all 18299
all 18300
all 18301
imp 1149 13140
all 18303
all 18304
all 18305
imp 18306 1440
imp 18307 89
imp 18308 89
imp 253 18309
imp 18310 89
imp 18311 89
imp 237 18312
imp 18313 89
imp 18314 89
all 18315
imp 18316 89
imp 18317 89
all 18318
imp 18319 89
imp 18320 89
all 18321
imp 18322 89
imp 18323 89
all 18324
imp 18325 89
imp 18306 1228
imp 18327 89
imp 18328 89
imp 253 18329
imp 18330 89
imp 18331 89
imp 237 18332
imp 18333 89
imp 18334 89
all 18335
imp 18336 89
imp 18337 89
all 18338
imp 18339 89
imp 18340 89
all 18341
imp 18342 89
imp 18343 89
all 18344
imp 18345 89
imp 18346 1465
imp 18326 18347
all 18348
all 18349
all 18350
all 18351
+ 12368 1153
s 18353
+ 18354 1
= 18355 302
imp 18356 89
all 18357
imp 18358 89
+ 307 18353
= 267 18360
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
imp 18359 18365
imp 18366 89
imp 18367 13371
imp 18368 89
imp 292 18369
imp 276 18370
imp 1149 18371
all 18372
all 18373
all 18374
imp 18375 1440
imp 18376 89
imp 18377 89
imp 253 18378
imp 18379 89
imp 18380 89
imp 237 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
imp 18386 89
all 18387
imp 18388 89
imp 18389 89
all 18390
imp 18391 89
imp 18392 89
all 18393
imp 18394 89
imp 18375 1228
imp 18396 89
imp 18397 89
imp 253 18398
imp 18399 89
imp 18400 89
imp 237 18401
imp 18402 89
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
all 18407
imp 18408 89
imp 18409 89
all 18410
imp 18411 89
imp 18412 89
all 18413
imp 18414 89
imp 18415 1465
imp 18395 18416
all 18417
all 18418
all 18419
all 18420
all 18421
spec 1473 295 3459
spec 18422 267 18423
spec 18352 260 18424
spec 18302 5 18425
spec 18257 1 18426
spec 18192 283 18427
spec 18189 132 18428
mp 17015 18429 3459
mp 15909 18430 3459
mp 18139 3459 3459
intro 18432
intro 18433
mp 18141 18431 18434
intro 18435
dne 18436
subst 1918 5 283 18437 10887
+ 1005 8361
= 18439 1007
mp 2880 3459 3459
intro 18441
intro 18442
mp 18141 18431 18443
intro 18444
dne 18445
subst 15636 1 132 18446 15706
refl 15936
law 18448
subst 18440 132 1 18447 18449
subst 18138 283 5 18438 18450
subst 18136 17537 15936 18451 3459
mp 18131 3459 18452
= 117 1
+ 1 316
= 18455 1027
+ 260 17602
= 18457 1027
refl 15939
law 18459
subst 18458 132 1 18447 18460
subst 18456 283 5 18438 18461
subst 18454 17540 15939 18462 3459
mp 18132 18453 18463
intro 18464
intro 18465
mp 17541 3459 3459
intro 18467
intro 18468
mp 17543 3459 18469
intro 18470
dne 18471
mp 17541 18466 18472
intro 18473
mp 17538 3459 3459
intro 18475
intro 18476
mp 17543 3459 18477
intro 18478
dne 18479
mp 17538 18474 18480
intro 18481
mp 17544 3459 3459
intro 18483
intro 18484
mp 17546 3459 18485
intro 18486
dne 18487
mp 17544 18482 18488
intro 18489
mp 17015 3459 3459
intro 18491
intro 18492
mp 17546 3459 18493
intro 18494
dne 18495
mp 17015 18490 18496
intro 18497
mp 17547 18498 3459
mp 18135 3459 18499
intro 18500
gen 18501
mp 17549 3459 18502
intro 18503
dne 18504
mp 18130 3459 18505
intro 18506
gen 18507
mp 17552 18126 18508
intro 18509
dne 18510
intro 18511
intro 18512
gen 18513
gen 18514
gen 18515
gen 18516
gen 18517
gen 18518
gen 18519
mp 3111 17943 18520
intro 18521
= 283 132
imp 18523 89
= 133 707
imp 18525 89
all 18526
imp 18527 89
= 11474 709
imp 18529 89
all 18530
imp 18531 89
imp 7724 16412
imp 18532 18533
= 2941 17
imp 18535 89
all 18536
imp 18537 89
imp 113 11490
imp 18538 18539
all 18540
spec 130 117 3459
spec 18541 254 18542
spec 18534 5 18543
spec 107 117 3459
mp 18528 18544 18545
= 2331 2317
imp 18547 89
all 18548
imp 18549 89
+ 2322 293
= 132 18551
imp 18552 89
all 18553
imp 18554 89
imp 18555 89
imp 18550 18556
imp 18557 89
= 1411 2333
imp 18559 89
all 18560
imp 18561 89
+ 2338 295
= 17 18563
imp 18564 89
all 18565
imp 18566 89
imp 18567 89
imp 18562 18568
imp 18569 89
imp 18570 89
imp 18558 18571
imp 18572 89
imp 18573 89
imp 15889 18574
imp 18575 89
imp 18576 89
imp 253 18577
imp 18578 89
imp 18579 89
imp 237 18580
imp 18581 89
imp 18582 89
all 18583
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
imp 1545 15885
all 18595
all 18596
all 18597
imp 18598 17765
imp 18599 89
imp 18600 89
imp 253 18601
imp 18602 89
imp 18603 89
imp 237 18604
imp 18605 89
imp 18606 89
all 18607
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
imp 15426 7683
imp 18619 89
imp 18618 18620
imp 18594 18621
imp 3973 18622
= 2314 2381
imp 18624 89
all 18625
imp 18626 89
+ 2386 889
= 132 18628
imp 18629 89
all 18630
imp 18631 89
imp 18632 89
imp 18627 18633
imp 18634 89
= 2331 2396
imp 18636 89
all 18637
imp 18638 89
+ 2401 293
= 17 18640
imp 18641 89
all 18642
imp 18643 89
imp 18644 89
imp 18639 18645
imp 18646 89
imp 18647 89
imp 18635 18648
imp 18649 89
imp 18650 89
imp 15950 18651
imp 18652 89
imp 18653 89
imp 253 18654
imp 18655 89
imp 18656 89
imp 237 18657
imp 18658 89
imp 18659 89
all 18660
imp 18661 89
imp 18662 89
all 18663
imp 18664 89
imp 18665 89
all 18666
imp 18667 89
imp 18668 89
all 18669
imp 18670 89
imp 2270 2059
all 18672
all 18673
all 18674
imp 18675 2600
imp 18676 89
imp 18677 89
imp 253 18678
imp 18679 89
imp 18680 89
imp 237 18681
imp 18682 89
imp 18683 89
all 18684
imp 18685 89
imp 18686 89
all 18687
imp 18688 89
imp 18689 89
all 18690
imp 18691 89
imp 18692 89
all 18693
imp 18694 89
= 939 17
imp 18696 89
all 18697
imp 18698 89
imp 18699 7725
imp 18700 89
imp 18695 18701
imp 18671 18702
imp 3977 18703
all 18704
= 2719 2444
imp 18706 89
all 18707
imp 18708 89
+ 2449 896
= 132 18710
imp 18711 89
all 18712
imp 18713 89
imp 18714 89
imp 18709 18715
imp 18716 89
imp 18717 3333
imp 18718 89
imp 18719 89
imp 2441 18720
imp 18721 89
imp 18722 89
imp 253 18723
imp 18724 89
imp 18725 89
imp 237 18726
imp 18727 89
imp 18728 89
all 18729
imp 18730 89
imp 18731 89
all 18732
imp 18733 89
imp 18734 89
all 18735
imp 18736 89
imp 18737 89
all 18738
imp 18739 89
imp 2378 8009
imp 18741 89
imp 18742 89
imp 253 18743
imp 18744 89
imp 18745 89
imp 237 18746
imp 18747 89
imp 18748 89
all 18749
imp 18750 89
imp 18751 89
all 18752
imp 18753 89
imp 18754 89
all 18755
imp 18756 89
imp 18757 89
all 18758
imp 18759 89
imp 7794 1612
imp 18761 89
imp 18760 18762
imp 18740 18763
imp 3997 18764
all 18765
all 18766
imp 2718 7907
imp 18768 89
imp 18769 89
imp 253 18770
imp 18771 89
imp 18772 89
imp 237 18773
imp 18774 89
imp 18775 89
all 18776
imp 18777 89
imp 18778 89
all 18779
imp 18780 89
imp 18781 89
all 18782
imp 18783 89
imp 18784 89
all 18785
imp 18786 89
imp 2778 2476
imp 18788 89
imp 18789 89
imp 253 18790
imp 18791 89
imp 18792 89
imp 237 18793
imp 18794 89
imp 18795 89
all 18796
imp 18797 89
imp 18798 89
all 18799
imp 18800 89
imp 18801 89
all 18802
imp 18803 89
imp 18804 89
all 18805
imp 18806 89
imp 18807 1614
imp 18787 18808
imp 2669 18809
all 18810
all 18811
all 18812
= 956 889
imp 18814 89
all 18815
imp 18816 89
imp 1149 3192
all 18818
all 18819
all 18820
imp 18821 1440
imp 18822 89
imp 18823 89
imp 253 18824
imp 18825 89
imp 18826 89
imp 237 18827
imp 18828 89
imp 18829 89
all 18830
imp 18831 89
imp 18832 89
all 18833
imp 18834 89
imp 18835 89
all 18836
imp 18837 89
imp 18838 89
all 18839
imp 18840 89
imp 3256 18230
imp 18842 89
imp 18843 89
imp 253 18844
imp 18845 89
imp 18846 89
imp 237 18847
imp 18848 89
imp 18849 89
all 18850
imp 18851 89
imp 18852 89
all 18853
imp 18854 89
imp 18855 89
all 18856
imp 18857 89
imp 18858 89
all 18859
imp 18860 89
imp 18861 1614
imp 18841 18862
imp 18817 18863
all 18864
all 18865
all 18866
all 18867
imp 1545 13140
all 18869
all 18870
all 18871
imp 18872 1583
imp 18873 89
imp 18874 89
imp 253 18875
imp 18876 89
imp 18877 89
imp 237 18878
imp 18879 89
imp 18880 89
all 18881
imp 18882 89
imp 18883 89
all 18884
imp 18885 89
imp 18886 89
all 18887
imp 18888 89
imp 18889 89
all 18890
imp 18891 89
imp 18892 1614
imp 18326 18893
imp 1478 18894
all 18895
all 18896
all 18897
all 18898
all 18899
+ 12368 1481
s 18901
+ 18902 1
= 18903 302
imp 18904 89
all 18905
imp 18906 89
+ 307 18901
= 267 18908
imp 18909 89
all 18910
imp 18911 89
imp 18912 89
imp 18907 18913
imp 18914 89
imp 18915 13371
imp 18916 89
imp 292 18917
imp 276 18918
imp 1149 18919
all 18920
all 18921
all 18922
imp 18923 1440
imp 18924 89
imp 18925 89
imp 253 18926
imp 18927 89
imp 18928 89
imp 237 18929
imp 18930 89
imp 18931 89
all 18932
imp 18933 89
imp 18934 89
all 18935
imp 18936 89
imp 18937 89
all 18938
imp 18939 89
imp 18940 89
all 18941
imp 18942 89
imp 1545 18919
all 18944
all 18945
all 18946
imp 18947 1583
imp 18948 89
imp 18949 89
imp 253 18950
imp 18951 89
imp 18952 89
imp 237 18953
imp 18954 89
imp 18955 89
all 18956
imp 18957 89
imp 18958 89
all 18959
imp 18960 89
imp 18961 89
all 18962
imp 18963 89
imp 18964 89
all 18965
imp 18966 89
imp 18967 1614
imp 18943 18968
imp 1478 18969
all 18970
all 18971
all 18972
all 18973
all 18974
all 18975
imp 16422 18976
spec 1625 267 3459
spec 18977 260 18978
mp 2940 18979 3459
spec 18900 132 18980
spec 18868 283 18981
spec 18813 117 18982
spec 18767 17 18983
spec 18705 5 18984
spec 18623 1 18985
= 260 1
imp 18987 89
imp 18988 11909
imp 8247 18989
spec 215 283 3459
spec 18990 132 18991
mp 2945 18992 3459
mp 18524 18993 3459
mp 3760 18986 18994
mp 2993 18995 3459
mp 3013 18996 3459
mp 1607 3459 3459
intro 18998
intro 18999
mp 1613 18997 19000
intro 19001
dne 19002
mp 1607 18546 19003
mp 3017 3459 19004
intro 19005
imp 18136 16412
spec 115 117 3459
spec 19007 5 19008
imp 18598 4082
imp 19010 89
imp 19011 89
imp 253 19012
imp 19013 89
imp 19014 89
imp 237 19015
imp 19016 89
imp 19017 89
all 19018
imp 19019 89
imp 19020 89
all 19021
imp 19022 89
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
all 19027
imp 19028 89
= 132 17
imp 18454 89
imp 19030 19031
imp 19032 89
imp 18618 19033
imp 19029 19034
imp 18675 2350
imp 19036 89
imp 19037 89
imp 253 19038
imp 19039 89
imp 19040 89
imp 237 19041
imp 19042 89
imp 19043 89
all 19044
imp 19045 89
imp 19046 89
all 19047
imp 19048 89
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
all 19053
imp 19054 89
= 283 5
imp 18136 89
imp 19056 19057
imp 19058 89
imp 18695 19059
imp 19055 19060
all 19061
imp 2378 15953
imp 19063 89
imp 19064 89
imp 253 19065
imp 19066 89
imp 19067 89
imp 237 19068
imp 19069 89
imp 19070 89
all 19071
imp 19072 89
imp 19073 89
all 19074
imp 19075 89
imp 19076 89
all 19077
imp 19078 89
imp 19079 89
all 19080
imp 19081 89
imp 9730 1463
imp 19083 89
imp 18760 19084
imp 19082 19085
all 19086
all 19087
imp 2778 3336
imp 19089 89
imp 19090 89
imp 253 19091
imp 19092 89
imp 19093 89
imp 237 19094
imp 19095 89
imp 19096 89
all 19097
imp 19098 89
imp 19099 89
all 19100
imp 19101 89
imp 19102 89
all 19103
imp 19104 89
imp 19105 89
all 19106
imp 19107 89
imp 18807 1465
imp 19108 19109
all 19110
all 19111
all 19112
imp 18821 1228
imp 19114 89
imp 19115 89
imp 253 19116
imp 19117 89
imp 19118 89
imp 237 19119
imp 19120 89
imp 19121 89
all 19122
imp 19123 89
imp 19124 89
all 19125
imp 19126 89
imp 19127 89
all 19128
imp 19129 89
imp 19130 89
all 19131
imp 19132 89
imp 19133 1465
imp 18841 19134
all 19135
all 19136
all 19137
all 19138
+ 12271 1153
s 19140
+ 19141 1
= 19142 302
imp 19143 89
all 19144
imp 19145 89
+ 307 19140
= 267 19147
imp 19148 89
all 19149
imp 19150 89
imp 19151 89
imp 19146 19152
imp 19153 89
imp 19154 13136
imp 19155 89
imp 292 19156
imp 276 19157
imp 1149 19158
all 19159
all 19160
all 19161
imp 19162 1440
imp 19163 89
imp 19164 89
imp 253 19165
imp 19166 89
imp 19167 89
imp 237 19168
imp 19169 89
imp 19170 89
all 19171
imp 19172 89
imp 19173 89
all 19174
imp 19175 89
imp 19176 89
all 19177
imp 19178 89
imp 19179 89
all 19180
imp 19181 89
imp 19162 1228
imp 19183 89
imp 19184 89
imp 253 19185
imp 19186 89
imp 19187 89
imp 237 19188
imp 19189 89
imp 19190 89
all 19191
imp 19192 89
imp 19193 89
all 19194
imp 19195 89
imp 19196 89
all 19197
imp 19198 89
imp 19199 89
all 19200
imp 19201 89
imp 19202 1465
imp 19182 19203
all 19204
all 19205
all 19206
all 19207
all 19208
spec 1473 267 3459
spec 19209 260 19210
spec 19139 132 19211
spec 19113 117 19212
spec 19088 17 19213
spec 19062 5 19214
spec 19035 1 19215
imp 9105 15885
all 19217
all 19218
all 19219
imp 19220 17334
imp 19221 89
imp 19222 89
imp 253 19223
imp 19224 89
imp 19225 89
imp 237 19226
imp 19227 89
imp 19228 89
all 19229
imp 19230 89
imp 19231 89
all 19232
imp 19233 89
imp 19234 89
all 19235
imp 19236 89
imp 19237 89
all 19238
imp 19239 89
subst 19240 283 132 3459 3459
mp 1541 19216 19241
mp 3013 19242 3459
mp 1461 3459 3459
intro 19244
intro 19245
mp 1464 19243 19246
intro 19247
dne 19248
mp 1461 19009 19249
mp 3017 3459 19250
intro 19251
mp 18524 19006 19252
intro 19253
dne 19254
intro 19255
intro 19256
intro 19257
intro 19258
gen 19259
gen 19260
gen 19261
gen 19262
gen 19263
gen 19264
gen 19265
gen 19266
mp 3029 18522 19267
intro 19268
* 17 0
+ 5 19270
+ 5 70
= 19271 19272
imp 19273 89
all 19274
imp 19275 89
spec 2932 0 3459
* 5 0
+ 1 19278
= 19279 19279
spec 19274 0 3459
refl 19279
law 19282
mp 19280 19281 19283
intro 19284
mp 19276 19277 19285
intro 19286
gen 19287
gen 19288
mp 2936 19269 19289
intro 19290
imp 209 89
spec 705 1 3459
spec 704 5 19293
mp 19292 19294 3459
mp 191 3459 19295
intro 19296
dne 19297
intro 19298
gen 19299
gen 19300
mp 2926 19291 19301
intro 19302
= 118 267
imp 19304 89
all 19305
= 255 267
imp 19307 89
all 19308
imp 19309 89
= 118 254
imp 19311 89
all 19312
imp 19313 89
imp 7682 769
imp 18528 19315
imp 113 16412
imp 11478 19317
all 19318
spec 130 17 3459
spec 19319 173 19320
spec 19316 260 19321
spec 107 17 3459
mp 19314 19322 19323
imp 816 89
imp 19310 19325
= 2331 896
imp 19327 89
all 19328
imp 19329 89
imp 3213 15018
imp 19331 89
imp 19332 89
imp 3196 19333
imp 19334 89
imp 19335 89
imp 253 19336
imp 19337 89
imp 19338 89
imp 237 19339
imp 19340 89
imp 19341 89
all 19342
imp 19343 89
imp 19344 89
all 19345
imp 19346 89
imp 19347 89
all 19348
imp 19349 89
imp 19350 89
all 19351
imp 19352 89
= 708 295
imp 19354 89
all 19355
imp 19356 89
imp 19357 1612
imp 19358 89
imp 19353 19359
imp 3356 19360
imp 19330 19361
= 2314 894
imp 19363 89
all 19364
imp 19365 89
imp 13144 15079
imp 19367 89
imp 19368 89
imp 253 19369
imp 19370 89
imp 19371 89
imp 237 19372
imp 19373 89
imp 19374 89
all 19375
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
imp 7684 89
imp 19386 19387
imp 13296 19388
imp 19366 19389
all 19390
= 2719 1152
imp 19392 89
all 19393
imp 19394 89
imp 13495 11857
imp 19396 89
imp 19397 89
imp 13483 19398
imp 19399 89
imp 19400 89
imp 253 19401
imp 19402 89
imp 19403 89
imp 237 19404
imp 19405 89
imp 19406 89
all 19407
imp 19408 89
imp 19409 89
all 19410
imp 19411 89
imp 19412 89
all 19413
imp 19414 89
imp 19415 89
all 19416
imp 19417 89
imp 13379 15144
imp 19419 89
imp 19420 89
imp 253 19421
imp 19422 89
imp 19423 89
imp 237 19424
imp 19425 89
imp 19426 89
all 19427
imp 19428 89
imp 19429 89
all 19430
imp 19431 89
imp 19432 89
all 19433
imp 19434 89
imp 19435 89
all 19436
imp 19437 89
imp 18699 1612
imp 19439 89
imp 19438 19440
imp 19418 19441
imp 19395 19442
all 19443
all 19444
= 3197 1150
imp 19446 89
all 19447
imp 19448 89
= 1411 5607
imp 19450 89
all 19451
imp 19452 89
+ 5612 295
= 132 19454
imp 19455 89
all 19456
imp 19457 89
imp 19458 89
imp 19453 19459
imp 19460 89
imp 19461 13638
imp 19462 89
imp 19463 89
imp 8453 19464
imp 19465 89
imp 19466 89
imp 253 19467
imp 19468 89
imp 19469 89
imp 237 19470
imp 19471 89
imp 19472 89
all 19473
imp 19474 89
imp 19475 89
all 19476
imp 19477 89
imp 19478 89
all 19479
imp 19480 89
imp 19481 89
all 19482
imp 19483 89
imp 13577 8766
imp 19485 89
imp 19486 89
imp 253 19487
imp 19488 89
imp 19489 89
imp 237 19490
imp 19491 89
imp 19492 89
all 19493
imp 19494 89
imp 19495 89
all 19496
imp 19497 89
imp 19498 89
all 19499
imp 19500 89
imp 19501 89
all 19502
imp 19503 89
imp 19504 1614
imp 19484 19505
imp 19449 19506
all 19507
all 19508
all 19509
imp 1149 3572
all 19511
all 19512
all 19513
imp 19514 1440
imp 19515 89
imp 19516 89
imp 253 19517
imp 19518 89
imp 19519 89
imp 237 19520
imp 19521 89
imp 19522 89
all 19523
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
imp 13705 8870
imp 19535 89
imp 19536 89
imp 253 19537
imp 19538 89
imp 19539 89
imp 237 19540
imp 19541 89
imp 19542 89
all 19543
imp 19544 89
imp 19545 89
all 19546
imp 19547 89
imp 19548 89
all 19549
imp 19550 89
imp 19551 89
all 19552
imp 19553 89
imp 19554 1614
imp 19534 19555
imp 15225 19556
all 19557
all 19558
all 19559
all 19560
imp 1545 8680
all 19562
all 19563
all 19564
imp 19565 1583
imp 19566 89
imp 19567 89
imp 253 19568
imp 19569 89
imp 19570 89
imp 237 19571
imp 19572 89
imp 19573 89
all 19574
imp 19575 89
imp 19576 89
all 19577
imp 19578 89
imp 19579 89
all 19580
imp 19581 89
imp 19582 89
all 19583
imp 19584 89
imp 19585 1614
imp 9359 19586
imp 1478 19587
all 19588
all 19589
all 19590
all 19591
all 19592
+ 3762 1481
s 19594
+ 19595 1
= 19596 302
imp 19597 89
all 19598
imp 19599 89
+ 307 19594
= 267 19601
imp 19602 89
all 19603
imp 19604 89
imp 19605 89
imp 19600 19606
imp 19607 89
imp 19608 3795
imp 19609 89
imp 292 19610
imp 276 19611
imp 1149 19612
all 19613
all 19614
all 19615
imp 19616 1440
imp 19617 89
imp 19618 89
imp 253 19619
imp 19620 89
imp 19621 89
imp 237 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
imp 19627 89
all 19628
imp 19629 89
imp 19630 89
all 19631
imp 19632 89
imp 19633 89
all 19634
imp 19635 89
imp 1545 19612
all 19637
all 19638
all 19639
imp 19640 1583
imp 19641 89
imp 19642 89
imp 253 19643
imp 19644 89
imp 19645 89
imp 237 19646
imp 19647 89
imp 19648 89
all 19649
imp 19650 89
imp 19651 89
all 19652
imp 19653 89
imp 19654 89
all 19655
imp 19656 89
imp 19657 89
all 19658
imp 19659 89
imp 19660 1614
imp 19636 19661
imp 1478 19662
all 19663
all 19664
all 19665
all 19666
all 19667
all 19668
imp 3145 19669
spec 1625 896 3459
spec 19670 889 19671
mp 2662 19672 3459
spec 19593 293 19673
spec 19561 267 19674
spec 19510 17 19675
spec 19445 5 19676
spec 19391 260 19677
spec 19362 283 19678
+ 1 293
* 221 889
= 19680 19681
imp 19682 4411
imp 3149 19683
= 3197 17
imp 19685 89
all 19686
imp 19687 89
= 13 3715
imp 19689 4635
imp 19688 19690
all 19691
spec 1648 293 3459
spec 19692 295 19693
spec 19684 267 19694
mp 2669 19695 3459
mp 2671 19696 3459
mp 6665 19679 19697
mp 2878 19698 3459
mp 2774 19699 3459
mp 19310 3459 3459
intro 19701
intro 19702
mp 19326 19700 19703
intro 19704
dne 19705
mp 19310 19324 19706
= 1778 267
+ 1 132
= 19709 295
imp 8350 18139
= 174 295
imp 19712 89
all 19713
imp 19714 89
+ 8361 17
= 19716 260
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
imp 19715 19721
imp 19722 89
imp 8356 19723
imp 19724 89
imp 19711 19725
imp 19726 89
imp 10055 13020
= 10062 267
imp 19729 89
all 19730
imp 19731 89
imp 19732 89
imp 10061 19733
imp 19734 89
imp 3417 19735
imp 19736 89
imp 19728 19737
imp 19738 89
imp 19739 15636
+ 267 8436
+ 17 2497
= 19741 19742
imp 19743 89
all 19744
imp 19745 89
imp 19746 89
all 19747
imp 19748 89
= 15647 1945
imp 19750 89
all 19751
imp 19752 89
imp 19753 89
all 19754
imp 19755 89
imp 15667 1918
all 19757
imp 191 19758
imp 19756 19759
spec 15696 1 15697
spec 19760 267 19761
+ 3981 8436
+ 17 283
+ 19764 2497
= 19763 19765
imp 19766 89
all 19767
imp 19768 89
imp 19769 89
all 19770
imp 19771 89
+ 4024 1275
+ 1751 4038
= 19773 19774
imp 19775 89
all 19776
imp 19777 89
imp 19778 89
all 19779
imp 19780 89
+ 295 1275
+ 117 4038
= 19782 19783
imp 19784 89
all 19785
imp 19786 89
imp 19787 89
all 19788
imp 19789 89
imp 19781 19790
+ 293 17
+ 19792 897
+ 1751 4412
= 19793 19794
imp 19795 89
all 19796
imp 19797 89
imp 19798 89
all 19799
imp 19800 89
+ 293 897
+ 117 4412
= 19802 19803
imp 19804 89
all 19805
imp 19806 89
imp 19807 89
all 19808
imp 19809 89
imp 19801 19810
all 19811
+ 138 10987
+ 1751 4636
= 19813 19814
imp 19815 89
all 19816
imp 19817 89
imp 19818 89
all 19819
imp 19820 89
+ 132 10987
+ 117 4636
= 19822 19823
imp 19824 89
all 19825
imp 19826 89
imp 19827 89
all 19828
imp 19829 89
imp 19821 19830
all 19831
all 19832
spec 1984 267 3459
spec 19833 283 19834
spec 19812 1 19835
spec 19791 117 19836
+ 0 8436
= 19838 19765
imp 19839 89
all 19840
imp 19841 89
imp 19842 89
all 19843
imp 19844 89
= 19763 8438
imp 19846 89
all 19847
imp 19848 89
imp 19849 89
all 19850
imp 19851 89
+ 10912 1275
+ 0 4038
= 19853 19854
imp 19855 89
all 19856
imp 19857 89
imp 19858 89
all 19859
imp 19860 89
+ 0 1275
+ 17 4038
= 19862 19863
imp 19864 89
all 19865
imp 19866 89
imp 19867 89
all 19868
imp 19869 89
= 19853 19863
imp 19871 89
all 19872
imp 19873 89
imp 19874 89
all 19875
imp 19876 89
imp 19870 19877
imp 19861 19878
+ 293 267
+ 19880 897
= 19881 19803
imp 19882 89
all 19883
imp 19884 89
imp 19885 89
all 19886
imp 19887 89
+ 117 897
+ 17 4412
= 19889 19890
imp 19891 89
all 19892
imp 19893 89
imp 19894 89
all 19895
imp 19896 89
= 19881 19890
imp 19898 89
all 19899
imp 19900 89
imp 19901 89
all 19902
imp 19903 89
imp 19897 19904
imp 19888 19905
all 19906
+ 117 10987
= 19908 10989
imp 19909 89
all 19910
imp 19911 89
imp 19912 89
all 19913
imp 19914 89
= 19822 10989
imp 19916 89
all 19917
imp 19918 89
imp 19919 89
all 19920
imp 19921 89
imp 19915 19922
imp 19830 19923
all 19924
all 19925
+ 283 117
spec 1814 267 3459
spec 19926 19927 19928
spec 19907 0 19929
spec 19879 6987 19930
+ 293 295
= 19932 19681
* 1152 1152
+ 894 51
= 19934 19935
+ 889 293
= 19937 3715
imp 15041 19861
imp 13296 19939
imp 13192 19940
imp 19938 19941
imp 19936 19942
* 1150 1150
+ 1152 51
= 19944 19945
+ 896 889
= 19947 2176
+ 117 267
+ 19949 897
+ 0 4412
= 19950 19951
imp 19952 89
all 19953
imp 19954 89
imp 19955 89
all 19956
imp 19957 89
imp 15099 19958
imp 13531 19959
imp 13427 19960
imp 19948 19961
imp 19946 19962
all 19963
+ 894 896
= 19965 9651
+ 117 295
+ 19967 10987
+ 0 4636
= 19968 19969
imp 19970 89
all 19971
imp 19972 89
imp 19973 89
all 19974
imp 19975 89
imp 15164 19976
imp 13661 19977
imp 13625 19978
imp 19966 19979
imp 9807 19980
all 19981
all 19982
+ 1152 894
= 19984 4233
+ 2621 1153
+ 0 4892
= 19986 19987
imp 19988 89
all 19989
imp 19990 89
imp 19991 89
all 19992
imp 19993 89
imp 15215 19994
imp 13801 19995
imp 13753 19996
imp 19985 19997
imp 9810 19998
all 19999
all 20000
all 20001
+ 1150 1152
= 20003 4258
imp 13853 14035
imp 20005 89
imp 20006 89
imp 13841 20007
imp 20008 89
imp 20009 89
imp 253 20010
imp 20011 89
imp 20012 89
imp 237 20013
imp 20014 89
imp 20015 89
all 20016
imp 20017 89
imp 20018 89
all 20019
imp 20020 89
imp 20021 89
all 20022
imp 20023 89
imp 20024 89
all 20025
imp 20026 89
+ 2621 1481
+ 0 5148
= 20028 20029
imp 20030 89
all 20031
imp 20032 89
imp 20033 89
all 20034
imp 20035 89
imp 15245 20036
imp 13973 20037
imp 20027 20038
imp 20004 20039
imp 9928 20040
all 20041
all 20042
all 20043
all 20044
+ 1479 1150
= 20046 4447
imp 6681 14182
imp 20048 89
imp 20049 89
imp 253 20050
imp 20051 89
imp 20052 89
imp 237 20053
imp 20054 89
imp 20055 89
all 20056
imp 20057 89
imp 20058 89
all 20059
imp 20060 89
imp 20061 89
all 20062
imp 20063 89
imp 20064 89
all 20065
imp 20066 89
imp 4110 8973
imp 20068 89
imp 20069 89
imp 253 20070
imp 20071 89
imp 20072 89
imp 237 20073
imp 20074 89
imp 20075 89
all 20076
imp 20077 89
imp 20078 89
all 20079
imp 20080 89
imp 20081 89
all 20082
imp 20083 89
imp 20084 89
all 20085
imp 20086 89
imp 20087 2632
imp 14093 20088
imp 20067 20089
imp 20047 20090
imp 4241 20091
all 20092
all 20093
all 20094
all 20095
all 20096
+ 260 1479
= 20098 4672
imp 6745 14304
imp 20100 89
imp 20101 89
imp 253 20102
imp 20103 89
imp 20104 89
imp 237 20105
imp 20106 89
imp 20107 89
all 20108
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
imp 4381 2600
imp 20120 89
imp 20121 89
imp 253 20122
imp 20123 89
imp 20124 89
imp 237 20125
imp 20126 89
imp 20127 89
all 20128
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
imp 20139 2632
imp 8945 20140
imp 20119 20141
imp 20099 20142
imp 4252 20143
all 20144
all 20145
all 20146
all 20147
all 20148
all 20149
= 2265 4928
imp 6886 14469
imp 20152 89
imp 20153 89
imp 253 20154
imp 20155 89
imp 20156 89
imp 237 20157
imp 20158 89
imp 20159 89
all 20160
imp 20161 89
imp 20162 89
all 20163
imp 20164 89
imp 20165 89
all 20166
imp 20167 89
imp 20168 89
all 20169
imp 20170 89
imp 4589 2413
imp 20172 89
imp 20173 89
imp 253 20174
imp 20175 89
imp 20176 89
imp 237 20177
imp 20178 89
imp 20179 89
all 20180
imp 20181 89
imp 20182 89
all 20183
imp 20184 89
imp 20185 89
all 20186
imp 20187 89
imp 20188 89
all 20189
imp 20190 89
imp 2270 4468
all 20192
all 20193
all 20194
imp 20195 2600
imp 20196 89
imp 20197 89
imp 253 20198
imp 20199 89
imp 20200 89
imp 237 20201
imp 20202 89
imp 20203 89
all 20204
imp 20205 89
imp 20206 89
all 20207
imp 20208 89
imp 20209 89
all 20210
imp 20211 89
imp 20212 89
all 20213
imp 20214 89
imp 20215 2632
imp 20191 20216
imp 20171 20217
imp 20151 20218
imp 4441 20219
all 20220
all 20221
all 20222
all 20223
all 20224
all 20225
all 20226
imp 4832 2552
imp 20228 89
imp 20229 89
imp 253 20230
imp 20231 89
imp 20232 89
imp 237 20233
imp 20234 89
imp 20235 89
all 20236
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
imp 2374 4712
all 20248
all 20249
all 20250
imp 20251 2413
imp 20252 89
imp 20253 89
imp 253 20254
imp 20255 89
imp 20256 89
imp 237 20257
imp 20258 89
imp 20259 89
all 20260
imp 20261 89
imp 20262 89
all 20263
imp 20264 89
imp 20265 89
all 20266
imp 20267 89
imp 20268 89
all 20269
imp 20270 89
imp 2270 4712
all 20272
all 20273
all 20274
imp 20275 2600
imp 20276 89
imp 20277 89
imp 253 20278
imp 20279 89
imp 20280 89
imp 237 20281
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
imp 20295 2632
imp 20271 20296
imp 20247 20297
imp 2524 20298
imp 4666 20299
all 20300
all 20301
all 20302
all 20303
all 20304
all 20305
all 20306
all 20307
= 4920 2263
+ 4931 2273
s 20310
+ 20311 1
= 20312 302
imp 20313 89
all 20314
imp 20315 89
+ 307 20310
= 267 20317
imp 20318 89
all 20319
imp 20320 89
imp 20321 89
imp 20316 20322
imp 20323 89
imp 20324 4964
imp 20325 89
imp 292 20326
imp 276 20327
imp 2437 20328
all 20329
all 20330
all 20331
imp 20332 2552
imp 20333 89
imp 20334 89
imp 253 20335
imp 20336 89
imp 20337 89
imp 237 20338
imp 20339 89
imp 20340 89
all 20341
imp 20342 89
imp 20343 89
all 20344
imp 20345 89
imp 20346 89
all 20347
imp 20348 89
imp 20349 89
all 20350
imp 20351 89
imp 2374 20328
all 20353
all 20354
all 20355
imp 20356 2413
imp 20357 89
imp 20358 89
imp 253 20359
imp 20360 89
imp 20361 89
imp 237 20362
imp 20363 89
imp 20364 89
all 20365
imp 20366 89
imp 20367 89
all 20368
imp 20369 89
imp 20370 89
all 20371
imp 20372 89
imp 20373 89
all 20374
imp 20375 89
imp 2270 20328
all 20377
all 20378
all 20379
imp 20380 2600
imp 20381 89
imp 20382 89
imp 253 20383
imp 20384 89
imp 20385 89
imp 237 20386
imp 20387 89
imp 20388 89
all 20389
imp 20390 89
imp 20391 89
all 20392
imp 20393 89
imp 20394 89
all 20395
imp 20396 89
imp 20397 89
all 20398
imp 20399 89
imp 20400 2632
imp 20376 20401
imp 20352 20402
imp 2524 20403
imp 20309 20404
all 20405
all 20406
all 20407
all 20408
all 20409
all 20410
all 20411
all 20412
all 20413
spec 2647 894 3459
spec 20414 896 20415
spec 20308 889 20416
spec 20227 295 20417
spec 20150 293 20418
spec 20097 267 20419
spec 20045 260 20420
spec 20002 117 20421
spec 19983 17 20422
spec 19964 283 20423
spec 19943 132 20424
mp 3413 20425 3459
= 19937 1
+ 295 293
+ 1 889
= 3418 20429
spec 15 293 3459
spec 20430 295 20431
subst 20427 20428 19681 3459 20432
mp 19933 20426 20433
mp 3252 20434 3459
mp 3356 20435 3459
mp 3304 20436 3459
mp 19852 19931 20437
+ 19764 8436
= 20439 8438
imp 20440 89
all 20441
imp 20442 89
imp 20443 89
all 20444
imp 20445 89
+ 117 260
+ 20447 1275
= 20448 19863
imp 20449 89
all 20450
imp 20451 89
imp 20452 89
all 20453
imp 20454 89
+ 17 1275
+ 20447 4038
= 20456 20457
imp 20458 89
all 20459
imp 20460 89
imp 20461 89
all 20462
imp 20463 89
imp 20455 20464
+ 17 897
= 20466 19803
imp 20467 89
all 20468
imp 20469 89
imp 20470 89
all 20471
imp 20472 89
imp 19897 20473
all 20474
spec 1741 267 3459
spec 20475 6987 20476
spec 20465 0 20477
= 20456 19854
imp 20479 89
all 20480
imp 20481 89
imp 20482 89
all 20483
imp 20484 89
= 295 1
= 133 19709
spec 15 117 3459
spec 20487 1 20488
= 1 7653
refl 118
law 20491
subst 20490 118 267 3459 20492
subst 20486 118 6987 20489 20493
spec 2657 267 3459
subst 20485 267 6987 20494 20495
mp 20446 20478 20496
mp 19845 20438 20497
mp 19772 19837 20498
mp 19749 19762 20499
spec 3 1 3459
s 10877
+ 20502 1
= 20503 5
imp 20504 89
all 20505
imp 20506 89
= 20503 623
imp 20508 89
all 20509
imp 20510 89
imp 113 20511
imp 13302 20512
+ 260 5
= 20503 20514
imp 20515 89
all 20516
imp 20517 89
imp 113 20518
imp 13537 20519
all 20520
= 20503 140
imp 20522 89
all 20523
imp 20524 89
imp 113 20525
imp 641 20526
all 20527
all 20528
spec 1641 0 3459
spec 20529 117 20530
spec 20521 1 20531
spec 20513 1 20532
imp 15464 13302
imp 15504 378
all 20535
imp 3528 378
all 20537
all 20538
+ 3535 897
s 20540
+ 20541 1
= 20542 302
imp 20543 89
all 20544
imp 20545 89
+ 307 20540
= 267 20547
imp 20548 89
all 20549
imp 20550 89
imp 20551 89
imp 20546 20552
imp 20553 89
imp 20554 3568
imp 20555 89
imp 292 20556
imp 276 20557
imp 893 20558
all 20559
all 20560
all 20561
imp 20562 975
imp 20563 89
imp 20564 89
imp 253 20565
imp 20566 89
imp 20567 89
imp 237 20568
imp 20569 89
imp 20570 89
all 20571
imp 20572 89
imp 20573 89
all 20574
imp 20575 89
imp 20576 89
all 20577
imp 20578 89
imp 20579 89
all 20580
imp 20581 89
imp 20582 378
all 20583
all 20584
all 20585
imp 13100 20586
spec 1381 894 3459
spec 20587 896 20588
mp 3145 20589 3459
spec 20539 295 20590
spec 20536 117 20591
spec 20534 17 20592
mp 3356 20593 3459
mp 511 20533 20594
spec 97 1 3459
mp 97 20595 20596
subst 20507 118 267 3459 20597
subst 10061 2 1 20501 20598
mp 8360 20500 20599
spec 19740 5 20600
mp 19727 20601 3459
subst 1918 5 1 20602 10887
+ 5 132
= 20604 1
subst 20490 118 6987 20489 20492
subst 20605 118 267 3459 20606
subst 19710 1 5 20603 20607
mp 19708 3459 20608
intro 20609
gen 20610
mp 19306 19707 20611
intro 20612
dne 20613
intro 20614
intro 20615
intro 20616
intro 20617
intro 20618
intro 20619
intro 20620
intro 20621
gen 20622
gen 20623
gen 20624
gen 20625
gen 20626
gen 20627
gen 20628
gen 20629
gen 20630
gen 20631
gen 20632
gen 20633
mp 2922 19303 20634
intro 20635
+ 5 19278
+ 0 59
= 20637 20638
imp 20639 89
all 20640
imp 20641 89
spec 2655 0 3459
* 1 0
+ 1 20644
+ 0 52
= 20645 20646
spec 20640 51 3459
= 20637 1
* 5 51
+ 0 20650
= 1 20651
= 20651 1
= 20651 2
spec 53 1 3459
refl 20646
law 20656
subst 20654 52 1 20655 20657
subst 20653 2 1 20501 20658
subst 20652 20646 1 20659 20657
+ 1 0
add0 1
law 20662
= 20637 8
mul0 1
law 20665
refl 20645
law 20667
subst 20664 20644 0 20666 20668
subst 20649 20661 1 20663 20669
subst 20649 1 20646 20660 20670
mp 20647 20648 20671
intro 20672
mp 20642 20643 20673
intro 20674
gen 20675
mp 2658 20636 20676
intro 20677
= 255 4928
imp 20679 89
all 20680
imp 20681 89
imp 20682 3192
all 20683
all 20684
all 20685
s 4258
* 20687 117
s 20688
= 939 20689
imp 20690 89
all 20691
imp 20692 89
* 1 20689
+ 20694 260
= 132 20695
imp 20696 89
all 20697
imp 20698 89
imp 20699 89
imp 20693 20700
imp 20701 89
* 20687 5
s 20703
= 956 20704
imp 20705 89
all 20706
imp 20707 89
* 1 20704
+ 20709 283
= 17 20710
imp 20711 89
all 20712
imp 20713 89
imp 20714 89
imp 20708 20715
imp 20716 89
imp 20717 89
imp 20702 20718
imp 20719 89
imp 20720 89
imp 20686 20721
imp 20722 89
imp 20723 89
imp 253 20724
imp 20725 89
imp 20726 89
imp 237 20727
imp 20728 89
imp 20729 89
all 20730
imp 20731 89
imp 20732 89
all 20733
imp 20734 89
imp 20735 89
all 20736
imp 20737 89
imp 20738 89
all 20739
imp 20740 89
imp 20741 89
all 20742
imp 20743 89
imp 20744 89
all 20745
imp 893 13140
all 20747
all 20748
all 20749
imp 20750 975
imp 20751 89
imp 20752 89
imp 253 20753
imp 20754 89
imp 20755 89
imp 237 20756
imp 20757 89
imp 20758 89
all 20759
imp 20760 89
imp 20761 89
all 20762
imp 20763 89
imp 20764 89
all 20765
imp 20766 89
imp 20767 89
all 20768
imp 20769 89
imp 20770 89
all 20771
imp 20772 89
imp 20773 89
all 20774
imp 20775 89
+ 12368 897
s 20777
+ 20778 1
= 20779 302
imp 20780 89
all 20781
imp 20782 89
+ 307 20777
= 267 20784
imp 20785 89
all 20786
imp 20787 89
imp 20788 89
imp 20783 20789
imp 20790 89
imp 20791 13371
imp 20792 89
imp 292 20793
imp 276 20794
imp 893 20795
all 20796
all 20797
all 20798
imp 20799 975
imp 20800 89
imp 20801 89
imp 253 20802
imp 20803 89
imp 20804 89
imp 237 20805
imp 20806 89
imp 20807 89
all 20808
imp 20809 89
imp 20810 89
all 20811
imp 20812 89
imp 20813 89
all 20814
imp 20815 89
imp 20816 89
all 20817
imp 20818 89
imp 20819 89
all 20820
imp 20821 89
imp 20822 89
all 20823
imp 20824 89
all 20825
spec 1082 889 3459
spec 20826 293 20827
spec 20776 2523 20828
+ 132 260
+ 20830 296
= 20831 8376
imp 20832 89
all 20833
imp 20834 89
imp 20835 89
all 20836
imp 20837 89
+ 283 267
+ 20839 8436
= 20840 8438
imp 20841 89
all 20842
imp 20843 89
imp 20844 89
all 20845
imp 20846 89
= 8361 20830
imp 20848 89
all 20849
imp 20850 89
= 2497 5
imp 20852 89
all 20853
imp 20854 89
imp 20855 20485
spec 1749 267 3459
spec 20856 2621 20857
* 10987 283
+ 20859 20830
= 8361 20860
imp 20861 89
all 20862
imp 20863 89
= 8361 20859
imp 20865 89
all 20866
imp 20867 89
* 1152 17
* 20869 260
= 2497 20870
imp 20871 89
all 20872
imp 20873 89
+ 20870 5
= 2497 20875
imp 20876 89
all 20877
imp 20878 89
imp 20879 20855
imp 20874 20880
= 4038 17
imp 20882 89
all 20883
imp 20884 89
= 4038 18
imp 20886 89
all 20887
imp 20888 89
= 4038 5
imp 20890 89
all 20891
imp 20892 89
imp 20889 20893
imp 20885 20894
all 20895
* 4412 132
spec 1675 267 3459
spec 20896 20897 20898
spec 20881 2621 20899
* 896 132
* 1 20901
* 894 283
* 5 20903
= 20904 1
* 132 896
* 1 20906
= 1 20859
= 20859 1
* 18038 132
* 913 283
= 20911 1
= 20904 59
= 4636 18102
spec 66 896 3459
spec 20914 132 20915
refl 20902
law 20917
subst 20913 20901 20906 20916 20918
* 913 1
* 5 4636
= 20920 20921
spec 86 1 3459
spec 85 896 20923
spec 20922 132 20924
subst 20912 20902 20907 20919 20925
* 1 283
= 20859 20927
spec 20914 1 20915
refl 20897
law 20930
subst 20928 4412 18038 20929 20931
subst 20909 20910 20907 20926 20932
subst 20908 20897 20907 20933 20931
subst 20905 20907 20897 20934 20919
= 8361 5
imp 20936 89
all 20937
imp 20938 89
= 2497 17
imp 20940 89
all 20941
imp 20942 89
= 2497 69
imp 20944 89
all 20945
imp 20946 89
imp 20943 20947
= 4038 69
imp 20949 89
all 20950
imp 20951 89
imp 20885 20952
all 20953
spec 402 267 3459
spec 20954 1 20955
spec 20948 20901 20956
= 8361 1987
imp 20958 89
all 20959
imp 20960 89
imp 20939 89
imp 20961 20962
= 255 5185
imp 20964 89
all 20965
imp 20966 89
imp 20967 13140
all 20968
all 20969
all 20970
s 4447
* 20972 117
s 20973
= 1424 20974
imp 20975 89
all 20976
imp 20977 89
* 1 20974
+ 20979 267
= 132 20980
imp 20981 89
all 20982
imp 20983 89
imp 20984 89
imp 20978 20985
imp 20986 89
* 20972 5
s 20988
= 956 20989
imp 20990 89
all 20991
imp 20992 89
* 1 20989
+ 20994 283
= 17 20995
imp 20996 89
all 20997
imp 20998 89
imp 20999 89
imp 20993 21000
imp 21001 89
imp 21002 89
imp 20987 21003
imp 21004 89
imp 21005 89
imp 20971 21006
imp 21007 89
imp 21008 89
imp 253 21009
imp 21010 89
imp 21011 89
imp 237 21012
imp 21013 89
imp 21014 89
all 21015
imp 21016 89
imp 21017 89
all 21018
imp 21019 89
imp 21020 89
all 21021
imp 21022 89
imp 21023 89
all 21024
imp 21025 89
+ 117 51
= 2497 21027
imp 21028 89
all 21029
imp 21030 89
imp 20855 89
imp 21031 21032
imp 21033 89
imp 21026 21034
imp 13192 21035
imp 19936 21036
= 255 5442
imp 21038 89
all 21039
imp 21040 89
imp 21041 13375
all 21042
all 21043
all 21044
s 4672
* 21046 117
s 21047
= 939 21048
imp 21049 89
all 21050
imp 21051 89
* 1 21048
+ 21053 260
= 132 21054
imp 21055 89
all 21056
imp 21057 89
imp 21058 89
imp 21052 21059
imp 21060 89
* 21046 5
s 21062
= 956 21063
imp 21064 89
all 21065
imp 21066 89
* 1 21063
+ 21068 283
= 17 21069
imp 21070 89
all 21071
imp 21072 89
imp 21073 89
imp 21067 21074
imp 21075 89
imp 21076 89
imp 21061 21077
imp 21078 89
imp 21079 89
imp 21045 21080
imp 21081 89
imp 21082 89
imp 253 21083
imp 21084 89
imp 21085 89
imp 237 21086
imp 21087 89
imp 21088 89
all 21089
imp 21090 89
imp 21091 89
all 21092
imp 21093 89
imp 21094 89
all 21095
imp 21096 89
imp 21097 89
all 21098
imp 21099 89
= 4038 1987
imp 21101 89
all 21102
imp 21103 89
imp 20893 89
imp 21104 21105
imp 21106 89
imp 21100 21107
imp 13427 21108
imp 19946 21109
all 21110
= 255 5710
imp 21112 89
all 21113
imp 21114 89
imp 21115 3504
all 21116
all 21117
all 21118
s 4928
* 21120 117
s 21121
= 939 21122
imp 21123 89
all 21124
imp 21125 89
* 1 21122
+ 21127 260
= 132 21128
imp 21129 89
all 21130
imp 21131 89
imp 21132 89
imp 21126 21133
imp 21134 89
* 21120 5
s 21136
= 956 21137
imp 21138 89
all 21139
imp 21140 89
* 1 21137
+ 21142 283
= 17 21143
imp 21144 89
all 21145
imp 21146 89
imp 21147 89
imp 21141 21148
imp 21149 89
imp 21150 89
imp 21135 21151
imp 21152 89
imp 21153 89
imp 21119 21154
imp 21155 89
imp 21156 89
imp 253 21157
imp 21158 89
imp 21159 89
imp 237 21160
imp 21161 89
imp 21162 89
all 21163
imp 21164 89
imp 21165 89
all 21166
imp 21167 89
imp 21168 89
all 21169
imp 21170 89
imp 21171 89
all 21172
imp 21173 89
= 4412 1987
imp 21175 89
all 21176
imp 21177 89
= 4412 5
imp 21179 89
all 21180
imp 21181 89
imp 21182 89
imp 21178 21183
imp 21184 89
imp 21174 21185
imp 15129 21186
imp 9807 21187
all 21188
all 21189
= 255 5954
imp 21191 89
all 21192
imp 21193 89
imp 21194 3572
all 21195
all 21196
all 21197
s 5185
* 21199 117
s 21200
= 939 21201
imp 21202 89
all 21203
imp 21204 89
* 1 21201
+ 21206 260
= 132 21207
imp 21208 89
all 21209
imp 21210 89
imp 21211 89
imp 21205 21212
imp 21213 89
* 21199 5
s 21215
= 956 21216
imp 21217 89
all 21218
imp 21219 89
* 1 21216
+ 21221 283
= 17 21222
imp 21223 89
all 21224
imp 21225 89
imp 21226 89
imp 21220 21227
imp 21228 89
imp 21229 89
imp 21214 21230
imp 21231 89
imp 21232 89
imp 21198 21233
imp 21234 89
imp 21235 89
imp 253 21236
imp 21237 89
imp 21238 89
imp 237 21239
imp 21240 89
imp 21241 89
all 21242
imp 21243 89
imp 21244 89
all 21245
imp 21246 89
imp 21247 89
all 21248
imp 21249 89
imp 21250 89
all 21251
imp 21252 89
imp 21253 2251
imp 15195 21254
imp 9810 21255
all 21256
all 21257
all 21258
imp 2180 8680
all 21260
all 21261
all 21262
imp 21263 2220
imp 21264 89
imp 21265 89
imp 253 21266
imp 21267 89
imp 21268 89
imp 237 21269
imp 21270 89
imp 21271 89
all 21272
imp 21273 89
imp 21274 89
all 21275
imp 21276 89
imp 21277 89
all 21278
imp 21279 89
imp 21280 89
all 21281
imp 21282 89
imp 21283 2251
imp 9359 21284
imp 9928 21285
all 21286
all 21287
all 21288
all 21289
= 4239 2174
+ 3762 1153
s 21292
+ 21293 1
= 21294 302
imp 21295 89
all 21296
imp 21297 89
+ 307 21292
= 267 21299
imp 21300 89
all 21301
imp 21302 89
imp 21303 89
imp 21298 21304
imp 21305 89
imp 21306 3795
imp 21307 89
imp 292 21308
imp 276 21309
imp 1149 21310
all 21311
all 21312
all 21313
imp 21314 1440
imp 21315 89
imp 21316 89
imp 253 21317
imp 21318 89
imp 21319 89
imp 237 21320
imp 21321 89
imp 21322 89
all 21323
imp 21324 89
imp 21325 89
all 21326
imp 21327 89
imp 21328 89
all 21329
imp 21330 89
imp 21331 89
all 21332
imp 21333 89
imp 2180 21310
all 21335
all 21336
all 21337
imp 21338 2220
imp 21339 89
imp 21340 89
imp 253 21341
imp 21342 89
imp 21343 89
imp 237 21344
imp 21345 89
imp 21346 89
all 21347
imp 21348 89
imp 21349 89
all 21350
imp 21351 89
imp 21352 89
all 21353
imp 21354 89
imp 21355 89
all 21356
imp 21357 89
imp 21358 2251
imp 21334 21359
imp 21291 21360
all 21361
all 21362
all 21363
all 21364
all 21365
spec 2260 894 3459
spec 21366 896 21367
spec 21290 889 21368
spec 21259 267 21369
spec 21190 260 21370
spec 21111 5 21371
spec 21037 1 21372
mp 3413 21373 3459
mp 3252 21374 3459
mp 20741 21375 3459
mp 20939 3459 3459
intro 21377
intro 21378
mp 20963 21376 21379
intro 21380
dne 21381
mp 20939 20957 21382
subst 20855 20902 20897 20935 21383
mp 20868 20900 21384
+ 1394 283
+ 20897 2621
+ 3097 260
= 21388 1
+ 117 20897
+ 21390 283
+ 132 20859
+ 21392 260
= 21393 1
+ 20907 2621
= 1 20860
+ 1 20830
= 20860 21397
refl 21387
law 21399
subst 21398 20897 20907 20933 21400
subst 21396 21387 21395 21401 21400
+ 20907 117
+ 21403 283
* 283 894
* 5 21405
+ 21406 132
+ 21407 1
+ 21406 133
= 21408 21409
* 260 1152
* 17 21411
+ 21412 5
+ 21413 1
+ 21412 8
= 21414 21415
all 21416
spec 23 20907 3459
spec 21417 117 21418
spec 21410 283 21419
= 21393 4649
= 21392 1
+ 117 20907
spec 20487 20907 20488
= 21392 133
refl 21390
law 21426
subst 21425 20897 20907 20933 21427
subst 21422 21423 21403 21424 21428
refl 21391
law 21430
subst 21421 21390 21403 21429 21431
subst 21394 21404 21395 21420 21432
subst 21394 21395 21387 21402 21433
= 4649 21393
= 1 3097
= 1 21392
= 21390 1394
* 5 132
+ 17 21439
= 21440 1250
imp 21441 89
imp 21438 21442
= 20428 19681
+ 293 889
= 21445 3715
* 4636 283
+ 132 21447
= 21448 3097
+ 117 1387
= 21450 13538
imp 21451 89
imp 21449 21452
imp 21453 89
imp 21026 21454
imp 13244 21455
imp 13296 21456
imp 21446 21457
imp 19936 21458
+ 889 896
= 21460 2176
* 4892 260
+ 283 21462
= 21463 17518
+ 132 1249
= 21465 2624
imp 21466 89
imp 21464 21467
imp 21468 89
imp 21100 21469
imp 13479 21470
imp 13531 21471
imp 21461 21472
imp 19946 21473
all 21474
+ 896 894
= 21476 9651
* 5148 17
+ 260 21478
= 21479 17536
+ 283 2501
= 21481 8361
imp 21482 89
imp 21480 21483
imp 21484 89
imp 21174 21485
imp 15534 21486
imp 8501 21487
imp 21477 21488
imp 9807 21489
all 21490
all 21491
+ 894 1152
= 21493 4233
* 5403 17
+ 267 21495
= 21496 1993
+ 260 2501
= 21498 391
imp 21499 89
imp 21497 21500
imp 21501 89
imp 21253 21502
imp 15585 21503
imp 9847 21504
imp 21494 21505
imp 9810 21506
all 21507
all 21508
all 21509
+ 1152 1150
= 21511 4258
= 2331 8701
imp 21513 89
all 21514
imp 21515 89
+ 8706 293
= 17 21517
imp 21518 89
all 21519
imp 21520 89
imp 21521 89
imp 21516 21522
imp 21523 89
imp 21524 89
imp 9946 21525
imp 21526 89
imp 21527 89
imp 8684 21528
imp 21529 89
imp 21530 89
imp 253 21531
imp 21532 89
imp 21533 89
imp 237 21534
imp 21535 89
imp 21536 89
all 21537
imp 21538 89
imp 21539 89
all 21540
imp 21541 89
imp 21542 89
all 21543
imp 21544 89
imp 21545 89
all 21546
imp 21547 89
imp 9986 14073
imp 21549 89
imp 21550 89
imp 253 21551
imp 21552 89
imp 21553 89
imp 237 21554
imp 21555 89
imp 21556 89
all 21557
imp 21558 89
imp 21559 89
all 21560
imp 21561 89
imp 21562 89
all 21563
imp 21564 89
imp 21565 89
all 21566
imp 21567 89
= 255 6160
imp 21569 89
all 21570
imp 21571 89
imp 21572 8680
all 21573
all 21574
all 21575
s 5442
* 21577 117
s 21578
= 939 21579
imp 21580 89
all 21581
imp 21582 89
* 1 21579
+ 21584 260
= 132 21585
imp 21586 89
all 21587
imp 21588 89
imp 21589 89
imp 21583 21590
imp 21591 89
* 21577 5
s 21593
= 956 21594
imp 21595 89
all 21596
imp 21597 89
* 1 21594
+ 21599 283
= 17 21600
imp 21601 89
all 21602
imp 21603 89
imp 21604 89
imp 21598 21605
imp 21606 89
imp 21607 89
imp 21592 21608
imp 21609 89
imp 21610 89
imp 21576 21611
imp 21612 89
imp 21613 89
imp 253 21614
imp 21615 89
imp 21616 89
imp 237 21617
imp 21618 89
imp 21619 89
all 21620
imp 21621 89
imp 21622 89
all 21623
imp 21624 89
imp 21625 89
all 21626
imp 21627 89
imp 21628 89
all 21629
imp 21630 89
* 5670 17
+ 295 21632
= 21633 1993
imp 21634 2504
imp 21635 89
imp 21631 21636
imp 21568 21637
imp 21548 21638
imp 21512 21639
imp 9928 21640
all 21641
all 21642
all 21643
all 21644
+ 1150 1479
= 21646 4447
= 2314 4178
imp 21648 89
all 21649
imp 21650 89
+ 4183 889
= 132 21652
imp 21653 89
all 21654
imp 21655 89
imp 21656 89
imp 21651 21657
imp 21658 89
imp 21659 13902
imp 21660 89
imp 21661 89
imp 4175 21662
imp 21663 89
imp 21664 89
imp 253 21665
imp 21666 89
imp 21667 89
imp 237 21668
imp 21669 89
imp 21670 89
all 21671
imp 21672 89
imp 21673 89
all 21674
imp 21675 89
imp 21676 89
all 21677
imp 21678 89
imp 21679 89
all 21680
imp 21681 89
imp 4110 8925
imp 21683 89
imp 21684 89
imp 253 21685
imp 21686 89
imp 21687 89
imp 237 21688
imp 21689 89
imp 21690 89
all 21691
imp 21692 89
imp 21693 89
all 21694
imp 21695 89
imp 21696 89
all 21697
imp 21698 89
imp 21699 89
all 21700
imp 21701 89
* 221 3534
= 255 21703
imp 21704 89
all 21705
imp 21706 89
imp 21707 3799
all 21708
all 21709
all 21710
s 5710
* 21712 117
s 21713
= 939 21714
imp 21715 89
all 21716
imp 21717 89
* 1 21714
+ 21719 260
= 132 21720
imp 21721 89
all 21722
imp 21723 89
imp 21724 89
imp 21718 21725
imp 21726 89
* 21712 5
s 21728
= 956 21729
imp 21730 89
all 21731
imp 21732 89
* 1 21729
+ 21734 283
= 17 21735
imp 21736 89
all 21737
imp 21738 89
imp 21739 89
imp 21733 21740
imp 21741 89
imp 21742 89
imp 21727 21743
imp 21744 89
imp 21745 89
imp 21711 21746
imp 21747 89
imp 21748 89
imp 253 21749
imp 21750 89
imp 21751 89
imp 237 21752
imp 21753 89
imp 21754 89
all 21755
imp 21756 89
imp 21757 89
all 21758
imp 21759 89
imp 21760 89
all 21761
imp 21762 89
imp 21763 89
all 21764
imp 21765 89
* 12018 17
+ 283 21767
= 21768 1993
imp 21769 2504
imp 21770 89
imp 21766 21771
imp 21702 21772
imp 21682 21773
imp 21647 21774
imp 4241 21775
all 21776
all 21777
all 21778
all 21779
all 21780
= 4257 4672
imp 4319 14352
imp 21783 89
imp 21784 89
imp 253 21785
imp 21786 89
imp 21787 89
imp 237 21788
imp 21789 89
imp 21790 89
all 21791
imp 21792 89
imp 21793 89
all 21794
imp 21795 89
imp 21796 89
all 21797
imp 21798 89
imp 21799 89
all 21800
imp 21801 89
* 221 3603
= 255 21803
imp 21804 89
all 21805
imp 21806 89
imp 21807 3867
all 21808
all 21809
all 21810
s 5954
* 21812 117
s 21813
= 939 21814
imp 21815 89
all 21816
imp 21817 89
* 1 21814
+ 21819 260
= 132 21820
imp 21821 89
all 21822
imp 21823 89
imp 21824 89
imp 21818 21825
imp 21826 89
* 21812 5
s 21828
= 956 21829
imp 21830 89
all 21831
imp 21832 89
* 1 21829
+ 21834 283
= 17 21835
imp 21836 89
all 21837
imp 21838 89
imp 21839 89
imp 21833 21840
imp 21841 89
imp 21842 89
imp 21827 21843
imp 21844 89
imp 21845 89
imp 21811 21846
imp 21847 89
imp 21848 89
imp 253 21849
imp 21850 89
imp 21851 89
imp 237 21852
imp 21853 89
imp 21854 89
all 21855
imp 21856 89
imp 21857 89
all 21858
imp 21859 89
imp 21860 89
all 21861
imp 21862 89
imp 21863 89
all 21864
imp 21865 89
* 2271 1
* 21867 17
+ 283 21868
= 21869 1993
imp 21870 2504
imp 21871 89
imp 21866 21872
imp 21802 21873
imp 4401 21874
imp 21782 21875
imp 4252 21876
all 21877
all 21878
all 21879
all 21880
all 21881
all 21882
imp 20195 2350
imp 21884 89
imp 21885 89
imp 253 21886
imp 21887 89
imp 21888 89
imp 237 21889
imp 21890 89
imp 21891 89
all 21892
imp 21893 89
imp 21894 89
all 21895
imp 21896 89
imp 21897 89
all 21898
imp 21899 89
imp 21900 89
all 21901
imp 21902 89
* 221 3761
= 255 21904
imp 21905 89
all 21906
imp 21907 89
imp 21908 4468
all 21909
all 21910
all 21911
s 6160
* 21913 117
s 21914
= 939 21915
imp 21916 89
all 21917
imp 21918 89
* 1 21915
+ 21920 260
= 132 21921
imp 21922 89
all 21923
imp 21924 89
imp 21925 89
imp 21919 21926
imp 21927 89
* 21913 5
s 21929
= 956 21930
imp 21931 89
all 21932
imp 21933 89
* 1 21930
+ 21935 283
= 17 21936
imp 21937 89
all 21938
imp 21939 89
imp 21940 89
imp 21934 21941
imp 21942 89
imp 21943 89
imp 21928 21944
imp 21945 89
imp 21946 89
imp 21912 21947
imp 21948 89
imp 21949 89
imp 253 21950
imp 21951 89
imp 21952 89
imp 237 21953
imp 21954 89
imp 21955 89
all 21956
imp 21957 89
imp 21958 89
all 21959
imp 21960 89
imp 21961 89
all 21962
imp 21963 89
imp 21964 89
all 21965
imp 21966 89
* 12692 17
+ 283 21968
= 21969 1993
imp 21970 2504
imp 21971 89
imp 21967 21972
imp 20191 21973
imp 21903 21974
imp 20151 21975
imp 4441 21976
all 21977
all 21978
all 21979
all 21980
all 21981
all 21982
all 21983
imp 20275 2350
imp 21985 89
imp 21986 89
imp 253 21987
imp 21988 89
imp 21989 89
imp 237 21990
imp 21991 89
imp 21992 89
all 21993
imp 21994 89
imp 21995 89
all 21996
imp 21997 89
imp 21998 89
all 21999
imp 22000 89
imp 22001 89
all 22002
imp 22003 89
imp 4832 2476
imp 22005 89
imp 22006 89
imp 253 22007
imp 22008 89
imp 22009 89
imp 237 22010
imp 22011 89
imp 22012 89
all 22013
imp 22014 89
imp 22015 89
all 22016
imp 22017 89
imp 22018 89
all 22019
imp 22020 89
imp 22021 89
all 22022
imp 22023 89
* 3154 1
* 22025 17
+ 283 22026
= 22027 1993
imp 22028 2504
imp 22029 89
imp 22024 22030
imp 20271 22031
imp 22004 22032
imp 2266 22033
imp 4666 22034
all 22035
all 22036
all 22037
all 22038
all 22039
all 22040
all 22041
all 22042
imp 20380 2350
imp 22044 89
imp 22045 89
imp 253 22046
imp 22047 89
imp 22048 89
imp 237 22049
imp 22050 89
imp 22051 89
all 22052
imp 22053 89
imp 22054 89
all 22055
imp 22056 89
imp 22057 89
all 22058
imp 22059 89
imp 22060 89
all 22061
imp 22062 89
imp 20332 2476
imp 22064 89
imp 22065 89
imp 253 22066
imp 22067 89
imp 22068 89
imp 237 22069
imp 22070 89
imp 22071 89
all 22072
imp 22073 89
imp 22074 89
all 22075
imp 22076 89
imp 22077 89
all 22078
imp 22079 89
imp 22080 89
all 22081
imp 22082 89
imp 22083 2506
imp 20376 22084
imp 22063 22085
imp 2266 22086
imp 20309 22087
all 22088
all 22089
all 22090
all 22091
all 22092
all 22093
all 22094
all 22095
all 22096
spec 2521 894 3459
spec 22097 896 22098
spec 22043 19681 22099
spec 21984 293 22100
spec 21883 295 22101
spec 21781 117 22102
spec 21645 17 22103
spec 21510 283 22104
spec 21492 132 22105
spec 21475 5 22106
spec 21459 1 22107
mp 3413 22108 3459
mp 21444 22109 3459
mp 3356 22110 3459
mp 3304 22111 3459
mp 20741 22112 3459
mp 21438 3459 3459
intro 22114
intro 22115
mp 21443 22113 22116
intro 22117
dne 22118
subst 21437 21390 1394 22119 21427
refl 1394
law 22121
subst 21436 1394 21390 22120 22122
subst 21435 21390 1394 22123 21431
subst 21389 21391 21387 21434 22124
+ 5 51
* 22126 283
* 1987 260
= 22128 1
* 11964 283
+ 51 17
* 22131 260
= 22132 1
+ 283 1394
= 2941 4649
spec 15 283 3459
spec 22135 1394 22136
* 51 283
+ 22138 1394
+ 17379 3097
+ 1 3097
= 22140 22141
spec 56 283 3459
refl 22139
law 22144
subst 22142 22138 283 22143 22145
* 22131 1
+ 55 70
= 22147 22148
spec 11968 5 11969
spec 22149 283 22150
subst 22133 22139 22134 22146 22151
subst 22133 22134 21386 22137 22152
= 22128 1253
= 25 42
spec 15 5 3459
spec 22155 51 22156
refl 22127
law 22158
subst 22154 22126 11964 22157 22159
subst 22129 22130 21386 22153 22160
* 21027 5
= 2497 22162
imp 22163 89
all 22164
imp 22165 89
imp 21031 22166
spec 20954 22126 20955
spec 22167 283 22168
mp 20961 3459 3459
intro 22170
intro 22171
mp 20963 21376 22172
intro 22173
dne 22174
mp 20961 22169 22175
subst 20855 22127 21386 22161 22176
subst 20855 21386 21387 22125 22177
mp 20864 21385 22178
mp 20851 20858 22179
mp 20847 3459 22180
intro 22181
gen 22182
mp 20743 3459 22183
intro 22184
dne 22185
mp 20838 3459 22186
intro 22187
gen 22188
mp 20746 20829 22189
intro 22190
dne 22191
intro 22192
intro 22193
intro 22194
intro 22195
intro 22196
gen 22197
gen 22198
gen 22199
gen 22200
gen 22201
gen 22202
gen 22203
gen 22204
gen 22205
gen 22206
gen 22207
mp 2648 20678 22208
intro 22209
* 1275 117
+ 260 22211
* 1 132
= 22212 22213
* 293 132
* 22215 17
+ 2154 22216
= 5 22217
+ 3094 1868
= 1 22219
imp 22220 89
imp 22218 22221
= 255 21646
imp 22223 89
all 22224
imp 22225 89
imp 22226 2309
all 22227
all 22228
all 22229
s 21476
* 22231 117
s 22232
= 939 22233
imp 22234 89
all 22235
imp 22236 89
* 1 22233
+ 22238 260
= 132 22239
imp 22240 89
all 22241
imp 22242 89
imp 22243 89
imp 22237 22244
imp 22245 89
* 22231 5
s 22247
= 956 22248
imp 22249 89
all 22250
imp 22251 89
* 1 22248
+ 22253 283
= 17 22254
imp 22255 89
all 22256
imp 22257 89
imp 22258 89
imp 22252 22259
imp 22260 89
imp 22261 89
imp 22246 22262
imp 22263 89
imp 22264 89
imp 22230 22265
imp 22266 89
imp 22267 89
imp 253 22268
imp 22269 89
imp 22270 89
imp 237 22271
imp 22272 89
imp 22273 89
all 22274
imp 22275 89
imp 22276 89
all 22277
imp 22278 89
imp 22279 89
all 22280
imp 22281 89
imp 22282 89
all 22283
imp 22284 89
+ 1479 2022
= 255 22286
imp 22287 89
all 22288
imp 22289 89
imp 22290 2714
all 22291
all 22292
all 22293
s 21493
* 22295 117
s 22296
= 1424 22297
imp 22298 89
all 22299
imp 22300 89
* 1 22297
+ 22302 267
= 132 22303
imp 22304 89
all 22305
imp 22306 89
imp 22307 89
imp 22301 22308
imp 22309 89
* 22295 5
s 22311
= 956 22312
imp 22313 89
all 22314
imp 22315 89
* 1 22312
+ 22317 283
= 17 22318
imp 22319 89
all 22320
imp 22321 89
imp 22322 89
imp 22316 22323
imp 22324 89
imp 22325 89
imp 22310 22326
imp 22327 89
imp 22328 89
imp 22294 22329
imp 22330 89
imp 22331 89
imp 253 22332
imp 22333 89
imp 22334 89
imp 237 22335
imp 22336 89
imp 22337 89
all 22338
imp 22339 89
imp 22340 89
all 22341
imp 22342 89
imp 22343 89
all 22344
imp 22345 89
imp 22346 89
all 22347
imp 22348 89
* 260 132
* 889 283
* 22351 117
+ 22350 22352
= 17 22353
* 283 132
+ 2149 22355
= 1 22356
imp 22357 89
imp 22354 22358
imp 22359 89
imp 22349 22360
imp 2826 22361
+ 2022 2020
= 255 22363
imp 22364 89
all 22365
imp 22366 89
imp 22367 3192
all 22368
all 22369
all 22370
s 21511
* 22372 117
s 22373
= 939 22374
imp 22375 89
all 22376
imp 22377 89
* 1 22374
+ 22379 260
= 132 22380
imp 22381 89
all 22382
imp 22383 89
imp 22384 89
imp 22378 22385
imp 22386 89
* 22372 5
s 22388
= 956 22389
imp 22390 89
all 22391
imp 22392 89
* 1 22389
+ 22394 283
= 17 22395
imp 22396 89
all 22397
imp 22398 89
imp 22399 89
imp 22393 22400
imp 22401 89
imp 22402 89
imp 22387 22403
imp 22404 89
imp 22405 89
imp 22371 22406
imp 22407 89
imp 22408 89
imp 253 22409
imp 22410 89
imp 22411 89
imp 237 22412
imp 22413 89
imp 22414 89
all 22415
imp 22416 89
imp 22417 89
all 22418
imp 22419 89
imp 22420 89
all 22421
imp 22422 89
imp 22423 89
all 22424
imp 22425 89
* 267 283
* 896 260
* 22428 132
+ 22427 22429
= 5 22430
* 260 283
+ 15935 22432
= 1 22433
imp 22434 89
imp 22431 22435
imp 22436 89
imp 22426 22437
imp 3304 22438
all 22439
imp 13208 11857
imp 22441 89
imp 22442 89
imp 13196 22443
imp 22444 89
imp 22445 89
imp 253 22446
imp 22447 89
imp 22448 89
imp 237 22449
imp 22450 89
imp 22451 89
all 22452
imp 22453 89
imp 22454 89
all 22455
imp 22456 89
imp 22457 89
all 22458
imp 22459 89
imp 22460 89
all 22461
imp 22462 89
+ 2020 2271
= 255 22464
imp 22465 89
all 22466
imp 22467 89
imp 22468 13140
all 22469
all 22470
all 22471
s 21646
* 22473 117
s 22474
= 939 22475
imp 22476 89
all 22477
imp 22478 89
* 1 22475
+ 22480 260
= 132 22481
imp 22482 89
all 22483
imp 22484 89
imp 22485 89
imp 22479 22486
imp 22487 89
* 22473 5
s 22489
= 956 22490
imp 22491 89
all 22492
imp 22493 89
* 1 22490
+ 22495 283
= 17 22496
imp 22497 89
all 22498
imp 22499 89
imp 22500 89
imp 22494 22501
imp 22502 89
imp 22503 89
imp 22488 22504
imp 22505 89
imp 22506 89
imp 22472 22507
imp 22508 89
imp 22509 89
imp 253 22510
imp 22511 89
imp 22512 89
imp 237 22513
imp 22514 89
imp 22515 89
all 22516
imp 22517 89
imp 22518 89
all 22519
imp 22520 89
imp 22521 89
all 22522
imp 22523 89
imp 22524 89
all 22525
imp 22526 89
* 295 260
* 894 267
* 22529 17
+ 22528 22530
= 5 22531
* 267 260
+ 16037 22533
= 1 22534
imp 22535 89
imp 22532 22536
imp 22537 89
imp 22527 22538
imp 22463 22539
all 22540
all 22541
imp 13431 19464
imp 22543 89
imp 22544 89
imp 253 22545
imp 22546 89
imp 22547 89
imp 237 22548
imp 22549 89
imp 22550 89
all 22551
imp 22552 89
imp 22553 89
all 22554
imp 22555 89
imp 22556 89
all 22557
imp 22558 89
imp 22559 89
all 22560
imp 22561 89
+ 2271 2676
= 255 22563
imp 22564 89
all 22565
imp 22566 89
imp 22567 13375
all 22568
all 22569
all 22570
s 22286
* 22572 117
s 22573
= 939 22574
imp 22575 89
all 22576
imp 22577 89
* 1 22574
+ 22579 260
= 132 22580
imp 22581 89
all 22582
imp 22583 89
imp 22584 89
imp 22578 22585
imp 22586 89
* 22572 5
s 22588
= 956 22589
imp 22590 89
all 22591
imp 22592 89
* 1 22589
+ 22594 283
= 17 22595
imp 22596 89
all 22597
imp 22598 89
imp 22599 89
imp 22593 22600
imp 22601 89
imp 22602 89
imp 22587 22603
imp 22604 89
imp 22605 89
imp 22571 22606
imp 22607 89
imp 22608 89
imp 253 22609
imp 22610 89
imp 22611 89
imp 237 22612
imp 22613 89
imp 22614 89
all 22615
imp 22616 89
imp 22617 89
all 22618
imp 22619 89
imp 22620 89
all 22621
imp 22622 89
imp 22623 89
all 22624
imp 22625 89
* 293 117
* 1152 295
* 22628 17
+ 22627 22629
= 5 22630
* 295 117
+ 16133 22632
= 1 22633
imp 22634 89
imp 22631 22635
imp 22636 89
imp 22626 22637
imp 22562 22638
all 22639
all 22640
all 22641
imp 1149 3504
all 22643
all 22644
all 22645
imp 22646 1440
imp 22647 89
imp 22648 89
imp 253 22649
imp 22650 89
imp 22651 89
imp 237 22652
imp 22653 89
imp 22654 89
all 22655
imp 22656 89
imp 22657 89
all 22658
imp 22659 89
imp 22660 89
all 22661
imp 22662 89
imp 22663 89
all 22664
imp 22665 89
+ 2676 894
= 255 22667
imp 22668 89
all 22669
imp 22670 89
imp 22671 3504
all 22672
all 22673
all 22674
+ 2022 293
s 22676
* 22677 117
s 22678
= 939 22679
imp 22680 89
all 22681
imp 22682 89
* 1 22679
+ 22684 260
= 132 22685
imp 22686 89
all 22687
imp 22688 89
imp 22689 89
imp 22683 22690
imp 22691 89
* 22677 5
s 22693
= 956 22694
imp 22695 89
all 22696
imp 22697 89
* 1 22694
+ 22699 283
= 17 22700
imp 22701 89
all 22702
imp 22703 89
imp 22704 89
imp 22698 22705
imp 22706 89
imp 22707 89
imp 22692 22708
imp 22709 89
imp 22710 89
imp 22675 22711
imp 22712 89
imp 22713 89
imp 253 22714
imp 22715 89
imp 22716 89
imp 237 22717
imp 22718 89
imp 22719 89
all 22720
imp 22721 89
imp 22722 89
all 22723
imp 22724 89
imp 22725 89
all 22726
imp 22727 89
imp 22728 89
all 22729
imp 22730 89
* 889 117
* 1150 293
* 22733 17
+ 22732 22734
= 5 22735
+ 16196 22627
= 1 22737
imp 22738 89
imp 22736 22739
imp 22740 89
imp 22731 22741
imp 22666 22742
all 22743
all 22744
all 22745
all 22746
imp 2830 18164
imp 22748 89
imp 22749 89
imp 253 22750
imp 22751 89
imp 22752 89
imp 237 22753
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
+ 3154 894
= 255 22768
imp 22769 89
all 22770
imp 22771 89
imp 22772 3572
all 22773
all 22774
all 22775
+ 2020 293
s 22777
* 22778 117
s 22779
= 939 22780
imp 22781 89
all 22782
imp 22783 89
* 1 22780
+ 22785 260
= 132 22786
imp 22787 89
all 22788
imp 22789 89
imp 22790 89
imp 22784 22791
imp 22792 89
* 22778 5
s 22794
= 956 22795
imp 22796 89
all 22797
imp 22798 89
* 1 22795
+ 22800 283
= 17 22801
imp 22802 89
all 22803
imp 22804 89
imp 22805 89
imp 22799 22806
imp 22807 89
imp 22808 89
imp 22793 22809
imp 22810 89
imp 22811 89
imp 22776 22812
imp 22813 89
imp 22814 89
imp 253 22815
imp 22816 89
imp 22817 89
imp 237 22818
imp 22819 89
imp 22820 89
all 22821
imp 22822 89
imp 22823 89
all 22824
imp 22825 89
imp 22826 89
all 22827
imp 22828 89
imp 22829 89
all 22830
imp 22831 89
* 896 117
* 1479 283
* 22834 17
+ 22833 22835
= 5 22836
* 896 17
+ 22838 2154
= 1 22839
imp 22840 89
imp 22837 22841
imp 22842 89
imp 22832 22843
imp 19534 22844
all 22845
all 22846
all 22847
all 22848
all 22849
imp 22767 22850
imp 3308 2476
imp 22852 89
imp 22853 89
imp 253 22854
imp 22855 89
imp 22856 89
imp 237 22857
imp 22858 89
imp 22859 89
all 22860
imp 22861 89
imp 22862 89
all 22863
imp 22864 89
imp 22865 89
all 22866
imp 22867 89
imp 22868 89
all 22869
imp 22870 89
+ 4322 894
= 255 22872
imp 22873 89
all 22874
imp 22875 89
imp 22876 8680
all 22877
all 22878
all 22879
+ 2271 293
s 22881
* 22882 117
s 22883
= 939 22884
imp 22885 89
all 22886
imp 22887 89
* 1 22884
+ 22889 260
= 132 22890
imp 22891 89
all 22892
imp 22893 89
imp 22894 89
imp 22888 22895
imp 22896 89
* 22882 5
s 22898
= 956 22899
imp 22900 89
all 22901
imp 22902 89
* 1 22899
+ 22904 283
= 17 22905
imp 22906 89
all 22907
imp 22908 89
imp 22909 89
imp 22903 22910
imp 22911 89
imp 22912 89
imp 22897 22913
imp 22914 89
imp 22915 89
imp 22880 22916
imp 22917 89
imp 22918 89
imp 253 22919
imp 22920 89
imp 22921 89
imp 237 22922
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
* 2022 283
* 22937 17
+ 2149 22938
= 5 22939
imp 22940 2157
imp 22941 89
imp 22936 22942
imp 9359 22943
all 22944
all 22945
all 22946
all 22947
all 22948
imp 22871 22949
all 22950
imp 2088 3799
all 22952
all 22953
all 22954
imp 22955 2128
imp 22956 89
imp 22957 89
imp 253 22958
imp 22959 89
imp 22960 89
imp 237 22961
imp 22962 89
imp 22963 89
all 22964
imp 22965 89
imp 22966 89
all 22967
imp 22968 89
imp 22969 89
all 22970
imp 22971 89
imp 22972 89
all 22973
imp 22974 89
* 2020 283
* 22976 17
+ 2149 22977
= 5 22978
imp 22979 2157
imp 22980 89
imp 22975 22981
imp 15276 22982
all 22983
all 22984
all 22985
all 22986
all 22987
imp 20770 22988
all 22989
all 22990
+ 3830 2023
s 22992
+ 22993 1
= 22994 302
imp 22995 89
all 22996
imp 22997 89
+ 307 22992
= 267 22999
imp 23000 89
all 23001
imp 23002 89
imp 23003 89
imp 22998 23004
imp 23005 89
imp 23006 3863
imp 23007 89
imp 292 23008
imp 276 23009
imp 1149 23010
all 23011
all 23012
all 23013
imp 23014 1440
imp 23015 89
imp 23016 89
imp 253 23017
imp 23018 89
imp 23019 89
imp 237 23020
imp 23021 89
imp 23022 89
all 23023
imp 23024 89
imp 23025 89
all 23026
imp 23027 89
imp 23028 89
all 23029
imp 23030 89
imp 23031 89
all 23032
imp 23033 89
imp 2088 23010
all 23035
all 23036
all 23037
imp 23038 2128
imp 23039 89
imp 23040 89
imp 253 23041
imp 23042 89
imp 23043 89
imp 237 23044
imp 23045 89
imp 23046 89
all 23047
imp 23048 89
imp 23049 89
all 23050
imp 23051 89
imp 23052 89
all 23053
imp 23054 89
imp 23055 89
all 23056
imp 23057 89
imp 23058 2159
imp 23034 23059
all 23060
all 23061
all 23062
all 23063
all 23064
imp 20819 23065
all 23066
all 23067
all 23068
spec 2171 889 3459
spec 23069 293 23070
spec 22991 260 23071
spec 22951 283 23072
spec 22851 132 23073
mp 2370 23074 3459
spec 22747 267 23075
spec 22642 117 23076
spec 22542 17 23077
spec 22440 5 23078
spec 22362 1 23079
mp 2433 23080 3459
imp 9105 2714
all 23082
all 23083
all 23084
= 1424 9111
imp 23086 89
all 23087
imp 23088 89
+ 9116 267
= 132 23090
imp 23091 89
all 23092
imp 23093 89
imp 23094 89
imp 23089 23095
imp 23096 89
= 939 9126
imp 23098 89
all 23099
imp 23100 89
+ 9131 260
= 17 23102
imp 23103 89
all 23104
imp 23105 89
imp 23106 89
imp 23101 23107
imp 23108 89
imp 23109 89
imp 23097 23110
imp 23111 89
imp 23112 89
imp 23085 23113
imp 23114 89
imp 23115 89
imp 253 23116
imp 23117 89
imp 23118 89
imp 237 23119
imp 23120 89
imp 23121 89
all 23122
imp 23123 89
imp 23124 89
all 23125
imp 23126 89
imp 23127 89
all 23128
imp 23129 89
imp 23130 89
all 23131
imp 23132 89
= 1 2670
refl 2265
law 23135
subst 23134 2265 295 3459 23136
subst 23133 295 2265 23137 3459
mp 22285 23081 23138
mp 22218 3459 3459
intro 23140
intro 23141
mp 22222 23139 23142
intro 23143
dne 23144
subst 1918 5 22217 23145 10887
* 4038 117
+ 260 23147
* 22353 132
= 23148 23149
mp 22220 3459 3459
intro 23151
intro 23152
mp 22222 23139 23153
intro 23154
dne 23155
subst 15636 1 22219 23156 15706
* 889 22356
* 23158 117
+ 260 23159
= 23160 1
* 293 283
* 23162 17
* 23163 17
+ 283 23164
* 22215 117
* 23166 17
+ 23165 23167
* 22217 117
* 889 260
* 23170 117
* 23171 117
+ 260 23172
* 22351 132
* 23174 117
+ 23173 23175
= 23176 1
* 283 1986
* 22216 117
+ 23178 23179
* 132 132
* 260 23181
* 22352 132
+ 23182 23183
= 23184 1
* 132 293
* 117 23186
* 17 23187
* 117 283
* 117 23189
+ 23188 23190
= 1 23149
= 23149 1
* 17 23186
+ 23194 23189
* 23195 117
* 283 889
* 117 23197
* 132 260
+ 23198 23199
* 23200 132
= 23201 1
* 23194 117
* 23189 117
+ 23203 23204
* 23198 132
* 23199 132
+ 23206 23207
= 23208 1
+ 23188 23204
* 132 23197
* 117 23211
+ 23212 23207
+ 23212 1
= 23213 23214
= 23207 1
* 117 2154
* 132 22350
= 23218 1721
= 13538 1253
spec 66 283 3459
spec 23220 117 23221
refl 23217
law 23223
subst 23219 2154 23189 23222 23224
* 23199 1
* 132 13538
= 23226 23227
* 1695 1
* 283 59
= 23229 23230
all 23231
spec 86 117 3459
spec 23232 283 23233
spec 23228 117 23234
subst 23216 23217 23190 23225 23235
refl 23210
law 23237
subst 23215 23204 23190 23236 23238
+ 1 23207
= 23208 23240
= 23206 1
* 23186 117
* 17 23243
* 23197 132
* 117 23245
= 23246 391
= 23245 1
* 117 293
* 132 23249
* 132 889
* 283 23251
= 23252 1
* 117 132
* 23254 293
* 132 283
* 23256 1
* 132 1250
= 23257 23258
spec 23232 132 23233
spec 23259 293 23260
* 1868 293
* 22355 889
= 23263 17709
= 1250 20927
spec 66 132 3459
spec 23265 117 23266
refl 23262
law 23268
subst 23264 1868 23254 23267 23269
= 1 23263
* 22355 1
* 283 1721
= 23272 23273
* 14963 1
* 260 59
= 23275 23276
all 23277
spec 86 132 3459
spec 23278 117 23279
spec 23274 293 23280
subst 23271 23262 23250 23281 23269
subst 23253 23262 23255 23270 23282
subst 23253 23255 23187 23261 23283
* 132 22627
* 889 132
* 283 23286
= 23287 1250
= 4038 17709
spec 66 293 3459
spec 23289 117 23290
refl 23285
law 23292
subst 23288 22627 23249 23291 23293
* 23197 1
* 283 4038
= 23295 23296
spec 23278 293 23279
spec 23297 117 23298
subst 23248 23285 23250 23294 23299
subst 23248 23250 23187 23284 23300
refl 23244
law 23302
subst 23247 23243 23187 23301 23303
* 23198 1
* 117 23295
= 23305 23306
* 1388 1
* 132 59
= 23308 23309
all 23310
spec 86 17 3459
spec 23311 23186 23312
spec 23307 117 23313
subst 23242 23244 23188 23304 23314
refl 23205
law 23316
subst 23241 23203 23188 23315 23317
subst 23209 23210 23191 23239 23318
* 23200 1
+ 23305 23226
= 23320 23321
* 260 896
* 132 23323
+ 23324 5
* 23325 1
* 23324 1
+ 23327 59
= 23326 23328
all 23329
spec 80 23194 3459
spec 23330 23189 23331
spec 23322 117 23332
subst 23202 23205 23191 23319 23333
= 23149 22213
= 22353 1
+ 23189 23194
+ 23199 1
+ 1 23199
= 23338 23339
spec 15 23189 3459
spec 23340 23194 23341
+ 23189 22216
+ 23199 22352
= 23344 23338
= 22352 1
* 23186 17
* 23197 117
= 23348 1
* 132 294
* 283 16132
= 23351 1
* 17 132
* 23353 293
* 23189 1
* 117 1250
= 23355 23356
spec 23311 132 23312
spec 23357 293 23358
* 151 293
* 2154 889
= 23361 17709
spec 23265 17 23266
refl 23360
law 23364
subst 23362 151 23353 23363 23365
= 1 23361
* 2154 1
* 283 391
= 23368 23369
spec 23278 17 23279
spec 23370 293 23371
subst 23367 23360 23350 23372 23365
subst 23352 23360 23354 23366 23373
subst 23352 23354 23194 23359 23374
* 132 16133
* 283 22732
= 23377 1250
spec 23289 17 23290
refl 23376
law 23380
subst 23378 16133 294 23379 23381
spec 23297 17 23298
subst 23349 23376 23350 23382 23383
subst 23349 23350 23194 23375 23384
= 22352 1996
spec 23289 132 23290
refl 22216
law 23388
subst 23386 22215 23186 23387 23389
subst 23346 23347 23194 23385 23390
refl 23343
law 23392
subst 23345 22216 23194 23391 23393
+ 1 22352
= 22353 23395
refl 22217
law 23397
subst 23396 2154 23189 23222 23398
subst 23336 23343 23337 23394 23399
subst 23336 23337 23195 23342 23400
refl 23169
law 23402
subst 23335 22217 23195 23401 23403
subst 23193 23196 23191 23334 23404
subst 23192 23169 23191 23405 23403
+ 23190 23188
* 132 23199
+ 23408 1
+ 1 23408
= 23409 23410
spec 15 23190 3459
spec 23411 23188 23412
+ 23190 23179
+ 23408 23183
= 23415 23409
= 23183 1
= 23183 22213
refl 23179
law 23419
subst 23418 22216 23194 23391 23420
subst 23417 23203 23188 23315 23421
refl 23414
law 23423
subst 23416 23179 23188 23422 23424
+ 1 23183
= 23184 23426
= 23182 1
* 2154 117
* 22350 132
= 23430 22213
refl 23429
law 23432
subst 23431 2154 23189 23222 23433
= 1 23430
* 22350 1
* 260 1721
= 23436 23437
* 2622 1
* 267 59
= 23439 23440
all 23441
spec 86 283 3459
spec 23442 117 23443
spec 23438 117 23444
subst 23435 23429 23178 23445 23433
subst 23428 23429 23204 23434 23446
subst 23428 23204 23217 23235 23447
subst 23428 23217 23190 23225 23448
refl 23180
law 23450
subst 23427 23178 23190 23449 23451
subst 23185 23414 23407 23425 23452
subst 23185 23407 23191 23413 23453
subst 23185 23191 23169 23406 23454
+ 13538 23183
= 23176 23456
* 17 17
* 293 23458
+ 23459 51
= 1 23181
imp 2790 2473
imp 23462 89
imp 23463 89
imp 2778 23464
imp 23465 89
imp 23466 89
imp 253 23467
imp 23468 89
imp 23469 89
imp 237 23470
imp 23471 89
imp 23472 89
all 23473
imp 23474 89
imp 23475 89
all 23476
imp 23477 89
imp 23478 89
all 23479
imp 23480 89
imp 23481 89
all 23482
imp 23483 89
* 889 1989
+ 23485 51
= 23181 23486
imp 23484 23487
* 896 1989
+ 23489 51
= 491 23490
imp 18861 23491
all 23492
* 894 1989
+ 23494 51
= 491 23495
imp 20770 23496
all 23497
all 23498
= 2663 2008
imp 20819 2012
all 23501
all 23502
all 23503
imp 23500 23504
spec 2018 889 3459
spec 23505 293 23506
mp 2264 23507 3459
spec 23499 267 23508
spec 23493 117 23509
spec 23488 17 23510
mp 2433 23511 3459
refl 1986
law 23513
subst 23461 1986 23460 23512 23514
* 17 1026
* 17 23516
+ 23188 283
+ 23517 23518
* 283 23460
+ 23520 23179
* 889 1986
+ 23522 51
* 260 23523
+ 23524 23183
= 1 23525
= 23525 1
+ 23517 283
+ 23528 23188
* 260 889
* 117 23530
* 117 23531
+ 23532 260
+ 23533 23212
= 23534 1
+ 283 23188
+ 23517 23536
+ 260 23212
+ 23532 23538
+ 23532 1
= 23539 23540
spec 22135 23188 22136
refl 23537
law 23543
subst 23541 23536 23518 23542 23544
+ 23533 1
+ 23532 2941
= 23546 23547
* 267 896
* 132 23549
* 132 23550
+ 23551 5
+ 23552 1
+ 23551 8
= 23553 23554
all 23555
spec 23 23517 3459
spec 23556 283 23557
spec 23548 23188 23558
subst 23535 23537 23519 23545 23559
+ 23528 23179
+ 23533 23183
= 23562 23546
refl 23561
law 23564
subst 23563 23179 23188 23422 23565
= 23525 23426
= 23524 1
* 17 294
+ 51 23569
* 283 23570
* 117 16132
+ 51 23572
* 260 23573
= 23574 1
+ 283 23517
spec 22135 23517 22136
* 283 51
* 283 23569
+ 23578 23579
* 260 51
* 260 23572
+ 23581 23582
= 23583 1
+ 283 23579
+ 260 23582
= 23586 2941
= 23582 1
* 283 294
* 17 23589
* 260 16132
* 117 23591
= 23592 391
= 23591 1
* 1387 293
* 3093 1
* 117 13538
= 23596 23597
spec 23311 283 23312
spec 23598 293 23599
* 3094 293
* 2149 889
= 23602 17709
spec 23220 17 23221
refl 23601
law 23605
subst 23603 3094 1387 23604 23606
= 1 23602
* 2149 1
* 260 391
= 23609 23610
spec 23442 17 23443
spec 23611 293 23612
subst 23608 23601 23589 23613 23606
subst 23594 23601 23595 23607 23614
subst 23594 23595 23516 23600 23615
refl 23590
law 23617
subst 23593 23589 23516 23616 23618
* 1387 294
spec 23598 294 23599
* 3094 294
* 2149 16132
* 1 16132
= 23623 23624
refl 23622
law 23626
subst 23625 3094 1387 23604 23627
= 1 23623
spec 23611 294 23612
subst 23629 23622 23579 23630 23627
subst 23588 23622 23620 23628 23631
subst 23588 23620 23590 23621 23632
subst 23588 23590 23517 23619 23633
refl 23585
law 23635
subst 23587 23579 23517 23634 23636
+ 1 23582
= 23583 23638
spec 53 283 3459
refl 23580
law 23641
subst 23639 23578 283 23640 23642
subst 23584 23585 23576 23637 23643
* 260 238
+ 23581 13538
= 23645 23646
* 267 8
+ 2622 2624
= 23648 23649
all 23650
spec 74 283 3459
spec 23651 51 23652
spec 23647 23569 23653
subst 23575 23580 23576 23644 23654
subst 23575 23576 23528 23577 23655
= 23524 13538
= 23523 1
+ 23569 51
+ 23572 1
+ 1 23572
= 23660 23661
spec 15 23569 3459
spec 23662 51 23663
= 23523 2008
= 23522 1
* 17 16133
* 117 22732
= 23668 391
refl 23667
law 23670
subst 23669 16133 294 23379 23671
* 294 17
* 16132 1
* 117 4038
= 23674 23675
spec 23311 293 23312
spec 23676 17 23677
* 16133 17
* 22732 117
= 23680 1996
refl 23679
law 23682
subst 23681 16133 294 23379 23683
= 1 23680
* 22732 1
* 889 391
= 23686 23687
* 897 1
* 896 59
= 23689 23690
all 23691
spec 86 293 3459
spec 23692 17 23693
spec 23688 17 23694
subst 23685 23679 23459 23695 23683
subst 23666 23679 23673 23684 23696
subst 23666 23673 23667 23678 23697
subst 23666 23667 23569 23672 23698
refl 23460
law 23700
subst 23665 23459 23569 23699 23701
subst 23658 23659 23570 23664 23702
refl 23520
law 23704
subst 23657 23460 23570 23703 23705
subst 23568 23571 23528 23656 23706
refl 23521
law 23708
subst 23567 23520 23528 23707 23709
subst 23527 23561 23529 23566 23710
subst 23527 23529 23519 23560 23711
subst 23526 23521 23519 23712 23709
+ 23528 23167
+ 23533 23175
= 23715 23546
= 23175 1
* 23187 17
* 23211 117
= 23719 1
* 117 23194
* 132 23198
= 23722 1
* 17 117
* 23724 23186
* 23254 1
* 117 1721
= 23726 23727
spec 23311 117 23312
spec 23728 23186 23729
* 500 23186
* 1868 23197
* 1 23197
= 23732 23733
= 1721 22213
spec 66 117 3459
spec 23735 17 23736
refl 23731
law 23738
subst 23734 500 23724 23737 23739
= 1 23732
* 1868 1
* 132 391
= 23742 23743
spec 23232 17 23233
spec 23744 23186 23745
subst 23741 23731 23721 23746 23739
subst 23723 23731 23725 23740 23747
subst 23723 23725 23188 23730 23748
* 117 23347
* 132 23348
= 23751 1721
refl 23750
law 23753
subst 23752 23347 23194 23385 23754
* 23211 1
* 132 23295
= 23756 23757
spec 23232 23186 23233
spec 23758 17 23759
subst 23720 23750 23721 23755 23760
subst 23720 23721 23188 23749 23761
= 23175 1996
= 23174 1
= 23174 22213
refl 23166
law 23766
subst 23765 22215 23186 23387 23767
subst 23764 23243 23187 23301 23768
refl 23167
law 23770
subst 23763 23166 23187 23769 23771
subst 23717 23718 23188 23762 23772
refl 23714
law 23774
subst 23716 23167 23188 23773 23775
+ 1 23175
= 23176 23777
= 23173 1
= 23173 2941
= 23172 1
* 23516 17
* 23531 117
= 23783 1
* 1026 17
* 17 23785
* 23530 117
* 117 23787
= 23788 391
= 23787 1
* 283 16133
* 260 22732
= 23792 13538
refl 23791
law 23794
subst 23793 16133 294 23379 23795
* 23530 1
* 260 4038
= 23797 23798
spec 23442 293 23443
spec 23799 17 23800
subst 23790 23791 23589 23796 23801
subst 23790 23589 23516 23616 23802
refl 23786
law 23804
subst 23789 23785 23516 23803 23805
* 23531 1
* 117 23797
= 23807 23808
spec 23311 1026 23312
spec 23809 17 23810
subst 23784 23786 23517 23806 23811
= 23172 1996
= 23171 1
= 23171 1996
spec 23289 283 23290
refl 23163
law 23817
subst 23815 23162 1026 23816 23818
subst 23814 23785 23516 23803 23819
refl 23164
law 23821
subst 23813 23163 23516 23820 23822
subst 23781 23782 23517 23812 23823
refl 23165
law 23825
subst 23780 23164 23517 23824 23826
subst 23779 23576 23528 23577 23827
refl 23168
law 23829
subst 23778 23165 23528 23828 23830
subst 23177 23714 23529 23776 23831
subst 23177 23529 23519 23560 23832
subst 23177 23519 23521 23713 23833
subst 23457 23460 1986 23515 23834
subst 23177 23180 23169 23455 23835
= 1 23176
subst 23837 23168 23519 23833 23830
+ 23517 23188
+ 283 23839
+ 23532 23212
+ 260 23841
= 23842 1
+ 260 23540
= 23844 23547
+ 267 8
+ 5 8243
= 23846 23847
all 23848
spec 34 283 3459
spec 23849 23517 23850
spec 23845 23188 23851
subst 23843 23537 23519 23545 23852
= 23160 2941
* 293 22219
* 23855 17
= 23159 1
+ 23516 23187
* 23858 17
+ 23531 23211
* 23860 117
= 23861 1
+ 23782 23718
+ 23783 23719
= 23864 1
+ 23517 23718
+ 23532 23719
= 23867 23540
refl 23866
law 23869
subst 23868 23718 23188 23762 23870
+ 1 23719
= 23864 23872
refl 23863
law 23874
subst 23873 23782 23517 23812 23875
subst 23865 23866 23839 23871 23876
* 23860 1
+ 23807 23756
= 23878 23879
+ 23550 5
* 23881 1
* 23550 1
+ 23883 59
= 23882 23884
all 23885
spec 80 23516 3459
spec 23886 23187 23887
spec 23880 17 23888
subst 23862 23863 23839 23877 23889
= 23159 1996
= 23158 1
+ 1387 23254
* 293 23893
+ 3093 23256
* 889 23895
= 23896 1
* 293 1387
* 293 23254
+ 23898 23899
* 889 3093
* 889 23256
+ 23901 23902
= 23903 1
+ 23516 23899
+ 23531 23902
+ 23531 1
= 23906 23907
= 23902 1
* 117 22215
* 132 22351
= 23911 1721
refl 23910
law 23913
subst 23912 22215 23186 23387 23914
* 23249 132
* 23251 1
* 132 4038
= 23917 23918
spec 23232 293 23233
spec 23919 132 23920
* 22627 132
* 23286 283
= 23923 20927
refl 23922
law 23925
subst 23924 22627 23249 23291 23926
= 1 23923
* 23286 1
* 889 1721
= 23929 23930
spec 23692 117 23693
spec 23931 132 23932
subst 23928 23922 23899 23933 23926
subst 23909 23922 23916 23927 23934
subst 23909 23916 23910 23921 23935
subst 23909 23910 23187 23915 23936
refl 23905
law 23938
subst 23908 23899 23187 23937 23939
+ 1 23902
= 23903 23941
= 23901 1
* 17 23162
* 117 23170
= 23945 391
refl 23944
law 23947
subst 23946 23162 1026 23816 23948
* 294 283
spec 23676 283 23677
* 16133 283
* 22732 260
= 23953 1253
refl 23952
law 23955
subst 23954 16133 294 23379 23956
= 1 23953
spec 23688 283 23694
subst 23958 23952 23898 23959 23956
subst 23943 23952 23950 23957 23960
subst 23943 23950 23944 23951 23961
subst 23943 23944 23516 23949 23962
refl 23900
law 23964
subst 23942 23898 23516 23963 23965
subst 23904 23905 23858 23940 23966
+ 3093 1
* 889 23968
+ 23901 4038
= 23969 23970
* 896 8
+ 897 4412
= 23972 23973
all 23974
spec 74 293 3459
spec 23975 1387 23976
spec 23971 23254 23977
subst 23897 23900 23858 23967 23978
= 23158 4038
= 22356 1
+ 1387 1868
+ 3093 22355
= 23983 23968
refl 23982
law 23985
subst 23984 1868 23254 23267 23986
+ 1 22355
= 22356 23988
refl 22219
law 23990
subst 23989 3094 1387 23604 23991
subst 23981 23982 23893 23987 23992
refl 23855
law 23994
subst 23980 22219 23893 23993 23995
subst 23892 23894 23858 23979 23996
refl 23856
law 23998
subst 23891 23855 23858 23997 23999
subst 23857 23859 23839 23890 24000
+ 283 23856
refl 24002
law 24003
subst 23854 23856 23839 24001 24004
subst 23161 23840 23519 23853 24005
subst 23161 23519 23168 23838 24006
subst 23161 23168 23169 23836 24007
subst 23150 22219 1 23157 24008
subst 22214 22217 5 23146 24009
mp 2500 3459 24010
+ 283 1996
= 24012 1388
* 22353 117
+ 283 24014
= 24015 1721
= 24015 1
* 2154 17
+ 132 24018
* 22216 17
+ 24019 24020
* 117 22219
* 22350 117
+ 283 24023
* 22352 117
+ 24024 24025
= 24026 1
* 3094 117
* 132 1986
+ 24028 24029
* 2149 132
* 283 23181
+ 24031 24032
= 24033 1
* 17 23189
* 117 23254
+ 24035 24036
* 132 22356
= 1 24038
= 24038 1
* 117 23893
* 132 23895
= 24042 1
* 117 1387
+ 24044 24036
* 132 3093
* 132 23256
+ 24046 24047
+ 1 24047
= 24048 24049
= 24046 1
* 23724 283
spec 23728 283 23729
* 500 283
* 1868 260
= 24055 1253
refl 24054
law 24057
subst 24056 500 23724 23737 24058
= 1 24055
spec 23744 283 23745
subst 24060 24054 24044 24061 24058
subst 24051 24054 24052 24059 24062
subst 24051 24052 24035 24053 24063
refl 24045
law 24065
subst 24050 24044 24035 24064 24066
* 132 23968
+ 24046 1721
= 24068 24069
* 283 8
+ 1695 1250
= 24071 24072
all 24073
spec 74 117 3459
spec 24074 1387 24075
spec 24070 23254 24076
subst 24043 24045 24037 24067 24077
= 24038 1721
refl 24022
law 24080
subst 24079 22219 23893 23993 24081
subst 24040 24041 24037 24078 24082
subst 24039 24022 24037 24083 24081
+ 24035 24029
* 117 23199
+ 24086 24032
+ 24086 1
= 24087 24088
= 24032 1
* 117 1868
* 132 22355
= 24092 1721
refl 24091
law 24094
subst 24093 1868 23254 23267 24095
* 23254 117
spec 23259 117 23260
* 1868 117
* 22355 132
= 24100 22213
refl 24099
law 24102
subst 24101 1868 23254 23267 24103
= 1 24100
spec 23274 117 23280
subst 24105 24099 24029 24106 24103
subst 24090 24099 24097 24104 24107
subst 24090 24097 24091 24098 24108
subst 24090 24091 24036 24096 24109
refl 24085
law 24111
subst 24089 24029 24036 24110 24112
+ 1 24032
= 24033 24114
= 24031 1
* 1387 117
* 3093 132
= 24118 1
* 17 2154
* 117 22350
= 24121 391
refl 24120
law 24123
subst 24122 2154 23189 23222 24124
spec 23598 117 23599
subst 24119 24120 24035 24125 24126
= 24031 22213
refl 24028
law 24129
subst 24128 3094 1387 23604 24130
subst 24116 24117 24035 24127 24131
refl 24030
law 24133
subst 24115 24028 24035 24132 24134
subst 24034 24085 24037 24113 24135
subst 24034 24037 24022 24084 24136
+ 24031 1250
= 24026 24138
* 17 23194
+ 24035 132
+ 24140 24141
* 132 23460
+ 24028 24143
* 283 23523
+ 24031 24145
= 1 24146
= 24146 1
+ 24140 132
+ 24035 24149
* 117 23198
+ 24151 1
+ 24086 24152
+ 24151 24088
= 24153 24154
* 283 267
* 132 24156
+ 24157 8
+ 24157 1
+ 5 24159
= 24158 24160
all 24161
spec 34 24035 3459
spec 24162 24140 24163
spec 24155 132 24164
+ 24035 24143
+ 24086 24145
= 24167 24088
= 24145 1
* 132 23570
* 283 23573
= 24171 1
+ 132 24140
= 11474 4425
spec 15 132 3459
spec 24174 24140 24175
* 132 51
* 132 23569
+ 24177 24178
* 283 23572
+ 23578 24180
= 24181 1
+ 132 24178
+ 283 24180
= 24184 11474
= 24180 1
* 17 23350
* 117 23351
= 24188 391
refl 24187
law 24190
subst 24189 23350 23194 23375 24191
* 23353 294
spec 23357 294 23358
* 151 294
* 2154 16132
= 24196 23624
refl 24195
law 24198
subst 24197 151 23353 23363 24199
= 1 24196
spec 23370 294 23371
subst 24201 24195 24178 24202 24199
subst 24186 24195 24193 24200 24203
subst 24186 24193 24187 24194 24204
subst 24186 24187 24140 24192 24205
refl 24183
law 24207
subst 24185 24178 24140 24206 24208
+ 1 24180
= 24181 24210
spec 53 132 3459
refl 24179
law 24213
subst 24211 24177 132 24212 24214
subst 24182 24183 24173 24209 24215
* 283 238
+ 23578 1250
= 24217 24218
* 260 8
+ 14963 13538
= 24220 24221
all 24222
spec 74 132 3459
spec 24223 51 24224
spec 24219 23569 24225
subst 24172 24179 24173 24216 24226
subst 24172 24173 24149 24176 24227
= 24145 1250
refl 24143
law 24230
subst 24229 23460 23570 23703 24231
subst 24169 24170 24149 24228 24232
refl 24166
law 24234
subst 24168 24143 24149 24233 24235
+ 1 24145
= 24146 24237
refl 24144
law 24239
subst 24238 24028 24035 24132 24240
subst 24148 24166 24150 24236 24241
subst 24148 24150 24142 24165 24242
subst 24147 24144 24142 24243 24240
+ 24141 24140
+ 24086 283
+ 24246 24151
= 24247 1
+ 24035 24173
+ 283 24151
+ 24086 24250
= 24251 24088
refl 24249
law 24253
subst 24252 24173 24149 24176 24254
+ 24246 1
+ 24086 11474
= 24256 24257
+ 24157 5
+ 24259 1
= 24260 24158
all 24261
spec 23 24035 3459
spec 24262 132 24263
spec 24258 24140 24264
subst 24248 24249 24150 24255 24265
subst 24248 24150 24142 24165 24266
+ 24141 24020
+ 24246 24025
= 24269 24256
= 24025 1
* 23194 17
* 23198 117
= 24273 1
* 17 23347
* 117 23348
= 24276 391
refl 24275
law 24278
subst 24277 23347 23194 23385 24279
spec 23307 17 23313
subst 24274 24275 24140 24280 24281
= 24025 1996
refl 24020
law 24284
subst 24283 22216 23194 23391 24285
subst 24271 24272 24140 24282 24286
refl 24268
law 24288
subst 24270 24020 24140 24287 24289
+ 1 24025
= 24026 24291
= 24024 1
+ 132 24035
spec 24174 24035 24175
= 24024 11474
= 24023 1
* 23189 17
* 23199 117
= 24299 1
* 117 3094
* 132 2149
= 24302 1721
refl 24301
law 24304
subst 24303 3094 1387 23604 24305
spec 23228 17 23234
subst 24300 24301 24044 24306 24307
subst 24300 24044 24035 24064 24308
= 24023 1996
refl 24018
law 24311
subst 24310 2154 23189 23222 24312
subst 24297 24298 24035 24309 24313
refl 24019
law 24315
subst 24296 24018 24035 24314 24316
subst 24293 24294 24141 24295 24317
refl 24021
law 24319
subst 24292 24019 24141 24318 24320
subst 24027 24268 24245 24290 24321
subst 24027 24245 24142 24267 24322
subst 24027 24142 24144 24244 24323
subst 24139 23460 1986 23515 24324
subst 24027 24030 24022 24137 24325
= 1 24026
subst 24327 24021 24142 24323 24320
+ 24140 24035
+ 132 24329
+ 24151 24086
+ 283 24331
= 24332 1
+ 24140 24294
+ 283 24086
+ 24151 24335
= 24336 24152
refl 24334
law 24338
subst 24337 24294 24141 24295 24339
+ 283 24152
+ 24151 11474
= 24341 24342
+ 260 8
+ 5 2941
= 24344 24345
all 24346
spec 34 132 3459
spec 24347 24140 24348
spec 24343 24035 24349
subst 24333 24334 24142 24340 24350
= 24015 11474
* 22217 17
= 24014 1
* 23195 17
* 23200 117
= 24356 1
+ 24272 24298
+ 24273 24299
= 24359 1
+ 24140 24298
+ 24151 24299
= 24362 24152
refl 24361
law 24364
subst 24363 24298 24035 24309 24365
+ 1 24299
= 24359 24367
refl 24358
law 24369
subst 24368 24272 24140 24282 24370
subst 24360 24361 24329 24366 24371
spec 23322 17 23332
subst 24357 24358 24329 24372 24373
= 24014 1996
refl 24353
law 24376
subst 24375 22217 23195 23401 24377
subst 24354 24355 24329 24374 24378
+ 132 24353
refl 24380
law 24381
subst 24352 24353 24329 24379 24382
subst 24017 24330 24142 24351 24383
subst 24017 24142 24021 24328 24384
subst 24017 24021 24022 24326 24385
subst 24016 22219 1 23157 24386
subst 24013 22217 5 23146 24387
mp 2503 24011 24388
intro 24389
intro 24390
intro 24391
intro 24392
intro 24393
intro 24394
gen 24395
gen 24396
gen 24397
gen 24398
gen 24399
gen 24400
gen 24401
gen 24402
gen 24403
gen 24404
gen 24405
mp 2522 22210 24406
intro 24407
* 117 3123
= 24409 22126
spec 2242 3123 3459
* 132 12591
= 24412 1
+ 1986 1986
+ 23181 23181
= 24415 1
* 3094 17
+ 1986 24417
+ 24418 51
= 2008 1987
* 2149 117
+ 23181 24421
= 1 24422
= 5 24418
+ 500 23724
= 1 24425
imp 24426 89
imp 24424 24427
+ 894 894
= 255 24429
imp 24430 89
all 24431
imp 24432 89
imp 24433 1189
all 24434
all 24435
all 24436
+ 293 293
s 24438
* 24439 117
s 24440
= 939 24441
imp 24442 89
all 24443
imp 24444 89
* 1 24441
+ 24446 260
= 132 24447
imp 24448 89
all 24449
imp 24450 89
imp 24451 89
imp 24445 24452
imp 24453 89
* 24439 5
s 24455
= 956 24456
imp 24457 89
all 24458
imp 24459 89
* 1 24456
+ 24461 283
= 17 24462
imp 24463 89
all 24464
imp 24465 89
imp 24466 89
imp 24460 24467
imp 24468 89
imp 24469 89
imp 24454 24470
imp 24471 89
imp 24472 89
imp 24437 24473
imp 24474 89
imp 24475 89
imp 253 24476
imp 24477 89
imp 24478 89
imp 237 24479
imp 24480 89
imp 24481 89
all 24482
imp 24483 89
imp 24484 89
all 24485
imp 24486 89
imp 24487 89
all 24488
imp 24489 89
imp 24490 89
all 24491
imp 24492 89
+ 1152 1152
= 255 24494
imp 24495 89
all 24496
imp 24497 89
imp 24498 1517
all 24499
all 24500
all 24501
+ 889 889
s 24503
* 24504 117
s 24505
= 1424 24506
imp 24507 89
all 24508
imp 24509 89
* 1 24506
+ 24511 267
= 132 24512
imp 24513 89
all 24514
imp 24515 89
imp 24516 89
imp 24510 24517
imp 24518 89
* 24504 5
s 24520
= 956 24521
imp 24522 89
all 24523
imp 24524 89
* 1 24521
+ 24526 283
= 17 24527
imp 24528 89
all 24529
imp 24530 89
imp 24531 89
imp 24525 24532
imp 24533 89
imp 24534 89
imp 24519 24535
imp 24536 89
imp 24537 89
imp 24502 24538
imp 24539 89
imp 24540 89
imp 253 24541
imp 24542 89
imp 24543 89
imp 237 24544
imp 24545 89
imp 24546 89
all 24547
imp 24548 89
imp 24549 89
all 24550
imp 24551 89
imp 24552 89
all 24553
imp 24554 89
imp 24555 89
all 24556
imp 24557 89
= 17 24422
+ 1868 23254
= 1 24560
imp 24561 89
imp 24559 24562
imp 24563 89
imp 24558 24564
imp 15797 24565
+ 1150 1150
= 255 24567
imp 24568 89
all 24569
imp 24570 89
imp 24571 15885
all 24572
all 24573
all 24574
+ 896 896
s 24576
* 24577 117
s 24578
= 939 24579
imp 24580 89
all 24581
imp 24582 89
* 1 24579
+ 24584 260
= 132 24585
imp 24586 89
all 24587
imp 24588 89
imp 24589 89
imp 24583 24590
imp 24591 89
* 24577 5
s 24593
= 956 24594
imp 24595 89
all 24596
imp 24597 89
* 1 24594
+ 24599 283
= 17 24600
imp 24601 89
all 24602
imp 24603 89
imp 24604 89
imp 24598 24605
imp 24606 89
imp 24607 89
imp 24592 24608
imp 24609 89
imp 24610 89
imp 24575 24611
imp 24612 89
imp 24613 89
imp 253 24614
imp 24615 89
imp 24616 89
imp 237 24617
imp 24618 89
imp 24619 89
all 24620
imp 24621 89
imp 24622 89
all 24623
imp 24624 89
imp 24625 89
all 24626
imp 24627 89
imp 24628 89
all 24629
imp 24630 89
* 283 283
* 15935 132
+ 24632 24633
= 5 24634
+ 22355 23256
= 1 24636
imp 24637 89
imp 24635 24638
imp 24639 89
imp 24631 24640
imp 15909 24641
all 24642
+ 1479 1479
= 255 24644
imp 24645 89
all 24646
imp 24647 89
imp 24648 2059
all 24649
all 24650
all 24651
s 24429
* 24653 117
s 24654
= 939 24655
imp 24656 89
all 24657
imp 24658 89
* 1 24655
+ 24660 260
= 132 24661
imp 24662 89
all 24663
imp 24664 89
imp 24665 89
imp 24659 24666
imp 24667 89
* 24653 5
s 24669
= 956 24670
imp 24671 89
all 24672
imp 24673 89
* 1 24670
+ 24675 283
= 17 24676
imp 24677 89
all 24678
imp 24679 89
imp 24680 89
imp 24674 24681
imp 24682 89
imp 24683 89
imp 24668 24684
imp 24685 89
imp 24686 89
imp 24652 24687
imp 24688 89
imp 24689 89
imp 253 24690
imp 24691 89
imp 24692 89
imp 237 24693
imp 24694 89
imp 24695 89
all 24696
imp 24697 89
imp 24698 89
all 24699
imp 24700 89
imp 24701 89
all 24702
imp 24703 89
imp 24704 89
all 24705
imp 24706 89
+ 2173 2150
= 5 24708
* 283 260
+ 2153 24710
= 1 24711
imp 24712 89
imp 24709 24713
imp 24714 89
imp 24707 24715
imp 15973 24716
all 24717
all 24718
+ 2022 2022
= 255 24720
imp 24721 89
all 24722
imp 24723 89
imp 24724 2309
all 24725
all 24726
all 24727
s 24494
* 24729 117
s 24730
= 939 24731
imp 24732 89
all 24733
imp 24734 89
* 1 24731
+ 24736 260
= 132 24737
imp 24738 89
all 24739
imp 24740 89
imp 24741 89
imp 24735 24742
imp 24743 89
* 24729 5
s 24745
= 956 24746
imp 24747 89
all 24748
imp 24749 89
* 1 24746
+ 24751 283
= 17 24752
imp 24753 89
all 24754
imp 24755 89
imp 24756 89
imp 24750 24757
imp 24758 89
imp 24759 89
imp 24744 24760
imp 24761 89
imp 24762 89
imp 24728 24763
imp 24764 89
imp 24765 89
imp 253 24766
imp 24767 89
imp 24768 89
imp 237 24769
imp 24770 89
imp 24771 89
all 24772
imp 24773 89
imp 24774 89
all 24775
imp 24776 89
imp 24777 89
all 24778
imp 24779 89
imp 24780 89
all 24781
imp 24782 89
* 267 117
* 293 260
* 24785 17
+ 24784 24786
= 5 24787
* 267 17
+ 24789 2149
= 1 24790
imp 24791 89
imp 24788 24792
imp 24793 89
imp 24783 24794
imp 16068 24795
all 24796
all 24797
all 24798
+ 2020 894
= 255 24800
imp 24801 89
all 24802
imp 24803 89
imp 24804 2714
all 24805
all 24806
all 24807
+ 1150 293
s 24809
* 24810 117
s 24811
= 939 24812
imp 24813 89
all 24814
imp 24815 89
* 1 24812
+ 24817 260
= 132 24818
imp 24819 89
all 24820
imp 24821 89
imp 24822 89
imp 24816 24823
imp 24824 89
* 24810 5
s 24826
= 956 24827
imp 24828 89
all 24829
imp 24830 89
* 1 24827
+ 24832 283
= 17 24833
imp 24834 89
all 24835
imp 24836 89
imp 24837 89
imp 24831 24838
imp 24839 89
imp 24840 89
imp 24825 24841
imp 24842 89
imp 24843 89
imp 24808 24844
imp 24845 89
imp 24846 89
imp 253 24847
imp 24848 89
imp 24849 89
imp 237 24850
imp 24851 89
imp 24852 89
all 24853
imp 24854 89
imp 24855 89
all 24856
imp 24857 89
imp 24858 89
all 24859
imp 24860 89
imp 24861 89
all 24862
imp 24863 89
* 889 267
* 24865 17
+ 22632 24866
= 5 24867
+ 16037 24784
= 1 24869
imp 24870 89
imp 24868 24871
imp 24872 89
imp 24864 24873
imp 16170 24874
all 24875
all 24876
all 24877
all 24878
+ 2271 894
= 255 24880
imp 24881 89
all 24882
imp 24883 89
imp 24884 3192
all 24885
all 24886
all 24887
+ 1479 293
s 24889
* 24890 117
s 24891
= 939 24892
imp 24893 89
all 24894
imp 24895 89
* 1 24892
+ 24897 260
= 132 24898
imp 24899 89
all 24900
imp 24901 89
imp 24902 89
imp 24896 24903
imp 24904 89
* 24890 5
s 24906
= 956 24907
imp 24908 89
all 24909
imp 24910 89
* 1 24907
+ 24912 283
= 17 24913
imp 24914 89
all 24915
imp 24916 89
imp 24917 89
imp 24911 24918
imp 24919 89
imp 24920 89
imp 24905 24921
imp 24922 89
imp 24923 89
imp 24888 24924
imp 24925 89
imp 24926 89
imp 253 24927
imp 24928 89
imp 24929 89
imp 237 24930
imp 24931 89
imp 24932 89
all 24933
imp 24934 89
imp 24935 89
all 24936
imp 24937 89
imp 24938 89
all 24939
imp 24940 89
imp 24941 89
all 24942
imp 24943 89
* 896 283
* 24945 17
+ 22627 24946
= 5 24947
+ 16133 2154
= 1 24949
imp 24950 89
imp 24948 24951
imp 24952 89
imp 24944 24953
imp 18841 24954
all 24955
all 24956
all 24957
all 24958
all 24959
imp 16994 24960
imp 22671 13140
all 24962
all 24963
all 24964
imp 24965 22711
imp 24966 89
imp 24967 89
imp 253 24968
imp 24969 89
imp 24970 89
imp 237 24971
imp 24972 89
imp 24973 89
all 24974
imp 24975 89
imp 24976 89
all 24977
imp 24978 89
imp 24979 89
all 24980
imp 24981 89
imp 24982 89
all 24983
imp 24984 89
* 20903 17
+ 2149 24986
= 5 24987
imp 24988 2157
imp 24989 89
imp 24985 24990
imp 18326 24991
all 24992
all 24993
all 24994
all 24995
all 24996
imp 17015 24997
all 24998
imp 1149 13375
all 25000
all 25001
all 25002
imp 25003 1440
imp 25004 89
imp 25005 89
imp 253 25006
imp 25007 89
imp 25008 89
imp 237 25009
imp 25010 89
imp 25011 89
all 25012
imp 25013 89
imp 25014 89
all 25015
imp 25016 89
imp 25017 89
all 25018
imp 25019 89
imp 25020 89
all 25021
imp 25022 89
imp 2088 13375
all 25024
all 25025
all 25026
imp 25027 2128
imp 25028 89
imp 25029 89
imp 253 25030
imp 25031 89
imp 25032 89
imp 237 25033
imp 25034 89
imp 25035 89
all 25036
imp 25037 89
imp 25038 89
all 25039
imp 25040 89
imp 25041 89
all 25042
imp 25043 89
imp 25044 89
all 25045
imp 25046 89
* 1152 283
* 25048 17
+ 2149 25049
= 5 25050
imp 25051 2157
imp 25052 89
imp 25047 25053
imp 25023 25054
all 25055
all 25056
all 25057
all 25058
all 25059
imp 17041 25060
all 25061
all 25062
+ 3466 2023
s 25064
+ 25065 1
= 25066 302
imp 25067 89
all 25068
imp 25069 89
+ 307 25064
= 267 25071
imp 25072 89
all 25073
imp 25074 89
imp 25075 89
imp 25070 25076
imp 25077 89
imp 25078 3500
imp 25079 89
imp 292 25080
imp 276 25081
imp 1149 25082
all 25083
all 25084
all 25085
imp 25086 1440
imp 25087 89
imp 25088 89
imp 253 25089
imp 25090 89
imp 25091 89
imp 237 25092
imp 25093 89
imp 25094 89
all 25095
imp 25096 89
imp 25097 89
all 25098
imp 25099 89
imp 25100 89
all 25101
imp 25102 89
imp 25103 89
all 25104
imp 25105 89
imp 2088 25082
all 25107
all 25108
all 25109
imp 25110 2128
imp 25111 89
imp 25112 89
imp 253 25113
imp 25114 89
imp 25115 89
imp 237 25116
imp 25117 89
imp 25118 89
all 25119
imp 25120 89
imp 25121 89
all 25122
imp 25123 89
imp 25124 89
all 25125
imp 25126 89
imp 25127 89
all 25128
imp 25129 89
imp 25130 2159
imp 25106 25131
all 25132
all 25133
all 25134
all 25135
all 25136
imp 17087 25137
all 25138
all 25139
all 25140
spec 2171 260 3459
spec 25141 283 25142
spec 25063 132 25143
spec 24999 117 25144
spec 24961 17 25145
mp 1460 25146 3459
spec 24879 132 25147
spec 24799 117 25148
spec 24719 17 25149
spec 24643 5 25150
spec 24566 1 25151
mp 1460 25152 3459
imp 17306 23113
imp 25154 89
imp 25155 89
imp 253 25156
imp 25157 89
imp 25158 89
imp 237 25159
imp 25160 89
imp 25161 89
all 25162
imp 25163 89
imp 25164 89
all 25165
imp 25166 89
imp 25167 89
all 25168
imp 25169 89
imp 25170 89
all 25171
imp 25172 89
+ 132 132
= 15748 1
* 11940 132
* 11940 283
= 25177 1
* 51 132
+ 25179 25179
+ 22138 22138
= 25181 1
+ 132 25179
+ 283 22138
= 25184 11474
spec 56 132 3459
refl 25183
law 25187
subst 25185 25179 132 25186 25188
+ 1 22138
= 25181 25190
refl 25180
law 25192
subst 25191 25179 132 25186 25193
subst 25182 25183 25174 25189 25194
spec 11963 132 11970
subst 25178 25180 25174 25195 25196
= 15748 20927
refl 12591
law 25199
subst 25198 221 11940 11990 25200
subst 25175 25176 25174 25197 25201
subst 25173 12591 25174 25202 3459
mp 24493 25153 25203
mp 24424 3459 3459
intro 25205
intro 25206
mp 24428 25204 25207
intro 25208
dne 25209
subst 1918 5 24418 25210 10887
refl 24418
law 25212
subst 24423 24418 5 25211 25213
refl 22126
law 25215
subst 24420 5 24418 25214 25216
+ 1 1
+ 1 24421
+ 25219 51
= 25218 25220
* 283 23458
+ 25222 51
* 260 1989
+ 25224 51
= 23181 25225
imp 16994 25226
* 267 1989
+ 25228 51
= 491 25229
imp 17015 25230
all 25231
* 295 1989
+ 25233 51
= 491 25234
imp 17041 25235
all 25236
all 25237
= 16676 2008
imp 17087 2012
all 25240
all 25241
all 25242
imp 25239 25243
spec 2018 260 3459
spec 25244 283 25245
mp 2175 25246 3459
spec 25238 132 25247
spec 25232 117 25248
spec 25227 17 25249
mp 1460 25250 3459
subst 23461 1986 25223 25251 23514
* 260 1986
+ 25253 51
+ 25254 25254
= 25255 1
* 17 1387
+ 25257 25257
+ 51 25258
+ 51 25259
+ 25223 24417
+ 25261 51
+ 25254 24421
+ 25263 51
= 1 25264
= 25264 1
+ 25259 51
* 117 3093
+ 25268 25268
+ 51 25269
+ 25270 51
= 25271 1
+ 25258 51
+ 51 25273
+ 25269 51
+ 51 25275
= 25276 238
= 25275 1
+ 51 25257
+ 25257 25279
+ 25268 238
+ 25268 1
+ 51 25282
= 25281 25283
* 132 15837
+ 25285 8
+ 25285 1
+ 5 25287
= 25286 25288
all 25289
spec 34 25257 3459
spec 25290 51 25291
spec 25284 25257 25292
+ 25257 51
+ 25257 25294
+ 25268 51
+ 25268 25296
= 25297 25282
+ 1 25268
= 25282 25299
spec 15 25257 3459
spec 25300 51 25301
refl 25295
law 25303
subst 25298 25294 25279 25302 25304
+ 25269 1
+ 25268 25282
= 25306 25307
+ 25285 5
+ 25309 1
= 25310 25286
all 25311
spec 23 25257 3459
spec 25312 25257 25313
spec 25308 51 25314
subst 25278 25295 25280 25305 25315
subst 25278 25280 25259 25293 25316
refl 25274
law 25318
subst 25277 25273 25259 25317 25319
+ 25270 1
+ 51 25306
= 25321 25322
spec 16740 25258 16741
spec 25323 51 25324
subst 25272 25274 25260 25320 25325
= 25264 2008
= 25263 1
+ 25279 25257
+ 51 25268
+ 25330 1
= 25331 25283
spec 16740 25257 16741
spec 25332 25257 25333
+ 25279 24417
+ 25330 24421
= 25336 25331
= 24421 1
* 1387 17
* 3093 117
= 25340 1
* 17 3094
* 117 2149
= 25343 391
refl 25342
law 25345
subst 25344 3094 1387 23604 25346
spec 23598 17 23599
subst 25341 25342 25257 25347 25348
= 24421 1996
refl 24417
law 25351
subst 25350 3094 1387 23604 25352
subst 25338 25339 25257 25349 25353
refl 25335
law 25355
subst 25337 24417 25257 25354 25356
= 25263 25219
= 25254 1
= 25254 2008
= 25253 1
= 1 24421
spec 23611 17 23612
subst 25362 24417 25222 25363 25352
subst 25361 24417 25339 25353 25364
subst 25361 25339 25342 25348 25365
subst 25361 25342 25257 25347 25366
refl 25223
law 25368
subst 25360 25222 25257 25367 25369
subst 25359 25294 25279 25302 25370
refl 25261
law 25372
subst 25358 25223 25279 25371 25373
subst 25328 25335 25329 25357 25374
subst 25328 25329 25259 25334 25375
refl 25262
law 25377
subst 25327 25261 25259 25376 25378
subst 25266 25267 25260 25326 25379
subst 25265 25262 25260 25380 25378
+ 25279 25279
+ 25330 25330
= 25383 1
+ 51 25280
+ 25268 25330
+ 51 25386
= 25387 238
refl 25385
law 25389
subst 25388 25280 25259 25293 25390
spec 25332 25279 25333
subst 25384 25385 25260 25391 25392
+ 25279 25223
+ 25330 25254
= 25395 25331
refl 25394
law 25397
subst 25396 25223 25279 25371 25398
+ 1 25254
= 25255 25400
+ 25223 25223
refl 25402
law 25403
subst 25401 25223 25279 25371 25404
subst 25256 25394 25382 25399 25405
subst 25256 25382 25260 25393 25406
subst 25256 25260 25262 25381 25407
subst 25221 25223 1986 25252 25408
subst 24416 24419 22126 25217 25409
* 117 11459
* 132 133
+ 23181 1721
= 25412 25413
spec 24074 117 24075
spec 25414 117 25415
= 24412 1721
* 11940 117
= 25176 1
+ 223 223
= 25180 1
+ 117 223
= 25183 133
spec 56 117 3459
refl 25422
law 25425
subst 25423 223 117 25424 25426
+ 1 25179
= 25180 25428
refl 25420
law 25430
subst 25429 223 117 25424 25431
subst 25421 25422 11459 25427 25432
spec 11963 117 11970
subst 25419 25420 11459 25433 25434
= 12591 22213
subst 25436 221 11940 11990 16380
subst 16375 25418 11459 25435 25437
refl 24409
law 25439
subst 25417 3123 11459 25438 25440
subst 24413 25411 24414 25416 25441
subst 24413 24414 22126 25410 25442
mp 24410 24411 25443
intro 25444
mp 2244 3459 25445
* 117 1643
= 25447 1
spec 2246 1643 3459
* 132 3123
= 25450 1
mp 24426 3459 3459
intro 25452
intro 25453
mp 24428 25204 25454
intro 25455
dne 25456
subst 15636 1 24425 25457 15706
+ 23724 23724
+ 1 23254
= 24560 25460
refl 24425
law 25462
subst 25461 500 23724 23737 25463
subst 24561 24425 25459 25464 25463
* 117 11449
* 132 11459
= 25467 1
+ 500 500
+ 1868 1868
= 25470 1
+ 23724 500
+ 23254 1868
+ 23254 1
= 25473 25474
refl 25472
law 25476
subst 25475 500 23724 23737 25477
+ 1 1868
= 25470 25479
refl 25469
law 25481
subst 25480 500 23724 23737 25482
subst 25471 25472 25459 25478 25483
* 132 118
+ 1868 1721
= 25485 25486
spec 24074 17 24075
spec 25487 17 25488
subst 25468 25469 25459 25484 25489
= 25450 1721
= 3123 1
= 25418 1
= 25420 1
= 25422 118
spec 56 17 3459
refl 11949
law 25497
subst 25495 11945 17 25496 25498
+ 1 223
= 25420 25500
refl 11946
law 25502
subst 25501 11945 17 25496 25503
subst 25494 11949 11449 25499 25504
spec 11963 17 11970
subst 25493 11946 11449 25505 25506
= 3123 1996
refl 1643
law 25509
subst 25508 221 11940 11990 25510
subst 25492 11942 11449 25507 25511
refl 25447
law 25513
subst 25491 1643 11449 25512 25514
subst 25451 25466 25459 25490 25515
subst 25451 25459 24425 25465 25516
subst 25451 24425 1 25458 25517
mp 25448 25449 25518
intro 25519
mp 2248 25446 25520
intro 25521
intro 25522
intro 25523
intro 25524
gen 25525
gen 25526
gen 25527
gen 25528
gen 25529
gen 25530
gen 25531
mp 2261 24408 25532
intro 25533
imp 3033 2059
all 25535
all 25536
all 25537
= 1411 3040
imp 25539 89
all 25540
imp 25541 89
+ 3045 295
= 132 25543
imp 25544 89
all 25545
imp 25546 89
imp 25547 89
imp 25542 25548
imp 25549 89
= 1424 3055
imp 25551 89
all 25552
imp 25553 89
+ 3060 267
= 17 25555
imp 25556 89
all 25557
imp 25558 89
imp 25559 89
imp 25554 25560
imp 25561 89
imp 25562 89
imp 25550 25563
imp 25564 89
imp 25565 89
imp 25538 25566
imp 25567 89
imp 25568 89
imp 253 25569
imp 25570 89
imp 25571 89
imp 237 25572
imp 25573 89
imp 25574 89
all 25575
imp 25576 89
imp 25577 89
all 25578
imp 25579 89
imp 25580 89
all 25581
imp 25582 89
imp 25583 89
all 25584
imp 25585 89
+ 1479 2379
= 255 25587
imp 25588 89
all 25589
imp 25590 89
imp 25591 2059
all 25592
all 25593
all 25594
+ 894 1194
s 25596
* 25597 117
s 25598
= 939 25599
imp 25600 89
all 25601
imp 25602 89
* 1 25599
+ 25604 260
= 132 25605
imp 25606 89
all 25607
imp 25608 89
imp 25609 89
imp 25603 25610
imp 25611 89
* 25597 5
s 25613
= 956 25614
imp 25615 89
all 25616
imp 25617 89
* 1 25614
+ 25619 283
= 17 25620
imp 25621 89
all 25622
imp 25623 89
imp 25624 89
imp 25618 25625
imp 25626 89
imp 25627 89
imp 25612 25628
imp 25629 89
imp 25630 89
imp 25595 25631
imp 25632 89
imp 25633 89
imp 253 25634
imp 25635 89
imp 25636 89
imp 237 25637
imp 25638 89
imp 25639 89
all 25640
imp 25641 89
imp 25642 89
all 25643
imp 25644 89
imp 25645 89
all 25646
imp 25647 89
imp 25648 89
all 25649
imp 25650 89
imp 25651 2159
imp 25586 25652
all 25653
all 25654
all 25655
all 25656
imp 2165 25657
all 25658
imp 17230 17163
imp 25660 89
imp 25661 89
imp 253 25662
imp 25663 89
imp 25664 89
imp 237 25665
imp 25666 89
imp 25667 89
all 25668
imp 25669 89
imp 25670 89
all 25671
imp 25672 89
imp 25673 89
all 25674
imp 25675 89
imp 25676 89
all 25677
imp 25678 89
+ 1150 0
= 255 25680
imp 25681 89
all 25682
imp 25683 89
imp 25684 15885
all 25685
all 25686
all 25687
+ 896 0
s 25689
* 25690 117
s 25691
= 939 25692
imp 25693 89
all 25694
imp 25695 89
* 1 25692
+ 25697 260
= 132 25698
imp 25699 89
all 25700
imp 25701 89
imp 25702 89
imp 25696 25703
imp 25704 89
* 25690 5
s 25706
= 956 25707
imp 25708 89
all 25709
imp 25710 89
* 1 25707
+ 25712 283
= 17 25713
imp 25714 89
all 25715
imp 25716 89
imp 25717 89
imp 25711 25718
imp 25719 89
imp 25720 89
imp 25705 25721
imp 25722 89
imp 25723 89
imp 25688 25724
imp 25725 89
imp 25726 89
imp 253 25727
imp 25728 89
imp 25729 89
imp 237 25730
imp 25731 89
imp 25732 89
all 25733
imp 25734 89
imp 25735 89
all 25736
imp 25737 89
imp 25738 89
all 25739
imp 25740 89
imp 25741 89
all 25742
imp 25743 89
* 15935 17
+ 2154 25745
= 5 25746
imp 25747 22221
imp 25748 89
imp 25744 25749
imp 25679 25750
all 25751
all 25752
all 25753
all 25754
ind 2165
* 1006 117
+ 13538 25757
= 17 25758
imp 259 2059
all 25760
all 25761
all 25762
imp 25763 17202
imp 25764 89
imp 25765 89
imp 253 25766
imp 25767 89
imp 25768 89
imp 237 25769
imp 25770 89
imp 25771 89
all 25772
imp 25773 89
imp 25774 89
all 25775
imp 25776 89
imp 25777 89
all 25778
imp 25779 89
imp 25780 89
all 25781
imp 25782 89
imp 25783 17225
imp 259 2309
all 25785
all 25786
all 25787
imp 25788 1343
imp 25789 89
imp 25790 89
imp 253 25791
imp 25792 89
imp 25793 89
imp 237 25794
imp 25795 89
imp 25796 89
all 25797
imp 25798 89
imp 25799 89
all 25800
imp 25801 89
imp 25802 89
all 25803
imp 25804 89
imp 25805 89
all 25806
imp 25807 89
imp 25808 1366
all 25809
+ 2677 1275
s 25811
+ 25812 1
= 25813 302
imp 25814 89
all 25815
imp 25816 89
+ 307 25811
= 267 25818
imp 25819 89
all 25820
imp 25821 89
imp 25822 89
imp 25817 25823
imp 25824 89
imp 25825 2710
imp 25826 89
imp 292 25827
imp 276 25828
imp 259 25829
all 25830
all 25831
all 25832
imp 25833 1343
imp 25834 89
imp 25835 89
imp 253 25836
imp 25837 89
imp 25838 89
imp 237 25839
imp 25840 89
imp 25841 89
all 25842
imp 25843 89
imp 25844 89
all 25845
imp 25846 89
imp 25847 89
all 25848
imp 25849 89
imp 25850 89
all 25851
imp 25852 89
imp 25853 1366
all 25854
all 25855
spec 1370 295 3459
spec 25856 267 25857
spec 25810 117 25858
spec 25784 17 25859
mp 25679 25860 3459
mp 17131 25861 17359
intro 25862
dne 25863
subst 2880 117 51 25864 10875
* 1006 1
+ 23581 25866
= 17 25867
mp 17131 25861 12962
intro 25869
dne 25870
subst 1891 17 0 25871 12967
* 15935 0
+ 23578 25873
* 1006 0
+ 23581 25875
= 1 25876
= 25876 1
+ 283 0
add0 283
law 25880
+ 283 25873
+ 260 25875
= 25883 2941
= 25875 1
* 15837 0
mul0 15837
law 25887
= 25875 20644
= 8361 17539
spec 66 267 3459
spec 25890 132 25891
refl 25873
law 25893
subst 25889 15935 15837 25892 25894
subst 25885 25886 0 25888 25895
refl 25882
law 25897
subst 25884 25873 0 25896 25898
+ 1 25875
= 25876 25900
refl 25874
law 25902
subst 25901 23578 283 23640 25903
subst 25878 25882 25879 25899 25904
subst 25878 25879 283 25881 25905
subst 25877 25874 283 25906 25903
imp 9105 2059
all 25908
all 25909
all 25910
imp 25911 23113
imp 25912 89
imp 25913 89
imp 253 25914
imp 25915 89
imp 25916 89
imp 237 25917
imp 25918 89
imp 25919 89
all 25920
imp 25921 89
imp 25922 89
all 25923
imp 25924 89
imp 25925 89
all 25926
imp 25927 89
imp 25928 89
all 25929
imp 25930 89
subst 25931 17383 260 17385 3459
mp 17015 18429 25932
mp 15909 25933 3459
mp 18141 25934 18434
intro 25935
dne 25936
subst 1462 283 25874 25907 25937
subst 25868 0 17 25872 25938
subst 25759 51 117 25865 25939
mp 25747 3459 25940
+ 2149 1250
= 5 25942
+ 13538 23578
= 5 25944
+ 17380 24177
+ 17376 23578
= 1 25947
= 25947 1
+ 0 132
spec 3 132 3459
+ 0 24177
+ 0 23578
= 25953 2
refl 25952
law 25955
subst 25954 24177 132 24212 25956
+ 1 23578
= 25947 25958
refl 25946
law 25960
subst 25959 17380 0 17390 25961
subst 25949 25952 25950 25957 25962
subst 25949 25950 132 25951 25963
subst 25948 25946 132 25964 25961
mp 18141 25934 18443
intro 25966
dne 25967
subst 109 132 25946 25965 25968
subst 25945 0 17 25872 25969
subst 25943 51 117 25865 25970
mp 22220 25941 25971
intro 25972
intro 25973
intro 25974
gen 25975
gen 25976
gen 25977
gen 25978
mp 25755 25756 25979
imp 2270 2714
all 25981
all 25982
all 25983
imp 25984 2600
imp 25985 89
imp 25986 89
imp 253 25987
imp 25988 89
imp 25989 89
imp 237 25990
imp 25991 89
imp 25992 89
all 25993
imp 25994 89
imp 25995 89
all 25996
imp 25997 89
imp 25998 89
all 25999
imp 26000 89
imp 26001 89
all 26002
imp 26003 89
= 283 18036
= 132 18039
imp 26006 89
imp 26005 26007
imp 26008 89
imp 26009 89
imp 26004 26010
imp 26011 89
imp 26012 89
all 26013
imp 26014 89
imp 26015 89
all 26016
imp 12207 2309
all 26018
all 26019
all 26020
= 2331 12214
imp 26022 89
all 26023
imp 26024 89
+ 12219 293
= 132 26026
imp 26027 89
all 26028
imp 26029 89
imp 26030 89
imp 26025 26031
imp 26032 89
imp 26033 12243
imp 26034 89
imp 26035 89
imp 26021 26036
imp 26037 89
imp 26038 89
imp 253 26039
imp 26040 89
imp 26041 89
imp 237 26042
imp 26043 89
imp 26044 89
all 26045
imp 26046 89
imp 26047 89
all 26048
imp 26049 89
imp 26050 89
all 26051
imp 26052 89
imp 26053 89
all 26054
imp 26055 89
imp 2374 3192
all 26057
all 26058
all 26059
imp 26060 8009
imp 26061 89
imp 26062 89
imp 253 26063
imp 26064 89
imp 26065 89
imp 237 26066
imp 26067 89
imp 26068 89
all 26069
imp 26070 89
imp 26071 89
all 26072
imp 26073 89
imp 26074 89
all 26075
imp 26076 89
imp 26077 89
all 26078
imp 26079 89
+ 913 4412
= 260 26081
imp 26082 18105
imp 26083 89
imp 26084 89
imp 26080 26085
imp 26086 89
imp 26087 89
all 26088
imp 26089 89
imp 26090 89
all 26091
imp 26092 89
imp 26056 26093
imp 12304 2714
all 26095
all 26096
all 26097
imp 26098 12343
imp 26099 89
imp 26100 89
imp 253 26101
imp 26102 89
imp 26103 89
imp 237 26104
imp 26105 89
imp 26106 89
all 26107
imp 26108 89
imp 26109 89
all 26110
imp 26111 89
imp 26112 89
all 26113
imp 26114 89
imp 26115 89
all 26116
imp 26117 89
imp 2437 13140
all 26119
all 26120
all 26121
imp 26122 2476
imp 26123 89
imp 26124 89
imp 253 26125
imp 26126 89
imp 26127 89
imp 237 26128
imp 26129 89
imp 26130 89
all 26131
imp 26132 89
imp 26133 89
all 26134
imp 26135 89
imp 26136 89
all 26137
imp 26138 89
imp 26139 89
all 26140
imp 26141 89
+ 17458 4636
= 117 26143
* 1 1152
+ 5 26145
= 17 26146
imp 26147 89
imp 26144 26148
imp 26149 89
imp 26150 89
imp 26142 26151
imp 26152 89
imp 26153 89
all 26154
imp 26155 89
imp 26156 89
all 26157
imp 26158 89
imp 26118 26159
all 26160
imp 1000 3192
all 26162
all 26163
all 26164
imp 26165 1125
imp 26166 89
imp 26167 89
imp 253 26168
imp 26169 89
imp 26170 89
imp 237 26171
imp 26172 89
imp 26173 89
all 26174
imp 26175 89
imp 26176 89
all 26177
imp 26178 89
imp 26179 89
all 26180
imp 26181 89
imp 26182 89
all 26183
imp 26184 89
imp 25003 1228
imp 26186 89
imp 26187 89
imp 253 26188
imp 26189 89
imp 26190 89
imp 237 26191
imp 26192 89
imp 26193 89
all 26194
imp 26195 89
imp 26196 89
all 26197
imp 26198 89
imp 26199 89
all 26200
imp 26201 89
imp 26202 89
all 26203
imp 26204 89
+ 1169 4892
= 117 26206
* 1 1150
+ 5 26208
= 17 26209
imp 26210 89
imp 26207 26211
imp 26212 89
imp 26213 89
imp 26205 26214
imp 26215 89
imp 26216 89
all 26217
imp 26218 89
imp 26219 89
all 26220
imp 26221 89
imp 26185 26222
all 26223
all 26224
+ 12271 897
s 26226
+ 26227 1
= 26228 302
imp 26229 89
all 26230
imp 26231 89
+ 307 26226
= 267 26233
imp 26234 89
all 26235
imp 26236 89
imp 26237 89
imp 26232 26238
imp 26239 89
imp 26240 13136
imp 26241 89
imp 292 26242
imp 276 26243
imp 1000 26244
all 26245
all 26246
all 26247
imp 26248 1125
imp 26249 89
imp 26250 89
imp 253 26251
imp 26252 89
imp 26253 89
imp 237 26254
imp 26255 89
imp 26256 89
all 26257
imp 26258 89
imp 26259 89
all 26260
imp 26261 89
imp 26262 89
all 26263
imp 26264 89
imp 26265 89
all 26266
imp 26267 89
+ 3466 1153
s 26269
+ 26270 1
= 26271 302
imp 26272 89
all 26273
imp 26274 89
+ 307 26269
= 267 26276
imp 26277 89
all 26278
imp 26279 89
imp 26280 89
imp 26275 26281
imp 26282 89
imp 26283 3500
imp 26284 89
imp 292 26285
imp 276 26286
imp 1149 26287
all 26288
all 26289
all 26290
imp 26291 1228
imp 26292 89
imp 26293 89
imp 253 26294
imp 26295 89
imp 26296 89
imp 237 26297
imp 26298 89
imp 26299 89
all 26300
imp 26301 89
imp 26302 89
all 26303
imp 26304 89
imp 26305 89
all 26306
imp 26307 89
imp 26308 89
all 26309
imp 26310 89
+ 1497 1250
= 117 26312
* 1 1479
+ 5 26314
= 17 26315
imp 26316 89
imp 26313 26317
imp 26318 89
imp 26319 89
imp 26311 26320
imp 26321 89
imp 26322 89
all 26323
imp 26324 89
imp 26325 89
all 26326
imp 26327 89
imp 26268 26328
all 26329
all 26330
all 26331
spec 1272 293 3459
spec 26332 295 26333
spec 26225 132 26334
spec 26161 117 26335
spec 26094 17 26336
mp 25586 26337 3459
* 24785 117
+ 15935 26339
= 17 26340
+ 24784 22350
= 5 26342
imp 26343 89
imp 26341 26344
imp 26345 89
* 24865 132
+ 1006 26347
= 117 26348
* 295 132
+ 26350 22427
= 17 26351
imp 26352 89
imp 26349 26353
imp 26354 89
+ 2676 2022
= 255 26356
imp 26357 89
all 26358
imp 26359 89
imp 26360 13140
all 26361
all 26362
all 26363
+ 2022 1152
s 26365
* 26366 117
s 26367
= 939 26368
imp 26369 89
all 26370
imp 26371 89
* 1 26368
+ 26373 260
= 132 26374
imp 26375 89
all 26376
imp 26377 89
imp 26378 89
imp 26372 26379
imp 26380 89
* 26366 5
s 26382
= 956 26383
imp 26384 89
all 26385
imp 26386 89
* 1 26383
+ 26388 283
= 17 26389
imp 26390 89
all 26391
imp 26392 89
imp 26393 89
imp 26387 26394
imp 26395 89
imp 26396 89
imp 26381 26397
imp 26398 89
imp 26399 89
imp 26364 26400
imp 26401 89
imp 26402 89
imp 253 26403
imp 26404 89
imp 26405 89
imp 237 26406
imp 26407 89
imp 26408 89
all 26409
imp 26410 89
imp 26411 89
all 26412
imp 26413 89
imp 26414 89
all 26415
imp 26416 89
imp 26417 89
all 26418
imp 26419 89
= 283 26143
= 132 26146
imp 26422 89
imp 26421 26423
imp 26424 89
imp 26425 89
imp 26420 26426
imp 26427 89
imp 26428 89
all 26429
imp 26430 89
imp 26431 89
all 26432
+ 2020 1150
s 26434
= 255 26435
imp 26436 89
all 26437
imp 26438 89
imp 26439 2714
all 26440
all 26441
all 26442
+ 1150 896
s 26444
s 26445
* 26446 117
s 26447
= 1411 26448
imp 26449 89
all 26450
imp 26451 89
* 1 26448
+ 26453 295
= 132 26454
imp 26455 89
all 26456
imp 26457 89
imp 26458 89
imp 26452 26459
imp 26460 89
* 26446 5
s 26462
= 1424 26463
imp 26464 89
all 26465
imp 26466 89
* 1 26463
+ 26468 267
= 17 26469
imp 26470 89
all 26471
imp 26472 89
imp 26473 89
imp 26467 26474
imp 26475 89
imp 26476 89
imp 26461 26477
imp 26478 89
imp 26479 89
imp 26443 26480
imp 26481 89
imp 26482 89
imp 253 26483
imp 26484 89
imp 26485 89
imp 237 26486
imp 26487 89
imp 26488 89
all 26489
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
+ 2271 1479
s 26501
= 255 26502
imp 26503 89
all 26504
imp 26505 89
imp 26506 3192
all 26507
all 26508
all 26509
s 2084
s 26511
* 26512 117
s 26513
= 2331 26514
imp 26515 89
all 26516
imp 26517 89
* 1 26514
+ 26519 293
= 132 26520
imp 26521 89
all 26522
imp 26523 89
imp 26524 89
imp 26518 26525
imp 26526 89
* 26512 5
s 26528
= 956 26529
imp 26530 89
all 26531
imp 26532 89
* 1 26529
+ 26534 283
= 17 26535
imp 26536 89
all 26537
imp 26538 89
imp 26539 89
imp 26533 26540
imp 26541 89
imp 26542 89
imp 26527 26543
imp 26544 89
imp 26545 89
imp 26510 26546
imp 26547 89
imp 26548 89
imp 253 26549
imp 26550 89
imp 26551 89
imp 237 26552
imp 26553 89
imp 26554 89
all 26555
imp 26556 89
imp 26557 89
all 26558
imp 26559 89
imp 26560 89
all 26561
imp 26562 89
imp 26563 89
all 26564
imp 26565 89
+ 3154 2020
= 255 26567
imp 26568 89
all 26569
imp 26570 89
imp 26571 13375
all 26572
all 26573
all 26574
* 26435 117
s 26576
= 939 26577
imp 26578 89
all 26579
imp 26580 89
* 1 26577
+ 26582 260
= 132 26583
imp 26584 89
all 26585
imp 26586 89
imp 26587 89
imp 26581 26588
imp 26589 89
* 26435 5
s 26591
= 956 26592
imp 26593 89
all 26594
imp 26595 89
* 1 26592
+ 26597 283
= 17 26598
imp 26599 89
all 26600
imp 26601 89
imp 26602 89
imp 26596 26603
imp 26604 89
imp 26605 89
imp 26590 26606
imp 26607 89
imp 26608 89
imp 26575 26609
imp 26610 89
imp 26611 89
imp 253 26612
imp 26613 89
imp 26614 89
imp 237 26615
imp 26616 89
imp 26617 89
all 26618
imp 26619 89
imp 26620 89
all 26621
imp 26622 89
imp 26623 89
all 26624
imp 26625 89
imp 26626 89
all 26627
imp 26628 89
= 260 26206
imp 26630 26211
imp 26631 89
imp 26632 89
imp 26629 26633
imp 26634 89
imp 26635 89
all 26636
imp 26637 89
imp 26638 89
all 26639
imp 26640 89
imp 26566 26641
s 26356
= 255 26643
imp 26644 89
all 26645
imp 26646 89
imp 26647 13140
all 26648
all 26649
all 26650
s 26366
* 26652 117
s 26653
= 939 26654
imp 26655 89
all 26656
imp 26657 89
* 1 26654
+ 26659 260
= 132 26660
imp 26661 89
all 26662
imp 26663 89
imp 26664 89
imp 26658 26665
imp 26666 89
* 26652 5
s 26668
= 956 26669
imp 26670 89
all 26671
imp 26672 89
* 1 26669
+ 26674 283
= 17 26675
imp 26676 89
all 26677
imp 26678 89
imp 26679 89
imp 26673 26680
imp 26681 89
imp 26682 89
imp 26667 26683
imp 26684 89
imp 26685 89
imp 26651 26686
imp 26687 89
imp 26688 89
imp 253 26689
imp 26690 89
imp 26691 89
imp 237 26692
imp 26693 89
imp 26694 89
all 26695
imp 26696 89
imp 26697 89
all 26698
imp 26699 89
imp 26700 89
all 26701
imp 26702 89
imp 26703 89
all 26704
imp 26705 89
+ 4322 2271
= 255 26707
imp 26708 89
all 26709
imp 26710 89
imp 26711 3504
all 26712
all 26713
all 26714
* 26502 117
s 26716
= 939 26717
imp 26718 89
all 26719
imp 26720 89
* 1 26717
+ 26722 260
= 132 26723
imp 26724 89
all 26725
imp 26726 89
imp 26727 89
imp 26721 26728
imp 26729 89
* 26502 5
s 26731
= 956 26732
imp 26733 89
all 26734
imp 26735 89
* 1 26732
+ 26737 283
= 17 26738
imp 26739 89
all 26740
imp 26741 89
imp 26742 89
imp 26736 26743
imp 26744 89
imp 26745 89
imp 26730 26746
imp 26747 89
imp 26748 89
imp 26715 26749
imp 26750 89
imp 26751 89
imp 253 26752
imp 26753 89
imp 26754 89
imp 237 26755
imp 26756 89
imp 26757 89
all 26758
imp 26759 89
imp 26760 89
all 26761
imp 26762 89
imp 26763 89
all 26764
imp 26765 89
imp 26766 89
all 26767
imp 26768 89
+ 1497 5148
= 117 26770
imp 26771 26317
imp 26772 89
imp 26773 89
imp 26769 26774
imp 26775 89
imp 26776 89
all 26777
imp 26778 89
imp 26779 89
all 26780
imp 26781 89
imp 26706 26782
all 26783
imp 1000 13375
all 26785
all 26786
all 26787
imp 26788 1125
imp 26789 89
imp 26790 89
imp 253 26791
imp 26792 89
imp 26793 89
imp 237 26794
imp 26795 89
imp 26796 89
all 26797
imp 26798 89
imp 26799 89
all 26800
imp 26801 89
imp 26802 89
all 26803
imp 26804 89
imp 26805 89
all 26806
imp 26807 89
imp 19514 1228
imp 26809 89
imp 26810 89
imp 253 26811
imp 26812 89
imp 26813 89
imp 237 26814
imp 26815 89
imp 26816 89
all 26817
imp 26818 89
imp 26819 89
all 26820
imp 26821 89
imp 26822 89
all 26823
imp 26824 89
imp 26825 89
all 26826
imp 26827 89
+ 15865 5403
= 117 26829
* 1 2022
+ 5 26831
= 17 26832
imp 26833 89
imp 26830 26834
imp 26835 89
imp 26836 89
imp 26828 26837
imp 26838 89
imp 26839 89
all 26840
imp 26841 89
imp 26842 89
all 26843
imp 26844 89
imp 26808 26845
all 26846
all 26847
+ 3466 897
s 26849
+ 26850 1
= 26851 302
imp 26852 89
all 26853
imp 26854 89
+ 307 26849
= 267 26856
imp 26857 89
all 26858
imp 26859 89
imp 26860 89
imp 26855 26861
imp 26862 89
imp 26863 3500
imp 26864 89
imp 292 26865
imp 276 26866
imp 1000 26867
all 26868
all 26869
all 26870
imp 26871 1125
imp 26872 89
imp 26873 89
imp 253 26874
imp 26875 89
imp 26876 89
imp 237 26877
imp 26878 89
imp 26879 89
all 26880
imp 26881 89
imp 26882 89
all 26883
imp 26884 89
imp 26885 89
all 26886
imp 26887 89
imp 26888 89
all 26889
imp 26890 89
+ 3604 1153
s 26892
+ 26893 1
= 26894 302
imp 26895 89
all 26896
imp 26897 89
+ 307 26892
= 267 26899
imp 26900 89
all 26901
imp 26902 89
imp 26903 89
imp 26898 26904
imp 26905 89
imp 26906 3636
imp 26907 89
imp 292 26908
imp 276 26909
imp 1149 26910
all 26911
all 26912
all 26913
imp 26914 1228
imp 26915 89
imp 26916 89
imp 253 26917
imp 26918 89
imp 26919 89
imp 237 26920
imp 26921 89
imp 26922 89
all 26923
imp 26924 89
imp 26925 89
all 26926
imp 26927 89
imp 26928 89
all 26929
imp 26930 89
imp 26931 89
all 26932
imp 26933 89
+ 2039 1250
= 117 26935
* 1 2020
+ 5 26937
= 17 26938
imp 26939 89
imp 26936 26940
imp 26941 89
imp 26942 89
imp 26934 26943
imp 26944 89
imp 26945 89
all 26946
imp 26947 89
imp 26948 89
all 26949
imp 26950 89
imp 26891 26951
all 26952
all 26953
all 26954
spec 1272 896 3459
spec 26955 889 26956
spec 26848 4015 26957
spec 26784 117 26958
spec 26642 17 26959
imp 9105 3192
all 26961
all 26962
all 26963
imp 26964 17334
imp 26965 89
imp 26966 89
imp 253 26967
imp 26968 89
imp 26969 89
imp 237 26970
imp 26971 89
imp 26972 89
all 26973
imp 26974 89
imp 26975 89
all 26976
imp 26977 89
imp 26978 89
all 26979
imp 26980 89
imp 26981 89
all 26982
imp 26983 89
+ 293 938
+ 889 940
= 26986 1
+ 51 7610
+ 889 267
s 26989
= 1 26990
= 26990 1
+ 7610 51
+ 267 889
+ 26994 51
= 26995 1
+ 51 293
+ 260 26997
+ 267 238
+ 51 8243
= 26999 27000
+ 295 8
+ 5 7602
= 27002 27003
all 27004
spec 34 260 3459
spec 27005 51 27006
spec 27001 293 27007
+ 260 2263
+ 267 2664
= 27010 8243
spec 20430 51 20431
refl 27009
law 27013
subst 27011 2263 26997 27012 27014
+ 26994 1
+ 267 3418
= 27016 27017
+ 3989 1
= 27019 27002
all 27020
spec 23 260 3459
spec 27021 293 27022
spec 27018 51 27023
subst 26996 27009 26998 27015 27024
subst 26996 26998 26988 27008 27025
= 1 26995
+ 7610 0
s 27028
+ 26994 0
s 27030
= 27031 198
add0 7610
law 27033
refl 27029
law 27035
subst 27032 27028 7610 27034 27036
addS 7610 0
law 27038
subst 26996 27029 7611 27037 27039
refl 26993
law 27041
subst 27027 26993 7611 27040 27042
= 26990 198
spec 20430 260 20431
refl 4016
law 27046
subst 27044 4015 7610 27045 27047
subst 26992 7611 26993 27043 27048
subst 26992 26993 26988 27026 27049
subst 26991 4016 26988 27050 27047
+ 51 260
+ 293 27052
+ 51 267
+ 889 27054
= 27055 1
+ 51 4015
+ 51 26989
= 27058 238
refl 27057
law 27060
subst 27059 4015 7610 27045 27061
+ 889 238
+ 51 3418
= 27063 27064
+ 896 8
+ 5 11828
= 27066 27067
all 27068
spec 34 293 3459
spec 27069 51 27070
spec 27065 260 27071
subst 27056 27057 26988 27062 27072
= 26986 3418
= 940 1
+ 1 267
= 8243 27076
spec 15 260 3459
spec 27077 51 27078
+ 267 51
= 1 27080
= 27080 1
s 17383
+ 267 0
s 27084
= 27085 198
refl 27083
law 27087
subst 27086 17383 260 17385 27088
addS 260 0
law 27090
subst 27082 27083 938 27089 27091
refl 16622
law 27093
subst 27081 16622 938 27092 27094
subst 27075 16622 27052 27079 27095
refl 26985
law 27097
subst 27074 938 27052 27096 27098
subst 26987 27053 26988 27073 27099
subst 26987 26988 4016 27051 27100
subst 26984 26985 4016 27101 3459
mp 26500 26960 27102
* 896 295
* 27104 283
+ 24785 27105
= 132 27106
+ 23162 22528
= 117 27108
imp 27109 89
imp 27107 27110
imp 27111 89
* 894 293
* 27113 260
+ 24865 27114
= 283 27115
* 293 267
+ 23170 27117
= 132 27118
imp 27119 89
imp 27116 27120
imp 27121 89
* 1152 889
* 27123 267
+ 27104 27124
= 1 27125
subst 13020 283 26143 3459 13029
+ 26208 1153
= 27128 27125
* 27113 17
+ 22732 27130
= 5 27131
imp 27132 22739
imp 26122 3336
imp 27134 89
imp 27135 89
imp 253 27136
imp 27137 89
imp 27138 89
imp 237 27139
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
imp 27150 89
all 27151
imp 27152 89
imp 2675 13375
all 27154
all 27155
all 27156
imp 27157 13276
imp 27158 89
imp 27159 89
imp 253 27160
imp 27161 89
imp 27162 89
imp 237 27163
imp 27164 89
imp 27165 89
all 27166
imp 27167 89
imp 27168 89
all 27169
imp 27170 89
imp 27171 89
all 27172
imp 27173 89
imp 27174 89
all 27175
imp 27176 89
= 1424 26577
imp 27178 89
all 27179
imp 27180 89
+ 26582 267
= 132 27182
imp 27183 89
all 27184
imp 27185 89
imp 27186 89
imp 27181 27187
imp 27188 89
imp 27189 26606
imp 27190 89
imp 27191 89
imp 26575 27192
imp 27193 89
imp 27194 89
imp 253 27195
imp 27196 89
imp 27197 89
imp 237 27198
imp 27199 89
imp 27200 89
all 27201
imp 27202 89
imp 27203 89
all 27204
imp 27205 89
imp 27206 89
all 27207
imp 27208 89
imp 27209 89
all 27210
imp 27211 89
* 27123 117
+ 20901 27213
= 17 27214
+ 22833 23286
= 1 27216
imp 27217 89
imp 27215 27218
imp 27219 89
imp 27212 27220
imp 27177 27221
imp 3153 3504
all 27223
all 27224
all 27225
imp 27226 13511
imp 27227 89
imp 27228 89
imp 253 27229
imp 27230 89
imp 27231 89
imp 237 27232
imp 27233 89
imp 27234 89
all 27235
imp 27236 89
imp 27237 89
all 27238
imp 27239 89
imp 27240 89
all 27241
imp 27242 89
imp 27243 89
all 27244
imp 27245 89
* 1150 896
* 27247 132
+ 20903 27248
= 5 27249
* 894 132
+ 27251 24945
= 1 27252
imp 27253 89
imp 27250 27254
imp 27255 89
imp 26769 27256
imp 27246 27257
all 27258
imp 5601 3572
all 27260
all 27261
all 27262
imp 27263 13641
imp 27264 89
imp 27265 89
imp 253 27266
imp 27267 89
imp 27268 89
imp 237 27269
imp 27270 89
imp 27271 89
all 27272
imp 27273 89
imp 27274 89
all 27275
imp 27276 89
imp 27277 89
all 27278
imp 27279 89
imp 27280 89
all 27281
imp 27282 89
+ 3467 2676
= 255 27284
imp 27285 89
all 27286
imp 27287 89
imp 27288 3572
all 27289
all 27290
all 27291
* 26643 117
s 27293
= 939 27294
imp 27295 89
all 27296
imp 27297 89
* 1 27294
+ 27299 260
= 132 27300
imp 27301 89
all 27302
imp 27303 89
imp 27304 89
imp 27298 27305
imp 27306 89
* 26643 5
s 27308
= 956 27309
imp 27310 89
all 27311
imp 27312 89
* 1 27309
+ 27314 283
= 17 27315
imp 27316 89
all 27317
imp 27318 89
imp 27319 89
imp 27313 27320
imp 27321 89
imp 27322 89
imp 27307 27323
imp 27324 89
imp 27325 89
imp 27292 27326
imp 27327 89
imp 27328 89
imp 253 27329
imp 27330 89
imp 27331 89
imp 237 27332
imp 27333 89
imp 27334 89
all 27335
imp 27336 89
imp 27337 89
all 27338
imp 27339 89
imp 27340 89
all 27341
imp 27342 89
imp 27343 89
all 27344
imp 27345 89
* 1152 260
* 1479 894
* 27348 17
+ 27347 27349
= 5 27350
* 894 260
+ 20869 27352
= 1 27353
imp 27354 89
imp 27351 27355
imp 27356 89
imp 27346 27357
imp 27283 27358
all 27359
all 27360
imp 5869 8680
all 27362
all 27363
all 27364
imp 27365 13781
imp 27366 89
imp 27367 89
imp 253 27368
imp 27369 89
imp 27370 89
imp 237 27371
imp 27372 89
imp 27373 89
all 27374
imp 27375 89
imp 27376 89
all 27377
imp 27378 89
imp 27379 89
all 27380
imp 27381 89
imp 27382 89
all 27383
imp 27384 89
+ 3465 3154
= 255 27386
imp 27387 89
all 27388
imp 27389 89
imp 27390 8680
all 27391
all 27392
all 27393
s 26567
* 27395 117
s 27396
= 939 27397
imp 27398 89
all 27399
imp 27400 89
* 1 27397
+ 27402 260
= 132 27403
imp 27404 89
all 27405
imp 27406 89
imp 27407 89
imp 27401 27408
imp 27409 89
* 27395 5
s 27411
= 956 27412
imp 27413 89
all 27414
imp 27415 89
* 1 27412
+ 27417 283
= 17 27418
imp 27419 89
all 27420
imp 27421 89
imp 27422 89
imp 27416 27423
imp 27424 89
imp 27425 89
imp 27410 27426
imp 27427 89
imp 27428 89
imp 27394 27429
imp 27430 89
imp 27431 89
imp 253 27432
imp 27433 89
imp 27434 89
imp 237 27435
imp 27436 89
imp 27437 89
all 27438
imp 27439 89
imp 27440 89
all 27441
imp 27442 89
imp 27443 89
all 27444
imp 27445 89
imp 27446 89
all 27447
imp 27448 89
* 1150 117
* 2022 1152
* 27451 17
+ 27450 27452
= 5 27453
* 1150 17
* 1152 117
+ 27455 27456
= 1 27457
imp 27458 89
imp 27454 27459
imp 27460 89
imp 27449 27461
imp 27385 27462
all 27463
all 27464
all 27465
spec 27466 117 3459
spec 27361 17 27467
spec 27259 5 27468
spec 27222 1 27469
mp 27153 27470 3459
mp 26420 27471 3459
mp 27132 3459 3459
intro 27473
intro 27474
mp 27133 27472 27475
intro 27476
dne 27477
subst 1918 5 27131 27478 10887
* 27214 1150
+ 27480 4892
= 27481 27125
mp 22738 3459 3459
intro 27483
intro 27484
mp 27133 27472 27485
intro 27486
dne 27487
subst 15636 1 22737 27488 15706
* 1152 27216
+ 27480 27490
+ 4412 27124
= 27491 27492
* 117 1152
* 894 17
+ 27494 27495
subst 10919 267 27496 3459 11340
* 132 1150
+ 27498 27456
* 896 27499
* 27123 1
+ 27500 27501
= 27491 27502
+ 117 17442
refl 260
law 27505
subst 13551 260 27504 3459 27506
= 27491 1
* 894 1152
* 293 27509
* 17 27510
* 889 894
* 17 27512
* 293 894
* 117 27514
* 889 1152
* 117 27516
+ 27515 27517
+ 27513 27518
+ 27511 27519
* 889 27496
* 27113 27504
+ 27521 27522
* 117 1150
+ 132 27524
* 27123 27525
+ 27500 27526
= 1 27527
= 27527 1
+ 27513 27517
+ 27511 27515
+ 27530 27531
* 896 1152
* 117 27533
* 896 1150
* 132 27535
+ 27534 27536
* 1152 1150
* 889 27538
* 117 27539
* 132 27516
+ 27540 27541
+ 27537 27542
= 27543 1
+ 27511 27518
+ 27513 27545
+ 27540 1
+ 27534 27547
+ 27534 1
+ 27540 27549
= 27548 27550
* 894 1150
* 132 27552
+ 27553 8
+ 27553 1
+ 5 27555
= 27554 27556
all 27557
spec 34 27513 3459
spec 27558 27511 27559
spec 27551 27518 27560
+ 27517 27531
+ 27513 27562
+ 27536 27542
+ 27534 27564
= 27565 27549
= 27564 1
+ 27517 27515
+ 27511 27568
+ 27536 27541
+ 27540 27570
= 27571 27547
+ 27536 1
+ 1 27536
= 27573 27574
spec 15 27517 3459
spec 27575 27515 27576
refl 27569
law 27578
subst 27572 27568 27518 27577 27579
+ 27536 27547
+ 27540 27573
= 27581 27582
* 894 1479
* 283 27584
+ 27585 8
+ 27585 1
+ 5 27587
= 27586 27588
all 27589
spec 34 27517 3459
spec 27590 27511 27591
spec 27583 27515 27592
subst 27567 27569 27545 27580 27593
refl 27563
law 27595
subst 27566 27562 27545 27594 27596
+ 27537 1
+ 27534 27573
= 27598 27599
+ 27553 5
+ 27601 1
= 27602 27554
all 27603
spec 23 27513 3459
spec 27604 27517 27605
spec 27600 27531 27606
subst 27544 27563 27546 27597 27607
subst 27544 27546 27520 27561 27608
+ 27530 27522
+ 27537 27526
= 27611 27598
= 27526 1
+ 17442 117
* 27514 27614
+ 27524 132
* 27516 27616
= 27617 1
* 27514 17442
* 27514 117
+ 27619 27620
* 27516 27524
* 27516 132
+ 27622 27623
= 27624 1
+ 27511 27620
+ 27540 27623
= 27627 27547
= 27623 1
* 293 16277
* 132 1152
* 889 27631
= 27632 1
* 23249 894
spec 23919 894 23920
* 22627 894
* 23286 1152
= 27637 26145
refl 27636
law 27639
subst 27638 22627 23249 23291 27640
= 1 27637
spec 23931 894 23932
subst 27642 27636 27630 27643 27640
subst 27633 27636 27634 27641 27644
subst 27633 27634 27515 27635 27645
* 894 117
* 293 27647
* 1152 132
* 889 27649
= 27650 4038
= 4892 26145
spec 66 894 3459
spec 27652 117 27653
refl 27648
law 27655
subst 27651 27647 16277 27654 27656
* 27516 1
* 889 4892
= 27658 27659
spec 23692 894 23693
spec 27660 117 27661
subst 27629 27648 27630 27657 27662
subst 27629 27630 27515 27646 27663
refl 27626
law 27665
subst 27628 27620 27515 27664 27666
+ 1 27623
= 27624 27668
= 27622 1
* 17 27509
* 293 27671
* 117 27538
* 889 27673
= 27674 1
* 294 27509
spec 23676 27509 23677
* 16133 27509
* 22732 27538
* 1 27538
= 27679 27680
refl 27678
law 27682
subst 27681 16133 294 23379 27683
= 1 27679
spec 23688 27509 23694
subst 27685 27678 27672 27686 27683
subst 27675 27678 27676 27684 27687
subst 27675 27676 27511 27677 27688
* 894 17442
* 293 27690
* 1152 27524
* 889 27692
= 27693 4038
= 27692 1
* 895 1152
* 27494 1
* 117 4892
= 27697 27698
spec 23311 894 23312
spec 27699 1152 27700
* 27495 1152
* 27456 1150
= 27703 26208
spec 27652 17 27653
refl 27702
law 27706
subst 27704 27495 895 27705 27707
= 1 27703
* 27456 1
* 1152 391
= 27710 27711
* 1481 1
* 1150 59
= 27713 27714
all 27715
spec 86 894 3459
spec 27716 17 27717
spec 27712 1152 27718
subst 27709 27702 27690 27719 27707
subst 27695 27702 27696 27708 27720
subst 27695 27696 27671 27701 27721
refl 27691
law 27723
subst 27694 27690 27671 27722 27724
spec 27660 17442 27661
subst 27670 27691 27672 27725 27726
subst 27670 27672 27511 27689 27727
refl 27621
law 27729
subst 27669 27619 27511 27728 27730
subst 27625 27626 27531 27667 27731
+ 27524 1
* 27516 27733
+ 27622 27658
= 27734 27735
* 27535 8
* 27535 5
* 27535 1
+ 27738 27739
= 27737 27740
all 27741
spec 74 27514 3459
spec 27742 17442 27743
spec 27736 117 27744
subst 27618 27621 27531 27732 27745
* 27514 27504
* 27516 27525
= 27748 27658
spec 20487 17442 20488
refl 27747
law 27751
subst 27749 27504 27614 27750 27752
* 1 27525
= 27526 27754
spec 27652 293 27653
refl 27522
law 27757
subst 27755 27113 27514 27756 27758
subst 27613 27747 27615 27753 27759
subst 27613 27615 27531 27746 27760
refl 27610
law 27762
subst 27612 27522 27531 27761 27763
+ 1 27526
= 27527 27765
= 27500 1
+ 895 27494
* 889 27768
+ 27494 27498
* 896 27770
= 27771 1
* 889 895
* 889 27494
+ 27773 27774
* 896 27494
* 896 27498
+ 27776 27777
= 27778 1
+ 27513 27774
+ 27534 27777
= 27781 27549
= 27777 1
* 16132 1152
* 20906 1
* 132 4412
= 27785 27786
spec 23232 889 23233
spec 27787 1152 27788
* 22732 1152
* 20901 1150
= 27791 26208
= 4412 18038
spec 66 889 3459
spec 27793 117 27794
refl 27790
law 27796
subst 27792 22732 16132 27795 27797
= 1 27791
* 20901 1
* 896 1721
= 27800 27801
* 10987 1
* 894 59
= 27803 27804
all 27805
spec 86 889 3459
spec 27806 117 27807
spec 27802 1152 27808
subst 27799 27790 27774 27809 27797
subst 27783 27790 27784 27798 27810
subst 27783 27784 27517 27789 27811
refl 27780
law 27813
subst 27782 27774 27517 27812 27814
+ 1 27777
= 27778 27816
= 27776 1
* 16136 894
* 16195 1
* 117 4412
= 27820 27821
spec 23311 889 23312
spec 27822 894 27823
* 16196 894
* 22833 1152
= 27826 26145
spec 27793 17 27794
refl 27825
law 27829
subst 27827 16196 16136 27828 27830
= 1 27826
* 22833 1
* 896 391
= 27833 27834
spec 27806 17 27807
spec 27835 894 27836
subst 27832 27825 27773 27837 27830
subst 27818 27825 27819 27831 27838
subst 27818 27819 27513 27824 27839
refl 27775
law 27841
subst 27817 27773 27513 27840 27842
subst 27779 27780 27530 27815 27843
+ 27494 1
* 896 27845
+ 27776 4412
= 27846 27847
* 894 8
+ 10987 4636
= 27849 27850
all 27851
spec 74 889 3459
spec 27852 895 27853
spec 27848 27494 27854
subst 27772 27775 27530 27844 27855
= 27500 4412
= 27499 1
+ 27494 895
+ 27498 1
+ 1 27498
= 27860 27861
spec 15 27494 3459
spec 27862 895 27863
= 27499 27860
refl 27496
law 27866
subst 27865 27495 895 27705 27867
subst 27858 27859 27768 27864 27868
refl 27521
law 27870
subst 27857 27496 27768 27869 27871
subst 27767 27769 27530 27856 27872
refl 27523
law 27874
subst 27766 27521 27530 27873 27875
subst 27529 27610 27532 27764 27876
subst 27529 27532 27520 27609 27877
subst 27528 27523 27520 27878 27875
+ 27511 27517
+ 27513 27515
+ 27880 27881
+ 27540 27536
+ 27534 27541
+ 27883 27884
= 27885 1
+ 27517 27881
+ 27511 27887
+ 27536 27884
+ 27540 27889
= 27890 27547
= 27889 1
+ 27513 27568
+ 27534 27570
= 27894 27549
refl 27893
law 27896
subst 27895 27568 27518 27577 27897
+ 27536 27549
= 27899 27599
spec 27590 27513 27591
spec 27900 27515 27901
subst 27892 27893 27519 27898 27902
refl 27888
law 27904
subst 27891 27887 27519 27903 27905
+ 27883 1
= 27907 27582
* 1150 1479
* 896 27909
* 132 27910
+ 27911 5
+ 27912 1
+ 27911 8
= 27913 27914
all 27915
spec 23 27511 3459
spec 27916 27517 27917
spec 27908 27881 27918
subst 27886 27888 27520 27906 27919
* 894 22737
+ 27880 27921
+ 27883 27490
= 27923 27907
= 27490 1
+ 16136 23249
* 894 27926
+ 16195 23251
* 1152 27928
= 27929 1
* 894 16136
* 894 23249
+ 27931 27932
* 1152 16195
* 1152 23251
+ 27934 27935
= 27936 1
+ 27513 27932
+ 27534 27935
= 27939 27549
= 27935 1
* 117 27113
* 132 27123
= 27943 1721
refl 27942
law 27945
subst 27944 27113 27514 27756 27946
* 16277 293
* 27631 1
* 132 4892
= 27949 27950
spec 23232 894 23233
spec 27951 293 27952
* 27647 293
* 27649 889
= 27955 17709
refl 27954
law 27957
subst 27956 27647 16277 27654 27958
= 1 27955
* 27649 1
* 1152 1721
= 27961 27962
spec 27716 117 27717
spec 27963 293 27964
subst 27960 27954 27932 27965 27958
subst 27941 27954 27948 27959 27966
subst 27941 27948 27942 27953 27967
subst 27941 27942 27515 27947 27968
refl 27938
law 27970
subst 27940 27932 27515 27969 27971
+ 1 27935
= 27936 27973
= 27934 1
* 894 889
* 17 27976
* 1152 896
* 117 27978
= 27979 391
spec 27652 889 27653
refl 27977
law 27982
subst 27980 27976 27512 27981 27983
* 895 889
spec 27699 889 27700
* 27495 889
* 27456 896
= 27988 18038
refl 27987
law 27990
subst 27989 27495 895 27705 27991
= 1 27988
spec 27712 889 27718
subst 27993 27987 27931 27994 27991
subst 27975 27987 27985 27992 27995
subst 27975 27985 27977 27986 27996
subst 27975 27977 27513 27984 27997
refl 27933
law 27999
subst 27974 27931 27513 27998 28000
subst 27937 27938 27881 27972 28001
+ 16195 1
* 1152 28003
+ 27934 4892
= 28004 28005
* 1150 8
+ 1481 5148
= 28007 28008
all 28009
spec 74 894 3459
spec 28010 16136 28011
spec 28006 23249 28012
subst 27930 27933 27881 28002 28013
= 27490 4892
= 27216 1
+ 16136 22627
+ 16195 23286
= 28018 28003
refl 28017
law 28020
subst 28019 22627 23249 23291 28021
+ 1 23286
= 27216 28023
refl 22737
law 28025
subst 28024 16196 16136 27828 28026
subst 28016 28017 27926 28022 28027
refl 27921
law 28029
subst 28015 22737 27926 28028 28030
subst 27925 27927 27881 28014 28031
refl 27922
law 28033
subst 27924 27921 27881 28032 28034
+ 1 27490
= 27491 28036
* 27131 1152
= 27480 1
* 17 27514
+ 28040 16132
* 28041 1152
+ 27517 20906
* 28043 1150
= 28044 1
* 28040 1152
+ 28046 27784
* 27517 1150
* 20906 1150
+ 28048 28049
= 28050 1
+ 27511 27784
+ 27540 28049
= 28053 27547
refl 28052
law 28055
subst 28054 27784 27517 27789 28056
+ 1 28049
= 28050 28058
= 28048 1
* 27514 1152
* 17 28061
* 27516 1150
* 117 28063
= 28064 391
spec 27660 1152 27661
refl 28062
law 28067
subst 28065 28061 27510 28066 28068
* 27517 1
* 117 27658
= 28070 28071
spec 23311 27514 23312
spec 28072 1152 28073
subst 28060 28062 27511 28069 28074
refl 28047
law 28076
subst 28059 28046 27511 28075 28077
subst 28051 28052 27880 28057 28078
* 28043 1
+ 28070 27785
= 28080 28081
+ 27536 5
* 28083 1
* 27536 1
+ 28085 59
= 28084 28086
all 28087
spec 80 28040 3459
spec 28088 16132 28089
spec 28082 1152 28090
subst 28045 28047 27880 28079 28091
= 27480 26208
= 27214 1
+ 16132 28040
+ 20906 1
+ 1 20906
= 28096 28097
spec 15 16132 3459
spec 28098 28040 28099
+ 16132 27130
+ 20906 27213
= 28102 28096
= 27213 1
* 27514 17
* 27516 117
= 28106 1
* 293 895
= 27774 1
* 294 894
spec 23676 894 23677
* 16133 894
= 27790 26145
refl 28112
law 28114
subst 28113 16133 294 23379 28115
= 1 27790
spec 23688 894 23694
subst 28117 28112 28108 28118 28115
subst 28109 28112 28110 28116 28119
subst 28109 28110 28040 28111 28120
* 293 27495
* 889 27456
= 28123 4038
refl 28122
law 28125
subst 28124 27495 895 27705 28126
spec 27660 17 27661
subst 28107 28122 28108 28127 28128
subst 28107 28108 28040 28121 28129
= 27213 1996
refl 27130
law 28132
subst 28131 27113 27514 27756 28133
subst 28104 28105 28040 28130 28134
refl 28101
law 28136
subst 28103 27130 28040 28135 28137
+ 1 27213
= 27214 28139
refl 27131
law 28141
subst 28140 22732 16132 27795 28142
subst 28094 28101 28095 28138 28143
subst 28094 28095 28041 28100 28144
refl 28038
law 28146
subst 28093 27131 28041 28145 28147
subst 28039 28042 27880 28092 28148
+ 28038 27921
refl 28150
law 28151
subst 28037 28038 27880 28149 28152
subst 27508 27922 27882 28035 28153
subst 27508 27882 27520 27920 28154
subst 27508 27520 27523 27879 28155
subst 27503 27504 260 27507 28156
subst 27493 27496 267 27497 28157
subst 27482 22737 1 27489 28158
subst 27129 27131 5 27479 28159
subst 27126 26143 283 27127 28160
mp 27116 3459 28161
* 896 267
* 889 295
+ 28163 28164
= 1 28165
subst 3376 132 26146 3459 9252
+ 1 1169
= 28168 28165
+ 27214 26208
= 28170 28165
* 27216 1150
+ 27214 28172
+ 28163 4038
= 28173 28174
* 889 27499
+ 4412 28176
= 28173 28177
= 28173 1
* 17 27516
* 293 1152
* 117 28181
+ 28182 16132
+ 28180 28183
+ 28040 28184
* 889 27504
* 293 27496
+ 28186 28187
* 896 27525
+ 28189 28176
= 1 28190
= 28190 1
+ 28180 16132
+ 28040 28182
+ 28193 28194
* 117 27535
+ 28196 20906
* 889 1150
* 132 28198
+ 27517 28199
+ 28197 28200
= 28201 1
+ 28040 28183
+ 28180 28203
+ 27517 1
+ 28196 28205
+ 28196 1
+ 27517 28207
= 28206 28208
* 132 27584
+ 28210 8
+ 28210 1
+ 5 28212
= 28211 28213
all 28214
spec 34 28180 3459
spec 28215 28040 28216
spec 28209 28183 28217
+ 16132 28194
+ 28180 28219
+ 20906 28200
+ 28196 28221
= 28222 28207
= 28221 1
+ 16132 28182
+ 28040 28225
+ 20906 28199
+ 27517 28227
= 28228 28205
spec 28098 28182 28099
refl 28226
law 28231
subst 28229 28225 28183 28230 28232
+ 20906 28205
+ 27517 28096
= 28234 28235
+ 21405 8
+ 21405 1
+ 5 28238
= 28237 28239
all 28240
spec 34 16132 3459
spec 28241 28040 28242
spec 28236 28182 28243
subst 28224 28226 28203 28233 28244
refl 28220
law 28246
subst 28223 28219 28203 28245 28247
+ 28197 1
+ 28196 28096
= 28249 28250
+ 28210 5
+ 28252 1
= 28253 28211
all 28254
spec 23 28180 3459
spec 28255 16132 28256
spec 28251 28194 28257
subst 28202 28220 28204 28248 28258
subst 28202 28204 28185 28218 28259
+ 28193 28187
+ 28197 28176
= 28262 28249
= 28176 1
* 293 27768
* 889 27770
= 28266 1
* 293 27494
+ 28108 28268
* 889 27498
+ 27774 28270
= 28271 1
+ 28040 28268
+ 27517 28270
= 28274 28205
= 28270 1
* 23249 1152
spec 23919 1152 23920
* 22627 1152
* 23286 1150
= 28280 26208
refl 28279
law 28282
subst 28281 22627 23249 23291 28283
= 1 28280
spec 23931 1152 23932
subst 28285 28279 28268 28286 28283
subst 28276 28279 28277 28284 28287
subst 28276 28277 28182 28278 28288
refl 28273
law 28290
subst 28275 28268 28182 28289 28291
+ 1 28270
= 28271 28293
refl 28269
law 28295
subst 28294 28108 28040 28121 28296
subst 28272 28273 28194 28292 28297
* 889 27845
+ 27774 4038
= 28299 28300
spec 23975 895 23976
spec 28301 27494 28302
subst 28267 28269 28194 28298 28303
= 28176 4038
refl 28187
law 28306
subst 28305 27496 27768 27869 28307
subst 28264 28265 28194 28304 28308
refl 28261
law 28310
subst 28263 28187 28194 28309 28311
+ 1 28176
= 28190 28313
= 28189 1
* 889 27614
* 896 27616
= 28317 1
* 889 17442
+ 28319 22732
* 896 27524
+ 28321 20901
= 28322 1
+ 28180 22732
+ 28196 20901
= 28325 28207
refl 28324
law 28327
subst 28326 22732 16132 27795 28328
+ 1 20901
= 28322 28330
= 28321 1
* 16136 1152
spec 27822 1152 27823
* 16196 1152
* 22833 1150
= 28336 26208
refl 28335
law 28338
subst 28337 16196 16136 27828 28339
= 1 28336
spec 27835 1152 27836
subst 28341 28335 28319 28342 28339
subst 28332 28335 28333 28340 28343
subst 28332 28333 28180 28334 28344
refl 28320
law 28346
subst 28331 28319 28180 28345 28347
subst 28323 28324 28193 28329 28348
* 896 27733
+ 28321 4412
= 28350 28351
spec 27852 17442 27853
spec 28352 117 28353
subst 28318 28320 28193 28349 28354
= 28189 4412
refl 28186
law 28357
subst 28356 27504 27614 27750 28358
subst 28315 28316 28193 28355 28359
refl 28188
law 28361
subst 28314 28186 28193 28360 28362
subst 28192 28261 28195 28312 28363
subst 28192 28195 28185 28260 28364
subst 28191 28188 28185 28365 28362
+ 28180 28182
+ 28041 28367
+ 28196 28199
+ 28043 28369
= 28370 1
+ 16132 28367
+ 28040 28372
+ 20906 28369
+ 27517 28374
= 28375 28205
= 28374 1
+ 28180 28225
+ 28196 28227
= 28379 28207
refl 28378
law 28381
subst 28380 28225 28183 28230 28382
+ 20906 28207
= 28384 28250
spec 28241 28180 28242
spec 28385 28182 28386
subst 28377 28378 28184 28383 28387
refl 28373
law 28389
subst 28376 28372 28184 28388 28390
+ 28043 1
= 28392 28235
+ 28083 1
+ 27536 8
= 28394 28395
all 28396
spec 23 28040 3459
spec 28397 16132 28398
spec 28393 28367 28399
subst 28371 28373 28185 28391 28400
* 22737 1152
+ 28041 28402
+ 28043 28172
= 28404 28392
= 28172 1
* 27926 1152
* 27928 1150
= 28408 1
+ 28333 28277
* 16195 1150
* 23251 1150
+ 28411 28412
= 28413 1
+ 28180 28277
+ 28196 28412
= 28416 28207
refl 28415
law 28418
subst 28417 28277 28182 28278 28419
+ 1 28412
= 28413 28421
refl 28410
law 28423
subst 28422 28333 28180 28334 28424
subst 28414 28415 28367 28420 28425
* 27928 1
+ 27820 23917
= 28427 28428
* 132 894
+ 28430 5
* 28431 1
* 28430 1
+ 28433 59
= 28432 28434
all 28435
spec 80 16136 3459
spec 28436 23249 28437
spec 28429 1152 28438
subst 28409 28410 28367 28426 28439
= 28172 26208
refl 28402
law 28442
subst 28441 22737 27926 28028 28443
subst 28406 28407 28367 28440 28444
refl 28403
law 28446
subst 28405 28402 28367 28445 28447
+ 1 28172
= 28173 28449
+ 27131 28402
refl 28451
law 28452
subst 28450 27131 28041 28145 28453
subst 28179 28403 28368 28448 28454
subst 28179 28368 28185 28401 28455
subst 28179 28185 28188 28366 28456
subst 28178 27504 260 27507 28457
subst 28175 27496 267 27497 28458
subst 28171 22737 1 27489 28459
subst 28169 27131 5 27479 28460
subst 28166 26146 132 28167 28461
mp 27119 28162 28462
intro 28463
intro 28464
mp 26422 3459 3459
intro 28466
intro 28467
mp 26424 3459 28468
intro 28469
dne 28470
mp 26422 28465 28471
intro 28472
mp 26421 3459 3459
intro 28474
intro 28475
mp 26424 3459 28476
intro 28477
dne 28478
mp 26421 28473 28479
intro 28480
mp 26425 3459 3459
intro 28482
intro 28483
mp 26427 3459 28484
intro 28485
dne 28486
mp 26425 28481 28487
intro 28488
mp 26420 3459 3459
intro 28490
intro 28491
mp 26427 3459 28492
intro 28493
dne 28494
mp 26420 28489 28495
intro 28496
mp 26428 28497 3459
mp 27122 3459 28498
intro 28499
gen 28500
mp 26430 3459 28501
intro 28502
dne 28503
mp 27112 3459 28504
intro 28505
gen 28506
mp 26433 27103 28507
intro 28508
dne 28509
intro 28510
mp 26006 3459 3459
intro 28512
intro 28513
mp 26008 3459 28514
intro 28515
dne 28516
mp 26006 28511 28517
intro 28518
mp 26005 3459 3459
intro 28520
intro 28521
mp 26008 3459 28522
intro 28523
dne 28524
mp 26005 28519 28525
intro 28526
mp 26009 3459 3459
intro 28528
intro 28529
mp 26011 3459 28530
intro 28531
dne 28532
mp 26009 28527 28533
intro 28534
mp 26004 3459 3459
intro 28536
intro 28537
mp 26011 3459 28538
intro 28539
dne 28540
mp 26004 28535 28541
intro 28542
mp 26012 28543 3459
mp 26355 3459 28544
intro 28545
gen 28546
mp 26014 3459 28547
intro 28548
dne 28549
mp 26346 3459 28550
intro 28551
gen 28552
mp 26017 26338 28553
intro 28554
dne 28555
intro 28556
intro 28557
gen 28558
gen 28559
gen 28560
gen 28561
intro 28562
gen 28563
mp 25659 25980 28564
intro 28565
gen 28566
gen 28567
gen 28568
gen 28569
gen 28570
mp 2172 25534 28571
intro 28572
imp 1145 2012
all 28574
all 28575
imp 2015 28576
all 28577
imp 1363 1992
all 28579
all 28580
ind 2015
* 117 491
+ 28583 51
= 1989 28584
imp 259 933
all 28586
all 28587
all 28588
= 1424 224
imp 28590 89
all 28591
imp 28592 89
+ 229 267
= 132 28594
imp 28595 89
all 28596
imp 28597 89
imp 28598 89
imp 28593 28599
imp 28600 89
imp 28601 1340
imp 28602 89
imp 28603 89
imp 28589 28604
imp 28605 89
imp 28606 89
imp 253 28607
imp 28608 89
imp 28609 89
imp 237 28610
imp 28611 89
imp 28612 89
all 28613
imp 28614 89
imp 28615 89
all 28616
imp 28617 89
imp 28618 89
all 28619
imp 28620 89
imp 28621 89
all 28622
imp 28623 89
= 17 51
imp 28625 197
imp 28626 89
imp 28624 28627
imp 259 17478
all 28629
all 28630
all 28631
imp 28632 1343
imp 28633 89
imp 28634 89
imp 253 28635
imp 28636 89
imp 28637 89
imp 237 28638
imp 28639 89
imp 28640 89
all 28641
imp 28642 89
imp 28643 89
all 28644
imp 28645 89
imp 28646 89
all 28647
imp 28648 89
imp 28649 89
all 28650
imp 28651 89
imp 28652 1366
all 28653
+ 1151 1275
s 28655
+ 28656 1
= 28657 302
imp 28658 89
all 28659
imp 28660 89
+ 307 28655
= 267 28662
imp 28663 89
all 28664
imp 28665 89
imp 28666 89
imp 28661 28667
imp 28668 89
imp 28669 1185
imp 28670 89
imp 292 28671
imp 276 28672
imp 259 28673
all 28674
all 28675
all 28676
imp 28677 1343
imp 28678 89
imp 28679 89
imp 253 28680
imp 28681 89
imp 28682 89
imp 237 28683
imp 28684 89
imp 28685 89
all 28686
imp 28687 89
imp 28688 89
all 28689
imp 28690 89
imp 28691 89
all 28692
imp 28693 89
imp 28694 89
all 28695
imp 28696 89
imp 28697 1366
all 28698
all 28699
spec 1370 117 3459
spec 28700 17 28701
spec 28654 5 28702
spec 28628 1 28703
mp 1363 28704 3459
mp 1364 3459 3459
intro 28706
intro 28707
mp 1365 28705 28708
intro 28709
dne 28710
subst 1918 5 51 28711 10887
= 12994 2011
mp 196 3459 3459
intro 28714
intro 28715
mp 1365 28705 28716
intro 28717
dne 28718
subst 15636 1 0 28719 15706
= 12994 1
* 0 0
* 17 28722
+ 28723 51
* 117 28722
+ 28725 51
= 1 28726
= 28726 1
+ 0 51
spec 3 51 3459
= 28726 2008
= 28725 1
mul0 17
law 28733
= 28725 391
mul0 0
law 28736
refl 28723
law 28738
subst 28735 28722 0 28737 28739
subst 28732 19270 0 28734 28740
refl 28724
law 28742
subst 28731 28723 0 28741 28743
subst 28728 28729 51 28730 28744
subst 28727 28724 51 28745 28743
subst 28721 51 28724 28746 12999
subst 28713 0 1 28720 28747
subst 28585 51 5 28712 28748
intro 28749
gen 28750
gen 28751
mp 28581 28582 28752
* 132 491
+ 28754 51
= 23458 28755
= 1986 25223
= 1989 25254
subst 2880 117 1251 3459 10875
* 17793 17793
= 28760 25225
* 283 1989
+ 28762 51
= 491 28763
= 16676 16622
= 23458 25225
+ 17792 13538
* 28767 28767
+ 17 16442
* 28769 28769
* 260 28770
+ 28771 51
= 28768 28772
imp 28766 28773
imp 28765 28774
= 16686 27080
* 17537 17537
* 17540 17540
* 267 28778
+ 28779 51
= 28777 28780
imp 25230 28781
imp 28776 28782
all 28783
* 293 293
= 28785 1987
+ 316 70
* 28787 28787
* 17603 17603
* 17 28789
+ 28790 51
= 28788 28791
imp 1992 28792
imp 28786 28793
all 28794
all 28795
spec 2006 260 3459
spec 28796 283 28797
spec 28784 5 28798
spec 28775 1 28799
mp 2175 28800 3459
imp 17785 28766
spec 25232 5 3459
spec 28802 1 28803
mp 1248 28804 3459
mp 28764 28801 28805
subst 28761 1254 17 17734 28806
subst 28758 1251 117 28759 28807
intro 28808
mp 1255 28809 17893
intro 28810
mp 1252 28811 17901
intro 28812
mp 1258 28813 17909
intro 28814
mp 1248 28815 17917
intro 28816
mp 1261 28817 3459
mp 28757 3459 28818
intro 28819
gen 28820
mp 1263 3459 28821
intro 28822
dne 28823
mp 28756 3459 28824
intro 28825
gen 28826
mp 1266 17733 28827
intro 28828
dne 28829
intro 28830
gen 28831
gen 28832
intro 28833
gen 28834
mp 28578 28753 28835
intro 28836
gen 28837
gen 28838
mp 2019 28573 28839
intro 28840
+ 23353 153
* 28842 28842
= 28843 1
* 1986 491
* 500 5
* 28846 1
* 221 28847
+ 28845 28848
* 23458 1989
+ 28849 28850
* 23181 23458
* 1868 17
* 28853 5
* 221 28854
+ 28852 28855
+ 28856 28845
= 28857 1
* 17 491
+ 28859 28848
* 17 1986
* 28861 1989
+ 28860 28862
+ 28863 51
* 117 23458
+ 28865 28855
* 117 23181
* 28867 491
+ 28866 28868
+ 28869 51
= 28870 1
* 1 28861
* 1 28872
* 5 23724
* 1 28874
* 5 2501
+ 28875 28876
+ 28875 28877
+ 28873 28878
+ 51 28879
* 21440 21440
* 117 28881
+ 28882 51
= 1 28883
= 28883 1
+ 28879 51
* 5 28867
* 5 28887
* 17 23254
* 5 28889
* 17 23724
+ 28890 28891
+ 28890 28892
+ 28888 28893
+ 28894 51
= 28895 1
+ 51 28878
+ 28873 28897
+ 28888 238
+ 28888 1
+ 51 28900
= 28899 28901
* 132 24632
* 17 28903
* 17 28904
+ 28905 8
+ 28905 1
+ 5 28907
= 28906 28908
all 28909
spec 34 28873 3459
spec 28910 51 28911
spec 28902 28878 28912
+ 28878 51
+ 28873 28914
+ 28893 51
+ 28888 28916
= 28917 28900
= 28916 1
+ 51 28877
+ 28875 28920
+ 28890 238
+ 28890 1
+ 51 28923
= 28922 28924
* 117 23256
* 17 28926
+ 28927 8
+ 28927 1
+ 5 28929
= 28928 28930
all 28931
spec 34 28875 3459
spec 28932 51 28933
spec 28925 28877 28934
+ 28877 51
+ 28875 28936
+ 28892 51
+ 28890 28938
= 28939 28923
= 28938 1
+ 51 28876
+ 28875 28942
spec 28925 28876 28934
+ 28876 51
+ 28875 28945
+ 28891 51
+ 28890 28947
= 28948 28923
+ 28891 1
+ 1 28891
= 28950 28951
spec 15 28876 3459
spec 28952 51 28953
refl 28946
law 28955
subst 28949 28945 28942 28954 28956
+ 28892 1
+ 28890 28950
= 28958 28959
+ 28927 5
+ 28961 1
= 28962 28928
all 28963
spec 23 28875 3459
spec 28964 28876 28965
spec 28960 51 28966
subst 28941 28946 28943 28957 28967
subst 28941 28943 28920 28944 28968
refl 28937
law 28970
subst 28940 28936 28920 28969 28971
+ 28893 1
+ 28890 28958
= 28973 28974
spec 28964 28877 28965
spec 28975 51 28976
subst 28919 28937 28921 28972 28977
subst 28919 28921 28897 28935 28978
refl 28915
law 28980
subst 28918 28914 28897 28979 28981
+ 28894 1
+ 28888 28973
= 28983 28984
+ 28905 5
+ 28986 1
= 28987 28906
all 28988
spec 23 28873 3459
spec 28989 28878 28990
spec 28985 51 28991
subst 28896 28915 28898 28982 28992
subst 28896 28898 28880 28913 28993
= 28883 2008
= 28882 1
* 1 1986
* 1 28997
* 1 1993
+ 28999 491
+ 28999 29000
+ 28998 29001
* 17 29002
* 5 23181
* 5 29004
* 5 23353
+ 29006 23458
+ 29006 29007
+ 29005 29008
* 117 29009
= 29010 1
* 17 28998
* 17 29001
+ 29012 29013
* 117 29005
* 117 29008
+ 29015 29016
= 29017 1
+ 28873 29013
+ 28888 29016
= 29020 28900
= 29016 1
* 17 28999
* 17 29000
+ 29023 29024
* 117 29006
* 117 29007
+ 29026 29027
= 29028 1
+ 28875 29024
+ 28890 29027
= 29031 28923
= 29027 1
+ 29023 28859
+ 29026 28865
= 29035 1
+ 28875 28859
+ 28890 28865
= 29038 28923
= 28865 1
* 5 69
* 17 500
= 29042 70
= 391 1996
spec 66 17 3459
spec 29044 5 29045
refl 29041
law 29047
subst 29043 69 2501 29046 29048
* 2501 5
* 23724 1
* 17 391
= 29051 29052
* 153 1
* 117 59
= 29054 29055
all 29056
spec 86 5 3459
spec 29057 17 29058
spec 29053 5 29059
* 69 5
* 500 17
= 29062 11973
refl 29061
law 29064
subst 29063 69 2501 29046 29065
= 1 29062
* 500 1
* 117 70
= 29068 29069
spec 23311 5 23312
spec 29070 5 29071
subst 29067 29061 28859 29072 29065
subst 29040 29061 29050 29066 29073
subst 29040 29050 29041 29060 29074
subst 29040 29041 28876 29049 29075
refl 29037
law 29077
subst 29039 28859 28876 29076 29078
+ 1 28865
= 29035 29080
= 29026 1
* 17 1993
* 1 29083
* 117 23353
* 5 29085
= 29086 59
= 29085 1
* 2501 117
spec 29053 117 29059
* 69 117
* 500 132
= 29092 22213
refl 29091
law 29094
subst 29093 69 2501 29046 29095
= 1 29092
spec 29070 117 29071
subst 29097 29091 29083 29098 29095
subst 29088 29091 29089 29096 29099
subst 29088 29089 28874 29090 29100
refl 29084
law 29102
subst 29087 29083 28874 29101 29103
* 11973 1993
* 1993 1
* 5 391
= 29106 29107
spec 85 17 20923
spec 29108 1993 29109
* 70 1993
* 153 23353
* 1 23353
= 29112 29113
spec 29044 1 29045
refl 29111
law 29116
subst 29114 70 11973 29115 29117
= 1 29112
spec 23311 1 23312
spec 29056 1993 29120
subst 29119 29111 29023 29121 29117
subst 29082 29111 29105 29118 29122
subst 29082 29105 29084 29110 29123
subst 29082 29084 28875 29104 29124
refl 29034
law 29126
subst 29081 29023 28875 29125 29127
subst 29036 29037 28877 29079 29128
+ 29006 1
* 117 29130
+ 29026 391
= 29131 29132
* 132 8
+ 1388 1721
= 29134 29135
all 29136
spec 74 17 3459
spec 29137 28999 29138
spec 29133 491 29139
subst 29033 29034 28877 29129 29140
refl 29030
law 29142
subst 29032 29024 28877 29141 29143
+ 1 29027
= 29028 29145
refl 29025
law 29147
subst 29146 29023 28875 29125 29148
subst 29029 29030 28878 29144 29149
spec 29133 29000 29139
subst 29022 29025 28878 29150 29151
refl 29019
law 29153
subst 29021 29013 28878 29152 29154
+ 1 29016
= 29017 29156
= 29015 1
* 17 28997
* 1 29159
* 117 29004
* 5 29161
= 29162 59
= 29161 1
* 11973 1986
spec 29108 1986 29109
* 70 1986
* 153 23181
* 1 23181
= 29168 29169
refl 29167
law 29171
subst 29170 70 11973 29115 29172
= 1 29168
spec 29056 1986 29120
subst 29174 29167 29159 29175 29172
subst 29164 29167 29165 29173 29176
subst 29164 29165 28872 29166 29177
refl 29160
law 29179
subst 29163 29159 28872 29178 29180
* 11973 28997
spec 29108 28997 29109
* 70 28997
* 153 29004
* 1 29004
= 29185 29186
refl 29184
law 29188
subst 29187 70 11973 29115 29189
= 1 29185
spec 29056 28997 29120
subst 29191 29184 29012 29192 29189
subst 29158 29184 29182 29190 29193
subst 29158 29182 29160 29183 29194
subst 29158 29160 28873 29181 29195
refl 29014
law 29197
subst 29157 29012 28873 29196 29198
subst 29018 29019 28879 29155 29199
+ 29005 1
* 117 29201
+ 29015 391
= 29202 29203
spec 29137 28998 29138
spec 29204 29001 29205
subst 29011 29014 28879 29200 29206
= 28882 391
= 28881 1
+ 1996 5
* 29210 29210
+ 21439 17
* 29212 29212
= 29213 1
+ 28998 28999
+ 29215 29000
+ 29005 29006
+ 29217 1
+ 29005 29130
= 29218 29219
* 17 24632
* 17 29221
+ 29222 5
+ 29223 1
+ 29222 8
= 29224 29225
all 29226
spec 23 28998 3459
spec 29227 28999 29228
spec 29220 29000 29229
* 1996 29210
* 5 29210
+ 29231 29232
* 21439 29212
* 17 29212
+ 29234 29235
= 29236 1
+ 29215 29232
+ 29217 29235
= 29239 29218
= 29235 1
* 5 1996
+ 29242 491
* 17 21439
+ 29244 23458
+ 1 23458
= 29245 29246
= 29244 1
* 64 117
* 2501 1
* 5 70
= 29250 29251
spec 85 5 20923
spec 29252 117 29253
* 59 117
* 69 132
= 29256 22213
= 70 11973
spec 66 5 3459
spec 29258 1 29259
refl 29255
law 29261
subst 29257 59 64 29260 29262
= 1 29256
spec 29057 1 29058
spec 84 117 29265
subst 29264 29255 29242 29266 29262
subst 29248 29255 29249 29263 29267
subst 29248 29249 28999 29254 29268
refl 29243
law 29270
subst 29247 29242 28999 29269 29271
+ 21439 1
* 17 29273
+ 29244 70
= 29274 29275
* 117 8
+ 153 391
= 29277 29278
all 29279
spec 74 5 3459
spec 29280 1996 29281
spec 29276 5 29282
subst 29241 29243 29000 29272 29283
refl 29238
law 29285
subst 29240 29232 29000 29284 29286
+ 1 29235
= 29236 29288
= 29234 1
* 1996 1996
* 1996 5
+ 29291 29292
* 21439 21439
* 21439 17
+ 29294 29295
= 29296 1
+ 28998 29292
+ 29005 29295
= 29299 29201
= 29295 1
* 1 153
* 5 151
= 29303 59
spec 23735 5 23736
refl 29302
law 29306
subst 29304 153 1993 29305 29307
* 21439 1
* 5 1721
= 29309 29310
spec 85 117 20923
spec 29311 5 29312
subst 29301 29302 28999 29308 29313
refl 29298
law 29315
subst 29300 29292 28999 29314 29316
+ 1 29295
= 29296 29318
= 29294 1
* 117 1996
* 1 29321
* 132 21439
* 5 29323
= 29324 59
= 29323 1
* 1996 117
spec 29311 117 29312
* 391 117
* 1388 132
= 29330 22213
spec 23735 1 23736
refl 29329
law 29333
subst 29331 391 1996 29332 29334
= 1 29330
spec 23232 1 23233
spec 23310 117 29337
subst 29336 29329 29321 29338 29334
subst 29326 29329 29327 29335 29339
subst 29326 29327 28997 29328 29340
refl 29322
law 29342
subst 29325 29321 28997 29341 29343
spec 29311 1996 29312
subst 29320 29322 28998 29344 29345
refl 29293
law 29347
subst 29319 29291 28998 29346 29348
subst 29297 29298 29215 29317 29349
* 21439 29273
+ 29294 29309
= 29351 29352
* 1387 8
* 1387 5
* 1387 1
+ 29355 29356
= 29354 29357
all 29358
spec 74 1996 3459
spec 29359 1996 29360
spec 29353 5 29361
subst 29290 29293 29215 29350 29362
refl 29233
law 29364
subst 29289 29231 29215 29363 29365
subst 29237 29238 29216 29287 29366
* 29212 1
+ 29309 70
= 29368 29369
+ 1387 5
* 29371 1
+ 29356 59
= 29372 29373
all 29374
spec 80 1996 3459
spec 29375 5 29376
spec 29370 29210 29377
subst 29214 29233 29216 29367 29378
subst 29214 29216 29002 29230 29379
* 29210 1997
* 29212 21440
= 29382 29368
spec 22155 1996 22156
refl 29381
law 29385
subst 29383 1997 29210 29384 29386
* 1 21440
= 28881 29388
refl 1998
law 29390
subst 29389 1997 29210 29384 29391
subst 29209 29381 29211 29387 29392
subst 29209 29211 29002 29380 29393
refl 1999
law 29395
subst 29208 1998 29002 29394 29396
subst 28996 29003 28879 29207 29397
refl 2000
law 29399
subst 28995 1999 28879 29398 29400
subst 28885 28886 28880 28994 29401
subst 28884 2000 28880 29402 29400
= 28870 2008
= 28869 1
+ 28878 28873
+ 28893 28888
= 29407 1
+ 28873 28877
+ 28875 29409
+ 28890 28900
+ 28888 28923
= 29411 29412
spec 28932 28873 28933
spec 29413 28877 29414
+ 28877 28873
+ 28875 29416
+ 28892 28888
+ 28890 29418
= 29419 28923
= 29418 1
+ 28873 28876
+ 28875 29422
spec 29413 28876 29414
+ 28876 28873
+ 28875 29425
+ 28891 28888
+ 28890 29427
= 29428 28923
spec 28952 28873 28953
refl 29426
law 29431
subst 29429 29425 29422 29430 29432
spec 28960 28873 28966
subst 29421 29426 29423 29433 29434
subst 29421 29423 29409 29424 29435
refl 29417
law 29437
subst 29420 29416 29409 29436 29438
spec 28975 28873 28976
subst 29408 29417 29410 29439 29440
subst 29408 29410 28879 29415 29441
+ 28878 28862
+ 28893 28868
= 29444 28973
= 28868 1
* 1986 1989
* 17 29447
* 23181 491
* 117 29449
= 29450 391
= 29449 1
* 1 1996
* 117 29453
* 5 21439
* 132 29455
= 29456 1
* 391 1996
* 1388 21439
* 1 21439
= 29459 29460
refl 29458
law 29462
subst 29461 391 1996 29332 29463
= 1 29459
spec 23310 1996 29337
subst 29465 29458 29454 29466 29463
subst 29457 29458 29291 29464 29467
subst 29457 29291 29322 29345 29468
subst 29457 29322 28998 29344 29469
* 117 2010
* 132 28754
= 29472 1721
= 28754 1
* 1 391
* 5 1388
= 29476 59
refl 29475
law 29478
subst 29477 391 1996 29332 29479
* 1996 1
spec 29311 1 29312
* 391 1
* 1388 5
= 29484 64
refl 29483
law 29486
subst 29485 391 1996 29332 29487
= 1 29484
spec 23310 1 29337
subst 29489 29483 2010 29490 29487
subst 29474 29483 29481 29488 29491
subst 29474 29481 29475 29482 29492
subst 29474 29475 29453 29480 29493
refl 29471
law 29495
subst 29473 2010 29453 29494 29496
* 23181 1
* 132 1721
= 29498 29499
spec 23232 117 23233
spec 29500 1989 29501
subst 29452 29471 29454 29497 29502
subst 29452 29454 28998 29470 29503
refl 29448
law 29505
subst 29451 29447 28998 29504 29506
* 28867 1
* 117 29498
= 29508 29509
spec 23311 1986 23312
spec 29510 1989 29511
subst 29446 29448 29012 29507 29512
subst 29446 29012 28873 29196 29513
refl 29443
law 29515
subst 29445 28862 28873 29514 29516
+ 1 28868
= 28869 29518
= 28866 1
+ 28875 28875
+ 28876 29521
+ 28890 28890
+ 28891 29523
= 29524 1
+ 28876 28875
+ 28875 29526
+ 28891 28890
+ 28890 29528
= 29529 28923
spec 28952 28875 28953
refl 29527
law 29532
subst 29530 29526 28877 29531 29533
+ 28891 28923
= 29535 28959
+ 24036 8
+ 24036 1
+ 5 29538
= 29537 29539
all 29540
spec 34 28876 3459
spec 29541 28875 29542
spec 29536 28875 29543
subst 29525 29527 28878 29534 29544
+ 28876 28848
+ 28891 28855
= 29547 28950
= 28855 1
* 11940 28875
* 11940 28890
= 29551 1
* 51 28875
+ 29553 29553
* 51 28890
+ 29555 29555
= 29556 1
+ 28875 29553
+ 28890 29555
= 29559 28923
spec 56 28875 3459
refl 29558
law 29562
subst 29560 29553 28875 29561 29563
+ 1 29555
= 29556 29565
refl 29554
law 29567
subst 29566 29553 28875 29561 29568
subst 29557 29558 29521 29564 29569
spec 11963 28875 11970
subst 29552 29554 29521 29570 29571
* 11940 28847
* 11940 28854
= 29574 11961
= 28854 1
* 28874 1
* 28889 5
= 29578 1
* 1 23724
* 5 29580
* 5 23254
* 17 29582
= 29583 1
* 64 23724
spec 29252 23724 29253
* 59 23724
* 69 23254
* 1 23254
= 29588 29589
refl 29587
law 29591
subst 29590 59 64 29260 29592
= 1 29588
spec 84 23724 29265
subst 29594 29587 29581 29595 29592
subst 29584 29587 29585 29593 29596
subst 29584 29585 28875 29586 29597
* 5 29051
* 23254 5
* 17 29600
= 29601 70
= 29600 1
* 17 1996
* 117 21439
= 29605 1
* 11973 117
spec 29108 117 29109
* 70 117
* 153 132
= 29610 22213
refl 29609
law 29612
subst 29611 70 11973 29115 29613
= 1 29610
spec 29056 117 29120
subst 29615 29609 29604 29616 29613
subst 29606 29609 29607 29614 29617
subst 29606 29607 29580 29608 29618
* 117 1388
= 29620 391
refl 29052
law 29622
subst 29621 391 1996 29332 29623
spec 23728 1 23729
subst 29603 29052 29604 29624 29625
subst 29603 29604 29580 29619 29626
refl 29599
law 29628
subst 29602 29051 29580 29627 29629
* 28889 1
* 17 23726
= 29631 29632
spec 29057 23724 29058
spec 29633 1 29634
subst 29579 29599 29581 29630 29635
subst 29579 29581 28875 29598 29636
= 28854 64
= 28853 1
* 23724 5
* 23254 17
= 29641 1
* 17 153
* 117 151
= 29644 391
refl 29643
law 29646
subst 29645 153 1993 29305 29647
spec 23728 5 23729
subst 29642 29643 29083 29648 29649
subst 29642 29083 28874 29101 29650
= 28853 11973
refl 28846
law 29653
subst 29652 500 23724 23737 29654
subst 29639 29640 28874 29651 29655
refl 28847
law 29657
subst 29638 28846 28874 29656 29658
subst 29576 29577 28875 29637 29659
refl 29573
law 29661
subst 29575 28847 28875 29660 29662
* 1 28854
= 28855 29664
refl 28848
law 29666
subst 29665 221 11940 11990 29667
subst 29549 29573 29550 29663 29668
subst 29549 29550 29521 29572 29669
refl 29546
law 29671
subst 29548 28848 29521 29670 29672
+ 1 28855
= 28866 29674
refl 28860
law 29676
subst 29675 28859 28876 29076 29677
subst 29520 29546 29522 29673 29678
subst 29520 29522 28878 29545 29679
refl 28863
law 29681
subst 29519 28860 28878 29680 29682
subst 29405 29443 29406 29517 29683
subst 29405 29406 28879 29442 29684
refl 28864
law 29686
subst 29404 28863 28879 29685 29687
subst 28871 28886 28880 28994 29688
subst 28871 28880 2000 29403 29689
* 1 23458
+ 29691 28855
+ 29692 28845
* 391 491
+ 28866 29694
+ 29695 51
= 29693 29696
subst 23461 1986 1987 3459 23514
* 21027 1
+ 29699 28855
+ 29700 28845
+ 391 28855
* 117 21027
* 29703 491
+ 29702 29704
+ 29705 51
= 29701 29706
= 1 23458
refl 491
law 29709
subst 29708 491 1991 3459 29710
* 21027 28584
+ 29712 28855
+ 29713 28845
= 29714 1
* 1 11973
* 1 29691
+ 28875 17
+ 28875 29718
+ 29717 29719
+ 29717 29720
+ 29716 29721
+ 51 29722
* 17 1991
+ 29724 28848
* 17 1987
* 29726 1989
+ 29725 29727
+ 29728 51
* 117 28584
+ 29730 28855
+ 29731 29704
+ 29732 51
= 1 29733
= 29733 1
+ 29722 51
* 5 1993
* 5 1986
* 5 29738
+ 28890 117
+ 28890 29740
+ 29739 29741
+ 29739 29742
+ 29737 29743
+ 29744 51
= 29745 1
+ 51 29721
+ 29716 29747
+ 29737 238
+ 29737 1
+ 51 29750
= 29749 29751
* 17 23353
+ 29753 8
+ 29753 1
+ 5 29755
= 29754 29756
all 29757
spec 34 29716 3459
spec 29758 51 29759
spec 29752 29721 29760
+ 29721 51
+ 29716 29762
+ 29743 51
+ 29737 29764
= 29765 29750
= 29764 1
+ 51 29720
+ 29717 29768
+ 29739 238
+ 29739 1
+ 51 29771
= 29770 29772
* 17 23181
* 17 29774
+ 29775 8
+ 29775 1
+ 5 29777
= 29776 29778
all 29779
spec 34 29717 3459
spec 29780 51 29781
spec 29773 29720 29782
+ 29720 51
+ 29717 29784
+ 29742 51
+ 29739 29786
= 29787 29771
= 29786 1
+ 51 29719
+ 29717 29790
spec 29773 29719 29782
+ 29719 51
+ 29717 29793
+ 29741 51
+ 29739 29795
= 29796 29771
= 29795 1
+ 51 29718
+ 28875 29799
spec 28925 29718 28934
+ 29718 51
+ 28875 29802
+ 29740 51
+ 28890 29804
= 29805 28923
= 29804 1
+ 28875 22131
spec 28925 17 28934
+ 28875 1987
+ 28890 21027
= 29811 28923
= 118 6987
spec 15 17 3459
spec 29813 51 29814
refl 29810
law 29816
subst 29812 1987 22131 29815 29817
+ 29740 1
+ 28890 118
= 29819 29820
spec 28964 17 28965
spec 29821 51 29822
subst 29807 29810 29808 29818 29823
subst 29807 29808 29799 29809 29824
refl 29803
law 29826
subst 29806 29802 29799 29825 29827
+ 29741 1
+ 28890 29819
= 29829 29830
spec 28964 29718 28965
spec 29831 51 29832
subst 29798 29803 29800 29828 29833
subst 29798 29800 29790 29801 29834
refl 29794
law 29836
subst 29797 29793 29790 29835 29837
+ 29742 1
+ 29739 29829
= 29839 29840
+ 29775 5
+ 29842 1
= 29843 29776
all 29844
spec 23 29717 3459
spec 29845 29719 29846
spec 29841 51 29847
subst 29789 29794 29791 29838 29848
subst 29789 29791 29768 29792 29849
refl 29785
law 29851
subst 29788 29784 29768 29850 29852
+ 29743 1
+ 29739 29839
= 29854 29855
spec 29845 29720 29846
spec 29856 51 29857
subst 29767 29785 29769 29853 29858
subst 29767 29769 29747 29783 29859
refl 29763
law 29861
subst 29766 29762 29747 29860 29862
+ 29744 1
+ 29737 29854
= 29864 29865
+ 29753 5
+ 29867 1
= 29868 29754
all 29869
spec 23 29716 3459
spec 29870 29721 29871
spec 29866 51 29872
subst 29746 29763 29748 29863 29873
subst 29746 29748 29723 29761 29874
= 29733 2008
= 29732 1
+ 29716 29717
+ 29720 29878
+ 29737 29739
+ 29742 29880
= 29881 1
+ 29716 29720
+ 29717 29883
+ 29739 29750
+ 29737 29771
= 29885 29886
spec 29780 29716 29781
spec 29887 29720 29888
+ 29719 29878
+ 29717 29890
+ 29741 29880
+ 29739 29892
= 29893 29771
= 29892 1
+ 29717 29718
+ 29716 29896
+ 28875 29897
+ 29739 29740
+ 29737 29899
+ 28890 29900
= 29901 1
+ 28875 29896
+ 29716 29903
+ 28890 29899
+ 29737 29905
= 29906 29750
+ 28890 29771
+ 29739 28923
= 29908 29909
spec 28932 29717 28933
spec 29910 29718 29911
refl 29904
law 29913
subst 29907 29903 29720 29912 29914
+ 28890 29750
+ 29737 28923
= 29916 29917
spec 28932 29716 28933
spec 29918 29896 29919
subst 29902 29904 29883 29915 29920
+ 29718 29878
+ 28875 29922
+ 29740 29880
+ 28890 29924
= 29925 28923
= 29924 1
+ 29717 17
+ 29716 29928
+ 28875 29929
+ 29739 117
+ 29737 29931
+ 28890 29932
= 29933 1
+ 28875 29928
+ 29716 29935
+ 28890 29931
+ 29737 29937
= 29938 29750
spec 29910 17 29911
refl 29936
law 29941
subst 29939 29935 29896 29940 29942
spec 29918 29928 29919
subst 29934 29936 29897 29943 29944
+ 17 29878
+ 28875 29946
+ 117 29880
+ 28890 29948
= 29949 28923
= 29948 1
+ 17 29717
+ 29716 29952
+ 117 29739
+ 29737 29954
= 29955 29750
spec 29813 29717 29814
refl 29953
law 29958
subst 29956 29952 29928 29957 29959
+ 117 29750
+ 29737 118
= 29961 29962
+ 132 8
+ 5 133
= 29964 29965
all 29966
spec 34 17 3459
spec 29967 29716 29968
spec 29963 29717 29969
subst 29951 29953 29929 29960 29970
refl 29947
law 29972
subst 29950 29946 29929 29971 29973
spec 29821 29878 29822
subst 29927 29947 29930 29974 29975
subst 29927 29930 29897 29945 29976
refl 29923
law 29978
subst 29926 29922 29897 29977 29979
spec 29831 29878 29832
subst 29895 29923 29898 29980 29981
subst 29895 29898 29883 29921 29982
refl 29891
law 29984
subst 29894 29890 29883 29983 29985
spec 29841 29878 29847
subst 29882 29891 29884 29986 29987
subst 29882 29884 29722 29889 29988
+ 29720 29727
+ 29742 29704
= 29991 29839
= 29704 1
+ 17 23458
* 29994 1989
+ 117 1986
* 29996 491
= 29997 1
+ 1990 28850
+ 28583 28845
= 30000 1
+ 29716 28850
+ 29737 28845
= 30003 29750
= 28845 1
* 17 29716
* 117 29737
= 30007 1
* 17 11973
* 1 30009
* 117 1993
* 5 30011
= 30012 59
= 30011 1
* 11973 17
spec 29108 17 29109
* 70 17
* 153 117
= 30018 1996
refl 30017
law 30020
subst 30019 70 11973 29115 30021
= 1 30018
spec 29056 17 29120
subst 30023 30017 30009 30024 30021
subst 30014 30017 30015 30022 30025
subst 30014 30015 29691 30016 30026
refl 30010
law 30028
subst 30013 30009 29691 30027 30029
* 11973 11973
spec 29108 11973 29109
* 70 11973
* 153 1993
= 30034 28999
refl 30033
law 30036
subst 30035 70 11973 29115 30037
= 1 30034
spec 29056 11973 29120
subst 30039 30033 30006 30040 30037
subst 30008 30033 30031 30038 30041
subst 30008 30031 30010 30032 30042
subst 30008 30010 29717 30030 30043
* 17 1990
* 117 28583
= 30046 391
= 28583 1
* 1 70
* 5 153
= 30050 59
refl 30049
law 30052
subst 30051 70 11973 29115 30053
* 11973 1
spec 29108 1 29109
* 70 1
* 153 5
= 30058 64
refl 30057
law 30060
subst 30059 70 11973 29115 30061
= 1 30058
spec 29056 1 29120
subst 30063 30057 1990 30064 30061
subst 30048 30057 30055 30062 30065
subst 30048 30055 30049 30056 30066
subst 30048 30049 29716 30054 30067
refl 30045
law 30069
subst 30047 1990 29716 30068 30070
* 1986 1
* 117 391
= 30072 30073
spec 23311 17 23312
spec 30074 1989 30075
subst 30005 30045 30006 30071 30076
subst 30005 30006 29717 30044 30077
refl 30002
law 30079
subst 30004 28850 29717 30078 30080
+ 1 28845
= 30000 30082
refl 29999
law 30084
subst 30083 1990 29716 30068 30085
subst 30001 30002 29878 30081 30086
* 29996 1
+ 391 30072
= 30088 30089
* 7653 1
+ 1721 59
= 30091 30092
all 30093
spec 80 17 3459
spec 30094 23458 30095
spec 30090 1989 30096
subst 29998 29999 29878 30087 30097
* 1 491
= 29704 30099
= 29703 1
* 17 22131
+ 51 117
* 117 30103
= 30104 1
* 17 51
+ 30106 23458
* 117 51
+ 30108 1986
+ 1 1986
= 30109 30110
spec 53 17 3459
refl 30107
law 30113
subst 30111 30106 17 30112 30114
* 117 238
+ 30108 391
= 30116 30117
spec 29137 51 29138
spec 30118 17 30119
subst 30105 30107 29994 30115 30120
= 29703 391
refl 29726
law 30123
subst 30122 1987 22131 29815 30124
subst 30101 30102 29994 30121 30125
refl 29727
law 30127
subst 30100 29726 29994 30126 30128
subst 29993 29995 29878 30098 30129
refl 29990
law 30131
subst 29992 29727 29878 30130 30132
+ 1 29704
= 29732 30134
= 29731 1
+ 29928 29521
+ 29931 29523
= 30138 1
+ 17 29521
+ 29717 30140
+ 117 29523
+ 29739 30142
= 30143 29771
= 30142 1
+ 17 28875
+ 28875 30146
+ 117 28890
+ 28890 30148
= 30149 28923
spec 29813 28875 29814
refl 30147
law 30152
subst 30150 30146 29718 30151 30153
+ 117 28923
= 30155 29820
spec 29967 28875 29968
spec 30156 28875 30157
subst 30145 30147 29719 30154 30158
refl 30141
law 30160
subst 30144 30140 29719 30159 30161
+ 29931 1
+ 29739 118
= 30163 30164
spec 29845 17 29846
spec 30165 29521 30166
subst 30139 30141 29720 30162 30167
+ 29928 28848
+ 29931 28855
= 30170 30163
refl 30169
law 30172
subst 30171 28848 29521 29670 30173
= 29731 29674
= 29730 1
+ 51 29716
* 17 30177
+ 51 29737
* 117 30179
= 30180 1
+ 30106 30006
+ 30108 30007
= 30183 1
+ 17 30006
+ 117 30007
= 30186 118
refl 30185
law 30188
subst 30187 30006 29717 30044 30189
+ 1 30007
= 30183 30191
refl 30182
law 30193
subst 30192 30106 17 30112 30194
subst 30184 30185 29952 30190 30195
spec 30118 29716 30119
subst 30181 30182 29952 30196 30197
subst 30181 29952 29928 29957 30198
= 29730 391
= 28584 1
+ 29716 51
+ 1 29737
= 29750 30203
spec 15 29716 3459
spec 30204 51 30205
= 28584 2008
refl 1991
law 30208
subst 30207 1990 29716 30068 30209
subst 30201 30202 30177 30206 30210
refl 29724
law 30212
subst 30200 1991 30177 30211 30213
subst 30176 30178 29928 30199 30214
refl 29725
law 30216
subst 30175 29724 29928 30215 30217
subst 30136 30169 30137 30174 30218
subst 30136 30137 29720 30168 30219
refl 29728
law 30221
subst 30135 29725 29720 30220 30222
subst 29877 29990 29879 30133 30223
subst 29877 29879 29722 29989 30224
refl 29729
law 30226
subst 29876 29728 29722 30225 30227
subst 29735 29736 29723 29875 30228
subst 29734 29729 29723 30229 30227
+ 51 29883
+ 30231 29717
+ 29737 29742
+ 51 30233
+ 30234 29739
= 30235 1
+ 29883 29717
+ 51 30237
+ 30233 29739
+ 51 30239
= 30240 238
= 30239 1
+ 29720 29717
+ 29716 30243
+ 29742 29739
+ 29737 30245
= 30246 29750
= 30245 1
+ 29719 29717
+ 29717 30249
+ 29741 29739
+ 29739 30251
= 30252 29771
= 30251 1
+ 29718 29717
+ 28875 30255
+ 29740 29739
+ 28890 30257
= 30258 28923
= 30257 1
+ 28875 29952
+ 28890 29954
= 30262 28923
refl 30261
law 30264
subst 30263 29952 29928 29957 30265
spec 29821 29717 29822
subst 30260 30261 29935 30266 30267
subst 30260 29935 29896 29940 30268
refl 30256
law 30270
subst 30259 30255 29896 30269 30271
spec 29831 29717 29832
subst 30254 30256 29903 30272 30273
subst 30254 29903 29720 29912 30274
refl 30250
law 30276
subst 30253 30249 29720 30275 30277
spec 29841 29717 29847
subst 30248 30250 29721 30278 30279
refl 30244
law 30281
subst 30247 30243 29721 30280 30282
+ 30233 1
+ 29737 29839
= 30284 30285
spec 29870 29720 29871
spec 30286 29717 30287
subst 30242 30244 29722 30283 30288
refl 30238
law 30290
subst 30241 30237 29722 30289 30291
+ 30234 1
+ 51 30284
= 30293 30294
spec 16740 29883 16741
spec 30295 29717 30296
subst 30236 30238 29723 30292 30297
+ 30231 28850
+ 30234 28845
= 30300 30293
refl 30299
law 30302
subst 30301 28850 29717 30078 30303
= 29714 30082
* 1987 1991
+ 30306 28848
= 29713 1
+ 51 29929
+ 30309 29521
+ 51 29932
+ 30311 29523
= 30312 1
+ 29929 29521
+ 51 30314
+ 29932 29523
+ 51 30316
= 30317 238
= 30316 1
+ 29716 30137
+ 29737 30138
= 30321 29750
refl 30320
law 30323
subst 30322 30137 29720 30168 30324
+ 29932 1
+ 29737 30163
= 30326 30327
spec 29870 29928 29871
spec 30328 29521 30329
subst 30319 30320 29883 30325 30330
refl 30315
law 30332
subst 30318 30314 29883 30331 30333
+ 30311 1
+ 51 30326
= 30335 30336
spec 16740 29929 16741
spec 30337 29521 30338
subst 30313 30315 30231 30334 30339
+ 30309 28848
+ 30311 28855
= 30342 30335
refl 30341
law 30344
subst 30343 28848 29521 29670 30345
= 29713 29674
= 29712 1
* 22131 30177
* 30103 30179
= 30350 1
+ 30177 29928
+ 30179 1
= 30353 29751
spec 16740 29716 16741
spec 30354 29928 30355
* 51 30177
+ 30357 30178
* 51 30179
+ 30359 30180
= 30360 1
+ 30177 30178
+ 30179 30180
= 30363 30353
refl 30362
law 30365
subst 30364 30178 29928 30199 30366
+ 1 30180
= 30360 30368
= 30359 1
* 51 29716
+ 12994 30371
* 51 29737
+ 12994 30373
= 30374 1
+ 51 30371
+ 51 30373
= 30377 238
spec 56 29716 3459
refl 30376
law 30380
subst 30378 30371 29716 30379 30381
+ 1 30373
= 30374 30383
refl 30372
law 30385
subst 30384 12994 51 12999 30386
subst 30375 30376 30177 30382 30387
spec 16860 29716 16866
subst 30370 30372 30177 30388 30389
refl 30358
law 30391
subst 30369 30357 30177 30390 30392
subst 30361 30362 30352 30367 30393
* 30103 1
+ 55 391
= 30395 30396
spec 11968 17 11969
spec 30397 30177 30398
subst 30351 30358 30352 30394 30399
subst 30351 30352 30309 30356 30400
* 22131 1991
* 30103 28584
= 30403 30395
refl 30402
law 30405
subst 30404 1991 30177 30211 30406
* 1 28584
= 29712 30408
refl 30306
law 30410
subst 30409 1987 22131 29815 30411
subst 30348 30402 30349 30407 30412
subst 30348 30349 30309 30401 30413
refl 30307
law 30415
subst 30347 30306 30309 30414 30416
subst 30308 30341 30310 30346 30417
subst 30308 30310 30231 30340 30418
+ 30307 28850
refl 30420
law 30421
subst 30305 30307 30231 30419 30422
subst 29715 30299 30232 30304 30423
subst 29715 30232 29723 30298 30424
subst 29715 29723 29729 30230 30425
subst 29707 1991 491 29711 30426
subst 29697 1987 1986 29698 30427
subst 28858 28864 2000 29690 30428
+ 28875 29739
+ 28875 30430
+ 29717 30431
= 1 28857
+ 30431 29717
+ 28890 29775
+ 28890 30435
+ 30436 29739
= 30437 1
+ 29717 30430
+ 28875 30439
spec 29910 30430 29911
+ 30430 29717
+ 28875 30442
+ 30435 29739
+ 28890 30444
= 30445 28923
= 30444 1
+ 29717 29739
+ 28875 30448
spec 29910 29739 29911
+ 29739 29717
+ 28875 30451
+ 29775 29739
+ 28890 30453
= 30454 28923
+ 1 29775
= 29777 30456
spec 15 29739 3459
spec 30457 29717 30458
refl 30452
law 30460
subst 30455 30451 30448 30459 30461
+ 30435 1
+ 28890 29777
= 30463 30464
spec 28964 29739 28965
spec 30465 29717 30466
subst 30447 30452 30449 30462 30467
subst 30447 30449 30439 30450 30468
refl 30443
law 30470
subst 30446 30442 30439 30469 30471
+ 30436 1
+ 28890 30463
= 30473 30474
spec 28964 30430 28965
spec 30475 29717 30476
subst 30438 30443 30440 30472 30477
subst 30438 30440 30432 30441 30478
+ 30431 28850
+ 30436 28845
= 30481 30473
refl 30480
law 30483
subst 30482 28850 29717 30078 30484
= 28857 30082
= 28856 1
+ 29739 29521
+ 29775 29523
= 30489 1
+ 29739 28875
+ 28875 30491
+ 29775 28890
+ 28890 30493
= 30494 28923
spec 30457 28875 30458
refl 30492
law 30497
subst 30495 30491 30430 30496 30498
+ 29775 28923
= 30500 30464
* 117 24632
* 117 30502
+ 30503 8
+ 30503 1
+ 5 30505
= 30504 30506
all 30507
spec 34 29739 3459
spec 30508 28875 30509
spec 30501 28875 30510
subst 30490 30492 30431 30499 30511
+ 29739 28848
+ 29775 28855
= 30514 29777
refl 30513
law 30516
subst 30515 28848 29521 29670 30517
= 28856 29674
= 28852 1
* 132 29753
= 30521 1
* 132 23353
* 17 30523
= 30524 70
= 30523 1
* 1993 117
* 23353 1
* 17 1721
= 30528 30529
spec 29057 117 29058
spec 30530 117 30531
* 151 132
= 30533 22213
refl 30018
law 30535
subst 30534 153 1993 29305 30536
= 1 30533
* 151 1
* 132 70
= 30539 30540
spec 23232 5 23233
spec 30541 117 30542
subst 30538 30018 30011 30543 30536
subst 30526 30018 30527 30537 30544
subst 30526 30527 29738 30532 30545
refl 30012
law 30547
subst 30525 30011 29738 30546 30548
* 1993 1993
spec 30530 1993 30531
* 151 23353
= 30552 29113
refl 30034
law 30554
subst 30553 153 1993 29305 30555
= 1 30552
spec 30541 1993 30542
subst 30557 30034 30007 30558 30555
subst 30522 30034 30550 30556 30559
subst 30522 30550 30012 30551 30560
subst 30522 30012 29739 30549 30561
* 132 23458
* 132 30563
= 30564 1721
= 30563 1
* 17 151
= 30567 70
refl 30050
law 30569
subst 30568 153 1993 29305 30570
* 1993 5
spec 30530 5 30531
* 151 17
= 30574 11973
refl 30058
law 30576
subst 30575 153 1993 29305 30577
= 1 30574
spec 30541 5 30542
subst 30579 30058 28583 30580 30577
subst 30566 30058 30572 30578 30581
subst 30566 30572 30050 30573 30582
subst 30566 30050 29737 30571 30583
refl 30046
law 30585
subst 30565 28583 29737 30584 30586
spec 29500 491 29501
subst 30520 30046 30007 30587 30588
subst 30520 30007 29739 30562 30589
refl 28849
law 30591
subst 30519 28845 29739 30590 30592
subst 30487 30513 30488 30518 30593
subst 30487 30488 30431 30512 30594
refl 28851
law 30596
subst 30486 28849 30431 30595 30597
subst 28858 30480 30434 30485 30598
subst 28858 30434 30432 30479 30599
subst 30433 28851 30432 30600 30597
+ 11973 1993
* 30602 30602
+ 1993 23353
* 30604 30604
= 30605 1
+ 29717 28875
+ 30607 30430
+ 29739 28890
+ 30609 1
= 30610 29909
spec 29845 28875 29846
spec 30611 30430 30612
* 11973 30602
* 1993 30602
+ 30614 30615
* 1993 30604
* 23353 30604
+ 30617 30618
= 30619 1
+ 30607 30615
+ 30609 30618
= 30622 30610
= 30618 1
* 1993 11973
+ 30625 30550
* 23353 1993
* 23353 23353
+ 30627 30628
= 30629 1
+ 28875 30550
+ 28890 30628
= 30632 28923
= 30628 1
subst 30634 30012 29739 30549 30551
refl 30631
law 30636
subst 30633 30550 29739 30635 30637
+ 1 30628
= 30629 30639
= 30627 1
* 117 11973
* 5 30642
* 132 1993
* 17 30644
= 30645 70
= 30644 1
* 1 500
* 5 1868
= 30649 59
refl 30648
law 30651
subst 30650 500 23724 23737 30652
* 1996 17
spec 29311 17 29312
* 391 17
* 1388 117
= 30657 1996
refl 30656
law 30659
subst 30658 391 1996 29332 30660
= 1 30657
spec 23310 17 29337
subst 30662 30656 30642 30663 30660
subst 30647 30656 30654 30661 30664
subst 30647 30654 30648 30655 30665
subst 30647 30648 29580 30653 30666
refl 30643
law 30668
subst 30646 30642 29580 30667 30669
spec 30530 11973 30531
subst 30641 30643 29581 30670 30671
subst 30641 29581 28875 29598 30672
refl 30626
law 30674
subst 30640 30625 28875 30673 30675
subst 30630 30631 30430 30638 30676
+ 1993 1
* 23353 30678
+ 30627 30528
= 30679 30680
* 23189 8
* 23189 5
+ 30683 23355
= 30682 30684
all 30685
spec 74 1993 3459
spec 30686 11973 30687
spec 30681 1993 30688
subst 30624 30626 30430 30677 30689
refl 30621
law 30691
subst 30623 30615 30430 30690 30692
+ 1 30618
= 30619 30694
= 30617 1
+ 30031 29105
* 1993 23353
+ 30550 30698
= 30699 1
+ 29717 29105
+ 29739 30698
= 30702 29771
= 30698 1
subst 30704 29084 28875 29104 29110
refl 30701
law 30706
subst 30703 29105 28875 30705 30707
+ 1 30698
= 30699 30709
= 30550 1
subst 30711 30010 29717 30030 30032
refl 30697
law 30713
subst 30710 30031 29717 30712 30714
subst 30700 30701 30607 30708 30715
* 1993 30678
+ 30550 29106
= 30717 30718
* 23353 8
* 23353 5
+ 30721 30528
= 30720 30722
all 30723
spec 74 11973 3459
spec 30724 11973 30725
spec 30719 1993 30726
subst 30696 30697 30607 30716 30727
refl 30616
law 30729
subst 30695 30614 30607 30728 30730
subst 30620 30621 30608 30693 30731
* 30604 1
+ 29106 30528
= 30733 30734
+ 23353 5
* 30736 1
+ 30528 59
= 30737 30738
all 30739
spec 80 11973 3459
spec 30740 1993 30741
spec 30735 30602 30742
subst 30606 30616 30608 30732 30743
subst 30606 30608 30432 30613 30744
* 30602 1994
* 30604 28842
= 30747 30733
= 28842 1
+ 1993 11973
+ 23353 1
+ 1 23353
= 30751 30752
spec 15 1993 3459
spec 30753 11973 30754
= 28842 30751
refl 1994
law 30757
subst 30756 70 11973 29115 30758
subst 30749 30750 30602 30755 30759
refl 30746
law 30761
subst 30748 1994 30602 30760 30762
* 1 28842
= 28843 30764
refl 1995
law 30766
subst 30765 1994 30602 30760 30767
subst 28844 30746 30603 30763 30768
subst 28844 30603 30432 30745 30769
subst 28844 30432 28851 30601 30770
subst 28844 28851 2000 30429 30771
intro 30772
intro 30773
gen 30774
gen 30775
gen 30776
gen 30777
mp 2007 28841 30778
intro 30779
+ 283 14963
+ 132 13538
= 30781 30782
imp 30783 89
all 30784
imp 30785 89
imp 30786 89
all 30787
imp 30788 89
+ 260 2622
+ 283 2624
= 30790 30791
imp 30792 89
all 30793
imp 30794 89
imp 30795 89
all 30796
imp 30797 89
+ 283 2153
= 30799 30782
imp 30800 89
all 30801
imp 30802 89
spec 30796 5 3459
spec 30801 1 3459
+ 17 1706
+ 17 1707
= 30806 30807
+ 1 30799
+ 132 14963
+ 1 30810
= 30809 30811
= 30799 30810
imp 30812 30813
+ 260 24784
+ 1 30815
= 30816 13
= 30815 5
imp 30817 30818
all 30819
spec 46 1706 3459
spec 30820 1707 30821
spec 30814 17 30822
+ 117 30799
= 30824 1
+ 19927 2153
= 30826 1
+ 132 117
+ 30828 14963
= 30829 1
+ 20927 1697
+ 117 30810
= 1 30832
= 30832 1
+ 20927 117
+ 17 30835
+ 1249 1
+ 117 30837
+ 1249 118
= 30838 30839
spec 29967 20927 29968
spec 30840 117 30841
= 30832 118
= 30810 1
+ 117 20927
spec 20487 20927 20488
= 30810 133
spec 23220 1 23221
refl 1707
law 30849
subst 30847 1250 20927 30848 30850
subst 30844 30845 30835 30846 30851
refl 30807
law 30853
subst 30843 1707 30835 30852 30854
subst 30834 30836 30831 30842 30855
subst 30833 30807 30831 30856 30854
+ 1697 20927
+ 117 132
+ 30859 1249
= 30860 1
+ 17 30845
+ 117 21465
= 30863 118
refl 30862
law 30865
subst 30864 30845 30835 30846 30866
+ 30859 1
+ 117 133
= 30868 30869
+ 7653 1
= 30871 29964
all 30872
spec 23 17 3459
spec 30873 117 30874
spec 30870 20927 30875
subst 30861 30862 30836 30867 30876
subst 30861 30836 30831 30842 30877
+ 30859 14963
= 30879 30868
refl 1698
law 30881
subst 30880 1250 20927 30848 30882
+ 1 14963
= 30829 30884
spec 20487 17 20488
refl 1973
law 30887
subst 30885 1751 1697 30886 30888
subst 30830 1698 30858 30883 30889
subst 30830 30858 30831 30878 30890
subst 30830 30831 30807 30857 30891
subst 30827 1973 30807 30892 3459
+ 1394 1694
= 1 30826
+ 1694 1394
+ 2621 3097
= 30897 1
+ 1394 132
+ 17 30899
+ 3097 1
+ 117 30901
+ 3097 118
= 30902 30903
spec 29967 1394 29968
spec 30904 132 30905
+ 132 1394
+ 17 30907
+ 283 3097
+ 117 30909
= 30910 118
spec 24174 1394 24175
refl 30908
law 30913
subst 30911 30907 30899 30912 30914
+ 2621 1
+ 117 11474
= 30916 30917
spec 30873 132 30874
spec 30918 1394 30919
subst 30898 30908 30900 30915 30920
subst 30898 30900 30894 30906 30921
+ 2621 2153
= 30923 30916
spec 23220 5 23221
refl 1696
law 30926
subst 30924 1695 1394 30925 30927
+ 1 2153
= 30826 30929
spec 24174 17 24175
refl 1972
law 30932
subst 30930 138 1694 30931 30933
subst 30827 1696 30896 30928 30934
subst 30827 30896 30894 30922 30935
subst 30895 1972 30894 30936 30933
= 30824 118
= 30799 1
= 30799 11474
refl 1706
law 30941
subst 30940 1695 1394 30925 30942
subst 30939 30907 30899 30912 30943
refl 30806
law 30945
subst 30938 1706 30899 30944 30946
subst 30825 30900 30894 30906 30947
subst 30825 30894 1972 30937 30948
subst 30825 1972 30807 30893 30949
mp 30808 30823 30950
mp 1708 30805 30951
intro 30952
mp 30803 30804 30953
intro 30954
mp 30798 3459 30955
intro 30956
gen 30957
mp 1976 3459 30958
intro 30959
dne 30960
mp 30789 3459 30961
intro 30962
gen 30963
mp 1979 3459 30964
intro 30965
dne 30966
intro 30967
gen 30968
gen 30969
gen 30970
gen 30971
mp 1985 30780 30972
intro 30973
imp 1836 109
imp 3363 30975
imp 1802 30976
all 30977
spec 1792 5 3459
spec 30978 1 30979
spec 1790 17 30980
+ 283 153
= 30982 1932
imp 30983 89
all 30984
imp 30985 89
imp 30986 89
all 30987
imp 30988 89
+ 283 391
= 1682 30990
imp 30991 89
all 30992
imp 30993 89
imp 30994 89
all 30995
imp 30996 89
+ 260 1721
= 1720 30998
imp 30999 89
all 31000
imp 31001 89
imp 31002 89
all 31003
imp 31004 89
+ 260 1388
= 31006 1722
imp 31007 89
all 31008
imp 31009 89
imp 31010 89
all 31011
imp 31012 89
imp 31013 1729
imp 31005 31014
+ 117 13538
= 30810 31016
imp 31017 89
all 31018
imp 31019 89
imp 31020 89
all 31021
imp 31022 89
+ 117 14963
= 31024 14965
imp 31025 89
all 31026
imp 31027 89
imp 31028 89
all 31029
imp 31030 89
= 30810 14965
imp 31032 89
all 31033
imp 31034 89
imp 31035 89
all 31036
imp 31037 89
imp 31031 31038
imp 31023 31039
all 31040
all 31041
spec 1814 5 3459
spec 31042 1 31043
spec 1812 117 31044
spec 31015 17 31045
imp 1830 2880
= 1893 283
imp 31048 89
all 31049
imp 31050 89
imp 31051 89
imp 574 31052
imp 31053 89
imp 641 31054
imp 31055 89
imp 31047 31056
imp 31057 89
= 1730 30998
imp 31059 89
all 31060
imp 31061 89
imp 31062 89
all 31063
imp 31064 89
imp 31058 31065
imp 1831 3376
= 1920 260
imp 31068 89
all 31069
imp 31070 89
imp 31071 89
imp 530 31072
imp 31073 89
imp 378 31074
imp 31075 89
imp 31067 31076
imp 31077 89
+ 267 391
= 1682 31079
imp 31080 89
all 31081
imp 31082 89
imp 31083 89
all 31084
imp 31085 89
imp 31078 31086
all 31087
spec 1942 117 3459
spec 31088 5 31089
spec 31066 1 31090
mp 1964 31091 3459
mp 30997 31046 31092
mp 30989 31093 3459
mp 1939 30981 31094
mp 1961 3459 3459
intro 31096
intro 31097
mp 1963 3459 31098
intro 31099
dne 31100
= 238 254
imp 31102 89
all 31103
imp 31104 89
= 238 707
imp 31106 89
all 31107
imp 31108 89
imp 7682 382
imp 31109 31110
spec 16954 173 16955
spec 31111 5 31112
= 2 117
imp 31114 89
all 31115
imp 31116 89
imp 102 373
spec 180 0 3459
spec 31118 17 31119
spec 102 17 3459
mp 31117 31120 31121
mp 31105 31113 31122
mp 1093 31123 3459
mp 378 31101 31124
mp 530 3459 3459
intro 31126
intro 31127
mp 1959 31125 31128
intro 31129
dne 31130
mp 530 31095 31131
mp 1093 31132 3459
intro 31133
gen 31134
intro 31135
intro 31136
gen 31137
gen 31138
gen 31139
mp 1971 30974 31140
intro 31141
imp 1830 196
+ 153 1
= 31144 132
imp 31145 89
imp 1836 31146
imp 31147 89
imp 31148 89
all 31149
imp 31150 89
imp 641 31151
imp 31152 89
imp 31143 31153
imp 31154 89
imp 31155 89
all 31156
= 1816 283
imp 31158 89
imp 574 31159
imp 31160 89
imp 31161 89
all 31162
imp 31163 89
imp 378 31164
imp 31165 89
imp 1854 31166
imp 31167 89
imp 31168 89
all 31169
imp 31170 89
spec 1862 17 3459
spec 31171 5 31172
+ 283 1721
= 1720 31174
imp 31175 89
all 31176
imp 31177 89
imp 31178 89
all 31179
imp 31180 89
spec 31179 1 3459
+ 117 19270
= 19272 31183
spec 1934 0 3459
= 1682 1
+ 153 17
= 31187 1
* 117 0
+ 132 31189
= 1 31190
= 31190 1
+ 117 0
add0 117
law 31194
= 31190 133
refl 31183
law 31197
subst 31196 19270 0 28734 31198
subst 31192 31193 117 31195 31199
subst 31191 31183 117 31200 31198
= 5 117
imp 1830 31202
+ 391 17
= 31204 132
imp 31205 89
all 31206
imp 31207 89
imp 31208 89
imp 871 31209
imp 31210 89
imp 641 31211
imp 31212 89
imp 31203 31213
imp 31214 89
imp 3357 1831
= 152 283
imp 31217 89
imp 1877 31218
imp 31219 89
imp 31220 89
all 31221
imp 31222 89
imp 511 31223
imp 31224 89
imp 31216 31225
imp 31226 89
imp 3357 2880
= 3378 283
imp 31229 89
all 31230
imp 31231 89
imp 31232 89
imp 1836 31233
imp 31234 89
imp 511 31235
imp 31236 89
imp 31228 31237
imp 31238 89
imp 31239 31145
imp 31227 31240
imp 3126 1831
+ 3094 1
= 31243 260
imp 31244 89
imp 9296 31245
imp 31246 89
imp 31247 89
all 31248
imp 31249 89
imp 13302 31250
imp 31251 89
imp 31242 31252
imp 31253 89
imp 3126 3376
= 13316 260
imp 31256 89
all 31257
imp 31258 89
imp 31259 89
imp 1877 31260
imp 31261 89
imp 13302 31262
imp 31263 89
imp 31255 31264
imp 31265 89
imp 31266 1879
imp 31254 31267
all 31268
= 1837 267
imp 31270 89
imp 1836 31271
imp 31272 89
imp 31273 89
all 31274
imp 31275 89
imp 641 31276
imp 31277 89
imp 1832 31278
imp 31279 89
imp 1830 13020
= 1893 267
imp 31282 89
all 31283
imp 31284 89
imp 31285 89
imp 574 31286
imp 31287 89
imp 641 31288
imp 31289 89
imp 31281 31290
imp 31291 89
= 1816 260
imp 31292 31293
imp 31280 31294
all 31295
all 31296
spec 1916 117 3459
spec 31297 17 31298
spec 31269 1 31299
spec 31241 5 31300
mp 31155 31301 3459
mp 31215 31302 3459
subst 31188 117 31183 31201 31303
+ 11973 5
= 1 31187
= 31187 42
refl 1920
law 31308
subst 31307 70 11973 29115 31309
subst 31306 1920 31305 31310 31309
+ 5 11973
spec 22155 11973 22156
= 1682 25
refl 19272
law 31315
subst 31314 70 11973 29115 31316
subst 31186 31312 31305 31313 31317
subst 31186 31305 1920 31311 31318
subst 31186 1920 31183 31304 31319
mp 31184 31185 31320
intro 31321
mp 1936 31182 31322
intro 31323
mp 31181 3459 31324
intro 31325
gen 31326
mp 31157 31173 31327
intro 31328
dne 31329
intro 31330
gen 31331
gen 31332
gen 31333
mp 1943 31142 31334
intro 31335
imp 3357 1830
+ 1868 1
= 31338 283
imp 31339 89
imp 1877 31340
imp 31341 89
imp 31342 89
all 31343
imp 31344 89
imp 511 31345
imp 31346 89
imp 31337 31347
imp 31348 89
imp 31239 1841
imp 31349 31350
imp 511 31351
imp 31266 1882
imp 31254 31353
imp 13302 31354
all 31355
imp 31293 89
imp 574 31357
imp 31358 89
imp 31292 31359
imp 31280 31360
imp 641 31361
all 31362
all 31363
spec 1910 117 3459
spec 31364 17 31365
spec 31356 5 31366
spec 31352 1 31367
= 0 17
imp 31369 89
spec 9263 17 9264
mp 31117 31371 31121
subst 196 0 17 3459 10894
mp 1830 3459 31373
intro 31374
mp 31370 31372 31375
mp 641 31368 31376
mp 1848 31377 3459
mp 1904 31378 3459
mp 1817 3459 3459
intro 31380
intro 31381
mp 1819 31379 31382
intro 31383
dne 31384
mp 1817 3459 31385
intro 31386
= 594 1
mp 1892 3459 3459
intro 31389
intro 31390
mp 1903 3459 31391
intro 31392
dne 31393
mp 1830 31394 3459
= 594 13
= 500 1
* 0 5
spec 49 5 3459
= 500 11973
refl 69
law 31401
subst 31400 17 0 3459 31402
subst 31397 31398 0 31399 31403
refl 1816
law 31405
subst 31396 69 0 31404 31406
subst 31388 2 1 20501 31407
subst 31388 1 117 31395 31408
mp 1817 3459 31409
intro 31410
mp 12868 31387 31411
intro 31412
dne 31413
intro 31414
intro 31415
gen 31416
gen 31417
gen 31418
gen 31419
mp 1917 31336 31420
intro 31421
mp 1845 3459 3459
intro 31423
intro 31424
mp 1847 3459 31425
intro 31426
dne 31427
mp 641 31428 3459
= 594 132
imp 31430 89
imp 3363 31431
imp 31432 89
= 3364 283
imp 31434 89
all 31435
imp 31436 89
imp 31437 89
imp 3363 31438
imp 31439 89
imp 1867 31435
imp 31441 89
+ 22355 1
= 31443 260
imp 31444 89
imp 9296 31445
imp 31446 89
= 5 17
imp 31448 89
imp 18454 31449
+ 1868 5
= 31451 283
imp 31452 89
imp 659 31453
imp 31454 89
= 255 260
imp 31456 89
all 31457
imp 31458 89
+ 22355 17
= 31460 260
imp 31461 89
imp 31459 31462
imp 31463 89
+ 1695 1
= 31465 260
imp 31466 89
imp 9296 31467
imp 31468 89
imp 31469 18253
imp 31464 31470
+ 22432 117
= 31472 267
imp 31473 89
imp 9740 31474
imp 31475 89
+ 14963 1
= 31477 267
imp 31478 89
imp 2889 31479
imp 31480 89
imp 19056 19031
imp 31482 89
imp 31481 31483
imp 31476 31484
all 31485
+ 22533 17
= 31487 295
imp 31488 89
imp 9105 31489
imp 31490 89
+ 2622 1
= 31492 295
imp 31493 89
imp 8360 31494
imp 31495 89
imp 31496 19084
imp 31491 31497
all 31498
all 31499
= 255 293
imp 31501 89
all 31502
imp 31503 89
+ 22632 17
= 31505 293
imp 31506 89
imp 31504 31507
imp 31508 89
+ 296 1
= 31510 293
imp 31511 89
imp 10061 31512
imp 31513 89
imp 31514 1465
imp 31509 31515
all 31516
all 31517
all 31518
= 1869 889
imp 31520 89
imp 1867 31521
imp 31522 89
= 1878 889
imp 31524 89
imp 1877 31525
imp 31526 89
imp 31527 1465
imp 31523 31528
all 31529
all 31530
all 31531
all 31532
spec 1889 283 3459
spec 31533 132 31534
spec 31519 117 31535
spec 31500 5 31536
spec 31486 1 31537
spec 31471 17 31538
mp 31455 31539 3459
mp 31442 31540 3459
mp 31448 3459 3459
intro 31542
intro 31543
mp 31450 31541 31544
intro 31545
dne 31546
subst 31447 5 17 31547 3459
intro 31548
mp 1867 3459 3459
mp 31434 31550 3459
intro 31551
mp 31442 31549 31552
mp 1873 3459 31553
intro 31554
gen 31555
mp 31436 3459 31556
intro 31557
dne 31558
intro 31559
mp 31437 3459 3459
intro 31561
intro 31562
mp 31439 3459 31563
intro 31564
dne 31565
mp 31437 31560 31566
intro 31567
mp 3363 3459 3459
intro 31569
intro 31570
mp 31439 3459 31571
intro 31572
dne 31573
mp 3363 31568 31574
intro 31575
= 5 132
imp 3357 31577
imp 511 31440
imp 31579 89
imp 31578 31580
mp 31579 3459 3459
intro 31582
intro 31583
mp 31581 3459 31584
intro 31585
dne 31586
mp 511 31587 3459
mp 31440 31576 31588
intro 31589
mp 1838 3459 3459
intro 31591
intro 31592
mp 1840 3459 31593
intro 31594
dne 31595
mp 1838 31590 31596
intro 31597
mp 1836 3459 3459
intro 31599
intro 31600
mp 1840 3459 31601
intro 31602
dne 31603
mp 1836 31598 31604
intro 31605
mp 1841 31606 3459
mp 31433 3459 31607
intro 31608
gen 31609
mp 1843 31429 31610
intro 31611
dne 31612
intro 31613
intro 31614
intro 31615
gen 31616
gen 31617
gen 31618
gen 31619
mp 1911 31422 31620
intro 31621
= 283 198
imp 31623 89
all 31624
spec 489 132 3459
spec 31111 132 31112
mp 31105 31627 31122
intro 31550
intro 31629
mp 1872 3459 31630
intro 31631
dne 31632
mp 1867 31628 31633
mp 13302 31626 31634
imp 1461 89
imp 19030 31636
imp 31637 89
= 708 6
imp 31639 89
all 31640
imp 31641 89
* 198 132
+ 31643 117
= 31644 260
imp 31645 89
imp 31642 31646
imp 31647 89
* 198 17
+ 31649 5
= 31650 260
imp 31651 89
imp 178 31652
imp 31653 89
= 118 283
imp 31655 89
all 31656
imp 31657 89
= 8 260
imp 31659 89
all 31660
imp 31661 89
= 283 1
imp 31662 31663
imp 11490 31664
spec 219 132 3459
spec 31665 17 31666
= 255 173
imp 31668 89
all 31669
imp 31670 89
* 6 117
+ 31672 17
= 31673 267
+ 58 132
= 31675 267
imp 31676 515
imp 31674 31677
imp 31671 31678
= 708 254
imp 31680 89
all 31681
imp 31682 89
* 173 5
+ 31684 117
= 31685 295
* 173 1
+ 31687 283
= 31688 295
imp 31689 209
imp 31686 31690
imp 31683 31691
all 31692
= 956 707
imp 31694 89
all 31695
imp 31696 89
* 254 5
+ 31698 132
= 31699 293
= 733 293
imp 31701 209
imp 31700 31702
imp 31697 31703
all 31704
all 31705
= 715 889
= 718 889
imp 31708 209
imp 31707 31709
imp 713 31710
all 31711
all 31712
all 31713
= 715 896
= 718 896
imp 31716 209
imp 31715 31717
imp 713 31718
all 31719
all 31720
all 31721
all 31722
spec 727 260 3459
spec 31723 1 31724
spec 31714 5 31725
spec 31706 117 31726
spec 31693 17 31727
spec 31679 132 31728
mp 178 31729 3459
mp 31651 31730 3459
mp 31645 31731 3459
mp 16949 31667 31732
= 956 173
imp 31734 89
all 31735
imp 31736 89
* 6 283
+ 31738 132
= 31739 267
+ 58 17
= 31741 267
imp 31742 31662
imp 31740 31743
imp 31737 31744
+ 31684 283
= 31746 295
+ 31687 117
= 31748 295
imp 31749 209
imp 31747 31750
imp 11898 31751
all 31752
= 1424 707
imp 31754 89
all 31755
imp 31756 89
+ 31698 260
= 31758 293
imp 31759 31702
imp 31757 31760
all 31761
all 31762
spec 31714 117 31725
spec 31763 5 31764
spec 31753 132 31765
spec 31745 17 31766
mp 31642 31767 3459
mp 31645 31768 3459
mp 31651 31769 3459
mp 31658 31733 31770
mp 19030 3459 31771
+ 31643 5
= 31644 31773
= 19709 42
imp 31775 19030
= 4425 13
imp 31777 19056
all 31778
spec 46 117 3459
spec 31779 5 31780
spec 31776 31643 31781
= 31739 1
= 31673 31741
subst 3376 132 17 31771 9252
refl 31650
law 31786
subst 31784 17 132 31785 31787
= 1 31673
subst 31789 31650 260 3459 31787
subst 9731 31650 31773 31788 31790
subst 31783 260 31773 31791 3459
mp 31774 31782 31792
mp 1461 31772 31793
intro 31794
intro 31795
mp 31651 3459 3459
intro 31797
intro 31798
mp 31653 3459 31799
intro 31800
dne 31801
mp 31651 31796 31802
intro 31803
mp 178 3459 3459
intro 31805
intro 31806
mp 31653 3459 31807
intro 31808
dne 31809
mp 178 31804 31810
intro 31811
+ 1996 17
= 31813 267
imp 31814 89
imp 1611 31815
imp 31816 89
subst 31817 283 198 3459 3459
mp 31654 31812 31818
intro 31819
mp 31645 3459 3459
intro 31821
intro 31822
mp 31647 3459 31823
intro 31824
dne 31825
mp 31645 31820 31826
intro 31827
mp 31642 3459 3459
intro 31829
intro 31830
mp 31647 3459 31831
intro 31832
dne 31833
mp 31642 31828 31834
intro 31835
+ 20927 132
= 31837 267
imp 31838 89
imp 7724 31839
imp 31840 89
subst 31841 283 198 3459 3459
mp 31648 31836 31842
mp 31638 3459 31843
intro 31844
gen 31845
mp 31625 31635 31846
intro 31847
dne 31848
intro 31849
intro 31850
gen 31851
gen 31852
gen 31853
gen 31854
gen 31855
gen 31856
mp 1890 31622 31857
intro 31858
= 1816 132
imp 31860 89
imp 574 31861
imp 31862 89
imp 31863 89
all 31864
imp 31865 89
imp 31866 89
all 31867
imp 31868 89
imp 382 31869
spec 1828 5 3459
spec 31870 1 31871
spec 9263 1 9264
mp 102 31873 17437
subst 196 0 1 3459 10894
mp 196 3459 31875
intro 31876
mp 9261 31874 31877
mp 382 31872 31878
imp 31157 89
imp 3357 196
imp 1882 89
all 31882
imp 31883 89
imp 511 31884
imp 31885 89
imp 31881 31886
imp 31887 89
imp 31888 89
all 31889
imp 31890 89
spec 31889 5 3459
imp 1841 31349
imp 1882 31254
all 31894
imp 31359 31280
all 31896
all 31897
spec 1852 117 3459
spec 31898 17 31899
spec 31895 5 31900
spec 31893 1 31901
mp 1820 31902 3459
mp 1848 31892 31903
intro 31904
mp 31891 3459 31905
intro 31906
gen 31907
mp 1822 3459 31908
intro 31909
dne 31910
mp 31880 3459 31911
intro 31912
gen 31913
mp 1825 31879 31914
intro 31915
dne 31916
mp 1861 3459 31917
intro 31918
= 0 0
imp 196 31920
+ 19278 1
= 31922 17
imp 31923 89
imp 530 31924
imp 31925 89
imp 31926 89
all 31927
imp 31928 89
imp 382 31929
imp 31930 89
imp 31921 31931
imp 31932 89
spec 1859 0 3459
intro 10894
mp 31921 3459 31935
imp 382 9261
spec 194 0 3459
spec 31937 1 31938
mp 382 31939 3459
subst 15636 1 0 3459 15706
mp 9260 31940 31941
intro 31942
dne 31943
intro 31944
mp 31930 31936 31945
intro 31946
mp 31933 31934 31947
intro 31948
mp 1861 3459 31949
intro 31950
mp 197 31919 31951
intro 31952
dne 31953
gen 31954
gen 31955
mp 1863 31859 31956
intro 31957
spec 31937 17 31938
= 238 173
imp 31960 89
all 31961
imp 31962 89
imp 191 382
imp 31963 31964
spec 16954 198 16955
spec 31965 17 31966
spec 31118 1 31119
mp 102 31968 17437
mp 373 31967 31969
mp 574 3459 3459
intro 31971
intro 31972
mp 1819 3459 31973
intro 31974
dne 31975
mp 574 31970 31976
mp 641 31959 31977
subst 1891 17 0 3459 12967
mp 31369 31978 31979
intro 31980
dne 31981
intro 31982
mp 1832 3459 31983
spec 1842 1 3459
mp 1820 31985 3459
intro 31986
intro 31987
mp 1845 31984 31988
intro 31989
intro 31990
gen 31991
gen 31992
gen 31993
gen 31994
mp 1853 31958 31995
intro 31996
spec 489 1 3459
mp 382 31998 3459
imp 31151 89
all 32000
imp 32001 89
imp 31164 89
all 32003
imp 32004 89
subst 1918 5 198 3459 10887
= 7 173
imp 32007 89
all 32008
imp 32009 89
+ 31687 5
= 32011 132
imp 32012 89
all 32013
imp 32014 89
imp 32015 89
imp 32010 32016
imp 32017 89
imp 32018 89
all 32019
spec 452 1 3459
spec 451 17 32021
= 7 707
imp 32023 89
all 32024
imp 32025 89
+ 31698 1
= 32027 283
imp 32028 89
imp 32026 32029
imp 32030 89
imp 32031 89
all 32032
imp 32033 89
imp 32034 89
all 32035
imp 32036 89
= 7 709
imp 32038 89
all 32039
imp 32040 89
+ 714 1
= 32042 260
imp 32043 89
imp 32041 32044
imp 32045 89
imp 32046 89
all 32047
imp 32048 89
imp 32049 89
all 32050
imp 32051 89
spec 32050 1 3459
imp 732 32013
imp 32054 89
spec 32032 5 3459
mp 732 3459 3459
mp 32012 32057 3459
intro 32058
mp 32055 32056 32059
intro 32060
mp 32034 32053 32061
intro 32062
mp 32052 3459 32063
intro 32064
gen 32065
mp 32014 3459 32066
intro 32067
dne 32068
intro 32069
mp 32015 3459 3459
intro 32071
intro 32072
mp 32017 3459 32073
intro 32074
dne 32075
mp 32015 32070 32076
intro 32077
mp 32010 3459 3459
intro 32079
intro 32080
mp 32017 3459 32081
intro 32082
dne 32083
mp 32010 32078 32084
intro 32085
mp 32018 32086 3459
mp 32037 3459 32087
intro 32088
gen 32089
mp 32020 32022 32090
intro 32091
dne 32092
subst 32005 198 5 32006 32093
mp 32002 3459 32094
intro 32095
gen 32096
mp 201 31999 32097
intro 32098
dne 32099
intro 32100
gen 32101
gen 32102
mp 1829 31997 32103
intro 32104
= 30781 31016
imp 32106 89
all 32107
imp 32108 89
imp 32109 89
all 32110
imp 32111 89
+ 132 2624
= 30790 32113
imp 32114 89
all 32115
imp 32116 89
imp 32117 89
all 32118
imp 32119 89
+ 283 2622
= 32121 32113
imp 32122 89
all 32123
imp 32124 89
imp 32125 89
all 32126
+ 267 296
+ 283 8361
= 32128 32129
imp 32130 89
all 32131
imp 32132 89
imp 32133 89
all 32134
imp 32135 89
+ 295 8436
+ 260 2497
= 32137 32138
imp 32139 89
all 32140
imp 32141 89
imp 32142 89
all 32143
imp 32144 89
* 295 138
+ 267 32146
= 32147 32129
imp 32148 89
all 32149
imp 32150 89
spec 32143 140 3459
* 267 140
+ 260 32153
* 267 25
+ 132 32155
= 32154 32156
spec 32149 25 3459
= 32147 1
+ 30815 2622
+ 267 26350
+ 32161 16037
= 32162 1
+ 283 24789
+ 32164 2622
+ 260 22632
+ 32166 16037
= 32167 1
+ 32121 24789
+ 260 16037
+ 32170 22632
= 32171 1
+ 32113 24789
+ 283 296
+ 32174 22632
= 32175 1
+ 17792 132
+ 16442 32177
* 295 140
+ 283 32179
= 1 32180
= 32180 1
+ 16442 17792
+ 132 32183
+ 17536 17800
+ 283 32185
= 32186 1
+ 132 17792
+ 16442 32188
+ 283 17800
+ 17536 32190
+ 17536 1
= 32191 32192
spec 24174 17792 24175
refl 32189
law 32195
subst 32193 32188 32177 32194 32196
+ 283 32192
+ 17536 11474
= 32198 32199
spec 24347 16442 24348
spec 32200 17792 32201
subst 32187 32189 32178 32197 32202
= 32180 11474
= 32179 1
* 267 42
* 295 1778
= 32207 1
+ 2624 24789
+ 296 22632
= 32210 1
+ 16442 24789
+ 17536 22632
= 32213 32192
spec 25890 17 25891
refl 32212
law 32216
subst 32214 24789 17792 32215 32217
+ 1 22632
= 32210 32219
spec 25890 1 25891
refl 32209
law 32222
subst 32220 2624 16442 32221 32223
subst 32211 32212 32183 32218 32224
* 295 8
+ 296 8361
= 32226 32227
* 293 8
+ 8436 2497
= 32229 32230
all 32231
spec 74 267 3459
spec 32232 1 32233
spec 32228 17 32234
subst 32208 32209 32183 32225 32235
= 32179 8361
spec 29813 1 29814
refl 32155
law 32239
subst 32237 25 42 32238 32240
subst 32205 32206 32183 32236 32241
refl 32156
law 32243
subst 32204 32155 32183 32242 32244
subst 32182 32184 32178 32203 32245
subst 32181 32156 32178 32246 32244
+ 16442 132
+ 32248 17792
+ 17536 283
+ 32250 17800
= 32251 1
+ 32250 1
= 32253 32199
+ 294 5
+ 32255 1
+ 294 8
= 32256 32257
all 32258
spec 23 16442 3459
spec 32259 132 32260
spec 32254 17792 32261
subst 32252 32189 32178 32197 32262
+ 32248 24789
+ 32250 22632
= 32265 32253
refl 32264
law 32267
subst 32266 24789 17792 32215 32268
= 32175 32219
= 32174 1
+ 132 16442
spec 24174 16442 24175
= 32174 11474
refl 32113
law 32275
subst 32274 2624 16442 32221 32276
subst 32271 32272 32248 32273 32277
refl 32173
law 32279
subst 32270 32113 32248 32278 32280
subst 32176 32264 32249 32269 32281
subst 32176 32249 32178 32263 32282
subst 32176 32178 32156 32247 32283
= 32171 32219
refl 32169
law 32286
subst 32285 32121 32113 3459 32287
subst 32172 32173 32156 32284 32288
+ 17792 283
+ 17518 32290
= 1 32171
+ 17518 283
+ 32293 17792
* 17 295
+ 32295 260
+ 32296 17800
= 32297 1
+ 283 17792
+ 17518 32299
+ 260 17800
+ 32295 32301
+ 32295 1
= 32302 32303
spec 22135 17792 22136
refl 32300
law 32306
subst 32304 32299 32290 32305 32307
+ 32296 1
+ 32295 2941
= 32309 32310
+ 23249 5
+ 32312 1
+ 23249 8
= 32313 32314
all 32315
spec 23 17518 3459
spec 32316 283 32317
spec 32311 17792 32318
subst 32298 32300 32291 32308 32319
+ 32293 24789
+ 32296 22632
= 32322 32309
refl 32321
law 32324
subst 32323 24789 17792 32215 32325
= 32170 1
+ 283 17518
spec 22135 17518 22136
= 32170 2941
spec 25890 5 25891
refl 32121
law 32332
subst 32330 2622 17518 32331 32333
subst 32327 32328 32293 32329 32334
subst 32285 32121 32293 32335 32287
subst 32172 32321 32294 32326 32336
subst 32172 32294 32291 32320 32337
subst 32292 32169 32291 32338 32287
+ 32290 17518
+ 17800 260
+ 32341 32295
= 32342 1
+ 17792 32293
+ 17800 32303
+ 17800 1
+ 32295 32346
= 32345 32347
+ 23186 8
+ 23186 1
+ 5 32350
= 32349 32351
all 32352
spec 34 17792 3459
spec 32353 17518 32354
spec 32348 283 32355
+ 17792 32328
+ 260 32295
+ 17800 32358
= 32359 32346
refl 32357
law 32361
subst 32360 32328 32293 32329 32362
+ 32341 1
+ 17800 2941
= 32364 32365
+ 23186 5
+ 32367 1
= 32368 32349
all 32369
spec 23 17792 3459
spec 32370 283 32371
spec 32366 17518 32372
subst 32343 32357 32344 32363 32373
subst 32343 32344 32291 32356 32374
+ 32290 2622
+ 32341 16037
= 32377 32364
refl 32376
law 32379
subst 32378 2622 17518 32331 32380
+ 1 16037
= 32167 32382
= 32166 1
= 32166 2941
refl 32164
law 32386
subst 32385 24789 17792 32215 32387
subst 32384 32299 32290 32305 32388
refl 32165
law 32390
subst 32383 32164 32290 32389 32391
subst 32168 32376 32340 32381 32392
subst 32168 32340 32291 32375 32393
subst 32168 32291 32169 32339 32394
subst 32168 32169 32156 32289 32395
= 32162 32382
refl 32160
law 32398
subst 32397 30815 32164 3459 32399
subst 32163 32165 32156 32396 32400
+ 15840 260
+ 17518 32402
= 1 32162
+ 32402 17518
+ 15938 267
+ 32406 32295
= 32407 1
+ 17518 260
+ 15840 32409
+ 15938 32303
+ 15938 1
+ 32295 32412
= 32411 32413
+ 1026 8
+ 1026 1
+ 5 32416
= 32415 32417
all 32418
spec 34 15840 3459
spec 32419 17518 32420
spec 32414 260 32421
+ 260 17518
+ 15840 32423
+ 267 32295
+ 15938 32425
= 32426 32412
spec 27077 17518 27078
refl 32424
law 32429
subst 32427 32423 32409 32428 32430
+ 32406 1
+ 15938 8243
= 32432 32433
+ 1026 5
+ 32435 1
= 32436 32415
all 32437
spec 23 15840 3459
spec 32438 260 32439
spec 32434 17518 32440
subst 32408 32424 32410 32431 32441
subst 32408 32410 32403 32422 32442
+ 32402 2622
+ 32406 16037
= 32445 32432
refl 32444
law 32447
subst 32446 2622 17518 32331 32448
= 32161 1
+ 260 15840
spec 27077 15840 27078
= 32161 8243
spec 25890 117 25891
refl 30815
law 32455
subst 32453 24784 15840 32454 32456
subst 32450 32451 32402 32452 32457
subst 32397 30815 32402 32458 32399
subst 32163 32444 32405 32449 32459
subst 32163 32405 32403 32443 32460
subst 32404 32160 32403 32461 32399
+ 17518 15840
+ 260 32463
+ 32295 15938
+ 267 32465
= 32466 1
+ 17518 32451
+ 267 15938
+ 32295 32469
= 32470 32303
refl 32468
law 32472
subst 32471 32451 32402 32452 32473
+ 267 32303
+ 32295 8243
= 32475 32476
spec 27005 17518 27006
spec 32477 15840 32478
subst 32467 32468 32403 32474 32479
= 32147 8243
= 32146 1
* 267 1778
* 295 1694
= 32484 1
+ 2622 24784
+ 16037 26350
= 32487 1
+ 17518 24784
+ 32295 26350
= 32490 32303
refl 32489
law 32492
subst 32491 24784 15840 32454 32493
+ 1 26350
= 32487 32495
refl 32486
law 32497
subst 32496 2622 17518 32331 32498
subst 32488 32489 32463 32494 32499
* 295 25
+ 16037 8361
= 32501 32502
spec 32232 5 32233
spec 32503 117 32504
subst 32485 32486 32463 32500 32505
= 32146 8361
spec 20487 5 20488
refl 32153
law 32509
subst 32507 140 1778 32508 32510
subst 32482 32483 32463 32506 32511
refl 32154
law 32513
subst 32481 32153 32463 32512 32514
subst 32159 32464 32403 32480 32515
subst 32159 32403 32160 32462 32516
subst 32159 32160 32156 32401 32517
mp 32157 32158 32518
intro 32519
mp 32151 32152 32520
intro 32521
mp 32145 3459 32522
intro 32523
gen 32524
mp 32124 3459 32525
intro 32526
dne 32527
mp 32136 3459 32528
intro 32529
gen 32530
mp 32127 3459 32531
intro 32532
dne 32533
mp 32120 3459 32534
intro 32535
gen 32536
mp 1710 3459 32537
intro 32538
dne 32539
mp 32112 3459 32540
intro 32541
gen 32542
mp 1713 3459 32543
intro 32544
dne 32545
intro 32546
intro 32547
gen 32548
gen 32549
gen 32550
gen 32551
mp 1815 32105 32552
intro 32553
imp 417 1462
imp 126 32555
spec 219 5 3459
spec 32556 1 32557
= 255 20604
imp 32559 89
all 32560
imp 32561 89
imp 32562 126
imp 1809 32563
+ 5 283
= 174 32565
imp 32566 89
all 32567
imp 32568 89
imp 32569 113
imp 31031 32570
all 32571
spec 1786 17 3459
spec 32572 5 32573
spec 32564 1 32574
mp 1729 32575 3459
= 118 1778
imp 32577 89
all 32578
imp 32579 89
= 255 132
imp 32581 89
all 32582
imp 32583 89
imp 769 1611
imp 32584 32585
spec 9289 17 9290
spec 32586 42 32587
mp 871 32588 3459
spec 32578 1 3459
mp 22155 32590 32238
intro 32591
mp 32580 32589 32592
mp 1782 32576 32593
mp 113 32558 32594
= 7 1697
imp 32596 89
all 32597
imp 32598 89
= 174 20604
imp 32600 89
all 32601
imp 32602 89
imp 32603 113
imp 1802 32604
spec 32572 1 32573
spec 32605 5 32606
+ 17 1695
+ 132 1250
= 32608 32609
imp 32610 89
all 32611
imp 32612 89
imp 32613 89
all 32614
imp 32615 89
imp 1809 32616
= 14964 31016
imp 32618 89
all 32619
imp 32620 89
imp 32621 89
all 32622
imp 32623 89
imp 31031 32624
all 32625
spec 1741 17 3459
spec 32626 5 32627
spec 32617 1 32628
mp 1729 32629 3459
mp 1738 32607 32630
= 118 1697
imp 32632 89
all 32633
imp 32634 89
imp 769 191
imp 3363 32636
+ 5 17
imp 113 1611
imp 1093 32639
all 32640
spec 130 198 3459
spec 32641 17 32642
spec 32637 32638 32643
mp 574 32644 3459
= 18 32638
spec 32633 5 3459
spec 29813 5 29814
mp 32646 32647 32648
intro 32649
mp 32635 32645 32650
mp 32599 32631 32651
mp 209 32595 32652
intro 32653
intro 32654
intro 32655
gen 32656
gen 32657
gen 32658
mp 1793 32554 32659
intro 32660
+ 1778 1
= 32662 17
imp 32663 89
all 32664
imp 32665 89
= 255 1694
imp 32667 89
all 32668
imp 32669 89
+ 1694 1
= 32671 5
imp 32672 89
all 32673
imp 32674 89
imp 32675 1611
imp 32670 32676
spec 9289 42 9290
spec 32677 5 32678
mp 1782 32679 3459
imp 191 32675
imp 1802 32681
+ 19764 1
= 32683 5
imp 32684 89
all 32685
imp 32686 89
imp 191 32687
imp 31031 32688
all 32689
spec 1776 17 3459
spec 32690 1 32691
spec 32682 5 32692
mp 1738 32693 32630
imp 425 574
spec 705 5 3459
spec 32695 1 32696
mp 205 32697 3459
mp 530 32694 32698
mp 32666 32680 32699
mp 9271 9272 32700
intro 32701
dne 32702
intro 32703
intro 32704
gen 32705
gen 32706
gen 32707
mp 1787 32661 32708
intro 32709
= 25 173
imp 32711 89
all 32712
imp 32713 89
imp 1611 126
imp 19314 32715
imp 113 769
imp 3017 32717
all 32718
spec 130 5 3459
spec 32719 6 32720
spec 32716 1 32721
spec 107 5 3459
mp 32714 32722 32723
mp 191 32724 3459
= 30868 17
imp 32726 89
all 32727
imp 32728 89
= 164 17
imp 32730 89
all 32731
imp 32732 89
= 30868 140
imp 32734 89
all 32735
imp 32736 89
+ 132 283
+ 32738 1
= 32739 138
imp 32740 89
all 32741
imp 32742 89
= 139 5
imp 32744 89
all 32745
imp 32746 89
= 32739 5
imp 32748 89
all 32749
imp 32750 89
imp 32747 32751
imp 32743 32752
+ 283 260
+ 32754 1
= 32755 17
imp 32756 89
all 32757
imp 32758 89
= 32755 5
imp 32760 89
all 32761
imp 32762 89
imp 113 32763
imp 32759 32764
all 32765
spec 130 1697 3459
spec 32766 25 32767
spec 32753 5 32768
= 118 117
imp 32770 89
all 32771
imp 32772 89
= 32739 7653
imp 32774 89
all 32775
imp 32776 89
imp 16412 32777
imp 16408 32778
= 11474 283
imp 32780 89
all 32781
imp 32782 89
+ 283 17
+ 32784 1
= 32785 623
imp 32786 89
all 32787
imp 32788 89
imp 113 32789
imp 32783 32790
all 32791
+ 260 17
+ 32793 1
= 32794 140
imp 32795 89
all 32796
imp 32797 89
imp 113 32798
imp 11786 32799
all 32800
all 32801
spec 149 17 3459
spec 32802 17 32803
spec 32792 117 32804
spec 32779 1 32805
spec 97 17 3459
mp 32773 32806 32807
= 1250 5
imp 32809 89
all 32810
imp 32811 89
imp 197 16412
imp 32812 32813
spec 1656 117 3459
spec 32814 1 32815
+ 138 1250
= 1706 32817
imp 32818 89
all 32819
imp 32820 89
imp 32821 89
all 32822
imp 32823 89
imp 32824 2248
imp 2248 32824
imp 32826 89
imp 32825 32827
+ 32784 13538
= 30781 32829
imp 32830 89
all 32831
imp 32832 89
imp 32833 89
all 32834
imp 32835 89
imp 32836 32812
imp 32812 32836
imp 32838 89
imp 32837 32839
imp 32840 89
+ 117 2622
+ 1751 2624
= 32842 32843
imp 32844 89
all 32845
imp 32846 89
imp 32847 89
all 32848
imp 32849 89
= 13538 5
imp 32851 89
all 32852
imp 32853 89
imp 32850 32854
imp 32854 32850
imp 32856 89
imp 32855 32857
imp 32858 89
all 32859
spec 1766 117 3459
spec 32860 17 32861
spec 32841 1 32862
mp 32825 3459 3459
intro 32864
intro 32865
mp 32828 32863 32866
intro 32867
dne 32868
= 30781 14965
imp 32870 89
all 32871
imp 32872 89
imp 32873 89
all 32874
imp 32875 89
= 1 140
refl 25
law 32878
subst 32877 25 5 3459 32879
subst 32876 5 25 32880 3459
mp 32824 32869 32881
mp 2248 32816 32882
mp 197 32883 3459
mp 769 32808 32884
mp 32737 32769 32885
= 140 1
imp 32887 32747
spec 115 25 3459
spec 32888 5 32889
mp 110 32890 3459
mp 32733 32886 32891
intro 32892
imp 7682 19031
spec 194 17 3459
spec 32894 5 32895
mp 1093 32896 3459
+ 17 0
= 31193 1
= 31193 118
refl 32898
law 32901
subst 32900 0 1 31941 32902
subst 32899 25 5 3459 32903
= 1 31193
add0 17
law 32906
subst 32905 32898 17 32907 32902
subst 18454 32898 5 32904 32908
mp 37 32897 32909
intro 32910
mp 197 32893 32911
mp 32729 3459 32912
intro 32913
gen 32914
mp 112 32725 32915
intro 32916
dne 32917
intro 32918
intro 32919
gen 32920
gen 32921
gen 32922
mp 1777 32710 32923
intro 32924
+ 0 1721
= 1730 32926
imp 32927 89
all 32928
imp 32929 89
imp 32930 89
all 32931
imp 32932 89
+ 0 1250
= 32608 32934
imp 32935 89
all 32936
imp 32937 89
imp 32938 89
all 32939
imp 32940 89
imp 32941 2248
spec 1692 17 3459
spec 32942 1 32943
+ 1751 1388
+ 31193 1721
= 32945 32946
imp 32947 89
all 32948
imp 32949 89
imp 32950 89
all 32951
imp 32952 89
+ 1697 1695
+ 32898 1250
= 32954 32955
imp 32956 89
all 32957
imp 32958 89
imp 32959 89
all 32960
imp 32961 89
= 1794 32934
imp 32963 89
all 32964
imp 32965 89
imp 32966 89
all 32967
imp 32968 89
imp 32962 32969
+ 1694 14963
+ 1697 13538
= 32971 32972
imp 32973 89
all 32974
imp 32975 89
imp 32976 89
all 32977
imp 32978 89
imp 32979 31023
all 32980
+ 1694 2622
+ 1697 2624
= 32982 32983
imp 32984 89
all 32985
imp 32986 89
imp 32987 89
all 32988
imp 32989 89
+ 132 2622
+ 117 2624
= 32991 32992
imp 32993 89
all 32994
imp 32995 89
imp 32996 89
all 32997
imp 32998 89
imp 32990 32999
all 33000
all 33001
spec 1718 17 3459
spec 33002 1 33003
spec 32981 0 33004
spec 32970 5 33005
+ 30828 1695
= 33007 1795
imp 33008 89
all 33009
imp 33010 89
imp 33011 89
all 33012
imp 33013 89
+ 5 0
= 1 32898
add0 5
law 33017
refl 33015
law 33019
subst 33016 33015 5 33018 33020
refl 8
law 33022
spec 32617 8 32628
mp 1759 33024 3459
subst 32616 8 8 33023 33025
subst 33014 5 33015 33021 33026
mp 32953 33006 33027
mp 32933 32944 33028
intro 33029
mp 1760 3459 33030
= 32945 1731
imp 33032 89
all 33033
imp 33034 89
imp 33035 89
all 33036
imp 33037 89
+ 30828 1250
= 32608 33039
imp 33040 89
all 33041
imp 33042 89
imp 33043 89
all 33044
imp 33045 89
imp 33014 33046
spec 32626 8 32627
spec 33047 5 33048
+ 132 0
+ 33050 1250
= 32608 33051
imp 33052 89
all 33053
imp 33054 89
imp 33055 89
all 33056
imp 33057 89
imp 32969 32962
imp 31023 32979
all 33060
imp 32999 32990
all 33062
all 33063
spec 1746 17 3459
spec 33064 1 33065
spec 33061 0 33066
spec 33059 5 33067
imp 2248 32941
spec 1749 17 3459
spec 33069 1 33070
mp 1671 33071 3459
mp 32933 33068 33072
subst 33058 8 8 33023 33073
subst 33014 33015 5 33018 33074
mp 33038 33049 33075
intro 33076
mp 1761 33031 33077
intro 33078
gen 33079
gen 33080
gen 33081
mp 1767 32925 33082
intro 33083
= 1720 32926
imp 33085 89
all 33086
imp 33087 89
imp 33088 89
all 33089
imp 33090 89
+ 17 31189
= 33092 1683
imp 33093 89
all 33094
imp 33095 89
spec 33089 0 3459
= 19271 2650
spec 33094 1 3459
= 33092 1
= 153 1
+ 0 153
= 1 33102
= 33102 1
+ 0 11973
spec 3 11973 3459
= 33102 2
refl 2650
law 33108
subst 33107 70 11973 29115 33109
subst 33104 33105 11973 33106 33110
subst 33103 2650 11973 33111 33109
subst 33101 11973 2650 33112 29115
= 1 153
refl 70
law 33115
subst 33114 70 5 3459 33116
subst 1462 70 2650 33113 33117
= 33092 25
refl 19271
law 33120
subst 33119 19270 0 28734 33121
subst 33100 33015 5 33018 33122
subst 33100 5 2650 33118 33123
mp 33098 33099 33124
intro 33125
mp 33096 33097 33126
intro 33127
mp 33091 3459 33128
intro 33129
gen 33130
mp 1652 3459 33131
intro 33132
dne 33133
intro 33134
gen 33135
gen 33136
mp 1750 33084 33137
intro 33138
+ 2621 14963
+ 30859 13538
= 33140 33141
imp 33142 89
all 33143
imp 33144 89
imp 33145 89
all 33146
imp 33147 89
+ 20830 2622
+ 32738 2624
= 33149 33150
imp 33151 89
all 33152
imp 33153 89
imp 33154 89
all 33155
imp 33156 89
= 30923 33141
imp 33158 89
all 33159
imp 33160 89
spec 33155 5 3459
spec 33159 1 3459
= 30923 1
= 1 30879
= 30879 1
subst 33166 30858 30831 30878 30883
subst 33165 1698 30831 33167 30882
subst 30834 30831 1698 33168 30856
subst 30938 1706 1707 3459 30946
subst 30825 30807 1698 33169 33170
= 1 30824
subst 33172 30806 30894 30948 30946
subst 33164 30896 30894 30922 30928
subst 33164 30894 30806 33173 33174
subst 33164 30806 1698 33171 33175
mp 1699 33163 33176
intro 33177
mp 33161 33162 33178
intro 33179
mp 33157 3459 33180
intro 33181
gen 33182
mp 1710 3459 33183
intro 33184
dne 33185
mp 33148 3459 33186
intro 33187
gen 33188
mp 1713 3459 33189
intro 33190
dne 33191
intro 33192
gen 33193
gen 33194
gen 33195
gen 33196
mp 1747 33139 33197
intro 33198
= 1794 32609
imp 33200 89
all 33201
imp 33202 89
imp 33203 89
all 33204
imp 33205 89
+ 283 13538
= 30810 33207
imp 33208 89
all 33209
imp 33210 89
imp 33211 89
all 33212
imp 33213 89
spec 33212 1 3459
= 1722 1720
spec 33201 5 3459
+ 132 3094
= 1 33218
refl 1720
law 33220
subst 33219 1720 1722 3459 33221
mp 33216 33217 33222
intro 33223
mp 33203 33215 33224
intro 33225
mp 33214 3459 33226
intro 33227
gen 33228
mp 1725 3459 33229
intro 33230
dne 33231
mp 33206 3459 33232
intro 33233
gen 33234
mp 1728 3459 33235
intro 33236
dne 33237
intro 33238
gen 33239
gen 33240
gen 33241
mp 1742 33199 33242
intro 33243
subst 33166 30831 30807 30857 33167
subst 33164 1698 30807 33245 3459
= 1 30923
subst 33247 1696 30894 33174 30927
subst 30825 30894 1696 33248 30948
subst 30825 1696 30807 33246 33249
mp 30808 30823 33250
mp 1708 30805 33251
intro 33252
mp 30803 30804 33253
intro 33254
mp 30798 3459 33255
intro 33256
gen 33257
mp 1701 3459 33258
intro 33259
dne 33260
mp 30789 3459 33261
intro 33262
gen 33263
mp 1704 3459 33264
intro 33265
dne 33266
intro 33267
gen 33268
gen 33269
gen 33270
gen 33271
mp 1719 33244 33272
intro 33273
= 1721 117
imp 33275 89
all 33276
imp 33277 89
+ 117 151
= 1721 33279
imp 33280 89
all 33281
imp 33282 89
= 1721 151
imp 33284 89
all 33285
imp 33286 89
= 1250 7653
imp 33288 89
all 33289
imp 33290 89
= 1250 132
imp 33292 89
all 33293
imp 33294 89
imp 33291 33295
imp 32812 33296
= 13538 18
imp 33298 89
all 33299
imp 33300 89
= 13538 17
imp 33302 89
all 33303
imp 33304 89
imp 33301 33305
imp 32854 33306
all 33307
spec 1680 117 3459
spec 33308 17 33309
spec 33297 153 33310
= 153 153
spec 33285 5 3459
refl 153
law 33314
mp 33312 33313 33315
intro 33316
mp 33287 33311 33317
= 391 1682
spec 33281 1 3459
= 1388 1
= 1 33279
refl 1682
law 33323
subst 33322 1682 1683 3459 33324
+ 0 1388
= 1 33326
= 33326 1
+ 0 1996
spec 3 1996 3459
= 33326 2
refl 1683
law 33332
subst 33331 391 1996 29332 33333
subst 33328 33329 1996 33330 33334
subst 33327 1683 1996 33335 33333
subst 33321 1996 1683 33336 29332
subst 33321 1683 1682 33325 33337
mp 33319 33320 33338
intro 33339
mp 33283 33318 33340
mp 33278 3459 33341
intro 33342
gen 33343
mp 1686 3459 33344
intro 33345
dne 33346
mp 395 3459 33347
intro 33348
gen 33349
mp 1689 3459 33350
intro 33351
dne 33352
intro 33353
gen 33354
gen 33355
mp 1693 33274 33356
intro 33357
= 391 32638
imp 33359 89
all 33360
imp 33361 89
= 1721 17
imp 33363 89
all 33364
imp 33365 89
= 1721 18
imp 33367 89
all 33368
imp 33369 89
imp 33370 2248
imp 33366 33371
= 1250 17
imp 33373 89
all 33374
imp 33375 89
= 1250 18
imp 33377 89
all 33378
imp 33379 89
imp 33380 32812
imp 33376 33381
all 33382
spec 1675 17 3459
spec 33383 1 33384
spec 33372 5 33385
mp 1671 33386 3459
spec 22155 1 22156
subst 2248 8 13 33388 3459
mp 33362 33387 33389
intro 33390
intro 33391
gen 33392
gen 33393
gen 33394
mp 1681 33358 33395
intro 33396
= 1721 1751
imp 33398 89
all 33399
= 1250 117
imp 33401 89
all 33402
imp 33403 89
+ 30828 1
= 33405 132
imp 33406 89
all 33407
imp 33408 89
spec 92 132 3459
subst 32854 0 17 31979 33410
intro 33411
= 118 0
imp 33413 89
all 33414
imp 33415 89
spec 1662 17 3459
= 30868 25950
imp 33418 89
all 33419
imp 33420 89
= 30871 10879
imp 33422 89
all 33423
imp 33424 89
= 133 0
imp 33426 89
all 33427
imp 33428 89
imp 33425 33429
+ 623 1
= 33431 18
imp 33432 89
all 33433
imp 33434 89
imp 33435 11478
all 33436
spec 171 17 3459
spec 33437 0 33438
spec 33430 117 33439
= 33405 25950
imp 33441 89
all 33442
imp 33443 89
= 30868 30828
imp 33445 89
all 33446
imp 33447 89
+ 283 132
= 32739 33449
imp 33450 89
all 33451
imp 33452 89
+ 33449 1
= 33454 5
imp 33455 89
all 33456
imp 33457 89
imp 33458 32751
imp 33453 33459
+ 0 117
spec 32766 1751 32767
spec 33460 33461 33462
= 1697 1751
= 30859 1
imp 33465 32751
spec 115 1697 3459
spec 33466 1751 33467
= 1 30828
refl 1751
law 33470
subst 33469 1751 1697 30886 33471
mp 33464 33468 33472
mp 33448 33463 33473
= 133 25950
imp 33475 89
all 33476
imp 33477 89
= 33454 283
imp 33479 89
all 33480
imp 33481 89
imp 16412 33458
imp 33482 33483
+ 260 283
+ 33485 1
= 33486 17
imp 33487 89
all 33488
imp 33489 89
= 33486 5
imp 33491 89
all 33492
imp 33493 89
imp 113 33494
imp 33490 33495
all 33496
spec 130 1751 3459
spec 33497 117 33498
spec 33484 33461 33499
mp 33409 33500 3459
= 117 33461
spec 19007 33461 19008
= 1 25950
spec 3 117 3459
refl 33461
law 33506
subst 33504 33461 117 33505 33507
mp 33502 33503 33508
mp 33478 33501 33509
mp 33444 33474 33510
mp 33421 33440 33511
mp 33416 33417 33512
mp 1830 33412 33513
intro 33514
= 31465 132
imp 33516 89
all 33517
imp 33518 89
= 33405 1695
imp 33520 89
all 33521
imp 33522 89
= 33454 2153
imp 33524 89
all 33525
imp 33526 89
+ 2153 1
= 33528 5
imp 33529 89
all 33530
imp 33531 89
imp 33532 33458
imp 33527 33533
spec 33497 1721 33498
spec 33534 117 33535
= 1751 1721
= 30828 1
imp 33538 33458
spec 115 1751 3459
spec 33539 1721 33540
= 1 1695
refl 1721
law 33543
subst 33542 1721 1751 3459 33544
mp 33537 33541 33545
mp 33523 33536 33546
= 31243 132
imp 33548 89
all 33549
imp 33550 89
= 31465 3094
imp 33552 89
all 33553
imp 33554 89
= 33528 2149
imp 33556 89
all 33557
imp 33558 89
+ 2149 1
= 33560 5
imp 33561 89
all 33562
imp 33563 89
imp 33564 33532
imp 33559 33565
+ 24784 1
= 33567 17
imp 33568 89
all 33569
imp 33570 89
= 33567 5
imp 33572 89
all 33573
imp 33574 89
imp 113 33575
imp 33571 33576
all 33577
spec 130 1721 3459
spec 33578 1388 33579
spec 33566 117 33580
= 33528 14963
imp 33582 89
all 33583
imp 33584 89
imp 113 33585
imp 8234 33586
= 8243 267
imp 33588 89
all 33589
imp 33590 89
+ 24789 1
= 33592 2622
imp 33593 89
all 33594
imp 33595 89
imp 113 33596
imp 33591 33597
all 33598
= 7602 117
imp 33600 89
all 33601
imp 33602 89
+ 16037 1
= 33604 153
imp 33605 89
all 33606
imp 33607 89
imp 113 33608
imp 33603 33609
all 33610
all 33611
spec 162 132 3459
spec 33612 132 33613
spec 33599 1 33614
spec 33587 5 33615
spec 97 132 3459
mp 32783 33616 33617
imp 425 417
spec 211 5 3459
spec 33619 1 33620
mp 205 33621 3459
mp 209 33618 33622
mp 33555 33581 33623
= 1388 117
= 3094 1
imp 33626 33564
spec 115 1388 3459
spec 33627 117 33628
mp 33625 33629 3459
mp 33551 33624 33630
mp 33519 33547 33631
mp 33409 33515 33632
mp 33404 3459 33633
intro 33634
= 13538 132
imp 33636 89
all 33637
imp 33638 89
spec 33637 1 3459
= 32609 30828
= 30884 19709
= 14963 132
imp 33642 33643
+ 1 24789
= 33645 13
= 24789 5
imp 33646 33647
all 33648
spec 46 1250 3459
spec 33649 117 33650
spec 33644 132 33651
= 30781 1
+ 3094 1250
+ 2149 14963
= 33655 1
* 283 25
* 260 140
= 33658 1
= 33658 13538
refl 33657
law 33661
subst 33660 25 5 3459 33662
subst 33659 1695 30828 3459 33663
= 1 33658
* 260 118
+ 2149 13538
= 33666 33667
spec 23651 17 23652
spec 33668 1 33669
subst 33665 33657 33654 33670 33662
subst 33656 33657 30828 33664 33671
= 30781 30884
= 1 2149
refl 3094
law 33675
subst 33674 3094 132 3459 33676
refl 32609
law 33678
subst 33673 132 3094 33677 33679
subst 33653 33654 30828 33672 33680
mp 33641 33652 33681
mp 33401 33640 33682
intro 33683
mp 33639 3459 33684
intro 33685
gen 33686
mp 112 3459 33687
intro 33688
dne 33689
mp 33404 3459 33690
intro 33691
mp 205 33635 33692
intro 33693
dne 33694
mp 33404 3459 33695
intro 33696
gen 33697
mp 33400 3459 33698
intro 33699
dne 33700
mp 33366 3459 33701
intro 33702
gen 33703
mp 394 3459 33704
intro 33705
dne 33706
intro 33707
intro 33708
gen 33709
gen 33710
gen 33711
mp 1676 33397 33712
intro 33713
spec 219 1 3459
spec 218 0 33715
mp 1661 33716 3459
mp 102 33717 17437
intro 33718
gen 33719
mp 1663 33714 33720
intro 33721
= 31144 17
imp 33723 89
all 33724
imp 33725 89
= 118 153
imp 33727 89
all 33728
imp 33729 89
= 133 151
imp 33731 89
all 33732
imp 33733 89
= 152 5
imp 33735 89
all 33736
imp 33737 89
imp 33738 769
imp 33734 33739
spec 19319 70 19320
spec 33740 5 33741
= 133 1388
imp 33743 89
all 33744
imp 33745 89
imp 382 33746
spec 412 17 3459
spec 33747 1 33748
mp 382 33749 31878
mp 33730 33742 33750
imp 33101 33738
spec 115 70 3459
spec 33752 5 33753
mp 1650 33754 3459
mp 33726 33751 33755
intro 33756
= 153 391
subst 33758 1 0 3459 33116
subst 33101 19270 0 28734 33759
subst 1462 70 0 33760 33117
mp 1831 3459 33761
intro 33762
mp 197 33757 33763
mp 122 3459 33764
intro 33765
gen 33766
mp 1652 3459 33767
intro 33768
dne 33769
intro 33770
intro 33771
gen 33772
gen 33773
mp 1657 33722 33774
intro 33775
s 32638
+ 33777 1
= 33778 1751
imp 33779 89
all 33780
imp 33781 89
s 18
+ 33783 1
= 33784 7653
imp 33785 89
all 33786
imp 33787 89
imp 33788 3363
spec 1096 1 3459
spec 1095 17 33790
spec 33789 5 33791
= 7 30828
imp 33793 89
all 33794
imp 33795 89
= 11459 1
= 1 32638
refl 13
law 33799
subst 33798 13 1643 3459 33800
= 1 3123
subst 33802 1643 11449 25512 25510
subst 33797 1643 13 33801 33803
s 25174
+ 33805 1
= 33806 5
imp 33807 89
all 33808
imp 33809 89
= 1 1751
refl 18
law 33812
subst 33811 18 32638 32648 33813
= 33806 140
imp 33815 89
all 33816
imp 33817 89
imp 769 33818
imp 1630 33819
s 32784
+ 33821 1
= 33822 7653
imp 33823 89
all 33824
imp 33825 89
imp 113 33826
imp 3678 33827
all 33828
s 32793
+ 33830 1
= 33831 140
imp 33832 89
all 33833
imp 33834 89
imp 113 33835
imp 7634 33836
all 33837
all 33838
spec 1641 17 3459
spec 33839 5 33840
spec 33829 17 33841
spec 33820 17 33842
mp 1093 33843 3459
mp 32773 33844 32807
subst 33810 32638 18 33814 33845
subst 33796 11449 13 33804 33846
mp 33782 33792 33847
intro 33848
intro 33849
gen 33850
gen 33851
gen 33852
mp 1649 33776 33853
intro 33854
+ 707 17
+ 33856 1
= 33857 140
imp 33858 89
all 33859
imp 33860 89
= 1632 33856
imp 33862 89
all 33863
imp 33864 89
s 19927
+ 33866 1
+ 709 117
= 33867 33868
imp 33869 89
all 33870
imp 33871 89
+ 33868 1
= 33873 5
imp 33874 89
all 33875
imp 33876 89
= 33867 5
imp 33878 89
all 33879
imp 33880 89
imp 33877 33881
imp 33872 33882
s 4023
+ 33884 1
= 33885 17
imp 33886 89
all 33887
imp 33888 89
= 33885 5
imp 33890 89
all 33891
imp 33892 89
imp 113 33893
imp 33889 33894
all 33895
+ 254 5
spec 130 1084 3459
spec 33896 33897 33898
spec 33883 25 33899
= 1084 33897
= 1631 1
imp 33902 33881
spec 115 1084 3459
spec 33903 33897 33904
= 1 33856
s 133
= 708 33907
spec 11 117 3459
spec 33908 5 33909
refl 33897
law 33911
subst 33906 33897 1084 33910 33912
mp 33901 33905 33913
mp 33865 33900 33914
= 33873 7653
imp 33916 89
all 33917
imp 33918 89
imp 126 33919
imp 3678 33920
+ 938 17
+ 33922 1
= 33923 623
imp 33924 89
all 33925
imp 33926 89
imp 113 33927
imp 3760 33928
all 33929
= 1424 117
imp 33931 89
all 33932
imp 33933 89
+ 940 17
+ 33935 1
= 33936 140
imp 33937 89
all 33938
imp 33939 89
imp 113 33940
imp 33934 33941
all 33942
all 33943
spec 149 254 3459
spec 33944 17 33945
spec 33930 5 33946
spec 33921 1 33947
mp 1630 33948 3459
mp 113 33949 3459
mp 33861 33915 33950
intro 33951
intro 33952
gen 33953
gen 33954
gen 33955
gen 33956
mp 1642 33855 33957
intro 33958
= 956 938
imp 33960 89
all 33961
imp 33962 89
imp 15801 12246
imp 33964 89
imp 33965 89
imp 253 33966
imp 33967 89
imp 33968 89
imp 237 33969
imp 33970 89
imp 33971 89
all 33972
imp 33973 89
imp 33974 89
all 33975
imp 33976 89
imp 33977 89
all 33978
imp 33979 89
imp 33980 89
all 33981
imp 33982 89
imp 33983 1614
imp 1541 33984
imp 33963 33985
all 33986
all 33987
all 33988
all 33989
all 33990
imp 1622 33991
all 33992
= 956 0
imp 33994 89
all 33995
imp 33996 89
imp 17135 1343
imp 33998 89
imp 33999 89
imp 253 34000
imp 34001 89
imp 34002 89
imp 237 34003
imp 34004 89
imp 34005 89
all 34006
imp 34007 89
imp 34008 89
all 34009
imp 34010 89
imp 34011 89
all 34012
imp 34013 89
imp 34014 89
all 34015
imp 34016 89
imp 34017 1614
imp 1460 34018
imp 33997 34019
all 34020
all 34021
all 34022
all 34023
all 34024
ind 1622
= 956 283
imp 34027 89
all 34028
imp 34029 89
spec 186 132 3459
= 939 0
imp 34032 89
all 34033
imp 34034 89
imp 102 7798
imp 34035 34036
spec 17752 0 17753
spec 34037 132 34038
mp 33997 34039 3459
mp 16963 34040 16965
mp 34030 34031 34041
intro 34042
dne 34043
intro 34044
intro 34045
intro 34046
gen 34047
gen 34048
gen 34049
gen 34050
gen 34051
mp 34025 34026 34052
imp 17963 17608
imp 34054 89
imp 34055 89
all 34056
imp 34057 89
imp 34058 89
all 34059
= 1424 12311
imp 34061 89
all 34062
imp 34063 89
+ 12316 267
= 132 34065
imp 34066 89
all 34067
imp 34068 89
imp 34069 89
imp 34064 34070
imp 34071 89
imp 34072 12340
imp 34073 89
imp 34074 89
imp 15913 34075
imp 34076 89
imp 34077 89
imp 253 34078
imp 34079 89
imp 34080 89
imp 237 34081
imp 34082 89
imp 34083 89
all 34084
imp 34085 89
imp 34086 89
all 34087
imp 34088 89
imp 34089 89
all 34090
imp 34091 89
imp 34092 89
all 34093
imp 34094 89
= 132 17977
imp 34096 17712
imp 34097 89
imp 34098 89
imp 2496 34099
imp 34100 89
imp 34101 89
all 34102
imp 34103 89
imp 34104 89
all 34105
imp 34106 89
imp 34095 34107
imp 18250 18044
imp 34109 89
imp 34110 89
all 34111
imp 34112 89
imp 34113 89
all 34114
imp 34115 89
imp 16036 34116
all 34117
imp 1000 2309
all 34119
all 34120
all 34121
imp 34122 1125
imp 34123 89
imp 34124 89
imp 253 34125
imp 34126 89
imp 34127 89
imp 237 34128
imp 34129 89
imp 34130 89
all 34131
imp 34132 89
imp 34133 89
all 34134
imp 34135 89
imp 34136 89
all 34137
imp 34138 89
imp 34139 89
all 34140
imp 34141 89
= 117 26081
imp 34143 18105
imp 34144 89
imp 34145 89
imp 19133 34146
imp 34147 89
imp 34148 89
all 34149
imp 34150 89
imp 34151 89
all 34152
imp 34153 89
imp 34142 34154
all 34155
all 34156
+ 2677 897
s 34158
+ 34159 1
= 34160 302
imp 34161 89
all 34162
imp 34163 89
+ 307 34158
= 267 34165
imp 34166 89
all 34167
imp 34168 89
imp 34169 89
imp 34164 34170
imp 34171 89
imp 34172 2710
imp 34173 89
imp 292 34174
imp 276 34175
imp 1000 34176
all 34177
all 34178
all 34179
imp 34180 1125
imp 34181 89
imp 34182 89
imp 253 34183
imp 34184 89
imp 34185 89
imp 237 34186
imp 34187 89
imp 34188 89
all 34189
imp 34190 89
imp 34191 89
all 34192
imp 34193 89
imp 34194 89
all 34195
imp 34196 89
imp 34197 89
all 34198
imp 34199 89
+ 17458 1250
= 117 34201
imp 34202 26148
imp 34203 89
imp 34204 89
imp 19202 34205
imp 34206 89
imp 34207 89
all 34208
imp 34209 89
imp 34210 89
all 34211
imp 34212 89
imp 34200 34213
all 34214
all 34215
all 34216
spec 1272 267 3459
spec 34217 260 34218
spec 34157 283 34219
spec 34118 5 34220
spec 34108 1 34221
mp 33983 34222 3459
imp 1607 89
imp 15426 34224
imp 34225 89
imp 15428 89
= 260 267
imp 34228 89
subst 2880 117 17600 3459 10875
= 25 17834
imp 34231 89
all 34232
imp 34233 89
imp 126 11909
imp 33934 34235
imp 113 15045
imp 7868 34237
all 34238
spec 130 709 3459
spec 34239 5 34240
spec 34236 17600 34241
= 1424 295
imp 34243 89
all 34244
imp 34245 89
= 1411 293
imp 34247 89
all 34248
imp 34249 89
imp 2378 7750
imp 34251 89
imp 34252 89
imp 253 34253
imp 34254 89
imp 34255 89
imp 237 34256
imp 34257 89
imp 34258 89
all 34259
imp 34260 89
imp 34261 89
all 34262
imp 34263 89
imp 34264 89
all 34265
imp 34266 89
imp 34267 89
all 34268
imp 34269 89
imp 4844 2473
imp 34271 89
imp 34272 89
imp 2441 34273
imp 34274 89
imp 34275 89
imp 253 34276
imp 34277 89
imp 34278 89
imp 237 34279
imp 34280 89
imp 34281 89
all 34282
imp 34283 89
imp 34284 89
all 34285
imp 34286 89
imp 34287 89
all 34288
imp 34289 89
imp 34290 89
all 34291
imp 34292 89
imp 33934 7799
imp 34294 89
imp 34293 34295
imp 34270 34296
imp 34250 34297
= 2331 889
imp 34299 89
all 34300
imp 34301 89
= 2719 2459
imp 34303 89
all 34304
imp 34305 89
+ 2464 896
= 17 34307
imp 34308 89
all 34309
imp 34310 89
imp 34311 89
imp 34306 34312
imp 34313 89
imp 34314 89
imp 7821 34315
imp 34316 89
imp 34317 89
imp 2778 34318
imp 34319 89
imp 34320 89
imp 253 34321
imp 34322 89
imp 34323 89
imp 237 34324
imp 34325 89
imp 34326 89
all 34327
imp 34328 89
imp 34329 89
all 34330
imp 34331 89
imp 34332 89
all 34333
imp 34334 89
imp 34335 89
all 34336
imp 34337 89
imp 18250 15507
imp 34338 34339
imp 34302 34340
all 34341
= 2314 896
imp 34343 89
all 34344
imp 34345 89
= 4192 2722
imp 34347 89
all 34348
imp 34349 89
+ 2727 1152
= 132 34351
imp 34352 89
all 34353
imp 34354 89
imp 34355 89
imp 34350 34356
imp 34357 89
imp 34358 7904
imp 34359 89
imp 34360 89
imp 3256 34361
imp 34362 89
imp 34363 89
imp 253 34364
imp 34365 89
imp 34366 89
imp 237 34367
imp 34368 89
imp 34369 89
all 34370
imp 34371 89
imp 34372 89
all 34373
imp 34374 89
imp 34375 89
all 34376
imp 34377 89
imp 34378 89
all 34379
imp 34380 89
imp 18297 15560
imp 34381 34382
imp 34346 34383
all 34384
all 34385
= 2719 894
imp 34387 89
all 34388
imp 34389 89
imp 13196 11860
imp 34391 89
imp 34392 89
imp 253 34393
imp 34394 89
imp 34395 89
imp 237 34396
imp 34397 89
imp 34398 89
all 34399
imp 34400 89
imp 34401 89
all 34402
imp 34403 89
imp 34404 89
all 34405
imp 34406 89
imp 34407 89
all 34408
imp 34409 89
imp 19386 1614
imp 34410 34411
imp 34390 34412
all 34413
all 34414
all 34415
= 956 1152
imp 34417 89
all 34418
imp 34419 89
imp 19438 1614
imp 25023 34421
imp 34420 34422
all 34423
all 34424
all 34425
all 34426
spec 34427 260 3459
spec 34416 283 34428
spec 34386 132 34429
spec 34342 5 34430
spec 34298 1 34431
= 8243 295
imp 34433 89
all 34434
imp 34435 89
imp 9731 89
imp 34437 15045
imp 9284 34438
spec 215 260 3459
spec 34439 267 34440
= 1424 1410
imp 34442 89
all 34443
imp 34444 89
= 1411 6
imp 34446 89
all 34447
imp 34448 89
imp 34449 9284
spec 405 260 3459
spec 34450 267 34451
mp 34445 34452 3459
mp 34436 34441 34453
mp 34229 34454 3459
mp 34246 34432 34455
mp 19055 34456 3459
mp 17963 34457 3459
mp 18699 3459 3459
intro 34459
intro 34460
mp 18700 34458 34461
intro 34462
dne 34463
mp 18699 34242 34464
spec 32716 17600 32721
mp 32714 34466 32723
+ 16195 1275
= 255 34468
imp 34469 89
all 34470
imp 34471 89
+ 117 1291
= 7 34473
imp 34474 89
all 34475
imp 34476 89
imp 34477 89
imp 34472 34478
imp 34479 89
imp 34293 34480
imp 17854 34481
= 174 898
imp 34483 89
all 34484
imp 34485 89
= 7 914
imp 34487 89
all 34488
imp 34489 89
imp 34490 89
imp 34486 34491
imp 34492 89
imp 18250 34493
imp 2662 34494
all 34495
imp 893 3192
all 34497
all 34498
all 34499
imp 34500 975
imp 34501 89
imp 34502 89
imp 253 34503
imp 34504 89
imp 34505 89
imp 237 34506
imp 34507 89
imp 34508 89
all 34509
imp 34510 89
imp 34511 89
all 34512
imp 34513 89
imp 34514 89
all 34515
imp 34516 89
imp 34517 89
all 34518
imp 34519 89
= 174 17443
imp 34521 89
all 34522
imp 34523 89
= 7 17459
imp 34525 89
all 34526
imp 34527 89
imp 34528 89
imp 34524 34529
imp 34530 89
imp 34520 34531
imp 3145 34532
all 34533
all 34534
imp 893 26244
all 34536
all 34537
all 34538
imp 34539 975
imp 34540 89
imp 34541 89
imp 253 34542
imp 34543 89
imp 34544 89
imp 237 34545
imp 34546 89
imp 34547 89
all 34548
imp 34549 89
imp 34550 89
all 34551
imp 34552 89
imp 34553 89
all 34554
imp 34555 89
imp 34556 89
all 34557
imp 34558 89
+ 1151 1388
= 174 34560
imp 34561 89
all 34562
imp 34563 89
= 7 1170
imp 34565 89
all 34566
imp 34567 89
imp 34568 89
imp 34564 34569
imp 34570 89
imp 34559 34571
imp 13100 34572
all 34573
all 34574
all 34575
spec 1408 293 3459
spec 34576 295 34577
spec 34535 267 34578
spec 34496 5 34579
spec 34482 1 34580
mp 17833 34581 3459
mp 17963 34582 3459
mp 17838 3459 3459
intro 34584
intro 34585
mp 17845 34583 34586
intro 34587
dne 34588
mp 17838 34467 34589
mp 34234 34465 34590
subst 11909 17600 117 34230 34591
mp 15404 3459 34592
subst 1891 17 17603 3459 12967
= 8 17839
imp 34595 89
all 34596
imp 34597 89
imp 113 7798
imp 18699 34599
spec 17752 1 17753
spec 34600 17603 34601
mp 7724 3459 3459
intro 34603
intro 34604
mp 18700 34458 34605
intro 34606
dne 34607
mp 7724 34602 34608
imp 191 113
imp 32714 34610
spec 130 1 3459
spec 129 198 34612
spec 34611 17603 34613
spec 107 1 3459
mp 107 34614 34615
mp 17843 3459 3459
intro 34617
intro 34618
mp 17845 34583 34619
intro 34620
dne 34621
mp 17843 34616 34622
mp 34598 34609 34623
subst 7798 17603 17 34594 34624
mp 15426 34593 34625
intro 34626
mp 34227 3459 34627
intro 34628
= 2314 2459
imp 34630 89
all 34631
imp 34632 89
+ 2464 889
= 17 34634
imp 34635 89
all 34636
imp 34637 89
imp 34638 89
imp 34633 34639
imp 34640 89
imp 34641 89
imp 18717 34642
imp 34643 89
imp 34644 89
imp 2441 34645
imp 34646 89
imp 34647 89
imp 253 34648
imp 34649 89
imp 34650 89
imp 237 34651
imp 34652 89
imp 34653 89
all 34654
imp 34655 89
imp 34656 89
all 34657
imp 34658 89
imp 34659 89
all 34660
imp 34661 89
imp 34662 89
all 34663
imp 34664 89
= 260 17
imp 31663 89
imp 34666 34667
imp 34668 89
imp 34293 34669
imp 34665 34670
= 3197 2722
imp 34672 89
all 34673
imp 34674 89
+ 2727 894
= 132 34676
imp 34677 89
all 34678
imp 34679 89
imp 34680 89
imp 34675 34681
imp 34682 89
= 2719 2737
imp 34684 89
all 34685
imp 34686 89
+ 2742 896
= 17 34688
imp 34689 89
all 34690
imp 34691 89
imp 34692 89
imp 34687 34693
imp 34694 89
imp 34695 89
imp 34683 34696
imp 34697 89
imp 34698 89
imp 2718 34699
imp 34700 89
imp 34701 89
imp 253 34702
imp 34703 89
imp 34704 89
imp 237 34705
imp 34706 89
imp 34707 89
all 34708
imp 34709 89
imp 34710 89
all 34711
imp 34712 89
imp 34713 89
all 34714
imp 34715 89
imp 34716 89
all 34717
imp 34718 89
= 267 5
imp 34720 18988
imp 34721 89
imp 18250 34722
imp 34719 34723
all 34724
= 4192 3200
imp 34726 89
all 34727
imp 34728 89
+ 3205 1152
= 132 34730
imp 34731 89
all 34732
imp 34733 89
imp 34734 89
imp 34729 34735
imp 34736 89
imp 34737 11857
imp 34738 89
imp 34739 89
imp 3196 34740
imp 34741 89
imp 34742 89
imp 253 34743
imp 34744 89
imp 34745 89
imp 237 34746
imp 34747 89
imp 34748 89
all 34749
imp 34750 89
imp 34751 89
all 34752
imp 34753 89
imp 34754 89
all 34755
imp 34756 89
imp 34757 89
all 34758
imp 34759 89
= 295 5
imp 34761 1463
imp 34762 89
imp 18297 34763
imp 34760 34764
all 34765
all 34766
imp 13144 19464
imp 34768 89
imp 34769 89
imp 253 34770
imp 34771 89
imp 34772 89
imp 237 34773
imp 34774 89
imp 34775 89
all 34776
imp 34777 89
imp 34778 89
all 34779
imp 34780 89
imp 34781 89
all 34782
imp 34783 89
imp 34784 89
all 34785
imp 34786 89
imp 19386 1465
imp 34787 34788
all 34789
all 34790
all 34791
imp 26205 1465
imp 25023 34793
all 34794
all 34795
all 34796
all 34797
imp 26291 1440
imp 34799 89
imp 34800 89
imp 253 34801
imp 34802 89
imp 34803 89
imp 237 34804
imp 34805 89
imp 34806 89
all 34807
imp 34808 89
imp 34809 89
all 34810
imp 34811 89
imp 34812 89
all 34813
imp 34814 89
imp 34815 89
all 34816
imp 34817 89
imp 26311 1465
imp 34818 34819
all 34820
all 34821
all 34822
all 34823
all 34824
spec 1473 293 3459
spec 34825 295 34826
spec 34798 267 34827
spec 34792 283 34828
spec 34767 132 34829
spec 34725 5 34830
spec 34671 1 34831
imp 9105 2309
all 34833
all 34834
all 34835
= 2719 9111
imp 34837 89
all 34838
imp 34839 89
+ 9116 896
= 132 34841
imp 34842 89
all 34843
imp 34844 89
imp 34845 89
imp 34840 34846
imp 34847 89
= 2314 9126
imp 34849 89
all 34850
imp 34851 89
+ 9131 889
= 17 34853
imp 34854 89
all 34855
imp 34856 89
imp 34857 89
imp 34852 34858
imp 34859 89
imp 34860 89
imp 34848 34861
imp 34862 89
imp 34863 89
imp 34836 34864
imp 34865 89
imp 34866 89
imp 253 34867
imp 34868 89
imp 34869 89
imp 237 34870
imp 34871 89
imp 34872 89
all 34873
imp 34874 89
imp 34875 89
all 34876
imp 34877 89
imp 34878 89
all 34879
imp 34880 89
imp 34881 89
all 34882
imp 34883 89
subst 34884 260 267 3459 3459
mp 18671 34832 34885
mp 17963 34886 3459
mp 19056 3459 3459
intro 34888
intro 34889
mp 19058 34887 34890
intro 34891
dne 34892
subst 13020 283 5 34893 13029
subst 1611 17600 117 34230 34589
subst 1877 5 283 34894 34895
mp 15404 3459 34896
mp 18136 3459 3459
intro 34898
intro 34899
mp 19058 34887 34900
intro 34901
dne 34902
subst 3376 132 1 34903 9252
subst 191 17603 17 34594 34622
subst 1836 1 132 34904 34905
mp 15426 34897 34906
intro 34907
mp 34227 3459 34908
intro 34909
mp 34229 34629 34910
intro 34911
dne 34912
intro 34913
mp 17604 3459 3459
intro 34915
intro 34916
mp 17606 3459 34917
intro 34918
dne 34919
mp 17604 34914 34920
intro 34921
mp 17601 3459 3459
intro 34923
intro 34924
mp 17606 3459 34925
intro 34926
dne 34927
mp 17601 34922 34928
intro 34929
mp 17607 3459 3459
intro 34931
intro 34932
mp 34054 3459 34933
intro 34934
dne 34935
mp 17607 34930 34936
intro 34937
mp 17963 3459 3459
intro 34939
intro 34940
mp 34054 3459 34941
intro 34942
dne 34943
mp 17963 34938 34944
intro 34945
mp 34055 34946 3459
mp 34227 3459 34947
intro 34948
gen 34949
mp 34057 3459 34950
intro 34951
dne 34952
mp 34226 3459 34953
intro 34954
gen 34955
mp 34060 34223 34956
intro 34957
dne 34958
intro 34959
intro 34960
intro 34961
gen 34962
gen 34963
gen 34964
gen 34965
gen 34966
intro 34967
gen 34968
mp 33993 34053 34969
intro 34970
gen 34971
gen 34972
mp 1626 33959 34973
intro 34974
imp 3037 25566
imp 34976 89
imp 34977 89
imp 253 34978
imp 34979 89
imp 34980 89
imp 237 34981
imp 34982 89
imp 34983 89
all 34984
imp 34985 89
imp 34986 89
all 34987
imp 34988 89
imp 34989 89
all 34990
imp 34991 89
imp 34992 89
all 34993
imp 34994 89
imp 3092 1465
imp 34995 34996
all 34997
all 34998
all 34999
all 35000
imp 1471 35001
all 35002
imp 28632 17163
imp 35004 89
imp 35005 89
imp 253 35006
imp 35007 89
imp 35008 89
imp 237 35009
imp 35010 89
imp 35011 89
all 35012
imp 35013 89
imp 35014 89
all 35015
imp 35016 89
imp 35017 89
all 35018
imp 35019 89
imp 35020 89
all 35021
imp 35022 89
imp 28652 1465
imp 35023 35024
all 35025
all 35026
all 35027
all 35028
ind 1471
imp 17135 28604
imp 35031 89
imp 35032 89
imp 253 35033
imp 35034 89
imp 35035 89
imp 237 35036
imp 35037 89
imp 35038 89
all 35039
imp 35040 89
imp 35041 89
all 35042
imp 35043 89
imp 35044 89
all 35045
imp 35046 89
imp 35047 89
all 35048
imp 35049 89
imp 35050 28627
imp 17187 1343
imp 35052 89
imp 35053 89
imp 253 35054
imp 35055 89
imp 35056 89
imp 237 35057
imp 35058 89
imp 35059 89
all 35060
imp 35061 89
imp 35062 89
all 35063
imp 35064 89
imp 35065 89
all 35066
imp 35067 89
imp 35068 89
all 35069
imp 35070 89
imp 35071 1366
all 35072
+ 15848 1275
s 35074
+ 35075 1
= 35076 302
imp 35077 89
all 35078
imp 35079 89
+ 307 35074
= 267 35081
imp 35082 89
all 35083
imp 35084 89
imp 35085 89
imp 35080 35086
imp 35087 89
imp 35088 15881
imp 35089 89
imp 292 35090
imp 276 35091
imp 259 35092
all 35093
all 35094
all 35095
imp 35096 1343
imp 35097 89
imp 35098 89
imp 253 35099
imp 35100 89
imp 35101 89
imp 237 35102
imp 35103 89
imp 35104 89
all 35105
imp 35106 89
imp 35107 89
all 35108
imp 35109 89
imp 35110 89
all 35111
imp 35112 89
imp 35113 89
all 35114
imp 35115 89
imp 35116 1366
all 35117
all 35118
spec 1370 283 3459
spec 35119 132 35120
spec 35073 5 35121
spec 35051 1 35122
mp 28652 35123 3459
mp 1365 35124 28708
intro 35125
dne 35126
subst 1918 5 51 35127 10887
imp 17135 17202
imp 35129 89
imp 35130 89
imp 253 35131
imp 35132 89
imp 35133 89
imp 237 35134
imp 35135 89
imp 35136 89
all 35137
imp 35138 89
imp 35139 89
all 35140
imp 35141 89
imp 35142 89
all 35143
imp 35144 89
imp 35145 89
all 35146
imp 35147 89
imp 35148 17225
spec 35073 117 35121
spec 35149 17 35150
mp 35023 35151 3459
mp 17131 35152 17359
intro 35153
dne 35154
subst 18136 51 5 35128 35155
mp 1461 3459 35156
mp 1365 35124 28716
intro 35158
dne 35159
subst 15636 1 0 35160 15706
mp 17131 35152 12962
intro 35162
dne 35163
subst 18454 0 1 35161 35164
mp 1462 35157 35165
intro 35166
intro 35167
intro 35168
gen 35169
gen 35170
gen 35171
gen 35172
mp 35029 35030 35173
= 283 17537
= 132 17540
imp 35176 89
imp 35175 35177
imp 35178 89
imp 35179 89
imp 17015 35180
imp 35181 89
imp 35182 89
all 35183
imp 35184 89
imp 35185 89
all 35186
imp 15801 26036
imp 35188 89
imp 35189 89
imp 253 35190
imp 35191 89
imp 35192 89
imp 237 35193
imp 35194 89
imp 35195 89
all 35196
imp 35197 89
imp 35198 89
all 35199
imp 35200 89
imp 35201 89
all 35202
imp 35203 89
imp 35204 89
all 35205
imp 35206 89
= 260 17600
imp 35208 17605
imp 35209 89
imp 35210 89
imp 17963 35211
imp 35212 89
imp 35213 89
all 35214
imp 35215 89
imp 35216 89
all 35217
imp 35218 89
imp 35207 35219
spec 17991 117 18123
spec 35220 17 35221
mp 34995 35222 3459
= 283 117
imp 19030 89
imp 35224 35225
imp 35226 89
= 283 17977
= 132 17710
imp 35229 89
imp 35228 35230
imp 35231 89
imp 35232 89
imp 2496 35233
imp 35234 89
imp 35235 89
all 35236
imp 35237 89
imp 35238 89
all 35239
= 1411 12311
imp 35241 89
all 35242
imp 35243 89
+ 12316 295
= 132 35245
imp 35246 89
all 35247
imp 35248 89
imp 35249 89
imp 35244 35250
imp 35251 89
= 1424 12326
imp 35253 89
all 35254
imp 35255 89
+ 12331 267
= 17 35257
imp 35258 89
all 35259
imp 35260 89
imp 35261 89
imp 35256 35262
imp 35263 89
imp 35264 89
imp 35252 35265
imp 35266 89
imp 35267 89
imp 15913 35268
imp 35269 89
imp 35270 89
imp 253 35271
imp 35272 89
imp 35273 89
imp 237 35274
imp 35275 89
imp 35276 89
all 35277
imp 35278 89
imp 35279 89
all 35280
imp 35281 89
imp 35282 89
all 35283
imp 35284 89
imp 35285 89
all 35286
imp 35287 89
= 2331 15984
imp 35289 89
all 35290
imp 35291 89
+ 15989 293
= 132 35293
imp 35294 89
all 35295
imp 35296 89
imp 35297 89
imp 35292 35298
imp 35299 89
imp 35300 16013
imp 35301 89
imp 35302 89
imp 15981 35303
imp 35304 89
imp 35305 89
imp 253 35306
imp 35307 89
imp 35308 89
imp 237 35309
imp 35310 89
imp 35311 89
all 35312
imp 35313 89
imp 35314 89
all 35315
imp 35316 89
imp 35317 89
all 35318
imp 35319 89
imp 35320 89
all 35321
imp 35322 89
= 260 18036
imp 35324 18041
imp 35325 89
imp 35326 89
imp 18250 35327
imp 35328 89
imp 35329 89
all 35330
imp 35331 89
imp 35332 89
all 35333
imp 35334 89
imp 35323 35335
imp 18297 34146
imp 35337 89
imp 35338 89
all 35339
imp 35340 89
imp 35341 89
all 35342
imp 35343 89
imp 16131 35344
all 35345
imp 1000 2714
all 35347
all 35348
all 35349
imp 35350 1125
imp 35351 89
imp 35352 89
imp 253 35353
imp 35354 89
imp 35355 89
imp 237 35356
imp 35357 89
imp 35358 89
all 35359
imp 35360 89
imp 35361 89
all 35362
imp 35363 89
imp 35364 89
all 35365
imp 35366 89
imp 35367 89
all 35368
imp 35369 89
imp 18346 26151
imp 35371 89
imp 35372 89
all 35373
imp 35374 89
imp 35375 89
all 35376
imp 35377 89
imp 35370 35378
all 35379
all 35380
+ 3155 897
s 35382
+ 35383 1
= 35384 302
imp 35385 89
all 35386
imp 35387 89
+ 307 35382
= 267 35389
imp 35390 89
all 35391
imp 35392 89
imp 35393 89
imp 35388 35394
imp 35395 89
imp 35396 3188
imp 35397 89
imp 292 35398
imp 276 35399
imp 1000 35400
all 35401
all 35402
all 35403
imp 35404 1125
imp 35405 89
imp 35406 89
imp 253 35407
imp 35408 89
imp 35409 89
imp 237 35410
imp 35411 89
imp 35412 89
all 35413
imp 35414 89
imp 35415 89
all 35416
imp 35417 89
imp 35418 89
all 35419
imp 35420 89
imp 35421 89
all 35422
imp 35423 89
+ 1169 1250
= 117 35425
imp 35426 26211
imp 35427 89
imp 35428 89
imp 18415 35429
imp 35430 89
imp 35431 89
all 35432
imp 35433 89
imp 35434 89
all 35435
imp 35436 89
imp 35424 35437
all 35438
all 35439
all 35440
spec 1272 295 3459
spec 35441 267 35442
spec 35381 260 35443
spec 35346 117 35444
spec 35336 17 35445
mp 35288 35446 3459
= 260 132
imp 35224 89
imp 35448 35449
imp 35450 89
= 267 283
imp 35448 89
imp 35452 35453
imp 35454 89
+ 20906 22732
= 35456 1
subst 13020 283 17977 3459 13029
+ 18038 22732
= 35459 1276
imp 2718 13276
imp 35461 89
imp 35462 89
imp 253 35463
imp 35464 89
imp 35465 89
imp 237 35466
imp 35467 89
imp 35468 89
all 35469
imp 35470 89
imp 35471 89
all 35472
imp 35473 89
imp 35474 89
all 35475
imp 35476 89
imp 35477 89
all 35478
imp 35479 89
imp 5100 15441
imp 35481 89
imp 35482 89
imp 2718 35483
imp 35484 89
imp 35485 89
imp 253 35486
imp 35487 89
imp 35488 89
imp 237 35489
imp 35490 89
imp 35491 89
all 35492
imp 35493 89
imp 35494 89
all 35495
imp 35496 89
imp 35497 89
all 35498
imp 35499 89
imp 35500 89
all 35501
imp 35502 89
imp 35503 19033
imp 35480 35504
imp 3196 13511
imp 35506 89
imp 35507 89
imp 253 35508
imp 35509 89
imp 35510 89
imp 237 35511
imp 35512 89
imp 35513 89
all 35514
imp 35515 89
imp 35516 89
all 35517
imp 35518 89
imp 35519 89
all 35520
imp 35521 89
imp 35522 89
all 35523
imp 35524 89
imp 18297 19059
imp 35525 35526
all 35527
imp 13144 13641
imp 35529 89
imp 35530 89
imp 253 35531
imp 35532 89
imp 35533 89
imp 237 35534
imp 35535 89
imp 35536 89
all 35537
imp 35538 89
imp 35539 89
all 35540
imp 35541 89
imp 35542 89
all 35543
imp 35544 89
imp 35545 89
all 35546
imp 35547 89
imp 19386 19084
imp 35548 35549
all 35550
all 35551
imp 13379 13781
imp 35553 89
imp 35554 89
imp 253 35555
imp 35556 89
imp 35557 89
imp 237 35558
imp 35559 89
imp 35560 89
all 35561
imp 35562 89
imp 35563 89
all 35564
imp 35565 89
imp 35566 89
all 35567
imp 35568 89
imp 35569 89
all 35570
imp 35571 89
imp 19438 1465
imp 35572 35573
all 35574
all 35575
all 35576
spec 35577 117 3459
spec 35552 17 35578
spec 35528 5 35579
spec 35505 1 35580
mp 16068 35581 3459
mp 2496 35582 3459
mp 1464 35583 19246
intro 35584
dne 35585
subst 2880 117 5 35586 10875
+ 1274 4038
= 35588 1276
mp 1462 3459 3459
intro 35590
intro 35591
mp 1464 35583 35592
intro 35593
dne 35594
subst 1891 17 1 35595 12967
refl 17977
law 35597
subst 35589 1 17 35596 35598
subst 35460 5 117 35587 35599
subst 35457 17977 283 35458 35600
subst 20486 16134 283 35601 3459
mp 35452 3459 35602
+ 132 16195
= 35604 1
subst 3376 132 17710 3459 9252
+ 1 16195
= 35607 1292
+ 17 18038
= 35609 1292
refl 17710
law 35611
subst 35610 1 17 35596 35612
subst 35608 5 117 35587 35613
subst 35605 17710 132 35606 35614
subst 9731 16137 132 35615 3459
mp 35448 35603 35616
intro 35617
intro 35618
mp 35229 3459 3459
intro 35620
intro 35621
mp 35231 3459 35622
intro 35623
dne 35624
mp 35229 35619 35625
intro 35626
mp 35228 3459 3459
intro 35628
intro 35629
mp 35231 3459 35630
intro 35631
dne 35632
mp 35228 35627 35633
intro 35634
mp 35232 3459 3459
intro 35636
intro 35637
mp 35234 3459 35638
intro 35639
dne 35640
mp 35232 35635 35641
intro 35642
mp 2496 3459 3459
intro 35644
intro 35645
mp 35234 3459 35646
intro 35647
dne 35648
mp 2496 35643 35649
intro 35650
mp 35235 35651 3459
mp 35455 3459 35652
intro 35653
gen 35654
mp 35237 3459 35655
intro 35656
dne 35657
mp 35451 3459 35658
intro 35659
gen 35660
mp 35240 35447 35661
intro 35662
dne 35663
intro 35664
mp 35176 3459 3459
intro 35666
intro 35667
mp 35178 3459 35668
intro 35669
dne 35670
mp 35176 35665 35671
intro 35672
mp 35175 3459 3459
intro 35674
intro 35675
mp 35178 3459 35676
intro 35677
dne 35678
mp 35175 35673 35679
intro 35680
mp 35179 3459 3459
intro 35682
intro 35683
mp 35181 3459 35684
intro 35685
dne 35686
mp 35179 35681 35687
intro 35688
mp 35181 3459 18493
intro 35690
dne 35691
mp 17015 35689 35692
intro 35693
mp 35182 35694 3459
mp 35227 3459 35695
intro 35696
gen 35697
mp 35184 3459 35698
intro 35699
dne 35700
mp 31638 3459 35701
intro 35702
gen 35703
mp 35187 35223 35704
intro 35705
dne 35706
intro 35707
intro 35708
gen 35709
gen 35710
gen 35711
gen 35712
intro 35713
gen 35714
mp 35003 35174 35715
gen 35716
gen 35717
mp 1474 34975 35718
intro 35719
= 11450 1389
imp 35721 89
all 35722
imp 35723 89
= 174 11449
imp 35725 89
all 35726
imp 35727 89
= 255 11459
imp 35729 89
all 35730
imp 35731 89
imp 11468 1611
imp 35732 35733
+ 21439 391
spec 9289 11471 9290
spec 35734 35735 35736
+ 1987 1
= 35738 11449
imp 35739 89
all 35740
imp 35741 89
= 174 1987
imp 35743 89
all 35744
imp 35745 89
= 255 21027
imp 35747 89
all 35748
imp 35749 89
+ 21027 1
= 35751 5
imp 35752 89
all 35753
imp 35754 89
imp 35755 1611
imp 35750 35756
spec 9289 22126 9290
spec 35757 11471 35758
= 6 22126
= 173 1
imp 35761 1611
spec 115 6 3459
spec 35762 22126 35763
= 1 1987
subst 35765 22126 11964 22157 25216
= 1987 1
s 33015
s 32898
= 35769 198
refl 35768
law 35771
subst 35770 33015 5 33018 35772
addS 5 0
law 35774
subst 35767 35768 6 35773 35775
subst 35765 22126 6 35776 25216
subst 35761 22126 11964 22157 35777
subst 35761 11964 22126 35766 35778
mp 35760 35764 35779
mp 35746 35759 35780
= 11450 11449
imp 35782 89
all 35783
imp 35784 89
= 35751 11459
imp 35786 89
all 35787
imp 35788 89
imp 11468 35755
imp 35789 35790
+ 132 51
+ 35792 1
= 35793 17
imp 35794 89
all 35795
imp 35796 89
= 35793 5
imp 35798 89
all 35799
imp 35800 89
imp 113 35801
imp 35797 35802
all 35803
spec 130 22126 3459
spec 35804 11471 35805
spec 35791 11471 35806
= 35751 140
imp 35808 89
all 35809
imp 35810 89
imp 382 35811
imp 32773 35812
= 139 7653
imp 35814 89
all 35815
imp 35816 89
imp 113 35817
imp 16408 35818
all 35819
= 32785 140
imp 35821 89
all 35822
imp 35823 89
imp 113 35824
imp 16949 35825
all 35826
all 35827
spec 149 5 3459
spec 35828 5 35829
spec 35820 51 35830
spec 35813 5 35831
mp 12651 35832 12684
imp 6797 17478
all 35834
all 35835
all 35836
imp 35837 7700
imp 35838 89
imp 35839 89
imp 253 35840
imp 35841 89
imp 35842 89
imp 237 35843
imp 35844 89
imp 35845 89
all 35846
imp 35847 89
imp 35848 89
all 35849
imp 35850 89
imp 35851 89
all 35852
imp 35853 89
imp 35854 89
all 35855
imp 35856 89
imp 35857 641
imp 1248 378
all 35859
imp 893 1517
all 35861
all 35862
all 35863
imp 35864 975
imp 35865 89
imp 35866 89
imp 253 35867
imp 35868 89
imp 35869 89
imp 237 35870
imp 35871 89
imp 35872 89
all 35873
imp 35874 89
imp 35875 89
all 35876
imp 35877 89
imp 35878 89
all 35879
imp 35880 89
imp 35881 89
all 35882
imp 35883 89
imp 35884 378
all 35885
all 35886
= 222 260
imp 35888 89
all 35889
imp 35890 89
imp 893 17638
all 35892
all 35893
all 35894
imp 35895 975
imp 35896 89
imp 35897 89
imp 253 35898
imp 35899 89
imp 35900 89
imp 237 35901
imp 35902 89
imp 35903 89
all 35904
imp 35905 89
imp 35906 89
all 35907
imp 35908 89
imp 35909 89
all 35910
imp 35911 89
imp 35912 89
all 35913
imp 35914 89
imp 35915 378
all 35916
all 35917
all 35918
imp 35891 35919
spec 1381 132 3459
spec 35920 117 35921
mp 1386 35922 3459
spec 35887 17 35923
spec 35860 5 35924
spec 35858 1 35925
mp 995 35926 3459
mp 378 35833 35927
mp 35742 35807 35928
= 11471 11471
spec 11935 11471 11936
refl 11471
law 35932
mp 35930 35931 35933
mp 35785 35929 35934
mp 35742 35781 35935
mp 35728 35737 35936
+ 1387 1
= 35938 1389
imp 35939 89
all 35940
imp 35941 89
= 11450 1387
imp 35943 89
all 35944
imp 35945 89
= 11464 3093
imp 35947 89
all 35948
imp 35949 89
= 23968 5
imp 35951 89
all 35952
imp 35953 89
imp 35954 11468
imp 35950 35955
+ 25174 1
= 35957 17
imp 35958 89
all 35959
imp 35960 89
= 35957 5
imp 35962 89
all 35963
imp 35964 89
imp 113 35965
imp 35961 35966
all 35967
spec 130 11471 3459
spec 35968 21439 35969
spec 35956 35735 35970
* 17 221
+ 35972 1
= 35973 1387
imp 35974 89
all 35975
imp 35976 89
= 11450 35972
imp 35978 89
all 35979
imp 35980 89
* 117 221
= 11464 35982
imp 35983 89
all 35984
imp 35985 89
+ 35982 1
= 35987 5
imp 35988 89
all 35989
imp 35990 89
imp 35991 11468
imp 35986 35992
* 5 221
spec 35968 35994 35969
spec 35993 21439 35995
= 11471 35994
spec 11935 35994 11936
= 1 35972
= 35972 1
* 5 11940
* 17 11940
= 36002 1
+ 20650 20650
+ 30106 30106
= 36005 1
+ 5 20650
+ 17 30106
= 36008 25
spec 53 5 3459
refl 36007
law 36011
subst 36009 20650 5 36010 36012
+ 1 30106
= 36005 36014
refl 36004
law 36016
subst 36015 20650 5 36010 36017
subst 36006 36007 11471 36013 36018
* 17 238
+ 30106 70
= 36020 36021
spec 29280 51 29281
spec 36022 51 36023
subst 36003 36004 11471 36019 36024
= 35972 70
refl 35994
law 36027
subst 36026 221 11940 11990 36028
subst 36000 36001 11471 36025 36029
subst 35999 35994 11471 36030 36028
mp 35997 35998 36031
mp 35981 35996 36032
= 35938 1387
imp 36034 89
all 36035
imp 36036 89
= 35987 3093
imp 36038 89
all 36039
imp 36040 89
imp 35954 35991
imp 36041 36042
* 132 221
+ 36044 1
= 36045 17
imp 36046 89
all 36047
imp 36048 89
= 36045 5
imp 36050 89
all 36051
imp 36052 89
imp 113 36053
imp 36049 36054
all 36055
spec 130 35994 3459
spec 36056 21439 36057
spec 36043 21439 36058
= 35987 153
imp 36060 89
all 36061
imp 36062 89
imp 16653 36063
imp 32773 36064
= 152 1388
imp 36066 89
all 36067
imp 36068 89
imp 113 36069
imp 16408 36070
all 36071
= 31243 153
imp 36073 89
all 36074
imp 36075 89
imp 113 36076
imp 16949 36077
all 36078
all 36079
spec 162 5 3459
spec 36080 5 36081
spec 36072 221 36082
spec 36065 132 36083
mp 12651 36084 12684
mp 1386 36085 3459
mp 35977 36059 36086
= 21439 21439
= 1387 1
imp 36089 35954
spec 115 21439 3459
spec 36090 21439 36091
refl 21439
law 36093
mp 36088 36092 36094
mp 36037 36087 36095
mp 35977 36033 36096
mp 35946 35971 36097
+ 1387 0
+ 36099 1
= 36100 1389
imp 36101 89
all 36102
imp 36103 89
= 35938 36099
imp 36105 89
all 36106
imp 36107 89
= 23968 16506
imp 36109 89
all 36110
imp 36111 89
+ 16506 1
= 36113 5
imp 36114 89
all 36115
imp 36116 89
imp 36117 35954
imp 36112 36118
= 16497 17
imp 36120 89
all 36121
imp 36122 89
= 16497 5
imp 36124 89
all 36125
imp 36126 89
imp 113 36127
imp 36123 36128
all 36129
+ 21439 0
spec 130 21439 3459
spec 36130 36131 36132
spec 36119 35735 36133
= 21439 36131
spec 36090 36131 36091
= 1 36099
add0 21439
law 36138
refl 36131
law 36140
subst 36137 36131 21439 36139 36141
mp 36135 36136 36142
mp 36108 36134 36143
+ 1389 1
= 36145 1389
imp 36146 89
all 36147
imp 36148 89
= 36113 3095
imp 36150 89
all 36151
imp 36152 89
+ 3095 1
= 36154 5
imp 36155 89
all 36156
imp 36157 89
imp 36158 36117
imp 36153 36159
+ 16508 1
= 36161 17
imp 36162 89
all 36163
imp 36164 89
= 36161 5
imp 36166 89
all 36167
imp 36168 89
imp 113 36169
imp 36165 36170
all 36171
spec 130 36131 3459
spec 36172 35735 36173
spec 36160 35735 36174
= 2 1388
imp 36176 89
all 36177
imp 36178 89
= 23968 3093
imp 36180 89
all 36181
imp 36182 89
+ 3093 5
= 36113 36184
imp 36185 89
all 36186
imp 36187 89
imp 102 36188
imp 36183 36189
+ 15837 17
+ 36191 1
+ 15837 5
= 36192 36193
imp 36194 89
all 36195
imp 36196 89
imp 113 36197
imp 16563 36198
all 36199
= 16564 117
imp 36201 89
all 36202
imp 36203 89
+ 15934 17
+ 36205 1
= 36206 140
imp 36207 89
all 36208
imp 36209 89
imp 113 36210
imp 36204 36211
all 36212
all 36213
spec 149 21439 3459
spec 36214 21439 36215
spec 36200 0 36216
spec 36190 391 36217
spec 97 21439 3459
mp 36037 36218 36219
spec 102 391 3459
mp 36179 36220 36221
mp 36104 36175 36222
= 35735 35735
= 1389 1
imp 36225 36158
spec 115 35735 3459
spec 36226 35735 36227
refl 35735
law 36229
mp 36224 36228 36230
mp 36149 36223 36231
mp 36104 36144 36232
mp 35942 36098 36233
mp 35724 35937 36234
mp 1393 3459 36235
= 16627 1395
imp 36237 89
all 36238
imp 36239 89
= 7 11964
imp 36241 89
all 36242
imp 36243 89
= 174 22131
imp 36245 89
all 36246
imp 36247 89
+ 22131 1
= 36249 5
imp 36250 89
all 36251
imp 36252 89
imp 36253 191
imp 36248 36254
+ 5 22213
spec 32641 238 32642
spec 36255 36256 36257
= 198 238
= 6 1
imp 36260 191
spec 115 198 3459
spec 36261 238 36262
spec 15 1 3459
spec 14 51 36264
= 1 22126
= 22126 1
s 20661
= 35768 198
refl 36268
law 36270
subst 36269 20661 1 20663 36271
addS 1 0
law 36273
subst 36267 36268 198 36272 36274
refl 2008
law 36276
subst 36266 2008 198 36275 36277
subst 36260 2008 238 36265 36278
mp 36259 36263 36279
mp 36244 36258 36280
+ 1395 1
= 36282 1395
imp 36283 89
all 36284
imp 36285 89
= 36249 3098
imp 36287 89
all 36288
imp 36289 89
+ 3098 1
= 36291 5
imp 36292 89
all 36293
imp 36294 89
imp 36295 36253
imp 36290 36296
+ 30103 1
= 36298 17
imp 36299 89
all 36300
imp 36301 89
= 36298 5
imp 36303 89
all 36304
imp 36305 89
imp 113 36306
imp 36302 36307
all 36308
spec 130 238 3459
spec 36309 36256 36310
spec 36297 36256 36311
= 8 1394
imp 36313 89
all 36314
imp 36315 89
= 36249 140
imp 36317 89
all 36318
imp 36319 89
imp 113 36320
imp 641 36321
= 36249 7653
imp 36323 89
all 36324
imp 36325 89
imp 113 36326
imp 511 36327
all 36328
all 36322
all 36330
spec 149 51 3459
spec 36331 5 36332
spec 36329 1 36333
spec 36322 22213 36334
mp 378 36335 35927
+ 20650 1
= 36337 1394
imp 36338 89
all 36339
imp 36340 89
= 8 20650
imp 36342 89
all 36343
imp 36344 89
= 25 30106
imp 36346 89
all 36347
imp 36348 89
+ 30106 1
= 36350 5
imp 36351 89
all 36352
imp 36353 89
imp 36354 113
imp 36349 36355
spec 129 52 34612
spec 36356 22213 36357
= 1 52
spec 115 1 3459
spec 114 52 36360
= 1 20650
refl 52
law 36363
subst 36362 52 1 20655 36364
mp 36359 36361 36365
mp 36345 36358 36366
+ 1394 1
= 36368 1394
imp 36369 89
all 36370
imp 36371 89
= 36350 3097
imp 36373 89
all 36374
imp 36375 89
= 30901 5
imp 36377 89
all 36378
imp 36379 89
imp 36380 36354
imp 36376 36381
+ 30108 1
= 36383 17
imp 36384 89
all 36385
imp 36386 89
= 36383 5
imp 36388 89
all 36389
imp 36390 89
imp 113 36391
imp 36387 36392
all 36393
spec 130 52 3459
spec 36394 22213 36395
spec 36382 22213 36396
= 36350 69
imp 36398 89
all 36399
imp 36400 89
imp 382 36401
imp 12651 36402
= 1837 153
imp 36404 89
all 36405
imp 36406 89
imp 113 36407
imp 32773 36408
all 36409
spec 162 1 3459
spec 161 1 36411
spec 36410 51 36412
spec 36403 132 36413
mp 97 36414 20596
= 238 221
imp 36416 89
all 36417
imp 36418 89
imp 16653 382
imp 36419 36420
spec 16954 221 16955
spec 36421 132 36422
spec 107 51 3459
mp 36419 36423 36424
mp 1386 36425 3459
mp 13302 36415 36426
mp 36341 36397 36427
= 22213 22213
= 1394 1
imp 36430 36380
spec 115 22213 3459
spec 36431 22213 36432
refl 22213
law 36434
mp 36429 36433 36435
mp 36372 36428 36436
mp 36341 36367 36437
mp 36316 36336 36438
mp 36240 36312 36439
= 36256 36256
= 1395 1
imp 36442 36295
spec 115 36256 3459
spec 36443 36256 36444
refl 36256
law 36446
mp 36441 36445 36447
mp 36286 36440 36448
mp 36240 36281 36449
mp 1399 36236 36450
intro 36451
intro 36452
intro 36453
gen 36454
gen 36455
gen 36456
gen 36457
gen 36458
mp 1409 35720 36459
intro 36460
imp 1145 378
all 36462
all 36463
imp 1378 36464
all 36465
imp 1363 378
all 36467
all 36468
ind 1378
spec 373 0 3459
subst 382 51 5 28712 36471
intro 36472
gen 36473
gen 36474
mp 36469 36470 36475
+ 17792 1
= 36477 17793
imp 36478 89
all 36479
imp 36480 89
= 238 17792
imp 36482 89
all 36483
imp 36484 89
= 238 17800
imp 36486 89
all 36487
imp 36488 89
= 32346 5
imp 36490 89
all 36491
imp 36492 89
imp 36493 382
imp 36489 36494
spec 16954 1249 16955
spec 36495 1251 36496
= 238 153
imp 36498 89
all 36499
imp 36500 89
imp 382 36501
imp 641 36502
spec 389 5 3459
spec 36503 260 36504
imp 17785 641
imp 17015 378
all 36507
spec 36508 5 3459
spec 36506 1 36509
mp 1248 36510 3459
mp 378 36505 36511
= 238 51
imp 36513 89
all 36514
imp 36515 89
imp 382 382
imp 36516 36517
spec 16954 51 16955
spec 36518 260 36519
mp 36516 36520 36471
spec 36421 260 36422
mp 36419 36522 36424
mp 3122 36523 3459
mp 2885 36521 36524
mp 2885 36512 36525
mp 36485 36497 36526
+ 17792 0
+ 36528 1
= 36529 17793
imp 36530 89
all 36531
imp 36532 89
= 36477 36528
imp 36534 89
all 36535
imp 36536 89
+ 17800 0
= 32346 36538
imp 36539 89
all 36540
imp 36541 89
+ 36538 1
= 36543 5
imp 36544 89
all 36545
imp 36546 89
imp 36547 36493
imp 36542 36548
= 32350 17
imp 36550 89
all 36551
imp 36552 89
= 32350 5
imp 36554 89
all 36555
imp 36556 89
imp 113 36557
imp 36553 36558
all 36559
+ 1249 0
spec 130 1249 3459
spec 36560 36561 36562
spec 36549 1251 36563
= 1249 36561
= 17792 1
imp 36566 36493
spec 115 1249 3459
spec 36567 36561 36568
= 1 36528
add0 1249
law 36571
refl 36561
law 36573
subst 36570 36561 1249 36572 36574
mp 36565 36569 36575
mp 36537 36564 36576
+ 17793 1
= 36578 17793
imp 36579 89
all 36580
imp 36581 89
+ 17800 24789
= 36543 36583
imp 36584 89
all 36585
imp 36586 89
+ 36583 1
= 36588 5
imp 36589 89
all 36590
imp 36591 89
imp 36592 36547
imp 36587 36593
+ 23186 0
+ 36595 1
= 36596 17
imp 36597 89
all 36598
imp 36599 89
= 36596 5
imp 36601 89
all 36602
imp 36603 89
imp 113 36604
imp 36600 36605
all 36606
spec 130 36561 3459
spec 36607 1251 36608
spec 36594 1251 36609
= 2 14963
imp 36611 89
all 36612
imp 36613 89
= 36477 17792
imp 36615 89
all 36616
imp 36617 89
= 32346 17800
imp 36619 89
all 36620
imp 36621 89
+ 17800 5
= 36543 36623
imp 36624 89
all 36625
imp 36626 89
imp 102 36627
imp 36622 36628
= 32350 23186
imp 36630 89
all 36631
imp 36632 89
+ 23186 17
+ 36634 1
= 36635 32367
imp 36636 89
all 36637
imp 36638 89
imp 113 36639
imp 36633 36640
all 36641
+ 23197 1
= 36643 117
imp 36644 89
all 36645
imp 36646 89
+ 23197 17
+ 36648 1
= 36649 140
imp 36650 89
all 36651
imp 36652 89
imp 113 36653
imp 36647 36654
all 36655
all 36656
spec 149 1249 3459
spec 36657 1249 36658
spec 36642 0 36659
spec 36629 1250 36660
spec 97 1249 3459
mp 36618 36661 36662
spec 102 1250 3459
mp 36614 36663 36664
mp 36533 36610 36665
= 1251 1251
= 17793 1
imp 36668 36592
spec 115 1251 3459
spec 36669 1251 36670
refl 1251
law 36672
mp 36667 36671 36673
mp 36582 36666 36674
mp 36533 36577 36675
mp 36481 36527 36676
subst 382 1251 117 28759 36677
intro 36678
mp 1255 36679 17893
intro 36680
mp 1252 36681 17901
intro 36682
mp 1258 36683 17909
intro 36684
mp 1248 36685 17917
intro 36686
mp 1261 36687 3459
mp 511 3459 36688
intro 36689
gen 36690
mp 1263 3459 36691
intro 36692
dne 36693
mp 641 3459 36694
intro 36695
gen 36696
mp 1266 17733 36697
intro 36698
dne 36699
intro 36700
gen 36701
gen 36702
intro 36703
gen 36704
mp 36466 36476 36705
intro 36706
gen 36707
gen 36708
mp 1382 36461 36709
intro 36710
imp 1831 89
imp 28625 36712
imp 36713 89
imp 17131 89
imp 17223 12872
imp 36716 89
= 283 51
imp 36718 3127
imp 36719 89
s 25179
= 1424 36721
imp 36722 89
all 36723
imp 36724 89
* 1 36721
+ 36726 267
= 283 36727
imp 36728 89
all 36729
imp 36730 89
imp 36731 89
imp 36725 36732
imp 36733 89
= 7 36721
imp 36735 89
all 36736
imp 36737 89
+ 36726 5
= 283 36739
imp 36740 89
all 36741
imp 36742 89
imp 36743 89
imp 36738 36744
imp 36745 89
imp 36746 18987
imp 36734 36747
s 22138
= 174 36749
imp 36750 89
all 36751
imp 36752 89
* 1 36749
+ 36754 17
= 260 36755
imp 36756 89
all 36757
imp 36758 89
imp 36759 89
imp 36753 36760
imp 36761 89
= 7 36749
imp 36763 89
all 36764
imp 36765 89
+ 36754 5
= 260 36767
imp 36768 89
all 36769
imp 36770 89
imp 36771 89
imp 36766 36772
imp 36773 89
imp 36774 109
imp 36762 36775
all 36776
= 7 262
imp 36778 89
all 36779
imp 36780 89
+ 268 5
= 267 36782
imp 36783 89
all 36784
imp 36785 89
imp 36786 89
imp 36781 36787
imp 36788 89
imp 36789 109
imp 276 36790
all 36791
all 36792
= 295 610
imp 36794 89
all 36795
imp 36796 89
imp 36797 89
imp 609 36798
imp 36799 89
= 295 285
imp 36801 89
all 36802
imp 36803 89
imp 36804 89
imp 282 36805
imp 36806 89
imp 36807 109
imp 36800 36808
all 36809
all 36810
all 36811
spec 764 117 3459
spec 36812 17 36813
spec 36793 0 36814
spec 36777 283 36815
spec 36748 51 36816
mp 1327 36817 3459
mp 237 36818 3459
mp 36718 3459 36819
s 11945
= 939 36821
imp 36822 89
all 36823
imp 36824 89
* 1 36821
+ 36826 260
= 117 36827
imp 36828 89
all 36829
imp 36830 89
imp 36831 89
imp 36825 36832
imp 36833 89
= 7 36821
imp 36835 89
all 36836
imp 36837 89
+ 36826 5
= 117 36839
imp 36840 89
all 36841
imp 36842 89
imp 36843 89
imp 36838 36844
imp 36845 89
imp 36846 31663
imp 36834 36847
= 174 224
imp 36849 89
all 36850
imp 36851 89
+ 229 17
= 132 36853
imp 36854 89
all 36855
imp 36856 89
imp 36857 89
imp 36852 36858
imp 36859 89
= 7 224
imp 36861 89
all 36862
imp 36863 89
+ 229 5
= 132 36865
imp 36866 89
all 36867
imp 36868 89
imp 36869 89
imp 36864 36870
imp 36871 89
imp 36872 109
imp 36860 36873
all 36874
= 260 610
imp 36876 89
all 36877
imp 36878 89
imp 36879 89
imp 609 36880
imp 36881 89
= 260 285
imp 36883 89
all 36884
imp 36885 89
imp 36886 89
imp 282 36887
imp 36888 89
imp 36889 109
imp 36882 36890
all 36891
all 36892
all 36893
spec 764 5 3459
spec 36894 1 36895
spec 762 0 36896
spec 36875 132 36897
spec 36848 0 36898
mp 1339 36899 3459
mp 253 36900 3459
mp 3126 36820 36901
intro 36902
intro 36903
mp 1339 3459 3459
intro 36905
intro 36906
mp 1341 3459 36907
intro 36908
dne 36909
mp 1339 36904 36910
intro 36911
mp 1327 3459 3459
intro 36913
intro 36914
mp 1341 3459 36915
intro 36916
dne 36917
mp 1327 36912 36918
intro 36919
mp 1342 3459 3459
intro 36921
intro 36922
mp 1344 3459 36923
intro 36924
dne 36925
mp 1342 36920 36926
intro 36927
mp 1315 3459 3459
intro 36929
intro 36930
mp 1344 3459 36931
intro 36932
dne 36933
mp 1315 36928 36934
intro 36935
mp 1345 3459 3459
intro 36937
intro 36938
mp 1347 3459 36939
intro 36940
dne 36941
mp 1345 36936 36942
intro 36943
mp 253 3459 3459
intro 36945
intro 36946
mp 1347 3459 36947
intro 36948
dne 36949
mp 253 36944 36950
intro 36951
mp 1348 3459 3459
intro 36953
intro 36954
mp 1350 3459 36955
intro 36956
dne 36957
mp 1348 36952 36958
intro 36959
mp 237 3459 3459
intro 36961
intro 36962
mp 1350 3459 36963
intro 36964
dne 36965
mp 237 36960 36966
intro 36967
mp 1351 36968 3459
mp 36720 3459 36969
intro 36970
gen 36971
mp 1353 3459 36972
intro 36973
dne 36974
mp 36717 3459 36975
intro 36976
gen 36977
mp 1356 3459 36978
intro 36979
dne 36980
mp 36715 3459 36981
intro 36982
gen 36983
mp 1359 3459 36984
intro 36985
dne 36986
mp 36714 3459 36987
intro 36988
gen 36989
mp 1362 3459 36990
intro 36991
dne 36992
intro 36993
gen 36994
gen 36995
gen 36996
gen 36997
mp 1371 36711 36998
intro 36999
= 117 17521
imp 37001 89
imp 17520 37002
imp 37003 89
imp 37004 89
imp 1603 37005
imp 37006 89
imp 37007 89
all 37008
imp 37009 89
imp 37010 89
all 37011
imp 37012 89
imp 35187 89
= 283 17603
imp 37015 89
imp 35208 37016
imp 37017 89
imp 37018 89
imp 17963 37019
imp 37020 89
imp 37021 89
all 37022
imp 37023 89
imp 37024 89
all 37025
imp 37026 89
= 267 17977
= 260 17710
imp 37029 89
imp 37028 37030
imp 37031 89
imp 37032 89
imp 2496 37033
imp 37034 89
imp 37035 89
all 37036
imp 37037 89
imp 37038 89
all 37039
imp 37040 89
* 1410 132
s 37042
= 7 37043
imp 37044 89
all 37045
imp 37046 89
* 1 37043
+ 37048 5
= 283 37049
imp 37050 89
all 37051
imp 37052 89
imp 37053 89
imp 37047 37054
imp 37055 89
imp 37056 89
all 37057
= 7 532
imp 37059 89
all 37060
imp 37061 89
* 1 532
+ 37063 5
= 260 37064
imp 37065 89
all 37066
imp 37067 89
imp 37068 89
imp 37062 37069
imp 37070 89
imp 37071 89
all 37072
imp 37073 89
= 267 470
imp 37075 89
all 37076
imp 37077 89
imp 37078 89
imp 459 37079
imp 37080 89
imp 37081 89
all 37082
imp 37083 89
all 37084
spec 487 117 3459
spec 37085 17 37086
spec 37074 260 37087
= 295 18036
= 267 18039
imp 37090 89
imp 37089 37091
imp 37092 89
imp 37093 89
imp 18250 37094
imp 37095 89
imp 37096 89
all 37097
imp 37098 89
imp 37099 89
all 37100
imp 37101 89
= 7 1196
imp 37103 89
all 37104
imp 37105 89
+ 1201 5
= 132 37107
imp 37108 89
all 37109
imp 37110 89
imp 37111 89
imp 37106 37112
imp 37113 89
imp 37114 89
all 37115
imp 878 89
all 37117
imp 37118 89
= 260 470
imp 37120 89
all 37121
imp 37122 89
imp 37123 89
imp 459 37124
imp 37125 89
imp 37126 89
all 37127
imp 37128 89
all 37129
spec 487 17 3459
spec 37130 5 37131
spec 37119 267 37132
= 293 26081
= 295 18103
imp 37135 89
imp 37134 37136
imp 37137 89
imp 37138 89
imp 18297 37139
imp 37140 89
imp 37141 89
all 37142
imp 37143 89
imp 37144 89
all 37145
imp 37146 89
= 295 35588
= 267 35609
imp 37149 89
imp 37148 37150
imp 37151 89
imp 37152 89
imp 35503 37153
imp 37154 89
imp 37155 89
all 37156
imp 37157 89
spec 37145 5 3459
spec 37156 1 3459
= 293 230
imp 37161 89
all 37162
imp 37163 89
imp 37164 89
imp 228 37165
imp 37166 89
= 894 269
imp 37168 89
all 37169
imp 37170 89
imp 37171 89
imp 266 37172
imp 37173 89
= 894 2031
imp 37175 89
all 37176
imp 37177 89
imp 37178 89
imp 2030 37179
imp 37180 89
imp 37181 2055
imp 37182 89
imp 292 37183
imp 37174 37184
imp 2374 37185
all 37186
all 37187
all 37188
= 956 2381
imp 37190 89
all 37191
imp 37192 89
+ 2386 283
= 293 37194
imp 37195 89
all 37196
imp 37197 89
imp 37198 89
imp 37193 37199
imp 37200 89
= 708 2396
imp 37202 89
all 37203
imp 37204 89
+ 2401 132
= 17 37206
imp 37207 89
all 37208
imp 37209 89
imp 37210 89
imp 37205 37211
imp 37212 89
imp 37213 89
imp 37201 37214
imp 37215 89
imp 37216 89
imp 37189 37217
imp 37218 89
imp 37219 89
imp 253 37220
imp 37221 89
imp 37222 89
imp 37167 37223
imp 37224 89
imp 37225 89
all 37226
imp 37227 89
imp 37228 89
all 37229
imp 37230 89
imp 37231 89
all 37232
imp 37233 89
spec 2494 283 3459
s 17369
= 222 37236
imp 37237 89
all 37238
imp 37239 89
* 1 37236
+ 37241 51
= 295 37242
imp 37243 89
all 37244
imp 37245 89
imp 37246 89
imp 37240 37247
imp 37248 89
* 254 889
s 37250
= 174 37251
imp 37252 89
all 37253
imp 37254 89
* 1 37251
+ 37256 17
= 896 37257
imp 37258 89
all 37259
imp 37260 89
imp 37261 89
imp 37255 37262
imp 37263 89
* 300 889
s 37265
= 15852 37266
imp 37267 89
all 37268
imp 37269 89
* 1 37266
+ 37271 15850
= 896 37272
imp 37273 89
all 37274
imp 37275 89
imp 37276 89
imp 37270 37277
imp 37278 89
imp 37279 15881
imp 37280 89
imp 292 37281
imp 37264 37282
imp 2270 37283
all 37284
all 37285
all 37286
* 2315 267
s 37288
= 708 37289
imp 37290 89
all 37291
imp 37292 89
* 1 37289
+ 37294 132
= 295 37295
imp 37296 89
all 37297
imp 37298 89
imp 37299 89
imp 37293 37300
imp 37301 89
= 255 2333
imp 37303 89
all 37304
imp 37305 89
+ 2338 117
= 17 37307
imp 37308 89
all 37309
imp 37310 89
imp 37311 89
imp 37306 37312
imp 37313 89
imp 37314 89
imp 37302 37315
imp 37316 89
imp 37317 89
imp 37287 37318
imp 37319 89
imp 37320 89
imp 253 37321
imp 37322 89
imp 37323 89
imp 37249 37324
imp 37325 89
imp 37326 89
all 37327
imp 37328 89
imp 37329 89
all 37330
imp 37331 89
spec 37232 132 3459
s 17379
= 222 37334
imp 37335 89
all 37336
imp 37337 89
* 1 37334
+ 37339 51
= 267 37340
imp 37341 89
all 37342
imp 37343 89
imp 37344 89
imp 37338 37345
imp 37346 89
= 283 246
imp 37348 89
all 37349
imp 37350 89
imp 37351 89
imp 244 37352
imp 37353 89
* 254 293
s 37355
= 174 37356
imp 37357 89
all 37358
imp 37359 89
* 1 37356
+ 37361 17
= 889 37362
imp 37363 89
all 37364
imp 37365 89
imp 37366 89
imp 37360 37367
imp 37368 89
* 300 293
s 37370
= 1484 37371
imp 37372 89
all 37373
imp 37374 89
* 1 37371
+ 37376 1482
= 889 37377
imp 37378 89
all 37379
imp 37380 89
imp 37381 89
imp 37375 37382
imp 37383 89
= 295 1505
imp 37385 89
all 37386
imp 37387 89
imp 37388 89
imp 1504 37389
imp 37390 89
imp 37391 89
imp 37384 37392
imp 37393 89
imp 36807 37394
imp 37369 37395
imp 1545 37396
all 37397
all 37398
all 37399
* 996 260
s 37401
= 255 37402
imp 37403 89
all 37404
imp 37405 89
* 1 37402
+ 37407 117
= 267 37408
imp 37409 89
all 37410
imp 37411 89
imp 37412 89
imp 37406 37413
imp 37414 89
= 174 1566
imp 37416 89
all 37417
imp 37418 89
+ 1571 17
= 283 37420
imp 37421 89
all 37422
imp 37423 89
imp 37424 89
imp 37419 37425
imp 37426 89
imp 37427 89
imp 37415 37428
imp 37429 89
imp 37430 89
imp 37400 37431
imp 37432 89
imp 37433 89
imp 37354 37434
imp 37435 89
imp 37436 89
imp 37347 37437
imp 37438 89
imp 37439 89
all 37440
imp 37441 89
spec 37330 117 3459
= 222 36749
imp 37444 89
all 37445
imp 37446 89
+ 36754 51
= 260 37448
imp 37449 89
all 37450
imp 37451 89
imp 37452 89
imp 37447 37453
imp 37454 89
= 238 224
imp 37456 89
all 37457
imp 37458 89
+ 229 0
= 132 37460
imp 37461 89
all 37462
imp 37463 89
imp 37464 89
imp 37459 37465
imp 37466 89
* 254 295
s 37468
= 174 37469
imp 37470 89
all 37471
imp 37472 89
* 1 37469
+ 37474 17
= 293 37475
imp 37476 89
all 37477
imp 37478 89
imp 37479 89
imp 37473 37480
imp 37481 89
* 300 295
s 37483
= 1156 37484
imp 37485 89
all 37486
imp 37487 89
* 1 37484
+ 37489 1154
= 293 37490
imp 37491 89
all 37492
imp 37493 89
imp 37494 89
imp 37488 37495
imp 37496 89
= 1172 302
imp 37498 89
all 37499
imp 37500 89
+ 307 1170
= 267 37502
imp 37503 89
all 37504
imp 37505 89
imp 37506 89
imp 37501 37507
imp 37508 89
imp 37509 89
imp 37497 37510
imp 37511 89
imp 36789 37512
imp 37482 37513
imp 1149 37514
all 37515
all 37516
all 37517
* 1194 283
s 37519
= 174 37520
imp 37521 89
all 37522
imp 37523 89
* 1 37520
+ 37525 17
= 260 37526
imp 37527 89
all 37528
imp 37529 89
imp 37530 89
imp 37524 37531
imp 37532 89
imp 37533 37115
imp 37534 89
imp 37535 89
imp 37518 37536
imp 37537 89
imp 37538 89
imp 37467 37539
imp 37540 89
imp 37541 89
imp 37455 37542
imp 37543 89
spec 37440 17 3459
mp 37455 3459 3459
mp 37467 3459 3459
= 708 2442
imp 37548 89
all 37549
imp 37550 89
* 707 293
s 37552
= 255 37553
imp 37554 89
all 37555
imp 37556 89
* 1 37553
+ 37558 117
= 889 37559
imp 37560 89
all 37561
imp 37562 89
imp 37563 89
imp 37557 37564
imp 37565 89
* 707 267
s 37567
= 7 37568
imp 37569 89
all 37570
imp 37571 89
* 1 37568
+ 37573 5
= 295 37574
imp 37575 89
all 37576
imp 37577 89
imp 37578 89
imp 37572 37579
imp 37580 89
* 117 1479
+ 37582 1481
s 37583
+ 37584 1
s 707
* 37586 293
s 37587
= 37585 37588
imp 37589 89
all 37590
imp 37591 89
* 1 37588
+ 37593 37583
= 889 37594
imp 37595 89
all 37596
imp 37597 89
imp 37598 89
imp 37592 37599
imp 37600 89
+ 117 1497
s 37602
+ 37603 1
* 37586 267
s 37605
= 37604 37606
imp 37607 89
all 37608
imp 37609 89
* 1 37606
+ 37611 37602
= 295 37612
imp 37613 89
all 37614
imp 37615 89
imp 37616 89
imp 37610 37617
imp 37618 89
imp 37619 89
imp 37601 37620
imp 37621 89
imp 37581 37622
imp 37566 37623
imp 37551 37624
= 956 2720
imp 37626 89
all 37627
imp 37628 89
* 709 889
s 37630
= 174 37631
imp 37632 89
all 37633
imp 37634 89
* 1 37631
+ 37636 17
= 896 37637
imp 37638 89
all 37639
imp 37640 89
imp 37641 89
imp 37635 37642
imp 37643 89
* 709 295
s 37645
= 7 37646
imp 37647 89
all 37648
imp 37649 89
* 1 37646
+ 37651 5
= 293 37652
imp 37653 89
all 37654
imp 37655 89
imp 37656 89
imp 37650 37657
imp 37658 89
s 709
* 37660 889
s 37661
= 15852 37662
imp 37663 89
all 37664
imp 37665 89
* 1 37662
+ 37667 15850
= 896 37668
imp 37669 89
all 37670
imp 37671 89
imp 37672 89
imp 37666 37673
imp 37674 89
* 37660 295
s 37676
= 15868 37677
imp 37678 89
all 37679
imp 37680 89
* 1 37677
+ 37682 15866
= 293 37683
imp 37684 89
all 37685
imp 37686 89
imp 37687 89
imp 37681 37688
imp 37689 89
imp 37690 89
imp 37675 37691
imp 37692 89
imp 37659 37693
imp 37644 37694
imp 37629 37695
all 37696
* 254 896
s 37698
= 174 37699
imp 37700 89
all 37701
imp 37702 89
* 1 37699
+ 37704 17
= 894 37705
imp 37706 89
all 37707
imp 37708 89
imp 37709 89
imp 37703 37710
imp 37711 89
= 7 37356
imp 37713 89
all 37714
imp 37715 89
+ 37361 5
= 889 37717
imp 37718 89
all 37719
imp 37720 89
imp 37721 89
imp 37716 37722
imp 37723 89
* 300 896
s 37725
= 2026 37726
imp 37727 89
all 37728
imp 37729 89
* 1 37726
+ 37731 2024
= 894 37732
imp 37733 89
all 37734
imp 37735 89
imp 37736 89
imp 37730 37737
imp 37738 89
= 2042 37371
imp 37740 89
all 37741
imp 37742 89
+ 37376 2040
= 889 37744
imp 37745 89
all 37746
imp 37747 89
imp 37748 89
imp 37743 37749
imp 37750 89
imp 37751 89
imp 37739 37752
imp 37753 89
imp 37724 37754
imp 37712 37755
imp 15977 37756
all 37757
all 37758
spec 37759 17 3459
spec 37697 5 37760
spec 37625 1 37761
= 9661 2379
imp 37763 89
all 37764
imp 37765 89
imp 9669 7682
imp 9302 37767
imp 113 7724
imp 7630 37769
all 37770
spec 130 173 3459
spec 37771 896 37772
spec 37768 2315 37773
mp 1149 37774 3459
spec 107 896 3459
mp 37766 37775 37776
mp 3033 37762 37777
mp 37482 37778 3459
mp 36789 37779 3459
intro 37780
intro 37781
intro 37782
gen 37783
gen 37784
gen 37785
mp 37518 3459 37786
mp 37533 3459 3459
mp 37114 37788 3459
intro 37789
mp 37535 37787 37790
intro 37791
mp 37538 37547 37792
intro 37793
mp 37541 37546 37794
intro 37795
mp 37544 37545 37796
intro 37797
mp 37442 37443 37798
intro 37799
mp 37332 37333 37800
intro 37801
mp 37234 37235 37802
intro 37803
mp 2496 3459 37804
* 3038 283
s 37806
= 1278 37807
imp 37808 89
all 37809
imp 37810 89
* 1 37807
+ 37812 1276
= 260 37813
imp 37814 89
all 37815
imp 37816 89
imp 37817 89
imp 37811 37818
imp 37819 89
= 1411 37807
imp 37821 89
all 37822
imp 37823 89
+ 37812 295
= 260 37825
imp 37826 89
all 37827
imp 37828 89
imp 37829 89
imp 37824 37830
imp 37831 89
* 12212 260
s 37833
= 2331 37834
imp 37835 89
all 37836
imp 37837 89
* 1 37834
+ 37839 293
= 267 37840
imp 37841 89
all 37842
imp 37843 89
imp 37844 89
imp 37838 37845
imp 37846 89
= 7 37834
imp 37848 89
all 37849
imp 37850 89
+ 37839 5
= 267 37852
imp 37853 89
all 37854
imp 37855 89
imp 37856 89
imp 37851 37857
imp 37858 89
imp 37859 20486
imp 37847 37860
* 12309 267
s 37862
= 174 37863
imp 37864 89
all 37865
imp 37866 89
* 1 37863
+ 37868 17
= 295 37869
imp 37870 89
all 37871
imp 37872 89
imp 37873 89
imp 37867 37874
imp 37875 89
= 7 37863
imp 37877 89
all 37878
imp 37879 89
+ 37868 5
= 295 37881
imp 37882 89
all 37883
imp 37884 89
imp 37885 89
imp 37880 37886
imp 37887 89
imp 37888 109
imp 37876 37889
all 37890
= 7 37469
imp 37892 89
all 37893
imp 37894 89
+ 37474 5
= 293 37896
imp 37897 89
all 37898
imp 37899 89
imp 37900 89
imp 37895 37901
imp 37902 89
imp 37903 109
imp 37482 37904
all 37905
all 37906
= 889 610
imp 37908 89
all 37909
imp 37910 89
imp 37911 89
imp 609 37912
imp 37913 89
= 889 285
imp 37915 89
all 37916
imp 37917 89
imp 37918 89
imp 282 37919
imp 37920 89
imp 37921 109
imp 37914 37922
all 37923
all 37924
all 37925
spec 764 283 3459
spec 37926 132 37927
spec 37907 1410 37928
spec 37891 267 37929
spec 37861 17977 37930
mp 37832 37931 3459
= 1294 3040
imp 37933 89
all 37934
imp 37935 89
+ 3045 1292
= 132 37937
imp 37938 89
all 37939
imp 37940 89
imp 37941 89
imp 37936 37942
imp 37943 89
imp 37944 89
imp 37820 37945
= 2331 1194
imp 37947 89
all 37948
imp 37949 89
= 2314 996
imp 37951 89
all 37952
imp 37953 89
* 996 132
s 37955
= 7 37956
imp 37957 89
all 37958
imp 37959 89
* 1 37956
+ 37961 5
= 283 37962
imp 37963 89
all 37964
imp 37965 89
imp 37966 89
imp 37960 37967
imp 37968 89
+ 16277 897
s 37970
+ 37971 1
= 37972 37834
imp 37973 89
all 37974
imp 37975 89
+ 37839 37970
= 267 37977
imp 37978 89
all 37979
imp 37980 89
imp 37981 89
imp 37976 37982
imp 37983 89
+ 117 913
s 37985
+ 37986 1
* 12212 132
s 37988
= 37987 37989
imp 37990 89
all 37991
imp 37992 89
* 1 37989
+ 37994 37985
= 283 37995
imp 37996 89
all 37997
imp 37998 89
imp 37999 89
imp 37993 38000
imp 38001 89
imp 38002 89
imp 37984 38003
imp 38004 89
imp 37969 38005
imp 37415 38006
imp 37954 38007
= 2719 2315
imp 38009 89
all 38010
imp 38011 89
= 174 37289
imp 38013 89
all 38014
imp 38015 89
+ 37294 17
= 295 38017
imp 38018 89
all 38019
imp 38020 89
imp 38021 89
imp 38016 38022
imp 38023 89
* 2315 283
s 38025
= 7 38026
imp 38027 89
all 38028
imp 38029 89
* 1 38026
+ 38031 5
= 260 38032
imp 38033 89
all 38034
imp 38035 89
imp 38036 89
imp 38030 38037
imp 38038 89
= 17445 37863
imp 38040 89
all 38041
imp 38042 89
+ 37868 17443
= 295 38044
imp 38045 89
all 38046
imp 38047 89
imp 38048 89
imp 38043 38049
imp 38050 89
* 12309 283
s 38052
= 17461 38053
imp 38054 89
all 38055
imp 38056 89
* 1 38053
+ 38058 17459
= 260 38059
imp 38060 89
all 38061
imp 38062 89
imp 38063 89
imp 38057 38064
imp 38065 89
imp 38066 89
imp 38051 38067
imp 38068 89
imp 38039 38069
imp 38024 38070
imp 38012 38071
all 38072
imp 3033 37514
all 38074
all 38075
spec 38076 295 3459
spec 38073 5 38077
spec 38008 1 38078
spec 97 1410 3459
mp 37950 38079 38080
mp 37533 38081 3459
mp 37114 38082 3459
mp 37820 3459 3459
intro 38084
intro 38085
mp 37946 38083 38086
intro 38087
dne 38088
mp 37820 37932 38089
mp 37028 3459 38090
= 1424 3040
imp 38092 89
all 38093
imp 38094 89
+ 3045 267
= 132 38096
imp 38097 89
all 38098
imp 38099 89
imp 38100 89
imp 38095 38101
imp 38102 89
= 1411 37989
imp 38104 89
all 38105
imp 38106 89
+ 37994 295
= 283 38108
imp 38109 89
all 38110
imp 38111 89
imp 38112 89
imp 38107 38113
imp 38114 89
= 7 37989
imp 38116 89
all 38117
imp 38118 89
+ 37994 5
= 283 38120
imp 38121 89
all 38122
imp 38123 89
imp 38124 89
imp 38119 38125
imp 38126 89
imp 38127 9731
imp 38115 38128
= 174 38053
imp 38130 89
all 38131
imp 38132 89
+ 38058 17
= 260 38134
imp 38135 89
all 38136
imp 38137 89
imp 38138 89
imp 38133 38139
imp 38140 89
= 7 38053
imp 38142 89
all 38143
imp 38144 89
+ 38058 5
= 260 38146
imp 38147 89
all 38148
imp 38149 89
imp 38150 89
imp 38145 38151
imp 38152 89
imp 38153 109
imp 38141 38154
all 38155
spec 36793 1410 36814
spec 38156 260 38157
spec 38129 17710 38158
mp 38103 38159 3459
mp 37944 3459 3459
intro 38161
intro 38162
mp 37946 38083 38163
intro 38164
dne 38165
mp 37944 38160 38166
mp 37029 38091 38167
intro 38168
mp 37032 37805 38169
intro 38170
mp 37035 37160 38171
intro 38172
mp 37158 37159 38173
intro 38174
mp 37147 3459 38175
intro 38176
gen 38177
mp 37116 37133 38178
intro 38179
dne 38180
mp 37102 3459 38181
intro 38182
gen 38183
mp 37058 37088 38184
intro 38185
dne 38186
intro 38187
mp 1121 3459 3459
intro 38189
intro 38190
mp 1123 3459 38191
intro 38192
dne 38193
mp 1121 38188 38194
intro 38195
mp 1109 3459 3459
intro 38197
intro 38198
mp 1123 3459 38199
intro 38200
dne 38201
mp 1109 38196 38202
intro 38203
mp 1124 3459 3459
intro 38205
intro 38206
mp 1126 3459 38207
intro 38208
dne 38209
mp 1124 38204 38210
intro 38211
mp 1004 3459 3459
intro 38213
intro 38214
mp 1126 3459 38215
intro 38216
dne 38217
mp 1004 38212 38218
intro 38219
mp 1127 3459 3459
intro 38221
intro 38222
mp 1129 3459 38223
intro 38224
dne 38225
mp 1127 38220 38226
intro 38227
mp 1129 3459 36947
intro 38229
dne 38230
mp 253 38228 38231
intro 38232
mp 1130 3459 3459
intro 38234
intro 38235
mp 1132 3459 38236
intro 38237
dne 38238
mp 1130 38233 38239
intro 38240
mp 1132 3459 36963
intro 38242
dne 38243
mp 237 38241 38244
intro 38245
mp 1133 38246 3459
mp 37041 3459 38247
intro 38248
gen 38249
mp 1135 3459 38250
intro 38251
dne 38252
mp 37027 3459 38253
intro 38254
gen 38255
mp 1138 3459 38256
intro 38257
dne 38258
mp 37014 3459 38259
intro 38260
gen 38261
mp 1141 3459 38262
intro 38263
dne 38264
mp 37013 3459 38265
intro 38266
gen 38267
mp 1144 3459 38268
intro 38269
dne 38270
intro 38271
gen 38272
gen 38273
gen 38274
gen 38275
gen 38276
mp 1273 37000 38277
intro 38278
+ 33897 1
= 38280 18
imp 38281 89
all 38282
imp 38283 89
+ 707 5
+ 38285 1
= 38286 140
imp 38287 89
all 38288
imp 38289 89
imp 38290 1630
+ 709 5
+ 38292 1
= 38293 18
imp 38294 89
all 38295
imp 38296 89
imp 38297 7630
all 38298
spec 171 173 3459
spec 38299 5 38300
spec 38291 1 38301
= 38280 1084
imp 38303 89
all 38304
imp 38305 89
= 33857 1631
imp 38307 89
all 38308
imp 38309 89
= 1632 5
imp 38311 89
all 38312
imp 38313 89
= 33857 5
imp 38315 89
all 38316
imp 38317 89
imp 38314 38318
imp 38310 38319
= 33873 17
imp 38321 89
all 38322
imp 38323 89
imp 113 33877
imp 38324 38325
all 38326
s 25
spec 130 174 3459
spec 38327 38328 38329
spec 38320 8 38330
= 174 38328
= 33897 1
imp 38333 38318
spec 115 174 3459
spec 38334 38328 38335
s 118
= 255 38337
spec 11 17 3459
spec 38338 1 38339
mp 38332 38336 38340
mp 38306 38331 38341
mp 1089 38342 3459
mp 38284 38302 38343
intro 38344
gen 38345
gen 38346
gen 38347
mp 1097 38279 38348
intro 38349
imp 1145 89
all 38351
imp 38352 89
imp 38353 89
all 38354
imp 38355 89
imp 1080 38356
all 38357
imp 1363 89
all 38359
imp 38360 89
imp 38361 89
all 38362
imp 38363 89
ind 1080
s 17834
+ 38366 1
= 38367 302
imp 38368 89
all 38369
imp 38370 89
+ 307 17834
= 267 38372
imp 38373 89
all 38374
imp 38375 89
imp 38376 89
imp 38371 38377
imp 38378 89
s 17839
+ 38380 1
= 38381 321
imp 38382 89
all 38383
imp 38384 89
+ 326 17839
= 283 38386
imp 38387 89
all 38388
imp 38389 89
imp 38390 89
imp 38385 38391
imp 38392 89
imp 38393 89
imp 38379 38394
imp 38395 89
imp 292 38396
imp 276 38397
imp 259 38398
all 38399
all 38400
all 38401
imp 237 1340
imp 38403 89
imp 38404 89
imp 38402 38405
imp 38406 89
imp 38407 89
imp 253 38408
imp 38409 89
imp 38410 89
imp 237 38411
imp 38412 89
imp 38413 89
all 38414
imp 38415 89
imp 38416 89
all 38417
imp 38418 89
imp 38419 89
all 38420
imp 38421 89
imp 38422 89
all 38423
imp 38424 89
imp 38425 89
all 38426
imp 38427 89
spec 38362 51 3459
spec 38426 0 3459
+ 16136 296
s 38431
+ 38432 1
= 38433 302
imp 38434 89
all 38435
imp 38436 89
+ 307 38431
= 267 38438
imp 38439 89
all 38440
imp 38441 89
imp 38442 89
imp 38437 38443
imp 38444 89
imp 38445 38394
imp 38446 89
imp 292 38447
imp 276 38448
imp 259 38449
all 38450
all 38451
all 38452
imp 38453 347
imp 38454 89
imp 38455 89
imp 253 38456
imp 38457 89
imp 38458 89
imp 237 38459
imp 38460 89
imp 38461 89
all 38462
imp 38463 89
imp 38464 89
all 38465
imp 38466 89
imp 38467 89
all 38468
imp 38469 89
imp 38470 89
all 38471
imp 38472 89
spec 368 5 3459
spec 38473 1 38474
mp 367 38430 38475
intro 38476
mp 38428 38429 38477
intro 38478
mp 38364 38365 38479
= 939 12088
imp 38481 89
all 38482
imp 38483 89
+ 12093 260
= 132 38485
imp 38486 89
all 38487
imp 38488 89
imp 38489 89
imp 38484 38490
imp 38491 89
imp 38492 12117
imp 38493 89
imp 38494 89
imp 17482 38495
imp 38496 89
imp 38497 89
imp 253 38498
imp 38499 89
imp 38500 89
imp 237 38501
imp 38502 89
imp 38503 89
all 38504
imp 38505 89
imp 38506 89
all 38507
imp 38508 89
imp 38509 89
all 38510
imp 38511 89
imp 38512 89
all 38513
imp 38514 89
imp 38515 89
all 38516
imp 38517 89
imp 38518 89
all 38519
imp 38520 89
imp 3092 89
all 38522
imp 38523 89
imp 38524 89
all 38525
imp 38526 89
+ 16591 24785
s 38528
+ 38529 1
= 38530 12088
imp 38531 89
all 38532
imp 38533 89
+ 12093 38528
= 132 38535
imp 38536 89
all 38537
imp 38538 89
imp 38539 89
imp 38534 38540
imp 38541 89
imp 38542 12117
imp 38543 89
imp 38544 89
imp 17482 38545
imp 38546 89
imp 38547 89
imp 253 38548
imp 38549 89
imp 38550 89
imp 237 38551
imp 38552 89
imp 38553 89
all 38554
imp 38555 89
imp 38556 89
all 38557
imp 38558 89
imp 38559 89
all 38560
imp 38561 89
imp 38562 89
all 38563
imp 38564 89
imp 38565 89
all 38566
imp 38567 89
spec 38525 35735 3459
spec 38566 36256 3459
+ 16591 23162
s 38571
+ 38572 1
= 38573 12088
imp 38574 89
all 38575
imp 38576 89
+ 12093 38571
= 132 38578
imp 38579 89
all 38580
imp 38581 89
imp 38582 89
imp 38577 38583
imp 38584 89
+ 267 23197
s 38586
+ 38587 1
= 38588 12103
imp 38589 89
all 38590
imp 38591 89
+ 12108 38586
= 17 38593
imp 38594 89
all 38595
imp 38596 89
imp 38597 89
imp 38592 38598
imp 38599 89
imp 38600 89
imp 38585 38601
imp 38602 89
imp 38603 89
imp 17482 38604
imp 38605 89
imp 38606 89
imp 253 38607
imp 38608 89
imp 38609 89
imp 237 38610
imp 38611 89
imp 38612 89
all 38613
imp 38614 89
imp 38615 89
all 38616
imp 38617 89
imp 38618 89
all 38619
imp 38620 89
imp 38621 89
all 38622
imp 38623 89
imp 35857 38624
+ 23323 22351
s 38626
+ 38627 1
= 38628 3040
imp 38629 89
all 38630
imp 38631 89
+ 3045 38626
= 132 38633
imp 38634 89
all 38635
imp 38636 89
imp 38637 89
imp 38632 38638
imp 38639 89
* 283 896
+ 260 38641
s 38642
+ 38643 1
= 38644 3055
imp 38645 89
all 38646
imp 38647 89
+ 3060 38642
= 17 38649
imp 38650 89
all 38651
imp 38652 89
imp 38653 89
imp 38648 38654
imp 38655 89
imp 38656 89
imp 38640 38657
imp 38658 89
imp 38659 89
imp 3037 38660
imp 38661 89
imp 38662 89
imp 253 38663
imp 38664 89
imp 38665 89
imp 237 38666
imp 38667 89
imp 38668 89
all 38669
imp 38670 89
imp 38671 89
all 38672
imp 38673 89
imp 38674 89
all 38675
imp 38676 89
imp 38677 89
all 38678
imp 38679 89
imp 1248 38680
all 38681
* 260 894
+ 38683 24945
s 38684
+ 38685 1
= 38686 1012
imp 38687 89
all 38688
imp 38689 89
+ 1017 38684
= 132 38691
imp 38692 89
all 38693
imp 38694 89
imp 38695 89
imp 38690 38696
imp 38697 89
+ 260 21405
s 38699
+ 38700 1
= 38701 1031
imp 38702 89
all 38703
imp 38704 89
+ 1036 38699
= 17 38706
imp 38707 89
all 38708
imp 38709 89
imp 38710 89
imp 38705 38711
imp 38712 89
imp 38713 89
imp 38698 38714
imp 38715 89
imp 38716 89
imp 17559 38717
imp 38718 89
imp 38719 89
imp 253 38720
imp 38721 89
imp 38722 89
imp 237 38723
imp 38724 89
imp 38725 89
all 38726
imp 38727 89
imp 38728 89
all 38729
imp 38730 89
imp 38731 89
all 38732
imp 38733 89
imp 38734 89
all 38735
imp 38736 89
imp 35884 38737
all 38738
all 38739
+ 21411 1006
s 38741
+ 38742 1
= 38743 1012
imp 38744 89
all 38745
imp 38746 89
+ 1017 38741
= 132 38748
imp 38749 89
all 38750
imp 38751 89
imp 38752 89
imp 38747 38753
imp 38754 89
* 283 1152
+ 260 38756
s 38757
+ 38758 1
= 38759 1031
imp 38760 89
all 38761
imp 38762 89
+ 1036 38757
= 17 38764
imp 38765 89
all 38766
imp 38767 89
imp 38768 89
imp 38763 38769
imp 38770 89
imp 38771 89
imp 38755 38772
imp 38773 89
imp 38774 89
imp 17642 38775
imp 38776 89
imp 38777 89
imp 253 38778
imp 38779 89
imp 38780 89
imp 237 38781
imp 38782 89
imp 38783 89
all 38784
imp 38785 89
imp 38786 89
all 38787
imp 38788 89
imp 38789 89
all 38790
imp 38791 89
imp 38792 89
all 38793
imp 38794 89
imp 35915 38795
all 38796
all 38797
all 38798
spec 1073 132 3459
spec 38799 117 38800
spec 38740 17 38801
spec 38682 5 38802
spec 38625 1 38803
mp 995 38804 3459
mp 1068 38570 38805
intro 38806
mp 38568 38569 38807
intro 38808
mp 38527 3459 38809
intro 38810
gen 38811
mp 1076 3459 38812
intro 38813
dne 38814
mp 38521 3459 38815
intro 38816
gen 38817
mp 1079 3459 38818
intro 38819
dne 38820
intro 38821
gen 38822
mp 38358 38480 38823
gen 38824
gen 38825
mp 1083 38350 38826
intro 38827
+ 267 23530
s 38829
+ 38830 1
= 38831 12103
imp 38832 89
all 38833
imp 38834 89
+ 12108 38829
= 17 38836
imp 38837 89
all 38838
imp 38839 89
imp 38840 89
imp 38835 38841
imp 38842 89
imp 38843 89
imp 38542 38844
imp 38845 89
imp 38846 89
imp 17482 38847
imp 38848 89
imp 38849 89
imp 253 38850
imp 38851 89
imp 38852 89
imp 237 38853
imp 38854 89
imp 38855 89
all 38856
imp 38857 89
imp 38858 89
all 38859
imp 38860 89
imp 38861 89
all 38862
imp 38863 89
imp 38864 89
all 38865
imp 38866 89
* 295 896
+ 38868 24865
s 38869
+ 38870 1
= 38871 3040
imp 38872 89
all 38873
imp 38874 89
+ 3045 38869
= 132 38876
imp 38877 89
all 38878
imp 38879 89
imp 38880 89
imp 38875 38881
imp 38882 89
+ 295 23549
s 38884
+ 38885 1
= 38886 3055
imp 38887 89
all 38888
imp 38889 89
+ 3060 38884
= 17 38891
imp 38892 89
all 38893
imp 38894 89
imp 38895 89
imp 38890 38896
imp 38897 89
imp 38898 89
imp 38883 38899
imp 38900 89
imp 38901 89
imp 3037 38902
imp 38903 89
imp 38904 89
imp 253 38905
imp 38906 89
imp 38907 89
imp 237 38908
imp 38909 89
imp 38910 89
all 38911
imp 38912 89
imp 38913 89
all 38914
imp 38915 89
imp 38916 89
all 38917
imp 38918 89
imp 38919 89
all 38920
imp 38921 89
+ 27514 27104
s 38923
+ 38924 1
= 38925 12214
imp 38926 89
all 38927
imp 38928 89
+ 12219 38923
= 132 38930
imp 38931 89
all 38932
imp 38933 89
imp 38934 89
imp 38929 38935
imp 38936 89
* 295 894
+ 293 38938
s 38939
+ 38940 1
= 38941 12229
imp 38942 89
all 38943
imp 38944 89
+ 12234 38939
= 17 38946
imp 38947 89
all 38948
imp 38949 89
imp 38950 89
imp 38945 38951
imp 38952 89
imp 38953 89
imp 38937 38954
imp 38955 89
imp 38956 89
imp 15801 38957
imp 38958 89
imp 38959 89
imp 253 38960
imp 38961 89
imp 38962 89
imp 237 38963
imp 38964 89
imp 38965 89
all 38966
imp 38967 89
imp 38968 89
all 38969
imp 38970 89
imp 38971 89
all 38972
imp 38973 89
imp 38974 89
all 38975
imp 38976 89
+ 27516 27113
s 38978
+ 38979 1
= 38980 12311
imp 38981 89
all 38982
imp 38983 89
+ 12316 38978
= 132 38985
imp 38986 89
all 38987
imp 38988 89
imp 38989 89
imp 38984 38990
imp 38991 89
+ 889 28181
s 38993
+ 38994 1
= 38995 12326
imp 38996 89
all 38997
imp 38998 89
+ 12331 38993
= 17 39000
imp 39001 89
all 39002
imp 39003 89
imp 39004 89
imp 38999 39005
imp 39006 89
imp 39007 89
imp 38992 39008
imp 39009 89
imp 39010 89
imp 15913 39011
imp 39012 89
imp 39013 89
imp 253 39014
imp 39015 89
imp 39016 89
imp 237 39017
imp 39018 89
imp 39019 89
all 39020
imp 39021 89
imp 39022 89
all 39023
imp 39024 89
imp 39025 89
all 39026
imp 39027 89
imp 39028 89
all 39029
imp 39030 89
= 38871 3055
imp 39032 89
all 39033
imp 39034 89
+ 3060 38869
= 17 39036
imp 39037 89
all 39038
imp 39039 89
imp 39040 89
imp 39035 39041
imp 39042 89
= 174 2315
imp 39044 89
all 39045
imp 39046 89
imp 39047 832
all 39048
all 39049
imp 39050 89
imp 39043 39051
imp 39052 89
imp 39053 89
all 39054
imp 39055 89
imp 39056 89
all 39057
= 255 12229
imp 39059 89
all 39060
imp 39061 89
+ 12234 117
= 17 39063
imp 39064 89
all 39065
imp 39066 89
imp 39067 89
imp 39062 39068
imp 39069 89
= 174 2379
imp 39071 89
all 39072
imp 39073 89
imp 863 477
imp 39074 39075
all 39076
all 39077
imp 39078 89
imp 39070 39079
imp 39080 89
imp 39081 89
all 39082
imp 39083 89
imp 39084 89
all 39085
imp 39086 89
* 173 293
s 39088
= 7 39089
imp 39090 89
all 39091
imp 39092 89
* 1 39089
+ 39094 5
= 889 39095
imp 39096 89
all 39097
imp 39098 89
imp 39099 89
imp 39093 39100
imp 39101 89
imp 39102 477
imp 816 39103
all 39104
all 39105
imp 39106 89
imp 812 39107
imp 39108 89
imp 39109 89
all 39110
imp 39111 89
imp 39112 89
all 39113
imp 39114 89
all 39115
= 896 824
imp 39117 89
all 39118
imp 39119 89
imp 39120 89
imp 822 39121
imp 39122 89
imp 39123 477
imp 816 39124
all 39125
all 39126
imp 39127 89
imp 812 39128
imp 39129 89
imp 39130 89
all 39131
imp 39132 89
imp 39133 89
all 39134
imp 39135 89
all 39136
all 39137
spec 847 117 3459
spec 39138 17 39139
spec 39116 938 39140
spec 39087 15936 39141
+ 27535 27123
s 39143
+ 39144 1
= 39145 15984
imp 39146 89
all 39147
imp 39148 89
+ 15989 39143
= 132 39150
imp 39151 89
all 39152
imp 39153 89
imp 39154 89
imp 39149 39155
imp 39156 89
+ 896 28198
s 39158
+ 39159 1
= 39160 15999
imp 39161 89
all 39162
imp 39163 89
+ 16004 39158
= 17 39165
imp 39166 89
all 39167
imp 39168 89
imp 39169 89
imp 39164 39170
imp 39171 89
imp 39172 89
imp 39157 39173
imp 39174 89
imp 39175 89
imp 15981 39176
imp 39177 89
imp 39178 89
imp 253 39179
imp 39180 89
imp 39181 89
imp 237 39182
imp 39183 89
imp 39184 89
all 39185
imp 39186 89
imp 39187 89
all 39188
imp 39189 89
imp 39190 89
all 39191
imp 39192 89
imp 39193 89
all 39194
imp 39195 89
+ 27584 27247
s 39197
+ 39198 1
= 39199 16079
imp 39200 89
all 39201
imp 39202 89
+ 16084 39197
= 132 39204
imp 39205 89
all 39206
imp 39207 89
imp 39208 89
imp 39203 39209
imp 39210 89
* 896 1479
+ 894 39212
s 39213
+ 39214 1
= 39215 16094
imp 39216 89
all 39217
imp 39218 89
+ 16099 39213
= 17 39220
imp 39221 89
all 39222
imp 39223 89
imp 39224 89
imp 39219 39225
imp 39226 89
imp 39227 89
imp 39211 39228
imp 39229 89
imp 39230 89
imp 16076 39231
imp 39232 89
imp 39233 89
imp 253 39234
imp 39235 89
imp 39236 89
imp 237 39237
imp 39238 89
imp 39239 89
all 39240
imp 39241 89
imp 39242 89
all 39243
imp 39244 89
imp 39245 89
all 39246
imp 39247 89
imp 39248 89
all 39249
imp 39250 89
= 174 2442
imp 39252 89
all 39253
imp 39254 89
imp 39255 832
all 39256
all 39257
imp 39258 89
imp 39007 39259
imp 39260 89
imp 39261 89
all 39262
imp 39263 89
imp 39264 89
all 39265
= 255 15999
imp 39267 89
all 39268
imp 39269 89
+ 16004 117
= 17 39271
imp 39272 89
all 39273
imp 39274 89
imp 39275 89
imp 39270 39276
imp 39277 89
= 174 2720
imp 39279 89
all 39280
imp 39281 89
imp 39282 39075
all 39283
all 39284
imp 39285 89
imp 39278 39286
imp 39287 89
imp 39288 89
all 39289
imp 39290 89
imp 39291 89
all 39292
imp 39293 89
spec 39116 1410 39140
spec 39294 38829 39295
= 255 4320
imp 39297 89
all 39298
imp 39299 89
imp 39300 2714
all 39301
all 39302
all 39303
* 1152 2022
+ 39305 27348
s 39306
+ 39307 1
s 2720
* 39309 117
s 39310
= 39308 39311
imp 39312 89
all 39313
imp 39314 89
* 1 39311
+ 39316 39306
= 132 39317
imp 39318 89
all 39319
imp 39320 89
imp 39321 89
imp 39315 39322
imp 39323 89
* 894 2022
+ 1152 39325
s 39326
+ 39327 1
* 39309 5
s 39329
= 39328 39330
imp 39331 89
all 39332
imp 39333 89
* 1 39330
+ 39335 39326
= 17 39336
imp 39337 89
all 39338
imp 39339 89
imp 39340 89
imp 39334 39341
imp 39342 89
imp 39343 89
imp 39324 39344
imp 39345 89
imp 39346 89
imp 39304 39347
imp 39348 89
imp 39349 89
imp 253 39350
imp 39351 89
imp 39352 89
imp 237 39353
imp 39354 89
imp 39355 89
all 39356
imp 39357 89
imp 39358 89
all 39359
imp 39360 89
imp 39361 89
all 39362
imp 39363 89
imp 39364 89
all 39365
imp 39366 89
= 255 4529
imp 39368 89
all 39369
imp 39370 89
imp 39371 3192
all 39372
all 39373
all 39374
* 1150 2020
+ 39376 27451
s 39377
+ 39378 1
s 3198
* 39380 117
s 39381
= 39379 39382
imp 39383 89
all 39384
imp 39385 89
* 1 39382
+ 39387 39377
= 132 39388
imp 39389 89
all 39390
imp 39391 89
imp 39392 89
imp 39386 39393
imp 39394 89
* 1152 2020
+ 1150 39396
s 39397
+ 39398 1
* 39380 5
s 39400
= 39399 39401
imp 39402 89
all 39403
imp 39404 89
* 1 39401
+ 39406 39397
= 17 39407
imp 39408 89
all 39409
imp 39410 89
imp 39411 89
imp 39405 39412
imp 39413 89
imp 39414 89
imp 39395 39415
imp 39416 89
imp 39417 89
imp 39375 39418
imp 39419 89
imp 39420 89
imp 253 39421
imp 39422 89
imp 39423 89
imp 237 39424
imp 39425 89
imp 39426 89
all 39427
imp 39428 89
imp 39429 89
all 39430
imp 39431 89
imp 39432 89
all 39433
imp 39434 89
imp 39435 89
all 39436
imp 39437 89
= 267 230
imp 39439 89
all 39440
imp 39441 89
imp 39442 89
imp 228 39443
imp 39444 89
= 889 269
imp 39446 89
all 39447
imp 39448 89
imp 39449 89
imp 266 39450
imp 39451 89
= 889 2686
imp 39453 89
all 39454
imp 39455 89
imp 39456 89
imp 2685 39457
imp 39458 89
imp 39459 2710
imp 39460 89
imp 292 39461
imp 39452 39462
imp 39300 39463
all 39464
all 39465
all 39466
= 267 39317
imp 39468 89
all 39469
imp 39470 89
imp 39471 89
imp 39315 39472
imp 39473 89
imp 39474 39344
imp 39475 89
imp 39476 89
imp 39467 39477
imp 39478 89
imp 39479 89
imp 253 39480
imp 39481 89
imp 39482 89
imp 39445 39483
imp 39484 89
imp 39485 89
all 39486
imp 39487 89
imp 39488 89
all 39489
imp 39490 89
imp 39491 89
all 39492
imp 39493 89
spec 39436 117 3459
= 2276 37484
imp 39496 89
all 39497
imp 39498 89
+ 37489 2274
= 293 39500
imp 39501 89
all 39502
imp 39503 89
imp 39504 89
imp 39499 39505
imp 39506 89
imp 39507 2305
imp 39508 89
imp 292 39509
imp 37482 39510
imp 16072 39511
all 39512
all 39513
all 39514
* 16077 283
s 39516
= 39199 39517
imp 39518 89
all 39519
imp 39520 89
* 1 39517
+ 39522 39197
= 260 39523
imp 39524 89
all 39525
imp 39526 89
imp 39527 89
imp 39521 39528
imp 39529 89
imp 39530 39228
imp 39531 89
imp 39532 89
imp 39515 39533
imp 39534 89
imp 39535 89
imp 253 39536
imp 39537 89
imp 39538 89
imp 37455 39539
imp 39540 89
imp 39541 89
all 39542
imp 39543 89
imp 39544 89
all 39545
imp 39546 89
spec 39492 17 3459
= 222 36721
imp 39549 89
all 39550
imp 39551 89
+ 36726 51
= 283 39553
imp 39554 89
all 39555
imp 39556 89
imp 39557 89
imp 39552 39558
imp 39559 89
= 117 246
imp 39561 89
all 39562
imp 39563 89
imp 39564 89
imp 244 39565
imp 39566 89
* 254 267
s 39568
= 174 39569
imp 39570 89
all 39571
imp 39572 89
* 1 39569
+ 39574 17
= 295 39575
imp 39576 89
all 39577
imp 39578 89
imp 39579 89
imp 39573 39580
imp 39581 89
* 300 267
s 39583
= 2026 39584
imp 39585 89
all 39586
imp 39587 89
* 1 39584
+ 39589 2024
= 295 39590
imp 39591 89
all 39592
imp 39593 89
imp 39594 89
imp 39588 39595
imp 39596 89
= 260 2047
imp 39598 89
all 39599
imp 39600 89
imp 39601 89
imp 2046 39602
imp 39603 89
imp 39604 89
imp 39597 39605
imp 39606 89
imp 36889 39607
imp 39582 39608
imp 15977 39609
all 39610
all 39611
all 39612
* 15982 132
s 39614
= 39145 39615
imp 39616 89
all 39617
imp 39618 89
* 1 39615
+ 39620 39143
= 283 39621
imp 39622 89
all 39623
imp 39624 89
imp 39625 89
imp 39619 39626
imp 39627 89
= 117 39165
imp 39629 89
all 39630
imp 39631 89
imp 39632 89
imp 39164 39633
imp 39634 89
imp 39635 89
imp 39628 39636
imp 39637 89
imp 39638 89
imp 39613 39639
imp 39640 89
imp 39641 89
imp 39567 39642
imp 39643 89
imp 39644 89
imp 39560 39645
imp 39646 89
imp 39647 89
all 39648
imp 39649 89
spec 39545 5 3459
spec 39648 1 3459
= 238 2315
imp 39653 89
all 39654
imp 39655 89
= 238 2379
imp 39657 89
all 39658
imp 39659 89
* 51 295
s 39661
= 7 39662
imp 39663 89
all 39664
imp 39665 89
* 1 39662
+ 39667 5
= 293 39668
imp 39669 89
all 39670
imp 39671 89
imp 39672 89
imp 39666 39673
imp 39674 89
imp 39675 36746
imp 39660 39676
imp 39102 37071
imp 39255 39678
all 39679
spec 39680 0 3459
spec 39677 51 39681
spec 373 889 3459
mp 39656 39682 39683
mp 37249 39684 3459
mp 237 3459 39685
= 238 36749
imp 39687 89
all 39688
imp 39689 89
+ 36754 0
= 260 39691
imp 39692 89
all 39693
imp 39694 89
imp 39695 89
imp 39690 39696
imp 39697 89
= 7 37334
imp 39699 89
all 39700
imp 39701 89
+ 37339 5
= 267 39703
imp 39704 89
all 39705
imp 39706 89
imp 39707 89
imp 39702 39708
imp 39709 89
imp 39710 36846
imp 39660 39711
spec 39257 0 3459
spec 39712 0 39713
mp 39656 39714 39683
mp 39698 39715 3459
mp 253 3459 39716
= 17 1152
imp 39718 89
+ 300 1
= 39720 2720
imp 39721 89
all 39722
imp 39723 89
+ 37586 1
= 39725 3198
imp 39726 89
all 39727
imp 39728 89
* 37586 896
s 39730
= 7 39731
imp 39732 89
all 39733
imp 39734 89
* 1 39731
+ 39736 5
= 894 39737
imp 39738 89
all 39739
imp 39740 89
imp 39741 89
imp 39735 39742
imp 39743 89
= 7 37606
imp 39745 89
all 39746
imp 39747 89
+ 37611 5
= 295 39749
imp 39750 89
all 39751
imp 39752 89
imp 39753 89
imp 39748 39754
imp 39755 89
imp 39744 39756
imp 39729 39757
= 174 4111
imp 39759 89
all 39760
imp 39761 89
* 173 894
s 39763
= 7 39764
imp 39765 89
all 39766
imp 39767 89
* 1 39764
+ 39769 5
= 1152 39770
imp 39771 89
all 39772
imp 39773 89
imp 39774 89
imp 39768 39775
imp 39776 89
imp 39777 863
imp 39762 39778
all 39779
spec 39780 173 3459
spec 39758 26770 39781
= 39725 6
imp 39783 89
all 39784
imp 39785 89
imp 7682 39786
spec 180 173 3459
spec 39787 1152 39788
mp 2270 39789 3459
mp 39724 39782 39790
= 15868 37484
imp 39792 89
all 39793
imp 39794 89
+ 37489 15866
= 293 39796
imp 39797 89
all 39798
imp 39799 89
imp 39800 89
imp 39795 39801
imp 39802 89
imp 39803 89
imp 37279 39804
= 708 1479
imp 39806 89
all 39807
imp 39808 89
* 707 896
s 39810
= 255 39811
imp 39812 89
all 39813
imp 39814 89
* 1 39811
+ 39816 117
= 894 39817
imp 39818 89
all 39819
imp 39820 89
imp 39821 89
imp 39815 39822
imp 39823 89
= 7 37553
imp 39825 89
all 39826
imp 39827 89
+ 37558 5
= 889 39829
imp 39830 89
all 39831
imp 39832 89
imp 39833 89
imp 39828 39834
imp 39835 89
* 117 2020
+ 39837 2023
s 39838
+ 39839 1
= 39840 39731
imp 39841 89
all 39842
imp 39843 89
+ 39736 39838
= 894 39845
imp 39846 89
all 39847
imp 39848 89
imp 39849 89
imp 39844 39850
imp 39851 89
+ 117 2039
s 39853
+ 39854 1
= 39855 37588
imp 39856 89
all 39857
imp 39858 89
+ 37593 39853
= 889 39860
imp 39861 89
all 39862
imp 39863 89
imp 39864 89
imp 39859 39865
imp 39866 89
imp 39867 89
imp 39852 39868
imp 39869 89
imp 39836 39870
imp 39824 39871
imp 39809 39872
= 956 2022
imp 39874 89
all 39875
imp 39876 89
* 709 894
s 39878
= 174 39879
imp 39880 89
all 39881
imp 39882 89
* 1 39879
+ 39884 17
= 1152 39885
imp 39886 89
all 39887
imp 39888 89
imp 39889 89
imp 39883 39890
imp 39891 89
= 7 37631
imp 39893 89
all 39894
imp 39895 89
+ 37636 5
= 896 39897
imp 39898 89
all 39899
imp 39900 89
imp 39901 89
imp 39896 39902
imp 39903 89
* 37660 894
s 39905
= 2276 39906
imp 39907 89
all 39908
imp 39909 89
* 1 39906
+ 39911 2274
= 1152 39912
imp 39913 89
all 39914
imp 39915 89
imp 39916 89
imp 39910 39917
imp 39918 89
= 2292 37662
imp 39920 89
all 39921
imp 39922 89
+ 37667 2290
= 896 39924
imp 39925 89
all 39926
imp 39927 89
imp 39928 89
imp 39923 39929
imp 39930 89
imp 39931 89
imp 39919 39932
imp 39933 89
imp 39904 39934
imp 39892 39935
imp 39877 39936
all 39937
* 254 1152
s 39939
= 174 39940
imp 39941 89
all 39942
imp 39943 89
* 1 39940
+ 39945 17
= 1150 39946
imp 39947 89
all 39948
imp 39949 89
imp 39950 89
imp 39944 39951
imp 39952 89
= 7 37699
imp 39954 89
all 39955
imp 39956 89
+ 37704 5
= 894 39958
imp 39959 89
all 39960
imp 39961 89
imp 39962 89
imp 39957 39963
imp 39964 89
* 300 1152
s 39966
= 2681 39967
imp 39968 89
all 39969
imp 39970 89
* 1 39967
+ 39972 2679
= 1150 39973
imp 39974 89
all 39975
imp 39976 89
imp 39977 89
imp 39971 39978
imp 39979 89
= 2697 37726
imp 39981 89
all 39982
imp 39983 89
+ 37731 2695
= 894 39985
imp 39986 89
all 39987
imp 39988 89
imp 39989 89
imp 39984 39990
imp 39991 89
imp 39992 89
imp 39980 39993
imp 39994 89
imp 39965 39995
imp 39953 39996
imp 2675 39997
all 39998
all 39999
spec 40000 17 3459
spec 39938 5 40001
spec 39873 1 40002
mp 2270 40003 3459
all 39780
= 174 4320
imp 40006 89
all 40007
imp 40008 89
* 173 1152
s 40010
= 7 40011
imp 40012 89
all 40013
imp 40014 89
* 1 40011
+ 40016 5
= 1150 40017
imp 40018 89
all 40019
imp 40020 89
imp 40021 89
imp 40015 40022
imp 40023 89
imp 40024 39102
imp 40009 40025
all 40026
all 40027
= 708 3198
imp 40029 89
all 40030
imp 40031 89
= 7 39811
imp 40033 89
all 40034
imp 40035 89
+ 39816 5
= 894 40037
imp 40038 89
all 40039
imp 40040 89
imp 40041 89
imp 40036 40042
imp 40043 89
imp 37581 40044
imp 40032 40045
imp 40028 40046
= 174 4529
imp 40048 89
all 40049
imp 40050 89
* 173 1150
s 40052
= 7 40053
imp 40054 89
all 40055
imp 40056 89
* 1 40053
+ 40058 5
= 1479 40059
imp 40060 89
all 40061
imp 40062 89
imp 40063 89
imp 40057 40064
imp 40065 89
* 173 889
s 40067
= 7 40068
imp 40069 89
all 40070
imp 40071 89
* 1 40068
+ 40073 5
= 896 40074
imp 40075 89
all 40076
imp 40077 89
imp 40078 89
imp 40072 40079
imp 40080 89
imp 40066 40081
imp 40051 40082
all 40083
all 40084
imp 863 39777
imp 39762 40086
imp 40085 40087
all 40088
* 173 1479
s 40090
= 7 40091
imp 40092 89
all 40093
imp 40094 89
* 1 40091
+ 40096 5
= 2022 40097
imp 40098 89
all 40099
imp 40100 89
imp 40101 89
imp 40095 40102
imp 40103 89
* 173 896
s 40105
= 7 40106
imp 40107 89
all 40108
imp 40109 89
* 1 40106
+ 40111 5
= 894 40112
imp 40113 89
all 40114
imp 40115 89
imp 40116 89
imp 40110 40117
imp 40118 89
imp 40104 40119
imp 659 40120
all 40121
all 40122
imp 39102 40024
imp 871 40124
imp 40123 40125
all 40126
all 40127
* 173 2022
s 40129
= 7 40130
imp 40131 89
all 40132
imp 40133 89
* 1 40130
+ 40135 5
= 2020 40136
imp 40137 89
all 40138
imp 40139 89
imp 40140 89
imp 40134 40141
imp 40142 89
= 1152 667
imp 40144 89
all 40145
imp 40146 89
imp 40147 89
imp 665 40148
imp 40149 89
imp 40143 40150
imp 659 40151
all 40152
all 40153
= 896 777
imp 40155 89
all 40156
imp 40157 89
imp 40158 89
imp 775 40159
imp 40160 89
imp 40161 40066
imp 871 40162
imp 40154 40163
all 40164
all 40165
all 40166
* 173 2020
s 40168
= 7 40169
imp 40170 89
all 40171
imp 40172 89
* 1 40169
+ 40174 5
= 2271 40175
imp 40176 89
all 40177
imp 40178 89
imp 40179 89
imp 40173 40180
imp 40181 89
imp 40182 674
imp 659 40183
all 40184
all 40185
imp 878 40104
imp 871 40187
imp 40186 40188
all 40189
all 40190
all 40191
all 40192
= 2676 856
imp 40194 89
all 40195
imp 40196 89
imp 40197 89
imp 854 40198
imp 40199 89
imp 40200 674
imp 659 40201
all 40202
all 40203
= 2020 667
imp 40205 89
all 40206
imp 40207 89
imp 40208 89
imp 665 40209
imp 40210 89
imp 878 40211
imp 871 40212
imp 40204 40213
all 40214
all 40215
all 40216
all 40217
all 40218
spec 887 889 3459
spec 40219 293 40220
spec 40193 260 40221
spec 40167 283 40222
spec 40128 2442 40223
spec 40089 17 40224
spec 40047 5 40225
mp 40005 40226 3459
mp 12304 40227 3459
mp 276 40228 3459
mp 37264 40004 40229
imp 40081 674
imp 39762 40231
all 40232
all 40233
imp 40119 831
imp 40009 40235
all 40236
all 40237
* 707 283
s 40239
= 7 40240
imp 40241 89
all 40242
imp 40243 89
* 1 40240
+ 40245 5
= 260 40246
imp 40247 89
all 40248
imp 40249 89
imp 40250 89
imp 40244 40251
imp 40252 89
imp 40253 39836
imp 40032 40254
imp 40238 40255
imp 40051 39778
all 40257
all 40258
imp 674 40081
imp 39762 40260
imp 40259 40261
all 40262
imp 659 40025
all 40264
all 40265
imp 831 40119
imp 871 40267
imp 40266 40268
all 40269
all 40270
= 896 667
imp 40272 89
all 40273
imp 40274 89
imp 40275 89
imp 665 40276
imp 40277 89
imp 40066 40278
imp 659 40279
all 40280
all 40281
= 293 777
imp 40283 89
all 40284
imp 40285 89
imp 40286 89
imp 775 40287
imp 40288 89
imp 40289 39777
imp 871 40290
imp 40282 40291
all 40292
all 40293
all 40294
imp 40104 674
imp 659 40296
all 40297
all 40298
imp 878 40024
imp 871 40300
imp 40299 40301
all 40302
all 40303
all 40304
all 40305
= 2020 856
imp 40307 89
all 40308
imp 40309 89
imp 40310 89
imp 854 40311
imp 40312 89
imp 40313 674
imp 659 40314
all 40315
all 40316
= 1479 667
imp 40318 89
all 40319
imp 40320 89
imp 40321 89
imp 665 40322
imp 40323 89
imp 878 40324
imp 871 40325
imp 40317 40326
all 40327
all 40328
all 40329
all 40330
all 40331
spec 887 295 3459
spec 40332 267 40333
spec 40306 132 40334
spec 40295 117 40335
spec 40271 2442 40336
spec 40263 17 40337
spec 40256 1 40338
mp 40234 40339 3459
mp 12304 40340 3459
mp 292 40341 3459
mp 37903 40230 40342
mp 37279 3459 3459
intro 40344
intro 40345
mp 39805 40343 40346
intro 40347
dne 40348
mp 37279 39791 40349
mp 15864 3459 40350
= 7 37588
imp 40352 89
all 40353
imp 40354 89
+ 37593 5
= 889 40356
imp 40357 89
all 40358
imp 40359 89
imp 40360 89
imp 40355 40361
imp 40362 89
* 37586 283
s 40364
= 7 40365
imp 40366 89
all 40367
imp 40368 89
* 1 40365
+ 40370 5
= 260 40371
imp 40372 89
all 40373
imp 40374 89
imp 40375 89
imp 40369 40376
imp 40377 89
imp 40363 40378
imp 39729 40379
spec 40233 173 3459
spec 40380 26315 40381
mp 39724 40382 39790
mp 39803 3459 3459
intro 40384
intro 40385
mp 39805 40343 40386
intro 40387
dne 40388
mp 39803 40383 40389
mp 15880 40351 40390
intro 40391
intro 40392
= 118 1150
imp 40394 89
all 40395
imp 40396 89
imp 19031 7682
imp 769 40398
spec 215 17 3459
spec 40399 1152 40400
imp 31642 769
spec 405 17 3459
spec 40402 1152 40403
mp 12304 40404 3459
mp 40397 40401 40405
mp 39719 40406 3459
mp 2270 40393 40407
mp 15883 3459 40408
intro 40409
* 2022 17
+ 39837 40411
s 40412
+ 40413 1
s 6
* 40415 267
s 40416
= 40414 40417
imp 40418 89
all 40419
imp 40420 89
* 1 40417
+ 40422 40412
= 295 40423
imp 40424 89
all 40425
imp 40426 89
imp 40427 89
imp 40421 40428
imp 40429 89
+ 117 2021
s 40431
+ 40432 1
* 40415 283
s 40434
= 40433 40435
imp 40436 89
all 40437
imp 40438 89
* 1 40435
+ 40440 40431
= 260 40441
imp 40442 89
all 40443
imp 40444 89
imp 40445 89
imp 40439 40446
imp 40447 89
imp 40448 89
imp 40430 40449
imp 40450 89
subst 1891 17 1152 3459 12967
+ 2039 40411
s 40453
+ 40454 1
* 39380 267
s 40456
= 40455 40457
imp 40458 89
all 40459
imp 40460 89
* 1 40457
+ 40462 40453
= 295 40463
imp 40464 89
all 40465
imp 40466 89
imp 40467 89
imp 40461 40468
imp 40469 89
+ 5 2021
s 40471
+ 40472 1
* 39380 283
s 40474
= 40473 40475
imp 40476 89
all 40477
imp 40478 89
* 1 40475
+ 40480 40471
= 260 40481
imp 40482 89
all 40483
imp 40484 89
imp 40485 89
imp 40479 40486
imp 40487 89
imp 40488 89
imp 40470 40489
imp 40490 89
* 2720 260
s 40492
= 174 40493
imp 40494 89
all 40495
imp 40496 89
* 1 40493
+ 40498 17
= 267 40499
imp 40500 89
all 40501
imp 40502 89
imp 40503 89
imp 40497 40504
imp 40505 89
= 4192 40493
imp 40507 89
all 40508
imp 40509 89
+ 40498 1152
= 267 40511
imp 40512 89
all 40513
imp 40514 89
imp 40515 89
imp 40510 40516
imp 40517 89
* 3198 267
s 40519
= 3679 40520
imp 40521 89
all 40522
imp 40523 89
* 1 40520
+ 40525 1150
= 295 40526
imp 40527 89
all 40528
imp 40529 89
imp 40530 89
imp 40524 40531
imp 40532 89
= 7 40520
imp 40534 89
all 40535
imp 40536 89
+ 40525 5
= 295 40538
imp 40539 89
all 40540
imp 40541 89
imp 40542 89
imp 40537 40543
imp 40544 89
= 1152 1
imp 40545 40546
imp 40533 40547
* 4111 295
s 40549
= 174 40550
imp 40551 89
all 40552
imp 40553 89
* 1 40550
+ 40555 17
= 293 40556
imp 40557 89
all 40558
imp 40559 89
imp 40560 89
imp 40554 40561
imp 40562 89
= 7 40550
imp 40564 89
all 40565
imp 40566 89
+ 40555 5
= 293 40568
imp 40569 89
all 40570
imp 40571 89
imp 40572 89
imp 40567 40573
imp 40574 89
imp 40575 109
imp 40563 40576
all 40577
imp 37724 109
imp 37369 40579
all 40580
all 40581
= 896 610
imp 40583 89
all 40584
imp 40585 89
imp 40586 89
imp 609 40587
imp 40588 89
= 896 285
imp 40590 89
all 40591
imp 40592 89
imp 40593 89
imp 282 40594
imp 40595 89
imp 40596 109
imp 40589 40597
all 40598
all 40599
all 40600
spec 764 260 3459
spec 40601 283 40602
spec 40582 1152 40603
spec 40578 894 40604
spec 40548 5 40605
* 2720 889
s 40607
= 4192 40608
imp 40609 89
all 40610
imp 40611 89
* 1 40608
+ 40613 1152
= 896 40614
imp 40615 89
all 40616
imp 40617 89
imp 40618 89
imp 40612 40619
imp 40620 89
= 3679 2720
imp 40622 89
all 40623
imp 40624 89
= 3743 3198
imp 40626 89
all 40627
imp 40628 89
* 3198 896
s 40630
= 7 40631
imp 40632 89
all 40633
imp 40634 89
* 1 40631
+ 40636 5
= 894 40637
imp 40638 89
all 40639
imp 40640 89
imp 40641 89
imp 40635 40642
imp 40643 89
imp 40644 40545
imp 40629 40645
spec 39780 1152 3459
spec 40646 894 40647
spec 97 2442 3459
mp 40625 40648 40649
mp 40621 40650 3459
mp 40518 40606 40651
* 6 267
s 40653
= 255 40654
imp 40655 89
all 40656
imp 40657 89
* 1 40654
+ 40659 117
= 295 40660
imp 40661 89
all 40662
imp 40663 89
imp 40664 89
imp 40658 40665
imp 40666 89
subst 40667 17 1152 3459 3459
mp 40506 40652 40668
+ 39376 2023
s 40670
+ 40671 1
= 40672 40457
imp 40673 89
all 40674
imp 40675 89
+ 40462 40670
= 295 40677
imp 40678 89
all 40679
imp 40680 89
imp 40681 89
imp 40676 40682
imp 40683 89
+ 1150 2039
s 40685
+ 40686 1
= 40687 40475
imp 40688 89
all 40689
imp 40690 89
+ 40480 40685
= 260 40692
imp 40693 89
all 40694
imp 40695 89
imp 40696 89
imp 40691 40697
imp 40698 89
imp 40699 89
imp 40684 40700
imp 40701 89
* 2720 132
s 40703
= 7 40704
imp 40705 89
all 40706
imp 40707 89
* 1 40704
+ 40709 5
= 283 40710
imp 40711 89
all 40712
imp 40713 89
imp 40714 89
imp 40708 40715
imp 40716 89
= 3197 40704
imp 40718 89
all 40719
imp 40720 89
+ 40709 894
= 283 40722
imp 40723 89
all 40724
imp 40725 89
imp 40726 89
imp 40721 40727
imp 40728 89
* 3198 283
s 40730
= 4192 40731
imp 40732 89
all 40733
imp 40734 89
* 1 40731
+ 40736 1152
= 260 40737
imp 40738 89
all 40739
imp 40740 89
imp 40741 89
imp 40735 40742
imp 40743 89
= 7 40731
imp 40745 89
all 40746
imp 40747 89
+ 40736 5
= 260 40749
imp 40750 89
all 40751
imp 40752 89
imp 40753 89
imp 40748 40754
imp 40755 89
imp 40756 9670
imp 40744 40757
* 4111 260
s 40759
= 174 40760
imp 40761 89
all 40762
imp 40763 89
* 1 40760
+ 40765 17
= 267 40766
imp 40767 89
all 40768
imp 40769 89
imp 40770 89
imp 40764 40771
imp 40772 89
= 7 40760
imp 40774 89
all 40775
imp 40776 89
+ 40765 5
= 267 40778
imp 40779 89
all 40780
imp 40781 89
imp 40782 89
imp 40777 40783
imp 40784 89
imp 40785 109
imp 40773 40786
all 40787
= 7 39569
imp 40789 89
all 40790
imp 40791 89
+ 39574 5
= 295 40793
imp 40794 89
all 40795
imp 40796 89
imp 40797 89
imp 40792 40798
imp 40799 89
imp 40800 109
imp 39582 40801
all 40802
all 40803
= 293 610
imp 40805 89
all 40806
imp 40807 89
imp 40808 89
imp 609 40809
imp 40810 89
= 293 285
imp 40812 89
all 40813
imp 40814 89
imp 40815 89
imp 282 40816
imp 40817 89
imp 40818 109
imp 40811 40819
all 40820
all 40821
all 40822
spec 764 132 3459
spec 40823 117 40824
spec 40804 1152 40825
spec 40788 896 40826
spec 40758 1 40827
* 2720 295
s 40829
= 3197 40830
imp 40831 89
all 40832
imp 40833 89
* 1 40830
+ 40835 894
= 293 40836
imp 40837 89
all 40838
imp 40839 89
imp 40840 89
imp 40834 40841
imp 40842 89
* 3198 293
s 40844
= 7 40845
imp 40846 89
all 40847
imp 40848 89
* 1 40845
+ 40850 5
= 889 40851
imp 40852 89
all 40853
imp 40854 89
imp 40855 89
imp 40849 40856
imp 40857 89
imp 40858 40756
imp 40629 40859
spec 40233 1152 3459
spec 40860 896 40861
mp 40625 40862 40649
mp 40843 40863 3459
mp 40729 40828 40864
s 31738
= 174 40866
imp 40867 89
all 40868
imp 40869 89
* 1 40866
+ 40871 17
= 260 40872
imp 40873 89
all 40874
imp 40875 89
imp 40876 89
imp 40870 40877
imp 40878 89
subst 40879 17 1152 3459 3459
mp 40717 40865 40880
* 39309 132
s 40882
= 39328 40883
imp 40884 89
all 40885
imp 40886 89
* 1 40883
+ 40888 39326
= 283 40889
imp 40890 89
all 40891
imp 40892 89
imp 40893 89
imp 40887 40894
imp 40895 89
* 39309 260
s 40897
= 39308 40898
imp 40899 89
all 40900
imp 40901 89
* 1 40898
+ 40903 39306
= 267 40904
imp 40905 89
all 40906
imp 40907 89
imp 40908 89
imp 40902 40909
imp 40910 89
mp 40911 3459 3459
mp 40896 40912 3459
intro 40913
subst 40702 896 1 40881 40914
subst 40491 894 5 40669 40915
subst 40451 1152 17 40452 40916
mp 15883 3459 40917
intro 40918
mp 39719 40410 40919
intro 40920
dne 40921
intro 40922
intro 40923
intro 40924
gen 40925
gen 40926
gen 40927
mp 15913 3459 40928
mp 38992 3459 3459
mp 39007 40930 3459
intro 40931
mp 39010 40929 40932
intro 40933
mp 39013 39717 40934
intro 40935
mp 39016 39686 40936
intro 40937
mp 39019 39652 40938
intro 40939
mp 39650 39651 40940
intro 40941
mp 39547 39548 40942
intro 40943
mp 39494 39495 40944
intro 40945
intro 40946
mp 39258 3459 3459
intro 40948
intro 40949
mp 39260 3459 40950
intro 40951
dne 40952
mp 39258 40947 40953
intro 40954
mp 39007 3459 3459
intro 40956
intro 40957
mp 39260 3459 40958
intro 40959
dne 40960
mp 39007 40955 40961
intro 40962
mp 39261 40963 3459
mp 39438 3459 40964
intro 40965
gen 40966
mp 39263 3459 40967
intro 40968
dne 40969
mp 39367 3459 40970
intro 40971
gen 40972
mp 39266 39296 40973
intro 40974
dne 40975
intro 40976
mp 39050 3459 3459
intro 40978
intro 40979
mp 39052 3459 40980
intro 40981
dne 40982
mp 39050 40977 40983
intro 40984
mp 39043 3459 3459
intro 40986
intro 40987
mp 39052 3459 40988
intro 40989
dne 40990
mp 39043 40985 40991
intro 40992
mp 39053 40993 3459
mp 39251 3459 40994
intro 40995
gen 40996
mp 39055 3459 40997
intro 40998
dne 40999
mp 39196 3459 41000
intro 41001
gen 41002
mp 39058 39142 41003
intro 41004
dne 41005
intro 41006
mp 971 3459 3459
intro 41008
intro 41009
mp 973 3459 41010
intro 41011
dne 41012
mp 971 41007 41013
intro 41014
mp 955 3459 3459
intro 41016
intro 41017
mp 973 3459 41018
intro 41019
dne 41020
mp 955 41015 41021
intro 41022
mp 974 3459 3459
intro 41024
intro 41025
mp 976 3459 41026
intro 41027
dne 41028
mp 974 41023 41029
intro 41030
mp 937 3459 3459
intro 41032
intro 41033
mp 976 3459 41034
intro 41035
dne 41036
mp 937 41031 41037
intro 41038
mp 977 3459 3459
intro 41040
intro 41041
mp 979 3459 41042
intro 41043
dne 41044
mp 977 41039 41045
intro 41046
mp 979 3459 36947
intro 41048
dne 41049
mp 253 41047 41050
intro 41051
mp 980 3459 3459
intro 41053
intro 41054
mp 982 3459 41055
intro 41056
dne 41057
mp 980 41052 41058
intro 41059
mp 982 3459 36963
intro 41061
dne 41062
mp 237 41060 41063
intro 41064
mp 983 41065 3459
mp 39031 3459 41066
intro 41067
gen 41068
mp 985 3459 41069
intro 41070
dne 41071
mp 38977 3459 41072
intro 41073
gen 41074
mp 988 3459 41075
intro 41076
dne 41077
mp 38922 3459 41078
intro 41079
gen 41080
mp 991 3459 41081
intro 41082
dne 41083
mp 38867 3459 41084
intro 41085
gen 41086
mp 994 3459 41087
intro 41088
dne 41089
intro 41090
gen 41091
gen 41092
gen 41093
gen 41094
gen 41095
mp 1074 38828 41096
intro 41097
imp 40800 89
all 41099
imp 863 89
all 41101
imp 41102 89
= 889 470
imp 41104 89
all 41105
imp 41106 89
imp 41107 89
imp 459 41108
imp 41109 89
imp 41110 89
all 41111
imp 41112 89
all 41113
spec 487 260 3459
spec 41114 283 41115
spec 41103 5 41116
* 707 295
s 41118
= 7 41119
imp 41120 89
all 41121
imp 41122 89
* 1 41119
+ 41124 5
= 293 41125
imp 41126 89
all 41127
imp 41128 89
imp 41129 89
imp 41123 41130
imp 41131 89
= 174 535
imp 41133 89
all 41134
imp 41135 89
* 1 535
+ 41137 17
= 260 41138
imp 41139 89
all 41140
imp 41141 89
imp 41142 89
imp 41136 41143
imp 41144 89
= 7 535
imp 41146 89
all 41147
imp 41148 89
+ 41137 5
= 260 41150
imp 41151 89
all 41152
imp 41153 89
imp 41154 89
imp 41149 41155
imp 41156 89
* 707 260
s 41158
= 174 41159
imp 41160 89
all 41161
imp 41162 89
* 1 41159
+ 41164 17
= 267 41165
imp 41166 89
all 41167
imp 41168 89
imp 41169 89
imp 41163 41170
imp 41171 89
= 7 41159
imp 41173 89
all 41174
imp 41175 89
+ 41164 5
= 267 41177
imp 41178 89
all 41179
imp 41180 89
imp 41181 89
imp 41176 41182
imp 41183 89
imp 41184 109
imp 41172 41185
* 709 267
s 41187
= 174 41188
imp 41189 89
all 41190
imp 41191 89
* 1 41188
+ 41193 17
= 295 41194
imp 41195 89
all 41196
imp 41197 89
imp 41198 89
imp 41192 41199
imp 41200 89
= 7 41188
imp 41202 89
all 41203
imp 41204 89
+ 41193 5
= 295 41206
imp 41207 89
all 41208
imp 41209 89
imp 41210 89
imp 41205 41211
imp 41212 89
imp 41213 109
imp 41201 41214
all 41215
spec 37907 17 37928
spec 41216 1 41217
spec 41186 5 41218
= 708 283
imp 41220 89
all 41221
imp 41222 89
imp 41132 41184
imp 41223 41224
imp 39102 831
imp 816 41226
all 41227
spec 41228 17 3459
spec 41225 1 41229
mp 32584 41230 3459
mp 40800 41231 3459
mp 41157 41219 41232
mp 41145 41233 3459
subst 41132 1 5 41234 3459
mp 39582 3459 41235
intro 41236
gen 41237
mp 41100 41117 41238
intro 41239
dne 41240
intro 41241
intro 41242
intro 41243
gen 41244
gen 41245
gen 41246
gen 41247
gen 41248
gen 41249
gen 41250
mp 888 41098 41251
intro 41252
imp 515 421
imp 382 41254
all 41255
= 32785 5
imp 41257 89
all 41258
imp 41259 89
imp 41260 89
imp 41256 41261
imp 41262 89
imp 41263 89
imp 382 41264
imp 41265 89
imp 41266 89
all 41267
+ 260 117
+ 41269 1
= 41270 5
imp 41271 89
all 41272
imp 41273 89
imp 41274 89
imp 424 41275
imp 41276 89
imp 41277 89
imp 382 41278
imp 41279 89
imp 41280 89
all 41281
imp 41282 89
spec 434 118 3459
spec 41283 5 41284
= 708 9126
imp 41286 89
all 41287
imp 41288 89
+ 9131 132
= 17 41290
imp 41291 89
all 41292
imp 41293 89
imp 41294 89
imp 41289 41295
imp 41296 89
imp 9280 39075
all 41298
all 41299
imp 41300 89
imp 41297 41301
imp 41302 89
imp 41303 89
all 41304
imp 41305 89
imp 41306 89
all 41307
imp 41308 89
imp 831 784
imp 816 41310
all 41311
all 41312
imp 41313 89
all 41314
= 8 283
imp 41316 89
all 41317
imp 41318 89
imp 41319 421
imp 382 41320
all 41321
imp 863 784
imp 9280 41323
all 41324
all 41325
imp 41326 89
all 41327
imp 41328 89
imp 11490 41329
imp 41322 41330
imp 382 41331
imp 39102 784
imp 659 41333
all 41334
all 41335
imp 41336 89
all 41337
imp 41338 89
imp 8247 41339
imp 424 41340
imp 382 41341
all 41342
imp 40278 784
imp 659 41344
all 41345
all 41346
imp 41347 89
all 41348
imp 41349 89
imp 9284 41350
imp 424 41351
imp 382 41352
all 41353
all 41354
spec 797 132 3459
spec 41355 117 41356
spec 41343 17 41357
spec 41332 1 41358
mp 382 41359 3459
mp 41256 41360 3459
= 11474 32784
imp 41362 89
all 41363
imp 41364 89
= 2941 41269
imp 41366 89
all 41367
imp 41368 89
imp 41274 11490
imp 41369 41370
imp 113 8247
imp 9276 41372
all 41373
spec 130 132 3459
spec 41374 7653 41375
spec 41371 1 41376
= 7653 7653
spec 41363 5 3459
refl 7653
law 41380
mp 41378 41379 41381
intro 41382
mp 41365 41377 41383
mp 41260 41384 3459
mp 16412 41361 41385
* 938 5
s 41387
= 956 41388
imp 41389 89
all 41390
imp 41391 89
* 1 41388
+ 41393 283
= 17 41394
imp 41395 89
all 41396
imp 41397 89
imp 41398 89
imp 41392 41399
imp 41400 89
imp 19715 39103
all 41402
all 41403
imp 41404 89
imp 41401 41405
imp 41406 89
imp 41407 89
all 41408
imp 41409 89
imp 41410 89
all 41411
imp 41412 89
= 708 9111
imp 41414 89
all 41415
imp 41416 89
+ 9116 132
= 5 41418
imp 41419 89
all 41420
imp 41421 89
imp 41422 89
imp 41417 41423
imp 41424 89
= 132 37064
imp 41426 89
all 41427
imp 41428 89
imp 41429 89
imp 37062 41430
imp 41431 89
= 117 37064
imp 41433 89
all 41434
imp 41435 89
imp 41436 89
imp 37062 41437
imp 41438 89
imp 41432 41439
imp 9280 41440
all 41441
all 41442
imp 41443 89
imp 41425 41444
imp 41445 89
imp 41446 89
all 41447
imp 41319 567
imp 382 41449
all 41450
imp 31662 645
imp 382 41452
all 41453
* 938 132
s 41455
= 174 41456
imp 41457 89
all 41458
imp 41459 89
* 1 41456
+ 41461 17
= 5 41462
imp 41463 89
all 41464
imp 41465 89
imp 41466 89
imp 41460 41467
imp 41468 89
= 283 667
imp 41470 89
all 41471
imp 41472 89
imp 41473 89
imp 665 41474
imp 41475 89
imp 41476 681
imp 19715 41477
all 41478
all 41479
imp 41480 89
imp 41469 41481
imp 41482 89
imp 41483 89
all 41484
imp 41485 89
imp 417 41486
imp 41454 41487
imp 641 41488
imp 417 519
imp 382 41490
all 41491
= 5 41138
imp 41493 89
all 41494
imp 41495 89
imp 41496 89
imp 41136 41497
imp 41498 89
= 260 824
imp 41500 89
all 41501
imp 41502 89
imp 41503 89
imp 822 41504
imp 41505 89
= 117 824
imp 41507 89
all 41508
imp 41509 89
imp 41510 89
imp 822 41511
imp 41512 89
imp 41506 41513
imp 659 41514
all 41515
all 41516
imp 41517 89
imp 41499 41518
imp 41519 89
imp 41520 89
all 41521
imp 41522 89
imp 515 41523
imp 41492 41524
imp 511 41525
all 41526
spec 697 1 3459
spec 696 5 41528
spec 41527 117 41529
spec 41489 17 41530
mp 378 41531 3459
mp 41451 41532 3459
= 41270 17
imp 41534 89
all 41535
imp 41536 89
= 118 41269
imp 41538 89
all 41539
imp 41540 89
= 133 7600
imp 41542 89
all 41543
imp 41544 89
+ 7600 1
= 41546 5
imp 41547 89
all 41548
imp 41549 89
imp 41550 769
imp 41545 41551
spec 19319 32784 19320
spec 41552 5 41553
= 19764 32784
spec 41539 283 3459
spec 29813 283 29814
mp 41555 41556 41557
intro 41558
mp 41541 41554 41559
mp 41537 41560 3459
mp 122 41533 41561
= 939 958
imp 41563 89
all 41564
imp 41565 89
+ 963 260
= 17 41567
imp 41568 89
all 41569
imp 41570 89
imp 41571 89
imp 41566 41572
imp 41573 89
= 174 293
imp 41575 89
all 41576
imp 41577 89
imp 40081 477
imp 41578 41579
all 41580
all 41581
imp 41582 89
imp 41574 41583
imp 41584 89
imp 41585 89
all 41586
imp 41587 89
imp 41588 89
all 41589
imp 41590 89
spec 41589 1 3459
imp 863 41439
imp 9280 41593
all 41594
all 41595
imp 41596 89
imp 41425 41597
imp 41598 89
spec 41408 17 3459
mp 41425 3459 3459
= 283 36782
imp 41602 89
all 41603
imp 41604 89
imp 41605 89
imp 36781 41606
imp 41607 89
= 132 36782
imp 41609 89
all 41610
imp 41611 89
imp 41612 89
imp 36781 41613
imp 41614 89
imp 41608 41615
imp 9105 41616
= 283 824
imp 41618 89
all 41619
imp 41620 89
imp 41621 89
imp 822 41622
imp 41623 89
imp 41506 41624
imp 41578 41625
all 41626
spec 41627 5 3459
spec 41617 1 41628
mp 9280 41629 3459
imp 37724 41608
imp 9105 41631
imp 40081 41506
imp 41578 41633
all 41634
spec 41635 5 3459
spec 41632 1 41636
mp 9280 41637 3459
mp 863 41638 3459
mp 41432 41630 41639
intro 41640
intro 41641
gen 41642
gen 41643
mp 41596 41601 41644
intro 41645
mp 41599 41600 41646
intro 41647
mp 41410 41592 41648
intro 41649
intro 41650
mp 41443 3459 3459
intro 41652
intro 41653
mp 41445 3459 41654
intro 41655
dne 41656
mp 41443 41651 41657
intro 41658
intro 41601
intro 41660
mp 41445 3459 41661
intro 41662
dne 41663
mp 41425 41659 41664
intro 41665
mp 41446 41666 3459
mp 41591 3459 41667
intro 41668
gen 41669
mp 41448 41562 41670
intro 41671
dne 41672
mp 41413 3459 41673
intro 41674
gen 41675
mp 41315 41386 41676
intro 41677
dne 41678
intro 41679
mp 41260 3459 3459
intro 41681
intro 41682
mp 41262 3459 41683
intro 41684
dne 41685
mp 41260 41680 41686
intro 41687
mp 41256 3459 3459
intro 41689
intro 41690
mp 41262 3459 41691
intro 41692
dne 41693
mp 41256 41688 41694
intro 41695
mp 41263 3459 3459
intro 41697
intro 41698
mp 41265 3459 41699
intro 41700
dne 41701
mp 41263 41696 41702
intro 41703
mp 382 3459 3459
intro 41705
intro 41706
mp 41265 3459 41707
intro 41708
dne 41709
mp 382 41704 41710
intro 41711
mp 41266 41712 3459
mp 41309 3459 41713
intro 41714
gen 41715
mp 41268 41285 41716
intro 41717
dne 41718
gen 41719
gen 41720
gen 41721
gen 41722
mp 848 41253 41723
intro 41724
imp 831 41439
imp 3363 41726
all 41727
all 41728
imp 41729 89
all 41730
imp 41731 89
imp 417 41732
all 41733
spec 41733 5 3459
mp 12651 41735 12684
intro 41736
= 174 707
imp 41738 89
all 41739
imp 41740 89
imp 41741 41726
all 41742
all 41743
imp 41744 89
all 41745
imp 41746 89
imp 574 41747
imp 41733 41748
all 41749
= 2 17
imp 41751 89
all 41752
imp 41753 89
= 174 0
imp 41755 89
all 41756
imp 41757 89
imp 41758 785
all 41759
all 41760
imp 41761 89
all 41762
imp 41763 89
imp 41754 41764
ind 41733
= 0 470
imp 41767 89
all 41768
imp 41769 89
imp 41770 89
imp 459 41771
imp 41772 89
imp 37071 41773
imp 41758 41774
all 41775
all 41776
spec 41762 0 3459
imp 102 1611
imp 259 41779
spec 9289 0 9290
spec 41780 5 41781
mp 41758 41782 3459
spec 102 5 3459
mp 41754 41783 41784
mp 9271 9272 41785
intro 41786
dne 41787
intro 41788
intro 41789
gen 41790
gen 41791
mp 41777 41778 41792
intro 41793
intro 41794
mp 41765 41766 41795
mp 417 3459 3459
= 174 709
imp 41798 89
all 41799
imp 41800 89
imp 863 681
imp 41801 41802
all 41803
all 41804
imp 41805 89
all 41806
imp 41807 89
imp 36789 89
all 41809
imp 831 89
all 41811
imp 41812 89
= 293 470
imp 41814 89
all 41815
imp 41816 89
imp 41817 89
imp 459 41818
imp 41819 89
imp 41820 89
all 41821
imp 41822 89
all 41823
spec 487 283 3459
spec 41824 132 41825
spec 41813 5 41826
= 174 938
imp 41828 89
all 41829
imp 41830 89
imp 39102 41513
imp 41831 41832
all 41833
all 41834
imp 41835 89
all 41836
imp 41837 89
= 174 40240
imp 41839 89
all 41840
imp 41841 89
+ 40245 17
= 5 41843
imp 41844 89
all 41845
imp 41846 89
imp 41847 89
imp 41842 41848
imp 41849 89
imp 41624 41513
imp 816 41851
all 41852
all 41853
imp 41854 89
imp 41850 41855
imp 41856 89
imp 41857 89
all 41858
= 59 260
imp 41860 89
all 41861
imp 41862 89
imp 41319 41863
imp 382 41864
all 41865
* 709 260
s 41867
= 174 41868
imp 41869 89
all 41870
imp 41871 89
* 1 41868
+ 41873 17
= 5 41874
imp 41875 89
all 41876
imp 41877 89
imp 41878 89
imp 41872 41879
imp 41880 89
= 260 856
imp 41882 89
all 41883
imp 41884 89
imp 41885 89
imp 854 41886
imp 41887 89
= 117 856
imp 41889 89
all 41890
imp 41891 89
imp 41892 89
imp 854 41893
imp 41894 89
imp 41888 41895
imp 9280 41896
all 41897
all 41898
imp 41899 89
imp 41881 41900
imp 41901 89
imp 41902 89
all 41903
imp 41904 89
imp 41319 41905
imp 41866 41906
imp 13302 41907
= 59 267
imp 41909 89
all 41910
imp 41911 89
imp 417 41912
imp 382 41913
all 41914
= 5 39575
imp 41916 89
all 41917
imp 41918 89
imp 41919 89
imp 39573 41920
imp 41921 89
= 267 39095
imp 41923 89
all 41924
imp 41925 89
imp 41926 89
imp 39093 41927
imp 41928 89
= 117 39095
imp 41930 89
all 41931
imp 41932 89
imp 41933 89
imp 39093 41934
imp 41935 89
imp 41929 41936
imp 659 41937
all 41938
all 41939
imp 41940 89
imp 41922 41941
imp 41942 89
imp 41943 89
all 41944
imp 41945 89
imp 31662 41946
imp 41915 41947
imp 13537 41948
all 41949
= 295 667
imp 41951 89
all 41952
imp 41953 89
imp 41954 89
imp 665 41955
imp 41956 89
imp 41957 681
imp 659 41958
all 41959
all 41960
imp 41961 89
imp 655 41962
imp 41963 89
imp 41964 89
all 41965
imp 41966 89
imp 417 41967
imp 648 41968
imp 641 41969
all 41970
all 41971
spec 697 5 3459
spec 41972 117 41973
spec 41950 17 41974
spec 41908 1 41975
mp 511 41976 3459
= 8 267
imp 41978 89
all 41979
imp 41980 89
imp 41981 41863
imp 382 41982
spec 41983 1 3459
mp 382 41984 3459
= 133 260
imp 41986 89
all 41987
imp 41988 89
= 25 283
imp 41990 89
all 41991
imp 41992 89
imp 16412 113
imp 41993 41994
spec 129 117 34612
spec 41995 283 41996
mp 515 41997 3459
mp 41989 41998 3459
mp 31662 41985 41999
intro 42000
intro 42001
gen 42002
mp 522 41977 42003
= 25 295
imp 42005 89
all 42006
imp 42007 89
imp 9284 113
imp 42008 42009
spec 129 260 34612
spec 42010 117 42011
= 8 295
imp 42013 89
all 42014
imp 42015 89
imp 37581 42016
= 8 293
imp 42018 89
all 42019
imp 42020 89
imp 863 42021
all 42022
= 8 889
imp 42024 89
all 42025
imp 42026 89
imp 41110 42027
all 42028
all 42029
spec 702 260 3459
spec 42030 283 42031
spec 42023 17 42032
spec 42017 1 42033
mp 36789 42034 3459
mp 41981 42012 42035
mp 11790 42036 3459
mp 515 42004 42037
= 174 940
imp 42039 89
all 42040
imp 42041 89
imp 40081 41895
imp 42042 42043
all 42044
all 42045
imp 42046 89
all 42047
imp 42048 89
spec 42047 1 3459
imp 18139 89
= 260 37896
imp 42052 89
all 42053
imp 42054 89
imp 42055 89
imp 37895 42056
imp 42057 89
= 132 37896
imp 42059 89
all 42060
imp 42061 89
imp 42062 89
imp 37895 42063
imp 42064 89
imp 42058 42065
imp 19310 42066
= 283 39095
imp 42068 89
all 42069
imp 42070 89
imp 42071 89
imp 39093 42072
imp 42073 89
imp 41929 42074
imp 19715 42075
all 42076
spec 42077 5 3459
spec 42067 1 42078
mp 816 42079 3459
= 7 37251
imp 42081 89
all 42082
imp 42083 89
+ 37256 5
= 896 42085
imp 42086 89
all 42087
imp 42088 89
imp 42089 89
imp 42084 42090
imp 42091 89
imp 42092 42058
imp 19310 42093
imp 40119 41929
imp 19715 42095
all 42096
spec 42097 5 3459
spec 42094 1 42098
mp 816 42099 3459
mp 39102 42100 3459
mp 41624 42080 42101
intro 42102
= 25 260
imp 42104 89
all 42105
imp 42106 89
imp 1463 1611
imp 126 42108
spec 215 5 3459
spec 42109 283 42110
= 255 6
imp 42112 89
all 42113
imp 42114 89
imp 42115 126
spec 405 5 3459
spec 42116 283 42117
mp 41831 42118 3459
mp 42107 42111 42119
mp 42051 42120 3459
mp 816 42103 42121
mp 41513 3459 42122
intro 42123
* 6 295
s 42125
= 174 42126
imp 42127 89
all 42128
imp 42129 89
* 1 42126
+ 42131 17
= 132 42132
imp 42133 89
all 42134
imp 42135 89
imp 42136 89
imp 42130 42137
imp 42138 89
subst 1918 5 283 3459 10887
* 938 293
s 42141
= 7 42142
imp 42143 89
all 42144
imp 42145 89
* 1 42142
+ 42147 5
= 889 42148
imp 42149 89
all 42150
imp 42151 89
imp 42152 89
imp 42146 42153
imp 42154 89
* 940 295
s 42156
= 7 42157
imp 42158 89
all 42159
imp 42160 89
* 1 42157
+ 42162 5
= 132 42163
imp 42164 89
all 42165
imp 42166 89
imp 42167 89
imp 42161 42168
imp 42169 89
= 708 42142
imp 42171 89
all 42172
imp 42173 89
+ 42147 132
= 889 42175
imp 42176 89
all 42177
imp 42178 89
imp 42179 89
imp 42174 42180
imp 42181 89
* 940 889
s 42183
= 956 42184
imp 42185 89
all 42186
imp 42187 89
* 1 42184
+ 42189 283
= 896 42190
imp 42191 89
all 42192
imp 42193 89
imp 42194 89
imp 42188 42195
imp 42196 89
= 7 42184
imp 42198 89
all 42199
imp 42200 89
+ 42189 5
= 896 42202
imp 42203 89
all 42204
imp 42205 89
imp 42206 89
imp 42201 42207
imp 42208 89
imp 42209 18136
imp 42197 42210
* 1410 896
s 42212
= 174 42213
imp 42214 89
all 42215
imp 42216 89
* 1 42213
+ 42218 17
= 894 42219
imp 42220 89
all 42221
imp 42222 89
imp 42223 89
imp 42217 42224
imp 42225 89
= 7 42213
imp 42227 89
all 42228
imp 42229 89
+ 42218 5
= 894 42231
imp 42232 89
all 42233
imp 42234 89
imp 42235 89
imp 42230 42236
imp 42237 89
imp 42238 109
imp 42226 42239
all 42240
* 254 894
s 42242
= 174 42243
imp 42244 89
all 42245
imp 42246 89
* 1 42243
+ 42248 17
= 1152 42249
imp 42250 89
all 42251
imp 42252 89
imp 42253 89
imp 42247 42254
imp 42255 89
= 7 42243
imp 42257 89
all 42258
imp 42259 89
+ 42248 5
= 1152 42261
imp 42262 89
all 42263
imp 42264 89
imp 42265 89
imp 42260 42266
imp 42267 89
imp 42268 109
imp 42256 42269
all 42270
all 42271
= 1150 610
imp 42273 89
all 42274
imp 42275 89
imp 42276 89
imp 609 42277
imp 42278 89
= 1150 285
imp 42280 89
all 42281
imp 42282 89
imp 42283 89
imp 282 42284
imp 42285 89
imp 42286 109
imp 42279 42287
all 42288
all 42289
all 42290
spec 764 293 3459
spec 42291 295 42292
spec 42272 283 42293
spec 42241 117 42294
spec 42211 1 42295
mp 42182 42296 3459
mp 42155 42297 3459
subst 42170 117 1 42298 3459
intro 42299
* 6 889
s 42301
= 174 42302
imp 42303 89
all 42304
imp 42305 89
* 1 42302
+ 42307 17
= 896 42308
imp 42309 89
all 42310
imp 42311 89
imp 42312 89
imp 42306 42313
imp 42314 89
subst 13020 283 5 42140 13029
subst 42315 5 283 42316 3459
mp 42155 42300 42317
subst 42139 283 5 42140 42318
mp 41513 3459 42319
intro 42320
mp 42051 42124 42321
intro 42322
dne 42323
intro 42324
intro 42325
gen 42326
gen 42327
mp 41835 42050 42328
intro 42329
intro 42330
mp 41854 3459 3459
intro 42332
intro 42333
mp 41856 3459 42334
intro 42335
dne 42336
mp 41854 42331 42337
intro 42338
mp 41850 3459 3459
intro 42340
intro 42341
mp 41856 3459 42342
intro 42343
dne 42344
mp 41850 42339 42345
intro 42346
mp 41857 42347 3459
mp 42049 3459 42348
intro 42349
gen 42350
mp 41859 42038 42351
intro 42352
dne 42353
mp 41838 3459 42354
intro 42355
gen 42356
mp 41810 41827 42357
intro 42358
dne 42359
mp 41808 3459 42360
intro 42361
gen 42362
mp 41731 41797 42363
intro 42364
dne 42365
intro 42366
spec 34611 17 34613
mp 107 42368 34615
mp 574 42369 3459
mp 417 42367 42370
intro 42371
intro 42372
gen 42373
mp 41750 41796 42374
mp 41734 41737 42375
intro 42376
intro 42377
intro 42378
gen 42379
gen 42380
gen 42381
gen 42382
mp 798 41725 42383
intro 42384
+ 618 5
= 42386 283
imp 42387 89
all 42388
imp 42389 89
imp 42390 89
imp 282 42391
imp 42392 89
+ 618 17
= 42394 283
imp 42395 89
all 42396
imp 42397 89
imp 42398 89
imp 609 42399
imp 42400 89
= 255 40240
imp 42402 89
all 42403
imp 42404 89
* 40240 1
+ 42406 117
= 42407 260
imp 42408 89
all 42409
imp 42410 89
imp 42411 89
imp 42405 42412
imp 42413 89
+ 42406 5
= 42415 260
imp 42416 89
all 42417
imp 42418 89
imp 42419 89
imp 40244 42420
imp 42421 89
imp 42422 1462
imp 42414 42423
* 41868 1
+ 42425 17
= 42426 267
imp 42427 89
all 42428
imp 42429 89
imp 42430 89
imp 41872 42431
imp 42432 89
= 7 41868
imp 42434 89
all 42435
imp 42436 89
+ 42425 5
= 42438 267
imp 42439 89
all 42440
imp 42441 89
imp 42442 89
imp 42437 42443
imp 42444 89
imp 42445 109
imp 42433 42446
all 42447
= 733 295
imp 42449 89
all 42450
imp 42451 89
imp 42452 89
imp 732 42453
imp 42454 89
= 441 295
imp 42456 89
all 42457
imp 42458 89
imp 42459 89
imp 439 42460
imp 42461 89
imp 42462 109
imp 42455 42463
all 42464
all 42465
spec 752 132 3459
spec 42466 454 42467
spec 42448 5 42468
spec 42424 1 42469
imp 40253 42422
* 661 1
+ 42472 5
= 42473 267
imp 42474 89
all 42475
imp 42476 89
imp 42477 89
imp 665 42478
imp 42479 89
imp 674 42480
all 42481
= 295 470
imp 42483 89
all 42484
imp 42485 89
imp 42486 89
imp 459 42487
imp 42488 89
= 461 295
imp 42490 89
all 42491
imp 42492 89
imp 42493 89
imp 459 42494
imp 42495 89
imp 42489 42496
all 42497
all 42498
spec 757 132 3459
spec 42499 117 42500
spec 42482 17 42501
spec 42471 5 42502
mp 617 42503 3459
mp 42401 42470 42504
spec 42471 1 42502
mp 292 42506 3459
mp 42393 42505 42507
intro 42508
intro 42509
gen 42510
gen 42511
gen 42512
gen 42513
gen 42514
mp 765 42385 42515
intro 42516
mp 459 3459 3459
intro 42518
intro 42519
mp 476 3459 42520
intro 42521
dne 42522
mp 459 3459 42523
mp 474 3459 3459
intro 42525
intro 42526
mp 476 3459 42527
intro 42528
dne 42529
spec 42396 1 3459
* 278 5
+ 42532 17
= 42533 1
subst 3376 132 470 3459 9252
= 42533 42
= 618 284
spec 66 455 3459
spec 42537 1 42538
refl 461
law 42540
subst 42536 460 469 42539 42541
subst 42534 470 132 42535 42542
mp 462 42531 42543
intro 42544
mp 42398 3459 42545
intro 42546
gen 42547
mp 473 42530 42548
intro 42549
dne 42550
mp 465 42524 42551
intro 42552
intro 42553
gen 42554
gen 42555
gen 42556
gen 42557
mp 758 42517 42558
intro 42559
imp 719 89
all 42561
= 117 17
+ 714 17
= 715 42564
= 19709 6987
= 132 117
imp 42566 42567
spec 31779 17 31780
spec 42568 714 42569
* 709 17
+ 42571 132
= 42572 1
* 709 1
+ 42574 117
+ 42571 117
= 42575 42576
= 255 709
imp 42578 89
all 42579
imp 42580 89
= 708 938
imp 42582 89
all 42583
imp 42584 89
+ 9125 117
= 42586 260
+ 42574 132
= 42588 260
imp 42589 209
imp 42587 42590
imp 42585 42591
= 956 940
imp 42593 89
all 42594
imp 42595 89
+ 41387 132
= 42597 267
* 938 1
+ 42599 283
= 42600 267
imp 42601 209
imp 42598 42602
imp 42596 42603
all 42604
= 939 1410
imp 42606 89
all 42607
imp 42608 89
+ 957 283
= 42610 295
* 940 1
+ 42612 17
= 42613 295
imp 42614 209
imp 42611 42615
imp 42609 42616
all 42617
all 42618
= 708 1194
imp 42620 89
all 42621
imp 42622 89
+ 6817 117
= 42624 293
* 1410 1
+ 42626 17
= 42627 293
imp 42628 209
imp 42625 42629
imp 42623 42630
all 42631
all 42632
all 42633
all 31714
spec 727 283 3459
spec 42635 132 42636
spec 42634 17 42637
spec 42619 117 42638
spec 42605 1 42639
spec 42592 5 42640
mp 42581 42641 3459
mp 719 42642 3459
mp 716 42643 3459
mp 113 32558 42644
= 42572 260
= 42575 260
imp 42647 417
imp 42646 42648
imp 33963 42649
= 939 940
imp 42651 89
all 42652
imp 42653 89
+ 41387 283
= 42655 267
+ 42599 132
= 42657 267
imp 42658 209
imp 42656 42659
imp 42654 42660
all 42661
+ 957 260
= 42663 295
imp 42664 42615
imp 34445 42665
all 42666
all 42667
spec 42634 117 42637
spec 42668 17 42669
spec 42662 5 42670
spec 42650 1 42671
mp 713 42672 3459
mp 716 42673 3459
mp 719 42674 3459
mp 209 42645 42675
subst 1918 5 1 42676 10887
subst 15636 1 5 42677 15706
refl 42564
law 42679
subst 42577 5 1 42678 42680
= 1 42586
refl 718
law 42683
subst 42682 718 283 3459 42684
subst 18987 718 42564 42681 42685
subst 42573 283 42564 42686 3459
mp 42565 42570 42687
mp 42563 3459 42688
intro 42689
gen 42690
mp 42562 3459 42691
intro 42692
dne 42693
mp 37 3459 42694
intro 42695
gen 42696
mp 736 3459 42697
intro 42698
dne 42699
intro 42700
mp 744 3459 3459
intro 42702
intro 42703
mp 746 3459 42704
intro 42705
dne 42706
mp 744 42701 42707
intro 42708
mp 439 3459 3459
intro 42710
intro 42711
mp 746 3459 42712
intro 42713
dne 42714
mp 439 42709 42715
intro 42716
mp 747 42717 3459
intro 42718
mp 737 3459 3459
intro 42720
intro 42721
mp 739 3459 42722
intro 42723
dne 42724
mp 737 42719 42725
intro 42726
intro 32057
intro 42728
mp 739 3459 42729
intro 42730
dne 42731
mp 732 42727 42732
intro 42733
mp 740 42734 3459
intro 42735
intro 42736
gen 42737
gen 42738
gen 42739
gen 42740
mp 753 42560 42741
intro 42742
s 42572
+ 42744 1
= 42745 42572
imp 42746 89
all 42747
imp 42748 89
spec 186 715 3459
+ 42586 1
= 42751 42572
imp 42752 89
all 42753
imp 42754 89
= 42745 42586
imp 42756 89
all 42757
imp 42758 89
* 938 117
+ 42760 283
s 42761
+ 42762 1
* 938 17
+ 42764 132
= 42763 42765
imp 42766 89
all 42767
imp 42768 89
+ 42765 1
= 42770 5
imp 42771 89
all 42772
imp 42773 89
= 42763 5
imp 42775 89
all 42776
imp 42777 89
imp 42774 42778
imp 42769 42779
* 940 132
+ 42781 260
s 42782
+ 42783 1
= 42784 17
imp 42785 89
all 42786
imp 42787 89
= 42784 5
imp 42789 89
all 42790
imp 42791 89
imp 113 42792
imp 42788 42793
all 42794
s 715
spec 130 42796 3459
spec 42795 718 42797
spec 42780 715 42798
+ 42571 709
+ 42800 1
= 42801 42586
imp 42802 89
all 42803
imp 42804 89
= 42745 42800
imp 42806 89
all 42807
imp 42808 89
+ 42760 938
= 42763 42810
imp 42811 89
all 42812
imp 42813 89
+ 42810 1
= 42815 5
imp 42816 89
all 42817
imp 42818 89
imp 42819 42778
imp 42814 42820
+ 714 707
spec 42795 42822 42797
spec 42821 718 42823
+ 42571 707
+ 42825 1
= 42826 42800
imp 42827 89
all 42828
imp 42829 89
= 42745 42825
imp 42831 89
all 42832
imp 42833 89
+ 42760 709
= 42763 42835
imp 42836 89
all 42837
imp 42838 89
+ 42835 1
= 42840 5
imp 42841 89
all 42842
imp 42843 89
imp 42844 42778
imp 42839 42845
+ 714 254
spec 42795 42847 42797
spec 42846 42822 42848
= 42796 42847
= 42744 1
imp 42851 42778
spec 115 42796 3459
spec 42852 42847 42853
= 1 42825
addS 714 117
law 42856
refl 42847
law 42858
subst 42855 42847 42796 42857 42859
mp 42850 42854 42860
mp 42834 42849 42861
+ 42571 1
= 42863 42571
imp 42864 89
all 42865
imp 42866 89
+ 42760 1
= 42868 42760
imp 42869 89
all 42870
imp 42871 89
+ 42760 5
= 42840 42873
imp 42874 89
all 42875
imp 42876 89
imp 7724 42877
imp 42872 42878
+ 42781 1
= 42880 42781
imp 42881 89
all 42882
imp 42883 89
+ 42781 17
+ 42885 1
+ 42781 5
= 42886 42887
imp 42888 89
all 42889
imp 42890 89
imp 113 42891
imp 42884 42892
all 42893
* 1410 283
+ 42895 1
= 42896 117
imp 42897 89
all 42898
imp 42899 89
+ 42895 17
+ 42901 1
= 42902 140
imp 42903 89
all 42904
imp 42905 89
imp 113 42906
imp 42900 42907
all 42908
all 42909
spec 149 714 3459
spec 42910 714 42911
spec 42894 254 42912
spec 42879 707 42913
spec 97 714 3459
mp 42867 42914 42915
mp 713 42916 3459
mp 42830 42862 42917
mp 42809 42824 42918
+ 9125 1
= 42920 42586
imp 42921 89
all 42922
imp 42923 89
= 42801 9125
imp 42925 89
all 42926
imp 42927 89
= 42815 42764
imp 42929 89
all 42930
imp 42931 89
+ 42764 1
= 42933 5
imp 42934 89
all 42935
imp 42936 89
imp 42937 42819
imp 42932 42938
+ 42781 940
+ 42940 1
= 42941 17
imp 42942 89
all 42943
imp 42944 89
= 42941 5
imp 42946 89
all 42947
imp 42948 89
imp 113 42949
imp 42945 42950
all 42951
spec 130 42822 3459
spec 42952 717 42953
spec 42939 718 42954
* 709 173
+ 42956 1
= 42957 9125
imp 42958 89
all 42959
imp 42960 89
= 42801 42956
imp 42962 89
all 42963
imp 42964 89
* 938 254
= 42815 42966
imp 42967 89
all 42968
imp 42969 89
+ 42966 1
= 42971 5
imp 42972 89
all 42973
imp 42974 89
imp 42975 42819
imp 42970 42976
* 707 6
spec 42952 42978 42953
spec 42977 717 42979
= 42822 42978
= 42800 1
imp 42982 42819
spec 115 42822 3459
spec 42983 42978 42984
= 1 42956
mulS 707 5
law 42987
refl 42978
law 42989
subst 42986 42978 42822 42988 42990
mp 42981 42985 42991
mp 42965 42980 42992
= 956 709
imp 42994 89
all 42995
imp 42996 89
= 939 938
imp 42998 89
all 42999
imp 43000 89
= 42971 41387
imp 43002 89
all 43003
imp 43004 89
imp 1611 43005
imp 43001 43006
= 1424 940
imp 43008 89
all 43009
imp 43010 89
* 940 17
+ 43012 1
= 43013 957
imp 43014 89
all 43015
imp 43016 89
imp 113 43017
imp 43011 43018
all 43019
* 1410 17
+ 43021 1
= 43022 153
imp 43023 89
all 43024
imp 43025 89
imp 113 43026
imp 7664 43027
all 43028
all 43029
spec 162 707 3459
spec 43030 707 43031
spec 43020 6 43032
spec 43007 1 43033
spec 97 707 3459
mp 42997 43034 43035
mp 191 43036 3459
mp 42961 42993 43037
mp 42928 42955 43038
= 718 718
spec 42922 17 3459
mp 43040 43041 42684
intro 43042
mp 42924 43039 43043
mp 42805 42919 43044
mp 42759 42799 43045
= 718 715
= 42586 1
imp 43048 42774
spec 115 718 3459
spec 43049 715 43050
= 1 42572
refl 715
law 43053
subst 43052 715 283 3459 43054
subst 43048 283 715 43055 3459
mp 43047 43051 43056
mp 42755 43046 43057
mp 42749 42750 43058
intro 43059
mp 191 43060 19295
intro 43061
dne 43062
intro 43063
intro 43064
intro 43065
gen 43066
gen 43067
gen 43068
gen 43069
gen 43070
gen 43071
mp 728 42743 43072
intro 43073
imp 15636 89
spec 215 1 3459
spec 214 5 43076
mp 209 43077 33622
spec 17118 1 17119
subst 15636 1 5 3459 15706
mp 109 43079 43080
mp 113 3459 43081
intro 43082
mp 43075 43078 43083
intro 43084
gen 43085
gen 43086
mp 706 43074 43087
intro 43088
+ 5 469
= 43090 132
spec 41991 469 3459
* 5 278
+ 17 43093
= 43094 1
spec 22155 469 22156
subst 43095 470 132 42535 43096
mp 43091 43092 43097
intro 43098
mp 41993 3459 43099
intro 43100
gen 43101
mp 473 42530 43102
intro 43103
dne 43104
intro 43105
gen 43106
gen 43107
gen 43108
gen 43109
mp 703 43089 43110
intro 43111
* 40866 1
* 40240 17
s 43114
= 43113 43115
imp 43116 89
all 43117
imp 43118 89
imp 1836 43119
all 43120
imp 43121 89
all 43122
imp 209 519
imp 382 43124
all 43125
* 6 260
s 43127
* 43128 1
* 262 17
s 43130
= 43129 43131
imp 43132 89
all 43133
imp 43134 89
imp 574 43135
all 43136
imp 43137 89
all 43138
imp 43139 89
imp 43126 43140
imp 511 43141
spec 591 17 3459
spec 43142 5 43143
mp 641 43144 3459
mp 648 43145 3459
+ 40245 117
= 5 43147
imp 43148 89
all 43149
imp 43150 89
imp 43151 89
imp 42405 43152
imp 43153 89
imp 831 41513
imp 816 43155
all 43156
all 43157
imp 43158 89
imp 43154 43159
imp 43160 89
imp 43161 89
all 43162
imp 43163 89
s 42532
* 277 283
+ 43166 17
* 43165 43167
+ 283 43168
= 43169 610
imp 43170 89
all 43171
imp 43172 89
imp 43173 89
imp 609 43174
imp 43175 89
* 41868 117
s 43177
* 41867 267
+ 43179 132
* 43178 43180
+ 267 43181
= 43182 667
imp 43183 89
all 43184
imp 43185 89
imp 43186 89
imp 665 43187
imp 43188 89
imp 674 43189
imp 659 43190
all 43191
all 43192
imp 43193 89
imp 43176 43194
imp 43195 89
s 460
* 454 132
+ 43198 5
* 43197 43199
+ 132 43200
spec 43162 43201 3459
= 25 277
imp 43203 89
all 43204
imp 43205 89
imp 126 42115
spec 180 5 3459
spec 43207 454 43208
= 133 277
imp 43210 89
all 43211
imp 43212 89
= 25 132
imp 43214 89
all 43215
imp 43216 89
imp 16412 126
imp 31658 43218
spec 32719 117 32720
spec 43219 454 43220
mp 43217 43221 3459
+ 25179 1
= 43223 277
imp 43224 89
all 43225
imp 43226 89
= 133 25179
imp 43228 89
all 43229
imp 43230 89
= 11474 22138
imp 43232 89
all 43233
imp 43234 89
+ 22138 1
= 43236 5
imp 43237 89
all 43238
imp 43239 89
imp 43240 16412
imp 43235 43241
spec 18541 223 18542
spec 43242 454 43243
= 117 223
spec 19007 223 19008
= 1 25179
refl 223
law 43248
subst 43247 223 117 25424 43249
mp 43245 43246 43250
mp 43231 43244 43251
= 43236 714
imp 43253 89
all 43254
imp 43255 89
imp 16412 43256
imp 31109 43257
= 238 709
imp 43259 89
all 43260
imp 43261 89
+ 11945 1
= 43263 9125
imp 43264 89
all 43265
imp 43266 89
imp 113 43267
imp 43262 43268
all 43269
= 43263 153
imp 43271 89
all 43272
imp 43273 89
imp 113 43274
imp 641 43275
all 43276
all 43277
spec 162 51 3459
spec 43278 173 43279
spec 43270 117 43280
spec 43258 117 43281
spec 373 17 3459
mp 31105 43282 43283
mp 16408 43284 16434
mp 43227 43252 43285
mp 43213 43222 43286
mp 43206 43209 43287
mp 609 3459 43288
* 1 43199
+ 43290 132
* 43291 455
+ 43292 5
= 43201 43293
spec 43171 43291 3459
s 618
* 43296 43167
+ 283 43297
* 1 43167
+ 43299 283
* 43300 278
+ 43301 17
= 43298 43302
s 42406
* 40239 260
+ 43305 5
* 43304 43306
+ 260 43307
* 1 43306
+ 43309 260
* 43310 40240
+ 43311 5
= 43308 43312
all 43313
s 42425
* 41867 17
+ 43316 5
* 43315 43317
+ 17 43318
* 1 43317
+ 43320 17
* 43321 41868
+ 43322 5
= 43319 43323
all 43324
all 43325
spec 604 454 3459
spec 43326 132 43327
spec 43314 5 43328
spec 43303 1 43329
mp 43294 43295 43330
intro 43331
mp 43173 43289 43332
intro 43333
mp 43176 3459 43334
= 42472 43181
imp 43336 89
all 43337
imp 43338 89
* 39569 1
= 43340 5
imp 43341 89
all 43342
imp 43343 89
= 3989 39575
imp 43345 89
all 43346
imp 43347 89
imp 43348 89
imp 39573 43349
imp 43350 89
imp 43344 43351
imp 39582 43352
+ 43305 117
* 43115 43354
= 174 41119
imp 43356 89
all 43357
imp 43358 89
+ 41124 17
= 293 43360
imp 43361 89
all 43362
imp 43363 89
imp 43364 89
imp 43359 43365
imp 43366 89
* 41119 1
= 43368 5
imp 43369 89
all 43370
imp 43371 89
= 3986 43360
imp 43373 89
all 43374
imp 43375 89
imp 43376 89
imp 43359 43377
imp 43378 89
imp 43372 43379
imp 43367 43380
all 43381
* 37356 1
= 43383 5
imp 43384 89
all 43385
imp 43386 89
= 3999 37362
imp 43388 89
all 43389
imp 43390 89
imp 43391 89
imp 37360 43392
imp 43393 89
imp 43387 43394
imp 37369 43395
all 43396
all 43397
+ 896 5
= 43399 610
imp 43400 89
all 43401
imp 43402 89
imp 43403 89
imp 609 43404
imp 43405 89
imp 622 43406
imp 40589 43407
all 43408
all 43409
all 43410
spec 636 260 3459
spec 43411 283 43412
spec 43398 5 43413
spec 43382 1 43414
spec 43353 43355 43415
mp 674 43416 3459
= 42472 43178
imp 43418 89
all 43419
imp 43420 89
* 938 267
s 43422
* 43423 132
s 43424
= 43340 43425
imp 43426 89
all 43427
imp 43428 89
* 43425 5
= 43340 43430
imp 43431 89
all 43432
imp 43433 89
imp 43429 43434
= 43368 17
imp 43436 89
all 43437
imp 43438 89
= 43368 69
imp 43440 89
all 43441
imp 43442 89
imp 43439 43443
all 43444
spec 402 40866 3459
spec 43445 43115 43446
spec 43435 43354 43447
* 40654 1
= 43449 43425
imp 43450 89
all 43451
imp 43452 89
imp 9296 43453
spec 43454 5 3459
mp 659 43455 3459
mp 43421 43448 43456
mp 43339 43417 43457
intro 43458
intro 43459
gen 43460
gen 43461
mp 43193 43335 43462
intro 43463
mp 43196 43202 43464
intro 43465
mp 43164 3459 43466
intro 43467
gen 43468
mp 43123 43146 43469
intro 43470
dne 43471
intro 43472
intro 43473
intro 43474
gen 43475
gen 43476
gen 43477
gen 43478
mp 698 43112 43479
intro 43480
mp 609 3459 3459
intro 43482
intro 43483
mp 616 3459 43484
intro 43485
dne 43486
mp 609 3459 43487
mp 614 3459 3459
intro 43489
intro 43490
mp 616 3459 43491
intro 43492
dne 43493
= 32793 43147
imp 43495 89
all 43496
imp 43497 89
= 42406 17
imp 43499 89
all 43500
+ 267 117
+ 41873 132
= 43502 43503
imp 43504 89
all 43505
imp 43506 89
* 8 40240
+ 43508 117
= 32793 43509
spec 43505 8 3459
* 18 41868
+ 43512 132
= 6987 43513
* 5 40240
+ 43515 117
subst 13551 260 43516 3459 27506
* 17 41868
+ 43518 132
+ 43519 1
= 43520 43513
* 41868 5
= 1 43522
refl 42406
law 43524
subst 43523 42406 17 3459 43525
subst 1891 17 42406 43526 12967
+ 43519 43522
= 43528 1
* 1 23256
* 5 23256
+ 1394 117
+ 43531 43532
+ 5 43533
+ 20927 43534
+ 43530 43535
+ 1 43536
= 1 43513
= 43513 1
+ 43531 1394
+ 5 43540
+ 20927 43541
+ 43530 43542
+ 1 43543
+ 43544 117
* 5 24710
* 17 24710
+ 43547 3097
+ 17 43548
+ 1249 43549
+ 43546 43550
+ 5 43551
+ 43552 132
= 43553 1
+ 43543 117
+ 1 43555
+ 43551 132
+ 5 43557
= 43558 8
= 43557 1
+ 43542 117
+ 43530 43561
+ 43550 132
+ 43546 43563
+ 43546 1
= 43564 43565
= 43563 1
+ 43541 117
+ 20927 43568
+ 43549 132
+ 1249 43570
= 43571 30837
= 43570 1
+ 43540 117
+ 5 43574
+ 43548 132
+ 17 43576
= 43577 25
+ 43548 1
+ 43547 30901
= 43579 43580
* 260 267
* 117 43582
+ 43583 5
+ 43584 1
+ 43583 8
= 43585 43586
all 43587
spec 23 43531 3459
spec 43588 1394 43589
spec 43581 117 43590
refl 43575
law 43592
subst 43578 43574 43533 43591 43593
+ 43549 1
+ 17 43579
= 43595 43596
+ 117 8
= 164 43598
all 43599
spec 23 5 3459
spec 43600 43540 43601
spec 43597 117 43602
subst 43573 43575 43534 43594 43603
refl 43569
law 43605
subst 43572 43568 43534 43604 43606
+ 43550 1
+ 1249 43595
= 43608 43609
+ 17792 5
+ 43611 1
+ 17792 8
= 43612 43613
all 43614
spec 23 20927 3459
spec 43615 43541 43616
spec 43610 117 43617
subst 43567 43569 43535 43607 43618
refl 43562
law 43620
subst 43566 43561 43535 43619 43621
+ 43551 1
+ 43546 43608
= 43623 43624
* 17 43582
+ 43626 5
+ 43627 1
+ 43626 8
= 43628 43629
all 43630
spec 23 43530 3459
spec 43631 43542 43632
spec 43625 117 43633
subst 43560 43562 43536 43622 43634
refl 43556
law 43636
subst 43559 43555 43536 43635 43637
+ 43552 1
+ 5 43623
= 43639 43640
spec 23 1 3459
spec 22 43543 43642
spec 43641 117 43643
subst 43554 43556 43537 43638 43644
= 43513 19709
= 43512 1
+ 23256 283
+ 51 43648
* 13 43649
+ 24710 260
+ 51 43651
* 32638 43652
= 43653 1
+ 43530 20927
+ 1 43655
+ 43656 43541
+ 43546 1249
+ 5 43658
+ 43659 43549
= 43660 1
+ 43655 43541
+ 1 43662
+ 43658 43549
+ 5 43664
= 43665 8
+ 43658 1
+ 43546 30837
= 43667 43668
spec 43631 20927 43632
spec 43669 43541 43670
refl 43663
law 43672
subst 43666 43662 43543 43671 43673
+ 43659 1
+ 5 43667
= 43675 43676
spec 22 43655 43642
spec 43677 43541 43678
subst 43661 43663 43544 43674 43679
* 1 43649
* 5 43649
+ 43681 43682
* 5 43652
* 17 43652
+ 43684 43685
= 43686 1
+ 43656 43682
+ 43659 43685
= 43689 43675
= 43685 1
* 5 43648
+ 20650 43692
* 17 43651
+ 30106 43694
= 43695 1
+ 5 43692
+ 17 43694
= 43698 25
+ 24710 1
* 17 43700
+ 43547 70
= 43701 43702
spec 29280 23256 29281
spec 43703 283 43704
refl 43697
law 43706
subst 43699 43692 43540 43705 43707
+ 1 43694
= 43695 43709
refl 43693
law 43711
subst 43710 20650 5 36010 43712
subst 43696 43697 43541 43708 43713
spec 36022 43648 36023
subst 43691 43693 43541 43714 43715
refl 43688
law 43717
subst 43690 43682 43541 43716 43718
+ 1 43685
= 43686 43720
= 43684 1
* 1 43648
+ 52 43723
* 5 43651
+ 20650 43725
= 43726 1
+ 1 43723
+ 5 43725
= 43729 8
* 5 43700
+ 43546 59
= 43731 43732
spec 74 1 3459
spec 73 23256 43734
spec 43733 283 43735
refl 43728
law 43737
subst 43730 43723 43655 43736 43738
+ 1 43725
= 43726 43740
refl 43724
law 43742
subst 43741 52 1 20655 43743
subst 43727 43728 43656 43739 43744
* 5 238
+ 20650 59
= 43746 43747
spec 73 51 43734
spec 43748 43648 43749
subst 43722 43724 43656 43745 43750
refl 43683
law 43752
subst 43721 43681 43656 43751 43753
subst 43687 43688 43657 43719 43754
* 32638 1
+ 59 70
= 43756 43757
spec 80 1 3459
spec 79 5 43759
spec 43758 43649 43760
subst 43654 43683 43657 43755 43761
subst 43654 43657 43544 43680 43762
* 13 40240
* 32638 41868
= 43765 43756
= 41868 1
+ 43648 51
+ 43651 51
= 43769 1
+ 51 283
+ 23256 43771
+ 24710 238
+ 51 43700
= 43773 43774
+ 43582 8
+ 43582 1
+ 5 43777
= 43776 43778
all 43779
spec 34 23256 3459
spec 43780 51 43781
spec 43775 283 43782
+ 23256 2174
+ 24710 16622
= 43785 43700
spec 22135 51 22136
refl 43784
law 43788
subst 43786 2174 43771 43787 43789
+ 43651 1
+ 24710 2941
= 43791 43792
+ 43582 5
+ 43794 1
= 43795 43776
all 43796
spec 23 23256 3459
spec 43797 283 43798
spec 43793 51 43799
subst 43770 43784 43772 43790 43800
subst 43770 43772 43649 43783 43801
s 43648
= 1 43769
+ 43648 0
s 43805
+ 43651 0
s 43807
= 43808 198
add0 43648
law 43810
refl 43806
law 43812
subst 43809 43805 43648 43811 43813
addS 43648 0
law 43815
subst 43770 43806 43803 43814 43816
refl 43768
law 43818
subst 43804 43768 43803 43817 43819
= 41868 198
= 41867 1
+ 51 132
* 43823 283
* 43771 260
= 43825 1
+ 283 23256
spec 22135 23256 22136
+ 22138 23256
+ 17379 24710
+ 1 24710
= 43830 43831
refl 43829
law 43833
subst 43832 22138 283 22143 43834
* 43771 1
+ 55 1250
= 43836 43837
spec 11968 132 11969
spec 43838 283 43839
subst 43826 43829 43827 43835 43840
subst 43826 43827 43648 43828 43841
= 41867 1253
= 709 1
spec 24174 51 24175
= 1 2174
= 2174 1
s 33050
s 25879
= 43849 198
add0 132
law 43851
refl 43848
law 43853
subst 43850 33050 132 43852 43854
addS 132 0
law 43856
subst 43847 43848 707 43855 43857
refl 35792
law 43859
subst 43846 35792 707 43858 43860
subst 43844 35792 43823 43845 43861
refl 40239
law 43863
subst 43843 707 43823 43862 43864
subst 43822 43824 43648 43842 43865
refl 40240
law 43867
subst 43821 40239 43648 43866 43868
subst 43767 43803 43768 43820 43869
subst 43767 43768 43649 43802 43870
refl 43764
law 43872
subst 43766 40240 43649 43871 43873
= 43512 41873
refl 43508
law 43876
subst 43875 8 13 33388 43877
subst 43647 43764 43650 43874 43878
subst 43647 43650 43544 43763 43879
refl 43509
law 43881
subst 43646 43508 43544 43880 43882
subst 43539 43545 43537 43645 43883
subst 43538 43509 43537 43884 43882
+ 43534 43656
+ 3097 132
+ 43547 43887
+ 17 43888
+ 43889 43659
= 43890 1
+ 20927 43533
+ 43530 43892
+ 1 43893
+ 5 43894
+ 1249 43888
+ 43546 43896
+ 5 43897
+ 17 43898
= 43899 1
+ 5 43893
+ 1 43901
+ 17 43897
+ 5 43903
= 43904 8
= 43903 1
+ 5 43892
+ 43530 43907
+ 17 43896
+ 43546 43909
= 43910 43565
+ 17 30837
+ 1249 25
= 43912 43913
+ 5 118
= 43598 43915
all 43916
spec 34 5 3459
spec 43917 20927 43918
spec 43914 43533 43919
refl 43908
law 43921
subst 43911 43907 43535 43920 43922
+ 17 43565
+ 43546 25
= 43924 43925
spec 43917 43530 43918
spec 43926 43892 43927
subst 43906 43908 43536 43923 43928
refl 43902
law 43930
subst 43905 43901 43536 43929 43931
spec 43917 1 43918
spec 32 43893 43933
subst 43900 43902 43537 43932 43934
+ 43533 43656
+ 5 43936
+ 43888 43659
+ 17 43938
= 43939 25
= 43938 1
+ 20927 43532
+ 43530 43942
+ 1 43943
+ 43531 43944
+ 1249 43887
+ 43546 43946
+ 5 43947
+ 43547 43948
= 43949 1
+ 43531 43943
+ 1 43951
+ 43547 43947
+ 5 43953
= 43954 8
= 43953 1
+ 43531 43942
+ 43530 43957
+ 43547 43946
+ 43546 43959
= 43960 43565
+ 43547 30837
+ 43547 1
+ 1249 43963
= 43962 43964
+ 43583 1
+ 5 43966
= 43586 43967
all 43968
spec 34 43531 3459
spec 43969 20927 43970
spec 43965 43532 43971
refl 43958
law 43973
subst 43961 43957 43892 43972 43974
+ 43547 43565
+ 43546 43963
= 43976 43977
spec 43969 43530 43970
spec 43978 43942 43979
subst 43956 43958 43893 43975 43980
refl 43952
law 43982
subst 43955 43951 43893 43981 43983
+ 43547 8
+ 5 43963
= 43985 43986
spec 43969 1 43970
spec 43987 43943 43988
subst 43950 43952 43894 43984 43989
+ 43532 43656
+ 43531 43991
+ 43887 43659
+ 43547 43993
= 43994 43963
= 43993 1
+ 43530 30835
+ 1 43997
+ 1394 43998
+ 1249 132
+ 43546 44000
+ 5 44001
+ 3097 44002
= 44003 1
+ 1394 43997
+ 1 44005
+ 3097 44001
+ 5 44007
= 44008 8
= 44007 1
+ 1394 30835
+ 43530 44011
+ 3097 44000
+ 43546 44013
= 44014 43565
+ 3097 30837
+ 1249 30901
= 44016 44017
+ 15840 8
+ 15840 1
+ 5 44020
= 44019 44021
all 44022
spec 34 1394 3459
spec 44023 20927 44024
spec 44018 117 44025
refl 44012
law 44027
subst 44015 44011 43942 44026 44028
+ 3097 43565
+ 43546 30901
= 44030 44031
spec 44023 43530 44024
spec 44032 30835 44033
subst 44010 44012 43943 44029 44034
refl 44006
law 44036
subst 44009 44005 43943 44035 44037
+ 3097 8
+ 5 30901
= 44039 44040
spec 44023 1 44024
spec 44041 43997 44042
subst 44004 44006 43944 44038 44043
+ 117 43656
+ 1394 44045
+ 132 43659
+ 3097 44047
= 44048 30901
= 44047 1
+ 117 43655
+ 1 44051
+ 132 43658
+ 5 44053
= 44054 8
= 44053 1
+ 43530 30845
+ 43546 21465
= 44058 43565
refl 44057
law 44060
subst 44059 30845 30835 30846 44061
+ 132 43565
+ 43546 133
= 44063 44064
+ 283 8
+ 5 11474
= 44066 44067
all 44068
spec 34 117 3459
spec 44069 43530 44070
spec 44065 20927 44071
subst 44056 44057 43997 44062 44072
refl 44052
law 44074
subst 44055 44051 43997 44073 44075
spec 44069 1 44070
spec 29966 43655 44077
subst 44050 44052 43998 44076 44078
refl 44046
law 44080
subst 44049 44045 43998 44079 44081
+ 43887 1
+ 3097 133
= 44083 44084
+ 15840 5
+ 44086 1
= 44087 44019
all 44088
spec 23 1394 3459
spec 44089 117 44090
spec 44085 43656 44091
subst 43996 44046 43999 44082 44092
subst 43996 43999 43944 44044 44093
refl 43992
law 44095
subst 43995 43991 43944 44094 44096
+ 43888 1
+ 43547 44083
= 44098 44099
spec 43588 43532 43589
spec 44100 43656 44101
subst 43941 43992 43945 44097 44102
subst 43941 43945 43894 43990 44103
refl 43937
law 44105
subst 43940 43936 43894 44104 44106
+ 43889 1
+ 17 44098
= 44108 44109
spec 43600 43533 43601
spec 44110 43656 44111
subst 43891 43937 43895 44107 44112
subst 43891 43895 43537 43935 44113
+ 43534 42406
+ 43889 43522
= 44116 44108
= 43522 1
* 43649 1
* 43652 5
= 44120 1
* 43648 1
+ 55 44122
* 43651 5
+ 239 44124
= 44125 1
+ 1 44122
+ 5 44124
= 44128 8
= 44124 1
+ 23257 1250
* 24710 5
+ 44132 14963
= 44133 1
+ 43530 1250
+ 43546 14963
= 44136 43565
refl 44135
law 44138
subst 44137 1250 20927 30848 44139
= 44133 30884
= 44132 1
* 132 20927
* 283 1249
= 44144 1
* 22213 283
* 1394 1
* 5 1250
= 44147 44148
spec 85 132 20923
spec 44149 283 44150
* 1721 283
* 1695 260
= 44153 1253
spec 23265 1 23266
refl 44152
law 44156
subst 44154 1721 22213 44155 44157
= 1 44153
spec 23278 1 23279
spec 23231 283 44160
subst 44159 44152 44143 44161 44157
subst 44145 44152 44146 44158 44162
subst 44145 44146 43530 44151 44163
* 283 14963
= 44165 1250
refl 23258
law 44167
subst 44166 1250 20927 30848 44168
* 24710 1
* 283 13538
= 44170 44171
spec 23278 283 23279
spec 44172 1 44173
subst 44142 23258 44143 44169 44174
subst 44142 44143 43530 44164 44175
refl 44131
law 44177
subst 44141 23257 43530 44176 44178
subst 44134 44135 43655 44140 44179
* 43651 1
+ 44170 13538
= 44181 44182
* 43794 1
* 43582 1
+ 44185 59
= 44184 44186
all 44187
spec 80 23256 3459
spec 44188 283 44189
spec 44183 1 44190
subst 44130 44131 43655 44180 44191
refl 44127
law 44193
subst 44129 44122 43655 44192 44194
+ 1 44124
= 44125 44196
spec 56 1 3459
refl 44123
law 44199
subst 44197 55 1 44198 44200
subst 44126 44127 43656 44195 44201
* 43652 1
+ 55 44181
= 44203 44204
spec 11968 43648 11969
spec 44205 1 44206
subst 44121 44123 43656 44202 44207
= 43522 64
subst 44209 40240 43649 43871 43525
subst 44118 44119 43656 44208 44210
refl 44115
law 44212
subst 44117 42406 43656 44211 44213
+ 1 43522
= 43528 44215
= 43519 1
= 43519 19709
= 43518 1
= 43518 70
refl 43515
law 44221
subst 44220 40240 43649 43871 44222
subst 44219 43682 43541 43716 44223
refl 43516
law 44225
subst 44218 43515 43541 44224 44226
subst 44217 43568 43534 43604 44227
+ 43516 42406
refl 44229
law 44230
subst 44216 43516 43534 44228 44231
subst 43529 44115 43886 44214 44232
subst 43529 43886 43537 44114 44233
subst 43529 43537 43509 43885 44234
subst 43521 42406 17 43527 44235
subst 43514 43516 260 43517 44236
mp 43510 43511 44237
intro 44238
mp 43507 3459 44239
intro 44240
gen 44241
mp 43501 3459 44242
intro 44243
dne 44244
mp 43498 3459 44245
intro 44246
gen 44247
mp 613 43494 44248
intro 44249
dne 44250
mp 627 43488 44251
intro 44252
intro 44253
intro 44254
gen 44255
gen 44256
gen 44257
gen 44258
gen 44259
mp 637 43481 44260
intro 44261
* 799 1869
+ 117 44263
= 44264 1
+ 17 23724
+ 5 44266
+ 28872 44267
+ 29580 44268
+ 28999 44269
+ 64 44270
* 5 1869
+ 44272 117
* 44273 707
+ 44274 17
= 1 44275
= 44275 1
+ 28872 44266
+ 29580 44278
+ 28999 44279
+ 64 44280
+ 44281 5
+ 117 23254
+ 28887 44283
+ 29582 44284
+ 29006 44285
+ 2501 44286
+ 44287 17
= 44288 1
+ 44280 5
+ 64 44290
+ 44286 17
+ 2501 44292
+ 2501 1
= 44293 44294
= 44292 1
+ 44279 5
+ 28999 44297
+ 44285 17
+ 29006 44299
= 44300 29130
= 44299 1
+ 44278 5
+ 29580 44303
+ 44284 17
+ 29582 44305
+ 29582 1
= 44306 44307
= 44305 1
+ 44266 5
+ 28872 44310
+ 44283 17
+ 28887 44312
+ 28887 1
= 44313 44314
= 44312 1
+ 5 23724
+ 17 44317
+ 117 25
+ 17 118
= 44319 44320
spec 29967 5 29968
spec 44321 23724 44322
+ 23724 5
+ 17 44324
+ 23254 17
+ 117 44326
= 44327 118
= 25474 25460
spec 15 23724 3459
spec 44329 5 44330
refl 44325
law 44332
subst 44328 44324 44317 44331 44333
+ 44283 1
+ 117 25474
= 44335 44336
spec 30873 23724 30874
spec 44337 5 44338
subst 44316 44325 44318 44334 44339
subst 44316 44318 44267 44323 44340
refl 44311
law 44342
subst 44315 44310 44267 44341 44343
+ 44284 1
+ 28887 44335
= 44345 44346
+ 28904 5
+ 44348 1
+ 28904 8
= 44349 44350
all 44351
spec 23 28872 3459
spec 44352 44266 44353
spec 44347 5 44354
subst 44309 44311 44268 44344 44355
refl 44304
law 44357
subst 44308 44303 44268 44356 44358
+ 44285 1
+ 29582 44345
= 44360 44361
* 17 23256
+ 44363 5
+ 44364 1
+ 44363 8
= 44365 44366
all 44367
spec 23 29580 3459
spec 44368 44278 44369
spec 44362 5 44370
subst 44302 44304 44269 44359 44371
refl 44298
law 44373
subst 44301 44297 44269 44372 44374
+ 44286 1
+ 29006 44360
= 44376 44377
+ 24035 5
+ 44379 1
+ 24035 8
= 44380 44381
all 44382
spec 23 28999 3459
spec 44383 44279 44384
spec 44378 5 44385
subst 44296 44298 44270 44375 44386
refl 44291
law 44388
subst 44295 44290 44270 44387 44389
+ 44287 1
+ 2501 44376
= 44391 44392
+ 44324 1
+ 23724 8
= 44394 44395
all 44396
spec 23 64 3459
spec 44397 44280 44398
spec 44393 5 44399
subst 44289 44291 44271 44390 44400
= 44275 42
= 44274 1
+ 29580 17
+ 64 44404
* 44405 30103
+ 29582 117
+ 2501 44407
* 44408 43823
= 44409 1
+ 64 28999
+ 44411 44279
+ 2501 29006
+ 44413 1
+ 2501 29130
= 44414 44415
spec 44397 28999 44398
spec 44416 44279 44417
* 64 30103
* 44404 30103
+ 44419 44420
* 2501 43823
* 44407 43823
+ 44422 44423
= 44424 1
+ 44411 44420
+ 44413 44423
= 44427 44414
= 44423 1
+ 29580 28872
+ 44430 44266
+ 29582 28887
+ 44432 1
+ 29582 44314
= 44433 44434
spec 44368 28872 44369
spec 44435 44266 44436
* 29580 30103
* 17 30103
+ 44438 44439
* 29582 43823
* 117 43823
+ 44441 44442
= 44443 1
+ 44430 44439
+ 44432 44442
= 44446 44433
= 44442 1
+ 30106 23724
+ 30108 23254
= 44450 25460
refl 44449
law 44452
subst 44451 30106 17 30112 44453
spec 30118 117 30119
subst 44448 44449 44266 44454 44455
refl 44445
law 44457
subst 44447 44439 44266 44456 44458
+ 1 44442
= 44443 44460
= 44441 1
* 29580 51
* 29580 117
+ 44463 44464
* 29582 51
* 29582 132
+ 44466 44467
= 44468 1
+ 29580 44464
+ 29582 44467
= 44471 44307
= 44467 1
* 23724 117
* 1 44474
* 23254 132
* 5 44476
= 44477 59
spec 23728 117 23729
refl 44475
law 44480
subst 44478 44474 28861 44479 44481
* 29582 1
* 5 23726
= 44483 44484
spec 85 23724 20923
spec 44485 117 44486
subst 44473 44475 28872 44482 44487
refl 44470
law 44489
subst 44472 44464 28872 44488 44490
+ 1 44467
= 44468 44492
spec 53 29580 3459
refl 44465
law 44495
subst 44493 44463 29580 44494 44496
subst 44469 44470 44430 44491 44497
* 29582 238
+ 44466 44483
= 44499 44500
* 44363 8
* 44363 5
* 44363 1
+ 44503 44504
= 44502 44505
all 44506
spec 74 29580 3459
spec 44507 51 44508
spec 44501 117 44509
subst 44462 44465 44430 44498 44510
refl 44440
law 44512
subst 44461 44438 44430 44511 44513
subst 44444 44445 44431 44459 44514
* 44407 1
+ 44483 391
= 44516 44517
* 44364 1
+ 44504 59
= 44519 44520
all 44521
spec 80 29580 3459
spec 44522 17 44523
spec 44518 30103 44524
subst 44429 44440 44431 44515 44525
subst 44429 44431 44279 44437 44526
refl 44426
law 44528
subst 44428 44420 44279 44527 44529
+ 1 44423
= 44424 44531
= 44422 1
* 64 51
+ 44534 29249
* 2501 51
* 2501 132
+ 44536 44537
= 44538 1
+ 64 29249
+ 2501 44537
= 44541 44294
refl 44540
law 44543
subst 44542 29249 28999 29254 44544
+ 1 44537
= 44538 44546
spec 53 64 3459
refl 44535
law 44549
subst 44547 44534 64 44548 44550
subst 44539 44540 44411 44545 44551
* 2501 238
+ 44536 29250
= 44553 44554
* 23724 8
+ 29640 29051
= 44556 44557
all 44558
spec 74 64 3459
spec 44559 51 44560
spec 44555 117 44561
subst 44533 44535 44411 44552 44562
refl 44421
law 44564
subst 44532 44419 44411 44563 44565
subst 44425 44426 44412 44530 44566
* 44408 1
+ 29250 44516
= 44568 44569
* 44324 1
+ 29051 59
= 44571 44572
all 44573
spec 80 64 3459
spec 44574 44404 44575
spec 44570 30103 44576
subst 44410 44421 44412 44567 44577
subst 44410 44412 44281 44418 44578
* 44405 254
* 44408 707
= 44581 44568
= 707 1
spec 20487 51 20488
= 1 35792
= 35792 1
s 31193
= 43848 198
refl 44587
law 44589
subst 44588 31193 117 31195 44590
addS 117 0
law 44592
subst 44586 44587 254 44591 44593
refl 21027
law 44595
subst 44585 21027 254 44594 44596
subst 44583 21027 30103 44584 44597
refl 44580
law 44599
subst 44582 254 30103 44598 44600
* 1 707
= 44274 44602
= 44273 1
+ 64 29580
+ 44605 17
+ 2501 29582
+ 44607 1
+ 2501 44307
= 44608 44609
spec 44397 29580 44398
spec 44610 17 44611
= 44273 6987
= 44272 1
* 1 44317
* 5 25
+ 2501 59
= 44616 44617
spec 73 5 43734
spec 44618 23724 44619
= 44272 59
= 1869 1
= 1869 42
refl 594
law 44624
subst 44623 500 23724 23737 44625
subst 44622 44324 44317 44331 44626
refl 597
law 44628
subst 44621 594 44317 44627 44629
subst 44614 44615 44605 44620 44630
refl 598
law 44632
subst 44613 597 44605 44631 44633
subst 44604 44606 44405 44612 44634
refl 599
law 44636
subst 44603 598 44405 44635 44637
subst 44403 44580 44406 44601 44638
subst 44403 44406 44281 44579 44639
refl 600
law 44641
subst 44402 599 44281 44640 44642
subst 44277 44282 44271 44401 44643
subst 44276 600 44271 44644 44642
+ 28872 44317
+ 29580 44646
+ 28999 44647
+ 64 44648
+ 17 44649
+ 17 23254
+ 28887 44651
+ 29582 44652
+ 29006 44653
+ 2501 44654
+ 117 44655
= 44656 1
+ 17 44648
+ 64 44658
+ 117 44654
+ 2501 44660
= 44661 44294
= 44660 1
+ 17 44647
+ 28999 44664
+ 117 44653
+ 29006 44666
= 44667 29130
= 44666 1
+ 17 44646
+ 29580 44670
+ 117 44652
+ 29582 44672
= 44673 44307
= 44672 1
+ 28872 44318
+ 117 44651
+ 28887 44677
= 44678 44314
refl 44676
law 44680
subst 44679 44318 44267 44323 44681
+ 117 44314
+ 28887 118
= 44683 44684
spec 29967 28872 29968
spec 44685 44317 44686
subst 44675 44676 44268 44682 44687
refl 44671
law 44689
subst 44674 44670 44268 44688 44690
+ 117 44307
+ 29582 118
= 44692 44693
spec 29967 29580 29968
spec 44694 44646 44695
subst 44669 44671 44269 44691 44696
refl 44665
law 44698
subst 44668 44664 44269 44697 44699
+ 117 29130
+ 29006 118
= 44701 44702
spec 29967 28999 29968
spec 44703 44647 44704
subst 44663 44665 44270 44700 44705
refl 44659
law 44707
subst 44662 44658 44270 44706 44708
+ 117 44294
+ 2501 118
= 44710 44711
spec 29967 64 29968
spec 44712 44648 44713
subst 44657 44659 44271 44709 44714
= 44264 118
= 44263 1
+ 1 1996
+ 51 44718
* 44719 44317
+ 5 21439
+ 51 44721
* 44722 44651
= 44723 1
+ 28999 44430
+ 64 44725
+ 44317 44726
+ 29006 44432
+ 2501 44728
+ 44651 44729
= 44730 1
+ 28872 23724
+ 29580 44732
+ 28999 44733
+ 64 44734
+ 5 44735
+ 28887 23254
+ 29582 44737
+ 29006 44738
+ 2501 44739
+ 17 44740
= 44741 1
+ 5 44734
+ 64 44743
+ 17 44739
+ 2501 44745
= 44746 44294
= 44745 1
+ 5 44733
+ 28999 44749
+ 17 44738
+ 29006 44751
= 44752 29130
= 44751 1
+ 5 44732
+ 29580 44755
+ 17 44737
+ 29582 44757
= 44758 44307
+ 17 44314
+ 28887 25
= 44760 44761
spec 43917 28872 43918
spec 44762 23724 44763
refl 44756
law 44765
subst 44759 44755 44646 44764 44766
+ 17 44307
+ 29582 25
= 44768 44769
spec 43917 29580 43918
spec 44770 44732 44771
subst 44754 44756 44647 44767 44772
refl 44750
law 44774
subst 44753 44749 44647 44773 44775
+ 17 29130
+ 29006 25
= 44777 44778
spec 43917 28999 43918
spec 44779 44733 44780
subst 44748 44750 44648 44776 44781
refl 44744
law 44783
subst 44747 44743 44648 44782 44784
+ 17 44294
+ 2501 25
= 44786 44787
spec 43917 64 43918
spec 44788 44734 44789
subst 44742 44744 44649 44785 44790
+ 23724 44726
+ 5 44792
+ 23254 44729
+ 17 44794
= 44795 25
= 44794 1
+ 23724 44725
+ 64 44798
+ 23254 44728
+ 2501 44800
= 44801 44294
= 44800 1
+ 23724 44430
+ 28999 44804
+ 23254 44432
+ 29006 44806
= 44807 29130
= 44806 1
+ 23724 28872
+ 29580 44810
+ 23254 28887
+ 29582 44812
= 44813 44307
spec 44329 28872 44330
refl 44811
law 44816
subst 44814 44810 44732 44815 44817
+ 23254 44307
+ 29582 25474
= 44819 44820
+ 23256 8
+ 23256 1
+ 5 44823
= 44822 44824
all 44825
spec 34 23724 3459
spec 44826 29580 44827
spec 44821 28872 44828
subst 44809 44811 44733 44818 44829
refl 44805
law 44831
subst 44808 44804 44733 44830 44832
+ 23254 29130
+ 29006 25474
= 44834 44835
spec 44826 28999 44827
spec 44836 44430 44837
subst 44803 44805 44734 44833 44838
refl 44799
law 44840
subst 44802 44798 44734 44839 44841
+ 23254 44294
+ 2501 25474
= 44843 44844
spec 44826 64 44827
spec 44845 44725 44846
subst 44797 44799 44735 44842 44847
refl 44793
law 44849
subst 44796 44792 44735 44848 44850
+ 44651 1
+ 17 25474
= 44852 44853
spec 43600 23724 43601
spec 44854 44726 44855
subst 44731 44793 44736 44851 44856
subst 44731 44736 44649 44791 44857
* 51 44317
* 44718 44317
+ 44859 44860
* 51 44651
* 44721 44651
+ 44862 44863
= 44864 1
+ 44317 44860
+ 44651 44863
= 44867 44852
= 44863 1
+ 28999 28872
+ 44605 44870
+ 29006 28887
+ 44607 44872
= 44873 1
+ 29580 44870
+ 64 44875
+ 29582 44872
+ 2501 44877
= 44878 44294
+ 29582 29130
+ 29006 44307
= 44880 44881
+ 44363 1
+ 5 44883
= 44366 44884
all 44885
spec 34 29580 3459
spec 44886 28999 44887
spec 44882 28872 44888
refl 44876
law 44890
subst 44879 44875 44725 44889 44891
spec 44610 44870 44611
subst 44874 44876 44726 44892 44893
* 1996 44317
+ 44615 44895
* 5 44651
* 21439 44651
+ 44897 44898
= 44899 1
+ 44605 44895
+ 44607 44898
= 44902 44608
= 44898 1
* 1996 23724
+ 29292 44905
* 21439 23254
+ 29295 44907
= 44908 1
+ 28999 44905
+ 29006 44907
= 44911 29130
= 44907 1
* 117 23724
* 1 44914
* 132 23254
* 5 44916
= 44917 59
= 44916 1
* 500 117
* 1868 132
= 44921 22213
refl 44920
law 44923
subst 44922 500 23724 23737 44924
= 1 44921
spec 23744 117 23745
subst 44926 44920 44914 44927 44924
subst 44919 44920 44474 44925 44928
subst 44919 44474 28861 44479 44929
refl 44915
law 44931
subst 44918 44914 28861 44930 44932
spec 29311 23724 29312
subst 44913 44915 28872 44933 44934
refl 44910
law 44936
subst 44912 44905 28872 44935 44937
+ 1 44907
= 44908 44939
refl 44906
law 44941
subst 44940 29292 28999 29314 44942
subst 44909 44910 44870 44938 44943
* 21439 25
+ 29295 29309
= 44945 44946
spec 29359 5 29360
spec 44947 23724 44948
subst 44904 44906 44870 44944 44949
refl 44901
law 44951
subst 44903 44895 44870 44950 44952
+ 1 44898
= 44899 44954
refl 44896
law 44956
subst 44955 44615 44605 44620 44957
subst 44900 44901 44871 44953 44958
* 44721 1
+ 59 29309
= 44960 44961
spec 79 1996 43759
spec 44962 44317 44963
subst 44869 44896 44871 44959 44964
subst 44869 44871 44726 44894 44965
refl 44866
law 44967
subst 44868 44860 44726 44966 44968
+ 1 44863
= 44864 44970
= 44862 1
* 51 23724
+ 239 44973
* 51 23254
+ 11945 44975
= 44976 1
+ 5 44973
+ 17 44975
= 44979 25
spec 56 23724 3459
refl 44978
law 44982
subst 44980 44973 23724 44981 44983
+ 1 44975
= 44976 44985
refl 44974
law 44987
subst 44986 239 5 11951 44988
subst 44977 44978 44317 44984 44989
* 51 25
+ 11945 55
= 44991 44992
spec 16864 5 16865
spec 44993 23724 44994
subst 44972 44974 44317 44990 44995
refl 44861
law 44997
subst 44971 44859 44317 44996 44998
subst 44865 44866 44727 44969 44999
* 44722 1
+ 55 44960
= 45001 45002
spec 11968 44718 11969
spec 45003 44317 45004
subst 44724 44861 44727 45000 45005
subst 44724 44727 44649 44858 45006
* 44719 594
* 44722 1869
= 45009 45001
refl 45008
law 45011
subst 45010 594 44317 44627 45012
* 1 1869
= 44263 45014
= 799 1
+ 44718 51
+ 44721 51
= 45018 1
+ 51 1996
+ 1 45020
+ 5 238
= 45022 16738
spec 34 1 3459
spec 33 51 45024
spec 45023 1996 45025
+ 1996 51
+ 1 45027
+ 21439 51
+ 5 45029
= 45030 8
+ 1 21439
= 29273 45032
spec 15 1996 3459
spec 45033 51 45034
refl 45028
law 45036
subst 45031 45027 45020 45035 45037
+ 44721 1
+ 5 29273
= 45039 45040
spec 22 1996 43642
spec 45041 51 45042
subst 45019 45028 45021 45038 45043
subst 45019 45021 44719 45026 45044
s 44718
= 1 45018
+ 44718 0
s 45048
+ 44721 0
s 45050
= 45051 198
add0 44718
law 45053
refl 45049
law 45055
subst 45052 45048 44718 45054 45056
addS 44718 0
law 45058
subst 45019 45049 45046 45057 45059
refl 45017
law 45061
subst 45047 45017 45046 45060 45062
= 799 198
= 714 1
* 43823 5
= 45066 1
+ 239 1388
= 45068 1
+ 1 391
+ 5 1388
= 45071 8
refl 45070
law 45073
subst 45072 391 1996 29332 45074
+ 1 1388
= 45068 45076
refl 30396
law 45078
subst 45077 55 1 44198 45079
subst 45069 45070 44718 45075 45080
* 43823 1
+ 55 1721
= 45082 45083
spec 11968 117 11969
spec 45084 1 45085
subst 45067 30396 44718 45081 45086
= 714 64
refl 440
law 45089
subst 45088 254 30103 44598 45090
subst 45065 30395 44718 45087 45091
refl 593
law 45093
subst 45064 440 44718 45092 45094
subst 45016 45046 45017 45063 45095
subst 45016 45017 44719 45045 45096
refl 595
law 45098
subst 45015 593 44719 45097 45099
subst 44717 45008 44720 45013 45100
subst 44717 44720 44649 45007 45101
refl 596
law 45103
subst 44716 595 44649 45102 45104
subst 44265 44650 44271 44715 45105
subst 44265 44271 600 44645 45106
gen 45107
gen 45108
gen 45109
gen 45110
mp 605 44262 45111
intro 45112
imp 574 43119
all 45114
imp 45115 89
all 45116
imp 45117 89
imp 209 45118
all 45119
spec 45119 1 3459
mp 97 45121 20596
intro 45122
imp 439 43119
all 45124
imp 45125 89
all 45126
imp 45127 89
imp 530 45128
imp 45119 45129
all 45130
= 7 0
imp 45132 89
all 45133
imp 45134 89
imp 45135 583
all 45136
imp 45137 89
all 45138
imp 45139 89
imp 102 45140
ind 45119
s 31672
* 45143 1
* 455 0
s 45145
= 45144 45146
imp 45147 89
all 45148
imp 45149 89
imp 45135 45150
all 45151
spec 45138 0 3459
spec 186 1 3459
imp 102 191
imp 41758 45155
spec 32641 0 32642
spec 45156 1 45157
mp 45135 45158 3459
mp 102 45159 17437
mp 185 45154 45160
intro 45161
dne 45162
intro 45163
gen 45164
mp 45152 45153 45165
intro 45166
intro 45167
mp 45141 45142 45168
spec 34611 5 34613
mp 107 45170 34615
mp 530 45171 3459
mp 209 3459 45172
* 41868 17
s 45174
= 43129 45175
imp 45176 89
all 45177
imp 45178 89
imp 32026 45179
all 45180
imp 45181 89
all 45182
imp 45183 89
* 535 5
= 45185 43304
imp 45186 89
all 45187
imp 45188 89
imp 45189 89
all 45190
* 661 5
= 45192 43315
imp 45193 89
all 45194
imp 45195 89
imp 45196 89
all 45197
imp 45198 89
imp 1836 45199
imp 16408 45200
imp 41866 45201
imp 13302 45202
imp 31662 41912
imp 382 45204
all 45205
* 818 5
s 43340
= 45207 45208
imp 45209 89
all 45210
imp 45211 89
imp 45212 89
all 45213
imp 45214 89
imp 530 45215
imp 41993 45216
imp 45206 45217
imp 13537 45218
all 45219
= 59 295
imp 45221 89
all 45222
imp 45223 89
imp 515 45224
imp 382 45225
all 45226
* 850 5
* 37469 1
s 45229
= 45228 45230
imp 45231 89
all 45232
imp 45233 89
imp 45234 89
all 45235
imp 45236 89
imp 530 45237
imp 526 45238
imp 45227 45239
imp 2885 45240
all 45241
all 45242
spec 551 117 3459
spec 45243 17 45244
spec 45220 17 45245
spec 45203 5 45246
mp 511 45247 3459
mp 522 45248 3459
mp 32773 45249 32807
mp 871 45250 3459
* 43423 17
s 45252
= 43449 45253
imp 45254 89
all 45255
imp 45256 89
imp 32041 45257
all 45258
imp 45259 89
all 45260
imp 45261 89
= 7 938
imp 45263 89
all 45264
imp 45265 89
* 42126 1
* 42157 17
s 45268
= 45267 45269
imp 45270 89
all 45271
imp 45272 89
imp 45266 45273
all 45274
imp 45275 89
all 45276
imp 45277 89
* 132 45253
+ 45279 17
* 43423 45280
s 45281
= 43449 45282
imp 45283 89
all 45284
imp 45285 89
imp 32041 45286
all 45287
* 17 43304
+ 45289 1
spec 45276 45290 3459
* 850 1
= 45292 5
imp 45293 89
all 45294
imp 45295 89
s 43522
* 43178 45297
* 117 45297
+ 45299 5
* 41868 45300
s 45301
= 1 45282
* 43423 1
s 45304
* 132 45305
+ 45306 1
* 43423 45307
s 45308
* 43425 45305
= 45309 45310
* 42157 1
s 45312
* 5 45313
+ 45314 1
* 42157 45315
s 45316
* 42157 5
s 45318
* 45319 45313
= 45317 45320
all 45321
spec 562 41868 3459
spec 45322 117 45323
spec 45311 5 45324
refl 45302
law 45326
subst 45303 45302 45298 45325 45327
* 43425 45253
= 43449 45329
imp 45330 89
all 45331
imp 45332 89
* 42157 283
s 45334
= 45292 45335
imp 45336 89
all 45337
imp 45338 89
* 45335 5
= 45292 45340
imp 45341 89
all 45342
imp 45343 89
imp 45339 45344
= 43383 17
imp 45346 89
all 45347
imp 45348 89
= 43383 69
imp 45350 89
all 45351
imp 45352 89
imp 45349 45353
all 45354
* 198 260
s 45356
spec 402 45357 3459
spec 45355 43178 45358
spec 45345 45297 45359
= 45267 45335
imp 45361 89
all 45362
imp 45363 89
imp 9296 45364
spec 45365 1 3459
spec 214 132 43076
spec 405 1 3459
spec 404 132 45368
mp 32041 45369 3459
mp 41319 45367 45370
mp 18140 45371 3459
mp 1877 45366 45372
mp 43453 45360 45373
mp 45333 3459 45374
intro 45375
* 42157 117
s 45377
* 45335 45378
= 45267 45379
imp 45380 89
all 45381
imp 45382 89
subst 15636 1 132 3459 15706
* 938 295
s 45385
* 45386 1
= 45387 5
imp 45388 89
all 45389
imp 45390 89
* 45297 43178
= 1 45329
* 43425 1
* 1 43425
= 45394 45395
spec 66 43178 3459
spec 45396 45297 45397
refl 45298
law 45399
subst 45393 45298 45392 45398 45400
* 41188 1
= 45402 45253
imp 45403 89
all 45404
imp 45405 89
= 45387 45378
imp 45407 89
all 45408
imp 45409 89
* 45378 5
= 45387 45411
imp 45412 89
all 45413
imp 45414 89
imp 45410 45415
* 940 293
s 45417
* 45418 1
= 45419 17
imp 45420 89
all 45421
imp 45422 89
= 45419 69
imp 45424 89
all 45425
imp 45426 89
imp 45423 45427
all 45428
spec 402 41159 3459
spec 45429 45297 45430
spec 45416 43178 45431
* 41159 17
= 45433 45297
spec 45404 17 3459
mp 45434 45435 3459
intro 45436
mp 45406 45432 45437
subst 45391 45392 45298 45401 45438
subst 45383 132 1 45384 45439
mp 45333 3459 45440
intro 45441
mp 18140 45376 45442
intro 45443
dne 45444
subst 45296 45298 45302 45328 45445
intro 45446
gen 45447
mp 45288 45291 45448
intro 45449
mp 45278 3459 45450
intro 45451
gen 45452
mp 45188 3459 45453
intro 45454
dne 45455
mp 45262 3459 45456
intro 45457
gen 45458
mp 45191 45251 45459
intro 45460
dne 45461
mp 45184 3459 45462
intro 45463
gen 45464
mp 45117 45173 45465
intro 45466
dne 45467
intro 45468
intro 45469
gen 45470
mp 45131 45169 45471
mp 45120 45123 45472
intro 45473
intro 45474
gen 45475
gen 45476
mp 592 45113 45477
intro 45478
s 153
* 17 45480
+ 45481 5
* 117 45482
s 45483
= 45484 1
* 5 23458
* 1 45486
+ 11973 2501
+ 45487 45488
+ 51 45489
s 500
* 45491 45480
= 1 45492
= 45492 1
+ 51 2501
+ 51 11973
* 45495 45496
+ 51 23724
+ 51 1993
* 45498 45499
= 45500 1
+ 45487 2501
+ 45496 45502
* 5 28861
+ 45504 23724
+ 45499 45505
= 45506 1
+ 11973 45502
+ 51 45508
+ 1993 45505
+ 51 45510
= 45511 238
+ 45504 1
+ 1993 45513
+ 45504 30678
= 45514 45515
+ 23353 8
+ 5 30751
= 45517 45518
all 45519
spec 34 11973 3459
spec 45520 45487 45521
spec 45516 2501 45522
refl 45509
law 45524
subst 45512 45508 45489 45523 45525
+ 45499 1
+ 51 30678
= 45527 45528
spec 16740 11973 16741
spec 45529 45502 45530
subst 45507 45509 45490 45526 45531
* 51 45496
* 2501 45496
+ 45533 45534
* 51 45499
* 23724 45499
+ 45536 45537
= 45538 1
+ 45496 45534
+ 45499 45537
= 45541 45527
= 45537 1
+ 2501 45487
+ 23724 1
+ 1 23724
= 45545 45546
spec 15 2501 3459
spec 45547 45487 45548
* 2501 11973
+ 44536 45550
* 23724 51
* 23724 1993
+ 45552 45553
= 45554 1
+ 2501 45550
+ 23724 45553
= 45557 45545
= 45553 1
* 5 29691
* 17 29738
= 45561 1
* 64 23458
spec 29252 23458 29253
* 59 23458
* 69 1986
= 45566 28997
refl 45565
law 45568
subst 45567 59 64 29260 45569
= 1 45566
spec 84 23458 29265
subst 45571 45565 45560 45572 45569
subst 45562 45565 45563 45570 45573
subst 45562 45563 45487 45564 45574
* 5 30009
* 17 30011
= 45577 70
refl 45576
law 45579
subst 45578 30009 29691 30027 45580
spec 29053 11973 29059
subst 45559 45576 45560 45581 45582
subst 45559 45560 45487 45575 45583
refl 45556
law 45585
subst 45558 45550 45487 45584 45586
+ 1 45553
= 45554 45588
spec 53 2501 3459
refl 45551
law 45591
subst 45589 44536 2501 45590 45592
subst 45555 45556 45544 45587 45593
* 23724 238
+ 45552 29051
= 45595 45596
* 23254 8
+ 29600 23726
= 45598 45599
all 45600
spec 74 2501 3459
spec 45601 51 45602
spec 45597 11973 45603
subst 45543 45551 45544 45594 45604
subst 45543 45544 45502 45549 45605
refl 45540
law 45607
subst 45542 45534 45502 45606 45608
+ 1 45537
= 45538 45610
= 45536 1
* 51 11973
+ 12994 45613
* 51 1993
+ 12994 45615
= 45616 1
+ 51 45613
+ 51 45615
= 45619 238
spec 56 11973 3459
refl 45618
law 45622
subst 45620 45613 11973 45621 45623
+ 1 45615
= 45616 45625
refl 45614
law 45627
subst 45626 12994 51 12999 45628
subst 45617 45618 45496 45624 45629
spec 16860 11973 16866
subst 45612 45614 45496 45630 45631
refl 45535
law 45633
subst 45611 45533 45496 45632 45634
subst 45539 45540 45503 45609 45635
* 45498 1
+ 55 29051
= 45637 45638
spec 11968 2501 11969
spec 45639 45496 45640
subst 45501 45535 45503 45636 45641
subst 45501 45503 45490 45532 45642
* 45495 553
* 45498 45480
= 45645 45637
= 45480 1
+ 11973 51
+ 1 1993
= 30678 45649
spec 15 11973 3459
spec 45650 51 45651
s 11973
+ 1993 51
= 1 45654
= 45654 1
+ 11973 0
s 45657
+ 1993 0
s 45659
= 45660 198
add0 11973
law 45662
refl 45658
law 45664
subst 45661 45657 11973 45663 45665
addS 11973 0
law 45667
subst 45656 45658 45653 45666 45668
refl 45648
law 45670
subst 45655 45648 45653 45669 45671
= 45480 198
refl 553
law 45674
subst 45673 70 11973 29115 45675
subst 45647 45653 45648 45672 45676
subst 45647 45648 45496 45652 45677
refl 45644
law 45679
subst 45646 553 45496 45678 45680
* 1 45480
= 45492 45682
= 45491 1
+ 2501 51
spec 45547 51 45548
s 2501
+ 23724 51
= 1 45688
= 45688 1
+ 2501 0
s 45691
+ 23724 0
s 45693
= 45694 198
add0 2501
law 45696
refl 45692
law 45698
subst 45695 45691 2501 45697 45699
addS 2501 0
law 45701
subst 45690 45692 45687 45700 45702
refl 45685
law 45704
subst 45689 45685 45687 45703 45705
= 45491 198
refl 558
law 45708
subst 45707 69 2501 29046 45709
subst 45684 45687 45685 45706 45710
subst 45684 45685 45495 45686 45711
refl 559
law 45713
subst 45683 558 45495 45712 45714
subst 45494 45644 45497 45681 45715
subst 45494 45497 45490 45643 45716
subst 45493 559 45490 45717 45714
+ 45489 51
+ 1993 23724
+ 45504 45720
+ 45721 51
= 45722 1
+ 51 45488
+ 45487 45724
+ 45504 238
+ 51 45513
= 45726 45727
* 17 28867
+ 45729 8
+ 45729 1
+ 5 45731
= 45730 45732
all 45733
spec 34 45487 3459
spec 45734 51 45735
spec 45728 45488 45736
+ 45488 51
+ 45487 45738
+ 45720 51
+ 45504 45740
= 45741 45513
= 45740 1
+ 11973 45495
+ 1993 238
= 45745 45528
spec 45520 51 45521
spec 45746 2501 45747
+ 11973 45685
+ 1993 45688
= 45750 30678
refl 45749
law 45752
subst 45751 45685 45495 45686 45753
+ 45720 1
+ 1993 45545
= 45755 45756
+ 30736 1
= 45758 45517
all 45759
spec 23 11973 3459
spec 45760 2501 45761
spec 45757 51 45762
subst 45743 45749 45744 45754 45763
subst 45743 45744 45724 45748 45764
refl 45739
law 45766
subst 45742 45738 45724 45765 45767
+ 45721 1
+ 45504 45755
= 45769 45770
+ 45729 5
+ 45772 1
= 45773 45730
all 45774
spec 23 45487 3459
spec 45775 45488 45776
spec 45771 51 45777
subst 45723 45739 45725 45768 45778
subst 45723 45725 45490 45737 45779
s 45489
= 1 45722
+ 45489 0
s 45783
+ 45721 0
s 45785
= 45786 198
add0 45489
law 45788
refl 45784
law 45790
subst 45787 45783 45489 45789 45791
addS 45489 0
law 45793
subst 45723 45784 45781 45792 45794
refl 45719
law 45796
subst 45782 45719 45781 45795 45797
= 45484 198
= 45483 1
* 1 2501
+ 45801 5
+ 1 45802
* 17 45803
+ 28874 17
+ 5 45805
* 117 45806
= 45807 1
* 17 45802
+ 70 45809
* 117 45805
+ 153 45811
= 45812 1
+ 11973 45809
+ 1993 45811
= 45815 30678
= 45811 1
* 17 45801
+ 45818 69
* 117 28874
+ 45820 500
= 45821 1
+ 45487 69
+ 45504 500
= 45824 45513
refl 45823
law 45826
subst 45825 69 2501 29046 45827
+ 1 500
= 45821 45829
= 45820 1
* 17 2501
* 1 45832
* 5 44914
= 45834 59
= 44914 1
* 2501 17
spec 29053 17 29059
* 69 17
= 44920 1996
refl 45839
law 45841
subst 45840 69 2501 29046 45842
= 1 44920
spec 29070 17 29071
subst 45844 45839 45832 45845 45842
subst 45836 45839 45837 45843 45846
subst 45836 45837 45486 45838 45847
refl 45833
law 45849
subst 45835 45832 45486 45848 45850
* 11973 2501
spec 29108 2501 29109
* 70 2501
* 153 23724
= 45855 29580
refl 45854
law 45857
subst 45856 70 11973 29115 45858
= 1 45855
spec 29056 2501 29120
subst 45860 45854 45818 45861 45858
subst 45831 45854 45852 45859 45862
subst 45831 45852 45833 45853 45863
subst 45831 45833 45487 45851 45864
refl 45819
law 45866
subst 45830 45818 45487 45865 45867
subst 45822 45823 45502 45828 45868
+ 28874 1
* 117 45870
+ 45820 391
= 45871 45872
spec 29137 45801 29138
spec 45873 5 45874
subst 45817 45819 45502 45869 45875
refl 45814
law 45877
subst 45816 45809 45502 45876 45878
+ 1 45811
= 45812 45880
refl 45810
law 45882
subst 45881 70 11973 29115 45883
subst 45813 45814 45508 45879 45884
spec 29137 1 29138
spec 29279 45802 45886
subst 45808 45810 45508 45885 45887
subst 45808 45508 45489 45523 45888
= 45483 391
= 45482 1
+ 45802 1
+ 45805 5
= 45893 1
+ 45801 13
+ 28874 8
+ 5 45870
= 45896 45897
+ 28889 8
+ 28889 1
+ 5 45900
= 45899 45901
all 45902
spec 34 45801 3459
spec 45903 1 45904
spec 45898 5 45905
+ 45801 8
+ 28874 18
= 45908 45870
refl 45907
law 45910
subst 45909 8 13 33388 45911
+ 45805 1
+ 28874 25
= 45913 45914
+ 28889 5
+ 45916 1
= 45917 45899
all 45918
spec 23 45801 3459
spec 45919 5 45920
spec 45915 1 45921
subst 45894 45907 45895 45912 45922
subst 45894 45895 45803 45906 45923
= 45482 13
= 45481 1
* 5 45496
* 17 45499
= 45928 1
+ 5 45801
spec 22155 45801 22156
* 5 11973
+ 20650 45932
+ 30106 29083
= 45934 1
+ 5 45932
+ 17 29083
= 45937 25
= 29083 1
* 64 17
spec 29252 17 29253
* 59 17
= 29091 1996
refl 45942
law 45944
subst 45943 59 64 29260 45945
= 1 29091
spec 84 17 29265
subst 45947 45942 45932 45948 45945
subst 45939 45942 45940 45946 45949
subst 45939 45940 45801 45941 45950
refl 45936
law 45952
subst 45938 45932 45801 45951 45953
+ 1 29083
= 45934 45955
refl 45933
law 45957
subst 45956 20650 5 36010 45958
subst 45935 45936 45930 45954 45959
spec 36022 11973 36023
subst 45929 45933 45930 45960 45961
subst 45929 45930 45802 45931 45962
= 45481 70
refl 554
law 45965
subst 45964 553 45496 45678 45966
subst 45926 45927 45802 45963 45967
refl 555
law 45969
subst 45925 554 45802 45968 45970
subst 45891 45892 45803 45924 45971
refl 556
law 45973
subst 45890 555 45803 45972 45974
subst 45800 45804 45489 45889 45975
refl 557
law 45977
subst 45799 556 45489 45976 45978
subst 45485 45781 45719 45798 45979
subst 45485 45719 45490 45780 45980
subst 45485 45490 559 45718 45981
gen 45982
gen 45983
gen 45984
mp 563 45479 45985
intro 45986
* 262 5
* 41159 1
s 45989
= 45988 45990
imp 45991 89
all 45992
imp 45993 89
imp 45994 89
all 45995
imp 45996 89
= 58 283
imp 45998 89
all 45999
spec 41865 198 3459
spec 373 1 3459
mp 373 46001 46002
= 118 132
imp 46004 89
all 46005
imp 46006 89
spec 32637 117 32643
+ 198 5
= 46009 17
spec 572 5 3459
+ 6 17
= 46012 1
+ 51 13
+ 173 5
= 1 46015
= 46015 1
+ 22131 5
= 46018 1
+ 51 18
= 46020 238
refl 16738
law 46022
subst 46021 8 13 33388 46023
+ 51 25
= 36249 46025
spec 16740 5 16741
spec 46026 1 46027
subst 46019 16738 46014 46024 46028
= 46015 13
refl 7
law 46031
subst 46030 6 11964 35778 46032
subst 46017 16627 46014 46029 46033
subst 46016 7 46014 46034 46032
+ 238 5
spec 16740 1 16741
spec 16739 5 46037
= 46012 42
refl 46009
law 46040
subst 46039 198 238 36279 46041
subst 46013 46036 46014 46038 46042
subst 46013 46014 7 46035 46043
subst 46013 7 17 3459 46044
mp 46010 46011 46045
intro 46046
mp 574 46008 46047
mp 46007 46048 3459
mp 1836 46003 46049
* 37568 5
s 45402
= 46051 46052
imp 46053 89
all 46054
imp 46055 89
imp 46056 89
all 46057
imp 46058 89
* 262 1
* 261 261
* 261 46061
s 46062
= 46060 46063
imp 46064 89
all 46065
= 238 261
imp 46067 89
all 46068
imp 46069 89
spec 498 531 3459
= 238 714
imp 46072 89
all 46073
imp 46074 89
imp 382 46075
imp 31109 46076
spec 389 173 3459
spec 46077 283 46078
mp 31105 46079 43283
mp 13537 46080 3459
mp 46070 46071 46081
* 37646 5
s 45387
= 46083 46084
imp 46085 89
all 46086
imp 46087 89
imp 46088 89
all 46089
imp 46090 89
* 707 17
* 707 37567
* 46092 46093
+ 46094 5
* 37568 46095
= 46096 46052
imp 46097 89
all 46098
imp 46099 89
* 254 261
* 31698 46101
+ 46102 1
spec 46089 46103 3459
* 262 46103
* 41159 46102
s 46106
= 46105 46107
spec 46098 46102 3459
= 46096 1
* 262 46102
+ 46111 46060
* 37568 46094
+ 46113 46051
= 46114 1
+ 46111 46063
* 37567 37567
* 37567 46117
s 46118
+ 46113 46119
= 46120 1
* 660 46102
s 46122
+ 46111 46123
* 39568 46094
s 46125
+ 46113 46126
= 46127 1
+ 262 660
* 46129 46102
s 46130
+ 37568 39568
* 46132 46094
s 46133
* 1 46094
s 46135
= 46134 46136
= 1 41188
= 41188 1
+ 254 173
* 46140 260
s 46141
+ 707 254
* 46143 267
s 46144
= 46145 1
+ 261 660
s 46147
= 1 46132
+ 37568 1
+ 37567 1
s 46151
= 46150 46152
spec 11 261 3459
spec 46153 660 46154
refl 46129
law 46156
subst 46149 46129 46148 46155 46157
= 46145 198
* 46143 1
+ 717 440
= 46160 46161
* 38292 1
+ 42574 59
= 46163 46164
all 46165
spec 80 254 3459
spec 46166 173 46167
spec 46162 260 46168
refl 46142
law 46170
subst 46159 46141 46147 46169 46171
subst 46146 46148 46129 46158 46172
s 16442
= 41188 46174
+ 254 17
s 46176
= 1 46143
addS 254 17
law 46179
refl 46140
law 46181
subst 46178 46140 46177 46180 46182
= 709 198
+ 707 117
= 1 46185
refl 46176
law 46187
subst 46186 46176 132 3459 46188
refl 707
law 46190
subst 46184 132 46176 46189 46191
subst 43844 46177 46140 46183 46192
refl 41159
law 46194
subst 46175 707 46140 46193 46195
subst 46139 46142 46129 46173 46196
subst 46138 41159 46129 46197 46195
refl 46131
law 46199
subst 46137 46129 41159 46198 46200
+ 46111 46122
s 46202
+ 46113 46125
s 46204
= 46205 198
= 1 46133
* 46132 1
* 37568 1
* 39568 1
+ 46209 46210
= 46208 46211
+ 37646 5
* 46213 1
* 37646 1
+ 46215 59
= 46214 46216
all 46217
spec 80 262 3459
spec 46218 660 46219
spec 46212 46102 46220
refl 46130
law 46222
subst 46207 46130 46202 46221 46223
refl 46203
law 46225
subst 46206 46202 46130 46224 46226
addS 46111 46122
law 46228
subst 46128 46203 46131 46227 46229
subst 46128 46131 46107 46201 46230
+ 46113 198
= 46120 46232
= 1 46125
= 46125 1
* 173 31698
* 260 46101
* 46236 46237
* 267 46093
* 1 46239
= 46240 46118
* 254 46092
= 1 46242
= 46242 1
* 254 31684
* 254 17
* 707 46246
= 46247 717
refl 46245
law 46249
subst 46248 31684 260 3459 46250
+ 28874 1993
+ 2501 46252
+ 5 46253
= 1 46247
= 46247 1
+ 5 2501
* 30103 46257
* 43823 44266
= 46259 1
+ 46257 46252
+ 44266 1
+ 17 45545
= 46262 46263
spec 43600 2501 43601
spec 46264 46252 46265
* 51 46257
* 117 46257
+ 46267 46268
* 51 44266
* 132 44266
+ 46270 46271
= 46272 1
+ 46257 46268
+ 44266 46271
= 46275 46262
= 46271 1
+ 1993 28874
spec 30753 28874 30754
* 117 2501
+ 153 46280
* 132 23724
+ 151 46282
= 46283 1
+ 1993 46280
+ 23353 46282
= 46286 30751
= 46282 1
* 5 500
* 17 1868
= 46290 70
refl 46289
law 46292
subst 46291 500 23724 23737 46293
* 1993 17
spec 30530 17 30531
* 153 17
* 151 117
= 46298 1996
refl 46297
law 46300
subst 46299 153 1993 29305 46301
= 1 46298
spec 30541 17 30542
subst 46303 46297 46280 46304 46301
subst 46288 46297 46295 46302 46305
subst 46288 46295 46289 46296 46306
subst 46288 46289 28874 46294 46307
refl 46285
law 46309
subst 46287 46280 28874 46308 46310
+ 1 46282
= 46283 46312
refl 46281
law 46314
subst 46313 153 1993 29305 46315
subst 46284 46285 46278 46311 46316
* 132 25
+ 151 1721
= 46318 46319
spec 24074 5 24075
spec 46320 2501 46321
subst 46277 46281 46278 46317 46322
subst 46277 46278 46252 46279 46323
refl 46274
law 46325
subst 46276 46268 46252 46324 46326
+ 1 46271
= 46272 46328
= 46270 1
* 51 2501
+ 239 46331
+ 11945 44973
= 46333 1
+ 5 46331
+ 17 44973
= 46336 25
spec 56 2501 3459
refl 46335
law 46339
subst 46337 46331 2501 46338 46340
+ 1 44973
= 46333 46342
refl 46332
law 46344
subst 46343 239 5 11951 46345
subst 46334 46335 46257 46341 46346
spec 44993 2501 44994
subst 46330 46332 46257 46347 46348
refl 46269
law 46350
subst 46329 46267 46257 46349 46351
subst 46273 46274 46261 46327 46352
spec 45084 46257 45085
subst 46260 46269 46261 46353 46354
subst 46260 46261 46254 46266 46355
* 30103 31684
* 43823 46246
= 46358 45082
= 46246 1
* 22131 5
* 30103 17
= 46362 1
+ 239 69
+ 11945 500
= 46365 1
+ 5 69
+ 17 500
= 46368 25
refl 46367
law 46370
subst 46369 69 2501 29046 46371
= 46365 45829
refl 46364
law 46374
subst 46373 239 5 11951 46375
subst 46366 46367 46257 46372 46376
spec 30397 5 30398
subst 46363 46364 46257 46377 46378
= 46246 11973
= 254 1
= 1 21027
= 21027 1
= 44587 198
refl 35769
law 46385
subst 46384 32898 17 32907 46386
addS 17 0
law 46388
subst 46383 35769 173 46387 46389
refl 1987
law 46391
subst 46382 1987 173 46390 46392
subst 46381 1987 22131 29815 46393
refl 31684
law 46395
subst 46380 173 22131 46394 46396
subst 46360 46361 46257 46379 46397
refl 46357
law 46399
subst 46359 31684 46257 46398 46400
* 1 46246
= 46247 46402
subst 46403 254 30103 44598 46250
subst 46256 46357 46258 46401 46404
subst 46256 46258 46254 46356 46405
subst 46255 46245 46254 46406 46250
+ 5 1993
* 22131 46408
+ 17 23353
* 30103 46410
= 46411 1
+ 2501 28874
+ 46408 46413
+ 23724 28889
+ 46410 46415
= 46416 1
+ 1993 46413
+ 5 46418
+ 23353 46415
+ 17 46420
= 46421 25
= 46420 1
+ 2501 46278
+ 23353 28889
+ 23724 46425
= 46426 45545
refl 46424
law 46428
subst 46427 46278 46252 46279 46429
+ 23353 45545
+ 23724 30751
= 46431 46432
+ 23189 8
+ 23189 1
+ 5 46435
= 46434 46436
all 46437
spec 34 1993 3459
spec 46438 2501 46439
spec 46433 28874 46440
subst 46423 46424 46253 46430 46441
refl 46419
law 46443
subst 46422 46418 46253 46442 46444
+ 46410 1
+ 17 30751
= 46446 46447
spec 43600 1993 43601
spec 46448 46413 46449
subst 46417 46419 46254 46445 46450
* 51 46408
* 17 46408
+ 46452 46453
* 51 46410
* 117 46410
+ 46455 46456
= 46457 1
+ 46408 46453
+ 46410 46456
= 46460 46446
= 46456 1
+ 69 29083
+ 500 29085
= 46464 1
+ 2501 29083
+ 23724 29085
= 46467 45545
refl 46466
law 46469
subst 46468 29083 28874 29101 46470
+ 1 29085
= 46464 46472
refl 46463
law 46474
subst 46473 69 2501 29046 46475
subst 46465 46466 46413 46471 46476
* 117 25
+ 500 391
= 46478 46479
spec 29137 5 29138
spec 46480 1993 46481
subst 46462 46463 46413 46477 46482
refl 46459
law 46484
subst 46461 46453 46413 46483 46485
+ 1 46456
= 46457 46487
= 46455 1
+ 239 45615
* 51 23353
+ 11945 46491
= 46492 1
+ 5 45615
+ 17 46491
= 46495 25
spec 56 1993 3459
refl 46494
law 46498
subst 46496 45615 1993 46497 46499
+ 1 46491
= 46492 46501
refl 46490
law 46503
subst 46502 239 5 11951 46504
subst 46493 46494 46408 46500 46505
spec 44993 1993 44994
subst 46489 46490 46408 46506 46507
refl 46454
law 46509
subst 46488 46452 46408 46508 46510
subst 46458 46459 46414 46486 46511
spec 30397 46408 30398
subst 46412 46454 46414 46512 46513
subst 46412 46414 46254 46451 46514
* 22131 31698
* 30103 46092
= 46517 30395
= 46092 1
* 30103 5
* 43823 17
= 46521 1
+ 239 153
+ 11945 151
= 46524 1
+ 5 153
+ 17 151
= 46527 25
refl 46526
law 46529
subst 46528 153 1993 29305 46530
+ 1 151
= 46524 46532
refl 46523
law 46534
subst 46533 239 5 11951 46535
subst 46525 46526 46408 46531 46536
spec 45084 5 45085
subst 46522 46523 46408 46537 46538
= 46092 11973
refl 31698
law 46541
subst 46540 254 30103 44598 46542
subst 46519 46520 46408 46539 46543
refl 46516
law 46545
subst 46518 31698 46408 46544 46546
* 1 46092
= 46242 46548
refl 46236
law 46550
subst 46549 173 22131 46394 46551
subst 46244 46516 46409 46547 46552
subst 46244 46409 46254 46515 46553
subst 46244 46254 46245 46407 46554
subst 46244 46245 261 46251 46555
subst 46243 46236 261 46556 46551
* 37567 1
= 46558 46118
= 1 46239
= 46239 1
* 260 254
* 46562 261
* 267 707
* 46564 37567
* 1 37567
= 46565 46566
spec 16443 254 16444
refl 46563
law 46569
subst 46567 46562 261 46568 46570
= 1 46565
* 46564 1
* 267 717
= 46573 46574
* 296 1
* 295 59
= 46576 46577
all 46578
spec 86 260 3459
spec 46579 254 46580
spec 46575 261 46581
subst 46572 46563 46237 46582 46570
subst 46561 46563 46061 46571 46583
refl 46237
law 46585
subst 46560 46237 46061 46584 46586
refl 46062
law 46588
subst 46559 46061 46237 46587 46589
subst 46241 261 46236 46557 46590
* 46092 1
* 39568 46592
* 46242 2624
= 46593 46594
* 41118 59
* 714 8361
= 46596 46597
all 46598
* 42571 59
* 9125 70
= 46600 46601
all 46602
all 46603
spec 506 173 3459
spec 46604 260 46605
spec 46599 31698 46606
spec 46595 46101 46607
subst 46235 46238 46062 46591 46608
refl 46122
law 46610
subst 46234 46122 46062 46609 46611
refl 46116
law 46613
subst 46233 46062 46122 46612 46614
subst 46121 46124 46107 46231 46615
+ 46113 1
= 46114 46617
refl 46112
law 46619
subst 46618 46060 46063 3459 46620
subst 46115 46116 46107 46616 46621
+ 46094 1
* 37568 46623
+ 46113 46209
= 46624 46625
* 37646 8
+ 46083 46215
= 46627 46628
all 46629
spec 74 262 3459
spec 46630 46102 46631
spec 46626 1 46632
subst 46110 46112 46107 46622 46633
mp 46108 46109 46634
intro 46635
mp 46100 46104 46636
intro 46637
mp 46091 3459 46638
intro 46639
gen 46640
mp 46066 46082 46641
intro 46642
dne 46643
mp 46059 3459 46644
intro 46645
gen 46646
mp 46000 46050 46647
intro 46648
dne 46649
mp 45997 3459 46650
intro 46651
gen 46652
mp 529 3459 46653
intro 46654
dne 46655
intro 46656
intro 46657
intro 46658
intro 46659
gen 46660
gen 46661
gen 46662
gen 46663
mp 552 45987 46664
intro 46665
* 1868 69
= 46667 1
* 117 83
* 117 69
* 132 46670
= 46671 1
* 117 29251
* 151 153
= 1 46674
spec 30541 70 30542
refl 502
law 46677
subst 46675 502 46673 46676 46678
= 46671 1721
= 46670 1
= 1 29643
= 29643 1
= 29643 70
refl 29251
law 46685
subst 46684 70 11973 29115 46686
subst 46683 45932 45801 45951 46687
subst 46682 29251 45801 46688 46686
* 17 64
= 46280 1
* 1 69
= 46289 59
refl 46692
law 46694
subst 46693 69 2501 29046 46695
* 11973 5
spec 29108 5 29109
* 70 5
= 46297 11973
refl 46699
law 46701
subst 46700 70 11973 29115 46702
= 1 46297
spec 29056 5 29120
subst 46704 46699 46690 46705 46702
subst 46691 46699 46697 46703 46706
subst 46691 46697 46692 46698 46707
subst 46691 46692 45801 46696 46708
= 46670 391
refl 83
law 46711
subst 46710 59 64 29260 46712
subst 46681 46690 45801 46709 46713
subst 46681 45801 29251 46689 46714
refl 46669
law 46716
subst 46680 83 29251 46715 46717
subst 46672 46673 502 46679 46718
spec 23744 59 23745
subst 46668 46669 502 46719 46720
gen 46721
gen 46722
gen 46723
gen 46724
mp 507 46666 46725
intro 46726
* 17 23458
s 46728
= 31687 46729
imp 46730 89
all 46731
imp 46732 89
s 59
* 6 46734
= 46735 493
spec 46731 46734 3459
s 64
* 198 46738
* 1 1989
s 46740
= 46739 46741
* 6 5
s 46743
* 40415 46744
= 46745 1
+ 1989 46740
+ 1989 46747
+ 1989 46748
+ 1 46749
+ 1 46750
+ 1 46751
+ 51 46752
+ 51 46753
* 198 198
* 198 46755
s 46756
* 6 6
* 6 46758
s 46759
= 1 46760
= 46760 1
+ 46753 51
+ 491 492
+ 491 46764
+ 491 46765
+ 5 46766
+ 5 46767
+ 5 46768
+ 51 46769
+ 46770 51
= 46771 1
+ 46752 51
+ 51 46773
+ 46769 51
+ 51 46775
= 46776 238
= 46775 1
+ 51 46751
+ 1 46779
spec 45023 46751 45025
+ 46751 51
+ 1 46782
+ 46768 51
+ 5 46784
= 46785 8
= 46784 1
+ 51 46750
+ 1 46788
spec 45023 46750 45025
+ 46750 51
+ 1 46791
+ 46767 51
+ 5 46793
= 46794 8
= 46793 1
+ 51 46749
+ 1 46797
spec 45023 46749 45025
+ 46749 51
+ 1 46800
+ 46766 51
+ 5 46802
= 46803 8
= 46802 1
+ 51 46748
+ 1989 46806
+ 491 238
+ 491 1
+ 51 46809
= 46808 46810
+ 23458 8
+ 23458 1
+ 5 46813
= 46812 46814
all 46815
spec 34 1989 3459
spec 46816 51 46817
spec 46811 46748 46818
+ 46748 51
+ 1989 46820
+ 46765 51
+ 491 46822
= 46823 46809
= 46822 1
+ 51 46747
+ 1989 46826
spec 46811 46747 46818
+ 46747 51
+ 1989 46829
+ 46764 51
+ 491 46831
= 46832 46809
= 46831 1
+ 51 46740
+ 1989 46835
spec 46811 46740 46818
+ 46740 51
+ 1989 46838
+ 492 51
+ 491 46840
= 46841 46809
+ 492 1
+ 1 492
= 46843 46844
spec 15 46740 3459
spec 46845 51 46846
refl 46839
law 46848
subst 46842 46838 46835 46847 46849
+ 46764 1
+ 491 46843
= 46851 46852
+ 23458 5
+ 46854 1
= 46855 46812
all 46856
spec 23 1989 3459
spec 46857 46740 46858
spec 46853 51 46859
subst 46834 46839 46836 46850 46860
subst 46834 46836 46826 46837 46861
refl 46830
law 46863
subst 46833 46829 46826 46862 46864
+ 46765 1
+ 491 46851
= 46866 46867
spec 46857 46747 46858
spec 46868 51 46869
subst 46825 46830 46827 46865 46870
subst 46825 46827 46806 46828 46871
refl 46821
law 46873
subst 46824 46820 46806 46872 46874
+ 46766 1
+ 491 46866
= 46876 46877
spec 46857 46748 46858
spec 46878 51 46879
subst 46805 46821 46807 46875 46880
subst 46805 46807 46797 46819 46881
refl 46801
law 46883
subst 46804 46800 46797 46882 46884
+ 46767 1
+ 5 46876
= 46886 46887
spec 22 46749 43642
spec 46888 51 46889
subst 46796 46801 46798 46885 46890
subst 46796 46798 46788 46799 46891
refl 46792
law 46893
subst 46795 46791 46788 46892 46894
+ 46768 1
+ 5 46886
= 46896 46897
spec 22 46750 43642
spec 46898 51 46899
subst 46787 46792 46789 46895 46900
subst 46787 46789 46779 46790 46901
refl 46783
law 46903
subst 46786 46782 46779 46902 46904
+ 46769 1
+ 5 46896
= 46906 46907
spec 22 46751 43642
spec 46908 51 46909
subst 46778 46783 46780 46905 46910
subst 46778 46780 46753 46781 46911
refl 46774
law 46913
subst 46777 46773 46753 46912 46914
+ 46770 1
+ 51 46906
= 46916 46917
spec 16740 46752 16741
spec 46918 51 46919
subst 46772 46774 46754 46915 46920
s 46753
= 1 46771
+ 46753 0
s 46924
+ 46770 0
s 46926
= 46927 198
add0 46753
law 46929
refl 46925
law 46931
subst 46928 46924 46753 46930 46932
addS 46753 0
law 46934
subst 46772 46925 46922 46933 46935
refl 46763
law 46937
subst 46923 46763 46922 46936 46938
= 46760 198
= 46759 1
+ 1 1989
+ 1 46942
+ 51 46943
* 238 46944
+ 5 491
+ 5 46946
+ 51 46947
* 11964 46948
= 46949 1
+ 1 46748
+ 46944 46951
+ 5 46765
+ 46948 46953
= 46954 1
+ 46943 46951
+ 51 46956
+ 46947 46953
+ 51 46958
= 46959 238
= 46958 1
+ 46942 46951
+ 1 46962
+ 46946 46953
+ 5 46964
= 46965 8
= 46964 1
+ 1989 46951
+ 1 46968
+ 491 46953
+ 5 46970
= 46971 8
+ 491 8
+ 5 46809
= 46973 46974
spec 46816 1 46817
spec 46975 46748 46976
refl 46969
law 46978
subst 46972 46968 46750 46977 46979
+ 46946 1
= 46981 46974
spec 22 1989 43642
spec 46982 46951 46983
subst 46967 46969 46751 46980 46984
refl 46963
law 46986
subst 46966 46962 46751 46985 46987
+ 46947 1
+ 5 46981
= 46989 46990
spec 22 46942 43642
spec 46991 46951 46992
subst 46961 46963 46752 46988 46993
refl 46957
law 46995
subst 46960 46956 46752 46994 46996
+ 46948 1
+ 51 46989
= 46998 46999
spec 16740 46943 16741
spec 47000 46951 47001
subst 46955 46957 46753 46997 47002
* 51 46944
* 1 46944
+ 47004 47005
* 51 46948
* 5 46948
+ 47007 47008
= 47009 1
+ 46944 47005
+ 46948 47008
= 47012 46998
= 47008 1
* 1 46943
+ 52 47015
* 5 46947
+ 20650 47017
= 47018 1
+ 1 47015
+ 5 47017
= 47021 8
= 47017 1
* 1 46942
+ 1989 47024
* 5 46946
+ 491 47026
= 47027 46809
* 5 8
+ 491 59
= 47029 47030
spec 73 1 43734
spec 47031 1989 47032
refl 47025
law 47034
subst 47028 47024 46747 47033 47035
spec 47031 46942 47032
subst 47023 47025 46748 47036 47037
refl 47020
law 47039
subst 47022 47015 46748 47038 47040
+ 1 47017
= 47018 47042
refl 47016
law 47044
subst 47043 52 1 20655 47045
subst 47019 47020 46951 47041 47046
spec 43748 46943 43749
subst 47014 47016 46951 47047 47048
refl 47011
law 47050
subst 47013 47005 46951 47049 47051
+ 1 47008
= 47009 47053
= 47007 1
* 51 46943
+ 12994 47056
* 51 46947
+ 12994 47058
= 47059 1
+ 51 47056
+ 51 47058
= 47062 238
= 47058 1
* 51 46942
+ 55 47065
* 51 46946
+ 239 47067
= 47068 1
+ 1 47065
+ 5 47067
= 47071 8
= 47067 1
* 51 1989
+ 55 47074
* 51 491
+ 239 47076
= 47077 1
+ 1 47074
+ 5 47076
= 47080 8
spec 56 1989 3459
refl 47079
law 47083
subst 47081 47074 1989 47082 47084
+ 1 47076
= 47077 47086
refl 47075
law 47088
subst 47087 55 1 44198 47089
subst 47078 47079 46942 47085 47090
spec 16864 1 16865
spec 16863 1989 47092
subst 47073 47075 46942 47091 47093
refl 47070
law 47095
subst 47072 47065 46942 47094 47096
+ 1 47067
= 47068 47098
refl 47066
law 47100
subst 47099 55 1 44198 47101
subst 47069 47070 46943 47097 47102
spec 16863 46942 47092
subst 47064 47066 46943 47103 47104
refl 47061
law 47106
subst 47063 47056 46943 47105 47107
+ 1 47058
= 47059 47109
refl 47057
law 47111
subst 47110 12994 51 12999 47112
subst 47060 47061 46944 47108 47113
spec 16860 46943 16866
subst 47055 47057 46944 47114 47115
refl 47006
law 47117
subst 47054 47004 46944 47116 47118
subst 47010 47011 46952 47052 47119
spec 11968 1 11969
spec 11967 46944 47121
subst 46950 47006 46952 47120 47122
subst 46950 46952 46753 47003 47123
* 238 46755
* 11964 46758
= 47126 11965
= 46758 1
* 238 238
* 11964 11964
= 47130 1
+ 238 46942
spec 16739 46942 46037
* 1 238
+ 16858 47134
* 51 11964
* 5 11964
+ 47136 47137
= 47138 1
+ 238 47134
+ 11964 47137
= 47141 16627
= 47137 1
+ 52 1989
+ 20650 491
+ 1 491
= 47145 47146
refl 47144
law 47148
subst 47147 52 1 20655 47149
spec 43748 1 43749
subst 47143 47144 46942 47150 47151
refl 47140
law 47153
subst 47142 47134 46942 47152 47154
+ 1 47137
= 47138 47156
= 47136 1
+ 12994 239
= 47159 1
+ 51 55
+ 51 239
= 47162 238
refl 47161
law 47164
subst 47163 55 1 44198 47165
+ 1 239
= 47159 47167
refl 16859
law 47169
subst 47168 12994 51 12999 47170
subst 47160 47161 238 47166 47171
spec 16860 1 16866
subst 47158 16859 238 47172 47173
refl 47135
law 47175
subst 47157 16858 238 47174 47176
subst 47139 47140 47132 47155 47177
spec 11967 238 47121
subst 47131 47135 47132 47178 47179
subst 47131 47132 46944 47133 47180
* 238 198
* 11964 6
= 47183 11965
refl 47182
law 47185
subst 47184 198 238 36279 47186
* 1 6
= 46758 47188
refl 46755
law 47190
subst 47189 198 238 36279 47191
subst 47128 47182 47129 47187 47192
subst 47128 47129 46944 47181 47193
refl 47125
law 47195
subst 47127 46755 46944 47194 47196
* 1 46758
= 46759 47198
refl 46756
law 47200
subst 47199 198 238 36279 47201
subst 46941 47125 46945 47197 47202
subst 46941 46945 46753 47124 47203
refl 46757
law 47205
subst 46940 46756 46753 47204 47206
subst 46762 46922 46763 46939 47207
subst 46762 46763 46754 46921 47208
subst 46761 46757 46754 47209 47206
+ 51 46942
* 16736 47211
+ 51 11964
+ 51 46946
* 47213 47214
= 47215 1
+ 1 46951
+ 51 47217
+ 47211 47218
+ 5 46953
+ 51 47220
+ 47214 47221
= 47222 1
+ 46942 47218
+ 51 47224
+ 46946 47221
+ 51 47226
= 47227 238
= 47226 1
+ 1989 47218
+ 1 47230
+ 491 47221
+ 5 47232
= 47233 8
= 47232 1
+ 1989 47217
+ 51 47236
+ 491 47220
+ 51 47238
= 47239 238
= 47238 1
spec 46975 46951 46976
subst 47241 46969 46751 46980 47242
refl 47237
law 47244
subst 47240 47236 46751 47243 47245
spec 46811 47217 46818
subst 47235 47237 46779 47246 47247
refl 47231
law 47249
subst 47234 47230 46779 47248 47250
spec 46982 47218 46983
subst 47229 47231 46780 47251 47252
subst 47229 46780 46753 46781 47253
refl 47225
law 47255
subst 47228 47224 46753 47254 47256
+ 47214 1
+ 51 46981
= 47258 47259
spec 16740 46942 16741
spec 47260 47218 47261
subst 47223 47225 46754 47257 47262
* 51 47211
* 238 47211
+ 47264 47265
* 51 47214
* 11964 47214
+ 47267 47268
= 47269 1
+ 47211 47265
+ 47214 47268
= 47272 47258
= 47268 1
+ 1 46747
+ 47211 47275
+ 5 46764
+ 47214 47277
= 47278 1
+ 46942 47275
+ 51 47280
+ 46946 47277
+ 51 47282
= 47283 238
= 47282 1
+ 1989 47275
+ 1 47286
+ 491 47277
+ 5 47288
= 47289 8
spec 46975 46747 46976
refl 47287
law 47292
subst 47290 47286 46951 47291 47293
spec 46982 47275 46983
subst 47285 47287 47217 47294 47295
refl 47281
law 47297
subst 47284 47280 47217 47296 47298
spec 47260 47275 47261
subst 47279 47281 47218 47299 47300
* 1 47211
+ 47264 47302
* 5 47214
+ 47267 47304
= 47305 1
+ 47211 47302
+ 47214 47304
= 47308 47258
= 47304 1
+ 52 47024
+ 20650 47026
= 47312 1
+ 1 47024
+ 5 47026
= 47315 8
refl 47314
law 47317
subst 47316 47024 46747 47033 47318
+ 1 47026
= 47312 47320
refl 47311
law 47322
subst 47321 52 1 20655 47323
subst 47313 47314 47275 47319 47324
spec 43748 46942 43749
subst 47310 47311 47275 47325 47326
refl 47307
law 47328
subst 47309 47302 47275 47327 47329
+ 1 47304
= 47305 47331
= 47267 1
+ 12994 47065
+ 12994 47067
= 47335 1
+ 51 47065
+ 51 47067
= 47338 238
refl 47337
law 47340
subst 47339 47065 46942 47094 47341
= 47335 47098
refl 47334
law 47344
subst 47343 12994 51 12999 47345
subst 47336 47337 47211 47342 47346
spec 16860 46942 16866
subst 47333 47334 47211 47347 47348
refl 47303
law 47350
subst 47332 47264 47211 47349 47351
subst 47306 47307 47276 47330 47352
spec 11967 47211 47121
subst 47274 47303 47276 47353 47354
subst 47274 47276 47218 47301 47355
refl 47271
law 47357
subst 47273 47265 47218 47356 47358
+ 1 47268
= 47269 47360
refl 47266
law 47362
subst 47361 47264 47211 47349 47363
subst 47270 47271 47219 47359 47364
* 47213 1
+ 55 11965
= 47366 47367
spec 11968 238 11969
spec 47368 47211 47369
subst 47216 47266 47219 47365 47370
subst 47216 47219 46754 47263 47371
* 198 1
s 47373
* 16736 47374
* 47213 46744
= 47376 47366
= 46744 1
+ 46942 51
+ 46946 51
= 47380 1
+ 51 1989
+ 1 47382
spec 45023 1989 45025
+ 1989 51
+ 1 47385
+ 491 51
+ 5 47387
= 47388 8
= 46809 47146
spec 15 1989 3459
spec 47390 51 47391
refl 47386
law 47393
subst 47389 47385 47382 47392 47394
spec 46982 51 46983
subst 47381 47386 47383 47395 47396
subst 47381 47383 47211 47384 47397
s 46942
= 1 47380
+ 46942 0
s 47401
+ 46946 0
s 47403
= 47404 198
add0 46942
law 47406
refl 47402
law 47408
subst 47405 47401 46942 47407 47409
addS 46942 0
law 47411
subst 47381 47402 47399 47410 47412
refl 47379
law 47414
subst 47400 47379 47399 47413 47415
= 46744 198
= 46743 1
* 238 1
* 11964 5
= 47420 1
+ 55 1989
+ 239 491
= 47423 47146
refl 47422
law 47425
subst 47424 55 1 44198 47426
spec 11967 1 47121
subst 47421 47422 46942 47427 47428
= 46743 64
refl 47373
law 47431
subst 47430 198 238 36279 47432
subst 47418 47419 46942 47429 47433
refl 47374
law 47435
subst 47417 47373 46942 47434 47436
subst 47378 47399 47379 47416 47437
subst 47378 47379 47211 47398 47438
refl 47375
law 47440
subst 47377 47374 47211 47439 47441
* 1 46744
= 46745 47443
s 198
= 40415 1
+ 238 51
+ 11964 51
= 47448 1
+ 51 2008
+ 51 22126
= 47451 238
refl 47450
law 47453
subst 47452 2008 238 36265 47454
spec 16739 51 46037
subst 47449 47450 16736 47455 47456
s 238
= 1 47448
+ 238 0
s 47460
+ 11964 0
s 47462
= 47463 198
add0 238
law 47465
refl 47461
law 47467
subst 47464 47460 238 47466 47468
addS 238 0
law 47470
subst 47449 47461 47458 47469 47471
refl 47447
law 47473
subst 47459 47447 47458 47472 47474
= 40415 198
refl 47445
law 47477
subst 47476 198 238 36279 47478
subst 47446 47458 47447 47475 47479
subst 47446 47447 16736 47457 47480
* 47445 47374
refl 47482
law 47483
subst 47444 47445 16736 47481 47484
subst 46746 47375 47212 47442 47485
subst 46746 47212 46754 47372 47486
subst 46746 46754 46757 47210 47487
subst 46742 198 5 32006 47488
mp 46736 46737 47489
intro 47490
mp 46733 3459 47491
intro 47492
gen 47493
mp 201 31999 47494
intro 47495
dne 47496
intro 47497
gen 47498
mp 499 46727 47499
intro 47500
spec 203 1 3459
mp 197 47502 31943
intro 47503
gen 47504
mp 490 47501 47505
intro 47506
imp 468 89
all 47508
= 42386 17
imp 47510 89
all 47511
imp 47512 89
imp 47513 89
imp 282 47514
imp 47515 89
imp 47516 89
all 47517
imp 47518 89
* 198 5
spec 452 47520 3459
spec 47519 17 47521
imp 292 89
all 47523
imp 47524 89
spec 47523 1 3459
imp 42393 292
* 532 1
+ 47528 5
= 47529 260
imp 47530 89
all 47531
imp 47532 89
imp 47533 89
imp 37062 47534
imp 47535 89
imp 47536 37071
all 47537
= 461 267
imp 47539 89
all 47540
imp 47541 89
imp 47542 89
imp 459 47543
imp 47544 89
imp 47545 37081
all 47546
all 47547
spec 481 117 3459
spec 47548 17 47549
spec 47538 5 47550
spec 47527 1 47551
mp 468 47552 3459
mp 477 47526 47553
intro 47554
mp 47525 3459 47555
intro 47556
gen 47557
mp 47509 47522 47558
intro 47559
dne 47560
gen 47561
gen 47562
gen 47563
mp 488 47507 47564
intro 47565
mp 467 3459 42520
intro 47567
dne 47568
mp 459 3459 47569
mp 465 3459 3459
intro 47571
intro 47572
mp 467 3459 47573
intro 47574
dne 47575
spec 612 1 3459
= 1 42533
subst 47578 461 132 3459 42541
subst 31663 461 470 42542 47579
mp 471 47577 47580
intro 47581
mp 614 3459 47582
intro 47583
gen 47584
mp 464 47576 47585
intro 47586
dne 47587
mp 474 47570 47588
intro 47589
intro 47590
gen 47591
gen 47592
gen 47593
gen 47594
mp 482 47566 47595
intro 47596
= 441 173
imp 47598 89
all 47599
imp 47600 89
imp 47601 89
imp 439 47602
imp 47603 89
imp 47604 89
all 47605
imp 47606 89
imp 451 47607
all 47608
= 32011 0
imp 47610 89
all 47611
imp 47612 89
imp 47613 89
imp 32010 47614
imp 47615 89
imp 47616 89
all 47617
imp 47618 89
ind 451
+ 58 0
= 47621 0
imp 47622 89
all 47623
imp 47624 89
imp 47625 89
imp 373 47626
imp 47627 89
spec 47617 0 3459
mp 373 3459 46002
* 198 0
+ 47631 0
= 47632 0
spec 47623 0 3459
* 6 0
+ 47635 0
= 47636 1
mul0 198
law 47638
add0 47631
law 47640
subst 47637 47631 0 47639 47641
mp 47633 47634 47642
intro 47643
mp 47625 47630 47644
intro 47645
mp 47628 47629 47646
intro 47647
mp 47619 47620 47648
+ 717 5
= 47650 254
imp 47651 89
all 47652
imp 47653 89
imp 47654 89
imp 32026 47655
imp 47656 89
imp 47657 89
all 47658
imp 47659 89
mp 445 3459 3459
intro 47661
intro 47662
mp 447 3459 47663
intro 47664
dne 47665
+ 42574 5
= 47667 707
imp 47668 89
all 47669
imp 47670 89
imp 47671 89
imp 32041 47672
imp 47673 89
imp 47674 89
all 47675
imp 47676 89
= 6 254
imp 47678 89
s 173
+ 47680 1
= 47681 707
imp 47682 89
all 47683
imp 47684 89
+ 717 173
= 47686 254
imp 47687 89
all 47688
imp 47689 89
imp 47690 89
imp 47685 47691
imp 47692 89
spec 47675 6 3459
imp 35761 89
= 39720 5
imp 47696 89
all 47697
imp 47698 89
imp 47695 47699
imp 1611 47700
spec 215 6 3459
spec 47701 254 47702
mp 41741 47703 3459
mp 47679 47704 3459
mp 47685 3459 47705
+ 440 6
= 47707 173
spec 47688 1 3459
+ 714 173
= 47710 1
s 441
s 42564
= 47713 198
refl 47712
law 47715
subst 47714 441 17 3459 47716
addS 440 5
law 47718
subst 47711 47712 173 47717 47719
mp 47708 47709 47720
intro 47721
mp 47690 47706 47722
intro 47723
mp 47693 47694 47724
intro 47725
mp 47677 3459 47726
intro 47727
+ 717 0
= 47729 254
imp 47730 89
all 47731
imp 47732 89
imp 47733 89
imp 31109 47734
imp 47735 89
spec 47675 0 3459
spec 373 117 3459
mp 31109 3459 47738
* 254 198
+ 47740 0
= 47741 173
spec 47731 198 3459
+ 42978 0
= 47744 1
+ 440 254
= 42822 1
+ 64 1
+ 64 173
= 47748 47749
= 1 707
= 1 173
refl 6
law 47753
subst 47752 6 254 3459 47754
refl 254
law 47756
subst 47751 254 6 47755 47757
+ 58 6
refl 47759
law 47760
subst 47750 6 254 47758 47761
subst 47747 47707 173 47720 47762
mulS 254 1
law 47764
add0 47740
law 47766
subst 47745 47740 47746 47765 47767
subst 47745 47746 173 47763 47768
mp 47742 47743 47769
intro 47770
mp 47733 47739 47771
intro 47772
mp 47736 47737 47773
intro 47774
mp 47677 3459 47775
intro 47776
mp 47679 47728 47777
intro 47778
dne 47779
mp 47677 3459 47780
intro 47781
gen 47782
mp 444 47666 47783
intro 47784
dne 47785
intro 47786
mp 447 3459 42712
intro 47788
dne 47789
mp 439 47787 47790
mp 47660 3459 47791
intro 47792
gen 47793
mp 450 3459 47794
intro 47795
dne 47796
intro 47797
gen 47798
mp 47609 47649 47799
gen 47800
mp 453 47597 47801
intro 47802
= 8 254
imp 47804 89
all 47805
imp 47806 89
imp 47807 421
imp 382 47808
all 47809
imp 47810 425
imp 47811 89
imp 47812 89
imp 382 47813
imp 47814 89
imp 47815 89
all 47816
imp 47817 89
imp 433 47818
all 47819
imp 1661 421
imp 382 47821
all 47822
imp 47823 205
imp 47824 89
imp 47825 89
imp 382 47826
imp 47827 89
imp 47828 89
all 47829
imp 47830 89
ind 433
= 59 173
imp 47833 89
all 47834
imp 47835 89
imp 1661 47836
imp 382 47837
all 47838
imp 107 89
imp 47839 47840
imp 47841 89
imp 47842 89
imp 373 47843
imp 47844 89
spec 47829 198 3459
= 238 0
imp 47847 89
all 47848
imp 47849 89
spec 186 0 3459
spec 16954 1 16955
spec 16953 0 47852
mp 382 47853 3459
mp 1661 47854 3459
mp 47850 47851 47855
intro 47856
dne 47857
intro 47858
intro 47859
gen 47860
mp 47839 3459 47861
mp 107 47862 34615
intro 47863
mp 47842 47630 47864
intro 47865
mp 47845 47846 47866
intro 47867
mp 47831 47832 47868
= 8 707
imp 47870 89
all 47871
imp 47872 89
imp 47873 421
imp 382 47874
all 47875
imp 769 89
imp 47876 47877
imp 47878 89
imp 47879 89
imp 382 47880
imp 47881 89
imp 47882 89
all 47883
imp 47884 89
* 5 173
= 238 47886
imp 47887 89
all 47888
imp 47889 89
* 17 254
= 59 47891
imp 47892 89
all 47893
imp 47894 89
imp 47807 47895
imp 382 47896
all 47897
= 118 47886
imp 47899 89
all 47900
imp 47901 89
imp 47902 89
imp 47898 47903
imp 47904 89
imp 47905 89
imp 47890 47906
imp 47907 89
spec 47883 47188 3459
spec 389 1 3459
spec 388 6 47910
mp 382 47911 3459
spec 373 5 3459
mp 31963 47912 47913
mp 47890 3459 47914
imp 47752 89
= 70 117
imp 47917 89
all 47918
imp 47919 89
= 70 153
imp 47921 89
all 47922
imp 47923 89
imp 47920 47924
spec 402 1 3459
spec 401 5 47926
spec 47925 173 47927
imp 515 567
imp 382 47929
spec 47930 1 3459
mp 382 47931 3459
spec 404 17 45368
spec 214 173 43076
mp 47807 47934 3459
mp 47916 47935 3459
mp 439 47933 47936
mp 417 47932 47937
mp 421 47928 47938
mp 47895 3459 47939
intro 47940
= 64 47886
spec 47893 5 3459
= 11973 47891
subst 15636 1 173 3459 15706
* 1 254
= 440 47946
spec 66 173 3459
spec 47947 5 47948
subst 47944 173 1 47945 47949
mp 47942 47943 47950
intro 47951
mp 47895 3459 47952
intro 47953
mp 47916 47941 47954
intro 47955
dne 47956
intro 47957
intro 47958
gen 47959
mp 47898 3459 47960
= 8 47886
imp 47962 89
all 47963
imp 47964 89
spec 19319 1 19320
spec 32718 47188 47966
mp 126 47967 3459
spec 412 1 3459
spec 411 6 47969
mp 31963 47970 47913
mp 47965 47968 47971
mp 47902 47961 47972
intro 47973
mp 47905 47915 47974
intro 47975
mp 47908 47909 47976
intro 47977
intro 47978
mp 126 3459 3459
intro 47980
intro 47981
mp 426 3459 47982
intro 47983
dne 47984
mp 126 47979 47985
intro 47986
mp 424 3459 3459
intro 47988
intro 47989
mp 426 3459 47990
intro 47991
dne 47992
mp 424 47987 47993
intro 47994
mp 427 3459 3459
intro 47996
intro 47997
mp 429 3459 47998
intro 47999
dne 48000
mp 427 47995 48001
intro 48002
mp 429 3459 41707
intro 48004
dne 48005
mp 382 48003 48006
intro 48007
mp 430 48008 3459
mp 47885 3459 48009
intro 48010
gen 48011
mp 432 3459 48012
intro 48013
dne 48014
intro 48015
gen 48016
mp 47820 47869 48017
gen 48018
mp 435 47803 48019
intro 48020
= 118 30108
imp 48022 89
all 48023
imp 48024 89
imp 36391 126
imp 48025 48026
spec 32719 20650 32720
spec 48027 59 48028
= 5 20650
spec 17118 20650 17119
= 1 30106
refl 20650
law 48033
subst 48032 20650 5 36010 48034
mp 48030 48031 48035
mp 36349 48029 48036
= 36383 153
imp 48038 89
all 48039
imp 48040 89
imp 382 48041
imp 32773 48042
spec 36072 51 36082
spec 48043 1 48044
mp 12651 48045 12684
mp 382 48046 3459
mp 36401 48037 48047
intro 48048
gen 48049
gen 48050
mp 413 48021 48051
intro 48052
= 35738 22126
imp 48054 89
all 48055
imp 48056 89
= 30871 18
imp 48058 89
all 48059
imp 48060 89
imp 48061 3017
all 48062
spec 171 5 3459
spec 48063 1 48064
spec 169 51 48065
= 174 22126
imp 48067 89
all 48068
imp 48069 89
= 35738 173
imp 48071 89
all 48072
imp 48073 89
= 35751 254
imp 48075 89
all 48076
imp 48077 89
imp 1611 35755
imp 48078 48079
spec 35804 6 35805
spec 48080 2008 48081
= 22126 6
imp 35767 35755
spec 115 22126 3459
spec 48084 6 48085
subst 47752 6 11964 35778 47754
subst 35767 11964 6 48087 22157
mp 48083 48086 48088
mp 48074 48082 48089
= 7 22126
imp 48091 89
all 48092
imp 48093 89
imp 191 1611
imp 31671 48095
spec 9289 198 9290
spec 48096 2008 48097
mp 178 48098 3459
= 198 2008
spec 36261 2008 36262
subst 36266 2008 238 36265 36277
subst 36260 238 2008 48102 36279
mp 48100 48101 48103
mp 48094 48099 48104
mp 48070 48090 48105
mp 48057 48066 48106
intro 48107
gen 48108
gen 48109
mp 406 48053 48110
intro 48111
= 1721 500
imp 48113 89
all 48114
imp 48115 89
* 117 64
= 48117 69
spec 48114 64 3459
* 132 2501
= 48120 1
* 391 5
* 1388 17
= 48123 11973
refl 48122
law 48125
subst 48124 391 17 3459 48126
= 1 48123
spec 23310 5 29337
subst 48128 48122 48117 48129 48126
subst 48121 48122 69 48127 48130
mp 48118 48119 48131
intro 48132
mp 48116 3459 48133
intro 48134
gen 48135
mp 394 3459 48136
intro 48137
dne 48138
intro 48139
gen 48140
gen 48141
gen 48142
mp 403 48112 48143
intro 48144
+ 12994 1
= 48146 69
imp 48147 89
all 48148
imp 48149 89
= 238 12994
imp 48151 89
all 48152
imp 48153 89
= 48146 5
imp 48155 89
all 48156
imp 48157 89
imp 48158 382
imp 48154 48159
spec 16954 12994 16955
spec 48160 59 48161
= 51 12994
= 51 1
imp 48164 382
spec 115 51 3459
spec 48165 12994 48166
= 1 12994
refl 12994
law 48169
subst 48168 12994 51 12999 48170
mp 48163 48167 48171
mp 48154 48162 48172
= 48146 153
imp 48174 89
all 48175
imp 48176 89
imp 382 48177
imp 641 48178
= 43263 1388
imp 48180 89
all 48181
imp 48182 89
imp 113 48183
imp 511 48184
all 48185
spec 43278 5 43279
spec 48186 51 48187
spec 48179 1 48188
mp 378 48189 3459
mp 382 48190 3459
mp 48150 48173 48191
intro 48192
intro 48193
gen 48194
gen 48195
mp 390 48145 48196
intro 48197
gen 31969
mp 374 48198 48199
intro 48200
= 51 230
imp 48202 89
all 48203
imp 48204 89
imp 48205 89
imp 228 48206
imp 48207 89
= 51 269
imp 48209 89
all 48210
imp 48211 89
imp 48212 89
imp 266 48213
imp 48214 89
+ 32295 2622
s 48216
+ 48217 1
= 48218 302
imp 48219 89
all 48220
imp 48221 89
+ 307 48216
= 51 48223
imp 48224 89
all 48225
imp 48226 89
imp 48227 89
imp 48222 48228
imp 48229 89
+ 17 17536
s 48231
+ 48232 1
= 48233 321
imp 48234 89
all 48235
imp 48236 89
+ 326 48231
= 283 48238
imp 48239 89
all 48240
imp 48241 89
imp 48242 89
imp 48237 48243
imp 48244 89
imp 48245 89
imp 48230 48246
imp 48247 89
imp 292 48248
imp 48215 48249
imp 259 48250
all 48251
all 48252
all 48253
imp 48208 344
imp 48255 89
imp 48256 89
imp 48254 48257
imp 48258 89
imp 48259 89
imp 253 48260
imp 48261 89
imp 48262 89
imp 48208 48263
imp 48264 89
imp 48265 89
all 48266
imp 48267 89
imp 48268 89
all 48269
imp 48270 89
imp 48271 89
all 48272
imp 48273 89
spec 365 51 3459
s 12994
= 222 48276
imp 48277 89
all 48278
imp 48279 89
* 1 48276
+ 48281 51
= 51 48282
imp 48283 89
all 48284
imp 48285 89
imp 48286 89
imp 48280 48287
imp 48288 89
* 254 51
s 48290
= 174 48291
imp 48292 89
all 48293
imp 48294 89
* 1 48291
+ 48296 17
= 51 48297
imp 48298 89
all 48299
imp 48300 89
imp 48301 89
imp 48295 48302
imp 48303 89
s 17793
+ 48305 1
* 300 51
s 48307
= 48306 48308
imp 48309 89
all 48310
imp 48311 89
* 1 48308
+ 48313 17793
= 51 48314
imp 48315 89
all 48316
imp 48317 89
imp 48318 89
imp 48312 48319
imp 48320 89
s 17735
+ 48322 1
= 48323 321
imp 48324 89
all 48325
imp 48326 89
+ 326 17735
= 283 48328
imp 48329 89
all 48330
imp 48331 89
imp 48332 89
imp 48327 48333
imp 48334 89
imp 48335 89
imp 48321 48336
imp 48337 89
imp 292 48338
imp 48304 48339
imp 259 48340
all 48341
all 48342
all 48343
imp 48289 344
imp 48345 89
imp 48346 89
imp 48344 48347
imp 48348 89
imp 48349 89
imp 253 48350
imp 48351 89
imp 48352 89
imp 48289 48353
imp 48354 89
imp 48355 89
all 48356
imp 48357 89
imp 48358 89
all 48359
imp 48360 89
spec 48272 51 3459
= 0 246
imp 48363 89
all 48364
imp 48365 89
imp 48366 89
imp 244 48367
imp 48368 89
= 0 285
imp 48370 89
all 48371
imp 48372 89
imp 48373 89
imp 282 48374
imp 48375 89
+ 3097 1695
s 48377
+ 48378 1
= 48379 48308
imp 48380 89
all 48381
imp 48382 89
+ 48313 48377
= 51 48384
imp 48385 89
all 48386
imp 48387 89
imp 48388 89
imp 48383 48389
imp 48390 89
+ 17 1249
s 48392
+ 48393 1
= 48394 321
imp 48395 89
all 48396
imp 48397 89
+ 326 48392
= 0 48399
imp 48400 89
all 48401
imp 48402 89
imp 48403 89
imp 48398 48404
imp 48405 89
imp 48406 89
imp 48391 48407
imp 48408 89
imp 48376 48409
imp 48304 48410
imp 259 48411
all 48412
all 48413
all 48414
imp 48369 89
imp 48289 48416
imp 48417 89
imp 48418 89
imp 48415 48419
imp 48420 89
imp 48421 89
imp 48369 48422
imp 48423 89
imp 48424 89
imp 48289 48425
imp 48426 89
imp 48427 89
all 48428
imp 48429 89
spec 48359 0 3459
= 238 48276
imp 48432 89
all 48433
imp 48434 89
+ 48281 0
= 0 48436
imp 48437 89
all 48438
imp 48439 89
imp 48440 89
imp 48435 48441
imp 48442 89
= 7 48291
imp 48444 89
all 48445
imp 48446 89
+ 48296 5
= 0 48448
imp 48449 89
all 48450
imp 48451 89
imp 48452 89
imp 48447 48453
imp 48454 89
s 1389
+ 48456 1
= 48457 48308
imp 48458 89
all 48459
imp 48460 89
+ 48313 1389
= 51 48462
imp 48463 89
all 48464
imp 48465 89
imp 48466 89
imp 48461 48467
imp 48468 89
s 1395
+ 48470 1
= 48471 48308
imp 48472 89
all 48473
imp 48474 89
+ 48313 1395
= 0 48476
imp 48477 89
all 48478
imp 48479 89
imp 48480 89
imp 48475 48481
imp 48482 89
imp 48483 89
imp 48469 48484
imp 48485 89
imp 48455 48486
imp 48304 48487
imp 259 48488
all 48489
all 48490
all 48491
imp 48443 89
imp 48289 48493
imp 48494 89
imp 48495 89
imp 48492 48496
imp 48497 89
imp 48498 89
imp 48443 48499
imp 48500 89
imp 48501 89
imp 48289 48502
imp 48503 89
spec 48428 51 3459
+ 221 0
= 48506 48276
spec 48278 0 3459
= 48506 1
= 1 48276
= 48276 1
= 48276 198
refl 48276
law 48513
subst 48512 12994 51 12999 48514
subst 48511 221 11940 11990 48515
subst 48510 48276 11940 48516 48514
= 48506 20661
refl 48506
law 48519
subst 48518 221 11940 11990 48520
subst 48509 16774 11940 16778 48521
subst 48509 11940 48276 48517 48522
mp 48507 48508 48523
intro 48524
mp 48280 3459 48525
* 0 48276
+ 48527 51
= 51 48528
spec 48284 0 3459
= 1 48528
= 48528 1
= 48528 2008
= 48527 1
* 0 11940
spec 49 11940 3459
= 48527 48
refl 48527
law 48538
subst 48537 48276 11940 48516 48539
subst 48534 48535 0 48536 48540
refl 48528
law 48542
subst 48533 48527 0 48541 48543
subst 48532 28729 51 28730 48544
subst 48531 48528 51 48545 48543
mp 48529 48530 48546
intro 48547
mp 48286 48526 48548
intro 48549
mp 48289 3459 48550
= 11940 48276
spec 48433 51 3459
mp 48552 48553 48517
intro 48554
mp 48435 3459 48555
+ 48527 0
= 0 48557
spec 48438 0 3459
= 1 48557
= 48557 1
+ 0 0
add0 0
law 48563
= 48557 20661
refl 48557
law 48566
subst 48565 48527 0 48541 48567
subst 48561 48562 0 48564 48568
subst 48560 48557 0 48569 48567
mp 48558 48559 48570
intro 48571
mp 48440 48556 48572
intro 48573
mp 48443 3459 48574
= 255 117
imp 48576 89
all 48577
imp 48578 89
spec 186 17 3459
= 708 0
imp 48581 89
all 48582
imp 48583 89
imp 102 7682
imp 48584 48585
spec 37771 0 37772
spec 48586 17 48587
mp 259 48588 3459
mp 31117 48589 31121
mp 48579 48580 48590
intro 48591
dne 48592
intro 48593
intro 48594
intro 48595
gen 48596
gen 48597
gen 48598
mp 48492 3459 48599
mp 48443 48551 48574
intro 48601
mp 48495 48600 48602
intro 48603
mp 48498 48575 48604
intro 48605
mp 48501 48551 48606
intro 48607
mp 48504 48505 48608
intro 48609
mp 48430 48431 48610
intro 48611
mp 48361 48362 48612
intro 48613
mp 48274 48275 48614
intro 48615
gen 48616
gen 48617
mp 369 48201 48618
intro 48619
spec 9289 1 9290
spec 32640 5 48621
spec 42109 1 42110
mp 113 48623 3459
mp 192 48624 3459
mp 191 48622 48625
mp 209 48626 3459
mp 9271 9272 48627
intro 48628
dne 48629
intro 48630
intro 48631
gen 48632
gen 48633
mp 220 48620 48634
intro 48635
mp 197 47502 3459
spec 1628 1 3459
= 38285 1
= 1 138
refl 140
law 48641
subst 48640 140 17 3459 48642
subst 1891 17 140 48643 12967
= 38285 133
+ 51 6987
+ 117 198
+ 132 6
= 1 48648
= 48648 1
+ 117 238
+ 132 11964
= 48652 1
+ 51 118
+ 51 7653
= 48655 238
refl 48654
law 48657
subst 48656 118 6987 20489 48658
+ 132 238
+ 51 133
= 48660 48661
spec 44069 51 44070
spec 48662 1 48663
subst 48653 48654 48646 48659 48664
= 48648 133
refl 48647
law 48667
subst 48666 198 238 36279 48668
subst 48650 48651 48646 48665 48669
subst 48649 48647 48646 48670 48668
+ 43823 5
= 48672 1
+ 43823 1
= 48674 48661
spec 16740 117 16741
spec 48675 1 48676
subst 48673 48654 48646 48659 48677
= 38285 13
refl 255
law 48680
subst 48679 254 30103 44598 48681
subst 48639 36298 48646 48678 48682
subst 48639 48646 48647 48671 48683
subst 48645 198 5 32006 48684
subst 48639 140 17 48644 48685
mp 1090 48638 48686
intro 48687
mp 1630 3459 48688
intro 48689
gen 48690
mp 201 48637 48691
intro 48692
dne 48693
mp 1093 3459 48694
intro 48695
= 117 118
subst 48697 0 1 31941 32908
subst 18454 25 5 3459 48698
mp 37 3459 48699
intro 48700
dne 48701
mp 1093 3459 48702
intro 48703
mp 197 48696 48704
intro 48705
dne 48706
mp 1093 3459 48707
intro 48708
gen 48709
mp 112 3459 48710
intro 48711
dne 48712
intro 48713
intro 48714
gen 48715
gen 48716
mp 216 48636 48717
intro 48718
= 8 173
imp 48720 89
all 48721
imp 48722 89
imp 2923 48723
all 48724
imp 211 48725
all 48726
imp 102 89
imp 48728 1661
all 48729
ind 211
mp 102 3459 17437
intro 48732
dne 48733
intro 48734
gen 48735
mp 48730 48731 48736
= 25 254
imp 48738 89
all 48739
imp 48740 89
spec 180 1 3459
spec 179 17 48742
imp 47877 515
spec 48744 1 3459
imp 769 31642
spec 180 17 3459
spec 48746 1 48747
mp 126 48748 3459
subst 7682 198 5 32006 48749
mp 1093 3459 48750
intro 48751
mp 425 48745 48752
mp 417 48743 48753
subst 47873 198 5 32006 48754
mp 48741 3459 48755
intro 48756
gen 48757
mp 201 48637 48758
intro 48759
dne 48760
mp 48723 3459 48761
intro 48762
spec 102 6 3459
subst 47807 0 1 31941 48764
mp 48723 3459 48765
intro 48766
mp 197 48763 48767
intro 48768
dne 48769
intro 48770
gen 48771
intro 48772
gen 48773
mp 48727 48737 48774
mp 212 48719 48775
intro 48776
= 198 0
imp 48778 89
= 6 198
imp 48780 89
all 48781
imp 48782 89
imp 48779 48783
imp 203 48784
all 48785
imp 31920 89
= 0 198
imp 48788 89
all 48789
imp 48790 89
imp 48787 48791
ind 203
mp 31920 3459 10894
intro 48794
dne 48795
intro 48796
mp 48792 48793 48797
= 198 198
spec 48781 1 3459
refl 198
law 48801
mp 48799 48800 48802
intro 48803
intro 48804
intro 48805
gen 48806
mp 48786 48798 48807
mp 204 48777 48808
intro 48809
mp 191 48622 3459
spec 114 5 36360
subst 1918 5 1 3459 10887
mp 15636 48812 48813
mp 209 48811 48814
mp 9271 9272 48815
intro 48816
intro 48817
gen 48818
gen 48819
mp 195 48810 48820
intro 48821
nz 1
law 48823
+ 5 198
= 48825 33015
+ 1 6
= 48827 20661
= 6 0
imp 48828 48829
+ 1 173
= 48831 13
= 173 5
imp 48832 48833
all 48834
spec 46 198 3459
spec 48835 0 48836
spec 48830 5 48837
+ 17 6
= 48839 1
subst 46017 5 33015 33021 3459
+ 17 11964
= 48842 1
+ 17 238
= 48844 46025
spec 43917 51 43918
spec 48845 1 48846
subst 48843 16738 46014 46024 48847
= 48839 25
refl 48825
law 48850
subst 48849 198 238 36279 48851
subst 48840 45022 46014 48848 48852
subst 48840 46014 7 46035 48853
subst 48840 7 33015 48841 48854
mp 48826 48838 48855
mp 48778 48824 48856
mp 89 3459 48857
intro 48858
gen 48859
mp 184 3459 48860
intro 48861
dne 48862
intro 48863
gen 48864
mp 187 48822 48865
intro 48866
spec 31669 1 3459
= 33897 198
subst 1918 5 25 32880 10887
+ 51 42
= 1 1084
= 1084 1
+ 42 51
+ 1778 51
= 48875 1
+ 1 22131
spec 45023 17 45025
+ 1 1987
+ 5 21027
= 48880 8
refl 48879
law 48882
subst 48881 1987 22131 29815 48883
= 32662 43915
spec 22 17 43642
spec 48885 51 48886
subst 48876 48879 48877 48884 48887
subst 48876 48877 48871 48878 48888
s 42
= 1 48875
+ 42 0
s 48892
+ 1778 0
s 48894
= 48895 198
add0 42
law 48897
refl 48893
law 48899
subst 48896 48892 42 48898 48900
addS 42 0
law 48902
subst 48876 48893 48890 48901 48903
refl 48874
law 48905
subst 48891 48874 48890 48904 48906
= 1084 198
refl 38328
law 48909
subst 48908 25 42 32238 48910
subst 48873 48890 48874 48907 48911
subst 48873 48874 48871 48889 48912
subst 48872 38328 48871 48913 48910
+ 30103 5
= 48915 1
+ 51 140
= 48917 238
refl 46025
law 48919
subst 48918 25 42 32238 48920
= 36298 48654
spec 16740 17 16741
spec 48922 1 48923
subst 48916 46025 48871 48921 48924
= 33897 13
refl 174
law 48927
subst 48926 173 22131 46394 48928
subst 38333 36249 48871 48925 48929
subst 38333 48871 38328 48914 48930
subst 48869 25 5 48870 48931
mp 175 48868 48932
intro 48933
mp 31671 3459 48934
intro 48935
gen 48936
mp 112 3459 48937
intro 48938
dne 48939
intro 48940
gen 48941
gen 48942
mp 181 48867 48943
intro 48944
spec 135 1 3459
+ 118 5
= 48947 18
= 30871 118
= 7653 117
imp 48949 48950
= 32785 8
= 32784 5
imp 48952 48953
all 48954
spec 40 118 3459
spec 48955 17 48956
spec 48951 5 48957
+ 7653 17
= 48959 1
+ 1 1778
+ 138 5
= 1 48962
= 48962 1
+ 1694 5
= 48965 1
+ 5 6987
spec 32 117 43933
+ 17 7653
= 48969 25
refl 43915
law 48971
subst 48970 118 6987 20489 48972
+ 17 133
= 32671 48974
spec 43600 117 43601
spec 48975 1 48976
subst 48966 43915 48967 48973 48977
subst 48966 48967 48961 48968 48978
= 48962 13
refl 164
law 48981
subst 48980 140 1778 32508 48982
subst 48964 32662 48961 48979 48983
subst 48963 164 48961 48984 48982
+ 6987 5
+ 20604 17
= 48987 1
+ 1 140
+ 5 138
= 48990 8
refl 48989
law 48992
subst 48991 140 1778 32508 48993
+ 20604 1
= 48995 29965
spec 22 117 43642
spec 48996 5 48997
subst 48988 48989 48961 48994 48998
= 48959 42
refl 48947
law 49001
subst 49000 118 6987 20489 49002
subst 48960 48986 48961 48999 49003
subst 48960 48961 164 48985 49004
subst 48960 164 18 3459 49005
mp 48948 48958 49006
mp 119 48946 49007
intro 49008
mp 137 3459 49009
intro 49010
gen 49011
mp 167 3459 49012
intro 49013
dne 49014
intro 49015
gen 49016
gen 49017
gen 49018
mp 172 48945 49019
intro 49020
+ 2154 1
= 49022 151
imp 49023 89
all 49024
imp 49025 89
+ 22350 1
= 49027 2154
imp 49028 89
all 49029
imp 49030 89
+ 1993 1721
+ 2154 49032
= 49033 151
spec 49029 49032 3459
+ 23353 64
+ 22350 49036
= 49037 1996
= 1 32793
refl 623
law 49040
subst 49039 623 132 3459 49041
subst 3376 132 623 49042 9252
* 32793 5
+ 23353 49044
+ 22350 49045
* 32793 1
= 49046 49047
subst 20490 118 17 3459 20492
subst 1891 17 118 49049 12967
= 49046 1
+ 1993 23189
+ 20927 49052
+ 64 49053
* 623 118
* 32793 7653
= 1 49056
= 49056 1
* 32565 6987
+ 17 260
* 49060 20604
= 49061 1
+ 64 1993
+ 20927 23189
+ 49063 49064
+ 2501 23353
+ 1249 23199
+ 49066 49067
= 49068 1
+ 1993 49064
+ 64 49070
+ 23353 49067
+ 2501 49072
= 49073 44294
+ 23353 30837
+ 1249 30751
= 49075 49076
spec 46438 20927 46439
spec 49077 23189 49078
refl 49071
law 49080
subst 49074 49070 49053 49079 49081
+ 49066 1
+ 2501 30751
= 49083 49084
spec 44397 1993 44398
spec 49085 49064 49086
subst 49069 49071 49054 49082 49087
* 5 6987
* 283 6987
+ 49089 49090
* 17 20604
* 260 20604
+ 49092 49093
= 49094 1
+ 49063 49090
+ 49066 49093
= 49097 49083
= 49093 1
+ 1250 2154
+ 14963 22350
= 49101 1
+ 20927 2154
+ 1249 22350
= 49104 30837
refl 49103
law 49106
subst 49105 2154 23189 23222 49107
+ 1 22350
= 49101 49109
refl 49100
law 49111
subst 49110 1250 20927 30848 49112
subst 49102 49103 49064 49108 49113
spec 23651 1 23652
spec 24222 117 49115
subst 49099 49100 49064 49114 49116
refl 49096
law 49118
subst 49098 49090 49064 49117 49119
+ 1 49093
= 49094 49121
= 49092 1
+ 59 1993
+ 69 23353
= 49125 30752
refl 49124
law 49127
subst 49126 59 64 29260 49128
spec 29280 1 29281
spec 72 117 49130
subst 49123 49124 49063 49129 49131
refl 49091
law 49133
subst 49122 49089 49063 49132 49134
subst 49095 49096 49065 49120 49135
* 49060 1
+ 70 13538
= 49137 49138
* 140 1
+ 391 59
= 49140 49141
all 49142
spec 80 5 3459
spec 49143 283 49144
spec 49139 6987 49145
subst 49062 49091 49065 49136 49146
subst 49062 49065 49054 49088 49147
* 32565 118
* 49060 7653
= 49150 49137
refl 49149
law 49152
subst 49151 118 6987 20489 49153
* 1 7653
= 49056 49155
spec 22135 5 22136
refl 49055
law 49158
subst 49156 623 32565 49157 49159
subst 49058 49149 49059 49154 49160
subst 49058 49059 49054 49148 49161
subst 49057 49055 49054 49162 49159
+ 20927 1993
+ 64 49164
+ 23189 49165
+ 1249 23353
+ 2501 49167
+ 23199 49168
= 49169 1
+ 23189 49164
+ 64 49171
+ 23199 49167
+ 2501 49173
= 49174 44294
= 49173 1
+ 23189 1993
+ 20927 49177
+ 23199 23353
+ 1249 49179
= 49180 30837
spec 23340 1993 23341
refl 49178
law 49183
subst 49181 49177 49052 49182 49184
+ 23199 30837
+ 1249 23338
= 49186 49187
+ 24156 8
+ 24156 1
+ 5 49190
= 49189 49191
all 49192
spec 34 23189 3459
spec 49193 20927 49194
spec 49188 1993 49195
subst 49176 49178 49053 49185 49196
refl 49172
law 49198
subst 49175 49171 49053 49197 49199
+ 23199 44294
+ 2501 23338
= 49201 49202
spec 49193 64 49194
spec 49203 49164 49204
subst 49170 49172 49054 49200 49205
* 623 1
+ 1993 49207
+ 23189 49208
+ 23199 49045
= 49210 23338
= 49045 1
+ 64 20927
+ 1993 49213
+ 2501 1249
+ 23353 49215
= 49216 1
+ 1993 20927
+ 64 49218
+ 23353 1249
+ 2501 49220
= 49221 44294
spec 30753 20927 30754
refl 49219
law 49224
subst 49222 49218 49164 49223 49225
+ 23353 44294
= 49227 49084
spec 46438 64 46439
spec 49228 20927 49229
subst 49217 49219 49165 49226 49230
= 49045 30751
= 49044 1
* 32565 1
* 49060 5
= 49235 1
+ 59 1250
+ 69 14963
= 49238 1
+ 64 1250
+ 2501 14963
= 49241 44294
refl 49240
law 49243
subst 49242 1250 20927 30848 49244
= 49238 30884
refl 49237
law 49247
subst 49246 59 64 29260 49248
subst 49239 49240 49213 49245 49249
spec 49139 1 49145
subst 49236 49237 49213 49250 49251
= 49044 64
refl 49207
law 49254
subst 49253 623 32565 49157 49255
subst 49233 49234 49213 49252 49256
refl 49208
law 49258
subst 49232 49207 49213 49257 49259
subst 49212 49214 49165 49231 49260
refl 49209
law 49262
subst 49211 49208 49165 49261 49263
+ 1 49045
= 49046 49265
+ 2154 49208
refl 49267
law 49268
subst 49266 2154 23189 23222 49269
subst 49051 49209 49166 49264 49270
subst 49051 49166 49054 49206 49271
subst 49051 49054 49055 49163 49272
subst 49048 118 17 49050 49273
subst 49038 623 132 49043 49274
mp 49034 49035 49275
intro 49276
mp 49031 3459 49277
intro 49278
gen 49279
mp 121 3459 49280
intro 49281
dne 49282
mp 49026 3459 49283
intro 49284
gen 49285
mp 136 3459 49286
intro 49287
dne 49288
intro 49289
intro 49290
gen 49291
gen 49292
gen 49293
gen 49294
mp 163 49021 49295
intro 49296
+ 19927 1
= 49298 138
imp 49299 89
all 49300
imp 49301 89
+ 4023 1
= 49303 19927
imp 49304 89
all 49305
imp 49306 89
+ 19927 8
= 49308 138
spec 49305 8 3459
+ 4023 18
= 49311 6987
= 49311 32794
= 49311 1
+ 5 2621
+ 1 49315
+ 623 118
+ 32793 7653
= 1 49318
= 49318 1
+ 32565 6987
+ 49060 20604
= 49322 1
+ 1 2621
+ 5 49324
spec 32 2621 43933
+ 283 6987
+ 5 49327
+ 260 20604
+ 17 49329
= 49330 25
= 49329 1
+ 1 19927
+ 5 4023
= 49334 8
spec 22135 117 22136
refl 49333
law 49337
subst 49335 19927 2621 49336 49338
spec 23849 1 23850
spec 24346 117 49340
subst 49332 49333 49324 49339 49341
refl 49328
law 49343
subst 49331 49327 49324 49342 49344
+ 49060 1
+ 17 2941
= 49346 49347
spec 43600 283 43601
spec 49348 6987 49349
subst 49323 49328 49325 49345 49350
subst 49323 49325 49316 49326 49351
+ 32565 118
+ 49060 7653
= 49354 49346
refl 49353
law 49356
subst 49355 118 6987 20489 49357
+ 1 7653
= 49318 49359
refl 49317
law 49361
subst 49360 623 32565 49157 49362
subst 49320 49353 49321 49358 49363
subst 49320 49321 49316 49352 49364
subst 49319 49317 49316 49365 49362
+ 2621 13
+ 20830 32638
= 49368 1
+ 1 32565
+ 117 49370
+ 5 49060
+ 132 49372
= 49373 1
+ 117 32565
+ 1 49375
+ 132 49060
+ 5 49377
= 49378 8
+ 132 25
= 49380 48974
spec 44069 5 44070
spec 49381 283 49382
refl 49376
law 49384
subst 49379 49375 49315 49383 49385
spec 29966 32565 44077
subst 49374 49376 49316 49386 49387
+ 283 13
+ 117 49389
+ 260 32638
+ 132 49391
= 49392 133
= 49391 1
+ 1 623
+ 5 32793
= 49396 8
refl 49395
law 49398
subst 49397 623 32565 49157 49399
spec 24346 5 49340
subst 49394 49395 49370 49400 49401
refl 49390
law 49403
subst 49393 49389 49370 49402 49404
+ 20830 1
+ 132 2941
= 49406 49407
= 33431 44066
all 49409
spec 23 117 3459
spec 49410 283 49411
spec 49408 13 49412
subst 49369 49390 49371 49405 49413
subst 49369 49371 49316 49388 49414
+ 2621 8
+ 20830 18
= 49417 49406
refl 49416
law 49419
subst 49418 8 13 33388 49420
+ 1 18
= 49311 49422
refl 49308
law 49424
subst 49423 19927 2621 49336 49425
subst 49314 49416 49367 49421 49426
subst 49314 49367 49316 49415 49427
subst 49314 49316 49317 49366 49428
subst 49313 118 17 49050 49429
subst 49312 623 132 49043 49430
mp 49309 49310 49431
intro 49432
mp 49307 3459 49433
intro 49434
gen 49435
mp 121 3459 49436
intro 49437
dne 49438
mp 49302 3459 49439
intro 49440
gen 49441
mp 136 3459 49442
intro 49443
dne 49444
intro 49445
intro 49446
gen 49447
gen 49448
gen 49449
gen 49450
mp 150 49297 49451
intro 49452
= 29964 17
spec 16947 8 3459
+ 283 18
= 49456 1
= 49456 13
= 1 32784
subst 49459 7653 117 3459 41381
subst 2880 117 7653 49460 10875
+ 1 20604
+ 32784 5
= 1 49463
= 49463 1
+ 19764 5
= 49466 1
+ 5 19709
spec 32 132 43933
+ 17 623
= 49470 25
spec 24174 1 24175
refl 29965
law 49473
subst 49471 133 19709 49472 49474
+ 17 11474
= 32683 49476
spec 43600 132 43601
spec 49477 1 49478
subst 49467 29965 49468 49475 49479
subst 49467 49468 49462 49469 49480
= 49463 13
spec 24174 5 24175
refl 30871
law 49484
subst 49482 7653 20604 49483 49485
subst 49465 48995 49462 49481 49486
subst 49464 30871 49462 49487 49485
+ 132 13
+ 283 32638
= 49490 1
+ 5 32784
= 49492 8
refl 49359
law 49494
subst 49493 7653 20604 49483 49495
spec 24347 1 24348
spec 44068 5 49497
subst 49491 49359 49462 49496 49498
= 49456 11474
refl 29964
law 49501
subst 49500 8 13 33388 49502
subst 49457 49489 49462 49499 49503
subst 49457 49462 30871 49488 49504
subst 49458 7653 117 49461 49505
subst 49457 118 17 49050 49506
mp 49454 49455 49507
intro 49508
mp 16949 3459 49509
intro 49510
gen 49511
mp 121 3459 49512
intro 49513
dne 49514
mp 3017 3459 49515
intro 49516
gen 49517
mp 121 3459 49518
intro 49519
dne 49520
intro 49521
intro 49522
gen 49523
gen 49524
gen 49525
mp 131 49453 49526
intro 49527
= 33015 1
spec 111 0 3459
= 32898 1
subst 49531 5 1 3459 33018
mp 49529 49530 49532
intro 49533
intro 49534
gen 49535
gen 49536
mp 116 49528 49537
intro 49538
= 2008 198
spec 105 51 3459
= 1 6
subst 49542 198 238 36279 48802
subst 36267 238 198 49543 36265
mp 49540 49541 49544
intro 49545
gen 49546
mp 108 49539 49547
intro 49548
spec 100 1 3459
mp 3 49550 20501
intro 49551
gen 49552
mp 103 49549 49553
intro 49554
= 20661 1
spec 95 0 3459
mp 49556 49557 20663
intro 49558
gen 49559
mp 98 49555 49560
intro 49561
= 20644 0
spec 90 0 3459
mp 49563 49564 20666
intro 49565
gen 49566
mp 93 49562 49567
intro 49568
* 69 198
* 5 198
* 17 49571
= 49570 49572
imp 84 49573
all 49574
* 59 0
* 5 20644
= 49576 49577
ind 84
* 69 0
= 49580 1
= 19270 70
= 1 19278
refl 20644
law 49584
subst 49583 20644 0 20666 49585
refl 19278
law 49587
subst 49582 0 20644 49586 49588
= 1 19270
mul0 5
law 49591
subst 49590 19278 0 49592 49588
subst 9260 19278 49577 49589 49593
mul0 59
law 49595
subst 49581 0 49577 49594 49596
mp 49578 49579 49597
* 500 6
= 49599 1
+ 82 69
+ 28846 500
= 49602 1
+ 83 69
+ 46670 500
= 49605 1
+ 59 5
* 17 49607
+ 69 17
* 117 49609
= 49610 391
* 17 6
= 1 49612
mulS 5 1
law 49614
refl 49571
law 49616
subst 49613 49571 49607 49615 49617
refl 49608
law 49619
subst 49611 49607 49571 49618 49620
= 1 49610
* 117 1816
+ 46670 391
= 49623 49624
spec 29137 59 29138
spec 49625 5 49626
subst 49622 49608 49604 49627 49620
subst 49606 49608 49572 49621 49628
= 49602 45829
refl 49601
law 49631
subst 49630 82 83 3459 49632
subst 49603 49604 49572 49629 49633
mulS 69 1
law 49635
subst 49600 49601 49572 49634 49636
intro 49637
gen 49638
mp 49575 49598 49639
gen 49640
gen 49641
mp 87 49569 49642
intro 49643
* 1751 5
= 49645 1
* 1 18
* 5 1751
= 49648 1
+ 11973 64
+ 1993 2501
= 49651 1
+ 70 64
+ 153 2501
= 49654 31144
spec 66 1 3459
spec 65 5 49656
refl 49653
law 49658
subst 49655 64 59 49657 49659
+ 1 2501
= 49651 49661
spec 65 17 49656
refl 49650
law 49664
subst 49662 11973 70 49663 49665
subst 49652 49653 77 49660 49666
* 5 118
+ 1993 59
= 49668 49669
spec 73 17 43734
spec 49670 5 49671
subst 49649 49650 77 49667 49672
* 1751 1
* 1 1751
= 49674 49675
spec 66 18 3459
spec 49676 1 49677
subst 49646 49647 77 49673 49678
gen 49679
gen 49680
gen 49681
mp 81 49644 49682
intro 49683
* 17 48825
* 17 198
+ 69 49686
= 49685 49687
imp 72 49688
all 49689
* 5 20661
+ 59 19278
= 49691 49692
ind 72
* 17 33015
= 49695 1
= 69 1
+ 59 0
+ 69 0
= 49699 1816
refl 49698
law 49701
subst 49700 0 19278 49593 49702
= 1 49699
add0 59
law 49705
subst 49704 49698 59 49706 49702
subst 49697 49698 49692 49703 49707
= 49695 70
refl 49691
law 49710
subst 49709 20661 1 20663 49711
subst 49696 59 49692 49708 49712
mp 49693 49694 49713
* 117 48839
= 49715 1
* 17 9
* 117 33783
= 49718 1
+ 68 17
* 117 18
+ 49721 117
= 49722 1
+ 71 17
+ 500 153
+ 49725 117
= 49726 1
+ 70 17
+ 69 49728
+ 153 117
+ 500 49730
= 49731 1837
* 117 6
= 1 49733
mulS 17 1
law 49735
refl 49686
law 49737
subst 49734 49686 49728 49736 49738
refl 49729
law 49740
subst 49732 49728 49686 49739 49741
+ 49725 1
+ 500 31144
= 49743 49744
+ 31451 1
+ 1868 8
= 49746 49747
all 49748
spec 23 69 3459
spec 49749 70 49750
spec 49745 17 49751
subst 49727 49729 49687 49742 49752
= 49722 6987
refl 49720
law 49755
subst 49754 68 71 3459 49756
subst 49723 49724 49687 49753 49757
mulS 17 8
law 49759
subst 49719 49720 49687 49758 49760
= 49715 391
addS 5 1
law 49763
refl 49685
law 49765
subst 49762 48825 9 49764 49766
subst 49716 49717 49687 49761 49767
intro 49768
gen 49769
mp 49690 49714 49770
gen 49771
gen 49772
mp 75 49684 49773
intro 49774
= 49571 47520
imp 65 49776
all 49777
= 20644 48
ind 65
= 19278 1
= 1 31398
spec 49 1 3459
refl 48
law 49784
subst 49782 48 0 49783 49785
subst 49781 0 48 49786 20666
mp 49779 49780 49787
= 49612 1
= 49609 1
+ 64 5
* 6 17
= 1 49792
spec 62 1 3459
spec 61 5 49794
refl 47520
law 49796
subst 49793 47520 49791 49795 49797
= 49609 42
refl 49607
law 49800
subst 49799 59 64 3459 49801
subst 49790 49791 47520 49798 49802
subst 49789 49607 47520 49803 49615
intro 49804
gen 49805
mp 49778 49788 49806
gen 49807
mp 67 49775 49808
intro 49809
* 6 198
+ 49571 198
= 49811 49812
imp 61 49813
all 49814
+ 20644 0
= 47631 49816
ind 61
= 47635 1
+ 19278 0
= 1 49820
add0 20644
law 49822
refl 49816
law 49824
subst 49821 49816 20644 49823 49825
subst 9260 20644 49816 49826 49586
subst 49819 0 49816 49827 47639
mp 49817 49818 49828
* 173 6
= 49830 1
+ 31684 173
= 49832 1
+ 60 6
+ 69 5
+ 49835 173
= 49836 1
+ 60 5
s 49838
+ 49835 17
s 49840
= 49841 1
+ 49607 1
s 49843
+ 49609 5
s 49845
= 49846 1
+ 49607 198
+ 49609 6
= 49849 48827
refl 49848
law 49851
subst 49850 49607 49571 49618 49852
= 1 49849
addS 49607 1
law 49855
subst 49854 49848 49844 49856 49852
subst 49847 49848 49812 49853 49857
= 49841 198
+ 49835 1
+ 1816 5
= 49860 49861
+ 594 1
+ 1837 5
= 49863 49864
all 49865
spec 29 59 3459
spec 49866 1 49867
spec 49862 5 49868
refl 49839
law 49870
subst 49859 49838 49843 49869 49871
subst 49842 49844 49812 49858 49872
addS 60 5
law 49874
subst 49837 49839 49812 49873 49875
= 49832 48831
subst 49877 58 60 3459 47761
subst 49833 49834 49812 49876 49878
mulS 6 1
law 49880
subst 49831 47759 49812 49879 49881
intro 49882
gen 49883
mp 49815 49829 49884
gen 49885
mp 63 49810 49886
intro 49887
* 51 198
= 49889 198
imp 56 49890
all 49891
* 51 0
= 49893 0
ind 56
mul0 51
law 49896
mp 49894 49895 49897
* 51 6
= 49899 1
+ 55 51
+ 239 51
= 49902 1
+ 55 0
s 49904
+ 239 0
s 49906
= 49907 1
s 55
= 240 198
refl 49909
law 49911
subst 49910 55 1 3459 49912
= 49907 198
add0 55
law 49915
refl 49905
law 49917
subst 49914 49904 55 49916 49918
subst 49908 49909 198 49913 49919
addS 55 0
law 49921
subst 49903 49905 198 49920 49922
mulS 51 1
law 49924
subst 49900 49901 198 49923 49925
intro 49926
gen 49927
mp 49892 49898 49928
mp 57 49888 49929
intro 49930
= 20650 1
+ 20644 1
+ 19278 5
= 49934 1
= 49934 13
refl 49933
law 49937
subst 49936 20644 0 20666 49938
subst 49935 2 1 20501 49939
mulS 1 0
law 49941
subst 49932 49933 1 49940 49942
gen 49943
mp 54 49931 49944
intro 49945
* 0 198
= 49947 0
imp 49 49948
all 49949
= 28722 0
ind 49
mp 49951 49952 28737
* 0 6
= 49954 1
+ 48 0
+ 31398 0
= 49957 1
add0 48
law 49959
subst 49958 48 0 3459 49960
mulS 0 1
law 49962
subst 49955 49956 0 49961 49963
intro 49964
gen 49965
mp 49950 49953 49966
mp 50 49946 49967
intro 49968
= 118 25
imp 49970 42563
= 133 8
imp 49972 18251
all 49973
spec 40 17 3459
spec 49974 5 49975
spec 49971 1 49976
= 1778 1
spec 14 5 36264
subst 49978 13 8 49979 3459
subst 32887 42 8 49980 32238
mp 36 49977 49981
intro 49982
gen 49983
gen 49984
gen 49985
mp 47 49969 49986
intro 49987
+ 17 198
= 49989 48825
imp 49990 37
imp 38 49991
all 49992
= 33015 20661
imp 49994 109
ind 38
subst 49531 20661 1 20663 3459
subst 1462 33015 1 49997 33021
intro 49998
mp 49995 49996 49999
= 38328 9
inj 25 8
law 50002
+ 117 6
= 50004 1
subst 50005 48825 9 49764 3459
= 1 50004
addS 17 1
law 50008
refl 49989
law 50010
subst 50007 49989 38328 50009 50011
subst 48873 49989 9 50006 50012
mp 50001 50003 50013
mp 36 3459 50014
intro 50015
intro 50016
gen 50017
mp 49993 50000 50018
gen 50019
gen 50020
mp 41 49988 50021
intro 50022
+ 117 18
= 50024 1
+ 1751 5
= 50026 1
+ 32638 1
= 1768 44320
spec 43600 17 43601
spec 50029 1 50030
= 50026 13
refl 19
law 50033
subst 50032 18 32638 32648 50034
subst 50027 50028 31 50031 50035
= 1 50026
+ 1751 1
= 50038 44319
spec 30873 5 30874
spec 50039 1 50040
subst 50037 19 20 50041 50034
subst 50025 19 31 50036 50042
gen 50043
gen 50044
gen 50045
mp 35 50023 50046
intro 50047
+ 17 13
+ 140 17
= 1 50050
spec 30873 1 30874
spec 43599 5 50052
refl 26
law 50054
subst 50051 26 50049 50053 50055
= 50024 118
refl 20
law 50058
subst 50057 8 13 33388 50059
subst 50025 50049 26 50056 50060
subst 50027 20 26 50061 50041
gen 50062
gen 50063
gen 50064
mp 30 50048 50065
intro 50066
+ 18 198
+ 17 48825
= 50068 50069
imp 21 50070
all 50071
+ 8 0
+ 5 20661
= 50073 50074
ind 21
+ 18 0
= 50077 1
= 18 25
= 1 33015
refl 20661
law 50081
subst 50080 20661 1 20663 50082
subst 50079 1 20661 50083 33023
add0 8
law 50085
subst 50078 8 50074 50084 50086
mp 50075 50076 50087
+ 1751 6
= 50089 1
s 19
s 50026
= 50092 1
s 20
s 50024
= 50095 1
+ 17 9
+ 117 33783
= 50098 118
= 1 48839
subst 50100 48825 9 49764 48851
refl 50097
law 50102
subst 50099 9 48825 50101 50103
= 1 50098
addS 17 8
law 50106
subst 50105 50097 50094 50107 50103
subst 50096 50097 50069 50104 50108
= 50092 198
refl 50091
law 50111
subst 50110 19 20 3459 50112
subst 50093 50094 50069 50109 50113
addS 18 1
law 50115
subst 50090 50091 50069 50114 50116
intro 50117
gen 50118
mp 50072 50088 50119
gen 50120
gen 50121
mp 24 50067 50122
intro 50123
= 48825 46009
imp 14 50125
all 50126
= 20661 2
ind 14
= 1 10879
refl 2
law 50131
subst 50130 2 1 20501 50132
subst 49529 1 2 50133 20663
mp 50128 50129 50134
= 33783 1
s 13
= 1 46012
spec 11 1 3459
spec 10 5 50139
subst 50138 46009 50137 50140 46041
= 33783 198
refl 9
law 50143
subst 50142 8 13 3459 50144
subst 50136 50137 46009 50141 50145
subst 48840 9 46009 50146 49764
intro 50147
gen 50148
mp 50127 50135 50149
gen 50150
mp 16 50124 50151
intro 50152
+ 6 198
s 48825
= 50154 50155
imp 10 50156
all 50157
+ 198 0
= 50159 36268
ind 10
+ 6 0
= 50162 1
subst 48780 1 20661 50083 48802
add0 198
law 50165
subst 50163 198 36268 50164 50166
mp 50160 50161 50167
+ 173 6
= 50169 1
s 7
s 46015
= 50172 1
s 9
s 33783
= 50175 198
refl 50174
law 50177
subst 50176 9 48825 50101 50178
= 50172 198
refl 50171
law 50181
subst 50180 7 9 3459 50182
subst 50173 50174 50155 50179 50183
addS 6 1
law 50185
subst 50170 50171 50155 50184 50186
intro 50187
gen 50188
mp 50158 50168 50189
gen 50190
mp 12 50153 50191
intro 50192
+ 0 198
= 50194 198
imp 3 50195
all 50196
= 48562 0
ind 3
mp 50198 50199 48564
+ 0 6
= 50201 1
s 2
s 10879
= 50204 198
refl 50203
law 50206
subst 50205 2 1 3459 50207
addS 0 1
law 50209
subst 50202 50203 198 50208 50210
intro 50211
gen 50212
mp 50197 50200 50213
mp 4 50193 50214"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = n0) → False)) → False) → (((n0 * n0) = (n1 + (Nat.succ 0))) → (((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n4) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n2) + n13) = n3) → False)) → False) → (((∀ n13 : Nat, (((n3 + n13) = ((Nat.succ (Nat.succ 0)) * n4)) → False)) → False) → (((n3 = n4) → False) → (((((n0 = (Nat.succ (Nat.succ 0))) → ((((n4 = (Nat.succ 0)) → ((((n2 = 0) → ((n3 = (Nat.succ (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ n17) * n14))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n19)) → False)) → False) → False)) → False) → ((((((∀ n20 : Nat, ((((Nat.succ ((n18 * n0) + (n1 * n19))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) + ((n18 * n0) + (n1 * n19)))) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ (n18 + (n19 * n0))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + (n19 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n17 : Nat, ((((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n2) * n14))) + n5)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n6) + n17) = (Nat.succ ((Nat.succ n2) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n3) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ n17) * n14))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n19)) → False)) → False) → False)) → False) → ((((((∀ n20 : Nat, ((((Nat.succ ((n18 * n0) + (n1 * n19))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) + ((n18 * n0) + (n1 * n19)))) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ (n18 + (n19 * n0))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + (n19 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n17 : Nat, ((((Nat.succ n7) + n17) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n3) * n14))) + n7)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n3) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n3) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n4) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ n17) * n14))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n19)) → False)) → False) → False)) → False) → ((((((∀ n20 : Nat, ((((Nat.succ ((n18 * n0) + (n1 * n19))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) + ((n18 * n0) + (n1 * n19)))) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ (n18 + (n19 * n0))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + (n19 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n17 : Nat, ((((Nat.succ n9) + n17) = (Nat.succ ((Nat.succ n4) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n4) * n14))) + n9)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n10) + n17) = (Nat.succ ((Nat.succ n4) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n4) * n16))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n9 = 0) → (n11 = n5)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n9) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n9) → False)) → False) → (((∀ n13 : Nat, ((((n9 * n13) + n11) = n5) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n12 = n7)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n9) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n9) → False)) → False) → (((∀ n13 : Nat, ((((n9 * n13) + n12) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n12) → False)) → False)))))))))))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = n0)) → (((n0 * n0) = (n1 + (Nat.succ 0))) → ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n4)) → ((∃ n13 : Nat, (((Nat.succ n2) + n13) = n3)) → ((∃ n13 : Nat, ((n3 + n13) = ((Nat.succ (Nat.succ 0)) * n4))) → (((n3 = n4) → False) → ((((n0 = (Nat.succ (Nat.succ 0))) ∧ ((n4 = (Nat.succ 0)) ∧ ((n2 = 0) ∧ (n3 = (Nat.succ (Nat.succ 0)))))) → False) → ((∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ (((∃ n17 : Nat, (((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ n17) * n14))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n19)))) → (((∃ n20 : Nat, (((Nat.succ ((n18 * n0) + (n1 * n19))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) + ((n18 * n0) + (n1 * n19)))))) ∧ ((∃ n20 : Nat, (((Nat.succ (n18 + (n19 * n0))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + (n19 * n0))))))))))))) ∧ (((∃ n17 : Nat, (((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n2) * n14))) + n5)))) ∧ ((∃ n17 : Nat, (((Nat.succ n6) + n17) = (Nat.succ ((Nat.succ n2) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n6)))))))))))) → ((∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ (((∃ n17 : Nat, (((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n3)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ n17) * n14))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n19)))) → (((∃ n20 : Nat, (((Nat.succ ((n18 * n0) + (n1 * n19))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) + ((n18 * n0) + (n1 * n19)))))) ∧ ((∃ n20 : Nat, (((Nat.succ (n18 + (n19 * n0))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + (n19 * n0))))))))))))) ∧ (((∃ n17 : Nat, (((Nat.succ n7) + n17) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n3) * n14))) + n7)))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n3) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n3) * n16))) + n8)))))))))))) → ((∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ (((∃ n17 : Nat, (((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n4)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ n17) * n14))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n19)))) → (((∃ n20 : Nat, (((Nat.succ ((n18 * n0) + (n1 * n19))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) + ((n18 * n0) + (n1 * n19)))))) ∧ ((∃ n20 : Nat, (((Nat.succ (n18 + (n19 * n0))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + (n19 * n0))))))))))))) ∧ (((∃ n17 : Nat, (((Nat.succ n9) + n17) = (Nat.succ ((Nat.succ n4) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n4) * n14))) + n9)))) ∧ ((∃ n17 : Nat, (((Nat.succ n10) + n17) = (Nat.succ ((Nat.succ n4) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n4) * n16))) + n10)))))))))))) → ((((n9 = 0) → (n11 = n5)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n9)) → ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n9)) ∧ (∃ n13 : Nat, (((n9 * n13) + n11) = n5))))) → ((((n9 = 0) → (n12 = n7)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n9)) → ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n9)) ∧ (∃ n13 : Nat, (((n9 * n13) + n12) = n7))))) → (∃ n13 : Nat, (((Nat.succ n11) + n13) = n12)))))))))))))))))))))))))))) :=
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
