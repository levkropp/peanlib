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
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
+ 1 3
= 108 32
imp 109 9
all 110
imp 111 9
= 108 13
imp 113 9
all 114
imp 115 9
= 31 39
imp 117 9
all 118
imp 119 9
* 32 32
+ 121 1
+ 5 122
s 123
+ 124 3
* 2 39
* 126 32
= 125 127
imp 128 9
all 129
imp 130 9
imp 102 131
imp 120 132
imp 116 133
imp 112 134
all 135
all 136
all 137
all 138
imp 139 9
imp 107 140
imp 141 9"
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
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
= 619 112
imp 894 89
all 895
imp 896 89
s 133
+ 898 1
= 899 135
imp 900 89
all 901
imp 902 89
imp 108 903
imp 897 904
all 905
all 906
all 907
all 908
= 70 5
imp 910 89
all 911
imp 912 89
imp 192 108
imp 913 914
all 915
all 916
* 5 569
s 918
+ 919 1
= 920 258
imp 921 89
all 922
imp 923 89
+ 263 918
= 127 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 251 932
imp 236 933
all 934
all 935
= 722 219
imp 937 89
all 938
imp 939 89
+ 224 112
= 17 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 940 946
imp 947 89
imp 948 89
imp 936 949
imp 950 89
imp 951 89
imp 232 952
imp 953 89
imp 954 89
all 955
imp 956 89
imp 957 89
all 958
imp 959 89
= 1 51
imp 960 961
all 962
all 963
= 722 859
imp 965 89
all 966
imp 967 89
+ 864 112
= 17 969
imp 970 89
all 971
imp 972 89
imp 973 89
imp 968 974
imp 975 89
imp 976 89
imp 853 977
imp 978 89
imp 979 89
imp 232 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
= 169 576
imp 989 89
all 990
imp 991 89
* 5 747
s 993
+ 994 1
= 995 258
imp 996 89
all 997
imp 998 89
+ 263 993
= 127 1000
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
imp 999 1005
imp 1006 89
imp 251 1007
imp 992 1008
all 1009
all 1010
* 620 5
s 1012
= 722 1013
imp 1014 89
all 1015
imp 1016 89
* 1 1013
+ 1018 112
= 17 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1017 1024
imp 1025 89
imp 1026 89
imp 1011 1027
imp 1028 89
imp 1029 89
imp 232 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
* 1 112
= 5 1039
imp 1040 89
imp 1038 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 988 1046
all 1047
all 1048
all 1049
= 619 1013
imp 1051 89
all 1052
imp 1053 89
+ 1018 127
= 17 1055
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1054 1060
imp 1061 89
imp 1062 89
imp 1011 1063
imp 1064 89
imp 1065 89
imp 232 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
imp 1038 104
imp 1074 1075
all 1076
all 1077
all 1078
all 1079
* 5 780
s 1081
+ 1082 1
= 1083 258
imp 1084 89
all 1085
imp 1086 89
+ 263 1081
= 127 1088
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
imp 1087 1093
imp 1094 89
imp 251 1095
imp 740 1096
all 1097
all 1098
imp 1099 834
imp 1100 89
imp 1101 89
imp 232 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
+ 747 569
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 1096
all 1116
all 1117
* 252 112
s 1119
+ 1120 1
+ 569 127
s 1122
* 1123 5
s 1124
= 1121 1125
imp 1126 89
all 1127
imp 1128 89
* 1 1125
+ 1130 1119
= 17 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1129 1136
imp 1137 89
imp 1138 89
imp 1118 1139
imp 1140 89
imp 1141 89
imp 232 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 1110 1150
all 1151
all 1152
imp 845 1153
all 1154
all 1155
all 1156
= 169 747
imp 1158 89
all 1159
imp 1160 89
imp 1161 1096
all 1162
all 1163
* 846 5
s 1165
= 619 1166
imp 1167 89
all 1168
imp 1169 89
* 1 1166
+ 1171 127
= 17 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1170 1177
imp 1178 89
imp 1179 89
imp 1164 1180
imp 1181 89
imp 1182 89
imp 232 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 992 1096
all 1192
all 1193
imp 1194 1027
imp 1195 89
imp 1196 89
imp 232 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1205 913
imp 1191 1206
imp 132 1207
all 1208
all 1209
all 1210
all 1211
all 1212
imp 845 302
all 1214
all 1215
imp 302 1216
all 1217
= 289 252
imp 1219 89
all 1220
imp 1221 89
imp 1205 108
imp 1191 1223
imp 132 1224
imp 1222 1225
all 1226
all 1227
all 1228
all 1229
all 1230
= 169 51
imp 1232 89
all 1233
imp 1234 89
imp 1235 272
all 1236
all 1237
* 216 5
s 1239
= 722 1240
imp 1241 89
all 1242
imp 1243 89
* 1 1240
+ 1245 112
= 17 1246
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
imp 1244 1251
imp 1252 89
imp 1253 89
imp 1238 1254
imp 1255 89
imp 1256 89
imp 232 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
all 1265
= 7 127
imp 1267 89
all 1268
imp 1269 89
* 112 112
+ 1271 51
+ 5 1272
s 1273
+ 1274 1
* 216 127
* 1276 112
= 1275 1277
imp 1278 89
all 1279
imp 1280 89
imp 845 1281
imp 1270 1282
imp 298 1283
imp 550 1284
all 1285
all 1286
all 1287
all 1288
hyp
mp 893 1290 1290
mp 1289 1291 1290
intro 1292
intro 1293
+ 127 1272
+ 1295 1
= 1296 1277
imp 1297 89
all 1298
imp 1299 89
= 1275 1295
imp 1301 89
all 1302
imp 1303 89
* 127 127
+ 1305 51
+ 17 1306
s 1307
+ 1308 1
+ 252 1306
= 1309 1310
imp 1311 89
all 1312
imp 1313 89
+ 1310 1
= 1315 5
imp 1316 89
all 1317
imp 1318 89
= 1309 5
imp 1320 89
all 1321
imp 1322 89
imp 1319 1323
imp 1314 1324
* 216 112
* 1326 17
* 252 252
+ 1328 51
+ 112 1329
s 1330
+ 1331 1
= 1332 17
imp 1333 89
all 1334
imp 1335 89
= 1332 5
imp 1337 89
all 1338
imp 1339 89
imp 108 1340
imp 1336 1341
all 1342
* 17 17
+ 1344 51
+ 112 1345
+ 1 1345
s 1347
spec 125 1348 1290
spec 1343 1346 1349
spec 1325 1327 1350
+ 1272 1
= 1352 1272
imp 1353 89
all 1354
imp 1355 89
+ 1306 1
= 1357 5
imp 1358 89
all 1359
imp 1360 89
= 1309 532
imp 1362 89
all 1363
imp 1364 89
imp 1361 1365
imp 568 1366
= 722 569
imp 1368 89
all 1369
imp 1370 89
+ 112 17
s 1372
+ 1373 1
+ 569 5
= 1374 1375
imp 1376 89
all 1377
imp 1378 89
imp 108 1379
imp 1371 1380
all 1381
spec 908 1 1290
spec 907 112 1383
spec 1382 1345 1384
spec 1367 1345 1385
mp 1270 1386 1290
spec 92 1345 1290
mp 1356 1387 1388
mp 1304 1351 1389
= 112 193
imp 1391 89
all 1392
spec 395 17 1290
mp 550 1394 1290
* 216 252
* 1396 127
= 1315 1397
imp 1398 89
all 1399
imp 1400 89
= 619 252
imp 1402 89
all 1403
= 619 168
imp 1405 89
all 1406
imp 1407 89
+ 620 1
= 1409 356
imp 1410 89
all 1411
imp 1412 89
= 722 5
imp 1414 89
all 1415
imp 1416 89
= 1409 5
imp 1418 89
all 1419
imp 1420 89
imp 1417 1421
imp 1413 1422
+ 846 1
= 1424 17
imp 1425 89
all 1426
imp 1427 89
= 1424 5
imp 1429 89
all 1430
imp 1431 89
imp 108 1432
imp 1428 1433
all 1434
spec 125 356 1290
spec 1435 6 1436
spec 1423 127 1437
= 128 17
imp 1439 89
all 1440
imp 1441 89
+ 252 1
= 1443 5
imp 1444 89
all 1445
imp 1446 89
= 1409 6
imp 1448 89
all 1449
imp 1450 89
imp 1447 1451
spec 175 112 1290
spec 1452 5 1453
imp 1235 1008
all 1455
all 1456
= 1424 1240
imp 1458 89
all 1459
imp 1460 89
+ 1245 569
= 17 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 1461 1467
imp 1468 89
imp 1469 89
imp 1457 1470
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
imp 1235 1096
all 1482
all 1483
s 576
+ 1485 1
= 1486 1240
imp 1487 89
all 1488
imp 1489 89
+ 1245 576
= 17 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1490 1496
imp 1497 89
imp 1498 89
imp 1484 1499
imp 1500 89
imp 1501 89
imp 232 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
= 722 1166
imp 1511 89
all 1512
imp 1513 89
+ 1171 112
= 17 1515
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1514 1520
imp 1521 89
imp 1522 89
imp 1164 1523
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
imp 1534 1447
imp 1510 1535
imp 417 1536
imp 1222 1537
= 289 569
imp 1539 89
all 1540
imp 1541 89
v n10
* 5 1543
s 1544
+ 1545 1
= 1546 258
imp 1547 89
all 1548
imp 1549 89
+ 263 1544
= 127 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1550 1556
imp 1557 89
imp 251 1558
imp 1235 1559
all 1560
all 1561
= 619 1240
imp 1563 89
all 1564
imp 1565 89
+ 1245 127
= 17 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1566 1572
imp 1573 89
imp 1574 89
imp 1562 1575
imp 1576 89
imp 1577 89
imp 232 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
= 169 780
imp 1587 89
all 1588
imp 1589 89
imp 1590 1559
all 1591
all 1592
* 1485 5
s 1594
= 722 1595
imp 1596 89
all 1597
imp 1598 89
* 1 1595
+ 1600 112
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
imp 232 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1620 108
imp 1586 1621
imp 1222 1622
imp 1542 1623
all 1624
= 289 576
imp 1626 89
all 1627
imp 1628 89
v n11
* 5 1630
s 1631
+ 1632 1
= 1633 258
imp 1634 89
all 1635
imp 1636 89
+ 263 1631
= 127 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1637 1643
imp 1644 89
imp 251 1645
imp 1235 1646
all 1647
all 1648
imp 1649 1575
imp 1650 89
imp 1651 89
imp 232 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 992 1646
all 1661
all 1662
imp 1663 1027
imp 1664 89
imp 1665 89
imp 232 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 108
imp 1660 1675
imp 550 1676
imp 1629 1677
all 1678
all 1679
= 289 747
imp 1681 89
all 1682
imp 1683 89
v n12
* 5 1685
s 1686
+ 1687 1
= 1688 258
imp 1689 89
all 1690
imp 1691 89
+ 263 1686
= 127 1693
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1692 1698
imp 1699 89
imp 251 1700
imp 1161 1701
all 1702
all 1703
imp 1704 1180
imp 1705 89
imp 1706 89
imp 232 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 992 1701
all 1716
all 1717
imp 1718 1027
imp 1719 89
imp 1720 89
imp 232 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 108
imp 1715 1730
imp 132 1731
imp 1684 1732
all 1733
all 1734
all 1735
spec 1230 112 1290
spec 1736 51 1737
spec 1680 17 1738
spec 1625 112 1739
spec 1538 5 1740
mp 417 1741 1290
mp 550 1742 1290
spec 1265 112 1290
mp 1481 1743 1744
mp 1074 1745 1290
mp 1442 1454 1746
mp 1408 1438 1747
mp 568 1748 1290
+ 569 1329
+ 1750 1
* 216 569
* 1752 252
= 1751 1753
imp 1754 89
all 1755
imp 1756 89
s 216
* 1758 5
+ 397 1759
+ 1239 51
* 1 1761
+ 1760 1762
+ 1310 1763
= 1764 1397
spec 1755 1763 1290
+ 1 1329
* 1758 17
+ 1344 1768
* 216 17
+ 1770 51
* 5 1771
+ 1769 1772
+ 1767 1773
* 216 1
* 1775 252
= 1774 1776
= 1 569
+ 620 5
= 1 1779
refl 619
law 1781
subst 1780 619 252 1290 1782
refl 252
law 1784
subst 1778 252 619 1783 1785
+ 193 5
* 1 1
+ 1788 51
+ 1787 1789
+ 1790 1773
* 216 1787
* 1792 1
= 1791 1793
= 1 252
refl 127
law 1796
subst 1795 127 6 1290 1797
+ 256 5
* 168 168
+ 1800 51
+ 1799 1801
+ 1802 1773
= 1803 1
+ 397 397
+ 5 1805
+ 5 1806
+ 5 1807
+ 5 1808
+ 5 1809
+ 5 1810
+ 64 1811
+ 64 1812
+ 1 1813
+ 1 1814
+ 51 1815
+ 51 1816
+ 51 1817
+ 51 1818
s 6
+ 1820 1
* 216 1821
* 1822 6
* 216 1799
* 1824 168
= 1 1825
= 1825 1
+ 5 5
+ 1 1828
+ 1 1829
+ 51 1830
+ 51 1831
+ 51 1832
+ 51 1833
+ 51 5
* 1834 1835
+ 17 17
+ 5 1837
+ 5 1838
+ 51 1839
+ 51 1840
+ 51 1841
+ 51 1842
+ 51 17
* 1843 1844
= 1845 1
+ 64 1810
+ 64 1847
+ 1 1848
+ 1 1849
+ 51 1850
+ 51 1851
+ 51 1852
+ 1835 1853
* 5 17
+ 1344 1344
+ 17 1856
+ 17 1857
+ 17 1858
+ 17 1859
+ 17 1860
+ 1855 1861
+ 1855 1862
+ 5 1863
+ 5 1864
+ 51 1865
+ 51 1866
+ 51 1867
+ 1844 1868
= 1869 1
+ 5 1853
+ 51 1871
+ 17 1868
+ 51 1873
= 1874 289
= 1873 1
+ 5 1852
+ 51 1877
+ 17 1867
+ 51 1879
= 1880 289
= 1879 1
+ 5 1851
+ 51 1883
+ 17 1866
+ 51 1885
= 1886 289
= 1885 1
+ 5 1850
+ 51 1889
+ 17 1865
+ 51 1891
= 1892 289
= 1891 1
+ 5 1849
+ 1 1895
+ 17 1864
+ 5 1897
= 1898 8
= 1897 1
+ 5 1848
+ 1 1901
+ 17 1863
+ 5 1903
= 1904 8
= 1903 1
+ 5 1847
+ 64 1907
+ 17 1862
+ 1855 1909
+ 1855 1
= 1910 1911
+ 17 1911
+ 1855 25
= 1913 1914
+ 112 8
+ 5 113
= 1916 1917
all 1918
spec 34 5 1290
spec 1919 64 1920
spec 1915 1810 1921
refl 1908
law 1923
subst 1912 1907 1812 1922 1924
spec 1915 1847 1921
subst 1906 1908 1813 1925 1926
refl 1902
law 1928
subst 1905 1901 1813 1927 1929
spec 1919 1 1920
spec 32 1848 1931
subst 1900 1902 1814 1930 1932
refl 1896
law 1934
subst 1899 1895 1814 1933 1935
spec 32 1849 1931
subst 1894 1896 1815 1936 1937
refl 1890
law 1939
subst 1893 1889 1815 1938 1940
+ 17 289
+ 51 25
= 1942 1943
spec 1919 51 1920
spec 1944 1850 1945
subst 1888 1890 1816 1941 1946
refl 1884
law 1948
subst 1887 1883 1816 1947 1949
spec 1944 1851 1945
subst 1882 1884 1817 1950 1951
refl 1878
law 1953
subst 1881 1877 1817 1952 1954
spec 1944 1852 1945
subst 1876 1878 1818 1955 1956
refl 1872
law 1958
subst 1875 1871 1818 1957 1959
+ 1844 1
= 1961 1943
+ 1835 1
+ 51 8
= 1963 1964
all 1965
spec 23 51 1290
spec 1966 5 1967
spec 1962 1853 1968
subst 1870 1872 1819 1960 1969
* 51 1835
* 1833 1835
+ 1971 1972
* 51 1844
* 1842 1844
+ 1974 1975
= 1976 1
+ 1835 1972
+ 1844 1975
= 1979 1961
= 1975 1
+ 64 1809
+ 64 1982
+ 1 1983
+ 1 1984
+ 51 1985
+ 51 1986
+ 1835 1987
+ 1855 1860
+ 1855 1989
+ 5 1990
+ 5 1991
+ 51 1992
+ 51 1993
+ 1844 1994
= 1995 1
+ 5 1987
+ 51 1997
+ 17 1994
+ 51 1999
= 2000 289
= 1999 1
+ 5 1986
+ 51 2003
+ 17 1993
+ 51 2005
= 2006 289
= 2005 1
+ 5 1985
+ 51 2009
+ 17 1992
+ 51 2011
= 2012 289
= 2011 1
+ 5 1984
+ 1 2015
+ 17 1991
+ 5 2017
= 2018 8
= 2017 1
+ 5 1983
+ 1 2021
+ 17 1990
+ 5 2023
= 2024 8
= 2023 1
+ 5 1982
+ 64 2027
+ 17 1989
+ 1855 2029
= 2030 1911
spec 1915 1809 1921
refl 2028
law 2033
subst 2031 2027 1847 2032 2034
spec 1915 1982 1921
subst 2026 2028 1848 2035 2036
refl 2022
law 2038
subst 2025 2021 1848 2037 2039
spec 32 1983 1931
subst 2020 2022 1849 2040 2041
refl 2016
law 2043
subst 2019 2015 1849 2042 2044
spec 32 1984 1931
subst 2014 2016 1850 2045 2046
refl 2010
law 2048
subst 2013 2009 1850 2047 2049
spec 1944 1985 1945
subst 2008 2010 1851 2050 2051
refl 2004
law 2053
subst 2007 2003 1851 2052 2054
spec 1944 1986 1945
subst 2002 2004 1852 2055 2056
refl 1998
law 2058
subst 2001 1997 1852 2057 2059
spec 1962 1987 1968
subst 1996 1998 1853 2060 2061
* 1832 1835
+ 1971 2063
* 1841 1844
+ 1974 2065
= 2066 1
+ 1835 2063
+ 1844 2065
= 2069 1961
= 2065 1
+ 64 1808
+ 64 2072
+ 1 2073
+ 1 2074
+ 51 2075
+ 1835 2076
+ 1855 1859
+ 1855 2078
+ 5 2079
+ 5 2080
+ 51 2081
+ 1844 2082
= 2083 1
+ 5 2076
+ 51 2085
+ 17 2082
+ 51 2087
= 2088 289
= 2087 1
+ 5 2075
+ 51 2091
+ 17 2081
+ 51 2093
= 2094 289
= 2093 1
+ 5 2074
+ 1 2097
+ 17 2080
+ 5 2099
= 2100 8
= 2099 1
+ 5 2073
+ 1 2103
+ 17 2079
+ 5 2105
= 2106 8
= 2105 1
+ 5 2072
+ 64 2109
+ 17 2078
+ 1855 2111
= 2112 1911
spec 1915 1808 1921
refl 2110
law 2115
subst 2113 2109 1982 2114 2116
spec 1915 2072 1921
subst 2108 2110 1983 2117 2118
refl 2104
law 2120
subst 2107 2103 1983 2119 2121
spec 32 2073 1931
subst 2102 2104 1984 2122 2123
refl 2098
law 2125
subst 2101 2097 1984 2124 2126
spec 32 2074 1931
subst 2096 2098 1985 2127 2128
refl 2092
law 2130
subst 2095 2091 1985 2129 2131
spec 1944 2075 1945
subst 2090 2092 1986 2132 2133
refl 2086
law 2135
subst 2089 2085 1986 2134 2136
spec 1962 2076 1968
subst 2084 2086 1987 2137 2138
* 1831 1835
+ 1971 2140
* 1840 1844
+ 1974 2142
= 2143 1
+ 1835 2140
+ 1844 2142
= 2146 1961
= 2142 1
+ 64 1807
+ 64 2149
+ 1 2150
+ 1 2151
+ 1835 2152
+ 1855 1858
+ 1855 2154
+ 5 2155
+ 5 2156
+ 1844 2157
= 2158 1
+ 5 2152
+ 51 2160
+ 17 2157
+ 51 2162
= 2163 289
= 2162 1
+ 5 2151
+ 1 2166
+ 17 2156
+ 5 2168
= 2169 8
= 2168 1
+ 5 2150
+ 1 2172
+ 17 2155
+ 5 2174
= 2175 8
= 2174 1
+ 5 2149
+ 64 2178
+ 17 2154
+ 1855 2180
= 2181 1911
spec 1915 1807 1921
refl 2179
law 2184
subst 2182 2178 2072 2183 2185
spec 1915 2149 1921
subst 2177 2179 2073 2186 2187
refl 2173
law 2189
subst 2176 2172 2073 2188 2190
spec 32 2150 1931
subst 2171 2173 2074 2191 2192
refl 2167
law 2194
subst 2170 2166 2074 2193 2195
spec 32 2151 1931
subst 2165 2167 2075 2196 2197
refl 2161
law 2199
subst 2164 2160 2075 2198 2200
spec 1962 2152 1968
subst 2159 2161 2076 2201 2202
* 1830 1835
+ 1971 2204
* 1839 1844
+ 1974 2206
= 2207 1
+ 1835 2204
+ 1844 2206
= 2210 1961
= 2206 1
+ 1 64
+ 1 2149
+ 2213 2214
+ 5 1855
+ 5 2154
+ 2216 2217
= 2218 1
+ 64 2214
+ 1 2220
+ 1855 2217
+ 5 2222
= 2223 8
+ 1855 8
+ 5 1911
= 2225 2226
* 17 112
+ 2228 8
+ 2228 1
+ 5 2230
= 2229 2231
all 2232
spec 34 64 1290
spec 2233 1 2234
spec 2227 2149 2235
refl 2221
law 2237
subst 2224 2220 2151 2236 2238
+ 2216 1
= 2240 2226
spec 23 1 1290
spec 22 64 2242
spec 2241 2214 2243
subst 2219 2221 2152 2239 2244
* 1 1835
* 1829 1835
+ 2246 2247
* 5 1844
* 1838 1844
+ 2249 2250
= 2251 1
+ 2213 2247
+ 2216 2250
= 2254 2240
= 2250 1
+ 2213 1807
spec 2241 1807 2243
* 1828 1835
+ 2246 2259
* 1837 1844
+ 2249 2261
= 2262 1
+ 2213 2259
+ 2216 2261
= 2265 2240
= 2261 1
+ 5 397
+ 2268 2268
+ 17 1344
+ 2270 2270
= 2271 1
+ 397 2268
+ 5 2273
+ 1344 2270
+ 17 2275
= 2276 25
+ 1344 25
+ 1344 1
+ 17 2279
= 2278 2280
+ 1271 8
+ 1271 1
+ 5 2283
= 2282 2284
all 2285
spec 34 397 1290
spec 2286 5 2287
spec 2281 397 2288
refl 2274
law 2290
subst 2277 2273 1806 2289 2291
+ 2270 1
= 2293 2280
= 159 1916
all 2295
spec 23 5 1290
spec 2296 397 2297
spec 2294 2268 2298
subst 2272 2274 1807 2292 2299
* 5 1835
+ 2301 2301
* 17 1844
+ 2303 2303
= 2304 1
+ 2268 2301
+ 2270 2303
= 2307 2293
= 2303 1
* 5 51
+ 2310 397
* 17 51
+ 2312 1344
+ 1 1344
= 2313 2314
spec 53 5 1290
refl 2311
law 2317
subst 2315 2310 5 2316 2318
* 17 289
+ 2312 70
= 2320 2321
* 112 8
+ 148 311
= 2323 2324
all 2325
spec 74 5 1290
spec 2326 51 2327
spec 2322 5 2328
subst 2309 2311 2268 2319 2329
refl 2306
law 2331
subst 2308 2301 2268 2330 2332
+ 1 2303
= 2304 2334
refl 2302
law 2336
subst 2335 2301 2268 2330 2337
subst 2305 2306 2269 2333 2338
* 1837 1
+ 70 70
= 2340 2341
* 135 1
+ 311 59
= 2343 2344
all 2345
spec 80 5 1290
spec 2346 5 2347
spec 2342 1835 2348
subst 2267 2302 2269 2339 2349
subst 2267 2269 1807 2300 2350
refl 2264
law 2352
subst 2266 2259 1807 2351 2353
+ 1 2261
= 2262 2355
= 2249 1
+ 52 64
+ 2310 1855
+ 1 1855
= 2359 2360
spec 53 1 1290
refl 2358
law 2363
subst 2361 52 1 2362 2364
* 5 289
+ 2310 59
= 2366 2367
spec 74 1 1290
spec 73 51 2369
spec 2368 5 2370
subst 2357 2358 2213 2365 2371
refl 2260
law 2373
subst 2356 2246 2213 2372 2374
subst 2263 2264 2257 2354 2375
* 1838 1
+ 59 2340
= 2377 2378
spec 80 1 1290
spec 79 1828 2380
spec 2379 1835 2381
subst 2256 2260 2257 2376 2382
subst 2256 2257 2214 2258 2383
refl 2253
law 2385
subst 2255 2247 2214 2384 2386
+ 1 2250
= 2251 2388
refl 2248
law 2390
subst 2389 2246 2213 2372 2391
subst 2252 2253 2215 2387 2392
* 1839 1
+ 59 2377
= 2394 2395
spec 79 1829 2380
spec 2396 1835 2397
subst 2212 2248 2215 2393 2398
subst 2212 2215 2152 2245 2399
refl 2209
law 2401
subst 2211 2204 2152 2400 2402
+ 1 2206
= 2207 2404
= 1974 1
* 51 51
+ 2407 218
* 51 17
+ 2407 2409
= 2410 1
+ 51 218
+ 51 2409
= 2413 289
spec 56 5 1290
refl 2412
law 2416
subst 2414 218 5 2415 2417
+ 1 2409
= 2410 2419
spec 56 51 1290
refl 2408
law 2422
subst 2420 2407 51 2421 2423
subst 2411 2412 1835 2418 2424
* 51 289
+ 2407 55
= 2426 2427
* 51 8
+ 218 55
= 2429 2430
all 2431
spec 74 51 1290
spec 2432 51 2433
spec 2428 5 2434
subst 2406 2408 1835 2425 2435
refl 2205
law 2437
subst 2405 1971 1835 2436 2438
subst 2208 2209 2153 2403 2439
* 1840 1
+ 55 2394
= 2441 2442
* 1835 1
+ 55 59
= 2444 2445
all 2446
spec 80 51 1290
spec 2447 1830 2448
spec 2443 1835 2449
subst 2148 2205 2153 2440 2450
subst 2148 2153 2076 2203 2451
refl 2145
law 2453
subst 2147 2140 2076 2452 2454
+ 1 2142
= 2143 2456
refl 2141
law 2458
subst 2457 1971 1835 2436 2459
subst 2144 2145 2077 2455 2460
* 1841 1
+ 55 2441
= 2462 2463
spec 2447 1831 2448
spec 2464 1835 2465
subst 2071 2141 2077 2461 2466
subst 2071 2077 1987 2139 2467
refl 2068
law 2469
subst 2070 2063 1987 2468 2470
+ 1 2065
= 2066 2472
refl 2064
law 2474
subst 2473 1971 1835 2436 2475
subst 2067 2068 1988 2471 2476
* 1842 1
+ 55 2462
= 2478 2479
spec 2447 1832 2448
spec 2480 1835 2481
subst 1981 2064 1988 2477 2482
subst 1981 1988 1853 2062 2483
refl 1978
law 2485
subst 1980 1972 1853 2484 2486
+ 1 1975
= 1976 2488
refl 1973
law 2490
subst 2489 1971 1835 2436 2491
subst 1977 1978 1854 2487 2492
* 1843 1
+ 55 2478
= 2494 2495
spec 2447 1833 2448
spec 2496 1835 2497
subst 1846 1973 1854 2493 2498
subst 1846 1854 1819 1970 2499
* 1834 6
* 1843 168
= 2502 2494
= 168 1
+ 5 51
= 25 42
spec 15 5 1290
spec 2506 51 2507
+ 17 51
= 1 2509
= 2509 1
+ 5 0
s 2512
+ 17 0
s 2514
= 2515 193
add0 5
law 2517
refl 2513
law 2519
subst 2516 2512 5 2518 2520
addS 5 0
law 2522
subst 2511 2513 6 2521 2523
refl 2505
law 2525
subst 2510 2505 6 2524 2526
subst 2504 2505 1835 2508 2527
refl 2501
law 2529
subst 2503 6 1835 2528 2530
* 1 168
= 1825 2532
= 1824 1
+ 51 51
+ 51 13
+ 51 2536
* 2535 2537
+ 5 17
+ 51 2539
+ 51 2540
* 2535 2541
= 2542 1
+ 2537 2537
+ 2541 2541
= 2545 1
+ 2536 2537
+ 51 2547
+ 2540 2541
+ 51 2549
= 2550 289
= 2549 1
+ 13 2537
+ 51 2553
+ 2539 2541
+ 51 2555
= 2556 289
= 2555 1
+ 51 1829
+ 51 2559
+ 1 2560
+ 51 1838
+ 51 2562
+ 5 2563
= 2564 1
+ 1 2559
+ 51 2566
+ 5 2562
+ 51 2568
= 2569 289
+ 5 289
= 2571 1964
spec 34 1 1290
spec 33 51 2573
spec 2572 1829 2574
refl 2567
law 2576
subst 2570 2566 1831 2575 2577
spec 2572 2559 2574
subst 2565 2567 1832 2578 2579
+ 5 2537
+ 1 2581
+ 17 2541
+ 5 2583
= 2584 8
= 2583 1
+ 5 2536
+ 51 2587
+ 17 2540
+ 51 2589
= 2590 289
= 2589 1
+ 5 13
+ 51 2593
+ 17 2539
+ 51 2595
= 2596 289
spec 32 5 1931
refl 2594
law 2599
subst 2597 2593 1829 2598 2600
spec 1944 13 1945
subst 2592 2594 2559 2601 2602
refl 2588
law 2604
subst 2591 2587 2559 2603 2605
spec 1944 2536 1945
subst 2586 2588 2560 2606 2607
refl 2582
law 2609
subst 2585 2581 2560 2608 2610
+ 2539 1
= 2612 31
spec 22 5 2242
spec 2613 2537 2614
subst 2558 2582 2561 2611 2615
subst 2558 2561 1832 2580 2616
refl 2554
law 2618
subst 2557 2553 1832 2617 2619
+ 2540 1
+ 51 2612
= 2621 2622
spec 1966 13 1967
spec 2623 2537 2624
subst 2552 2554 1833 2620 2625
refl 2548
law 2627
subst 2551 2547 1833 2626 2628
+ 2541 1
+ 51 2621
= 2630 2631
spec 1966 2536 1967
spec 2632 2537 2633
subst 2546 2548 1834 2629 2634
* 51 2537
+ 2636 2636
* 51 2541
+ 2638 2638
= 2639 1
+ 2537 2636
+ 2541 2638
= 2642 2630
= 2638 1
* 51 2536
+ 2407 2645
* 51 2540
+ 2407 2647
= 2648 1
+ 51 2645
+ 51 2647
= 2651 289
= 2647 1
* 51 13
+ 2407 2654
* 51 2539
+ 2407 2656
= 2657 1
+ 51 2654
+ 51 2656
= 2660 289
= 2656 1
+ 55 218
+ 218 2409
= 2664 1
+ 1 218
+ 5 2409
= 2667 8
refl 2666
law 2669
subst 2668 218 5 2415 2670
= 2664 2419
spec 56 1 1290
refl 2663
law 2674
subst 2672 55 1 2673 2675
subst 2665 2666 13 2671 2676
spec 2432 1 2433
spec 2431 5 2678
subst 2662 2663 13 2677 2679
refl 2659
law 2681
subst 2661 2654 13 2680 2682
+ 1 2656
= 2657 2684
refl 2655
law 2686
subst 2685 2407 51 2421 2687
subst 2658 2659 2536 2683 2688
spec 2428 13 2434
subst 2653 2655 2536 2689 2690
refl 2650
law 2692
subst 2652 2645 2536 2691 2693
+ 1 2647
= 2648 2695
refl 2646
law 2697
subst 2696 2407 51 2421 2698
subst 2649 2650 2537 2694 2699
spec 2428 2536 2434
subst 2644 2646 2537 2700 2701
refl 2641
law 2703
subst 2643 2636 2537 2702 2704
+ 1 2638
= 2639 2706
refl 2637
law 2708
subst 2707 2636 2537 2702 2709
subst 2640 2641 2544 2705 2710
* 2535 1
+ 55 55
= 2712 2713
spec 2447 51 2448
spec 2714 2537 2715
subst 2543 2637 2544 2711 2716
subst 2543 2544 1834 2635 2717
* 2535 1821
* 2535 1799
= 2720 2712
= 1799 1
+ 51 1835
+ 2723 1
+ 51 1844
+ 2725 5
= 2726 1
+ 51 1963
+ 1844 5
+ 51 2729
= 2730 289
= 2729 1
+ 51 18
= 2733 289
spec 2506 1 2507
refl 1964
law 2736
subst 2734 8 13 2735 2737
spec 1962 1 1968
subst 2732 1964 2536 2738 2739
refl 2728
law 2741
subst 2731 1963 2536 2740 2742
+ 2725 1
+ 51 1961
= 2744 2745
spec 1966 1835 1967
spec 2746 1 2747
subst 2727 2728 2537 2743 2748
= 1799 13
= 256 1
+ 1835 51
+ 1844 51
= 2753 1
+ 51 2505
+ 51 2509
= 2756 289
refl 2755
law 2758
subst 2757 2505 1835 2508 2759
spec 1962 51 1968
subst 2754 2755 2723 2760 2761
s 1835
= 1 2753
+ 1835 0
s 2765
+ 1844 0
s 2767
= 2768 193
add0 1835
law 2770
refl 2766
law 2772
subst 2769 2765 1835 2771 2773
addS 1835 0
law 2775
subst 2754 2766 2763 2774 2776
refl 2752
law 2778
subst 2764 2752 2763 2777 2779
= 256 193
refl 1820
law 2782
subst 2781 6 1835 2528 2783
subst 2751 2763 2752 2780 2784
subst 2751 2752 2723 2762 2785
refl 1821
law 2787
subst 2750 1820 2723 2786 2788
subst 2722 2724 2537 2749 2789
refl 2719
law 2791
subst 2721 1821 2537 2790 2792
* 1 1799
= 1824 2794
= 1 2535
= 2535 1
+ 51 0
s 2798
= 2799 193
add0 51
law 2801
refl 2799
law 2803
subst 2800 2798 51 2802 2804
addS 51 0
law 2806
subst 2797 2799 216 2805 2807
refl 2535
law 2809
subst 2796 2535 216 2808 2810
refl 1822
law 2812
subst 2795 216 2535 2811 2813
subst 2534 2719 2538 2793 2814
subst 2534 2538 1834 2718 2815
refl 1823
law 2817
subst 2533 1822 1834 2816 2818
subst 1827 2501 1836 2531 2819
subst 1827 1836 1819 2500 2820
subst 1826 1823 1819 2821 2818
+ 5 2268
+ 5 2823
+ 1 2824
+ 51 2825
+ 51 2826
+ 51 2827
+ 51 2828
+ 64 2824
+ 64 2830
+ 1 2831
+ 2829 2832
+ 17 2270
+ 17 2834
+ 5 2835
+ 51 2836
+ 51 2837
+ 51 2838
+ 51 2839
+ 1855 2835
+ 1855 2841
+ 5 2842
+ 2840 2843
= 2844 1
+ 2828 2832
+ 51 2846
+ 2839 2843
+ 51 2848
= 2849 289
= 2848 1
+ 2827 2832
+ 51 2852
+ 2838 2843
+ 51 2854
= 2855 289
= 2854 1
+ 2826 2832
+ 51 2858
+ 2837 2843
+ 51 2860
= 2861 289
= 2860 1
+ 2825 2832
+ 51 2864
+ 2836 2843
+ 51 2866
= 2867 289
= 2866 1
+ 2824 2832
+ 1 2870
+ 2835 2843
+ 5 2872
= 2873 8
= 2872 1
+ 2823 2832
+ 5 2876
+ 2834 2843
+ 17 2878
= 2879 25
= 2878 1
+ 2268 2832
+ 5 2882
+ 2270 2843
+ 17 2884
= 2885 25
= 2884 1
+ 397 2832
+ 5 2888
+ 1344 2843
+ 17 2890
= 2891 25
= 2890 1
+ 397 2831
+ 1 2894
+ 1344 2842
+ 5 2896
= 2897 8
= 2896 1
+ 397 2830
+ 64 2900
+ 1344 2841
+ 1855 2902
= 2903 1911
= 2902 1
+ 397 2824
+ 64 2906
+ 1344 2835
+ 1855 2908
= 2909 1911
= 2908 1
+ 397 2823
+ 5 2912
+ 1344 2834
+ 17 2914
= 2915 25
= 2914 1
spec 2281 2268 2288
subst 2917 2274 1807 2292 2918
refl 2913
law 2920
subst 2916 2912 1807 2919 2921
spec 2281 2823 2288
subst 2911 2913 1808 2922 2923
refl 2907
law 2925
subst 2910 2906 1808 2924 2926
+ 1344 1911
+ 1855 2279
= 2928 2929
spec 2286 64 2287
spec 2930 2824 2931
subst 2905 2907 2072 2927 2932
refl 2901
law 2934
subst 2904 2900 2072 2933 2935
spec 2930 2830 2931
subst 2899 2901 2073 2936 2937
refl 2895
law 2939
subst 2898 2894 2073 2938 2940
+ 1344 8
+ 5 2279
= 2942 2943
spec 2286 1 2287
spec 2944 2831 2945
subst 2893 2895 2074 2941 2946
refl 2889
law 2948
subst 2892 2888 2074 2947 2949
spec 2294 2832 2298
subst 2887 2889 2097 2950 2951
subst 2887 2097 1984 2124 2952
refl 2883
law 2954
subst 2886 2882 1984 2953 2955
+ 2834 1
+ 17 2293
= 2957 2958
spec 2296 2268 2297
spec 2959 2832 2960
subst 2881 2883 2015 2956 2961
subst 2881 2015 1849 2042 2962
refl 2877
law 2964
subst 2880 2876 1849 2963 2965
+ 2835 1
+ 17 2957
= 2967 2968
spec 2296 2823 2297
spec 2969 2832 2970
subst 2875 2877 1895 2966 2971
subst 2875 1895 1814 1933 2972
refl 2871
law 2974
subst 2874 2870 1814 2973 2975
+ 2836 1
+ 5 2967
= 2977 2978
spec 22 2824 2242
spec 2979 2832 2980
subst 2869 2871 1815 2976 2981
refl 2865
law 2983
subst 2868 2864 1815 2982 2984
+ 2837 1
+ 51 2977
= 2986 2987
spec 1966 2825 1967
spec 2988 2832 2989
subst 2863 2865 1816 2985 2990
refl 2859
law 2992
subst 2862 2858 1816 2991 2993
+ 2838 1
+ 51 2986
= 2995 2996
spec 1966 2826 1967
spec 2997 2832 2998
subst 2857 2859 1817 2994 2999
refl 2853
law 3001
subst 2856 2852 1817 3000 3002
+ 2839 1
+ 51 2995
= 3004 3005
spec 1966 2827 1967
spec 3006 2832 3007
subst 2851 2853 1818 3003 3008
refl 2847
law 3010
subst 2850 2846 1818 3009 3011
+ 2840 1
+ 51 3004
= 3013 3014
spec 1966 2828 1967
spec 3015 2832 3016
subst 2845 2847 1819 3012 3017
+ 2829 1763
+ 2840 1773
= 3020 3013
= 1773 1
+ 64 64
+ 1 3023
+ 2824 3024
+ 1855 1855
+ 5 3026
+ 2835 3027
= 3028 1
+ 64 2823
+ 64 3030
+ 1 3031
+ 5 3032
+ 1855 2834
+ 1855 3034
+ 5 3035
+ 17 3036
= 3037 1
+ 5 3031
+ 1 3039
+ 17 3035
+ 5 3041
= 3042 8
= 3041 1
+ 5 3030
+ 64 3045
+ 17 3034
+ 1855 3047
= 3048 1911
spec 1915 2823 1921
refl 3046
law 3051
subst 3049 3045 2830 3050 3052
spec 1915 3030 1921
subst 3044 3046 2831 3053 3054
refl 3040
law 3056
subst 3043 3039 2831 3055 3057
spec 32 3031 1931
subst 3038 3040 2832 3058 3059
+ 2823 3024
+ 5 3061
+ 2834 3027
+ 17 3063
= 3064 25
= 3063 1
+ 64 2268
+ 64 3067
+ 1 3068
+ 5 3069
+ 1855 2270
+ 1855 3071
+ 5 3072
+ 17 3073
= 3074 1
+ 5 3068
+ 1 3076
+ 17 3072
+ 5 3078
= 3079 8
= 3078 1
+ 5 3067
+ 64 3082
+ 17 3071
+ 1855 3084
= 3085 1911
spec 1915 2268 1921
refl 3083
law 3088
subst 3086 3082 3030 3087 3089
spec 1915 3067 1921
subst 3081 3083 3031 3090 3091
refl 3077
law 3093
subst 3080 3076 3031 3092 3094
spec 32 3068 1931
subst 3075 3077 3032 3095 3096
+ 2268 3024
+ 5 3098
+ 2270 3027
+ 17 3100
= 3101 25
= 3100 1
+ 64 397
+ 64 3104
+ 1 3105
+ 5 3106
+ 1855 1344
+ 1855 3108
+ 5 3109
+ 17 3110
= 3111 1
+ 5 3105
+ 1 3113
+ 17 3109
+ 5 3115
= 3116 8
= 3115 1
+ 5 3104
+ 64 3119
+ 17 3108
+ 1855 3121
= 3122 1911
spec 1915 397 1921
refl 3120
law 3125
subst 3123 3119 3067 3124 3126
spec 1915 3104 1921
subst 3118 3120 3068 3127 3128
refl 3114
law 3130
subst 3117 3113 3068 3129 3131
spec 32 3105 1931
subst 3112 3114 3069 3132 3133
+ 397 3024
+ 5 3135
+ 1344 3027
+ 17 3137
= 3138 25
= 3137 1
+ 397 3023
+ 1 3141
+ 1344 3026
+ 5 3143
= 3144 8
= 3143 1
+ 397 64
+ 64 3147
+ 1344 1855
+ 1855 3149
= 3150 1911
= 2279 2314
spec 15 397 1290
spec 3152 64 3153
refl 3148
law 3155
subst 3151 3147 3104 3154 3156
spec 2930 64 2931
subst 3146 3148 3105 3157 3158
refl 3142
law 3160
subst 3145 3141 3105 3159 3161
spec 2944 3023 2945
subst 3140 3142 3106 3162 3163
refl 3136
law 3165
subst 3139 3135 3106 3164 3166
spec 2294 3024 2298
subst 3103 3136 3107 3167 3168
subst 3103 3107 3069 3134 3169
refl 3099
law 3171
subst 3102 3098 3069 3170 3172
spec 2959 3024 2960
subst 3066 3099 3070 3173 3174
subst 3066 3070 3032 3097 3175
refl 3062
law 3177
subst 3065 3061 3032 3176 3178
spec 2969 3024 2970
subst 3029 3062 3033 3179 3180
subst 3029 3033 2832 3060 3181
+ 2824 1762
+ 2835 1772
= 3184 2967
= 1772 1
+ 51 1828
* 1 3187
+ 51 1837
* 5 3189
= 3190 1
* 1 1828
+ 52 3192
* 5 1837
+ 2310 3194
= 3195 1
+ 1 3192
+ 5 3194
= 3198 8
* 5 25
+ 1855 59
= 3200 3201
spec 73 5 2369
spec 3202 5 3203
refl 3197
law 3205
subst 3199 3192 3023 3204 3206
+ 1 3194
= 3195 3208
refl 3193
law 3210
subst 3209 52 1 2362 3211
subst 3196 3197 3024 3207 3212
spec 2368 1828 2370
subst 3191 3193 3024 3213 3214
= 1772 59
= 1771 1
+ 1828 51
+ 1837 51
= 3219 1
+ 5 1835
spec 1944 5 1945
+ 5 2505
+ 17 2509
= 3224 25
refl 3223
law 3226
subst 3225 2505 1835 2508 3227
+ 1837 1
+ 17 25
= 3229 3230
spec 2296 5 2297
spec 3231 51 3232
subst 3220 3223 3221 3228 3233
subst 3220 3221 3187 3222 3234
+ 1 51
= 1771 3236
= 1770 1
* 2535 5
* 2535 17
= 3240 1
+ 218 218
+ 2409 2409
= 3243 1
+ 5 218
+ 17 2409
= 3246 25
refl 3245
law 3248
subst 3247 218 5 2415 3249
= 3243 2419
refl 3242
law 3252
subst 3251 218 5 2415 3253
subst 3244 3245 1828 3250 3254
spec 2714 5 2715
subst 3241 3242 1828 3255 3256
* 1 17
= 1770 3258
refl 1239
law 3260
subst 3259 216 2535 2811 3261
subst 3238 3239 1828 3257 3262
refl 1761
law 3264
subst 3237 1239 1828 3263 3265
subst 3217 3218 3187 3235 3266
refl 1762
law 3268
subst 3216 1761 3187 3267 3269
subst 3186 3188 3024 3215 3270
refl 3183
law 3272
subst 3185 1762 3024 3271 3273
+ 1 1772
= 1773 3275
= 1769 1
+ 5 1828
+ 397 3278
+ 17 1837
+ 1344 3280
= 3281 1
+ 397 1828
+ 5 3283
+ 1344 1837
+ 17 3285
= 3286 25
= 3285 1
+ 397 5
+ 5 3289
+ 1344 17
+ 17 3291
= 3292 25
spec 3152 5 3153
refl 3290
law 3295
subst 3293 3289 2268 3294 3296
spec 2281 5 2288
subst 3288 3290 2823 3297 3298
refl 3284
law 3300
subst 3287 3283 2823 3299 3301
spec 2281 1828 2288
subst 3282 3284 2824 3302 3303
= 1769 2279
= 1768 1
+ 51 2535
* 3307 5
* 3307 17
= 3309 1
+ 218 3239
+ 2409 3240
= 3312 1
+ 5 3239
+ 17 3240
= 3315 25
refl 3314
law 3317
subst 3316 3239 1828 3257 3318
+ 1 3240
= 3312 3320
refl 3311
law 3322
subst 3321 218 5 2415 3323
subst 3313 3314 3278 3319 3324
* 3307 1
+ 55 2712
= 3326 3327
spec 2447 2535 2448
spec 3328 5 3329
subst 3310 3311 3278 3325 3330
= 1768 3258
= 1758 1
+ 2535 51
+ 2535 1
+ 51 289
= 3335 3336
spec 1966 51 1967
spec 3337 51 3338
s 2535
= 1 3334
= 3334 1
+ 2535 0
s 3343
= 3344 193
add0 2535
law 3346
refl 3344
law 3348
subst 3345 3343 2535 3347 3349
addS 2535 0
law 3351
subst 3342 3344 3340 3350 3352
refl 3334
law 3354
subst 3341 3334 3340 3353 3355
= 1758 193
refl 1758
law 3358
subst 3357 216 2535 2811 3359
subst 3333 3340 3334 3356 3360
subst 3333 3334 3307 3339 3361
refl 1759
law 3363
subst 3332 1758 3307 3362 3364
subst 3306 3308 3278 3331 3365
refl 1760
law 3367
subst 3305 1759 3278 3366 3368
subst 3277 3279 2824 3304 3369
refl 1763
law 3371
subst 3276 1760 2824 3370 3372
subst 3022 3183 3025 3274 3373
subst 3022 3025 2832 3182 3374
refl 3019
law 3376
subst 3021 1763 2832 3375 3377
+ 1 1773
= 1803 3379
* 6 6
+ 3381 51
+ 1821 3382
= 1802 1
+ 51 2823
+ 51 3385
+ 2537 3386
+ 51 2834
+ 51 3388
+ 2541 3389
= 3390 1
+ 2536 3386
+ 51 3392
+ 2540 3389
+ 51 3394
= 3395 289
= 3394 1
+ 13 3386
+ 51 3398
+ 2539 3389
+ 51 3400
= 3401 289
= 3400 1
+ 51 2824
+ 51 3404
+ 1 3405
+ 51 2835
+ 51 3407
+ 5 3408
= 3409 1
+ 1 3404
+ 51 3411
+ 5 3407
+ 51 3413
= 3414 289
spec 2572 2824 2574
refl 3412
law 3417
subst 3415 3411 2826 3416 3418
spec 2572 3404 2574
subst 3410 3412 2827 3419 3420
+ 5 3386
+ 1 3422
+ 17 3389
+ 5 3424
= 3425 8
= 3424 1
+ 5 3385
+ 51 3428
+ 17 3388
+ 51 3430
= 3431 289
spec 1944 2823 1945
refl 3429
law 3434
subst 3432 3428 3404 3433 3435
spec 1944 3385 1945
subst 3427 3429 3405 3436 3437
refl 3423
law 3439
subst 3426 3422 3405 3438 3440
spec 2613 3386 2614
subst 3403 3423 3406 3441 3442
subst 3403 3406 2827 3421 3443
refl 3399
law 3445
subst 3402 3398 2827 3444 3446
spec 2623 3386 2624
subst 3397 3399 2828 3447 3448
refl 3393
law 3450
subst 3396 3392 2828 3449 3451
spec 2632 3386 2633
subst 3391 3393 2829 3452 3453
+ 2537 3382
+ 2541 1801
= 3456 2630
= 1801 1
+ 3385 51
+ 3388 51
= 3460 1
+ 2823 51
+ 51 3462
+ 2834 51
+ 51 3464
= 3465 289
= 3464 1
+ 51 2268
+ 5 3468
spec 1944 2268 1945
+ 2268 51
+ 5 3471
+ 2270 51
+ 17 3473
= 3474 25
= 3473 1
+ 51 397
+ 5 3477
spec 1944 397 1945
+ 397 51
+ 5 3480
+ 17 1345
= 3482 25
spec 3152 51 3153
refl 3481
law 3485
subst 3483 3480 3477 3484 3486
spec 2294 51 2298
subst 3476 3481 3478 3487 3488
subst 3476 3478 3468 3479 3489
refl 3472
law 3491
subst 3475 3471 3468 3490 3492
spec 2959 51 2960
subst 3467 3472 3469 3493 3494
subst 3467 3469 3385 3470 3495
refl 3463
law 3497
subst 3466 3462 3385 3496 3498
+ 3388 1
+ 51 2957
= 3500 3501
spec 1966 2823 1967
spec 3502 51 3503
subst 3461 3463 3386 3499 3504
= 1801 3236
= 1800 1
* 1835 1835
* 1844 1844
= 3509 1
+ 1835 2268
spec 1962 2268 1968
+ 1971 2301
+ 1974 2303
= 3514 1
+ 1835 2301
+ 1844 2303
= 3517 1961
refl 3516
law 3519
subst 3518 2301 2268 2330 3520
= 3514 2334
refl 3513
law 3523
subst 3522 1971 1835 2436 3524
subst 3515 3516 3511 3521 3525
* 1844 1
+ 55 70
= 3527 3528
spec 2447 5 2448
spec 3529 1835 3530
subst 3510 3513 3511 3526 3531
subst 3510 3511 3385 3512 3532
* 1835 6
* 1844 168
= 3535 3527
refl 3534
law 3537
subst 3536 6 1835 2528 3538
= 1800 2532
refl 3381
law 3541
subst 3540 6 1835 2528 3542
subst 3507 3534 3508 3539 3543
subst 3507 3508 3385 3533 3544
refl 3382
law 3546
subst 3506 3381 3385 3545 3547
subst 3458 3459 3386 3505 3548
refl 3455
law 3550
subst 3457 3382 3386 3549 3551
+ 1 1801
= 1802 3553
refl 3383
law 3555
subst 3554 1821 2537 2790 3556
subst 3384 3455 3387 3552 3557
subst 3384 3387 2829 3454 3558
+ 3383 1763
refl 3560
law 3561
subst 3380 3383 2829 3559 3562
subst 1804 3019 2833 3378 3563
subst 1804 2833 1819 3018 3564
subst 1804 1819 1823 2822 3565
subst 1794 6 127 1798 3566
subst 1777 619 252 1786 3567
mp 1765 1766 3568
intro 3569
mp 1757 1290 3570
intro 3571
gen 3572
mp 1404 1749 3573
intro 3574
dne 3575
mp 1401 1290 3576
intro 3577
gen 3578
mp 1393 1395 3579
intro 3580
dne 3581
mp 1300 1390 3582
intro 3583
intro 3584
intro 3585
intro 3586
gen 3587
gen 3588
gen 3589
gen 3590
mp 1289 1294 3591
intro 3592
imp 1235 933
all 3594
all 3595
imp 3596 1254
imp 3597 89
imp 3598 89
imp 232 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
* 112 127
s 3608
+ 3609 1
= 3610 1240
imp 3611 89
all 3612
imp 3613 89
+ 1245 3608
= 17 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
imp 3614 3620
imp 3621 89
imp 3622 89
imp 3596 3623
imp 3624 89
imp 3625 89
imp 232 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 960 3634
spec 887 1 1290
spec 886 0 3636
spec 3635 51 3637
spec 287 1 1290
mp 287 3638 3639
subst 3607 55 1 2673 3640
gen 3641
mp 1266 3593 3642
intro 3643
= 311 5
imp 3645 89
all 3646
imp 3647 89
imp 192 121
imp 3648 3649
spec 916 5 1290
spec 3650 1 3651
= 1443 127
imp 3653 89
all 3654
imp 3655 89
= 1409 1595
imp 3657 89
all 3658
imp 3659 89
+ 1600 252
= 17 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3660 3666
imp 3667 89
imp 3668 89
imp 1593 3669
imp 3670 89
imp 3671 89
imp 232 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 1161 1559
all 3681
all 3682
imp 3683 1523
imp 3684 89
imp 3685 89
imp 232 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 3648
imp 3680 3695
imp 3656 3696
+ 569 1
= 3698 252
imp 3699 89
all 3700
imp 3701 89
= 169 1543
imp 3703 89
all 3704
imp 3705 89
imp 3706 1646
all 3707
all 3708
s 747
* 3710 5
s 3711
= 619 3712
imp 3713 89
all 3714
imp 3715 89
* 1 3712
+ 3717 127
= 17 3718
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 3716 3723
imp 3724 89
imp 3725 89
imp 3709 3726
imp 3727 89
imp 3728 89
imp 232 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 1590 1646
all 3738
all 3739
imp 3740 1609
imp 3741 89
imp 3742 89
imp 232 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 913
imp 3737 3752
imp 3702 3753
all 3754
+ 576 1
= 3756 112
imp 3757 89
all 3758
imp 3759 89
= 169 1630
imp 3761 89
all 3762
imp 3763 89
imp 3764 1701
all 3765
all 3766
s 780
* 3768 5
s 3769
= 619 3770
imp 3771 89
all 3772
imp 3773 89
* 1 3770
+ 3775 127
= 17 3776
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
imp 3774 3781
imp 3782 89
imp 3783 89
imp 3767 3784
imp 3785 89
imp 3786 89
imp 232 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 1729 913
imp 3795 3796
imp 3760 3797
all 3798
all 3799
v n13
* 5 3801
s 3802
+ 3803 1
= 3804 258
imp 3805 89
all 3806
imp 3807 89
+ 263 3802
= 127 3809
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
imp 3808 3814
imp 3815 89
imp 251 3816
imp 1161 3817
all 3818
all 3819
imp 3820 1180
imp 3821 89
imp 3822 89
imp 232 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 992 3817
all 3832
all 3833
imp 3834 1027
imp 3835 89
imp 3836 89
imp 232 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 913
imp 3831 3846
imp 132 3847
all 3848
all 3849
all 3850
spec 1212 127 1290
spec 3851 112 3852
spec 3800 17 3853
spec 3755 5 3854
spec 3697 1 3855
mp 132 3856 1290
mp 1191 3857 1290
mp 1205 3858 1290
mp 913 3652 3859
= 0 1
imp 3861 89
imp 302 3862
spec 189 0 1290
spec 3863 1 3864
imp 3694 302
imp 740 1646
all 3867
all 3868
imp 3869 834
imp 3870 89
imp 3871 89
imp 232 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 302
all 3881
spec 1217 127 1290
mp 1222 3883 1290
spec 3882 17 3884
spec 3866 1 3885
mp 1205 3886 1290
mp 302 3865 3887
= 1 5
refl 1
law 3890
subst 3889 1 0 1290 3891
mp 3861 3888 3892
intro 3893
mp 192 3860 3894
intro 3895
intro 3896
intro 3897
intro 3898
gen 3899
gen 3900
gen 3901
gen 3902
gen 3903
mp 1231 3644 3904
intro 3905
imp 988 302
all 3907
imp 1215 3908
all 3909
imp 960 302
all 3911
ind 1215
imp 236 830
all 3914
all 3915
imp 3916 949
imp 3917 89
imp 3918 89
imp 232 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 961
spec 963 5 1290
spec 3928 1 3929
mp 960 3930 1290
subst 3889 1 51 3931 3891
spec 92 51 1290
subst 302 51 1 3932 3933
intro 3934
gen 3935
mp 3912 3913 3936
= 169 1485
imp 3938 89
all 3939
imp 3940 89
imp 3941 1008
all 3942
all 3943
s 620
* 3945 5
s 3946
= 722 3947
imp 3948 89
all 3949
imp 3950 89
* 1 3947
+ 3952 112
= 17 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3951 3958
imp 3959 89
imp 3960 89
imp 3944 3961
imp 3962 89
imp 3963 89
imp 232 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
* 1 127
= 5 3973
imp 3974 89
imp 1534 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3972 3980
imp 850 1096
all 3982
all 3983
imp 3984 977
imp 3985 89
imp 3986 89
imp 232 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 992 1559
all 3996
all 3997
imp 3998 1027
imp 3999 89
imp 4000 89
imp 232 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
* 1 252
= 5 4010
imp 4011 89
imp 4009 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 3995 4017
all 4018
spec 1049 17 1290
spec 4019 5 4020
spec 3981 1 4021
mp 988 4022 1290
= 1 17
mp 1040 1290 1290
intro 4025
intro 4026
mp 1042 1290 4027
intro 4028
dne 4029
refl 5
law 4031
subst 4024 5 1039 4030 4032
spec 309 1 1290
spec 308 112 4034
imp 1534 302
spec 4036 1 1290
mp 1038 1290 1290
intro 4038
intro 4039
mp 1042 1290 4040
intro 4041
dne 4042
mp 1038 4037 4043
mp 302 4035 4044
mp 417 4045 1290
subst 302 1039 5 4033 4046
mp 298 1290 4047
intro 4048
gen 4049
mp 1045 4023 4050
intro 4051
dne 4052
intro 4053
gen 4054
intro 4055
gen 4056
mp 3910 3937 4057
intro 4058
gen 4059
mp 1218 3906 4060
intro 4061
imp 3880 89
all 4063
imp 740 1701
all 4065
all 4066
imp 4067 834
imp 4068 89
imp 4069 89
imp 232 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
spec 892 252 1290
spec 4081 1 4082
* 127 1
= 4084 112
imp 4085 89
all 4086
imp 4087 89
* 252 1
= 4089 5
imp 4090 89
all 4091
imp 4092 89
imp 3740 3669
imp 4094 89
imp 4095 89
imp 232 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
* 569 112
s 4105
+ 4106 1
= 4107 1595
imp 4108 89
all 4109
imp 4110 89
+ 1600 4105
= 17 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4111 4117
imp 4118 89
imp 4119 89
imp 3740 4120
imp 4121 89
imp 4122 89
imp 232 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 3706 1701
all 4132
all 4133
* 576 127
s 4135
+ 4136 1
= 4137 3712
imp 4138 89
all 4139
imp 4140 89
+ 3717 4135
= 17 4142
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
imp 4141 4147
imp 4148 89
imp 4149 89
imp 4134 4150
imp 4151 89
imp 4152 89
imp 232 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
= 722 3712
imp 4162 89
all 4163
imp 4164 89
+ 3717 112
= 17 4166
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 4165 4171
imp 4172 89
imp 4173 89
imp 4134 4174
imp 4175 89
imp 4176 89
imp 232 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
* 127 5
= 4186 1
imp 4185 4187
imp 4161 4188
imp 3764 3817
all 4190
all 4191
imp 4192 3784
imp 4193 89
imp 4194 89
imp 232 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
= 722 3770
imp 4204 89
all 4205
imp 4206 89
+ 3775 112
= 17 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 4207 4213
imp 4214 89
imp 4215 89
imp 4192 4216
imp 4217 89
imp 4218 89
imp 232 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 104
imp 4203 4228
all 4229
v n14
* 5 4231
s 4232
+ 4233 1
= 4234 258
imp 4235 89
all 4236
imp 4237 89
+ 263 4232
= 127 4239
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 4238 4244
imp 4245 89
imp 251 4246
imp 992 4247
all 4248
all 4249
imp 4250 1063
imp 4251 89
imp 4252 89
imp 232 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4250 1027
imp 4262 89
imp 4263 89
imp 232 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 104
imp 4261 4273
all 4274
all 4275
spec 1079 569 1290
spec 4276 127 4277
spec 4230 311 4278
spec 4189 17 4279
imp 568 1701
all 4281
all 4282
* 356 5
s 4284
= 4137 4285
imp 4286 89
all 4287
imp 4288 89
* 1 4285
+ 4290 4135
= 17 4291
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 4289 4296
imp 4297 89
imp 4298 89
imp 4283 4299
imp 4300 89
imp 4301 89
imp 232 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
+ 1630 576
= 169 4311
imp 4312 89
all 4313
imp 4314 89
imp 4315 1701
all 4316
all 4317
* 576 112
s 4319
+ 4320 1
+ 780 252
s 4322
* 4323 5
s 4324
= 4321 4325
imp 4326 89
all 4327
imp 4328 89
* 1 4325
+ 4330 4319
= 17 4331
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 4329 4336
imp 4337 89
imp 4338 89
imp 4318 4339
imp 4340 89
imp 4341 89
imp 232 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 1729 4350
imp 740 3817
all 4352
all 4353
imp 4354 834
imp 4355 89
imp 4356 89
imp 232 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
+ 1685 569
= 169 4366
imp 4367 89
all 4368
imp 4369 89
imp 4370 3817
all 4371
all 4372
* 747 112
s 4374
+ 4375 1
+ 1543 127
s 4377
* 4378 5
s 4379
= 4376 4380
imp 4381 89
all 4382
imp 4383 89
* 1 4380
+ 4385 4374
= 17 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
imp 4384 4391
imp 4392 89
imp 4393 89
imp 4373 4394
imp 4395 89
imp 4396 89
imp 232 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4365 4405
all 4406
= 1424 3712
imp 4408 89
all 4409
imp 4410 89
+ 3717 569
= 17 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 4411 4417
imp 4418 89
imp 4419 89
imp 3709 4420
imp 4421 89
imp 4422 89
imp 232 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 3767 4216
imp 4432 89
imp 4433 89
imp 232 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 740 4247
all 4443
all 4444
imp 4445 834
imp 4446 89
imp 4447 89
imp 232 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
+ 3801 569
= 169 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 4247
all 4462
all 4463
+ 1630 127
s 4465
* 4466 5
s 4467
= 1121 4468
imp 4469 89
all 4470
imp 4471 89
* 1 4468
+ 4473 1119
= 17 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 4472 4479
imp 4480 89
imp 4481 89
imp 4464 4482
imp 4483 89
imp 4484 89
imp 232 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4456 4493
all 4494
all 4495
imp 4442 4496
v n15
* 5 4498
s 4499
+ 4500 1
= 4501 258
imp 4502 89
all 4503
imp 4504 89
+ 263 4499
= 127 4506
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 4505 4511
imp 4512 89
imp 251 4513
imp 740 4514
all 4515
all 4516
imp 4517 834
imp 4518 89
imp 4519 89
imp 232 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 1115 4514
all 4529
all 4530
imp 4531 1139
imp 4532 89
imp 4533 89
imp 232 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4528 4542
all 4543
all 4544
imp 4365 4545
all 4546
spec 1156 569 1290
spec 4547 252 4548
spec 4497 112 4549
mp 4431 4550 1290
spec 4407 5 4551
spec 4351 1 4552
mp 3880 4553 1290
subst 4310 532 127 1290 4554
mp 4131 4280 4555
mp 4104 4556 1290
= 311 311
= 4084 4186
imp 4559 89
spec 4560 1 1290
refl 311
law 4562
mp 4558 4561 4563
intro 4564
subst 4093 311 17 4557 4565
mp 4088 1290 4566
intro 4567
gen 4568
mp 4064 4083 4569
intro 4570
dne 4571
mp 315 1290 4572
intro 4573
gen 4574
mp 131 1290 4575
intro 4576
dne 4577
intro 4578
intro 4579
intro 4580
gen 4581
gen 4582
gen 4583
gen 4584
gen 4585
mp 1213 4062 4586
intro 4587
+ 747 846
= 169 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 1096
all 4594
all 4595
+ 569 618
s 4597
* 4598 5
s 4599
= 1121 4600
imp 4601 89
all 4602
imp 4603 89
* 1 4600
+ 4605 1119
= 17 4606
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 4604 4611
imp 4612 89
imp 4613 89
imp 4596 4614
imp 4615 89
imp 4616 89
imp 232 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 3995 4625
all 4626
imp 1152 4627
all 4628
imp 236 1008
all 4630
all 4631
imp 4632 949
imp 4633 89
imp 4634 89
imp 232 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
+ 576 0
= 169 4644
imp 4645 89
all 4646
imp 4647 89
imp 4648 1008
all 4649
all 4650
* 127 112
s 4652
+ 4653 1
+ 252 0
s 4655
* 4656 5
s 4657
= 4654 4658
imp 4659 89
all 4660
imp 4661 89
* 1 4658
+ 4663 4652
= 17 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 4662 4669
imp 4670 89
imp 4671 89
imp 4651 4672
imp 4673 89
imp 4674 89
imp 232 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4643 4683
all 4684
ind 1152
+ 747 0
= 169 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 1096
all 4692
all 4693
+ 569 0
s 4695
* 4696 5
s 4697
= 722 4698
imp 4699 89
all 4700
imp 4701 89
* 1 4698
+ 4703 112
= 17 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
imp 4702 4709
imp 4710 89
imp 4711 89
imp 4694 4712
imp 4713 89
imp 4714 89
imp 232 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
= 1 69
= 70 17
imp 236 1096
all 4726
all 4727
imp 4728 949
imp 4729 89
imp 4730 89
imp 232 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 961
spec 963 112 1290
spec 4740 1 4741
mp 4643 4742 1290
subst 3889 1 51 4743 3891
subst 4725 51 1 4744 2316
refl 59
law 4746
subst 4724 59 5 4745 4747
imp 568 1096
all 4749
all 4750
= 1409 4285
imp 4752 89
all 4753
imp 4754 89
+ 4290 252
= 17 4756
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 4755 4761
imp 4762 89
imp 4763 89
imp 4751 4764
imp 4765 89
imp 4766 89
imp 232 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
+ 112 0
= 1 4776
add0 17
law 4778
refl 2514
law 4780
subst 4777 2514 17 4779 4781
subst 4775 17 2514 4782 1290
subst 4723 5 59 4748 4783
intro 4784
gen 4785
mp 4685 4686 4786
imp 3941 1559
all 4788
all 4789
imp 4790 3961
imp 4791 89
imp 4792 89
imp 232 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 1161 1646
all 4802
all 4803
imp 4804 1523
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
* 1 569
= 5 4816
imp 4817 89
imp 4815 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4801 4823
imp 850 1646
all 4825
all 4826
imp 4827 977
imp 4828 89
imp 4829 89
imp 232 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
* 1 576
= 5 4839
imp 4840 89
imp 1729 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4838 4846
all 4847
spec 1049 127 1290
spec 4848 5 4849
spec 4824 1 4850
mp 3995 4851 1290
+ 780 1485
= 169 4853
imp 4854 89
all 4855
imp 4856 89
imp 4857 1559
all 4858
all 4859
* 569 127
s 4861
+ 4862 1
+ 576 620
s 4864
* 4865 5
s 4866
= 4863 4867
imp 4868 89
all 4869
imp 4870 89
* 1 4867
+ 4872 4861
= 17 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4871 4878
imp 4879 89
imp 4880 89
imp 4860 4881
imp 4882 89
imp 4883 89
imp 232 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
+ 1543 3710
= 169 4893
imp 4894 89
all 4895
imp 4896 89
imp 4897 1646
all 4898
all 4899
s 4589
* 4901 5
s 4902
= 722 4903
imp 4904 89
all 4905
imp 4906 89
* 1 4903
+ 4908 112
= 17 4909
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 4907 4914
imp 4915 89
imp 4916 89
imp 4900 4917
imp 4918 89
imp 4919 89
imp 232 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
* 311 252
* 4186 569
= 4930 1
* 112 4010
* 127 918
= 4933 4084
subst 4024 5 4010 1290 4032
refl 4932
law 4936
subst 4934 4010 5 4935 4937
* 1 854
= 1 4933
= 4933 1
* 1039 252
* 5 127
* 4943 1
* 5 4084
= 4944 4945
spec 86 1 1290
spec 85 112 4947
spec 4946 252 4948
= 4930 4816
= 4084 3973
spec 66 112 1290
spec 4951 1 4952
refl 4929
law 4954
subst 4950 311 1039 4953 4955
= 1 4930
* 4186 1
* 127 59
= 4958 4959
* 252 5
* 4961 1
* 252 59
= 4962 4963
all 4964
spec 86 112 1290
spec 4965 1 4966
spec 4960 252 4967
subst 4957 4929 4932 4968 4955
subst 4941 4929 4942 4956 4969
subst 4941 4942 4939 4949 4970
subst 4940 4932 4939 4971 4937
subst 4931 4942 4939 4949 4956
subst 4931 4939 4932 4972 4973
subst 4931 4932 148 4938 4974
imp 568 1646
all 4976
all 4977
* 4135 780
s 4979
+ 4980 1
= 4981 4285
imp 4982 89
all 4983
imp 4984 89
+ 4290 4979
= 17 4986
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
imp 4985 4991
imp 4992 89
imp 4993 89
imp 4978 4994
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
+ 127 168
+ 252 112
s 5007
= 5008 1
+ 17 127
+ 51 5010
+ 252 356
= 1 5012
= 5012 1
+ 127 1844
+ 51 112
+ 252 5016
= 5017 1
+ 51 133
+ 51 5007
= 5020 289
+ 1 252
= 1443 5022
spec 15 127 1290
spec 5023 17 5024
refl 5019
law 5026
subst 5021 133 5010 5025 5027
+ 252 289
+ 51 1443
= 5029 5030
+ 569 8
+ 5 3698
= 5032 5033
all 5034
spec 34 127 1290
spec 5035 51 5036
spec 5031 17 5037
subst 5018 5019 5011 5028 5038
= 5012 1443
= 356 1
+ 1 112
= 113 5042
spec 15 17 1290
spec 5043 51 5044
+ 112 51
= 1 5046
= 5046 1
s 4776
= 5049 193
refl 2515
law 5051
subst 5050 2514 17 4779 5052
addS 17 0
law 5054
subst 5048 2515 168 5053 5055
refl 2509
law 5057
subst 5047 2509 168 5056 5058
subst 5041 2509 1844 5045 5059
refl 5006
law 5061
subst 5040 168 1844 5060 5062
subst 5014 5015 5011 5039 5063
subst 5013 5006 5011 5064 5062
+ 5010 51
+ 112 252
+ 5067 51
= 5068 1
+ 51 127
+ 17 5070
+ 112 289
+ 51 113
= 5072 5073
+ 127 8
+ 5 128
= 5075 5076
all 5077
spec 34 17 1290
spec 5078 51 5079
spec 5074 127 5080
+ 127 51
+ 17 5082
+ 252 51
+ 112 5084
= 5085 113
spec 5023 51 5024
refl 5083
law 5088
subst 5086 5082 5070 5087 5089
+ 5067 1
+ 112 1443
= 5091 5092
+ 127 5
+ 5094 1
= 5095 5075
all 5096
spec 23 17 1290
spec 5097 127 5098
spec 5093 51 5099
subst 5069 5083 5071 5090 5100
subst 5069 5071 5011 5081 5101
s 5010
= 1 5068
+ 5010 0
s 5105
+ 5067 0
s 5107
= 5108 193
add0 5010
law 5110
refl 5106
law 5112
subst 5109 5105 5010 5111 5113
addS 5010 0
law 5115
subst 5069 5106 5103 5114 5116
refl 5066
law 5118
subst 5104 5066 5103 5117 5119
= 5008 193
refl 898
law 5122
subst 5121 133 5010 5025 5123
subst 5009 5103 5066 5120 5124
subst 5009 5066 5011 5102 5125
subst 5009 5011 5006 5065 5126
+ 780 576
= 169 5128
imp 5129 89
all 5130
imp 5131 89
imp 5132 1559
all 5133
all 5134
+ 576 252
s 5136
* 5137 5
s 5138
= 4107 5139
imp 5140 89
all 5141
imp 5142 89
* 1 5139
+ 5144 4105
= 17 5145
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
imp 5143 5150
imp 5151 89
imp 5152 89
imp 5135 5153
imp 5154 89
imp 5155 89
imp 232 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
+ 1543 747
= 169 5165
imp 5166 89
all 5167
imp 5168 89
imp 5169 1646
all 5170
all 5171
s 1111
* 5173 5
s 5174
= 722 5175
imp 5176 89
all 5177
imp 5178 89
* 1 5175
+ 5180 112
= 17 5181
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 5179 5186
imp 5187 89
imp 5188 89
imp 5172 5189
imp 5190 89
imp 5191 89
imp 232 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
s 5165
= 169 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 1646
all 5206
all 5207
* 112 780
s 5209
+ 5210 1
s 5173
* 5212 5
s 5213
= 5211 5214
imp 5215 89
all 5216
imp 5217 89
* 1 5214
+ 5219 5209
= 17 5220
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 5218 5225
imp 5226 89
imp 5227 89
imp 5208 5228
imp 5229 89
imp 5230 89
imp 232 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5200 5239
imp 850 1701
all 5241
all 5242
* 112 1543
s 5244
+ 5245 1
= 5246 859
imp 5247 89
all 5248
imp 5249 89
+ 864 5244
= 17 5251
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
imp 5250 5256
imp 5257 89
imp 5258 89
imp 5243 5259
imp 5260 89
imp 5261 89
imp 232 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 4078 5270
all 5271
spec 887 252 1290
spec 5272 133 5273
spec 5240 311 5274
= 4321 5175
imp 5276 89
all 5277
imp 5278 89
+ 5180 4319
= 17 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5279 5285
imp 5286 89
imp 5287 89
imp 5172 5288
imp 5289 89
imp 5290 89
imp 232 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 4815 5299
spec 5300 1 1290
mp 4009 5301 1290
mp 5164 5275 5302
subst 5005 898 5006 5127 5303
subst 4928 4929 148 4975 5304
intro 5305
mp 4011 1290 1290
intro 5307
intro 5308
mp 4013 1290 5309
intro 5310
dne 5311
mp 4011 5306 5312
intro 5313
mp 4009 1290 1290
intro 5315
intro 5316
mp 4013 1290 5317
intro 5318
dne 5319
mp 4009 5314 5320
intro 5321
mp 4014 5322 1290
mp 4892 1290 5323
intro 5324
gen 5325
mp 4016 4852 5326
intro 5327
dne 5328
intro 5329
gen 5330
intro 5331
gen 5332
mp 4629 4787 5333
intro 5334
gen 5335
gen 5336
gen 5337
mp 1157 4588 5338
intro 5339
= 619 3947
imp 5341 89
all 5342
imp 5343 89
+ 3952 127
= 17 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 5344 5350
imp 5351 89
imp 5352 89
imp 3944 5353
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
imp 3972 104
imp 5364 5365
all 5366
all 5367
imp 1078 5368
all 5369
= 619 219
imp 5371 89
all 5372
imp 5373 89
+ 224 127
= 17 5375
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
imp 5374 5380
imp 5381 89
imp 5382 89
imp 3916 5383
imp 5384 89
imp 5385 89
imp 232 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 3927 104
imp 5394 5395
all 5396
all 5397
ind 1078
= 17 1
imp 4643 961
spec 963 17 1290
spec 5401 1 5402
mp 3927 5403 1290
subst 3889 1 51 5404 3891
spec 5401 5 5402
mp 5394 5406 1290
subst 5400 51 1 5405 5407
intro 5408
intro 5409
gen 5410
gen 5411
mp 5398 5399 5412
= 17 3973
imp 5414 89
imp 1534 5415
imp 5416 89
imp 5417 89
all 5418
= 169 3710
imp 5420 89
all 5421
imp 5422 89
imp 5423 1096
all 5424
all 5425
s 846
* 5427 5
s 5428
= 722 5429
imp 5430 89
all 5431
imp 5432 89
* 1 5429
+ 5434 112
= 17 5435
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 5433 5440
imp 5441 89
imp 5442 89
imp 5426 5443
imp 5444 89
imp 5445 89
imp 232 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 1620 4012
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5454 5459
imp 850 1559
all 5461
all 5462
imp 5463 977
imp 5464 89
imp 5465 89
imp 232 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 1674 4818
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5474 5479
all 5480
spec 1049 112 1290
spec 5481 17 5482
spec 5460 5 5483
mp 5364 5484 1290
= 17 4010
imp 5486 89
imp 1620 5487
imp 5488 89
imp 5489 89
all 5490
= 619 5429
imp 5492 89
all 5493
imp 5494 89
+ 5434 127
= 17 5496
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
imp 5495 5501
imp 5502 89
imp 5503 89
imp 5426 5504
imp 5505 89
imp 5506 89
imp 232 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
= 169 3768
imp 5516 89
all 5517
imp 5518 89
imp 5519 1559
all 5520
all 5521
s 1485
* 5523 5
s 5524
= 722 5525
imp 5526 89
all 5527
imp 5528 89
* 1 5525
+ 5530 112
= 17 5531
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 5529 5536
imp 5537 89
imp 5538 89
imp 5522 5539
imp 5540 89
imp 5541 89
imp 232 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 3709 4174
imp 5551 89
imp 5552 89
imp 232 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 5561 4818
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5550 5566
spec 4848 112 4849
spec 5567 5 5568
mp 5515 5569 1290
= 112 17
= 127 1
* 17 569
= 5573 1
= 1 112
mp 5486 1290 1290
intro 5576
intro 5577
mp 5488 1290 5578
intro 5579
dne 5580
refl 17
law 5582
subst 5575 17 4010 5581 5583
= 5573 4816
= 619 1595
imp 5586 89
all 5587
imp 5588 89
+ 1600 127
= 17 5590
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
imp 5589 5595
imp 5596 89
imp 5597 89
imp 1593 5598
imp 5599 89
imp 5600 89
imp 232 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
= 1409 3712
imp 5610 89
all 5611
imp 5612 89
+ 3717 252
= 17 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5613 5619
imp 5620 89
imp 5621 89
imp 3709 5622
imp 5623 89
imp 5624 89
imp 232 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5561 5400
imp 5633 5634
imp 4442 104
imp 3795 5636
all 5637
spec 5638 5 1290
spec 5635 1 5639
= 112 253
imp 5641 89
imp 5609 5642
mp 5609 1290 1290
intro 5644
intro 5645
mp 5643 1290 5646
intro 5647
dne 5648
mp 5609 5640 5649
mp 1620 1290 1290
intro 5651
intro 5652
mp 5488 1290 5653
intro 5654
dne 5655
mp 1620 5650 5656
refl 253
law 5658
subst 5585 5 1 5657 5659
subst 5574 4010 17 5584 5660
mp 5641 1290 1290
intro 5662
intro 5663
mp 5643 1290 5664
intro 5665
dne 5666
subst 5572 253 17 5661 5667
mp 5571 1290 5668
intro 5669
gen 5670
mp 5491 5570 5671
intro 5672
dne 5673
mp 37 1290 5674
intro 5675
gen 5676
mp 5419 5485 5677
intro 5678
dne 5679
intro 5680
intro 5681
gen 5682
gen 5683
intro 5684
gen 5685
mp 5370 5413 5686
gen 5687
mp 1080 5340 5688
intro 5689
imp 5419 89
= 112 4010
imp 5692 89
imp 1620 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
* 620 17
s 5699
= 7 5700
imp 5701 89
all 5702
imp 5703 89
* 1 5700
+ 5705 5
= 112 5706
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
imp 5704 5711
imp 5712 89
imp 5713 89
all 5714
= 252 244
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 242 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
all 5725
spec 393 5 1290
spec 5726 1 5727
spec 391 112 5728
= 127 4816
imp 5730 89
imp 5561 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
spec 5734 1 1290
= 127 225
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 223 5742
imp 5743 89
= 569 244
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 242 5749
imp 5750 89
= 569 1088
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 1087 5756
imp 5757 89
imp 5751 5758
imp 1161 5759
all 5760
all 5761
= 169 1166
imp 5763 89
all 5764
imp 5765 89
+ 1171 17
= 127 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 5766 5772
imp 5773 89
imp 5774 89
imp 5762 5775
imp 5776 89
imp 5777 89
imp 5744 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
spec 1618 17 1290
s 2409
= 217 5785
imp 5786 89
all 5787
imp 5788 89
* 1 5785
+ 5790 51
= 112 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 5789 5796
imp 5797 89
* 256 127
s 5799
= 995 5800
imp 5801 89
all 5802
imp 5803 89
* 1 5800
+ 5805 993
= 252 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
imp 5804 5811
imp 5812 89
imp 804 5813
imp 992 5814
all 5815
all 5816
imp 5817 5714
imp 5818 89
imp 5819 89
imp 5798 5820
imp 5821 89
spec 5781 5 1290
mp 5798 1290 1290
= 722 3710
imp 5825 89
all 5826
imp 5827 89
= 7 441
imp 5829 89
all 5830
imp 5831 89
* 1 441
+ 5833 5
= 569 5834
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 5832 5839
imp 5840 89
s 356
* 5842 252
s 5843
= 1083 5844
imp 5845 89
all 5846
imp 5847 89
* 1 5844
+ 5849 1081
= 569 5850
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
imp 5848 5855
imp 5856 89
imp 5841 5857
imp 5828 5858
* 256 569
s 5860
= 1546 5861
imp 5862 89
all 5863
imp 5864 89
* 1 5861
+ 5866 1544
= 576 5867
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
imp 5865 5872
imp 5873 89
imp 585 5874
imp 5519 5875
all 5876
spec 5877 5 1290
spec 5859 1 5878
= 3756 1485
imp 5880 89
all 5881
imp 5882 89
= 722 747
imp 5884 89
all 5885
imp 5886 89
+ 747 1
= 5888 5
imp 5889 89
all 5890
imp 5891 89
imp 5892 1417
imp 5887 5893
= 619 17
imp 5895 89
all 5896
imp 5897 89
= 619 5
imp 5899 89
all 5900
imp 5901 89
imp 108 5902
imp 5898 5903
all 5904
spec 125 6 1290
spec 5905 569 5906
spec 5894 846 5907
mp 992 5908 1290
spec 102 569 1290
mp 5883 5909 5910
mp 3941 5879 5911
mp 804 5912 1290
intro 5913
intro 5914
gen 5915
gen 5916
mp 5817 1290 5917
mp 5713 5918 1290
intro 5919
mp 5819 5824 5920
intro 5921
mp 5822 5823 5922
intro 5923
mp 5783 5784 5924
intro 5925
mp 1620 1290 5926
* 3945 17
s 5928
= 920 5929
imp 5930 89
all 5931
imp 5932 89
* 1 5929
+ 5934 918
= 112 5935
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
imp 5933 5940
imp 5941 89
= 619 5929
imp 5943 89
all 5944
imp 5945 89
+ 5934 127
= 112 5947
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
imp 5946 5952
imp 5953 89
* 5427 112
s 5955
= 1409 5956
imp 5957 89
all 5958
imp 5959 89
* 1 5956
+ 5961 252
= 127 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 5960 5967
imp 5968 89
= 7 5956
imp 5970 89
all 5971
imp 5972 89
+ 5961 5
= 127 5974
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
imp 5973 5979
imp 5980 89
imp 5981 5572
imp 5969 5982
* 5523 127
s 5984
= 169 5985
imp 5986 89
all 5987
imp 5988 89
* 1 5985
+ 5990 17
= 252 5991
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
imp 5989 5996
imp 5997 89
= 7 5985
imp 5999 89
all 6000
imp 6001 89
+ 5990 5
= 252 6003
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6002 6008
imp 6009 89
imp 6010 104
imp 5998 6011
all 6012
= 169 441
imp 6014 89
all 6015
imp 6016 89
+ 5833 17
= 569 6018
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 6017 6023
imp 6024 89
imp 5841 104
imp 6025 6026
all 6027
all 6028
= 576 519
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 517 6034
imp 6035 89
= 576 674
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 673 6041
imp 6042 89
imp 6043 104
imp 6036 6044
all 6045
all 6046
all 6047
spec 687 17 1290
spec 6048 5 6049
spec 6029 618 6050
spec 6013 112 6051
spec 5983 4010 6052
mp 5954 6053 1290
= 1409 620
imp 6055 89
all 6056
imp 6057 89
= 1424 846
imp 6059 89
all 6060
imp 6061 89
* 846 112
s 6063
= 7 6064
imp 6065 89
all 6066
imp 6067 89
* 1 6064
+ 6069 5
= 127 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 6068 6075
imp 6076 89
= 817 5956
imp 6078 89
all 6079
imp 6080 89
+ 5961 815
= 127 6082
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 6081 6087
imp 6088 89
imp 6077 6089
imp 6062 6090
imp 3941 5814
all 6092
spec 6093 127 1290
spec 6091 1 6094
spec 92 618 1290
mp 6058 6095 6096
mp 5713 6097 1290
mp 5942 6054 6098
mp 5692 5927 6099
intro 6100
mp 5695 5737 6101
intro 6102
mp 5736 1290 6103
intro 6104
gen 6105
mp 5715 5729 6106
intro 6107
dne 6108
intro 6109
mp 976 1290 1290
intro 6111
intro 6112
mp 978 1290 6113
intro 6114
dne 6115
mp 976 6110 6116
intro 6117
mp 853 1290 1290
intro 6119
intro 6120
mp 978 1290 6121
intro 6122
dne 6123
mp 853 6118 6124
intro 6125
mp 979 1290 1290
intro 6127
intro 6128
mp 981 1290 6129
intro 6130
dne 6131
mp 979 6126 6132
intro 6133
mp 232 1290 1290
intro 6135
intro 6136
mp 981 1290 6137
intro 6138
dne 6139
mp 232 6134 6140
intro 6141
mp 982 6142 1290
mp 5698 1290 6143
intro 6144
gen 6145
mp 984 1290 6146
intro 6147
dne 6148
mp 5691 1290 6149
intro 6150
gen 6151
mp 987 1290 6152
intro 6153
dne 6154
intro 6155
gen 6156
gen 6157
gen 6158
mp 1050 5690 6159
intro 6160
= 5 51
= 17 51
= 619 5785
imp 6164 89
all 6165
imp 6166 89
+ 5790 127
= 112 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6167 6173
imp 6174 89
= 7 5785
imp 6176 89
all 6177
imp 6178 89
+ 5790 5
= 112 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6179 6185
imp 6186 89
= 112 1
imp 6187 6188
imp 6175 6189
* 51 112
s 6191
= 169 6192
imp 6193 89
all 6194
imp 6195 89
* 1 6192
+ 6197 17
= 127 6198
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
imp 6196 6203
imp 6204 89
= 7 6192
imp 6206 89
all 6207
imp 6208 89
+ 6197 5
= 127 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
imp 6209 6215
imp 6216 89
imp 6217 104
imp 6205 6218
all 6219
= 569 519
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
imp 517 6225
imp 6226 89
= 569 674
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 673 6232
imp 6233 89
imp 6234 104
imp 6227 6235
all 6236
all 6237
all 6238
spec 687 5 1290
spec 6239 1 6240
spec 685 0 6241
spec 6220 17 6242
spec 6190 51 6243
mp 948 6244 1290
mp 232 6245 1290
intro 6246
mp 948 1290 1290
intro 6248
intro 6249
mp 950 1290 6250
intro 6251
dne 6252
mp 948 6247 6253
intro 6254
mp 936 1290 1290
intro 6256
intro 6257
mp 950 1290 6258
intro 6259
dne 6260
mp 936 6255 6261
intro 6262
mp 951 1290 1290
intro 6264
intro 6265
mp 953 1290 6266
intro 6267
dne 6268
mp 951 6263 6269
intro 6270
mp 953 1290 6137
intro 6272
dne 6273
mp 232 6271 6274
intro 6275
mp 954 6276 1290
mp 6163 1290 6277
intro 6278
gen 6279
mp 956 1290 6280
intro 6281
dne 6282
mp 6162 1290 6283
intro 6284
gen 6285
mp 959 1290 6286
intro 6287
dne 6288
intro 6289
gen 6290
gen 6291
mp 964 6161 6292
intro 6293
+ 148 1
= 6295 17
imp 6296 89
all 6297
imp 6298 89
= 113 148
imp 6300 89
all 6301
imp 6302 89
= 128 146
imp 6304 89
all 6305
imp 6306 89
= 147 5
imp 6308 89
all 6309
imp 6310 89
imp 6311 692
imp 6307 6312
= 1443 17
imp 6314 89
all 6315
imp 6316 89
imp 108 1447
imp 6317 6318
all 6319
spec 125 17 1290
spec 6320 70 6321
spec 6313 5 6322
= 128 4186
imp 6324 89
all 6325
imp 6326 89
imp 302 6327
spec 332 17 1290
spec 6328 1 6329
imp 3862 302
imp 97 6331
spec 210 0 1290
spec 6332 1 6333
spec 97 1 1290
mp 97 6334 6335
refl 0
law 6337
subst 191 0 1 1290 6338
mp 191 1290 6339
intro 6340
mp 3862 6336 6341
mp 302 6330 6342
mp 6303 6323 6343
= 148 1
imp 6345 6311
spec 110 70 1290
spec 6346 5 6347
mp 910 6348 1290
mp 6299 6344 6349
intro 6350
= 5 0
* 17 0
mul0 17
law 6354
= 148 311
refl 70
law 6357
subst 6356 1 0 1290 6358
subst 6345 6353 0 6355 6359
= 1 148
subst 6361 70 5 1290 6358
subst 5400 70 0 6360 6362
mp 6352 1290 6363
intro 6364
mp 192 6351 6365
mp 117 1290 6366
intro 6367
gen 6368
mp 912 1290 6369
intro 6370
dne 6371
intro 6372
intro 6373
gen 6374
gen 6375
mp 917 6294 6376
intro 6377
+ 618 17
+ 6379 1
= 6380 135
imp 6381 89
all 6382
imp 6383 89
= 899 6379
imp 6385 89
all 6386
imp 6387 89
+ 5008 1
+ 620 112
= 6389 6390
imp 6391 89
all 6392
imp 6393 89
+ 6390 1
= 6395 5
imp 6396 89
all 6397
imp 6398 89
= 6389 5
imp 6400 89
all 6401
imp 6402 89
imp 6399 6403
imp 6394 6404
+ 1123 1
= 6406 17
imp 6407 89
all 6408
imp 6409 89
= 6406 5
imp 6411 89
all 6412
imp 6413 89
imp 108 6414
imp 6410 6415
all 6416
+ 356 5
s 135
spec 125 6419 1290
spec 6417 6418 6420
spec 6405 25 6421
= 6419 6418
= 898 1
imp 6424 6403
spec 110 6419 1290
spec 6425 6418 6426
= 1 6379
s 128
= 619 6429
spec 11 112 1290
spec 6430 5 6431
refl 6418
law 6433
subst 6428 6418 6419 6432 6434
mp 6423 6427 6435
mp 6388 6422 6436
= 1409 127
imp 6438 89
all 6439
imp 6440 89
= 6395 5094
imp 6442 89
all 6443
imp 6444 89
imp 121 6445
imp 6441 6446
= 1424 252
imp 6448 89
all 6449
imp 6450 89
+ 846 17
+ 6452 1
= 6453 532
imp 6454 89
all 6455
imp 6456 89
imp 108 6457
imp 6451 6458
all 6459
= 1486 112
imp 6461 89
all 6462
imp 6463 89
+ 1485 17
+ 6465 1
= 6466 135
imp 6467 89
all 6468
imp 6469 89
imp 108 6470
imp 6464 6471
all 6472
all 6473
spec 144 356 1290
spec 6474 17 6475
spec 6460 5 6476
spec 6447 1 6477
mp 897 6478 1290
mp 108 6479 1290
mp 6384 6437 6480
intro 6481
intro 6482
gen 6483
gen 6484
gen 6485
gen 6486
mp 909 6378 6487
intro 6488
imp 988 89
all 6490
imp 6491 89
imp 891 6492
all 6493
imp 960 89
all 6495
imp 6496 89
ind 891
spec 6495 51 1290
mp 287 6499 3639
intro 6500
mp 6497 6498 6501
imp 3972 89
all 6503
imp 6504 89
spec 6503 3258 1290
* 112 569
s 6507
+ 6508 1
= 6509 3947
imp 6510 89
all 6511
imp 6512 89
+ 3952 6507
= 17 6514
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 6513 6519
imp 6520 89
imp 6521 89
imp 3944 6522
imp 6523 89
imp 6524 89
imp 232 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 1038 6533
* 112 576
s 6535
+ 6536 1
= 6537 859
imp 6538 89
all 6539
imp 6540 89
+ 864 6535
= 17 6542
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 6541 6547
imp 6548 89
imp 6549 89
imp 3984 6550
imp 6551 89
imp 6552 89
imp 232 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 1110 6561
all 6562
spec 887 17 1290
spec 6563 5 6564
spec 6534 1 6565
mp 845 6566 1290
mp 884 6506 6567
intro 6568
mp 6505 1290 6569
intro 6570
gen 6571
mp 890 1290 6572
intro 6573
dne 6574
intro 6575
gen 6576
mp 6494 6502 6577
gen 6578
mp 893 6489 6579
intro 6580
* 127 569
s 6582
+ 6583 1
= 6584 3947
imp 6585 89
all 6586
imp 6587 89
+ 3952 6582
= 17 6589
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 6588 6594
imp 6595 89
imp 6596 89
imp 3944 6597
imp 6598 89
imp 6599 89
imp 232 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
* 252 576
s 6609
+ 6610 1
= 6611 5429
imp 6612 89
all 6613
imp 6614 89
+ 5434 6609
= 17 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 6615 6621
imp 6622 89
imp 6623 89
imp 5426 6624
imp 6625 89
imp 6626 89
imp 232 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
= 7 438
imp 6636 89
all 6637
imp 6638 89
* 1 438
+ 6640 5
= 569 6641
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 6639 6646
imp 6647 89
imp 6648 251
imp 5423 6649
all 6650
all 6651
imp 6652 89
imp 6623 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 585 251
imp 5519 6661
all 6662
all 6663
imp 6664 89
imp 5538 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
* 17 127
= 780 749
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
imp 746 6679
imp 6680 89
imp 6681 251
imp 740 6682
all 6683
all 6684
imp 6685 89
imp 736 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
all 6694
all 6695
spec 772 5 1290
spec 6696 1 6697
spec 770 356 6698
spec 6673 6674 6699
* 569 747
s 6701
+ 6702 1
= 6703 5525
imp 6704 89
all 6705
imp 6706 89
+ 5530 6701
= 17 6708
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 6707 6713
imp 6714 89
imp 6715 89
imp 5522 6716
imp 6717 89
imp 6718 89
imp 232 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
s 1543
= 169 6728
imp 6729 89
all 6730
imp 6731 89
imp 6732 1646
all 6733
all 6734
* 576 780
s 6736
+ 6737 1
s 3710
* 6739 5
s 6740
= 6738 6741
imp 6742 89
all 6743
imp 6744 89
* 1 6741
+ 6746 6736
= 17 6747
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 6745 6752
imp 6753 89
imp 6754 89
imp 6735 6755
imp 6756 89
imp 6757 89
imp 232 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
= 112 225
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 223 6771
imp 6772 89
= 252 1551
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 1550 6778
imp 6779 89
imp 5722 6780
imp 5519 6781
all 6782
all 6783
= 112 6708
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
imp 6707 6789
imp 6790 89
imp 6791 89
imp 6784 6792
imp 6793 89
imp 6794 89
imp 6773 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
spec 6764 5 1290
spec 6798 1 1290
= 217 6192
imp 6803 89
all 6804
imp 6805 89
+ 6197 51
= 127 6807
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
imp 6806 6812
imp 6813 89
= 289 846
imp 6815 89
all 6816
imp 6817 89
= 289 1485
imp 6819 89
all 6820
imp 6821 89
* 51 127
s 6823
= 7 6824
imp 6825 89
all 6826
imp 6827 89
* 1 6824
+ 6829 5
= 252 6830
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
imp 6828 6835
imp 6836 89
imp 6837 6187
imp 6822 6838
spec 6651 0 1290
spec 6839 51 6840
spec 293 252 1290
mp 6818 6841 6842
mp 6814 6843 1290
mp 232 1290 6844
= 5 576
imp 6846 89
* 256 252
s 6848
= 1083 6849
imp 6850 89
all 6851
imp 6852 89
* 1 6849
+ 6854 1081
= 569 6855
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
imp 6853 6860
imp 6861 89
+ 256 1
= 6863 3710
imp 6864 89
all 6865
imp 6866 89
+ 5842 1
= 6868 3768
imp 6869 89
all 6870
imp 6871 89
* 5842 569
s 6873
= 7 6874
imp 6875 89
all 6876
imp 6877 89
* 1 6874
+ 6879 5
= 576 6880
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
imp 6878 6885
imp 6886 89
* 5842 127
s 6888
= 7 6889
imp 6890 89
all 6891
imp 6892 89
* 1 6889
+ 6894 5
= 252 6895
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 6893 6900
imp 6901 89
imp 6887 6902
imp 6872 6903
* 1 747
imp 756 6648
imp 6732 6906
all 6907
spec 6908 6 1290
spec 6904 6905 6909
= 6868 6
imp 6911 89
all 6912
imp 6913 89
imp 1417 6914
spec 175 6 1290
spec 6915 576 6916
mp 1161 6917 1290
mp 6867 6910 6918
= 722 780
imp 6920 89
all 6921
imp 6922 89
* 356 569
s 6924
= 7 6925
imp 6926 89
all 6927
imp 6928 89
* 1 6925
+ 6930 5
= 576 6931
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 6929 6936
imp 6937 89
= 1546 6874
imp 6939 89
all 6940
imp 6941 89
+ 6879 1544
= 576 6943
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 6942 6948
imp 6949 89
imp 6938 6950
imp 6923 6951
* 256 576
s 6953
= 1633 6954
imp 6955 89
all 6956
imp 6957 89
* 1 6954
+ 6959 1631
= 747 6960
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
imp 6958 6965
imp 6966 89
imp 756 6967
imp 3706 6968
all 6969
spec 6970 5 1290
spec 6952 1 6971
mp 1161 6972 1290
all 6908
s 1630
= 169 6975
imp 6976 89
all 6977
imp 6978 89
imp 6979 790
all 6980
all 6981
= 722 3768
imp 6983 89
all 6984
imp 6985 89
imp 681 6938
imp 6986 6987
imp 6982 6988
s 1685
= 169 6990
imp 6991 89
all 6992
imp 6993 89
* 168 780
s 6995
= 7 6996
imp 6997 89
all 6998
imp 6999 89
* 1 6996
+ 7001 5
= 1543 7002
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
imp 7000 7007
imp 7008 89
imp 7009 756
imp 6994 7010
all 7011
all 7012
imp 6648 756
imp 6732 7014
imp 7013 7015
all 7016
* 168 1543
s 7018
= 7 7019
imp 7020 89
all 7021
imp 7022 89
* 1 7019
+ 7024 5
= 1630 7025
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 7023 7030
imp 7031 89
imp 7032 789
imp 568 7033
all 7034
all 7035
imp 585 789
imp 797 7037
imp 7036 7038
all 7039
all 7040
* 168 1630
s 7042
= 7 7043
imp 7044 89
all 7045
imp 7046 89
* 1 7043
+ 7048 5
= 1685 7049
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 7047 7054
imp 7055 89
= 1543 578
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
imp 575 7061
imp 7062 89
imp 7056 7063
imp 568 7064
all 7065
all 7066
= 747 700
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
imp 698 7072
imp 7073 89
imp 7074 7009
imp 797 7075
imp 7067 7076
all 7077
all 7078
all 7079
* 168 1685
s 7081
= 7 7082
imp 7083 89
all 7084
imp 7085 89
* 1 7082
+ 7087 5
= 3801 7088
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
imp 7086 7093
imp 7094 89
imp 7095 585
imp 568 7096
all 7097
all 7098
imp 804 7032
imp 797 7100
imp 7099 7101
all 7102
all 7103
all 7104
all 7105
= 4231 782
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
imp 779 7111
imp 7112 89
imp 7113 585
imp 568 7114
all 7115
all 7116
= 1685 578
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
imp 575 7122
imp 7123 89
imp 804 7124
imp 797 7125
imp 7117 7126
all 7127
all 7128
all 7129
all 7130
all 7131
spec 813 252 1290
spec 7132 127 7133
spec 7106 112 7134
spec 7080 17 7135
spec 7041 1485 7136
spec 7017 5 7137
spec 6989 1 7138
mp 6974 7139 1290
mp 5423 7140 1290
mp 251 7141 1290
mp 6648 6973 7142
mp 6862 6919 7143
intro 7144
= 25 747
imp 7146 89
all 7147
imp 7148 89
imp 5400 89
imp 7150 1417
imp 121 7151
spec 210 5 1290
spec 7152 576 7153
= 722 6
imp 7155 89
all 7156
imp 7157 89
imp 7158 121
spec 325 5 1290
spec 7159 576 7160
mp 5423 7161 1290
mp 7149 7154 7162
mp 6847 7163 1290
mp 1161 7145 7164
mp 1095 1290 7165
intro 7166
* 17 1543
s 7168
+ 7169 1
* 1820 127
s 7171
= 7170 7172
imp 7173 89
all 7174
imp 7175 89
* 1 7172
+ 7177 7168
= 252 7178
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 7176 7183
imp 7184 89
subst 4024 5 576 1290 4032
s 3768
* 7187 127
s 7188
= 1546 7189
imp 7190 89
all 7191
imp 7192 89
* 1 7189
+ 7194 1544
= 252 7195
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
imp 7193 7200
imp 7201 89
* 3710 112
s 7203
= 7 7204
imp 7205 89
all 7206
imp 7207 89
* 1 7204
+ 7209 5
= 127 7210
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
imp 7208 7215
imp 7216 89
= 1486 7204
imp 7218 89
all 7219
imp 7220 89
+ 7209 576
= 127 7222
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
imp 7221 7227
imp 7228 89
+ 3710 1
* 3768 127
s 7231
= 7230 7232
imp 7233 89
all 7234
imp 7235 89
* 1 7232
+ 7237 747
= 252 7238
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
imp 7236 7243
imp 7244 89
= 7 7232
imp 7246 89
all 7247
imp 7248 89
+ 7237 5
= 252 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 7249 7255
imp 7256 89
= 576 1
imp 7257 7258
imp 7245 7259
* 6728 252
s 7261
= 169 7262
imp 7263 89
all 7264
imp 7265 89
* 1 7262
+ 7267 17
= 569 7268
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
imp 7266 7273
imp 7274 89
= 7 7262
imp 7276 89
all 7277
imp 7278 89
+ 7267 5
= 569 7280
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
imp 7279 7285
imp 7286 89
imp 7287 104
imp 7275 7288
all 7289
= 169 6925
imp 7291 89
all 7292
imp 7293 89
+ 6930 17
= 576 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
imp 7294 7300
imp 7301 89
imp 6938 104
imp 7302 7303
all 7304
all 7305
= 747 519
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 517 7311
imp 7312 89
= 747 674
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 673 7318
imp 7319 89
imp 7320 104
imp 7313 7321
all 7322
all 7323
all 7324
spec 687 112 1290
spec 7325 17 7326
spec 7306 576 7327
spec 7290 569 7328
spec 7260 1 7329
* 3710 252
s 7331
= 1486 7332
imp 7333 89
all 7334
imp 7335 89
* 1 7332
+ 7337 576
= 569 7338
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
imp 7336 7343
imp 7344 89
= 7230 3710
imp 7346 89
all 7347
imp 7348 89
+ 3768 1
= 7350 3768
imp 7351 89
all 7352
imp 7353 89
* 3768 569
s 7355
= 7 7356
imp 7357 89
all 7358
imp 7359 89
* 1 7356
+ 7361 5
= 576 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
imp 7360 7367
imp 7368 89
imp 7369 7257
imp 7354 7370
spec 6908 576 1290
spec 7371 569 7372
spec 92 1485 1290
mp 7349 7373 7374
mp 7345 7375 1290
mp 7229 7330 7376
= 169 482
imp 7378 89
all 7379
imp 7380 89
* 1 482
+ 7382 17
= 252 7383
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 7381 7388
imp 7389 89
subst 7390 5 576 1290 1290
mp 7217 7377 7391
subst 7202 569 1 7392 1290
subst 7185 576 5 7186 7393
mp 1095 1290 7394
intro 7395
mp 6847 7167 7396
intro 7397
dne 7398
intro 7399
intro 7400
gen 7401
gen 7402
mp 5426 1290 7403
mp 6623 7404 1290
intro 7405
mp 6626 6845 7406
intro 7407
mp 6629 6802 7408
intro 7409
mp 6800 6801 7410
intro 7411
intro 7412
mp 6652 1290 1290
intro 7414
intro 7415
mp 6654 1290 7416
intro 7417
dne 7418
mp 6652 7413 7419
intro 7420
mp 6623 1290 1290
intro 7422
intro 7423
mp 6654 1290 7424
intro 7425
dne 7426
mp 6623 7421 7427
intro 7428
mp 6655 7429 1290
mp 6766 1290 7430
intro 7431
gen 7432
mp 6657 1290 7433
intro 7434
dne 7435
mp 6727 1290 7436
intro 7437
gen 7438
mp 6660 6700 7439
intro 7440
dne 7441
intro 7442
mp 736 1290 1290
intro 7444
intro 7445
mp 835 1290 7446
intro 7447
dne 7448
mp 736 7443 7449
intro 7450
mp 833 1290 1290
intro 7452
intro 7453
mp 835 1290 7454
intro 7455
dne 7456
mp 833 7451 7457
intro 7458
mp 836 1290 1290
intro 7460
intro 7461
mp 838 1290 7462
intro 7463
dne 7464
mp 836 7459 7465
intro 7466
mp 838 1290 6137
intro 7468
dne 7469
mp 232 7467 7470
intro 7471
mp 839 7472 1290
mp 6635 1290 7473
intro 7474
gen 7475
mp 841 1290 7476
intro 7477
dne 7478
mp 6608 1290 7479
intro 7480
gen 7481
mp 844 1290 7482
intro 7483
dne 7484
intro 7485
gen 7486
gen 7487
gen 7488
mp 888 6581 7489
intro 7490
* 356 576
s 7492
= 7 7493
imp 7494 89
all 7495
imp 7496 89
* 1 7493
+ 7498 5
= 747 7499
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 7497 7504
imp 7505 89
imp 7506 89
all 7507
imp 789 89
all 7509
imp 7510 89
= 1543 244
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 242 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
all 7521
spec 393 569 1290
spec 7522 252 7523
spec 7511 5 7524
= 169 7493
imp 7526 89
all 7527
imp 7528 89
+ 7498 17
= 747 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7529 7535
imp 7536 89
* 618 747
s 7538
= 7 7539
imp 7540 89
all 7541
imp 7542 89
* 1 7539
+ 7544 5
= 780 7545
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
imp 7543 7550
imp 7551 89
* 618 569
s 7553
= 169 7554
imp 7555 89
all 7556
imp 7557 89
* 1 7554
+ 7559 17
= 576 7560
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 7558 7565
imp 7566 89
= 7 7554
imp 7568 89
all 7569
imp 7570 89
+ 7559 5
= 576 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 7571 7577
imp 7578 89
imp 7579 104
imp 7567 7580
* 620 576
s 7582
= 169 7583
imp 7584 89
all 7585
imp 7586 89
* 1 7583
+ 7588 17
= 747 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7587 7594
imp 7595 89
= 7 7583
imp 7597 89
all 7598
imp 7599 89
+ 7588 5
= 747 7601
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
imp 7600 7606
imp 7607 89
imp 7608 104
imp 7596 7609
all 7610
* 356 747
s 7612
= 169 7613
imp 7614 89
all 7615
imp 7616 89
* 1 7613
+ 7618 17
= 780 7619
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
imp 7617 7624
imp 7625 89
= 7 7613
imp 7627 89
all 7628
imp 7629 89
+ 7618 5
= 780 7631
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
imp 7630 7636
imp 7637 89
imp 7638 104
imp 7626 7639
all 7640
all 7641
= 1543 519
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
imp 517 7647
imp 7648 89
= 1543 674
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
imp 673 7654
imp 7655 89
imp 7656 104
imp 7649 7657
all 7658
all 7659
all 7660
spec 687 252 1290
spec 7661 127 7662
spec 7642 17 7663
spec 7611 1 7664
spec 7581 5 7665
= 722 127
imp 7667 89
all 7668
imp 7669 89
imp 1404 89
imp 7552 7579
imp 7671 7672
imp 740 7010
all 7674
spec 7675 17 1290
spec 7673 1 7676
mp 7670 7677 1290
mp 7506 7678 1290
mp 5841 7666 7679
mp 6025 7680 1290
subst 7552 1 5 7681 1290
mp 7537 1290 7682
intro 7683
gen 7684
mp 7508 7525 7685
intro 7686
dne 7687
intro 7688
intro 7689
intro 7690
gen 7691
gen 7692
gen 7693
gen 7694
gen 7695
gen 7696
gen 7697
mp 814 7491 7698
intro 7699
imp 421 341
imp 302 7701
all 7702
+ 252 17
+ 7704 1
= 7705 5
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 7703 7710
imp 7711 89
imp 7712 89
imp 302 7713
imp 7714 89
imp 7715 89
all 7716
+ 569 112
+ 7718 1
= 7719 5
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
imp 344 7724
imp 7725 89
imp 7726 89
imp 302 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
spec 354 113 1290
spec 7732 5 7733
imp 789 251
imp 992 7735
all 7736
all 7737
imp 7738 89
imp 1062 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 756 707
imp 740 7748
all 7749
all 7750
imp 7751 89
all 7752
= 8 252
imp 7754 89
all 7755
imp 7756 89
imp 7757 341
imp 302 7758
all 7759
= 3698 5
imp 7761 89
all 7762
imp 7763 89
imp 789 707
imp 992 7765
all 7766
all 7767
imp 7768 89
all 7769
imp 7770 89
imp 7764 7771
imp 7760 7772
imp 302 7773
= 3756 5
imp 7775 89
all 7776
imp 7777 89
imp 7009 707
imp 568 7779
all 7780
all 7781
imp 7782 89
all 7783
imp 7784 89
imp 7778 7785
imp 344 7786
imp 302 7787
all 7788
= 1630 578
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
imp 575 7794
imp 7795 89
imp 7796 707
imp 568 7797
all 7798
all 7799
imp 7800 89
all 7801
imp 7802 89
imp 5892 7803
imp 344 7804
imp 302 7805
all 7806
all 7807
spec 720 127 1290
spec 7808 112 7809
spec 7789 17 7810
spec 7774 1 7811
mp 302 7812 1290
mp 7703 7813 1290
= 1443 7704
imp 7815 89
all 7816
imp 7817 89
= 3698 7718
imp 7819 89
all 7820
imp 7821 89
imp 7723 7764
imp 7822 7823
= 3756 17
imp 7825 89
all 7826
imp 7827 89
imp 108 7778
imp 7828 7829
all 7830
spec 125 127 1290
spec 7831 5094 7832
spec 7824 1 7833
= 5094 5094
spec 7816 5 1290
refl 5094
law 7837
mp 7835 7836 7838
intro 7839
mp 7818 7834 7840
mp 7709 7841 1290
mp 1447 7814 7842
= 1409 1166
imp 7844 89
all 7845
imp 7846 89
+ 1171 252
= 17 7848
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
imp 7847 7853
imp 7854 89
imp 7009 251
imp 1161 7856
all 7857
all 7858
imp 7859 89
imp 7855 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
* 620 112
s 7869
= 619 7870
imp 7871 89
all 7872
imp 7873 89
* 1 7870
+ 7875 127
= 5 7876
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
imp 7874 7881
imp 7882 89
= 127 6641
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 6639 7888
imp 7889 89
= 112 6641
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 6639 7895
imp 7896 89
imp 7890 7897
imp 992 7898
all 7899
all 7900
imp 7901 89
imp 7883 7902
imp 7903 89
imp 7904 89
all 7905
imp 7757 473
imp 302 7907
all 7908
= 8 569
imp 7910 89
all 7911
imp 7912 89
imp 7913 554
imp 302 7914
all 7915
* 846 127
s 7917
= 169 7918
imp 7919 89
all 7920
imp 7921 89
* 1 7918
+ 7923 17
= 5 7924
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 7922 7929
imp 7930 89
= 252 578
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 575 7936
imp 7937 89
imp 7938 592
imp 1161 7939
all 7940
all 7941
imp 7942 89
imp 7931 7943
imp 7944 89
imp 7945 89
all 7946
imp 7947 89
imp 337 7948
imp 7916 7949
imp 550 7950
imp 337 425
imp 302 7952
all 7953
= 5 6018
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
imp 6017 7959
imp 7960 89
= 569 749
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
imp 746 7966
imp 7967 89
= 112 749
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 746 7973
imp 7974 89
imp 7968 7975
imp 568 7976
all 7977
all 7978
imp 7979 89
imp 7961 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 421 7985
imp 7954 7986
imp 417 7987
all 7988
spec 608 1 1290
spec 607 5 7990
spec 7989 112 7991
spec 7951 17 7992
mp 298 7993 1290
mp 7909 7994 1290
= 7719 17
imp 7996 89
all 7997
imp 7998 89
= 113 7718
imp 8000 89
all 8001
imp 8002 89
+ 576 127
= 128 8004
imp 8005 89
all 8006
imp 8007 89
+ 8004 1
= 8009 5
imp 8010 89
all 8011
imp 8012 89
imp 8013 692
imp 8008 8014
spec 6320 7704 6321
spec 8015 5 8016
+ 17 252
= 8018 7704
spec 8001 252 1290
spec 5043 252 5044
mp 8019 8020 8021
intro 8022
mp 8003 8017 8023
mp 7999 8024 1290
mp 117 7995 8025
= 1424 1595
imp 8027 89
all 8028
imp 8029 89
+ 1600 569
= 17 8031
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
imp 8030 8036
imp 8037 89
imp 7032 251
imp 1590 8039
all 8040
all 8041
imp 8042 89
imp 8038 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
spec 8049 1 1290
imp 789 7897
imp 992 8053
all 8054
all 8055
imp 8056 89
imp 7883 8057
imp 8058 89
spec 7863 17 1290
mp 7883 1290 1290
= 252 6931
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
imp 6929 8066
imp 8067 89
= 127 6931
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 6929 8073
imp 8074 89
imp 8068 8075
imp 5887 8076
= 252 749
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
imp 746 8082
imp 8083 89
imp 7968 8084
imp 1590 8085
all 8086
spec 8087 5 1290
spec 8077 1 8088
mp 992 8089 1290
* 356 780
s 8091
= 7 8092
imp 8093 89
all 8094
imp 8095 89
* 1 8092
+ 8097 5
= 1543 8098
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 8096 8103
imp 8104 89
imp 8105 8068
imp 5887 8106
imp 7032 7968
imp 1590 8108
all 8109
spec 8110 5 1290
spec 8107 1 8111
mp 992 8112 1290
mp 789 8113 1290
mp 7890 8090 8114
intro 8115
intro 8116
gen 8117
gen 8118
mp 8056 8061 8119
intro 8120
mp 8059 8060 8121
intro 8122
mp 7865 8052 8123
intro 8124
intro 8125
mp 7901 1290 1290
intro 8127
intro 8128
mp 7903 1290 8129
intro 8130
dne 8131
mp 7901 8126 8132
intro 8133
intro 8061
intro 8135
mp 7903 1290 8136
intro 8137
dne 8138
mp 7883 8134 8139
intro 8140
mp 7904 8141 1290
mp 8051 1290 8142
intro 8143
gen 8144
mp 7906 8026 8145
intro 8146
dne 8147
mp 7868 1290 8148
intro 8149
gen 8150
mp 7753 7843 8151
intro 8152
dne 8153
intro 8154
mp 7709 1290 1290
intro 8156
intro 8157
mp 7711 1290 8158
intro 8159
dne 8160
mp 7709 8155 8161
intro 8162
mp 7703 1290 1290
intro 8164
intro 8165
mp 7711 1290 8166
intro 8167
dne 8168
mp 7703 8163 8169
intro 8170
mp 7712 1290 1290
intro 8172
intro 8173
mp 7714 1290 8174
intro 8175
dne 8176
mp 7712 8171 8177
intro 8178
mp 302 1290 1290
intro 8180
intro 8181
mp 7714 1290 8182
intro 8183
dne 8184
mp 302 8179 8185
intro 8186
mp 7715 8187 1290
mp 7747 1290 8188
intro 8189
gen 8190
mp 7717 7734 8191
intro 8192
dne 8193
gen 8194
gen 8195
gen 8196
gen 8197
mp 773 7700 8198
intro 8199
= 169 127
imp 8201 89
all 8202
imp 8203 89
imp 756 7897
imp 8204 8205
all 8206
all 8207
imp 8208 89
all 8209
imp 8210 89
imp 337 8211
all 8212
= 25 17
imp 8214 89
all 8215
imp 8216 89
spec 8212 5 1290
spec 92 5 1290
mp 8217 8218 8219
intro 8220
= 169 618
imp 8222 89
all 8223
imp 8224 89
imp 8225 8205
all 8226
all 8227
imp 8228 89
all 8229
imp 8230 89
imp 480 8231
imp 8212 8232
all 8233
= 2 17
imp 8235 89
all 8236
imp 8237 89
imp 236 708
all 8239
all 8240
imp 8241 89
all 8242
imp 8243 89
imp 8238 8244
ind 8212
= 0 244
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
imp 242 8251
imp 8252 89
imp 6648 8253
imp 236 8254
all 8255
all 8256
spec 8242 0 1290
= 169 17
imp 8259 89
all 8260
imp 8261 89
spec 181 5 1290
= 722 0
imp 8264 89
all 8265
imp 8266 89
imp 97 1417
imp 8267 8268
spec 5905 0 5906
spec 8269 5 8270
mp 236 8271 1290
spec 97 5 1290
mp 8238 8272 8273
mp 8262 8263 8274
intro 8275
dne 8276
intro 8277
intro 8278
gen 8279
gen 8280
mp 8257 8258 8281
intro 8282
intro 8283
mp 8245 8246 8284
mp 337 1290 1290
= 169 620
imp 8287 89
all 8288
imp 8289 89
imp 789 592
imp 8290 8291
all 8292
all 8293
imp 8294 89
all 8295
imp 8296 89
imp 6938 89
all 8298
imp 756 89
all 8300
imp 8301 89
= 780 244
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
imp 242 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
all 8312
spec 393 252 1290
spec 8313 127 8314
spec 8302 5 8315
imp 7009 7975
imp 850 8317
all 8318
all 8319
imp 8320 89
all 8321
imp 8322 89
* 618 252
s 8324
= 169 8325
imp 8326 89
all 8327
imp 8328 89
* 1 8325
+ 8330 17
= 5 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 8329 8336
imp 8337 89
imp 8084 7975
imp 740 8339
all 8340
all 8341
imp 8342 89
imp 8338 8343
imp 8344 89
imp 8345 89
all 8346
= 59 569
imp 8348 89
all 8349
imp 8350 89
imp 7757 8351
imp 302 8352
all 8353
* 620 569
s 8355
= 169 8356
imp 8357 89
all 8358
imp 8359 89
* 1 8356
+ 8361 17
= 5 8362
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 8360 8367
imp 8368 89
= 569 782
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
imp 779 8374
imp 8375 89
= 112 782
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 779 8381
imp 8382 89
imp 8376 8383
imp 992 8384
all 8385
all 8386
imp 8387 89
imp 8369 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 7757 8393
imp 8354 8394
imp 1222 8395
= 59 576
imp 8397 89
all 8398
imp 8399 89
imp 337 8400
imp 302 8401
all 8402
= 5 7530
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
imp 7529 8408
imp 8409 89
= 576 7002
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
imp 7000 8415
imp 8416 89
= 112 7002
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
imp 7000 8422
imp 8423 89
imp 8417 8424
imp 568 8425
all 8426
all 8427
imp 8428 89
imp 8410 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
imp 7913 8434
imp 8403 8435
imp 1542 8436
all 8437
= 747 578
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
imp 575 8443
imp 8444 89
imp 8445 592
imp 568 8446
all 8447
all 8448
imp 8449 89
imp 564 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 337 8455
imp 557 8456
imp 550 8457
all 8458
all 8459
spec 608 5 1290
spec 8460 112 8461
spec 8438 17 8462
spec 8396 1 8463
mp 417 8464 1290
= 8 576
imp 8466 89
all 8467
imp 8468 89
imp 8469 8351
imp 302 8470
spec 8471 1 1290
mp 302 8472 1290
= 128 569
imp 8474 89
all 8475
imp 8476 89
= 25 252
imp 8478 89
all 8479
imp 8480 89
imp 1447 108
imp 8481 8482
spec 125 1 1290
spec 124 112 8484
spec 8483 252 8485
mp 421 8486 1290
mp 8477 8487 1290
mp 7913 8473 8488
intro 8489
intro 8490
gen 8491
mp 428 8465 8492
= 3756 127
imp 8494 89
all 8495
imp 8496 89
imp 5892 108
imp 7149 8498
spec 124 569 8484
spec 8499 112 8500
* 618 576
s 8502
= 7 8503
imp 8504 89
all 8505
imp 8506 89
* 1 8503
+ 8508 5
= 747 8509
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
imp 8507 8514
imp 8515 89
= 8 747
imp 8517 89
all 8518
imp 8519 89
imp 8516 8520
= 8 780
imp 8522 89
all 8523
imp 8524 89
imp 789 8525
all 8526
= 8 1543
imp 8528 89
all 8529
imp 8530 89
imp 7518 8531
all 8532
all 8533
spec 613 569 1290
spec 8534 252 8535
spec 8527 17 8536
spec 8521 1 8537
mp 6938 8538 1290
mp 8469 8501 8539
mp 8497 8540 1290
mp 421 8493 8541
imp 7032 8383
imp 3941 8543
all 8544
all 8545
imp 8546 89
all 8547
imp 8548 89
spec 8547 1 1290
= 5 252
imp 8551 89
= 722 576
imp 8553 89
all 8554
imp 8555 89
= 569 7631
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
imp 7630 8561
imp 8562 89
= 127 7631
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 7630 8568
imp 8569 89
imp 8563 8570
imp 8556 8571
= 252 7002
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
imp 7000 8577
imp 8578 89
imp 8417 8579
imp 1161 8580
all 8581
spec 8582 5 1290
spec 8572 1 8583
mp 740 8584 1290
* 356 1543
s 8586
= 7 8587
imp 8588 89
all 8589
imp 8590 89
* 1 8587
+ 8592 5
= 1630 8593
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
imp 8591 8598
imp 8599 89
imp 8600 8563
imp 8556 8601
imp 7056 8417
imp 1161 8603
all 8604
spec 8605 5 1290
spec 8602 1 8606
mp 740 8607 1290
mp 7009 8608 1290
mp 8084 8585 8609
intro 8610
= 25 569
imp 8612 89
all 8613
imp 8614 89
spec 7152 252 7153
spec 7159 252 7160
mp 850 8617 1290
mp 8615 8616 8618
mp 8552 8619 1290
mp 740 8611 8620
mp 7975 1290 8621
intro 8622
* 6 747
s 8624
= 169 8625
imp 8626 89
all 8627
imp 8628 89
* 1 8625
+ 8630 17
= 127 8631
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
imp 8629 8636
imp 8637 89
subst 4024 5 252 1290 4032
* 846 780
s 8640
= 7 8641
imp 8642 89
all 8643
imp 8644 89
* 1 8641
+ 8646 5
= 1543 8647
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
imp 8645 8652
imp 8653 89
* 1485 747
s 8655
= 7 8656
imp 8657 89
all 8658
imp 8659 89
* 1 8656
+ 8661 5
= 127 8662
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 8660 8667
imp 8668 89
= 619 8641
imp 8670 89
all 8671
imp 8672 89
+ 8646 127
= 1543 8674
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
imp 8673 8679
imp 8680 89
* 1485 1543
s 8682
= 1409 8683
imp 8684 89
all 8685
imp 8686 89
* 1 8683
+ 8688 252
= 1630 8689
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
imp 8687 8694
imp 8695 89
= 7 8683
imp 8697 89
all 8698
imp 8699 89
+ 8688 5
= 1630 8701
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
imp 8700 8706
imp 8707 89
imp 8708 5572
imp 8696 8709
* 3710 1630
s 8711
= 169 8712
imp 8713 89
all 8714
imp 8715 89
* 1 8712
+ 8717 17
= 1685 8718
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
imp 8716 8723
imp 8724 89
= 7 8712
imp 8726 89
all 8727
imp 8728 89
+ 8717 5
= 1685 8730
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
imp 8729 8735
imp 8736 89
imp 8737 104
imp 8725 8738
all 8739
* 356 1685
s 8741
= 169 8742
imp 8743 89
all 8744
imp 8745 89
* 1 8742
+ 8747 17
= 3801 8748
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
imp 8746 8753
imp 8754 89
= 7 8742
imp 8756 89
all 8757
imp 8758 89
+ 8747 5
= 3801 8760
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 8759 8765
imp 8766 89
imp 8767 104
imp 8755 8768
all 8769
all 8770
= 4231 519
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 517 8776
imp 8777 89
= 4231 674
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 673 8783
imp 8784 89
imp 8785 104
imp 8778 8786
all 8787
all 8788
all 8789
spec 687 780 1290
spec 8790 747 8791
spec 8771 252 8792
spec 8740 112 8793
spec 8710 1 8794
mp 8681 8795 1290
mp 8654 8796 1290
subst 8669 112 1 8797 1290
intro 8798
* 6 1543
s 8800
= 169 8801
imp 8802 89
all 8803
imp 8804 89
* 1 8801
+ 8806 17
= 1630 8807
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
imp 8805 8812
imp 8813 89
subst 1778 252 5 8639 1785
subst 8814 5 252 8815 1290
mp 8654 8799 8816
subst 8638 252 5 8639 8817
mp 7975 1290 8818
intro 8819
mp 8552 8623 8820
intro 8821
dne 8822
intro 8823
intro 8824
gen 8825
gen 8826
mp 8320 8550 8827
intro 8828
intro 8829
mp 8342 1290 1290
intro 8831
intro 8832
mp 8344 1290 8833
intro 8834
dne 8835
mp 8342 8830 8836
intro 8837
mp 8338 1290 1290
intro 8839
intro 8840
mp 8344 1290 8841
intro 8842
dne 8843
mp 8338 8838 8844
intro 8845
mp 8345 8846 1290
mp 8549 1290 8847
intro 8848
gen 8849
mp 8347 8542 8850
intro 8851
dne 8852
mp 8323 1290 8853
intro 8854
gen 8855
mp 8299 8316 8856
intro 8857
dne 8858
mp 8297 1290 8859
intro 8860
gen 8861
mp 8210 8286 8862
intro 8863
dne 8864
intro 8865
= 25 168
imp 8867 89
all 8868
imp 8869 89
imp 186 108
imp 8870 8871
spec 124 193 8484
spec 8872 17 8873
spec 102 1 1290
mp 102 8874 8875
mp 480 8876 1290
mp 337 8866 8877
intro 8878
intro 8879
gen 8880
mp 8234 8285 8881
mp 8213 8221 8882
intro 8883
intro 8884
intro 8885
gen 8886
gen 8887
gen 8888
gen 8889
mp 721 8200 8890
intro 8891
+ 527 5
= 8893 252
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
imp 673 8898
imp 8899 89
+ 527 17
= 8901 252
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
imp 517 8906
imp 8907 89
= 722 8325
imp 8909 89
all 8910
imp 8911 89
* 8325 1
+ 8913 112
= 8914 569
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
imp 8912 8919
imp 8920 89
= 7 8325
imp 8922 89
all 8923
imp 8924 89
+ 8913 5
= 8926 569
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
imp 8925 8931
imp 8932 89
imp 8933 5400
imp 8921 8934
* 8356 1
+ 8936 17
= 8937 576
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
imp 8360 8942
imp 8943 89
= 7 8356
imp 8945 89
all 8946
imp 8947 89
+ 8936 5
= 8949 576
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
imp 8948 8954
imp 8955 89
imp 8956 104
imp 8944 8957
all 8958
= 644 747
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
imp 643 8964
imp 8965 89
= 362 747
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
imp 360 8971
imp 8972 89
imp 8973 104
imp 8966 8974
all 8975
all 8976
spec 663 127 1290
spec 8977 237 8978
spec 8959 5 8979
spec 8935 1 8980
+ 8330 5
= 569 8982
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
imp 8925 8987
imp 8988 89
imp 8989 8933
* 571 1
+ 8991 5
= 8992 576
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
imp 575 8997
imp 8998 89
imp 585 8999
all 9000
= 747 244
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
imp 242 9006
imp 9007 89
= 376 747
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
imp 242 9013
imp 9014 89
imp 9008 9015
all 9016
all 9017
spec 668 127 1290
spec 9018 112 9019
spec 9001 17 9020
spec 8990 5 9021
mp 526 9022 1290
mp 8908 8981 9023
spec 8990 1 9021
mp 681 9025 1290
mp 8900 9024 9026
intro 9027
intro 9028
gen 9029
gen 9030
gen 9031
gen 9032
gen 9033
mp 688 8892 9034
intro 9035
mp 242 1290 1290
intro 9037
intro 9038
mp 250 1290 9039
intro 9040
dne 9041
mp 242 1290 9042
mp 248 1290 1290
intro 9044
intro 9045
mp 250 1290 9046
intro 9047
dne 9048
spec 8903 1 1290
* 485 5
+ 9051 17
= 9052 1
subst 1795 127 244 1290 1797
= 9052 42
= 527 518
spec 66 238 1290
spec 9056 1 9057
refl 376
law 9059
subst 9055 375 243 9058 9060
subst 9053 244 127 9054 9061
mp 377 9050 9062
intro 9063
mp 8905 1290 9064
intro 9065
gen 9066
mp 247 9049 9067
intro 9068
dne 9069
mp 380 9043 9070
intro 9071
intro 9072
gen 9073
gen 9074
gen 9075
gen 9076
mp 669 9036 9077
intro 9078
imp 630 89
all 9080
+ 625 17
= 626 9082
+ 1 127
= 9084 5042
= 127 112
imp 9085 9086
= 5022 13
= 252 5
imp 9088 9089
all 9090
spec 46 112 1290
spec 9091 17 9092
spec 9087 625 9093
+ 5699 127
= 9095 1
= 569 1
* 620 1
+ 9098 112
+ 5699 112
= 9099 9100
imp 337 5400
imp 121 9102
spec 214 5 1290
spec 9103 1 9104
= 722 620
imp 9106 89
all 9107
imp 9108 89
= 619 846
imp 9110 89
all 9111
imp 9112 89
+ 1012 112
= 9114 569
+ 9098 127
= 9116 569
imp 9117 204
imp 9115 9118
imp 9113 9119
= 1409 1485
imp 9121 89
all 9122
imp 9123 89
+ 1165 127
= 9125 576
* 846 1
+ 9127 252
= 9128 576
imp 9129 204
imp 9126 9130
imp 9124 9131
all 9132
= 1424 3710
imp 9134 89
all 9135
imp 9136 89
+ 1594 252
= 9138 747
* 1485 1
+ 9140 17
= 9141 747
imp 9142 204
imp 9139 9143
imp 9137 9144
all 9145
all 9146
= 619 3768
imp 9148 89
all 9149
imp 9150 89
+ 3711 112
= 9152 780
* 3710 1
+ 9154 17
= 9155 780
imp 9156 204
imp 9153 9157
imp 9151 9158
all 9159
all 9160
all 9161
= 626 1543
= 629 1543
imp 9164 204
imp 9163 9165
imp 624 9166
all 9167
all 9168
all 9169
all 9170
spec 638 252 1290
spec 9171 127 9172
spec 9162 17 9173
spec 9147 112 9174
spec 9133 1 9175
spec 9120 5 9176
mp 9109 9177 1290
mp 630 9178 1290
mp 627 9179 1290
mp 108 9105 9180
= 1409 846
imp 9182 89
all 9183
imp 9184 89
= 9095 569
= 9099 569
imp 9187 337
imp 9186 9188
imp 9185 9189
= 1424 1485
imp 9191 89
all 9192
imp 9193 89
+ 1165 252
= 9195 576
+ 9127 127
= 9197 576
imp 9198 204
imp 9196 9199
imp 9194 9200
all 9201
= 1486 3710
imp 9203 89
all 9204
imp 9205 89
+ 1594 569
= 9207 747
imp 9208 9143
imp 9206 9209
all 9210
all 9211
spec 9162 112 9173
spec 9212 17 9213
spec 9202 5 9214
spec 9190 1 9215
mp 624 9216 1290
mp 627 9217 1290
mp 630 9218 1290
mp 204 9181 9219
subst 4024 5 1 9220 4032
subst 3889 1 5 9221 3891
refl 9082
law 9223
subst 9101 5 1 9222 9224
= 1 9114
refl 629
law 9227
subst 9226 629 252 1290 9228
subst 9097 629 9082 9225 9229
subst 9096 252 9082 9230 1290
mp 9083 9094 9231
mp 5571 1290 9232
intro 9233
gen 9234
mp 9081 1290 9235
intro 9236
dne 9237
mp 37 1290 9238
intro 9239
gen 9240
mp 647 1290 9241
intro 9242
dne 9243
intro 9244
mp 655 1290 1290
intro 9246
intro 9247
mp 657 1290 9248
intro 9249
dne 9250
mp 655 9245 9251
intro 9252
mp 360 1290 1290
intro 9254
intro 9255
mp 657 1290 9256
intro 9257
dne 9258
mp 360 9253 9259
intro 9260
mp 658 9261 1290
intro 9262
mp 648 1290 1290
intro 9264
intro 9265
mp 650 1290 9266
intro 9267
dne 9268
mp 648 9263 9269
intro 9270
mp 643 1290 1290
intro 9272
intro 9273
mp 650 1290 9274
intro 9275
dne 9276
mp 643 9271 9277
intro 9278
mp 651 9279 1290
intro 9280
intro 9281
gen 9282
gen 9283
gen 9284
gen 9285
mp 664 9079 9286
intro 9287
s 9095
+ 9289 1
= 9290 9095
imp 9291 89
all 9292
imp 9293 89
spec 181 626 1290
+ 9114 1
= 9296 9095
imp 9297 89
all 9298
imp 9299 89
= 9290 9114
imp 9301 89
all 9302
imp 9303 89
+ 6063 252
s 9305
+ 9306 1
* 846 17
+ 9308 127
= 9307 9309
imp 9310 89
all 9311
imp 9312 89
+ 9309 1
= 9314 5
imp 9315 89
all 9316
imp 9317 89
= 9307 5
imp 9319 89
all 9320
imp 9321 89
imp 9318 9322
imp 9313 9323
* 1485 127
+ 9325 569
s 9326
+ 9327 1
= 9328 17
imp 9329 89
all 9330
imp 9331 89
= 9328 5
imp 9333 89
all 9334
imp 9335 89
imp 108 9336
imp 9332 9337
all 9338
s 626
spec 125 9340 1290
spec 9339 629 9341
spec 9324 626 9342
+ 5699 620
+ 9344 1
= 9345 9114
imp 9346 89
all 9347
imp 9348 89
= 9290 9344
imp 9350 89
all 9351
imp 9352 89
+ 6063 846
= 9307 9354
imp 9355 89
all 9356
imp 9357 89
+ 9354 1
= 9359 5
imp 9360 89
all 9361
imp 9362 89
imp 9363 9322
imp 9358 9364
+ 625 618
spec 9339 9366 9341
spec 9365 629 9367
+ 5699 618
+ 9369 1
= 9370 9344
imp 9371 89
all 9372
imp 9373 89
= 9290 9369
imp 9375 89
all 9376
imp 9377 89
+ 6063 620
= 9307 9379
imp 9380 89
all 9381
imp 9382 89
+ 9379 1
= 9384 5
imp 9385 89
all 9386
imp 9387 89
imp 9388 9322
imp 9383 9389
+ 625 356
spec 9339 9391 9341
spec 9390 9366 9392
= 9340 9391
= 9289 1
imp 9395 9322
spec 110 9340 1290
spec 9396 9391 9397
= 1 9369
addS 625 112
law 9400
refl 9391
law 9402
subst 9399 9391 9340 9401 9403
mp 9394 9398 9404
mp 9378 9393 9405
+ 5699 1
= 9407 5699
imp 9408 89
all 9409
imp 9410 89
+ 6063 1
= 9412 6063
imp 9413 89
all 9414
imp 9415 89
+ 6063 5
= 9384 9417
imp 9418 89
all 9419
imp 9420 89
imp 1421 9421
imp 9416 9422
+ 9325 1
= 9424 9325
imp 9425 89
all 9426
imp 9427 89
+ 9325 17
+ 9429 1
+ 9325 5
= 9430 9431
imp 9432 89
all 9433
imp 9434 89
imp 108 9435
imp 9428 9436
all 9437
+ 7331 1
= 9439 112
imp 9440 89
all 9441
imp 9442 89
+ 7331 17
+ 9444 1
= 9445 135
imp 9446 89
all 9447
imp 9448 89
imp 108 9449
imp 9443 9450
all 9451
all 9452
spec 144 625 1290
spec 9453 625 9454
spec 9438 356 9455
spec 9423 618 9456
spec 92 625 1290
mp 9411 9457 9458
mp 624 9459 1290
mp 9374 9406 9460
mp 9353 9368 9461
+ 1012 1
= 9463 9114
imp 9464 89
all 9465
imp 9466 89
= 9345 1012
imp 9468 89
all 9469
imp 9470 89
= 9359 9308
imp 9472 89
all 9473
imp 9474 89
+ 9308 1
= 9476 5
imp 9477 89
all 9478
imp 9479 89
imp 9480 9363
imp 9475 9481
+ 9325 1485
+ 9483 1
= 9484 17
imp 9485 89
all 9486
imp 9487 89
= 9484 5
imp 9489 89
all 9490
imp 9491 89
imp 108 9492
imp 9488 9493
all 9494
spec 125 9366 1290
spec 9495 628 9496
spec 9482 629 9497
* 620 168
+ 9499 1
= 9500 1012
imp 9501 89
all 9502
imp 9503 89
= 9345 9499
imp 9505 89
all 9506
imp 9507 89
* 846 356
= 9359 9509
imp 9510 89
all 9511
imp 9512 89
+ 9509 1
= 9514 5
imp 9515 89
all 9516
imp 9517 89
imp 9518 9363
imp 9513 9519
* 618 6
spec 9495 9521 9496
spec 9520 628 9522
= 9366 9521
= 9344 1
imp 9525 9363
spec 110 9366 1290
spec 9526 9521 9527
= 1 9499
mulS 618 5
law 9530
refl 9521
law 9532
subst 9529 9521 9366 9531 9533
mp 9524 9528 9534
mp 9508 9523 9535
= 9514 1165
imp 9537 89
all 9538
imp 9539 89
imp 1417 9540
imp 6062 9541
= 1486 1485
imp 9543 89
all 9544
imp 9545 89
* 1485 17
+ 9547 1
= 9548 1594
imp 9549 89
all 9550
imp 9551 89
imp 108 9552
imp 9546 9553
all 9554
= 7230 112
imp 9556 89
all 9557
imp 9558 89
* 3710 17
+ 9560 1
= 9561 148
imp 9562 89
all 9563
imp 9564 89
imp 108 9565
imp 9559 9566
all 9567
all 9568
spec 157 618 1290
spec 9569 618 9570
spec 9555 6 9571
spec 9542 1 9572
mp 6058 9573 6096
mp 186 9574 1290
mp 9504 9536 9575
mp 9471 9498 9576
= 629 629
spec 9465 17 1290
mp 9578 9579 9228
intro 9580
mp 9467 9577 9581
mp 9349 9462 9582
mp 9304 9343 9583
= 629 626
= 9114 1
imp 9586 9318
spec 110 629 1290
spec 9587 626 9588
= 1 9095
refl 626
law 9591
subst 9590 626 252 1290 9592
subst 9586 252 626 9593 1290
mp 9585 9589 9594
mp 9300 9584 9595
mp 9294 9295 9596
intro 9597
imp 204 89
spec 616 1 1290
spec 615 5 9600
mp 9599 9601 1290
mp 186 9598 9602
intro 9603
dne 9604
intro 9605
intro 9606
intro 9607
gen 9608
gen 9609
gen 9610
gen 9611
gen 9612
gen 9613
mp 639 9288 9614
intro 9615
imp 3889 89
spec 210 1 1290
spec 209 5 9618
imp 345 337
spec 206 5 1290
spec 9620 1 9621
mp 200 9622 1290
mp 204 9619 9623
imp 5400 121
spec 110 5 1290
spec 9625 1 9626
subst 3889 1 5 1290 3891
mp 104 9627 9628
mp 108 1290 9629
intro 9630
mp 9617 9624 9631
intro 9632
gen 9633
gen 9634
mp 617 9616 9635
intro 9636
+ 5 243
= 9638 127
spec 8479 243 1290
* 5 485
+ 17 9641
= 9642 1
spec 2506 243 2507
subst 9643 244 127 9054 9644
mp 9639 9640 9645
intro 9646
mp 8481 1290 9647
intro 9648
gen 9649
mp 247 9049 9650
intro 9651
dne 9652
intro 9653
gen 9654
gen 9655
gen 9656
gen 9657
mp 614 9637 9658
intro 9659
* 6 252
s 9661
* 9662 1
* 8325 17
s 9664
= 9663 9665
imp 9666 89
all 9667
imp 9668 89
imp 1270 9669
all 9670
imp 9671 89
all 9672
imp 204 425
imp 302 9674
all 9675
* 6 569
s 9677
* 9678 1
* 6925 17
s 9680
= 9679 9681
imp 9682 89
all 9683
imp 9684 89
imp 480 9685
all 9686
imp 9687 89
all 9688
imp 9689 89
imp 9676 9690
imp 417 9691
spec 499 17 1290
spec 9692 5 9693
mp 550 9694 1290
mp 557 9695 1290
+ 8330 112
= 5 9697
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
imp 8912 9702
imp 9703 89
imp 756 7975
imp 740 9705
all 9706
all 9707
imp 9708 89
imp 9704 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
s 9051
* 484 252
+ 9716 17
* 9715 9717
+ 252 9718
= 9719 519
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
imp 517 9724
imp 9725 89
* 8356 112
s 9727
* 8355 576
+ 9729 127
* 9728 9730
+ 576 9731
= 9732 578
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
imp 575 9737
imp 9738 89
imp 585 9739
imp 568 9740
all 9741
all 9742
imp 9743 89
imp 9726 9744
imp 9745 89
s 375
* 237 127
+ 9748 5
* 9747 9749
+ 127 9750
spec 9712 9751 1290
= 25 484
imp 9753 89
all 9754
imp 9755 89
imp 121 7158
spec 175 5 1290
spec 9757 237 9758
= 128 484
imp 9760 89
all 9761
imp 9762 89
= 25 127
imp 9764 89
all 9765
imp 9766 89
= 113 252
imp 9768 89
all 9769
imp 9770 89
imp 1447 121
imp 9771 9772
imp 108 692
imp 1442 9774
all 9775
spec 125 5 1290
spec 9776 112 9777
spec 9773 237 9778
mp 9767 9779 1290
+ 6823 1
= 9781 484
imp 9782 89
all 9783
imp 9784 89
= 128 6823
imp 9786 89
all 9787
imp 9788 89
* 51 252
= 1443 9790
imp 9791 89
all 9792
imp 9793 89
+ 9790 1
= 9795 5
imp 9796 89
all 9797
imp 9798 89
imp 9799 1447
imp 9794 9800
= 3698 17
imp 9802 89
all 9803
imp 9804 89
imp 108 7764
imp 9805 9806
all 9807
spec 125 112 1290
spec 9808 6191 9809
spec 9801 237 9810
= 112 6191
imp 5572 1447
spec 110 112 1290
spec 9813 6191 9814
= 1 6823
spec 56 112 1290
refl 6191
law 9818
subst 9816 6191 112 9817 9819
mp 9812 9815 9820
mp 9789 9811 9821
= 128 127
imp 9823 89
all 9824
imp 9825 89
= 289 356
imp 9827 89
all 9828
imp 9829 89
= 289 618
imp 9831 89
all 9832
imp 9833 89
= 9795 625
imp 9835 89
all 9836
imp 9837 89
imp 1447 9838
imp 9834 9839
= 289 620
imp 9841 89
all 9842
imp 9843 89
+ 2409 1
= 9845 1012
imp 9846 89
all 9847
imp 9848 89
imp 108 9849
imp 9844 9850
all 9851
= 9845 148
imp 9853 89
all 9854
imp 9855 89
imp 108 9856
imp 550 9857
all 9858
all 9859
spec 157 51 1290
spec 9860 168 9861
spec 9852 112 9862
spec 9840 112 9863
spec 293 17 1290
mp 9830 9864 9865
spec 92 112 1290
mp 9826 9866 9867
mp 9785 9822 9868
mp 9763 9780 9869
mp 9756 9759 9870
mp 517 1290 9871
* 1 9749
+ 9873 127
* 9874 238
+ 9875 5
= 9751 9876
spec 9721 9874 1290
s 527
* 9879 9717
+ 252 9880
* 1 9717
+ 9882 252
* 9883 485
+ 9884 17
= 9881 9885
s 8913
* 8324 569
+ 9888 5
* 9887 9889
+ 569 9890
* 1 9889
+ 9892 569
* 9893 8325
+ 9894 5
= 9891 9895
all 9896
s 8936
* 8355 17
+ 9899 5
* 9898 9900
+ 17 9901
* 1 9900
+ 9903 17
* 9904 8356
+ 9905 5
= 9902 9906
all 9907
all 9908
spec 512 237 1290
spec 9909 127 9910
spec 9897 5 9911
spec 9886 1 9912
mp 9877 9878 9913
intro 9914
mp 9723 9872 9915
intro 9916
mp 9726 1290 9917
= 8991 9731
imp 9919 89
all 9920
imp 9921 89
* 7493 1
= 9923 5
imp 9924 89
all 9925
imp 9926 89
+ 747 5
= 9928 7530
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
imp 7529 9933
imp 9934 89
imp 9927 9935
imp 7537 9936
+ 9888 112
* 9665 9938
= 169 7539
imp 9940 89
all 9941
imp 9942 89
+ 7544 17
= 780 9944
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
imp 9943 9949
imp 9950 89
* 7539 1
= 9952 5
imp 9953 89
all 9954
imp 9955 89
+ 780 5
= 9957 9944
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
imp 9943 9962
imp 9963 89
imp 9956 9964
imp 9951 9965
all 9966
= 169 8092
imp 9968 89
all 9969
imp 9970 89
+ 8097 17
= 1543 9972
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
imp 9971 9977
imp 9978 89
* 8092 1
= 9980 5
imp 9981 89
all 9982
imp 9983 89
+ 1543 5
= 9985 9972
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
imp 9971 9990
imp 9991 89
imp 9984 9992
imp 9979 9993
all 9994
all 9995
= 1630 519
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
imp 517 10001
imp 10002 89
+ 1630 5
= 10004 519
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
imp 517 10009
imp 10010 89
imp 531 10011
imp 10003 10012
all 10013
all 10014
all 10015
spec 545 569 1290
spec 10016 252 10017
spec 9996 5 10018
spec 9967 1 10019
spec 9937 9939 10020
mp 585 10021 1290
= 8991 9728
imp 10023 89
all 10024
imp 10025 89
* 846 576
s 10027
* 10028 127
s 10029
= 9923 10030
imp 10031 89
all 10032
imp 10033 89
* 10030 5
= 9923 10035
imp 10036 89
all 10037
imp 10038 89
imp 10034 10039
= 9952 17
imp 10041 89
all 10042
imp 10043 89
= 9952 69
imp 10045 89
all 10046
imp 10047 89
imp 10044 10048
all 10049
spec 322 9662 1290
spec 10050 9665 10051
spec 10040 9938 10052
= 7 569
imp 10054 89
all 10055
imp 10056 89
* 6 576
s 10058
* 10059 1
= 10060 10030
imp 10061 89
all 10062
imp 10063 89
imp 10057 10064
spec 10065 5 1290
mp 568 10066 1290
mp 10026 10053 10067
mp 9922 10022 10068
intro 10069
intro 10070
gen 10071
gen 10072
mp 9743 9918 10073
intro 10074
mp 9746 9752 10075
intro 10076
mp 9714 1290 10077
intro 10078
gen 10079
mp 9673 9696 10080
intro 10081
dne 10082
intro 10083
intro 10084
intro 10085
gen 10086
gen 10087
gen 10088
gen 10089
mp 609 9660 10090
intro 10091
mp 517 1290 1290
intro 10093
intro 10094
mp 525 1290 10095
intro 10096
dne 10097
mp 517 1290 10098
mp 523 1290 1290
intro 10100
intro 10101
mp 525 1290 10102
intro 10103
dne 10104
+ 569 17
= 10106 9697
imp 10107 89
all 10108
imp 10109 89
= 8913 17
imp 10111 89
all 10112
+ 576 112
+ 8361 127
= 10114 10115
imp 10116 89
all 10117
imp 10118 89
* 8 8325
+ 10120 112
= 10106 10121
spec 10117 8 1290
* 18 8356
+ 10124 127
= 5042 10125
* 5 8325
+ 10127 112
= 1 576
refl 569
law 10130
subst 10129 569 10128 1290 10131
* 17 8356
+ 10133 127
+ 10134 1
= 10135 10125
* 8356 5
= 1 10137
refl 8913
law 10139
subst 10138 8913 17 1290 10140
subst 5575 17 8913 10141 5583
+ 10134 10137
= 10143 1
* 127 252
* 1 10145
* 5 10145
+ 253 112
+ 10147 10148
+ 5 10149
+ 4010 10150
+ 10146 10151
+ 1 10152
= 1 10125
= 10125 1
+ 10147 253
+ 5 10156
+ 4010 10157
+ 10146 10158
+ 1 10159
+ 10160 112
* 252 569
* 5 10162
* 17 10162
+ 10164 5573
+ 17 10165
+ 918 10166
+ 10163 10167
+ 5 10168
+ 10169 127
= 10170 1
+ 10159 112
+ 1 10172
+ 10168 127
+ 5 10174
= 10175 8
= 10174 1
+ 10158 112
+ 10146 10178
+ 10167 127
+ 10163 10180
+ 10163 1
= 10181 10182
= 10180 1
+ 10157 112
+ 4010 10185
+ 10166 127
+ 918 10187
+ 918 1
= 10188 10189
= 10187 1
+ 10156 112
+ 5 10192
+ 10165 127
+ 17 10194
= 10195 25
+ 10165 1
+ 5573 1
+ 10164 10198
= 10197 10199
* 569 576
* 112 10201
+ 10202 5
+ 10203 1
+ 10202 8
= 10204 10205
all 10206
spec 23 10147 1290
spec 10207 253 10208
spec 10200 112 10209
refl 10193
law 10211
subst 10196 10192 10149 10210 10212
+ 10166 1
+ 17 10197
= 10214 10215
spec 2296 10156 2297
spec 10216 112 10217
subst 10191 10193 10150 10213 10218
refl 10186
law 10220
subst 10190 10185 10150 10219 10221
+ 10167 1
+ 918 10214
= 10223 10224
* 17 576
+ 10226 5
+ 10227 1
+ 10226 8
= 10228 10229
all 10230
spec 23 4010 1290
spec 10231 10157 10232
spec 10225 112 10233
subst 10184 10186 10151 10222 10234
refl 10179
law 10236
subst 10183 10178 10151 10235 10237
+ 10168 1
+ 10163 10223
= 10239 10240
* 17 10201
+ 10242 5
+ 10243 1
+ 10242 8
= 10244 10245
all 10246
spec 23 10146 1290
spec 10247 10158 10248
spec 10241 112 10249
subst 10177 10179 10152 10238 10250
refl 10173
law 10252
subst 10176 10172 10152 10251 10253
+ 10169 1
+ 5 10239
= 10255 10256
spec 22 10159 2242
spec 10257 112 10258
subst 10171 10173 10153 10254 10259
= 10125 9084
= 10124 1
+ 10145 252
+ 51 10263
* 13 10264
+ 10162 569
+ 51 10266
* 2539 10267
= 10268 1
+ 10146 4010
+ 1 10270
+ 10271 10157
+ 10163 918
+ 5 10273
+ 10274 10166
= 10275 1
+ 10270 10157
+ 1 10277
+ 10273 10166
+ 5 10279
= 10280 8
+ 10273 1
+ 10163 10189
= 10282 10283
spec 10247 4010 10248
spec 10284 10157 10285
refl 10278
law 10287
subst 10281 10277 10159 10286 10288
+ 10274 1
+ 5 10282
= 10290 10291
spec 22 10270 2242
spec 10292 10157 10293
subst 10276 10278 10160 10289 10294
* 1 10264
* 5 10264
+ 10296 10297
* 5 10267
* 17 10267
+ 10299 10300
= 10301 1
+ 10271 10297
+ 10274 10300
= 10304 10290
= 10300 1
* 5 10263
+ 2310 10307
* 17 10266
+ 2312 10309
= 10310 1
+ 5 10307
+ 17 10309
= 10313 25
+ 10162 1
* 17 10315
+ 10164 70
= 10316 10317
spec 2326 10145 2327
spec 10318 252 10319
refl 10312
law 10321
subst 10314 10307 10156 10320 10322
+ 1 10309
= 10310 10324
refl 10308
law 10326
subst 10325 2310 5 2316 10327
subst 10311 10312 10157 10323 10328
spec 2322 10263 2328
subst 10306 10308 10157 10329 10330
refl 10303
law 10332
subst 10305 10297 10157 10331 10333
+ 1 10300
= 10301 10335
= 10299 1
* 1 10263
+ 52 10338
* 5 10266
+ 2310 10340
= 10341 1
+ 1 10338
+ 5 10340
= 10344 8
* 5 10315
+ 10163 59
= 10346 10347
spec 73 10145 2369
spec 10348 252 10349
refl 10343
law 10351
subst 10345 10338 10270 10350 10352
+ 1 10340
= 10341 10354
refl 10339
law 10356
subst 10355 52 1 2362 10357
subst 10342 10343 10271 10353 10358
spec 2368 10263 2370
subst 10337 10339 10271 10359 10360
refl 10298
law 10362
subst 10336 10296 10271 10361 10363
subst 10302 10303 10272 10334 10364
* 2539 1
+ 59 70
= 10366 10367
spec 79 5 2380
spec 10368 10264 10369
subst 10269 10298 10272 10365 10370
subst 10269 10272 10160 10295 10371
* 13 8325
* 2539 8356
= 10374 10366
= 8356 1
+ 10263 51
+ 10266 51
= 10378 1
+ 51 252
+ 10145 10380
+ 10162 289
+ 51 10315
= 10382 10383
+ 10201 8
+ 10201 1
+ 5 10386
= 10385 10387
all 10388
spec 34 10145 1290
spec 10389 51 10390
spec 10384 252 10391
+ 10145 5084
+ 569 51
+ 10162 10394
= 10395 10315
+ 1 569
= 3698 10397
spec 15 252 1290
spec 10398 51 10399
refl 10393
law 10401
subst 10396 5084 10380 10400 10402
+ 10266 1
+ 10162 3698
= 10404 10405
+ 10201 5
+ 10407 1
= 10408 10385
all 10409
spec 23 10145 1290
spec 10410 252 10411
spec 10406 51 10412
subst 10379 10393 10381 10403 10413
subst 10379 10381 10264 10392 10414
s 10263
= 1 10378
+ 10263 0
s 10418
+ 10266 0
s 10420
= 10421 193
add0 10263
law 10423
refl 10419
law 10425
subst 10422 10418 10263 10424 10426
addS 10263 0
law 10428
subst 10379 10419 10416 10427 10429
refl 10377
law 10431
subst 10417 10377 10416 10430 10432
= 8356 193
= 8355 1
* 5070 252
* 10380 569
= 10437 1
+ 252 10145
spec 10398 10145 10399
+ 9790 10145
* 51 569
+ 10442 10162
+ 1 10162
= 10443 10444
spec 56 252 1290
refl 10441
law 10447
subst 10445 9790 252 10446 10448
* 10380 1
+ 55 4089
= 10450 10451
spec 2447 127 2448
spec 10452 252 10453
subst 10438 10441 10439 10449 10454
subst 10438 10439 10263 10440 10455
= 8355 4816
= 620 1
= 1 5084
= 5084 1
+ 127 0
s 10461
= 4656 193
add0 127
law 10464
refl 10462
law 10466
subst 10463 10461 127 10465 10467
addS 127 0
law 10469
subst 10460 10462 618 10468 10470
refl 5082
law 10472
subst 10459 5082 618 10471 10473
subst 10458 5082 5070 5087 10474
refl 8324
law 10476
subst 10457 618 5070 10475 10477
subst 10435 10436 10263 10456 10478
refl 8325
law 10480
subst 10434 8324 10263 10479 10481
subst 10376 10416 10377 10433 10482
subst 10376 10377 10264 10415 10483
refl 10373
law 10485
subst 10375 8325 10264 10484 10486
= 10124 8361
refl 10120
law 10489
subst 10488 8 13 2735 10490
subst 10262 10373 10265 10487 10491
subst 10262 10265 10160 10372 10492
refl 10121
law 10494
subst 10261 10120 10160 10493 10495
subst 10155 10161 10153 10260 10496
subst 10154 10121 10153 10497 10495
+ 10150 10271
+ 5573 127
+ 10164 10500
+ 17 10501
+ 10502 10274
= 10503 1
+ 4010 10149
+ 10146 10505
+ 1 10506
+ 5 10507
+ 918 10501
+ 10163 10509
+ 5 10510
+ 17 10511
= 10512 1
+ 5 10506
+ 1 10514
+ 17 10510
+ 5 10516
= 10517 8
= 10516 1
+ 5 10505
+ 10146 10520
+ 17 10509
+ 10163 10522
= 10523 10182
+ 17 10189
+ 918 25
= 10525 10526
spec 1919 4010 1920
spec 10527 10149 10528
refl 10521
law 10530
subst 10524 10520 10151 10529 10531
+ 17 10182
+ 10163 25
= 10533 10534
spec 1919 10146 1920
spec 10535 10505 10536
subst 10519 10521 10152 10532 10537
refl 10515
law 10539
subst 10518 10514 10152 10538 10540
spec 32 10506 1931
subst 10513 10515 10153 10541 10542
+ 10149 10271
+ 5 10544
+ 10501 10274
+ 17 10546
= 10547 25
= 10546 1
+ 4010 10148
+ 10146 10550
+ 1 10551
+ 10147 10552
+ 918 10500
+ 10163 10554
+ 5 10555
+ 10164 10556
= 10557 1
+ 10147 10551
+ 1 10559
+ 10164 10555
+ 5 10561
= 10562 8
= 10561 1
+ 10147 10550
+ 10146 10565
+ 10164 10554
+ 10163 10567
= 10568 10182
+ 10164 10189
+ 10164 1
+ 918 10571
= 10570 10572
+ 10202 1
+ 5 10574
= 10205 10575
all 10576
spec 34 10147 1290
spec 10577 4010 10578
spec 10573 10148 10579
refl 10566
law 10581
subst 10569 10565 10505 10580 10582
+ 10164 10182
+ 10163 10571
= 10584 10585
spec 10577 10146 10578
spec 10586 10550 10587
subst 10564 10566 10506 10583 10588
refl 10560
law 10590
subst 10563 10559 10506 10589 10591
+ 10164 8
+ 5 10571
= 10593 10594
spec 10577 1 10578
spec 10595 10551 10596
subst 10558 10560 10507 10592 10597
+ 10148 10271
+ 10147 10599
+ 10500 10274
+ 10164 10601
= 10602 10571
= 10601 1
+ 4010 112
+ 10146 10605
+ 1 10606
+ 253 10607
+ 918 127
+ 10163 10609
+ 5 10610
+ 5573 10611
= 10612 1
+ 253 10606
+ 1 10614
+ 5573 10610
+ 5 10616
= 10617 8
= 10616 1
+ 253 10605
+ 10146 10620
+ 5573 10609
+ 10163 10622
= 10623 10182
+ 5573 10189
+ 918 10198
= 10625 10626
+ 6535 8
+ 6535 1
+ 5 10629
= 10628 10630
all 10631
spec 34 253 1290
spec 10632 4010 10633
spec 10627 112 10634
refl 10621
law 10636
subst 10624 10620 10550 10635 10637
+ 5573 10182
+ 10163 10198
= 10639 10640
spec 10632 10146 10633
spec 10641 10605 10642
subst 10619 10621 10551 10638 10643
refl 10615
law 10645
subst 10618 10614 10551 10644 10646
+ 5573 8
+ 5 10198
= 10648 10649
spec 10632 1 10633
spec 10650 10606 10651
subst 10613 10615 10552 10647 10652
+ 112 10271
+ 253 10654
+ 127 10274
+ 5573 10656
= 10657 10198
= 10656 1
+ 112 10270
+ 1 10660
+ 127 10273
+ 5 10662
= 10663 8
= 10662 1
+ 112 4010
+ 10146 10666
+ 127 918
+ 10163 10668
= 10669 10182
= 128 9084
spec 15 112 1290
spec 10671 4010 10672
refl 10667
law 10674
subst 10670 10666 10605 10673 10675
+ 127 10182
+ 10163 128
= 10677 10678
+ 252 8
+ 5 1443
= 10680 10681
all 10682
spec 34 112 1290
spec 10683 10146 10684
spec 10679 4010 10685
subst 10665 10667 10606 10676 10686
refl 10661
law 10688
subst 10664 10660 10606 10687 10689
spec 10683 1 10684
spec 5077 10270 10691
subst 10659 10661 10607 10690 10692
refl 10655
law 10694
subst 10658 10654 10607 10693 10695
+ 10500 1
+ 5573 128
= 10697 10698
+ 6535 5
+ 10700 1
= 10701 10628
all 10702
spec 23 253 1290
spec 10703 112 10704
spec 10699 10271 10705
subst 10604 10655 10608 10696 10706
subst 10604 10608 10552 10653 10707
refl 10600
law 10709
subst 10603 10599 10552 10708 10710
+ 10501 1
+ 10164 10697
= 10712 10713
spec 10207 10148 10208
spec 10714 10271 10715
subst 10549 10600 10553 10711 10716
subst 10549 10553 10507 10598 10717
refl 10545
law 10719
subst 10548 10544 10507 10718 10720
+ 10502 1
+ 17 10712
= 10722 10723
spec 2296 10149 2297
spec 10724 10271 10725
subst 10504 10545 10508 10721 10726
subst 10504 10508 10153 10543 10727
+ 10150 8913
+ 10502 10137
= 10730 10722
= 10137 1
* 10264 1
* 10267 5
= 10734 1
* 10263 1
+ 55 10736
* 10266 5
+ 218 10738
= 10739 1
+ 1 10736
+ 5 10738
= 10742 8
= 10738 1
* 10145 1
+ 10745 4089
* 10162 5
* 569 5
+ 10747 10748
= 10749 1
+ 10146 4089
+ 10163 10748
= 10752 10182
* 569 1
= 10754 4816
spec 66 252 1290
spec 10755 1 10756
refl 10751
law 10758
subst 10753 4089 4010 10757 10759
+ 1 10748
= 10749 10761
= 10747 1
* 127 4010
* 252 918
= 10765 1
* 3973 252
* 253 1
* 5 4089
= 10768 10769
spec 85 127 4947
spec 10770 252 10771
* 4084 252
* 4961 569
= 10774 4816
= 4089 4010
spec 66 127 1290
spec 10776 1 10777
refl 10773
law 10779
subst 10775 4084 3973 10778 10780
= 1 10774
* 10748 1
* 569 59
= 10783 10784
all 10785
spec 86 127 1290
spec 10786 1 10787
spec 4964 252 10788
subst 10782 10773 10764 10789 10780
subst 10766 10773 10767 10781 10790
subst 10766 10767 10146 10772 10791
* 127 4089
* 252 10748
= 10794 4089
refl 10793
law 10796
subst 10795 4089 4010 10757 10797
* 10162 1
* 252 10754
= 10799 10800
spec 10786 252 10787
spec 10801 1 10802
subst 10763 10793 10764 10798 10803
subst 10763 10764 10146 10792 10804
refl 10746
law 10806
subst 10762 10745 10146 10805 10807
subst 10750 10751 10270 10760 10808
* 10266 1
+ 10799 10754
= 10810 10811
* 10407 1
* 10201 1
+ 10814 59
= 10813 10815
all 10816
spec 80 10145 1290
spec 10817 252 10818
spec 10812 1 10819
subst 10744 10746 10270 10809 10820
refl 10741
law 10822
subst 10743 10736 10270 10821 10823
+ 1 10738
= 10739 10825
refl 10737
law 10827
subst 10826 55 1 2673 10828
subst 10740 10741 10271 10824 10829
* 10267 1
+ 55 10810
= 10831 10832
spec 2447 10263 2448
spec 10833 1 10834
subst 10735 10737 10271 10830 10835
= 10137 64
subst 10837 8325 10264 10484 10140
subst 10732 10733 10271 10836 10838
refl 10729
law 10840
subst 10731 8913 10271 10839 10841
+ 1 10137
= 10143 10843
= 10134 1
= 10134 9084
= 10133 1
= 10133 70
refl 10127
law 10849
subst 10848 8325 10264 10484 10850
subst 10847 10297 10157 10331 10851
refl 10128
law 10853
subst 10846 10127 10157 10852 10854
subst 10845 10185 10150 10219 10855
+ 10128 8913
refl 10857
law 10858
subst 10844 10128 10150 10856 10859
subst 10144 10729 10499 10842 10860
subst 10144 10499 10153 10728 10861
subst 10144 10153 10121 10498 10862
subst 10136 8913 17 10142 10863
subst 10126 10128 569 10132 10864
mp 10122 10123 10865
intro 10866
mp 10119 1290 10867
intro 10868
gen 10869
mp 10113 1290 10870
intro 10871
dne 10872
mp 10110 1290 10873
intro 10874
gen 10875
mp 522 10105 10876
intro 10877
dne 10878
mp 536 10099 10879
intro 10880
intro 10881
intro 10882
gen 10883
gen 10884
gen 10885
gen 10886
gen 10887
mp 546 10092 10888
intro 10889
+ 4652 17
* 723 10891
+ 112 10892
= 10893 1
* 5 112
* 1 10895
* 1 2228
* 17 1271
* 1 10898
+ 17 2228
+ 5 10900
+ 10899 10901
+ 10897 10902
+ 10896 10903
+ 64 10904
* 5 10891
+ 10906 112
* 10907 618
+ 10908 17
= 1 10909
= 10909 1
+ 10899 10900
+ 10897 10912
+ 10896 10913
+ 64 10914
+ 10915 5
* 5 6674
* 5 3608
* 112 1305
* 5 10919
+ 112 3608
+ 10920 10921
+ 10918 10922
+ 10917 10923
+ 1855 10924
+ 10925 17
= 10926 1
+ 10914 5
+ 64 10928
+ 10924 17
+ 1855 10930
= 10931 1911
= 10930 1
+ 10913 5
+ 10896 10934
+ 10923 17
+ 10917 10936
+ 10917 1
= 10937 10938
= 10936 1
+ 10912 5
+ 10897 10941
+ 10922 17
+ 10918 10943
+ 10918 1
= 10944 10945
= 10943 1
+ 10900 5
+ 10899 10948
+ 10921 17
+ 10920 10950
+ 10920 1
= 10951 10952
= 10950 1
+ 5 2228
+ 17 10955
+ 112 25
+ 17 113
= 10957 10958
spec 5078 5 5079
spec 10959 2228 10960
+ 2228 5
+ 17 10962
+ 3608 17
+ 112 10964
= 10965 113
+ 3608 1
+ 1 3608
= 10967 10968
spec 15 2228 1290
spec 10969 5 10970
refl 10963
law 10972
subst 10966 10962 10955 10971 10973
+ 10921 1
+ 112 10967
= 10975 10976
spec 5097 2228 5098
spec 10977 5 10978
subst 10954 10963 10956 10974 10979
subst 10954 10956 10901 10961 10980
refl 10949
law 10982
subst 10953 10948 10901 10981 10983
+ 10922 1
+ 10920 10975
= 10985 10986
* 127 1328
* 17 10988
+ 10989 5
+ 10990 1
+ 10989 8
= 10991 10992
all 10993
spec 23 10899 1290
spec 10994 10900 10995
spec 10987 5 10996
subst 10947 10949 10902 10984 10997
refl 10942
law 10999
subst 10946 10941 10902 10998 11000
+ 10923 1
+ 10918 10985
= 11002 11003
* 17 10145
+ 11005 5
+ 11006 1
+ 11005 8
= 11007 11008
all 11009
spec 23 10897 1290
spec 11010 10912 11011
spec 11004 5 11012
subst 10940 10942 10903 11001 11013
refl 10935
law 11015
subst 10939 10934 10903 11014 11016
+ 10924 1
+ 10917 11002
= 11018 11019
* 17 854
+ 11021 5
+ 11022 1
+ 11021 8
= 11023 11024
all 11025
spec 23 10896 1290
spec 11026 10913 11027
spec 11020 5 11028
subst 10933 10935 10904 11017 11029
refl 10929
law 11031
subst 10932 10928 10904 11030 11032
+ 10925 1
+ 1855 11018
= 11034 11035
+ 10962 1
= 11037 2229
all 11038
spec 23 64 1290
spec 11039 10914 11040
spec 11036 5 11041
subst 10927 10929 10905 11033 11042
= 10909 42
= 10908 1
+ 10897 17
+ 64 11046
* 11047 5016
+ 10918 112
+ 1855 11049
* 11050 5070
= 11051 1
+ 64 10896
+ 11053 10913
+ 1855 10917
+ 11055 1
+ 1855 10938
= 11056 11057
spec 11039 10896 11040
spec 11058 10913 11059
* 64 5016
* 11046 5016
+ 11061 11062
* 1855 5070
* 11049 5070
+ 11064 11065
= 11066 1
+ 11053 11062
+ 11055 11065
= 11069 11056
= 11065 1
+ 10897 10899
+ 11072 10900
+ 10918 10920
+ 11074 1
+ 10918 10952
= 11075 11076
spec 11010 10899 11011
spec 11077 10900 11078
* 10897 5016
* 17 5016
+ 11080 11081
* 10918 5070
* 112 5070
+ 11083 11084
= 11085 1
+ 11072 11081
+ 11074 11084
= 11088 11075
= 11084 1
+ 2312 2228
* 112 51
+ 11092 3608
= 11093 10968
spec 53 17 1290
refl 11091
law 11096
subst 11094 2312 17 11095 11097
* 112 289
+ 11092 311
= 11099 11100
* 127 8
+ 4186 4084
= 11102 11103
all 11104
spec 74 17 1290
spec 11105 51 11106
spec 11101 112 11107
subst 11090 11091 10900 11098 11108
refl 11087
law 11110
subst 11089 11081 10900 11109 11111
+ 1 11084
= 11085 11113
= 11083 1
* 10897 51
* 10897 112
+ 11116 11117
* 10918 51
* 10918 127
+ 11119 11120
= 11121 1
+ 10897 11117
+ 10918 11120
= 11124 10945
= 11120 1
* 2228 112
* 1 11127
* 3608 127
* 5 11129
= 11130 59
* 3608 1
* 112 4084
= 11132 11133
all 4960
spec 86 17 1290
spec 11135 112 11136
spec 11134 112 11137
refl 11128
law 11139
subst 11131 11127 10898 11138 11140
* 10918 1
* 5 11132
= 11142 11143
spec 85 2228 4947
spec 11144 112 11145
subst 11126 11128 10899 11141 11146
refl 11123
law 11148
subst 11125 11117 10899 11147 11149
+ 1 11120
= 11121 11151
spec 53 10897 1290
refl 11118
law 11154
subst 11152 11116 10897 11153 11155
subst 11122 11123 11072 11150 11156
* 10918 289
+ 11119 11142
= 11158 11159
* 11005 8
* 11005 5
* 11005 1
+ 11162 11163
= 11161 11164
all 11165
spec 74 10897 1290
spec 11166 51 11167
spec 11160 112 11168
subst 11115 11118 11072 11157 11169
refl 11082
law 11171
subst 11114 11080 11072 11170 11172
subst 11086 11087 11073 11112 11173
* 11049 1
+ 11142 311
= 11175 11176
* 11006 1
+ 11163 59
= 11178 11179
all 11180
spec 80 10897 1290
spec 11181 17 11182
spec 11177 5016 11183
subst 11071 11082 11073 11174 11184
subst 11071 11073 10913 11079 11185
refl 11068
law 11187
subst 11070 11062 10913 11186 11188
+ 1 11065
= 11066 11190
= 11064 1
* 64 51
* 64 112
+ 11193 11194
* 1855 51
* 1855 127
+ 11196 11197
= 11198 1
+ 64 11194
+ 1855 11197
= 11201 1911
* 1855 1
* 5 70
= 11203 11204
spec 85 5 4947
spec 11205 112 11206
refl 11200
law 11208
subst 11202 11194 10896 11207 11209
+ 1 11197
= 11198 11211
spec 53 64 1290
refl 11195
law 11214
subst 11212 11193 64 11213 11215
subst 11199 11200 11053 11210 11216
* 1855 289
+ 11196 11203
= 11218 11219
* 2228 8
* 2228 5
* 2228 1
+ 11222 11223
= 11221 11224
all 11225
spec 74 64 1290
spec 11226 51 11227
spec 11220 112 11228
subst 11192 11195 11053 11217 11229
refl 11063
law 11231
subst 11191 11061 11053 11230 11232
subst 11067 11068 11054 11189 11233
* 11050 1
+ 11203 11175
= 11235 11236
* 10962 1
+ 11223 59
= 11238 11239
all 11240
spec 80 64 1290
spec 11241 11046 11242
spec 11237 5016 11243
subst 11052 11063 11054 11234 11244
subst 11052 11054 10915 11060 11245
* 11047 356
* 11050 618
= 11248 11235
= 618 1
spec 10671 51 10672
= 1 5082
= 5082 1
= 10462 193
add0 112
law 11255
refl 5049
law 11257
subst 11254 4776 112 11256 11258
addS 112 0
law 11260
subst 11253 5049 356 11259 11261
refl 5046
law 11263
subst 11252 5046 356 11262 11264
subst 11250 5046 5016 11251 11265
refl 11247
law 11267
subst 11249 356 5016 11266 11268
* 1 618
= 10908 11270
= 10907 1
+ 64 10897
+ 11273 17
+ 1855 10918
+ 11275 1
+ 1855 10945
= 11276 11277
spec 11039 10897 11040
spec 11278 17 11279
= 10907 5042
= 10906 1
* 1 10955
spec 3202 2228 3203
= 10906 59
= 10891 1
= 10891 42
spec 4951 17 4952
refl 502
law 11289
subst 11287 406 2228 11288 11290
subst 11286 10962 10955 10971 11291
refl 505
law 11293
subst 11285 502 10955 11292 11294
subst 11282 11283 11273 11284 11295
refl 506
law 11297
subst 11281 505 11273 11296 11298
subst 11272 11274 11047 11280 11299
refl 507
law 11301
subst 11271 506 11047 11300 11302
subst 11045 11247 11048 11269 11303
subst 11045 11048 10915 11246 11304
refl 508
law 11306
subst 11044 507 10915 11305 11307
subst 10911 10916 10905 11043 11308
subst 10910 508 10905 11309 11307
+ 10899 10955
+ 10897 11311
+ 10896 11312
+ 64 11313
+ 17 11314
+ 17 3608
+ 10920 11316
+ 10918 11317
+ 10917 11318
+ 1855 11319
+ 112 11320
= 11321 1
+ 17 11313
+ 64 11323
+ 112 11319
+ 1855 11325
= 11326 1911
= 11325 1
+ 17 11312
+ 10896 11329
+ 112 11318
+ 10917 11331
= 11332 10938
= 11331 1
+ 17 11311
+ 10897 11335
+ 112 11317
+ 10918 11337
= 11338 10945
= 11337 1
+ 10899 10956
+ 112 11316
+ 10920 11342
= 11343 10952
refl 11341
law 11345
subst 11344 10956 10901 10961 11346
+ 112 10952
+ 10920 113
= 11348 11349
spec 5078 10899 5079
spec 11350 10955 11351
subst 11340 11341 10902 11347 11352
refl 11336
law 11354
subst 11339 11335 10902 11353 11355
+ 112 10945
+ 10918 113
= 11357 11358
spec 5078 10897 5079
spec 11359 11311 11360
subst 11334 11336 10903 11356 11361
refl 11330
law 11363
subst 11333 11329 10903 11362 11364
+ 112 10938
+ 10917 113
= 11366 11367
spec 5078 10896 5079
spec 11368 11312 11369
subst 11328 11330 10904 11365 11370
refl 11324
law 11372
subst 11327 11323 10904 11371 11373
+ 112 1911
+ 1855 113
= 11375 11376
spec 5078 64 5079
spec 11377 11313 11378
subst 11322 11324 10905 11374 11379
= 10893 113
= 10892 1
+ 1 1039
+ 51 11383
* 11384 10955
+ 5 4943
+ 51 11386
* 11387 11316
= 11388 1
+ 10896 11072
+ 64 11390
+ 10955 11391
+ 10917 11074
+ 1855 11393
+ 11316 11394
= 11395 1
+ 10899 2228
+ 10897 11397
+ 10896 11398
+ 64 11399
+ 5 11400
+ 10920 3608
+ 10918 11402
+ 10917 11403
+ 1855 11404
+ 17 11405
= 11406 1
+ 5 11399
+ 64 11408
+ 17 11404
+ 1855 11410
= 11411 1911
= 11410 1
+ 5 11398
+ 10896 11414
+ 17 11403
+ 10917 11416
= 11417 10938
= 11416 1
+ 5 11397
+ 10897 11420
+ 17 11402
+ 10918 11422
= 11423 10945
+ 17 10952
+ 10920 25
= 11425 11426
spec 1919 10899 1920
spec 11427 2228 11428
refl 11421
law 11430
subst 11424 11420 11311 11429 11431
+ 17 10945
+ 10918 25
= 11433 11434
spec 1919 10897 1920
spec 11435 11397 11436
subst 11419 11421 11312 11432 11437
refl 11415
law 11439
subst 11418 11414 11312 11438 11440
+ 17 10938
+ 10917 25
= 11442 11443
spec 1919 10896 1920
spec 11444 11398 11445
subst 11413 11415 11313 11441 11446
refl 11409
law 11448
subst 11412 11408 11313 11447 11449
spec 1915 11399 1921
subst 11407 11409 11314 11450 11451
+ 2228 11391
+ 5 11453
+ 3608 11394
+ 17 11455
= 11456 25
= 11455 1
+ 2228 11390
+ 64 11459
+ 3608 11393
+ 1855 11461
= 11462 1911
= 11461 1
+ 2228 11072
+ 10896 11465
+ 3608 11074
+ 10917 11467
= 11468 10938
= 11467 1
+ 2228 10899
+ 10897 11471
+ 3608 10920
+ 10918 11473
= 11474 10945
spec 10969 10899 10970
refl 11472
law 11477
subst 11475 11471 11397 11476 11478
+ 3608 10945
+ 10918 10967
= 11480 11481
+ 10145 8
+ 10145 1
+ 5 11484
= 11483 11485
all 11486
spec 34 2228 1290
spec 11487 10897 11488
spec 11482 10899 11489
subst 11470 11472 11398 11479 11490
refl 11466
law 11492
subst 11469 11465 11398 11491 11493
+ 3608 10938
+ 10917 10967
= 11495 11496
spec 11487 10896 11488
spec 11497 11072 11498
subst 11464 11466 11399 11494 11499
refl 11460
law 11501
subst 11463 11459 11399 11500 11502
+ 3608 1911
+ 1855 10967
= 11504 11505
spec 11487 64 11488
spec 11506 11390 11507
subst 11458 11460 11400 11503 11508
refl 11454
law 11510
subst 11457 11453 11400 11509 11511
+ 11316 1
+ 17 10967
= 11513 11514
spec 2296 2228 2297
spec 11515 11391 11516
subst 11396 11454 11401 11512 11517
subst 11396 11401 11314 11452 11518
* 51 10955
* 11383 10955
+ 11520 11521
* 51 11316
* 11386 11316
+ 11523 11524
= 11525 1
+ 10955 11521
+ 11316 11524
= 11528 11513
= 11524 1
+ 10896 10899
+ 11273 11531
+ 10917 10920
+ 11275 11533
= 11534 1
+ 10897 11531
+ 64 11536
+ 10918 11533
+ 1855 11538
= 11539 1911
+ 10918 10938
+ 10917 10945
= 11541 11542
+ 11005 1
+ 5 11544
= 11008 11545
all 11546
spec 34 10897 1290
spec 11547 10896 11548
spec 11543 10899 11549
refl 11537
law 11551
subst 11540 11536 11390 11550 11552
spec 11278 11531 11279
subst 11535 11537 11391 11553 11554
* 1039 10955
+ 11283 11556
* 5 11316
* 4943 11316
+ 11558 11559
= 11560 1
+ 11273 11556
+ 11275 11559
= 11563 11276
= 11559 1
* 1039 5
* 1039 2228
+ 11566 11567
* 4943 17
* 4943 3608
+ 11569 11570
= 11571 1
+ 10896 11567
+ 10917 11570
= 11574 10938
= 11570 1
* 112 2228
* 1 11577
* 127 3608
* 5 11579
= 11580 59
= 11579 1
* 406 112
* 4652 127
= 11584 3973
refl 11583
law 11586
subst 11585 406 2228 11288 11587
= 1 11584
* 4652 1
* 127 311
= 11590 11591
spec 4965 17 4966
spec 11592 112 11593
subst 11589 11583 11577 11594 11587
subst 11582 11583 11127 11588 11595
subst 11582 11127 10898 11138 11596
refl 11578
law 11598
subst 11581 11577 10898 11597 11599
spec 4946 2228 4948
subst 11576 11578 10899 11600 11601
refl 11573
law 11603
subst 11575 11567 10899 11602 11604
+ 1 11570
= 11571 11606
= 11569 1
* 1 148
* 5 146
= 11610 59
spec 4951 5 4952
refl 11609
law 11613
subst 11611 148 10895 11612 11614
spec 4946 5 4948
subst 11608 11609 10896 11615 11616
refl 11568
law 11618
subst 11607 11566 10896 11617 11619
subst 11572 11573 11531 11605 11620
* 4943 25
+ 11569 4944
= 11622 11623
* 17 252
* 11625 8
* 11625 5
* 11625 1
+ 11627 11628
= 11626 11629
all 11630
spec 74 1039 1290
spec 11631 5 11632
spec 11624 2228 11633
subst 11565 11568 11531 11621 11634
refl 11562
law 11636
subst 11564 11556 11531 11635 11637
+ 1 11559
= 11560 11639
refl 11557
law 11641
subst 11640 11283 11273 11284 11642
subst 11561 11562 11532 11638 11643
* 11386 1
+ 59 4944
= 11645 11646
spec 79 1039 2380
spec 11647 10955 11648
subst 11530 11557 11532 11644 11649
subst 11530 11532 11391 11555 11650
refl 11527
law 11652
subst 11529 11521 11391 11651 11653
+ 1 11524
= 11525 11655
= 11523 1
* 51 2228
+ 218 11658
* 51 3608
+ 2409 11660
= 11661 1
+ 5 11658
+ 17 11660
= 11664 25
spec 56 2228 1290
refl 11663
law 11667
subst 11665 11658 2228 11666 11668
+ 1 11660
= 11661 11670
refl 11659
law 11672
subst 11671 218 5 2415 11673
subst 11662 11663 10955 11669 11674
* 51 25
+ 2409 55
= 11676 11677
spec 2432 5 2433
spec 11678 2228 11679
subst 11657 11659 10955 11675 11680
refl 11522
law 11682
subst 11656 11520 10955 11681 11683
subst 11526 11527 11392 11654 11684
* 11387 1
+ 55 11645
= 11686 11687
spec 2447 11383 2448
spec 11688 10955 11689
subst 11389 11522 11392 11685 11690
subst 11389 11392 11314 11519 11691
* 11384 502
* 11387 10891
= 11694 11686
refl 11693
law 11696
subst 11695 502 10955 11292 11697
* 1 10891
= 10892 11699
= 723 1
+ 11383 51
+ 11386 51
= 11703 1
+ 51 1039
+ 1 11705
spec 2572 1039 2574
+ 1039 51
+ 1 11708
+ 4943 51
+ 5 11710
= 11711 8
+ 4943 1
+ 1 4943
= 11713 11714
spec 15 1039 1290
spec 11715 51 11716
refl 11709
law 11718
subst 11712 11708 11705 11717 11719
+ 11386 1
+ 5 11713
= 11721 11722
spec 22 1039 2242
spec 11723 51 11724
subst 11704 11709 11706 11720 11725
subst 11704 11706 11384 11707 11726
s 11383
= 1 11703
+ 11383 0
s 11730
+ 11386 0
s 11732
= 11733 193
add0 11383
law 11735
refl 11731
law 11737
subst 11734 11730 11383 11736 11738
addS 11383 0
law 11740
subst 11704 11731 11728 11739 11741
refl 11702
law 11743
subst 11729 11702 11728 11742 11744
= 723 193
= 625 1
* 5016 1
* 5070 5
= 11749 1
+ 55 311
+ 218 4186
= 11752 1
+ 1 311
+ 5 4186
= 11755 8
refl 11754
law 11757
subst 11756 311 1039 4953 11758
+ 1 4186
= 11752 11760
refl 11751
law 11762
subst 11761 55 1 2673 11763
subst 11753 11754 11383 11759 11764
* 5070 1
+ 55 4084
= 11766 11767
spec 2447 112 2448
spec 11768 1 11769
subst 11750 11751 11383 11765 11770
= 625 64
refl 361
law 11773
subst 11772 356 5016 11266 11774
subst 11747 11748 11383 11771 11775
refl 501
law 11777
subst 11746 361 11383 11776 11778
subst 11701 11728 11702 11745 11779
subst 11701 11702 11384 11727 11780
refl 503
law 11782
subst 11700 501 11384 11781 11783
subst 11382 11693 11385 11698 11784
subst 11382 11385 11314 11692 11785
refl 504
law 11787
subst 11381 503 11314 11786 11788
subst 10894 11315 10905 11380 11789
subst 10894 10905 508 11310 11790
gen 11791
gen 11792
gen 11793
gen 11794
mp 513 10890 11795
intro 11796
imp 480 9669
all 11798
imp 11799 89
all 11800
imp 11801 89
imp 204 11802
all 11803
spec 11803 1 1290
spec 92 1 1290
mp 92 11805 11806
intro 11807
imp 360 9669
all 11809
imp 11810 89
all 11811
imp 11812 89
imp 436 11813
imp 11803 11814
all 11815
= 7 0
imp 11817 89
all 11818
imp 11819 89
imp 11820 491
all 11821
imp 11822 89
all 11823
imp 11824 89
imp 97 11825
ind 11803
* 6 112
s 11828
* 11829 1
* 238 0
s 11831
= 11830 11832
imp 11833 89
all 11834
imp 11835 89
imp 11820 11836
all 11837
spec 11823 0 1290
spec 181 1 1290
imp 97 186
imp 236 11841
= 722 17
imp 11843 89
all 11844
imp 11845 89
imp 108 1417
imp 11846 11847
all 11848
spec 125 193 1290
spec 11849 0 11850
spec 11842 1 11851
mp 11820 11852 1290
mp 97 11853 6335
mp 180 11840 11854
intro 11855
dne 11856
intro 11857
gen 11858
mp 11838 11839 11859
intro 11860
intro 11861
mp 11826 11827 11862
spec 8872 5 8873
mp 102 11864 8875
mp 436 11865 1290
mp 204 1290 11866
= 7 618
imp 11868 89
all 11869
imp 11870 89
* 8356 17
s 11872
= 9679 11873
imp 11874 89
all 11875
imp 11876 89
imp 11871 11877
all 11878
imp 11879 89
all 11880
imp 11881 89
* 441 5
= 11883 9887
imp 11884 89
all 11885
imp 11886 89
imp 11887 89
all 11888
= 113 112
imp 11890 89
all 11891
imp 11892 89
* 571 5
= 11894 9898
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
imp 1270 11901
imp 9826 11902
imp 8354 11903
imp 1222 11904
imp 7913 8400
imp 302 11906
all 11907
* 742 5
s 9923
= 11909 11910
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
imp 436 11917
imp 8481 11918
imp 11908 11919
imp 1542 11920
all 11921
= 59 747
imp 11923 89
all 11924
imp 11925 89
imp 421 11926
imp 302 11927
all 11928
* 775 5
* 7613 1
s 11931
= 11930 11932
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
imp 436 11939
imp 432 11940
imp 11929 11941
imp 1629 11942
all 11943
all 11944
spec 457 112 1290
spec 11945 17 11946
spec 11922 17 11947
spec 11905 5 11948
mp 417 11949 1290
mp 428 11950 1290
spec 92 17 1290
mp 11893 11951 11952
mp 797 11953 1290
= 7 620
imp 11955 89
all 11956
imp 11957 89
* 10028 17
s 11959
= 10060 11960
imp 11961 89
all 11962
imp 11963 89
imp 11958 11964
all 11965
imp 11966 89
all 11967
imp 11968 89
= 7 846
imp 11970 89
all 11971
imp 11972 89
* 8625 1
* 8656 17
s 11975
= 11974 11976
imp 11977 89
all 11978
imp 11979 89
imp 11973 11980
all 11981
imp 11982 89
all 11983
imp 11984 89
* 127 11960
+ 11986 17
* 10028 11987
s 11988
= 10060 11989
imp 11990 89
all 11991
imp 11992 89
imp 11958 11993
all 11994
* 17 9887
+ 11996 1
spec 11983 11997 1290
* 775 1
= 11999 5
imp 12000 89
all 12001
imp 12002 89
s 10137
* 9728 12004
* 112 12004
+ 12006 5
* 8356 12007
s 12008
= 1 11989
* 10028 1
s 12011
* 127 12012
+ 12013 1
* 10028 12014
s 12015
* 10030 12012
= 12016 12017
* 8656 1
s 12019
* 5 12020
+ 12021 1
* 8656 12022
s 12023
* 8656 5
s 12025
* 12026 12020
= 12024 12027
all 12028
spec 468 8356 1290
spec 12029 112 12030
spec 12018 5 12031
refl 12009
law 12033
subst 12010 12009 12005 12032 12034
= 1 127
imp 12036 89
* 10030 11960
= 10060 12038
imp 12039 89
all 12040
imp 12041 89
* 8656 252
s 12043
= 11999 12044
imp 12045 89
all 12046
imp 12047 89
* 12044 5
= 11999 12049
imp 12050 89
all 12051
imp 12052 89
imp 12048 12053
= 9980 17
imp 12055 89
all 12056
imp 12057 89
= 9980 69
imp 12059 89
all 12060
imp 12061 89
imp 12058 12062
all 12063
* 193 569
s 12065
spec 322 12066 1290
spec 12064 9728 12067
spec 12054 12004 12068
= 7 252
imp 12070 89
all 12071
imp 12072 89
= 11974 12044
imp 12074 89
all 12075
imp 12076 89
imp 10057 12077
spec 12078 1 1290
spec 209 127 9618
spec 325 1 1290
spec 324 127 12081
mp 11958 12082 1290
mp 7757 12080 12083
mp 12037 12084 1290
mp 12073 12079 12085
mp 10064 12069 12086
mp 12042 1290 12087
intro 12088
* 8656 112
s 12090
* 12044 12091
= 11974 12092
imp 12093 89
all 12094
imp 12095 89
subst 3889 1 127 1290 3891
* 846 747
s 12098
* 12099 1
= 12100 5
imp 12101 89
all 12102
imp 12103 89
* 12004 9728
= 1 12038
* 10030 1
* 1 10030
= 12107 12108
spec 66 9728 1290
spec 12109 12004 12110
refl 12005
law 12112
subst 12106 12005 12105 12111 12113
* 7583 1
= 12115 11960
imp 12116 89
all 12117
imp 12118 89
= 12100 12091
imp 12120 89
all 12121
imp 12122 89
* 12091 5
= 12100 12124
imp 12125 89
all 12126
imp 12127 89
imp 12123 12128
* 1485 780
s 12130
* 12131 1
= 12132 17
imp 12133 89
all 12134
imp 12135 89
= 12132 69
imp 12137 89
all 12138
imp 12139 89
imp 12136 12140
all 12141
spec 322 7554 1290
spec 12142 12004 12143
spec 12129 9728 12144
* 7554 17
= 12146 12004
spec 12117 17 1290
mp 12147 12148 1290
intro 12149
mp 12119 12145 12150
subst 12104 12105 12005 12114 12151
subst 12096 127 1 12097 12152
mp 12042 1290 12153
intro 12154
mp 12037 12089 12155
intro 12156
dne 12157
subst 12003 12005 12009 12035 12158
intro 12159
gen 12160
mp 11995 11998 12161
intro 12162
mp 11985 1290 12163
intro 12164
gen 12165
mp 11886 1290 12166
intro 12167
dne 12168
mp 11969 1290 12169
intro 12170
gen 12171
mp 11889 11954 12172
intro 12173
dne 12174
mp 11882 1290 12175
intro 12176
gen 12177
mp 11801 11867 12178
intro 12179
dne 12180
intro 12181
intro 12182
gen 12183
mp 11816 11863 12184
mp 11804 11808 12185
intro 12186
intro 12187
gen 12188
gen 12189
mp 500 11797 12190
intro 12191
s 148
* 17 12193
+ 12194 5
* 112 12195
s 12196
= 12197 1
* 5 1344
* 1 12199
+ 3258 1855
+ 12200 12201
+ 51 12202
s 406
* 12204 12193
= 1 12205
= 12205 1
+ 51 1855
+ 51 3258
* 12208 12209
+ 51 2228
+ 51 10895
* 12211 12212
= 12213 1
+ 12200 1855
+ 12209 12215
* 5 10898
+ 12217 2228
+ 12212 12218
= 12219 1
+ 3258 12215
+ 51 12221
+ 10895 12218
+ 51 12223
= 12224 289
+ 12217 1
+ 10895 12226
+ 10895 1
+ 12217 12228
= 12227 12229
+ 6674 8
+ 6674 1
+ 5 12232
= 12231 12233
all 12234
spec 34 3258 1290
spec 12235 12200 12236
spec 12230 1855 12237
refl 12222
law 12239
subst 12225 12221 12202 12238 12240
+ 12212 1
+ 51 12228
= 12242 12243
spec 1966 3258 1967
spec 12244 12215 12245
subst 12220 12222 12203 12241 12246
* 51 12209
* 1855 12209
+ 12248 12249
* 51 12212
* 2228 12212
+ 12251 12252
= 12253 1
+ 12209 12249
+ 12212 12252
= 12256 12242
= 12252 1
+ 1855 12200
+ 1 2228
= 2230 12260
spec 15 1855 1290
spec 12261 12200 12262
* 1855 3258
+ 11196 12264
* 2228 51
* 2228 10895
+ 12266 12267
= 12268 1
+ 1855 12264
+ 2228 12267
= 12271 2230
= 12267 1
* 1 1344
* 5 12274
* 5 1271
* 17 12276
= 12277 1
* 64 1344
spec 11205 1344 11206
* 59 1344
* 69 1271
* 1 1271
= 12282 12283
= 70 3258
spec 66 5 1290
spec 12285 1 12286
refl 12281
law 12288
subst 12284 59 64 12287 12289
= 1 12282
* 148 1
* 112 59
= 12292 12293
all 12294
spec 86 5 1290
spec 12295 1 12296
spec 84 1344 12297
subst 12291 12281 12275 12298 12289
subst 12278 12281 12279 12290 12299
subst 12278 12279 12200 12280 12300
* 17 3258
* 5 12302
* 112 10895
* 17 12304
= 12305 70
= 12304 1
* 3258 17
* 10895 1
* 5 311
= 12309 12310
spec 85 17 4947
spec 12311 17 12312
* 70 17
* 148 112
= 12315 1039
= 311 1039
spec 66 17 1290
spec 12317 1 12318
refl 12314
law 12320
subst 12316 70 3258 12319 12321
= 1 12315
spec 11135 1 11136
spec 12294 17 12324
subst 12323 12314 12302 12325 12321
subst 12307 12314 12308 12322 12326
subst 12307 12308 12274 12313 12327
refl 12303
law 12329
subst 12306 12302 12274 12328 12330
* 17 311
= 11223 12332
spec 12295 17 12296
spec 12333 3258 12334
subst 12273 12303 12275 12331 12335
subst 12273 12275 12200 12301 12336
refl 12270
law 12338
subst 12272 12264 12200 12337 12339
+ 1 12267
= 12268 12341
spec 53 1855 1290
refl 12265
law 12344
subst 12342 11196 1855 12343 12345
subst 12269 12270 12259 12340 12346
* 2228 289
+ 12266 11223
= 12348 12349
* 3608 8
* 3608 5
+ 12352 11132
= 12351 12353
all 12354
spec 74 1855 1290
spec 12355 51 12356
spec 12350 3258 12357
subst 12258 12265 12259 12347 12358
subst 12258 12259 12215 12263 12359
refl 12255
law 12361
subst 12257 12249 12215 12360 12362
+ 1 12252
= 12253 12364
= 12251 1
* 51 3258
+ 2407 12367
* 51 10895
+ 2407 12369
= 12370 1
+ 51 12367
+ 51 12369
= 12373 289
spec 56 3258 1290
refl 12372
law 12376
subst 12374 12367 3258 12375 12377
+ 1 12369
= 12370 12379
refl 12368
law 12381
subst 12380 2407 51 2421 12382
subst 12371 12372 12209 12378 12383
spec 2428 3258 2434
subst 12366 12368 12209 12384 12385
refl 12250
law 12387
subst 12365 12248 12209 12386 12388
subst 12254 12255 12216 12363 12389
* 12211 1
+ 55 11223
= 12391 12392
spec 2447 1855 2448
spec 12393 12209 12394
subst 12214 12250 12216 12390 12395
subst 12214 12216 12203 12247 12396
* 12208 459
* 12211 12193
= 12399 12391
= 12193 1
+ 3258 51
+ 1 10895
= 12228 12403
spec 15 3258 1290
spec 12404 51 12405
s 3258
+ 10895 51
= 1 12408
= 12408 1
+ 3258 0
s 12411
+ 10895 0
s 12413
= 12414 193
add0 3258
law 12416
refl 12412
law 12418
subst 12415 12411 3258 12417 12419
addS 3258 0
law 12421
subst 12410 12412 12407 12420 12422
refl 12402
law 12424
subst 12409 12402 12407 12423 12425
= 12193 193
refl 459
law 12428
subst 12427 70 3258 12319 12429
subst 12401 12407 12402 12426 12430
subst 12401 12402 12209 12406 12431
refl 12398
law 12433
subst 12400 459 12209 12432 12434
* 1 12193
= 12205 12436
= 12204 1
+ 1855 51
spec 12261 51 12262
s 1855
+ 2228 51
= 1 12442
= 12442 1
+ 1855 0
s 12445
+ 2228 0
s 12447
= 12448 193
add0 1855
law 12450
refl 12446
law 12452
subst 12449 12445 1855 12451 12453
addS 1855 0
law 12455
subst 12444 12446 12441 12454 12456
refl 12439
law 12458
subst 12443 12439 12441 12457 12459
= 12204 193
spec 12317 5 12318
refl 464
law 12463
subst 12461 69 1855 12462 12464
subst 12438 12441 12439 12460 12465
subst 12438 12439 12208 12440 12466
refl 465
law 12468
subst 12437 464 12208 12467 12469
subst 12207 12398 12210 12435 12470
subst 12207 12210 12203 12397 12471
subst 12206 465 12203 12472 12469
+ 12202 51
+ 10895 2228
+ 12217 12475
+ 12476 51
= 12477 1
+ 51 12201
+ 12200 12479
+ 12217 289
+ 51 12226
= 12481 12482
* 17 10919
+ 12484 8
+ 12484 1
+ 5 12486
= 12485 12487
all 12488
spec 34 12200 1290
spec 12489 51 12490
spec 12483 12201 12491
+ 12201 51
+ 12200 12493
+ 12475 51
+ 12217 12495
= 12496 12226
= 12495 1
+ 3258 12208
+ 10895 289
= 12500 12243
spec 12235 51 12236
spec 12501 1855 12502
+ 3258 12439
+ 10895 12442
= 12505 12228
refl 12504
law 12507
subst 12506 12439 12208 12440 12508
+ 12475 1
+ 10895 2230
= 12510 12511
+ 6674 5
+ 12513 1
= 12514 12231
all 12515
spec 23 3258 1290
spec 12516 1855 12517
spec 12512 51 12518
subst 12498 12504 12499 12509 12519
subst 12498 12499 12479 12503 12520
refl 12494
law 12522
subst 12497 12493 12479 12521 12523
+ 12476 1
+ 12217 12510
= 12525 12526
+ 12484 5
+ 12528 1
= 12529 12485
all 12530
spec 23 12200 1290
spec 12531 12201 12532
spec 12527 51 12533
subst 12478 12494 12480 12524 12534
subst 12478 12480 12203 12492 12535
s 12202
= 1 12477
+ 12202 0
s 12539
+ 12476 0
s 12541
= 12542 193
add0 12202
law 12544
refl 12540
law 12546
subst 12543 12539 12202 12545 12547
addS 12202 0
law 12549
subst 12478 12540 12537 12548 12550
refl 12474
law 12552
subst 12538 12474 12537 12551 12553
= 12197 193
= 12196 1
* 1 1855
+ 12557 5
+ 1 12558
* 17 12559
* 5 2228
+ 12561 17
+ 5 12562
* 112 12563
= 12564 1
* 17 12558
+ 70 12566
* 112 12562
+ 148 12568
= 12569 1
+ 3258 12566
+ 10895 12568
= 12572 12228
= 12568 1
* 17 12557
+ 12575 69
* 112 12561
+ 12577 406
= 12578 1
+ 12200 69
+ 12217 406
= 12581 12226
refl 12580
law 12583
subst 12582 69 1855 12462 12584
+ 1 406
= 12578 12586
= 12577 1
* 17 1855
* 1 12589
* 5 11577
= 12591 59
= 11577 1
* 1855 17
spec 12333 17 12334
* 69 17
= 11583 1039
refl 12596
law 12598
subst 12597 69 1855 12462 12599
= 1 11583
* 406 1
* 112 70
= 12602 12603
spec 11135 5 11136
spec 12604 17 12605
subst 12601 12596 12589 12606 12599
subst 12593 12596 12594 12600 12607
subst 12593 12594 12199 12595 12608
refl 12590
law 12610
subst 12592 12589 12199 12609 12611
* 3258 1855
spec 12311 1855 12312
* 70 1855
* 148 2228
= 12616 10897
refl 12615
law 12618
subst 12617 70 3258 12319 12619
= 1 12616
spec 12294 1855 12324
subst 12621 12615 12575 12622 12619
subst 12588 12615 12613 12620 12623
subst 12588 12613 12590 12614 12624
subst 12588 12590 12200 12612 12625
refl 12576
law 12627
subst 12587 12575 12200 12626 12628
subst 12579 12580 12215 12585 12629
+ 12561 1
* 112 12631
+ 12577 311
= 12632 12633
spec 11105 12557 11106
spec 12634 5 12635
subst 12574 12576 12215 12630 12636
refl 12571
law 12638
subst 12573 12566 12215 12637 12639
+ 1 12568
= 12569 12641
refl 12567
law 12643
subst 12642 70 3258 12319 12644
subst 12570 12571 12221 12640 12645
spec 11105 1 11106
spec 2325 12558 12647
subst 12565 12567 12221 12646 12648
subst 12565 12221 12202 12238 12649
= 12196 311
= 12195 1
+ 12558 1
+ 12562 5
= 12654 1
+ 12557 13
+ 12561 8
+ 5 12631
= 12657 12658
* 17 3608
+ 12660 8
+ 12660 1
+ 5 12662
= 12661 12663
all 12664
spec 34 12557 1290
spec 12665 1 12666
spec 12659 5 12667
+ 12557 8
+ 12561 18
= 12670 12631
refl 12669
law 12672
subst 12671 8 13 2735 12673
+ 12562 1
+ 12561 25
= 12675 12676
+ 12660 5
+ 12678 1
= 12679 12661
all 12680
spec 23 12557 1290
spec 12681 5 12682
spec 12677 1 12683
subst 12655 12669 12656 12674 12684
subst 12655 12656 12559 12668 12685
= 12195 13
= 12194 1
* 5 12209
* 17 12212
= 12690 1
+ 5 12557
spec 2506 12557 2507
* 5 3258
+ 2310 12694
* 17 10895
+ 2312 12696
= 12697 1
+ 5 12694
+ 17 12696
= 12700 25
= 12696 1
* 64 17
spec 11205 17 11206
* 59 17
* 69 112
= 12706 1039
refl 12705
law 12708
subst 12707 59 64 12287 12709
= 1 12706
spec 84 17 12297
subst 12711 12705 12694 12712 12709
subst 12702 12705 12703 12710 12713
subst 12702 12703 12557 12704 12714
refl 12699
law 12716
subst 12701 12694 12557 12715 12717
+ 1 12696
= 12697 12719
refl 12695
law 12721
subst 12720 2310 5 2316 12722
subst 12698 12699 12692 12718 12723
spec 2322 3258 2328
subst 12691 12695 12692 12724 12725
subst 12691 12692 12558 12693 12726
= 12194 70
refl 460
law 12729
subst 12728 459 12209 12432 12730
subst 12688 12689 12558 12727 12731
refl 461
law 12733
subst 12687 460 12558 12732 12734
subst 12652 12653 12559 12686 12735
refl 462
law 12737
subst 12651 461 12559 12736 12738
subst 12556 12560 12202 12650 12739
refl 463
law 12741
subst 12555 462 12202 12740 12742
subst 12198 12537 12474 12554 12743
subst 12198 12474 12203 12536 12744
subst 12198 12203 465 12473 12745
gen 12746
gen 12747
gen 12748
mp 469 12192 12749
intro 12750
* 6925 5
* 7554 1
s 12753
= 12752 12754
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
all 12759
imp 12760 89
= 58 252
imp 12762 89
all 12763
spec 8353 193 1290
spec 293 1 1290
mp 293 12765 12766
= 113 127
imp 12768 89
all 12769
imp 12770 89
imp 692 186
imp 8204 12772
spec 11849 17 11850
spec 12773 112 12774
= 1787 17
spec 478 5 1290
+ 6 17
= 12778 1
+ 168 5
= 1 12780
= 12780 1
= 12780 13
refl 7
law 12784
subst 12783 6 1835 2528 12785
subst 12782 1963 2536 2740 12786
subst 12781 7 2536 12787 12785
+ 289 5
spec 1966 1 1967
spec 1965 5 12790
= 12778 42
= 6 1
spec 15 1 1290
spec 14 51 12794
= 1 2505
= 2505 1
+ 1 0
s 12798
= 2513 193
add0 1
law 12801
refl 12799
law 12803
subst 12800 12798 1 12802 12804
addS 1 0
law 12806
subst 12797 12799 193 12805 12807
refl 3236
law 12809
subst 12796 3236 193 12808 12810
subst 12793 3236 289 12795 12811
refl 1787
law 12813
subst 12792 193 289 12812 12814
subst 12779 12789 2536 12791 12815
subst 12779 2536 7 12788 12816
subst 12779 7 17 1290 12817
mp 12776 12777 12818
intro 12819
mp 480 12775 12820
mp 12771 12821 1290
mp 1270 12767 12822
* 8503 5
s 12115
= 12824 12825
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
* 6925 1
* 6924 6924
* 6924 12834
s 12835
= 12833 12836
imp 12837 89
all 12838
= 289 6924
imp 12840 89
all 12841
imp 12842 89
spec 404 437 1290
= 289 625
imp 12845 89
all 12846
imp 12847 89
imp 302 12848
imp 9834 12849
spec 309 168 1290
spec 12850 252 12851
mp 9830 12852 9865
mp 1542 12853 1290
mp 12843 12844 12854
* 620 747
s 12856
* 12857 5
s 12100
= 12858 12859
imp 12860 89
all 12861
imp 12862 89
imp 12863 89
all 12864
imp 12865 89
* 618 17
* 618 8502
* 12867 12868
+ 12869 5
* 8503 12870
= 12871 12825
imp 12872 89
all 12873
imp 12874 89
* 356 6924
* 4284 12876
+ 12877 1
spec 12864 12878 1290
* 6925 12878
* 7554 12877
s 12881
= 12880 12882
spec 12873 12877 1290
= 12871 1
* 6925 12877
+ 12886 12833
* 8503 12869
+ 12888 12824
= 12889 1
+ 12886 12836
* 8502 8502
* 8502 12892
s 12893
+ 12888 12894
= 12895 1
* 570 12877
s 12897
+ 12886 12898
* 7492 12869
s 12900
+ 12888 12901
= 12902 1
+ 6925 570
* 12904 12877
s 12905
+ 8503 7492
* 12907 12869
s 12908
* 1 12869
s 12910
= 12909 12911
= 1 7583
= 7583 1
+ 356 168
* 12915 569
s 12916
+ 618 356
* 12918 576
s 12919
= 12920 1
+ 6924 570
s 12922
= 1 12907
+ 8503 1
+ 8502 1
s 12926
= 12925 12927
spec 11 6924 1290
spec 12928 570 12929
refl 12904
law 12931
subst 12924 12904 12923 12930 12932
= 12920 193
* 12918 1
+ 628 361
= 12935 12936
* 1779 1
+ 9098 59
= 12938 12939
all 12940
spec 80 356 1290
spec 12941 168 12942
spec 12937 569 12943
refl 12917
law 12945
subst 12934 12916 12922 12944 12946
subst 12921 12923 12904 12933 12947
s 4839
= 7583 12949
+ 356 17
s 12951
= 1 12918
addS 356 17
law 12954
refl 12915
law 12956
subst 12953 12915 12952 12955 12957
= 620 193
+ 618 112
= 1 12960
refl 12951
law 12962
subst 12961 12951 127 1290 12963
refl 618
law 12965
subst 12959 127 12951 12964 12966
subst 10458 12952 12915 12958 12967
refl 7554
law 12969
subst 12950 618 12915 12968 12970
subst 12914 12917 12904 12948 12971
subst 12913 7554 12904 12972 12970
refl 12906
law 12974
subst 12912 12904 7554 12973 12975
+ 12886 12897
s 12977
+ 12888 12900
s 12979
= 12980 193
= 1 12908
* 12907 1
* 8503 1
* 7492 1
+ 12984 12985
= 12983 12986
+ 12857 5
* 12988 1
* 12857 1
+ 12990 59
= 12989 12991
all 12992
spec 80 6925 1290
spec 12993 570 12994
spec 12987 12877 12995
refl 12905
law 12997
subst 12982 12905 12977 12996 12998
refl 12978
law 13000
subst 12981 12977 12905 12999 13001
addS 12886 12897
law 13003
subst 12903 12978 12906 13002 13004
subst 12903 12906 12882 12976 13005
+ 12888 193
= 12895 13007
= 1 12900
= 12900 1
* 168 4284
* 569 12876
* 13011 13012
* 576 12868
* 1 13014
= 13015 12893
* 356 12867
= 1 13017
= 13017 1
* 168 5
* 356 13020
* 356 17
* 618 13022
= 13023 628
refl 13021
law 13025
subst 13024 13020 569 1290 13026
+ 12561 10895
+ 1855 13028
+ 5 13029
= 1 13023
= 13023 1
* 5016 2216
* 5070 10900
= 13034 1
+ 2216 13028
+ 10900 1
+ 17 2230
= 13037 13038
spec 2296 1855 2297
spec 13039 13028 13040
* 51 2216
* 112 2216
+ 13042 13043
* 51 10900
* 127 10900
+ 13045 13046
= 13047 1
+ 2216 13043
+ 10900 13046
= 13050 13037
= 13046 1
+ 10895 12561
+ 1 6674
= 12232 13054
spec 15 10895 1290
spec 13055 12561 13056
* 112 1855
+ 148 13058
* 127 2228
+ 146 13060
= 13061 1
+ 10895 13058
+ 6674 13060
= 13064 12232
= 13060 1
* 5 406
* 17 4652
= 13068 70
refl 13067
law 13070
subst 13069 406 2228 11288 13071
* 10895 17
* 6674 1
* 17 4084
= 13074 13075
spec 12295 112 12296
spec 13076 17 13077
* 148 17
* 146 112
= 13080 1039
refl 13079
law 13082
subst 13081 148 10895 11612 13083
= 1 13080
* 146 1
* 127 70
= 13086 13087
spec 4965 5 4966
spec 13088 17 13089
subst 13085 13079 13058 13090 13083
subst 13066 13079 13073 13084 13091
subst 13066 13073 13067 13078 13092
subst 13066 13067 12561 13072 13093
refl 13063
law 13095
subst 13065 13058 12561 13094 13096
+ 1 13060
= 13061 13098
refl 13059
law 13100
subst 13099 148 10895 11612 13101
subst 13062 13063 13053 13097 13102
* 127 25
+ 146 4084
= 13104 13105
* 252 8
+ 4961 4089
= 13107 13108
all 13109
spec 74 112 1290
spec 13110 5 13111
spec 13106 1855 13112
subst 13052 13059 13053 13103 13113
subst 13052 13053 13028 13057 13114
refl 13049
law 13116
subst 13051 13043 13028 13115 13117
+ 1 13046
= 13047 13119
= 13045 1
* 51 1855
+ 218 13122
+ 2409 11658
= 13124 1
+ 5 13122
+ 17 11658
= 13127 25
spec 56 1855 1290
refl 13126
law 13130
subst 13128 13122 1855 13129 13131
+ 1 11658
= 13124 13133
refl 13123
law 13135
subst 13134 218 5 2415 13136
subst 13125 13126 2216 13132 13137
spec 11678 1855 11679
subst 13121 13123 2216 13138 13139
refl 13044
law 13141
subst 13120 13042 2216 13140 13142
subst 13048 13049 13036 13118 13143
spec 11768 2216 11769
subst 13035 13044 13036 13144 13145
subst 13035 13036 13030 13041 13146
* 5016 13020
* 5070 13022
= 13149 11766
= 13022 1
* 1844 5
* 5016 17
= 13153 1
+ 218 69
+ 2409 406
= 13156 1
+ 5 69
+ 17 406
= 13159 25
refl 13158
law 13161
subst 13160 69 1855 12462 13162
= 13156 12586
refl 13155
law 13165
subst 13164 218 5 2415 13166
subst 13157 13158 2216 13163 13167
= 11748 11751
spec 2447 17 2448
spec 13169 5 13170
subst 13154 13155 2216 13168 13171
= 13022 3258
refl 13020
law 13174
subst 13173 168 1844 5060 13175
subst 13151 13152 2216 13172 13176
refl 13148
law 13178
subst 13150 13020 2216 13177 13179
* 1 13022
= 13023 13181
subst 13182 356 5016 11266 13026
subst 13032 13148 13033 13180 13183
subst 13032 13033 13030 13147 13184
subst 13031 13021 13030 13185 13026
+ 5 10895
* 1844 13187
+ 17 6674
* 5016 13189
= 13190 1
+ 1855 12561
+ 13187 13192
+ 2228 12660
+ 13189 13194
= 13195 1
+ 10895 13192
+ 5 13197
+ 6674 13194
+ 17 13199
= 13200 25
= 13199 1
+ 1855 13053
+ 6674 12660
+ 2228 13204
= 13205 2230
refl 13203
law 13207
subst 13206 13053 13028 13057 13208
+ 6674 2230
+ 2228 12232
= 13210 13211
+ 854 8
+ 854 1
+ 5 13214
= 13213 13215
all 13216
spec 34 10895 1290
spec 13217 1855 13218
spec 13212 12561 13219
subst 13202 13203 13029 13209 13220
refl 13198
law 13222
subst 13201 13197 13029 13221 13223
+ 13189 1
+ 17 12232
= 13225 13226
spec 2296 10895 2297
spec 13227 13192 13228
subst 13196 13198 13030 13224 13229
* 51 13187
* 17 13187
+ 13231 13232
* 51 13189
* 112 13189
+ 13234 13235
= 13236 1
+ 13187 13232
+ 13189 13235
= 13239 13225
= 13235 1
+ 69 12696
* 112 6674
+ 406 13243
= 13244 1
+ 1855 12696
+ 2228 13243
= 13247 2230
= 13243 1
* 1855 112
spec 12333 112 12334
* 406 127
= 13252 3973
refl 12706
law 13254
subst 13253 69 1855 12462 13255
= 1 13252
spec 12604 112 12605
subst 13257 12706 12696 13258 13255
subst 13249 12706 13250 13256 13259
subst 13249 13250 12561 13251 13260
refl 13246
law 13262
subst 13248 12696 12561 13261 13263
+ 1 13243
= 13244 13265
refl 13242
law 13267
subst 13266 69 1855 12462 13268
subst 13245 13246 13192 13264 13269
* 112 25
+ 406 311
= 13271 13272
spec 11105 5 11106
spec 13273 10895 13274
subst 13241 13242 13192 13270 13275
refl 13238
law 13277
subst 13240 13232 13192 13276 13278
+ 1 13235
= 13236 13280
= 13234 1
+ 218 12369
* 51 6674
+ 2409 13284
= 13285 1
+ 5 12369
+ 17 13284
= 13288 25
spec 56 10895 1290
refl 13287
law 13291
subst 13289 12369 10895 13290 13292
+ 1 13284
= 13285 13294
refl 13283
law 13296
subst 13295 218 5 2415 13297
subst 13286 13287 13187 13293 13298
spec 11678 10895 11679
subst 13282 13283 13187 13299 13300
refl 13233
law 13302
subst 13281 13231 13187 13301 13303
subst 13237 13238 13193 13279 13304
spec 13169 13187 13170
subst 13191 13233 13193 13305 13306
subst 13191 13193 13030 13230 13307
* 1844 4284
* 5016 12867
= 13310 11748
= 12867 1
* 5016 5
* 5070 17
= 13314 1
+ 218 148
+ 2409 146
= 13317 1
+ 5 148
+ 17 146
= 13320 25
refl 13319
law 13322
subst 13321 148 10895 11612 13323
+ 1 146
= 13317 13325
refl 13316
law 13327
subst 13326 218 5 2415 13328
subst 13318 13319 13187 13324 13329
spec 11768 5 11769
subst 13315 13316 13187 13330 13331
= 12867 3258
refl 4284
law 13334
subst 13333 356 5016 11266 13335
subst 13312 13313 13187 13332 13336
refl 13309
law 13338
subst 13311 4284 13187 13337 13339
* 1 12867
= 13017 13341
refl 13011
law 13343
subst 13342 168 1844 5060 13344
subst 13019 13309 13188 13340 13345
subst 13019 13188 13030 13308 13346
subst 13019 13030 13021 13186 13347
subst 13019 13021 6924 13027 13348
subst 13018 13011 6924 13349 13344
* 8502 1
= 13351 12893
= 1 13014
= 13014 1
* 569 356
* 13355 6924
* 576 618
* 13357 8502
* 1 8502
= 13358 13359
* 576 1
= 13361 4839
spec 66 569 1290
spec 13362 356 13363
refl 13356
law 13365
subst 13360 13355 6924 13364 13366
= 1 13358
* 13357 1
* 576 628
= 13369 13370
* 747 5
* 13372 1
* 747 59
= 13373 13374
all 13375
spec 86 569 1290
spec 13376 356 13377
spec 13371 6924 13378
subst 13368 13356 13012 13379 13366
subst 13354 13356 12834 13367 13380
refl 13012
law 13382
subst 13353 13012 12834 13381 13383
refl 12835
law 13385
subst 13352 12834 13012 13384 13386
subst 13016 6924 13011 13350 13387
* 12867 1
* 7492 13389
* 13017 13361
= 13390 13391
* 7538 59
* 747 1
* 625 13394
= 13393 13395
all 13396
* 5699 59
* 1012 70
= 13398 13399
all 13400
all 13401
spec 412 168 1290
spec 13402 569 13403
spec 13397 4284 13404
spec 13392 12876 13405
subst 13010 13013 12835 13388 13406
refl 12897
law 13408
subst 13009 12897 12835 13407 13409
refl 12891
law 13411
subst 13008 12835 12897 13410 13412
subst 12896 12899 12882 13006 13413
+ 12888 1
= 12889 13415
refl 12887
law 13417
subst 13416 12833 12836 1290 13418
subst 12890 12891 12882 13414 13419
+ 12869 1
* 8503 13421
+ 12888 12984
= 13422 13423
* 12857 8
+ 12858 12990
= 13425 13426
all 13427
spec 74 6925 1290
spec 13428 12877 13429
spec 13424 1 13430
subst 12885 12887 12882 13420 13431
mp 12883 12884 13432
intro 13433
mp 12875 12879 13434
intro 13435
mp 12866 1290 13436
intro 13437
gen 13438
mp 12839 12855 13439
intro 13440
dne 13441
mp 12832 1290 13442
intro 13443
gen 13444
mp 12764 12823 13445
intro 13446
dne 13447
mp 12761 1290 13448
intro 13449
gen 13450
mp 435 1290 13451
intro 13452
dne 13453
intro 13454
intro 13455
intro 13456
intro 13457
gen 13458
gen 13459
gen 13460
gen 13461
mp 458 12751 13462
intro 13463
* 4652 69
= 13465 1
* 112 83
* 112 69
* 127 13468
= 13469 1
* 112 11204
* 146 148
= 1 13472
spec 13088 70 13089
refl 408
law 13475
subst 13473 408 13471 13474 13476
= 13469 4084
= 13468 1
* 17 148
= 1 13480
= 13480 1
= 13480 70
refl 11204
law 13484
subst 13483 70 3258 12319 13485
subst 13482 12694 12557 12715 13486
subst 13481 11204 12557 13487 13485
* 17 64
= 13058 1
* 1 69
= 13067 59
refl 13491
law 13493
subst 13492 69 1855 12462 13494
* 3258 5
spec 12311 5 12312
* 70 5
= 13079 3258
refl 13498
law 13500
subst 13499 70 3258 12319 13501
= 1 13079
spec 12294 5 12324
subst 13503 13498 13489 13504 13501
subst 13490 13498 13496 13502 13505
subst 13490 13496 13491 13497 13506
subst 13490 13491 12557 13495 13507
= 13468 311
refl 83
law 13510
subst 13509 59 64 12287 13511
subst 13479 13489 12557 13508 13512
subst 13479 12557 11204 13488 13513
refl 13467
law 13515
subst 13478 83 11204 13514 13516
subst 13470 13471 408 13477 13517
spec 11592 59 11593
subst 13466 13467 408 13518 13519
gen 13520
gen 13521
gen 13522
gen 13523
mp 413 13464 13524
intro 13525
spec 395 1 1290
mp 302 13527 1290
* 168 1
* 17 1344
s 13530
= 13529 13531
imp 13532 89
all 13533
imp 13534 89
s 59
* 6 13536
= 13537 399
spec 13533 13536 1290
s 64
* 193 13540
* 1 1788
s 13542
= 13541 13543
subst 4024 5 193 1290 4032
* 6 5
s 13546
* 1820 13547
= 13548 1
+ 1788 13542
+ 1788 13550
+ 1788 13551
+ 1 13552
+ 1 13553
+ 1 13554
+ 51 13555
+ 51 13556
* 193 193
* 193 13558
s 13559
* 6 3381
s 13561
= 1 13562
= 13562 1
+ 13556 51
+ 397 398
+ 397 13566
+ 397 13567
+ 5 13568
+ 5 13569
+ 5 13570
+ 51 13571
+ 13572 51
= 13573 1
+ 13555 51
+ 51 13575
+ 13571 51
+ 51 13577
= 13578 289
= 13577 1
+ 51 13554
+ 1 13581
spec 2572 13554 2574
+ 13554 51
+ 1 13584
+ 13570 51
+ 5 13586
= 13587 8
= 13586 1
+ 51 13553
+ 1 13590
spec 2572 13553 2574
+ 13553 51
+ 1 13593
+ 13569 51
+ 5 13595
= 13596 8
= 13595 1
+ 51 13552
+ 1 13599
spec 2572 13552 2574
+ 13552 51
+ 1 13602
+ 13568 51
+ 5 13604
= 13605 8
= 13604 1
+ 51 13551
+ 1788 13608
+ 397 289
+ 397 1
+ 51 13611
= 13610 13612
all 2944
spec 34 1788 1290
spec 13614 51 13615
spec 13613 13551 13616
+ 13551 51
+ 1788 13618
+ 13567 51
+ 397 13620
= 13621 13611
= 13620 1
+ 51 13550
+ 1788 13624
spec 13613 13550 13616
+ 13550 51
+ 1788 13627
+ 13566 51
+ 397 13629
= 13630 13611
= 13629 1
+ 51 13542
+ 1788 13633
spec 13613 13542 13616
+ 13542 51
+ 1788 13636
+ 398 51
+ 397 13638
= 13639 13611
+ 398 1
+ 1 398
= 13641 13642
spec 15 13542 1290
spec 13643 51 13644
refl 13637
law 13646
subst 13640 13636 13633 13645 13647
+ 13566 1
+ 397 13641
= 13649 13650
+ 1344 5
+ 13652 1
= 13653 2942
all 13654
spec 23 1788 1290
spec 13655 13542 13656
spec 13651 51 13657
subst 13632 13637 13634 13648 13658
subst 13632 13634 13624 13635 13659
refl 13628
law 13661
subst 13631 13627 13624 13660 13662
+ 13567 1
+ 397 13649
= 13664 13665
spec 13655 13550 13656
spec 13666 51 13667
subst 13623 13628 13625 13663 13668
subst 13623 13625 13608 13626 13669
refl 13619
law 13671
subst 13622 13618 13608 13670 13672
+ 13568 1
+ 397 13664
= 13674 13675
spec 13655 13551 13656
spec 13676 51 13677
subst 13607 13619 13609 13673 13678
subst 13607 13609 13599 13617 13679
refl 13603
law 13681
subst 13606 13602 13599 13680 13682
+ 13569 1
+ 5 13674
= 13684 13685
spec 22 13552 2242
spec 13686 51 13687
subst 13598 13603 13600 13683 13688
subst 13598 13600 13590 13601 13689
refl 13594
law 13691
subst 13597 13593 13590 13690 13692
+ 13570 1
+ 5 13684
= 13694 13695
spec 22 13553 2242
spec 13696 51 13697
subst 13589 13594 13591 13693 13698
subst 13589 13591 13581 13592 13699
refl 13585
law 13701
subst 13588 13584 13581 13700 13702
+ 13571 1
+ 5 13694
= 13704 13705
spec 22 13554 2242
spec 13706 51 13707
subst 13580 13585 13582 13703 13708
subst 13580 13582 13556 13583 13709
refl 13576
law 13711
subst 13579 13575 13556 13710 13712
+ 13572 1
+ 51 13704
= 13714 13715
spec 1966 13555 1967
spec 13716 51 13717
subst 13574 13576 13557 13713 13718
s 13556
= 1 13573
+ 13556 0
s 13722
+ 13572 0
s 13724
= 13725 193
add0 13556
law 13727
refl 13723
law 13729
subst 13726 13722 13556 13728 13730
addS 13556 0
law 13732
subst 13574 13723 13720 13731 13733
refl 13565
law 13735
subst 13721 13565 13720 13734 13736
= 13562 193
= 13561 1
+ 1 1788
+ 1 13740
+ 51 13741
* 289 13742
* 1835 3385
= 13744 1
+ 1 13551
+ 13742 13746
+ 5 13567
+ 3385 13748
= 13749 1
+ 13741 13746
+ 51 13751
+ 2823 13748
+ 51 13753
= 13754 289
= 13753 1
+ 13740 13746
+ 1 13757
+ 2268 13748
+ 5 13759
= 13760 8
= 13759 1
+ 1788 13746
+ 1 13763
+ 397 13748
+ 5 13765
= 13766 8
+ 397 8
+ 5 13611
= 13768 13769
spec 13614 1 13615
spec 13770 13551 13771
refl 13764
law 13773
subst 13767 13763 13553 13772 13774
+ 2268 1
= 13776 13769
spec 22 1788 2242
spec 13777 13746 13778
subst 13762 13764 13554 13775 13779
refl 13758
law 13781
subst 13761 13757 13554 13780 13782
+ 2823 1
+ 5 13776
= 13784 13785
spec 22 13740 2242
spec 13786 13746 13787
subst 13756 13758 13555 13783 13788
refl 13752
law 13790
subst 13755 13751 13555 13789 13791
+ 3385 1
+ 51 13784
= 13793 13794
spec 1966 13741 1967
spec 13795 13746 13796
subst 13750 13752 13556 13792 13797
* 51 13742
* 1 13742
+ 13799 13800
* 51 3385
* 5 3385
+ 13802 13803
= 13804 1
+ 13742 13800
+ 3385 13803
= 13807 13793
= 13803 1
* 1 13741
+ 52 13810
* 5 2823
+ 2310 13812
= 13813 1
+ 1 13810
+ 5 13812
= 13816 8
= 13812 1
* 1 13740
+ 1788 13819
* 5 2268
+ 397 13821
= 13822 13611
* 5 8
+ 397 59
= 13824 13825
spec 73 1 2369
spec 13826 1788 13827
refl 13820
law 13829
subst 13823 13819 13550 13828 13830
spec 13826 13740 13827
subst 13818 13820 13551 13831 13832
refl 13815
law 13834
subst 13817 13810 13551 13833 13835
+ 1 13812
= 13813 13837
refl 13811
law 13839
subst 13838 52 1 2362 13840
subst 13814 13815 13746 13836 13841
spec 2368 13741 2370
subst 13809 13811 13746 13842 13843
refl 13806
law 13845
subst 13808 13800 13746 13844 13846
+ 1 13803
= 13804 13848
= 13802 1
* 51 13741
+ 2407 13851
* 51 2823
+ 2407 13853
= 13854 1
+ 51 13851
+ 51 13853
= 13857 289
= 13853 1
* 51 13740
+ 55 13860
* 51 2268
+ 218 13862
= 13863 1
+ 1 13860
+ 5 13862
= 13866 8
= 13862 1
* 51 1788
+ 55 13869
* 51 397
+ 218 13871
= 13872 1
+ 1 13869
+ 5 13871
= 13875 8
spec 56 1788 1290
refl 13874
law 13878
subst 13876 13869 1788 13877 13879
+ 1 13871
= 13872 13881
refl 13870
law 13883
subst 13882 55 1 2673 13884
subst 13873 13874 13740 13880 13885
spec 2431 1788 2678
subst 13868 13870 13740 13886 13887
refl 13865
law 13889
subst 13867 13860 13740 13888 13890
+ 1 13862
= 13863 13892
refl 13861
law 13894
subst 13893 55 1 2673 13895
subst 13864 13865 13741 13891 13896
spec 2431 13740 2678
subst 13859 13861 13741 13897 13898
refl 13856
law 13900
subst 13858 13851 13741 13899 13901
+ 1 13853
= 13854 13903
refl 13852
law 13905
subst 13904 2407 51 2421 13906
subst 13855 13856 13742 13902 13907
spec 2428 13741 2434
subst 13850 13852 13742 13908 13909
refl 13801
law 13911
subst 13849 13799 13742 13910 13912
subst 13805 13806 13747 13847 13913
spec 2447 1 2448
spec 2446 13742 13915
subst 13745 13801 13747 13914 13916
subst 13745 13747 13556 13798 13917
* 289 13558
* 1835 3381
= 13920 2444
= 3381 1
* 289 289
= 3508 1
+ 289 13740
spec 1965 13740 12790
* 1 289
+ 2426 13927
= 3513 1
+ 289 13927
= 3516 1963
= 2301 1
+ 52 1788
+ 1 397
= 2311 13934
refl 13933
law 13936
subst 13935 52 1 2362 13937
spec 2368 1 2370
subst 13932 13933 13740 13938 13939
refl 13930
law 13941
subst 13931 13927 13740 13940 13942
+ 1 2301
= 3513 13944
= 1971 1
= 2408 1
+ 51 55
= 2412 289
refl 13948
law 13950
subst 13949 55 1 2673 13951
= 2408 2666
refl 2427
law 13954
subst 13953 2407 51 2421 13955
subst 13947 13948 289 13952 13956
spec 2428 1 2434
subst 13946 2427 289 13957 13958
refl 13928
law 13960
subst 13945 2426 289 13959 13961
subst 13929 13930 13925 13943 13962
spec 2446 289 13915
subst 13924 13928 13925 13963 13964
subst 13924 13925 13742 13926 13965
* 289 193
= 3534 2444
refl 13967
law 13969
subst 13968 193 289 12812 13970
* 1 6
= 3381 13972
refl 13558
law 13974
subst 13973 193 289 12812 13975
subst 13922 13967 13923 13971 13976
subst 13922 13923 13742 13966 13977
refl 13919
law 13979
subst 13921 13558 13742 13978 13980
* 1 3381
= 13561 13982
refl 13559
law 13984
subst 13983 193 289 12812 13985
subst 13739 13919 13743 13981 13986
subst 13739 13743 13556 13918 13987
refl 13560
law 13989
subst 13738 13559 13556 13988 13990
subst 13564 13720 13565 13737 13991
subst 13564 13565 13557 13719 13992
subst 13563 13560 13557 13993 13990
+ 51 13740
* 3336 13995
* 2723 3468
= 13997 1
+ 1 13746
+ 51 13999
+ 13995 14000
+ 5 13748
+ 51 14002
+ 3468 14003
= 14004 1
+ 13740 14000
+ 51 14006
+ 2268 14003
+ 51 14008
= 14009 289
= 14008 1
+ 1788 14000
+ 1 14012
+ 397 14003
+ 5 14014
= 14015 8
= 14014 1
+ 1788 13999
+ 51 14018
+ 397 14002
+ 51 14020
= 14021 289
= 14020 1
spec 13770 13746 13771
subst 14023 13764 13554 13775 14024
refl 14019
law 14026
subst 14022 14018 13554 14025 14027
spec 13613 13999 13616
subst 14017 14019 13581 14028 14029
refl 14013
law 14031
subst 14016 14012 13581 14030 14032
spec 13777 14000 13778
subst 14011 14013 13582 14033 14034
subst 14011 13582 13556 13583 14035
refl 14007
law 14037
subst 14010 14006 13556 14036 14038
+ 3468 1
+ 51 13776
= 14040 14041
spec 1966 13740 1967
spec 14042 14000 14043
subst 14005 14007 13557 14039 14044
* 51 13995
* 289 13995
+ 14046 14047
* 51 3468
* 1835 3468
+ 14049 14050
= 14051 1
+ 13995 14047
+ 3468 14050
= 14054 14040
= 14050 1
+ 1 13550
+ 13995 14057
+ 5 13566
+ 3468 14059
= 14060 1
+ 13740 14057
+ 51 14062
+ 2268 14059
+ 51 14064
= 14065 289
= 14064 1
+ 1788 14057
+ 1 14068
+ 397 14059
+ 5 14070
= 14071 8
spec 13770 13550 13771
refl 14069
law 14074
subst 14072 14068 13746 14073 14075
spec 13777 14057 13778
subst 14067 14069 13999 14076 14077
refl 14063
law 14079
subst 14066 14062 13999 14078 14080
spec 14042 14057 14043
subst 14061 14063 14000 14081 14082
* 1 13995
+ 14046 14084
* 5 3468
+ 14049 14086
= 14087 1
+ 13995 14084
+ 3468 14086
= 14090 14040
= 14086 1
+ 52 13819
+ 2310 13821
= 14094 1
+ 1 13819
+ 5 13821
= 14097 8
refl 14096
law 14099
subst 14098 13819 13550 13828 14100
+ 1 13821
= 14094 14102
refl 14093
law 14104
subst 14103 52 1 2362 14105
subst 14095 14096 14057 14101 14106
spec 2368 13740 2370
subst 14092 14093 14057 14107 14108
refl 14089
law 14110
subst 14091 14084 14057 14109 14111
+ 1 14086
= 14087 14113
= 14049 1
+ 2407 13860
+ 2407 13862
= 14117 1
+ 51 13860
+ 51 13862
= 14120 289
refl 14119
law 14122
subst 14121 13860 13740 13888 14123
= 14117 13892
refl 14116
law 14126
subst 14125 2407 51 2421 14127
subst 14118 14119 13995 14124 14128
spec 2428 13740 2434
subst 14115 14116 13995 14129 14130
refl 14085
law 14132
subst 14114 14046 13995 14131 14133
subst 14088 14089 14058 14112 14134
spec 2446 13995 13915
subst 14056 14085 14058 14135 14136
subst 14056 14058 14000 14083 14137
refl 14053
law 14139
subst 14055 14047 14000 14138 14140
+ 1 14050
= 14051 14142
refl 14048
law 14144
subst 14143 14046 13995 14131 14145
subst 14052 14053 14001 14141 14146
* 2723 1
+ 55 2444
= 14148 14149
spec 2447 289 2448
spec 14150 13995 14151
subst 13998 14048 14001 14147 14152
subst 13998 14001 13557 14045 14153
* 193 1
s 14155
* 3336 14156
* 2723 13547
= 14158 14148
= 13547 1
+ 13740 51
= 3471 1
+ 51 1788
+ 1 14163
spec 2572 1788 2574
+ 1 1789
= 3481 8
= 13611 13934
spec 15 1788 1290
spec 14168 51 14169
refl 14166
law 14171
subst 14167 1789 14163 14170 14172
spec 13777 51 13778
subst 14162 14166 14164 14173 14174
subst 14162 14164 13995 14165 14175
s 13740
= 1 3471
+ 13740 0
s 14179
+ 2268 0
s 14181
= 14182 193
add0 13740
law 14184
refl 14180
law 14186
subst 14183 14179 13740 14185 14187
addS 13740 0
law 14189
subst 14162 14180 14177 14188 14190
refl 14161
law 14192
subst 14178 14161 14177 14191 14193
= 13547 193
= 13546 1
* 289 1
* 1835 5
= 14198 1
+ 55 1788
+ 218 397
= 14201 13934
refl 14200
law 14203
subst 14202 55 1 2673 14204
spec 2446 1 13915
subst 14199 14200 13740 14205 14206
= 13546 64
refl 14155
law 14209
subst 14208 193 289 12812 14210
subst 14196 14197 13740 14207 14211
refl 14156
law 14213
subst 14195 14155 13740 14212 14214
subst 14160 14177 14161 14194 14215
subst 14160 14161 13995 14176 14216
refl 14157
law 14218
subst 14159 14156 13995 14217 14219
* 1 13547
= 13548 14221
s 193
= 1820 1
+ 289 51
= 2752 1
+ 51 3236
= 2755 289
refl 14227
law 14229
subst 14228 3236 289 12795 14230
spec 1965 51 12790
subst 14226 14227 3336 14231 14232
s 289
= 1 2752
+ 289 0
s 14236
= 2766 193
add0 289
law 14239
refl 14237
law 14241
subst 14238 14236 289 14240 14242
addS 289 0
law 14244
subst 14226 14237 14234 14243 14245
refl 14225
law 14247
subst 14235 14225 14234 14246 14248
= 1820 193
refl 14223
law 14251
subst 14250 193 289 12812 14252
subst 14224 14234 14225 14249 14253
subst 14224 14225 3336 14233 14254
* 14223 14156
refl 14256
law 14257
subst 14222 14223 3336 14255 14258
subst 13549 14157 13996 14220 14259
subst 13549 13996 13557 14154 14260
subst 13549 13557 13560 13994 14261
subst 13544 193 5 13545 14262
mp 13538 13539 14263
intro 14264
mp 13535 1290 14265
intro 14266
gen 14267
mp 196 13528 14268
intro 14269
dne 14270
intro 14271
gen 14272
mp 405 13526 14273
intro 14274
spec 198 1 1290
mp 302 3865 1290
mp 3861 14277 3892
intro 14278
mp 192 14276 14279
intro 14280
gen 14281
mp 396 14275 14282
intro 14283
imp 383 89
all 14285
= 8893 17
imp 14287 89
all 14288
imp 14289 89
imp 14290 89
imp 673 14291
imp 14292 89
imp 14293 89
all 14294
imp 14295 89
* 193 5
spec 373 14297 1290
spec 14296 17 14298
imp 681 89
all 14300
imp 14301 89
spec 14300 1 1290
imp 8900 681
* 438 1
+ 14305 5
= 14306 569
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
imp 6639 14311
imp 14312 89
imp 14313 6648
all 14314
= 376 576
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
imp 242 14320
imp 14321 89
= 576 244
imp 14323 89
all 14324
imp 14325 89
imp 14326 89
imp 242 14327
imp 14328 89
imp 14322 14329
all 14330
all 14331
spec 387 112 1290
spec 14332 17 14333
spec 14315 5 14334
spec 14304 1 14335
mp 383 14336 1290
mp 251 14303 14337
intro 14338
mp 14302 1290 14339
intro 14340
gen 14341
mp 14286 14299 14342
intro 14343
dne 14344
gen 14345
gen 14346
gen 14347
mp 394 14284 14348
intro 14349
mp 382 1290 9039
intro 14351
dne 14352
mp 242 1290 14353
mp 380 1290 1290
intro 14355
intro 14356
mp 382 1290 14357
intro 14358
dne 14359
spec 521 1 1290
= 252 1
= 1 9052
subst 14363 376 127 1290 9060
subst 14362 376 244 9061 14364
mp 245 14361 14365
intro 14366
mp 523 1290 14367
intro 14368
gen 14369
mp 379 14360 14370
intro 14371
dne 14372
mp 248 14354 14373
intro 14374
intro 14375
gen 14376
gen 14377
gen 14378
gen 14379
mp 388 14350 14380
intro 14381
= 362 168
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
imp 360 14387
imp 14388 89
imp 14389 89
all 14390
imp 14391 89
imp 372 14392
all 14393
= 7 168
imp 14395 89
all 14396
imp 14397 89
+ 13529 5
= 14399 0
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
imp 14398 14404
imp 14405 89
imp 14406 89
all 14407
imp 14408 89
ind 372
+ 58 0
= 14411 0
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
imp 293 14416
imp 14417 89
spec 14407 0 1290
mp 293 1290 12766
* 193 0
+ 14421 0
= 14422 0
spec 14413 0 1290
* 6 0
+ 14425 0
= 14426 1
mul0 193
law 14428
add0 14421
law 14430
subst 14427 14421 0 14429 14431
mp 14423 14424 14432
intro 14433
mp 14415 14420 14434
intro 14435
mp 14418 14419 14436
intro 14437
mp 14409 14410 14438
+ 628 5
= 14440 356
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
imp 11871 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
mp 366 1290 1290
intro 14451
intro 14452
mp 368 1290 14453
intro 14454
dne 14455
+ 9098 5
= 14457 618
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
imp 11958 14462
imp 14463 89
imp 14464 89
all 14465
imp 14466 89
= 6 356
imp 14468 89
= 6863 618
imp 14470 89
all 14471
imp 14472 89
+ 628 168
= 14474 356
imp 14475 89
all 14476
imp 14477 89
imp 14478 89
imp 14473 14479
imp 14480 89
spec 14465 6 1290
imp 2504 89
= 6868 5
imp 14484 89
all 14485
imp 14486 89
imp 14483 14487
imp 1417 14488
spec 210 6 1290
spec 14489 356 14490
mp 8225 14491 1290
mp 14469 14492 1290
mp 14473 1290 14493
+ 361 6
= 14495 168
spec 14476 1 1290
+ 625 168
= 14498 1
s 362
s 9082
= 14501 193
refl 14500
law 14503
subst 14502 362 17 1290 14504
addS 361 5
law 14506
subst 14499 14500 168 14505 14507
mp 14496 14497 14508
intro 14509
mp 14478 14494 14510
intro 14511
mp 14481 14482 14512
intro 14513
mp 14467 1290 14514
intro 14515
+ 628 0
= 14517 356
imp 14518 89
all 14519
imp 14520 89
imp 14521 89
imp 9834 14522
imp 14523 89
spec 14465 0 1290
spec 293 112 1290
mp 9834 1290 14526
* 356 193
+ 14528 0
= 14529 168
spec 14519 193 1290
+ 9521 0
= 14532 1
+ 361 356
= 9366 1
+ 64 1
+ 64 168
= 14536 14537
= 1 618
= 1 168
refl 6
law 14541
subst 14540 6 356 1290 14542
refl 356
law 14544
subst 14539 356 6 14543 14545
+ 58 6
refl 14547
law 14548
subst 14538 6 356 14546 14549
subst 14535 14495 168 14508 14550
mulS 356 1
law 14552
add0 14528
law 14554
subst 14533 14528 14534 14553 14555
subst 14533 14534 168 14551 14556
mp 14530 14531 14557
intro 14558
mp 14521 14527 14559
intro 14560
mp 14524 14525 14561
intro 14562
mp 14467 1290 14563
intro 14564
mp 14469 14516 14565
intro 14566
dne 14567
mp 14467 1290 14568
intro 14569
gen 14570
mp 365 14456 14571
intro 14572
dne 14573
intro 14574
mp 368 1290 9256
intro 14576
dne 14577
mp 360 14575 14578
mp 14450 1290 14579
intro 14580
gen 14581
mp 371 1290 14582
intro 14583
dne 14584
intro 14585
gen 14586
mp 14394 14439 14587
gen 14588
mp 374 14382 14589
intro 14590
= 8 356
imp 14592 89
all 14593
imp 14594 89
imp 14595 341
imp 302 14596
all 14597
imp 14598 345
imp 14599 89
imp 14600 89
imp 302 14601
imp 14602 89
imp 14603 89
all 14604
imp 14605 89
imp 353 14606
all 14607
= 8 0
imp 14609 89
all 14610
imp 14611 89
imp 14612 341
imp 302 14613
all 14614
imp 14615 200
imp 14616 89
imp 14617 89
imp 302 14618
imp 14619 89
imp 14620 89
all 14621
imp 14622 89
ind 353
= 59 168
imp 14625 89
all 14626
imp 14627 89
imp 14612 14628
imp 302 14629
all 14630
imp 102 89
imp 14631 14632
imp 14633 89
imp 14634 89
imp 293 14635
imp 14636 89
spec 14621 193 1290
= 289 0
imp 14639 89
all 14640
imp 14641 89
spec 181 0 1290
imp 108 302
imp 298 14644
all 14645
spec 125 51 1290
spec 14646 1 14647
spec 14645 0 14648
mp 302 14649 1290
mp 14612 14650 1290
mp 14642 14643 14651
intro 14652
dne 14653
intro 14654
intro 14655
gen 14656
mp 14631 1290 14657
mp 102 14658 8875
intro 14659
mp 14634 14420 14660
intro 14661
mp 14637 14638 14662
intro 14663
mp 14623 14624 14664
= 8 618
imp 14666 89
all 14667
imp 14668 89
imp 14669 341
imp 302 14670
all 14671
imp 692 89
imp 14672 14673
imp 14674 89
imp 14675 89
imp 302 14676
imp 14677 89
imp 14678 89
all 14679
imp 14680 89
* 5 168
= 289 14682
imp 14683 89
all 14684
imp 14685 89
* 17 356
= 59 14687
imp 14688 89
all 14689
imp 14690 89
imp 14595 14691
imp 302 14692
all 14693
= 113 14682
imp 14695 89
all 14696
imp 14697 89
imp 14698 89
imp 14694 14699
imp 14700 89
imp 14701 89
imp 14686 14702
imp 14703 89
spec 14679 13972 1290
= 289 168
imp 14706 89
all 14707
imp 14708 89
spec 308 6 4034
mp 302 14710 1290
spec 293 5 1290
mp 14709 14711 14712
mp 14686 1290 14713
imp 14540 89
= 70 112
imp 14716 89
all 14717
imp 14718 89
= 70 148
imp 14720 89
all 14721
imp 14722 89
imp 14719 14723
spec 322 1 1290
spec 321 5 14725
spec 14724 168 14726
imp 421 473
imp 302 14728
spec 14729 1 1290
mp 302 14730 1290
spec 324 17 12081
spec 209 168 9618
mp 14595 14733 1290
mp 14715 14734 1290
mp 360 14732 14735
mp 337 14731 14736
mp 341 14727 14737
mp 14691 1290 14738
intro 14739
= 64 14682
spec 14689 5 1290
= 3258 14687
subst 3889 1 168 1290 3891
* 1 356
= 361 14745
spec 66 168 1290
spec 14746 5 14747
subst 14743 168 1 14744 14748
mp 14741 14742 14749
intro 14750
mp 14691 1290 14751
intro 14752
mp 14715 14740 14753
intro 14754
dne 14755
intro 14756
intro 14757
gen 14758
mp 14694 1290 14759
= 8 14682
imp 14761 89
all 14762
imp 14763 89
spec 6320 1 6321
spec 9775 13972 14765
mp 121 14766 1290
spec 332 1 1290
spec 331 6 14768
mp 14709 14769 14712
mp 14764 14767 14770
mp 14698 14760 14771
intro 14772
mp 14701 14714 14773
intro 14774
mp 14704 14705 14775
intro 14776
intro 14777
mp 121 1290 1290
intro 14779
intro 14780
mp 346 1290 14781
intro 14782
dne 14783
mp 121 14778 14784
intro 14785
mp 344 1290 1290
intro 14787
intro 14788
mp 346 1290 14789
intro 14790
dne 14791
mp 344 14786 14792
intro 14793
mp 347 1290 1290
intro 14795
intro 14796
mp 349 1290 14797
intro 14798
dne 14799
mp 347 14794 14800
intro 14801
mp 349 1290 8182
intro 14803
dne 14804
mp 302 14802 14805
intro 14806
mp 350 14807 1290
mp 14681 1290 14808
intro 14809
gen 14810
mp 352 1290 14811
intro 14812
dne 14813
intro 14814
gen 14815
mp 14608 14665 14816
gen 14817
mp 355 14591 14818
intro 14819
+ 2312 1
= 14821 69
imp 14822 89
all 14823
imp 14824 89
= 25 2312
imp 14826 89
all 14827
imp 14828 89
= 113 11092
imp 14830 89
all 14831
imp 14832 89
+ 11092 1
= 14834 5
imp 14835 89
all 14836
imp 14837 89
imp 14838 121
imp 14833 14839
spec 9776 2310 9777
spec 14840 59 14841
= 5 2310
spec 9625 2310 9626
= 1 2312
refl 2310
law 14846
subst 14845 2310 5 2316 14847
mp 14843 14844 14848
mp 14829 14842 14849
= 14834 148
imp 14851 89
all 14852
imp 14853 89
imp 302 14854
imp 11893 14855
= 147 4186
imp 14857 89
all 14858
imp 14859 89
imp 108 14860
imp 9826 14861
all 14862
= 1443 112
imp 14864 89
all 14865
imp 14866 89
* 252 17
+ 14868 1
= 14869 148
imp 14870 89
all 14871
imp 14872 89
imp 108 14873
imp 14867 14874
all 14875
all 14876
spec 157 5 1290
spec 14877 5 14878
spec 14863 51 14879
spec 14856 1 14880
mp 8217 14881 8219
mp 302 14882 1290
mp 14825 14850 14883
intro 14884
gen 14885
gen 14886
mp 333 14820 14887
intro 14888
+ 2509 1
= 14890 2505
imp 14891 89
all 14892
imp 14893 89
= 5095 18
imp 14895 89
all 14896
imp 14897 89
imp 14898 1442
all 14899
spec 166 5 1290
spec 14900 1 14901
spec 164 51 14902
= 169 2505
imp 14904 89
all 14905
imp 14906 89
= 14890 168
imp 14908 89
all 14909
imp 14910 89
+ 5046 1
= 14912 356
imp 14913 89
all 14914
imp 14915 89
= 14912 5
imp 14917 89
all 14918
imp 14919 89
imp 1417 14920
imp 14916 14921
+ 5082 1
= 14923 17
imp 14924 89
all 14925
imp 14926 89
= 14923 5
imp 14928 89
all 14929
imp 14930 89
imp 108 14931
imp 14927 14932
all 14933
spec 125 2505 1290
spec 14934 6 14935
spec 14922 3236 14936
= 2505 6
imp 2511 14920
spec 110 2505 1290
spec 14939 6 14940
subst 14540 6 1835 2528 14542
subst 2511 1835 6 14942 2508
mp 14938 14941 14943
mp 14911 14937 14944
= 7 2505
imp 14946 89
all 14947
imp 14948 89
= 722 168
imp 14950 89
all 14951
imp 14952 89
imp 186 1417
imp 14953 14954
spec 5905 193 5906
spec 14955 3236 14956
mp 173 14957 1290
= 193 3236
imp 12793 186
spec 110 193 1290
spec 14960 3236 14961
subst 12796 3236 289 12795 12810
subst 12793 289 3236 14963 12812
mp 14959 14962 14964
mp 14949 14958 14965
mp 14907 14945 14966
mp 14894 14903 14967
intro 14968
gen 14969
gen 14970
mp 326 14889 14971
intro 14972
= 4084 406
imp 14974 89
all 14975
imp 14976 89
* 112 64
= 14978 69
spec 14975 64 1290
* 127 1855
= 14981 1
* 311 5
* 4186 17
= 14984 3258
refl 14983
law 14986
subst 14985 311 17 1290 14987
= 1 14984
spec 4960 5 4967
subst 14989 14983 14978 14990 14987
subst 14982 14983 69 14988 14991
mp 14979 14980 14992
intro 14993
mp 14977 1290 14994
intro 14995
gen 14996
mp 314 1290 14997
intro 14998
dne 14999
intro 15000
gen 15001
gen 15002
gen 15003
mp 323 14973 15004
intro 15005
+ 2407 1
= 15007 69
imp 15008 89
all 15009
imp 15010 89
= 289 2407
imp 15012 89
all 15013
imp 15014 89
= 15007 5
imp 15016 89
all 15017
imp 15018 89
imp 15019 302
imp 15015 15020
spec 14646 2407 14647
spec 15021 59 15022
= 51 2407
= 51 1
imp 15025 302
spec 110 51 1290
spec 15026 2407 15027
= 1 2407
refl 2407
law 15030
subst 15029 2407 51 2421 15031
mp 15024 15028 15032
mp 15015 15023 15033
= 15007 148
imp 15035 89
all 15036
imp 15037 89
imp 302 15038
imp 550 15039
= 9845 4186
imp 15041 89
all 15042
imp 15043 89
imp 108 15044
imp 417 15045
all 15046
spec 9860 5 9861
spec 15047 51 15048
spec 15040 1 15049
mp 298 15050 1290
mp 302 15051 1290
mp 15011 15034 15052
intro 15053
intro 15054
gen 15055
gen 15056
mp 310 15006 15057
intro 15058
imp 97 293
spec 175 0 1290
spec 15060 1 15061
mp 97 15062 6335
gen 15063
mp 294 15059 15064
intro 15065
= 51 225
imp 15067 89
all 15068
imp 15069 89
imp 15070 89
imp 223 15071
imp 15072 89
= 51 244
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
imp 242 15078
imp 15079 89
s 4943
+ 15081 1
= 15082 258
imp 15083 89
all 15084
imp 15085 89
+ 263 4943
= 51 15087
imp 15088 89
all 15089
imp 15090 89
imp 15091 89
imp 15086 15092
imp 15093 89
imp 15080 15094
imp 236 15095
all 15096
all 15097
imp 15073 89
imp 15098 15099
imp 15100 89
imp 15101 89
imp 15073 15102
imp 15103 89
imp 15104 89
all 15105
imp 15106 89
spec 285 51 1290
s 2407
= 217 15109
imp 15110 89
all 15111
imp 15112 89
* 1 15109
+ 15114 51
= 51 15115
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
imp 15113 15120
imp 15121 89
* 168 51
s 15123
= 7 15124
imp 15125 89
all 15126
imp 15127 89
* 1 15124
+ 15129 5
= 51 15130
imp 15131 89
all 15132
imp 15133 89
imp 15134 89
imp 15128 15135
imp 15136 89
s 10895
+ 15138 1
* 256 51
s 15140
= 15139 15141
imp 15142 89
all 15143
imp 15144 89
* 1 15141
+ 15146 10895
= 51 15147
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
imp 15145 15152
imp 15153 89
imp 15137 15154
imp 236 15155
all 15156
all 15157
imp 15122 89
imp 15158 15159
imp 15160 89
imp 15161 89
imp 15122 15162
imp 15163 89
spec 15105 51 1290
+ 216 0
= 15166 15109
spec 15111 0 1290
= 15166 1
= 1 15109
= 15109 1
= 15109 193
refl 15109
law 15173
subst 15172 2407 51 2421 15174
subst 15171 216 2535 2811 15175
subst 15170 15109 2535 15176 15174
= 15166 12798
refl 15166
law 15179
subst 15178 216 2535 2811 15180
subst 15169 3343 2535 3347 15181
subst 15169 2535 15109 15177 15182
mp 15167 15168 15183
intro 15184
mp 15113 1290 15185
* 0 15109
+ 15187 51
= 51 15188
spec 15117 0 1290
= 1 15188
= 15188 1
+ 0 51
spec 3 51 1290
= 15188 3236
= 15187 1
* 0 2535
spec 49 2535 1290
= 15187 48
refl 15187
law 15200
subst 15199 15109 2535 15176 15201
subst 15196 15197 0 15198 15202
refl 15188
law 15204
subst 15195 15187 0 15203 15205
subst 15192 15193 51 15194 15206
subst 15191 15188 51 15207 15205
mp 15189 15190 15208
intro 15209
mp 15119 15186 15210
intro 15211
mp 15122 1290 15212
mp 15158 1290 8281
mp 15122 15214 15212
intro 15215
mp 15161 15213 15216
intro 15217
mp 15164 15165 15218
intro 15219
mp 15107 15108 15220
intro 15221
gen 15222
mp 288 15066 15223
intro 15224
spec 5905 1 5906
spec 11848 5 15226
spec 7152 1 7153
mp 108 15228 1290
mp 187 15229 1290
mp 186 15227 15230
mp 204 15231 1290
mp 8262 8263 15232
intro 15233
dne 15234
intro 15235
intro 15236
gen 15237
gen 15238
mp 215 15225 15239
intro 15240
mp 192 14276 1290
spec 895 1 1290
+ 618 5
= 15244 1
= 1 133
refl 135
law 15247
subst 15246 135 17 1290 15248
subst 5575 17 135 15249 5583
= 15244 128
+ 51 5042
+ 112 193
+ 127 6
= 1 15254
= 15254 1
+ 127 1835
= 15257 1
+ 51 5094
= 15259 289
spec 10671 1 10672
refl 5073
law 15262
subst 15260 113 5042 15261 15263
+ 127 289
+ 51 128
= 15265 15266
spec 10683 51 10684
spec 15267 1 15268
subst 15258 5073 15252 15264 15269
= 15254 128
refl 15253
law 15272
subst 15271 193 289 12812 15273
subst 15256 5072 15252 15270 15274
subst 15255 15253 15252 15275 15273
+ 5016 1
+ 5070 5
= 15278 1
+ 5070 1
= 15280 15266
spec 1966 112 1967
spec 15281 1 15282
subst 15279 5073 15252 15264 15283
= 15244 13
refl 722
law 15286
subst 15285 356 5016 11266 15287
subst 15245 15277 15252 15284 15288
subst 15245 15252 15253 15276 15289
subst 15251 193 5 13545 15290
subst 15245 135 17 15250 15291
mp 11843 15243 15292
intro 15293
mp 897 1290 15294
intro 15295
gen 15296
mp 196 15242 15297
intro 15298
dne 15299
mp 11846 1290 15300
intro 15301
= 112 113
subst 15303 0 1 3892 4782
subst 6188 25 5 1290 15304
mp 37 1290 15305
intro 15306
dne 15307
mp 11846 1290 15308
intro 15309
mp 192 15302 15310
intro 15311
dne 15312
mp 11846 1290 15313
intro 15314
gen 15315
mp 107 1290 15316
intro 15317
dne 15318
intro 15319
intro 15320
gen 15321
gen 15322
mp 211 15241 15323
intro 15324
imp 186 89
= 8 168
imp 15327 89
all 15328
imp 15329 89
imp 15326 15330
all 15331
imp 206 15332
all 15333
imp 97 89
imp 15335 14612
all 15336
ind 206
mp 97 1290 6335
intro 15339
dne 15340
intro 15341
gen 15342
mp 15337 15338 15343
= 25 356
imp 15345 89
all 15346
imp 15347 89
spec 175 1 1290
spec 174 17 15349
imp 14673 421
spec 15351 1 1290
= 619 6
imp 15353 89
all 15354
imp 15355 89
imp 692 15356
spec 175 17 1290
spec 15357 1 15358
mp 121 15359 1290
subst 5902 193 5 13545 15360
mp 11846 1290 15361
intro 15362
mp 345 15352 15363
mp 337 15350 15364
subst 14669 193 5 13545 15365
mp 15348 1290 15366
intro 15367
gen 15368
mp 196 15242 15369
intro 15370
dne 15371
mp 15330 1290 15372
intro 15373
spec 97 6 1290
subst 14595 0 1 3892 15375
mp 15330 1290 15376
intro 15377
mp 192 15374 15378
intro 15379
dne 15380
intro 15381
gen 15382
intro 15383
gen 15384
mp 15334 15344 15385
mp 207 15325 15386
intro 15387
= 193 0
imp 15389 89
= 6 193
imp 15391 89
all 15392
imp 15393 89
imp 15390 15394
imp 198 15395
all 15396
= 0 0
imp 15398 89
= 0 193
imp 15400 89
all 15401
imp 15402 89
imp 15399 15403
ind 198
mp 15398 1290 6338
intro 15406
dne 15407
intro 15408
mp 15404 15405 15409
= 193 193
spec 15392 1 1290
refl 193
law 15413
mp 15411 15412 15414
intro 15415
intro 15416
intro 15417
gen 15418
mp 15397 15410 15419
mp 199 15388 15420
intro 15421
mp 186 15227 1290
spec 110 1 1290
spec 109 5 15424
subst 4024 5 1 1290 4032
mp 3889 15425 15426
mp 204 15423 15427
mp 8262 8263 15428
intro 15429
intro 15430
gen 15431
gen 15432
mp 190 15422 15433
intro 15434
nz 1
law 15436
+ 5 193
= 15438 2512
+ 1 6
= 15440 12798
= 6 0
imp 15441 15442
+ 1 168
= 15444 13
= 168 5
imp 15445 15446
all 15447
spec 46 193 1290
spec 15448 0 15449
spec 15443 5 15450
+ 17 6
= 15452 1
= 1 2514
refl 2512
law 15455
subst 15454 2512 5 2518 15456
subst 12782 5 2512 15457 1290
+ 17 1835
= 15459 1
spec 1944 1 1945
subst 15460 1964 2536 2738 15461
= 15452 25
refl 15438
law 15464
subst 15463 193 289 12812 15465
subst 15453 2571 2536 15462 15466
subst 15453 2536 7 12788 15467
subst 15453 7 2512 15458 15468
mp 15439 15451 15469
mp 15389 15437 15470
mp 89 1290 15471
intro 15472
gen 15473
mp 179 1290 15474
intro 15475
dne 15476
intro 15477
gen 15478
mp 182 15435 15479
intro 15480
spec 14951 1 1290
= 6418 193
= 1 135
refl 25
law 15485
subst 15484 25 5 1290 15486
subst 4024 5 25 15487 4032
= 6418 1
+ 51 42
s 25
= 1 6419
= 6419 1
+ 42 51
+ 5 112
+ 15495 51
= 15496 1
+ 1 1844
spec 2572 17 2574
+ 1 2509
+ 5 5046
= 15501 8
refl 15500
law 15503
subst 15502 2509 1844 5045 15504
+ 15495 1
= 15506 1917
spec 22 17 2242
spec 15507 51 15508
subst 15497 15500 15498 15505 15509
subst 15497 15498 15490 15499 15510
s 42
= 1 15496
+ 42 0
s 15514
+ 15495 0
s 15516
= 15517 193
add0 42
law 15519
refl 15515
law 15521
subst 15518 15514 42 15520 15522
addS 42 0
law 15524
subst 15497 15515 15512 15523 15525
refl 15494
law 15527
subst 15513 15494 15512 15526 15528
= 6419 193
spec 5043 1 5044
refl 15491
law 15532
subst 15530 25 42 15531 15533
subst 15493 15512 15494 15529 15534
subst 15493 15494 15490 15511 15535
subst 15492 15491 15490 15536 15533
+ 5016 5
= 15538 1
+ 51 135
= 15540 289
refl 1943
law 15542
subst 15541 25 42 15531 15543
= 15277 5073
spec 1966 17 1967
spec 15545 1 15546
subst 15539 1943 15490 15544 15547
= 6418 13
refl 169
law 15550
subst 15549 168 1844 5060 15551
subst 15489 1961 15490 15548 15552
subst 15489 15490 15491 15537 15553
subst 15483 25 5 15488 15554
mp 170 15482 15555
intro 15556
mp 14953 1290 15557
intro 15558
gen 15559
mp 107 1290 15560
intro 15561
dne 15562
intro 15563
gen 15564
gen 15565
mp 176 15481 15566
intro 15567
spec 130 1 1290
+ 113 5
= 15570 18
= 5095 113
= 5094 112
imp 15572 15573
= 7705 8
= 7704 5
imp 15575 15576
all 15577
spec 40 113 1290
spec 15578 17 15579
spec 15574 5 15580
+ 5094 17
= 15582 1
+ 1 15495
+ 133 5
= 1 15585
= 15585 1
+ 5010 5
= 15588 1
+ 5 5042
spec 32 112 1931
+ 17 5094
= 15592 25
refl 1917
law 15594
subst 15593 113 5042 15261 15595
+ 5010 1
+ 17 128
= 15597 15598
spec 2296 112 2297
spec 15599 1 15600
subst 15589 1917 15590 15596 15601
subst 15589 15590 15584 15591 15602
= 15585 13
spec 10671 5 10672
refl 159
law 15606
subst 15604 135 15495 15605 15607
subst 15587 15506 15584 15603 15608
subst 15586 159 15584 15609 15607
+ 5042 5
+ 5 127
+ 15612 17
= 15613 1
+ 1 135
+ 5 133
= 15616 8
refl 15615
law 15618
subst 15617 135 15495 15605 15619
+ 15612 1
= 15621 5076
spec 22 112 2242
spec 15622 5 15623
subst 15614 15615 15584 15620 15624
= 15582 42
refl 15570
law 15627
subst 15626 113 5042 15261 15628
subst 15583 15611 15584 15625 15629
subst 15583 15584 159 15610 15630
subst 15583 159 18 1290 15631
mp 15571 15581 15632
mp 114 15569 15633
intro 15634
mp 132 1290 15635
intro 15636
gen 15637
mp 162 1290 15638
intro 15639
dne 15640
intro 15641
gen 15642
gen 15643
gen 15644
mp 167 15568 15645
intro 15646
+ 1119 1
= 15648 146
imp 15649 89
all 15650
imp 15651 89
+ 4861 1
= 15653 1119
imp 15654 89
all 15655
imp 15656 89
+ 10895 4084
+ 1119 15658
= 15659 146
spec 15655 15658 1290
+ 6674 64
+ 4861 15662
= 15663 1039
= 1 10106
refl 532
law 15666
subst 15665 532 127 1290 15667
subst 1795 127 532 15668 1797
* 10106 5
+ 6674 15670
+ 4861 15671
* 10106 1
= 15672 15673
= 1 5094
refl 113
law 15676
subst 15675 113 17 1290 15677
subst 5575 17 113 15678 5583
= 15672 1
+ 10895 854
+ 4010 15681
+ 64 15682
* 532 113
* 10106 5094
= 1 15685
= 15685 1
+ 5 252
* 15688 5042
+ 17 569
* 15690 15612
= 15691 1
+ 64 10895
+ 4010 854
+ 15693 15694
+ 1855 6674
+ 918 6582
+ 15696 15697
= 15698 1
+ 10895 15694
+ 64 15700
+ 6674 15697
+ 1855 15702
= 15703 1911
+ 6674 10189
+ 918 12232
= 15705 15706
spec 13217 4010 13218
spec 15707 854 15708
refl 15701
law 15710
subst 15704 15700 15682 15709 15711
+ 15696 1
+ 1855 12232
= 15713 15714
spec 11039 10895 11040
spec 15715 15694 15716
subst 15699 15701 15683 15712 15717
* 5 5042
* 252 5042
+ 15719 15720
* 17 15612
* 569 15612
+ 15722 15723
= 15724 1
+ 15693 15720
+ 15696 15723
= 15727 15713
= 15723 1
+ 4089 1119
+ 10748 4861
= 15731 1
+ 4010 1119
+ 918 4861
= 15734 10189
spec 10755 112 10756
refl 15733
law 15737
subst 15735 1119 854 15736 15738
+ 1 4861
= 15731 15740
refl 15730
law 15742
subst 15741 4089 4010 10757 15743
subst 15732 15733 15694 15739 15744
* 569 8
+ 10748 10754
= 15746 15747
* 576 8
* 576 5
+ 15750 13361
= 15749 15751
all 15752
spec 74 252 1290
spec 15753 1 15754
spec 15748 112 15755
subst 15729 15730 15694 15745 15756
refl 15726
law 15758
subst 15728 15720 15694 15757 15759
+ 1 15723
= 15724 15761
= 15722 1
+ 59 10895
+ 69 6674
= 15765 13054
refl 15764
law 15767
subst 15766 59 64 12287 15768
spec 2326 1 2327
spec 72 112 15770
subst 15763 15764 15693 15769 15771
refl 15721
law 15773
subst 15762 15719 15693 15772 15774
subst 15725 15726 15695 15760 15775
* 15690 1
+ 70 10754
= 15777 15778
spec 2346 252 2347
spec 15779 5042 15780
subst 15692 15721 15695 15776 15781
subst 15692 15695 15683 15718 15782
* 15688 113
* 15690 5094
= 15785 15777
refl 15784
law 15787
subst 15786 113 5042 15261 15788
* 1 5094
= 15685 15790
spec 10398 5 10399
refl 15684
law 15793
subst 15791 532 15688 15792 15794
subst 15687 15784 15689 15789 15795
subst 15687 15689 15683 15783 15796
subst 15686 15684 15683 15797 15794
+ 4010 10895
+ 64 15799
+ 854 15800
+ 918 6674
+ 1855 15802
+ 6582 15803
= 15804 1
+ 854 15799
+ 64 15806
+ 6582 15802
+ 1855 15808
= 15809 1911
= 15808 1
+ 854 10895
+ 4010 15812
+ 6582 6674
+ 918 15814
= 15815 10189
+ 6582 1
+ 1 6582
= 15817 15818
spec 15 854 1290
spec 15819 10895 15820
refl 15813
law 15822
subst 15816 15812 15681 15821 15823
+ 6582 10189
+ 918 15817
= 15825 15826
+ 6609 8
+ 6609 1
+ 5 15829
= 15828 15830
all 15831
spec 34 854 1290
spec 15832 4010 15833
spec 15827 10895 15834
subst 15811 15813 15682 15824 15835
refl 15807
law 15837
subst 15810 15806 15682 15836 15838
+ 6582 1911
+ 1855 15817
= 15840 15841
spec 15832 64 15833
spec 15842 15799 15843
subst 15805 15807 15683 15839 15844
* 532 1
+ 10895 15846
+ 854 15847
+ 6582 15671
= 15849 15817
= 15671 1
+ 64 4010
+ 10895 15852
+ 1855 918
+ 6674 15854
= 15855 1
+ 10895 4010
+ 64 15857
+ 6674 918
+ 1855 15859
= 15860 1911
spec 13055 4010 13056
refl 15858
law 15863
subst 15861 15857 15799 15862 15864
+ 6674 1911
= 15866 15714
spec 13217 64 13218
spec 15867 4010 15868
subst 15856 15858 15800 15865 15869
= 15671 12232
= 15670 1
* 15688 1
* 15690 5
= 15874 1
+ 59 4089
+ 69 10748
= 15877 1
+ 64 4089
+ 1855 10748
= 15880 1911
refl 15879
law 15882
subst 15881 4089 4010 10757 15883
= 15877 10761
refl 15876
law 15886
subst 15885 59 64 12287 15887
subst 15878 15879 15852 15884 15888
spec 15779 1 15780
subst 15875 15876 15852 15889 15890
= 15670 64
refl 15846
law 15893
subst 15892 532 15688 15792 15894
subst 15872 15873 15852 15891 15895
refl 15847
law 15897
subst 15871 15846 15852 15896 15898
subst 15851 15853 15800 15870 15899
refl 15848
law 15901
subst 15850 15847 15800 15900 15902
+ 1 15671
= 15672 15904
+ 1119 15847
refl 15906
law 15907
subst 15905 1119 854 15736 15908
subst 15680 15848 15801 15903 15909
subst 15680 15801 15683 15845 15910
subst 15680 15683 15684 15798 15911
subst 15674 113 17 15679 15912
subst 15664 532 127 15669 15913
mp 15660 15661 15914
intro 15915
mp 15657 1290 15916
intro 15917
gen 15918
mp 116 1290 15919
intro 15920
dne 15921
mp 15652 1290 15922
intro 15923
gen 15924
mp 131 1290 15925
intro 15926
dne 15927
intro 15928
intro 15929
gen 15930
gen 15931
gen 15932
gen 15933
mp 158 15647 15934
intro 15935
+ 5007 1
= 15937 133
imp 15938 89
all 15939
imp 15940 89
+ 1122 1
= 15942 5007
imp 15943 89
all 15944
imp 15945 89
+ 5007 8
= 15947 133
spec 15944 8 1290
+ 1122 18
= 15950 5042
+ 10106 1
= 15950 15952
= 15950 1
+ 5 5067
+ 1 15955
+ 532 113
+ 10106 5094
= 1 15958
= 15958 1
+ 15688 5042
+ 15690 15612
= 15962 1
+ 1 5067
+ 5 15964
spec 32 5067 1931
+ 252 5042
+ 5 15967
+ 569 15612
+ 17 15969
= 15970 25
= 15969 1
+ 1 5007
+ 5 1122
= 15974 8
spec 10398 112 10399
refl 15973
law 15977
subst 15975 5007 5067 15976 15978
+ 576 8
+ 5 3756
= 15980 15981
all 15982
spec 34 252 1290
spec 15983 1 15984
spec 5034 112 15985
subst 15972 15973 15964 15979 15986
refl 15968
law 15988
subst 15971 15967 15964 15987 15989
+ 15690 1
+ 17 3698
= 15991 15992
spec 2296 252 2297
spec 15993 5042 15994
subst 15963 15968 15965 15990 15995
subst 15963 15965 15956 15966 15996
+ 15688 113
+ 15690 5094
= 15999 15991
refl 15998
law 16001
subst 16000 113 5042 15261 16002
+ 1 5094
= 15958 16004
refl 15957
law 16006
subst 16005 532 15688 15792 16007
subst 15960 15998 15961 16003 16008
subst 15960 15961 15956 15997 16009
subst 15959 15957 15956 16010 16007
+ 5067 13
+ 127 569
+ 16013 2539
= 16014 1
+ 1 15688
+ 112 16016
+ 5 15690
+ 127 16018
= 16019 1
+ 112 15688
+ 1 16021
+ 127 15690
+ 5 16023
= 16024 8
+ 127 25
= 16026 15598
spec 10683 5 10684
spec 16027 252 16028
refl 16022
law 16030
subst 16025 16021 15955 16029 16031
spec 5077 15688 10691
subst 16020 16022 15956 16032 16033
+ 252 13
+ 112 16035
+ 569 2539
+ 127 16037
= 16038 128
= 16037 1
+ 1 532
+ 5 10106
= 16042 8
refl 16041
law 16044
subst 16043 532 15688 15792 16045
spec 5034 5 15985
subst 16040 16041 16016 16046 16047
refl 16036
law 16049
subst 16039 16035 16016 16048 16050
+ 16013 1
+ 127 3698
= 16052 16053
+ 532 1
= 16055 10680
all 16056
spec 23 112 1290
spec 16057 252 16058
spec 16054 13 16059
subst 16015 16036 16017 16051 16060
subst 16015 16017 15956 16034 16061
+ 5067 8
+ 16013 18
= 16064 16052
refl 16063
law 16066
subst 16065 8 13 2735 16067
+ 1 18
= 15950 16069
refl 15947
law 16071
subst 16070 5007 5067 15976 16072
subst 15954 16063 16012 16068 16073
subst 15954 16012 15956 16062 16074
subst 15954 15956 15957 16011 16075
subst 15953 113 17 15679 16076
subst 15951 532 127 15669 16077
mp 15948 15949 16078
intro 16079
mp 15946 1290 16080
intro 16081
gen 16082
mp 116 1290 16083
intro 16084
dne 16085
mp 15941 1290 16086
intro 16087
gen 16088
mp 131 1290 16089
intro 16090
dne 16091
intro 16092
intro 16093
gen 16094
gen 16095
gen 16096
gen 16097
mp 145 15936 16098
intro 16099
= 5075 17
spec 14865 8 1290
+ 252 18
= 16103 1
= 16103 13
= 1 7704
subst 16106 5094 112 1290 7838
refl 112
law 16108
subst 12036 112 5094 16107 16109
+ 1 15612
+ 7704 5
= 1 16112
= 16112 1
+ 8018 5
= 16115 1
+ 5 9084
spec 32 127 1931
+ 17 532
= 16119 25
spec 5023 1 5024
refl 5076
law 16122
subst 16120 128 9084 16121 16123
+ 8018 1
+ 17 1443
= 16125 16126
spec 2296 127 2297
spec 16127 1 16128
subst 16116 5076 16117 16124 16129
subst 16116 16117 16111 16118 16130
= 16112 13
spec 5023 5 5024
refl 5095
law 16134
subst 16132 5094 15612 16133 16135
subst 16114 15621 16111 16131 16136
subst 16113 5095 16111 16137 16135
+ 127 13
+ 252 2539
= 16140 1
+ 5 7704
= 16142 8
refl 16004
law 16144
subst 16143 5094 15612 16133 16145
spec 5035 1 5036
spec 10682 5 16147
subst 16141 16004 16111 16146 16148
= 16103 1443
refl 5075
law 16151
subst 16150 8 13 2735 16152
subst 16104 16139 16111 16149 16153
subst 16104 16111 5095 16138 16154
subst 16105 5094 112 16110 16155
subst 16104 113 17 15679 16156
mp 16101 16102 16157
intro 16158
mp 14867 1290 16159
intro 16160
gen 16161
mp 116 1290 16162
intro 16163
dne 16164
mp 1442 1290 16165
intro 16166
gen 16167
mp 116 1290 16168
intro 16169
dne 16170
intro 16171
intro 16172
gen 16173
gen 16174
gen 16175
mp 126 16100 16176
intro 16177
= 2512 1
spec 106 0 1290
= 2514 1
subst 16181 5 1 1290 2518
mp 16179 16180 16182
intro 16183
intro 16184
gen 16185
gen 16186
mp 111 16178 16187
intro 16188
= 3236 193
spec 100 51 1290
= 1 6
subst 16192 193 289 12812 15414
subst 12797 289 193 16193 12795
mp 16190 16191 16194
intro 16195
gen 16196
mp 103 16189 16197
intro 16198
spec 95 1 1290
spec 3 1 1290
mp 3 16200 16201
intro 16202
gen 16203
mp 98 16199 16204
intro 16205
= 12798 1
spec 90 0 1290
mp 16207 16208 12802
intro 16209
gen 16210
mp 93 16206 16211
intro 16212
* 69 193
* 5 193
* 17 16215
= 16214 16216
imp 84 16217
all 16218
* 59 0
* 1 0
* 5 16221
= 16220 16222
ind 84
* 69 0
= 16225 1
* 5 0
= 6353 70
= 1 16227
mul0 1
law 16230
refl 16221
law 16232
subst 16229 16221 0 16231 16233
refl 16227
law 16235
subst 16228 0 16221 16234 16236
= 1 6353
mul0 5
law 16239
subst 16238 16227 0 16240 16236
subst 3861 16227 16222 16237 16241
mul0 59
law 16243
subst 16226 0 16222 16242 16244
mp 16223 16224 16245
* 406 6
= 16247 1
+ 82 69
* 406 5
+ 16250 406
= 16251 1
+ 83 69
+ 13468 406
= 16254 1
+ 59 5
* 17 16256
+ 69 17
* 112 16258
= 16259 311
* 17 6
= 1 16261
mulS 5 1
law 16263
refl 16215
law 16265
subst 16262 16215 16256 16264 16266
refl 16257
law 16268
subst 16260 16256 16215 16267 16269
= 1 16259
+ 69 1
* 112 16272
+ 13468 311
= 16273 16274
spec 11105 59 11106
spec 16275 5 16276
subst 16271 16257 16253 16277 16269
subst 16255 16257 16216 16270 16278
= 16251 12586
refl 16249
law 16281
subst 16280 82 83 1290 16282
subst 16252 16253 16216 16279 16283
mulS 69 1
law 16285
subst 16248 16249 16216 16284 16286
intro 16287
gen 16288
mp 16219 16246 16289
gen 16290
gen 16291
mp 87 16213 16292
intro 16293
* 1372 5
= 16295 1
* 1 18
* 5 1372
= 16298 1
+ 3258 64
+ 10895 1855
= 16301 1
+ 70 64
+ 148 1855
= 16304 6295
spec 66 1 1290
spec 65 5 16306
refl 16303
law 16308
subst 16305 64 59 16307 16309
= 16301 2360
spec 65 17 16306
refl 16300
law 16313
subst 16311 3258 70 16312 16314
subst 16302 16303 77 16310 16315
* 5 113
+ 10895 59
= 16317 16318
spec 73 17 2369
spec 16319 5 16320
subst 16299 16300 77 16316 16321
* 1372 1
* 1 1372
= 16323 16324
spec 66 18 1290
spec 16325 1 16326
subst 16296 16297 77 16322 16327
gen 16328
gen 16329
gen 16330
mp 81 16294 16331
intro 16332
* 17 15438
* 17 193
+ 69 16335
= 16334 16336
imp 72 16337
all 16338
* 5 12798
+ 59 16227
= 16340 16341
ind 72
* 17 2512
= 16344 1
= 69 1
+ 59 0
+ 69 0
= 16348 16272
refl 16347
law 16350
subst 16349 0 16227 16241 16351
= 1 16348
add0 59
law 16354
subst 16353 16347 59 16355 16351
subst 16346 16347 16341 16352 16356
= 16344 70
refl 16340
law 16359
subst 16358 12798 1 12802 16360
subst 16345 59 16341 16357 16361
mp 16342 16343 16362
* 112 15452
= 16364 1
* 17 9
s 18
* 112 16367
= 16368 1
+ 68 17
* 112 18
+ 16371 112
= 16372 1
+ 71 17
+ 406 148
+ 16375 112
= 16376 1
+ 70 17
+ 69 16378
+ 148 112
+ 406 16380
+ 406 1
= 16381 16382
* 112 6
= 1 16384
mulS 17 1
law 16386
refl 16335
law 16388
subst 16385 16335 16378 16387 16389
refl 16379
law 16391
subst 16383 16378 16335 16390 16392
+ 16375 1
+ 406 6295
= 16394 16395
+ 4652 5
+ 16397 1
+ 4652 8
= 16398 16399
all 16400
spec 23 69 1290
spec 16401 70 16402
spec 16396 17 16403
subst 16377 16379 16336 16393 16404
= 16372 5042
refl 16370
law 16407
subst 16406 68 71 1290 16408
subst 16373 16374 16336 16405 16409
mulS 17 8
law 16411
subst 16369 16370 16336 16410 16412
= 16364 311
addS 5 1
law 16415
refl 16334
law 16417
subst 16414 15438 9 16416 16418
subst 16365 16366 16336 16413 16419
intro 16420
gen 16421
mp 16339 16363 16422
gen 16423
gen 16424
mp 75 16333 16425
intro 16426
= 16215 14297
imp 65 16428
all 16429
= 16221 48
ind 65
= 16227 1
* 0 5
= 1 16434
spec 49 1 1290
refl 48
law 16437
subst 16435 48 0 16436 16438
subst 16433 0 48 16439 16231
mp 16431 16432 16440
= 16261 1
= 16258 1
+ 64 5
* 6 17
= 1 16445
spec 62 1 1290
spec 61 5 16447
refl 14297
law 16449
subst 16446 14297 16444 16448 16450
= 16258 42
refl 16256
law 16453
subst 16452 59 64 1290 16454
subst 16443 16444 14297 16451 16455
subst 16442 16256 14297 16456 16264
intro 16457
gen 16458
mp 16430 16441 16459
gen 16460
mp 67 16427 16461
intro 16462
* 6 193
+ 16215 193
= 16464 16465
imp 61 16466
all 16467
+ 16221 0
= 14421 16469
ind 61
= 14425 1
+ 16227 0
= 1 16473
add0 16221
law 16475
refl 16469
law 16477
subst 16474 16469 16221 16476 16478
subst 3861 16221 16469 16479 16234
subst 16472 0 16469 16480 14429
mp 16470 16471 16481
* 168 6
= 16483 1
+ 13020 168
= 16485 1
+ 60 6
+ 69 5
+ 16488 168
= 16489 1
+ 60 5
s 16491
+ 16488 17
s 16493
= 16494 1
+ 16256 1
s 16496
+ 16258 5
s 16498
= 16499 1
+ 16256 193
+ 16258 6
= 16502 15440
refl 16501
law 16504
subst 16503 16256 16215 16267 16505
= 1 16502
addS 16256 1
law 16508
subst 16507 16501 16497 16509 16505
subst 16500 16501 16465 16506 16510
= 16494 193
+ 16488 1
+ 16272 5
= 16513 16514
+ 502 1
+ 16382 5
= 16516 16517
all 16518
spec 29 59 1290
spec 16519 1 16520
spec 16515 5 16521
refl 16492
law 16523
subst 16512 16491 16496 16522 16524
subst 16495 16497 16465 16511 16525
addS 60 5
law 16527
subst 16490 16492 16465 16526 16528
= 16485 15444
subst 16530 58 60 1290 14549
subst 16486 16487 16465 16529 16531
mulS 6 1
law 16533
subst 16484 14547 16465 16532 16534
intro 16535
gen 16536
mp 16468 16482 16537
gen 16538
mp 63 16463 16539
intro 16540
* 51 193
= 16542 193
imp 56 16543
all 16544
* 51 0
= 16546 0
ind 56
mul0 51
law 16549
mp 16547 16548 16550
* 51 6
= 16552 1
+ 55 51
+ 218 51
= 16555 1
+ 55 0
s 16557
+ 218 0
s 16559
= 16560 1
s 55
= 219 193
refl 16562
law 16564
subst 16563 55 1 1290 16565
= 16560 193
add0 55
law 16568
refl 16558
law 16570
subst 16567 16557 55 16569 16571
subst 16561 16562 193 16566 16572
addS 55 0
law 16574
subst 16556 16558 193 16573 16575
mulS 51 1
law 16577
subst 16553 16554 193 16576 16578
intro 16579
gen 16580
mp 16545 16551 16581
mp 57 16541 16582
intro 16583
= 2310 1
+ 16221 1
+ 16227 5
= 16587 1
= 16587 13
refl 16586
law 16590
subst 16589 16221 0 16231 16591
subst 16588 2 1 16201 16592
mulS 1 0
law 16594
subst 16585 16586 1 16593 16595
gen 16596
mp 54 16584 16597
intro 16598
* 0 193
= 16600 0
imp 49 16601
all 16602
* 0 0
= 16604 0
ind 49
mul0 0
law 16607
mp 16605 16606 16608
* 0 6
= 16610 1
+ 48 0
+ 16434 0
= 16613 1
add0 48
law 16615
subst 16614 48 0 1290 16616
mulS 0 1
law 16618
subst 16611 16612 0 16617 16619
intro 16620
gen 16621
mp 16603 16609 16622
mp 50 16599 16623
intro 16624
= 113 25
imp 16626 5571
= 128 8
= 127 5
imp 16628 16629
all 16630
spec 40 17 1290
spec 16631 5 16632
spec 16627 1 16633
= 135 1
= 15495 1
spec 14 5 12794
subst 16636 13 8 16637 1290
subst 16635 42 8 16638 15531
mp 36 16634 16639
intro 16640
gen 16641
gen 16642
gen 16643
mp 47 16625 16644
intro 16645
+ 17 193
= 16647 15438
imp 16648 37
imp 38 16649
all 16650
= 2512 12798
imp 16652 104
ind 38
subst 16181 12798 1 12802 1290
subst 5400 2512 1 16655 15457
intro 16656
mp 16653 16654 16657
= 15491 9
inj 25 8
law 16660
+ 112 6
= 16662 1
subst 16663 15438 9 16416 1290
= 1 16662
addS 17 1
law 16666
refl 16647
law 16668
subst 16665 16647 15491 16667 16669
subst 15493 16647 9 16664 16670
mp 16659 16661 16671
mp 36 1290 16672
intro 16673
intro 16674
gen 16675
mp 16651 16658 16676
gen 16677
gen 16678
mp 41 16646 16679
intro 16680
+ 112 18
= 16682 1
+ 1372 5
= 16684 1
+ 17 112
+ 16686 1
= 16687 10958
spec 2296 17 2297
spec 16688 1 16689
= 16684 13
spec 5043 5 5044
refl 19
law 16693
subst 16691 18 2539 16692 16694
subst 16685 2612 31 16690 16695
= 1 16684
+ 1372 1
= 16698 10957
spec 5097 5 5098
spec 16699 1 16700
subst 16697 19 20 16701 16694
subst 16683 19 31 16696 16702
gen 16703
gen 16704
gen 16705
mp 35 16681 16706
intro 16707
+ 17 13
+ 135 17
= 1 16710
spec 5097 1 5098
spec 2295 5 16712
refl 26
law 16714
subst 16711 26 16709 16713 16715
= 16682 113
refl 20
law 16718
subst 16717 8 13 2735 16719
subst 16683 16709 26 16716 16720
subst 16685 20 26 16721 16701
gen 16722
gen 16723
gen 16724
mp 30 16708 16725
intro 16726
+ 18 193
+ 17 15438
= 16728 16729
imp 21 16730
all 16731
+ 8 0
+ 5 12798
= 16733 16734
ind 21
+ 18 0
= 16737 1
= 18 25
= 1 2512
refl 12798
law 16741
subst 16740 12798 1 12802 16742
refl 8
law 16744
subst 16739 1 12798 16743 16745
add0 8
law 16747
subst 16738 8 16734 16746 16748
mp 16735 16736 16749
+ 1372 6
= 16751 1
s 19
s 16684
= 16754 1
s 20
s 16682
= 16757 1
+ 17 9
+ 112 16367
= 16760 113
= 1 15452
subst 16762 15438 9 16416 15465
refl 16759
law 16764
subst 16761 9 15438 16763 16765
= 1 16760
addS 17 8
law 16768
subst 16767 16759 16756 16769 16765
subst 16758 16759 16729 16766 16770
= 16754 193
refl 16753
law 16773
subst 16772 19 20 1290 16774
subst 16755 16756 16729 16771 16775
addS 18 1
law 16777
subst 16752 16753 16729 16776 16778
intro 16779
gen 16780
mp 16732 16750 16781
gen 16782
gen 16783
mp 24 16727 16784
intro 16785
= 15438 1787
imp 14 16787
all 16788
= 12798 2
ind 14
+ 0 5
= 1 16792
refl 2
law 16794
subst 16793 2 1 16201 16795
subst 16179 1 2 16796 12802
mp 16790 16791 16797
= 16367 1
s 13
= 1 12778
spec 11 1 1290
spec 10 5 16802
subst 16801 1787 16800 16803 12814
= 16367 193
refl 9
law 16806
subst 16805 8 13 1290 16807
subst 16799 16800 1787 16804 16808
subst 15453 9 1787 16809 16416
intro 16810
gen 16811
mp 16789 16798 16812
gen 16813
mp 16 16786 16814
intro 16815
+ 6 193
s 15438
= 16817 16818
imp 10 16819
all 16820
+ 193 0
= 16822 12799
ind 10
+ 6 0
= 16825 1
subst 15391 1 12798 16743 15414
add0 193
law 16828
subst 16826 193 12799 16827 16829
mp 16823 16824 16830
+ 168 6
= 16832 1
s 7
s 12780
= 16835 1
s 9
s 16367
= 16838 193
refl 16837
law 16840
subst 16839 9 15438 16763 16841
= 16835 193
refl 16834
law 16844
subst 16843 7 9 1290 16845
subst 16836 16837 16818 16842 16846
addS 6 1
law 16848
subst 16833 16834 16818 16847 16849
intro 16850
gen 16851
mp 16821 16831 16852
gen 16853
mp 12 16816 16854
intro 16855
+ 0 193
= 16857 193
imp 3 16858
all 16859
+ 0 0
= 16861 0
ind 3
add0 0
law 16864
mp 16862 16863 16865
+ 0 6
= 16867 1
s 2
s 16792
= 16870 193
refl 16869
law 16872
subst 16871 2 1 1290 16873
addS 0 1
law 16875
subst 16868 16869 193 16874 16876
intro 16877
gen 16878
mp 16860 16866 16879
mp 4 16856 16880"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (n3 + ((n1 * n1) + (Nat.succ 0)))) + n4) = (((Nat.succ (Nat.succ 0)) * n0) * n1)) → False)) → False))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ (n3 + ((n1 * n1) + (Nat.succ 0)))) + n4) = (((Nat.succ (Nat.succ 0)) * n0) * n1)))))))))))) :=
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
