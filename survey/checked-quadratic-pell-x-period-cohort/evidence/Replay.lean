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
* 57 57
+ 50 1
= 204 205
v n13
= 42 207
imp 208 9
all 209
imp 210 9
v n15
* 31 212
v n14
* 214 24
+ 213 215
s 216
+ 217 3
= 218 94
imp 219 9
all 220
imp 221 9
+ 99 216
= 57 223
imp 224 9
all 225
imp 226 9
imp 227 9
imp 222 228
imp 229 9
* 24 212
+ 31 231
s 232
+ 233 3
= 234 113
imp 235 9
all 236
imp 237 9
+ 118 232
= 75 239
imp 240 9
all 241
imp 242 9
imp 243 9
imp 238 244
imp 245 9
imp 246 9
imp 230 247
imp 248 9
imp 84 249
imp 66 250
imp 211 251
all 252
all 253
all 254
v n8
s 256
+ 257 3
s 43
* 259 5
s 260
= 258 261
imp 262 9
all 263
imp 264 9
* 3 261
+ 266 256
= 13 267
imp 268 9
all 269
imp 270 9
imp 271 9
imp 265 272
imp 273 9
+ 138 3
* 259 24
s 276
= 275 277
imp 278 9
all 279
imp 280 9
* 3 277
+ 282 57
= 31 283
imp 284 9
all 285
imp 286 9
imp 287 9
imp 281 288
imp 289 9
imp 290 9
imp 274 291
imp 292 9
imp 293 9
imp 255 294
imp 295 9
imp 296 9
imp 40 297
imp 298 9
imp 299 9
imp 22 300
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
imp 311 9
all 312
imp 313 9
= 42 85
imp 315 9
all 316
imp 317 9
imp 318 251
all 319
all 320
all 321
v n9
s 323
* 324 5
s 325
= 137 326
imp 327 9
all 328
imp 329 9
* 3 326
+ 331 50
= 13 332
imp 333 9
all 334
imp 335 9
imp 336 9
imp 330 337
imp 338 9
* 324 24
s 340
= 155 341
imp 342 9
all 343
imp 344 9
* 3 341
+ 346 75
= 31 347
imp 348 9
all 349
imp 350 9
imp 351 9
imp 345 352
imp 353 9
imp 354 9
imp 339 355
imp 356 9
imp 357 9
imp 322 358
imp 359 9
imp 360 9
imp 40 361
imp 362 9
imp 363 9
imp 22 364
imp 365 9
imp 366 9
all 367
imp 368 9
imp 369 9
all 370
imp 371 9
imp 372 9
all 373
imp 374 9
imp 375 9
all 376
imp 377 9
* 13 3
* 57 5
* 5 31
* 380 381
+ 382 31
= 379 383
imp 384 9
all 385
imp 386 9
imp 378 387
imp 314 388
imp 206 389
all 390
all 391
all 392
all 393
all 394
all 395
all 396
all 397
* 323 323
+ 256 1
= 399 400
= 42 212
imp 402 9
all 403
imp 404 9
v n17
* 31 406
v n16
* 408 24
+ 407 409
s 410
+ 411 3
= 412 94
imp 413 9
all 414
imp 415 9
+ 99 410
= 57 417
imp 418 9
all 419
imp 420 9
imp 421 9
imp 416 422
imp 423 9
* 24 406
+ 31 425
s 426
+ 427 3
= 428 113
imp 429 9
all 430
imp 431 9
+ 118 426
= 75 433
imp 434 9
all 435
imp 436 9
imp 437 9
imp 432 438
imp 439 9
imp 440 9
imp 424 441
imp 442 9
imp 84 443
imp 66 444
imp 405 445
all 446
all 447
all 448
+ 259 3
s 85
* 451 5
s 452
= 450 453
imp 454 9
all 455
imp 456 9
* 3 453
+ 458 43
= 13 459
imp 460 9
all 461
imp 462 9
imp 463 9
imp 457 464
imp 465 9
+ 324 3
* 451 24
s 468
= 467 469
imp 470 9
all 471
imp 472 9
* 3 469
+ 474 323
= 31 475
imp 476 9
all 477
imp 478 9
imp 479 9
imp 473 480
imp 481 9
imp 482 9
imp 466 483
imp 484 9
imp 485 9
imp 449 486
imp 487 9
imp 488 9
imp 40 489
imp 490 9
imp 491 9
imp 22 492
imp 493 9
imp 494 9
all 495
imp 496 9
imp 497 9
all 498
imp 499 9
imp 500 9
all 501
imp 502 9
imp 503 9
all 504
imp 505 9
= 42 214
imp 507 9
all 508
imp 509 9
imp 510 445
all 511
all 512
all 513
s 87
* 515 5
s 516
= 258 517
imp 518 9
all 519
imp 520 9
* 3 517
+ 522 256
= 13 523
imp 524 9
all 525
imp 526 9
imp 527 9
imp 521 528
imp 529 9
* 515 24
s 531
= 275 532
imp 533 9
all 534
imp 535 9
* 3 532
+ 537 57
= 31 538
imp 539 9
all 540
imp 541 9
imp 542 9
imp 536 543
imp 544 9
imp 545 9
imp 530 546
imp 547 9
imp 548 9
imp 514 549
imp 550 9
imp 551 9
imp 40 552
imp 553 9
imp 554 9
imp 22 555
imp 556 9
imp 557 9
all 558
imp 559 9
imp 560 9
all 561
imp 562 9
imp 563 9
all 564
imp 565 9
imp 566 9
all 567
imp 568 9
* 2 212
+ 570 214
= 42 571
imp 572 9
all 573
imp 574 9
imp 575 445
all 576
all 577
all 578
* 2 85
+ 580 87
s 581
* 582 5
s 583
= 137 584
imp 585 9
all 586
imp 587 9
* 3 584
+ 589 50
= 13 590
imp 591 9
all 592
imp 593 9
imp 594 9
imp 588 595
imp 596 9
* 582 24
s 598
= 155 599
imp 600 9
all 601
imp 602 9
* 3 599
+ 604 75
= 31 605
imp 606 9
all 607
imp 608 9
imp 609 9
imp 603 610
imp 611 9
imp 612 9
imp 597 613
imp 614 9
imp 615 9
imp 579 616
imp 617 9
imp 618 9
imp 40 619
imp 620 9
imp 621 9
imp 22 622
imp 623 9
imp 624 9
all 625
imp 626 9
imp 627 9
all 628
imp 629 9
imp 630 9
all 631
imp 632 9
imp 633 9
all 634
imp 635 9
+ 5 75
* 57 24
+ 637 638
* 57 3
+ 0 640
= 639 641
imp 642 9
all 643
imp 644 9
imp 645 9
all 646
imp 647 9
imp 636 648
imp 569 649
imp 506 650
imp 401 651
all 652
all 653
all 654
all 655
all 656
all 657
all 658
all 659
all 660
all 661
* 43 43
+ 323 1
= 663 664
+ 50 57
* 2 256
= 666 667
= 42 408
imp 669 9
all 670
imp 671 9
v n18
* 31 673
* 406 24
+ 674 675
s 676
+ 677 3
= 678 94
imp 679 9
all 680
imp 681 9
+ 99 676
= 57 683
imp 684 9
all 685
imp 686 9
imp 687 9
imp 682 688
imp 689 9
* 24 673
+ 31 691
s 692
+ 693 3
= 694 113
imp 695 9
all 696
imp 697 9
+ 118 692
= 75 699
imp 700 9
all 701
imp 702 9
imp 703 9
imp 698 704
imp 705 9
imp 706 9
imp 690 707
imp 708 9
imp 84 709
imp 66 710
imp 672 711
all 712
all 713
all 714
s 207
* 716 5
s 717
= 450 718
imp 719 9
all 720
imp 721 9
* 3 718
+ 723 43
= 13 724
imp 725 9
all 726
imp 727 9
imp 728 9
imp 722 729
imp 730 9
* 716 24
s 732
= 467 733
imp 734 9
all 735
imp 736 9
* 3 733
+ 738 323
= 31 739
imp 740 9
all 741
imp 742 9
imp 743 9
imp 737 744
imp 745 9
imp 746 9
imp 731 747
imp 748 9
imp 749 9
imp 715 750
imp 751 9
imp 752 9
imp 40 753
imp 754 9
imp 755 9
imp 22 756
imp 757 9
imp 758 9
all 759
imp 760 9
imp 761 9
all 762
imp 763 9
imp 764 9
all 765
imp 766 9
imp 767 9
all 768
imp 769 9
imp 405 711
all 771
all 772
all 773
= 258 453
imp 775 9
all 776
imp 777 9
+ 458 256
= 13 779
imp 780 9
all 781
imp 782 9
imp 783 9
imp 778 784
imp 785 9
= 275 469
imp 787 9
all 788
imp 789 9
+ 474 57
= 31 791
imp 792 9
all 793
imp 794 9
imp 795 9
imp 790 796
imp 797 9
imp 798 9
imp 786 799
imp 800 9
imp 801 9
imp 774 802
imp 803 9
imp 804 9
imp 40 805
imp 806 9
imp 807 9
imp 22 808
imp 809 9
imp 810 9
all 811
imp 812 9
imp 813 9
all 814
imp 815 9
imp 816 9
all 817
imp 818 9
imp 819 9
all 820
imp 821 9
imp 510 711
all 823
all 824
all 825
= 137 517
imp 827 9
all 828
imp 829 9
+ 522 50
= 13 831
imp 832 9
all 833
imp 834 9
imp 835 9
imp 830 836
imp 837 9
= 155 532
imp 839 9
all 840
imp 841 9
+ 537 75
= 31 843
imp 844 9
all 845
imp 846 9
imp 847 9
imp 842 848
imp 849 9
imp 850 9
imp 838 851
imp 852 9
imp 853 9
imp 826 854
imp 855 9
imp 856 9
imp 40 857
imp 858 9
imp 859 9
imp 22 860
imp 861 9
imp 862 9
all 863
imp 864 9
imp 865 9
all 866
imp 867 9
imp 868 9
all 869
imp 870 9
imp 871 9
all 872
imp 873 9
imp 874 648
imp 822 875
imp 770 876
imp 668 877
imp 665 878
all 879
all 880
all 881
all 882
all 883
all 884
all 885
all 886
all 887
all 888
all 889
s 2
s 891
* 892 212
+ 893 214
= 42 894
imp 895 9
all 896
imp 897 9
imp 898 445
all 899
all 900
all 901
* 892 85
+ 903 87
s 904
* 905 5
s 906
= 137 907
imp 908 9
all 909
imp 910 9
* 3 907
+ 912 50
= 13 913
imp 914 9
all 915
imp 916 9
imp 917 9
imp 911 918
imp 919 9
* 905 24
s 921
= 155 922
imp 923 9
all 924
imp 925 9
* 3 922
+ 927 75
= 31 928
imp 929 9
all 930
imp 931 9
imp 932 9
imp 926 933
imp 934 9
imp 935 9
imp 920 936
imp 937 9
imp 938 9
imp 902 939
imp 940 9
imp 941 9
imp 40 942
imp 943 9
imp 944 9
imp 22 945
imp 946 9
imp 947 9
all 948
imp 949 9
imp 950 9
all 951
imp 952 9
imp 953 9
all 954
imp 955 9
imp 956 9
all 957
imp 958 9
+ 5 638
+ 75 640
= 960 961
imp 962 9
all 963
imp 964 9
imp 965 9
all 966
imp 967 9
imp 959 968
imp 569 969
imp 506 970
imp 401 971
all 972
all 973
all 974
all 975
all 976
all 977
all 978
all 979
all 980
all 981
* 87 87
+ 43 1
= 983 984
+ 57 256
* 892 323
= 986 987
+ 50 256
* 2 323
= 989 990
= 42 406
imp 992 9
all 993
imp 994 9
v n19
* 31 996
* 673 24
+ 997 998
s 999
+ 1000 3
= 1001 94
imp 1002 9
all 1003
imp 1004 9
+ 99 999
= 57 1006
imp 1007 9
all 1008
imp 1009 9
imp 1010 9
imp 1005 1011
imp 1012 9
* 24 996
+ 31 1014
s 1015
+ 1016 3
= 1017 113
imp 1018 9
all 1019
imp 1020 9
+ 118 1015
= 75 1022
imp 1023 9
all 1024
imp 1025 9
imp 1026 9
imp 1021 1027
imp 1028 9
imp 1029 9
imp 1013 1030
imp 1031 9
imp 84 1032
imp 66 1033
imp 995 1034
all 1035
all 1036
all 1037
s 214
* 1039 5
s 1040
= 450 1041
imp 1042 9
all 1043
imp 1044 9
* 3 1041
+ 1046 43
= 13 1047
imp 1048 9
all 1049
imp 1050 9
imp 1051 9
imp 1045 1052
imp 1053 9
* 1039 24
s 1055
= 467 1056
imp 1057 9
all 1058
imp 1059 9
* 3 1056
+ 1061 323
= 31 1062
imp 1063 9
all 1064
imp 1065 9
imp 1066 9
imp 1060 1067
imp 1068 9
imp 1069 9
imp 1054 1070
imp 1071 9
imp 1072 9
imp 1038 1073
imp 1074 9
imp 1075 9
imp 40 1076
imp 1077 9
imp 1078 9
imp 22 1079
imp 1080 9
imp 1081 9
all 1082
imp 1083 9
imp 1084 9
all 1085
imp 1086 9
imp 1087 9
all 1088
imp 1089 9
imp 1090 9
all 1091
imp 1092 9
imp 672 1034
all 1094
all 1095
all 1096
= 258 718
imp 1098 9
all 1099
imp 1100 9
+ 723 256
= 13 1102
imp 1103 9
all 1104
imp 1105 9
imp 1106 9
imp 1101 1107
imp 1108 9
= 275 733
imp 1110 9
all 1111
imp 1112 9
+ 738 57
= 31 1114
imp 1115 9
all 1116
imp 1117 9
imp 1118 9
imp 1113 1119
imp 1120 9
imp 1121 9
imp 1109 1122
imp 1123 9
imp 1124 9
imp 1097 1125
imp 1126 9
imp 1127 9
imp 40 1128
imp 1129 9
imp 1130 9
imp 22 1131
imp 1132 9
imp 1133 9
all 1134
imp 1135 9
imp 1136 9
all 1137
imp 1138 9
imp 1139 9
all 1140
imp 1141 9
imp 1142 9
all 1143
imp 1144 9
imp 405 1034
all 1146
all 1147
all 1148
= 137 453
imp 1150 9
all 1151
imp 1152 9
+ 458 50
= 13 1154
imp 1155 9
all 1156
imp 1157 9
imp 1158 9
imp 1153 1159
imp 1160 9
= 155 469
imp 1162 9
all 1163
imp 1164 9
+ 474 75
= 31 1166
imp 1167 9
all 1168
imp 1169 9
imp 1170 9
imp 1165 1171
imp 1172 9
imp 1173 9
imp 1161 1174
imp 1175 9
imp 1176 9
imp 1149 1177
imp 1178 9
imp 1179 9
imp 40 1180
imp 1181 9
imp 1182 9
imp 22 1183
imp 1184 9
imp 1185 9
all 1186
imp 1187 9
imp 1188 9
all 1189
imp 1190 9
imp 1191 9
all 1192
imp 1193 9
imp 1194 9
all 1195
imp 1196 9
imp 1197 968
imp 1145 1198
imp 1093 1199
imp 991 1200
imp 988 1201
imp 985 1202
all 1203
all 1204
all 1205
all 1206
all 1207
all 1208
all 1209
all 1210
all 1211
all 1212
all 1213
all 1214
imp 1215 9
imp 982 1216
imp 1217 9
imp 1218 9
imp 890 1219
imp 1220 9
imp 1221 9
imp 662 1222
imp 1223 9
imp 1224 9
imp 398 1225
imp 1226 9
imp 1227 9
imp 203 1228
imp 1229 9"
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
* 17 896
* 889 5
+ 1084 1085
s 1086
+ 1087 1
= 1088 302
imp 1089 89
all 1090
imp 1091 89
+ 307 1086
= 267 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1092 1098
imp 1099 89
* 5 896
+ 17 1101
s 1102
+ 1103 1
= 1104 321
imp 1105 89
all 1106
imp 1107 89
+ 326 1102
= 283 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
imp 1108 1114
imp 1115 89
imp 1116 89
imp 1100 1117
imp 1118 89
imp 292 1119
imp 276 1120
imp 259 1121
all 1122
all 1123
all 1124
= 939 224
imp 1126 89
all 1127
imp 1128 89
+ 229 260
= 132 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 1129 1135
imp 1136 89
= 956 240
imp 1138 89
all 1139
imp 1140 89
+ 245 283
= 17 1142
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
imp 1141 1147
imp 1148 89
imp 1149 89
imp 1137 1150
imp 1151 89
imp 1152 89
imp 1125 1153
imp 1154 89
imp 1155 89
imp 253 1156
imp 1157 89
imp 1158 89
imp 237 1159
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
imp 1170 89
all 1171
imp 1172 89
= 5 51
imp 1174 197
imp 1175 89
imp 1173 1176
all 1177
all 1178
all 1179
all 1180
= 939 1012
imp 1182 89
all 1183
imp 1184 89
+ 1017 260
= 132 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1185 1191
imp 1192 89
= 956 1031
imp 1194 89
all 1195
imp 1196 89
+ 1036 283
= 17 1198
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
imp 1197 1203
imp 1204 89
imp 1205 89
imp 1193 1206
imp 1207 89
imp 1208 89
imp 1004 1209
imp 1210 89
imp 1211 89
imp 253 1212
imp 1213 89
imp 1214 89
imp 237 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
= 255 894
imp 1230 89
all 1231
imp 1232 89
v n14
* 17 1234
v n13
* 1236 5
+ 1235 1237
s 1238
+ 1239 1
= 1240 302
imp 1241 89
all 1242
imp 1243 89
+ 307 1238
= 267 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 1244 1250
imp 1251 89
* 5 1234
+ 17 1253
s 1254
+ 1255 1
= 1256 321
imp 1257 89
all 1258
imp 1259 89
+ 326 1254
= 283 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1260 1266
imp 1267 89
imp 1268 89
imp 1252 1269
imp 1270 89
imp 292 1271
imp 276 1272
imp 1233 1273
all 1274
all 1275
all 1276
s 293
* 1278 117
s 1279
= 939 1280
imp 1281 89
all 1282
imp 1283 89
* 1 1280
+ 1285 260
= 132 1286
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
imp 1284 1291
imp 1292 89
* 1278 5
s 1294
= 956 1295
imp 1296 89
all 1297
imp 1298 89
* 1 1295
+ 1300 283
= 17 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1299 1306
imp 1307 89
imp 1308 89
imp 1293 1309
imp 1310 89
imp 1311 89
imp 1277 1312
imp 1313 89
imp 1314 89
imp 253 1315
imp 1316 89
imp 1317 89
imp 237 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
* 5 260
* 283 1
+ 1333 1334
= 117 1335
* 1 260
+ 5 1337
= 17 1338
imp 1339 89
imp 1336 1340
imp 1341 89
imp 1342 89
imp 1332 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1229 1351
all 1352
all 1353
all 1354
all 1355
all 1356
* 117 117
+ 17 51
= 1358 1359
* 1 1
* 17 1361
+ 1362 51
= 491 1363
* 5 117
+ 1365 70
* 1366 1366
* 1 117
+ 5 1368
* 1369 1369
* 17 1370
+ 1371 51
= 1367 1372
imp 1364 1373
imp 1360 1374
all 1375
all 1376
all 1377
all 1378
+ 1 51
= 491 1380
* 117 1361
+ 1382 51
= 491 1383
imp 995 1384
all 1385
all 1386
all 1387
imp 1381 1388
all 1389
all 1390
* 267 267
+ 260 51
= 1392 1393
= 255 1236
imp 1395 89
all 1396
imp 1397 89
v n15
* 17 1399
* 1234 5
+ 1400 1401
s 1402
+ 1403 1
= 1404 302
imp 1405 89
all 1406
imp 1407 89
+ 307 1402
= 267 1409
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
imp 1408 1414
imp 1415 89
* 5 1399
+ 17 1417
s 1418
+ 1419 1
= 1420 321
imp 1421 89
all 1422
imp 1423 89
+ 326 1418
= 283 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1424 1430
imp 1431 89
imp 1432 89
imp 1416 1433
imp 1434 89
imp 292 1435
imp 276 1436
imp 1398 1437
all 1438
all 1439
all 1440
s 295
+ 1442 1
* 996 117
s 1444
= 1443 1445
imp 1446 89
all 1447
imp 1448 89
* 1 1445
+ 1450 295
= 132 1451
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1449 1456
imp 1457 89
+ 940 1
* 996 5
s 1460
= 1459 1461
imp 1462 89
all 1463
imp 1464 89
* 1 1461
+ 1466 267
= 17 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 1465 1472
imp 1473 89
imp 1474 89
imp 1458 1475
imp 1476 89
imp 1477 89
imp 1441 1478
imp 1479 89
imp 1480 89
imp 253 1481
imp 1482 89
imp 1483 89
imp 237 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1233 1437
all 1499
all 1500
all 1501
imp 1502 1312
imp 1503 89
imp 1504 89
imp 253 1505
imp 1506 89
imp 1507 89
imp 237 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
* 132 1
* 267 117
* 1524 500
+ 1525 17
= 1523 1526
imp 1527 89
all 1528
imp 1529 89
imp 1522 1530
imp 1498 1531
imp 1394 1532
all 1533
all 1534
all 1535
all 1536
all 1537
all 1538
all 1539
all 1540
= 70 5
imp 1542 89
all 1543
imp 1544 89
+ 17 153
+ 0 391
= 1546 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1545 1554
all 1555
all 1556
= 1443 1280
imp 1558 89
all 1559
imp 1560 89
+ 1285 295
= 132 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1561 1567
imp 1568 89
= 1459 1295
imp 1570 89
all 1571
imp 1572 89
+ 1300 267
= 17 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
imp 1573 1579
imp 1580 89
imp 1581 89
imp 1569 1582
imp 1583 89
imp 1584 89
imp 1277 1585
imp 1586 89
imp 1587 89
imp 253 1588
imp 1589 89
imp 1590 89
imp 237 1591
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
imp 1602 89
all 1603
imp 1604 89
= 117 5
= 17 1
imp 1607 89
imp 1606 1608
imp 1609 89
imp 1332 1610
imp 1605 1611
all 1612
all 1613
all 1614
all 1615
all 1616
all 1617
all 1618
v n17
* 17 1620
v n16
* 1622 5
+ 1621 1623
s 1624
+ 1625 1
= 1626 302
imp 1627 89
all 1628
imp 1629 89
+ 307 1624
= 267 1631
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1630 1636
imp 1637 89
* 5 1620
+ 17 1639
s 1640
+ 1641 1
= 1642 321
imp 1643 89
all 1644
imp 1645 89
+ 326 1640
= 283 1647
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 1646 1652
imp 1653 89
imp 1654 89
imp 1638 1655
imp 1656 89
imp 292 1657
imp 276 1658
imp 1233 1659
all 1660
all 1661
all 1662
imp 1663 1585
imp 1664 89
imp 1665 89
imp 253 1666
imp 1667 89
imp 1668 89
imp 237 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
+ 1399 894
= 255 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 1659
all 1689
all 1690
all 1691
+ 894 293
s 1693
* 1694 117
s 1695
= 939 1696
imp 1697 89
all 1698
imp 1699 89
* 1 1696
+ 1701 260
= 132 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1700 1707
imp 1708 89
* 1694 5
s 1710
= 956 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 283
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
imp 1724 89
imp 1709 1725
imp 1726 89
imp 1727 89
imp 1692 1728
imp 1729 89
imp 1730 89
imp 253 1731
imp 1732 89
imp 1733 89
imp 237 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
* 260 117
* 1006 17
+ 1749 1750
= 5 1751
* 260 17
* 283 117
+ 1753 1754
= 1 1755
imp 1756 89
imp 1752 1757
imp 1758 89
imp 1748 1759
imp 1683 1760
all 1761
all 1762
all 1763
all 1764
all 1765
imp 995 1766
all 1767
all 1768
all 1769
all 1770
all 1771
= 391 5
imp 1773 89
all 1774
imp 1775 89
= 391 18
imp 1777 89
all 1778
imp 1779 89
imp 1776 1780
imp 395 1781
all 1782
all 1783
all 1784
* 260 260
+ 283 51
= 1786 1787
* 221 894
= 255 1789
imp 1790 89
all 1791
imp 1792 89
imp 1793 1273
all 1794
all 1795
all 1796
* 221 293
s 1798
* 1799 117
s 1800
= 939 1801
imp 1802 89
all 1803
imp 1804 89
* 1 1801
+ 1806 260
= 132 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1805 1812
imp 1813 89
* 1799 5
s 1815
= 956 1816
imp 1817 89
all 1818
imp 1819 89
* 1 1816
+ 1821 283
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
imp 1797 1833
imp 1834 89
imp 1835 89
imp 253 1836
imp 1837 89
imp 1838 89
imp 237 1839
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
= 1523 1359
imp 1854 89
all 1855
imp 1856 89
= 1523 5
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1857 1862
imp 1863 89
imp 1853 1864
imp 1605 1865
imp 1788 1866
all 1867
all 1868
all 1869
all 1870
all 1871
all 1872
all 1873
* 293 293
+ 295 51
= 1875 1876
= 255 1399
imp 1878 89
all 1879
imp 1880 89
imp 1881 1659
all 1882
all 1883
all 1884
+ 996 1
s 894
* 1887 117
s 1888
= 1886 1889
imp 1890 89
all 1891
imp 1892 89
* 1 1889
+ 1894 889
= 132 1895
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
imp 1893 1900
imp 1901 89
+ 1278 1
* 1887 5
s 1904
= 1903 1905
imp 1906 89
all 1907
imp 1908 89
* 1 1905
+ 1910 293
= 17 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1909 1916
imp 1917 89
imp 1918 89
imp 1902 1919
imp 1920 89
imp 1921 89
imp 1885 1922
imp 1923 89
imp 1924 89
imp 253 1925
imp 1926 89
imp 1927 89
imp 237 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
= 255 1234
imp 1943 89
all 1944
imp 1945 89
imp 1946 1659
all 1947
all 1948
all 1949
s 896
* 1951 117
s 1952
= 1443 1953
imp 1954 89
all 1955
imp 1956 89
* 1 1953
+ 1958 295
= 132 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1957 1964
imp 1965 89
* 1951 5
s 1967
= 1459 1968
imp 1969 89
all 1970
imp 1971 89
* 1 1968
+ 1973 267
= 17 1974
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
imp 1972 1979
imp 1980 89
imp 1981 89
imp 1966 1982
imp 1983 89
imp 1984 89
imp 1950 1985
imp 1986 89
imp 1987 89
imp 253 1988
imp 1989 89
imp 1990 89
imp 237 1991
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
imp 2002 89
all 2003
imp 2004 89
* 221 1399
+ 2006 1234
= 255 2007
imp 2008 89
all 2009
imp 2010 89
imp 2011 1659
all 2012
all 2013
all 2014
+ 1789 896
s 2016
* 2017 117
s 2018
= 939 2019
imp 2020 89
all 2021
imp 2022 89
* 1 2019
+ 2024 260
= 132 2025
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 2023 2030
imp 2031 89
* 2017 5
s 2033
= 956 2034
imp 2035 89
all 2036
imp 2037 89
* 1 2034
+ 2039 283
= 17 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 2038 2045
imp 2046 89
imp 2047 89
imp 2032 2048
imp 2049 89
imp 2050 89
imp 2015 2051
imp 2052 89
imp 2053 89
imp 253 2054
imp 2055 89
imp 2056 89
imp 237 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
+ 117 283
* 267 5
+ 2072 2073
* 267 1
+ 0 2075
= 2074 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2071 2083
imp 2005 2084
imp 1942 2085
imp 1877 2086
all 2087
all 2088
all 2089
all 2090
all 2091
all 2092
all 2093
all 2094
all 2095
all 2096
= 8 0
imp 2098 89
all 2099
imp 2100 89
imp 2101 196
all 2102
imp 1780 1776
imp 395 2104
all 2105
all 2106
all 2107
* 889 889
+ 293 51
= 2109 2110
+ 260 267
= 2112 295
v n18
* 17 2114
* 1620 5
+ 2115 2116
s 2117
+ 2118 1
= 2119 302
imp 2120 89
all 2121
imp 2122 89
+ 307 2117
= 267 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2123 2129
imp 2130 89
* 5 2114
+ 17 2132
s 2133
+ 2134 1
= 2135 321
imp 2136 89
all 2137
imp 2138 89
+ 326 2133
= 283 2140
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
imp 2139 2145
imp 2146 89
imp 2147 89
imp 2131 2148
imp 2149 89
imp 292 2150
imp 276 2151
imp 1946 2152
all 2153
all 2154
all 2155
= 1886 1953
imp 2157 89
all 2158
imp 2159 89
+ 1958 889
= 132 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2160 2166
imp 2167 89
= 1903 1968
imp 2169 89
all 2170
imp 2171 89
+ 1973 293
= 17 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 2172 2178
imp 2179 89
imp 2180 89
imp 2168 2181
imp 2182 89
imp 2183 89
imp 2156 2184
imp 2185 89
imp 2186 89
imp 253 2187
imp 2188 89
imp 2189 89
imp 237 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 1881 2152
all 2205
all 2206
all 2207
= 1443 1889
imp 2209 89
all 2210
imp 2211 89
+ 1894 295
= 132 2213
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
imp 2212 2218
imp 2219 89
= 1459 1905
imp 2221 89
all 2222
imp 2223 89
+ 1910 267
= 17 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2224 2230
imp 2231 89
imp 2232 89
imp 2220 2233
imp 2234 89
imp 2235 89
imp 2208 2236
imp 2237 89
imp 2238 89
imp 253 2239
imp 2240 89
imp 2241 89
imp 237 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
= 255 1622
imp 2257 89
all 2258
imp 2259 89
imp 2260 2152
all 2261
all 2262
all 2263
s 1236
* 2265 117
s 2266
= 939 2267
imp 2268 89
all 2269
imp 2270 89
* 1 2267
+ 2272 260
= 132 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2271 2278
imp 2279 89
* 2265 5
s 2281
= 956 2282
imp 2283 89
all 2284
imp 2285 89
* 1 2282
+ 2287 283
= 17 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2286 2293
imp 2294 89
imp 2295 89
imp 2280 2296
imp 2297 89
imp 2298 89
imp 2264 2299
imp 2300 89
imp 2301 89
imp 253 2302
imp 2303 89
imp 2304 89
imp 237 2305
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
imp 2316 89
all 2317
imp 2318 89
* 293 1
* 2320 17
+ 283 2321
= 2322 1365
* 5 17
+ 132 2324
= 2325 391
imp 2326 89
imp 2323 2327
imp 2328 89
imp 2319 2329
imp 2256 2330
imp 2204 2331
imp 2113 2332
imp 2111 2333
all 2334
all 2335
all 2336
all 2337
all 2338
all 2339
all 2340
all 2341
all 2342
all 2343
all 2344
* 221 295
= 2112 2346
= 1886 2267
imp 2348 89
all 2349
imp 2350 89
+ 2272 889
= 132 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2351 2357
imp 2358 89
= 1903 2282
imp 2360 89
all 2361
imp 2362 89
+ 2287 293
= 17 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2363 2369
imp 2370 89
imp 2371 89
imp 2359 2372
imp 2373 89
imp 2374 89
imp 2264 2375
imp 2376 89
imp 2377 89
imp 253 2378
imp 2379 89
imp 2380 89
imp 237 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
= 939 1953
imp 2396 89
all 2397
imp 2398 89
+ 1958 260
= 132 2400
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
imp 2399 2405
imp 2406 89
= 956 1968
imp 2408 89
all 2409
imp 2410 89
+ 1973 283
= 17 2412
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 2411 2417
imp 2418 89
imp 2419 89
imp 2407 2420
imp 2421 89
imp 2422 89
imp 2156 2423
imp 2424 89
imp 2425 89
imp 253 2426
imp 2427 89
imp 2428 89
imp 237 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 2083
imp 2256 2444
imp 2395 2445
imp 2347 2446
imp 2111 2447
all 2448
all 2449
all 2450
all 2451
all 2452
all 2453
all 2454
all 2455
all 2456
all 2457
all 2458
* 283 5
+ 138 2460
+ 117 17
+ 2462 1334
= 2461 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
+ 132 2460
+ 117 1334
= 2471 2472
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2470 2479
all 2480
all 2481
all 2482
all 2483
+ 117 2460
+ 17 1334
= 2485 2486
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
= 2471 2486
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2493 2500
imp 2479 2501
all 2502
all 2503
all 2504
all 2505
* 132 5
+ 117 2507
+ 17 1523
= 2508 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
+ 17 2507
+ 117 1523
= 2517 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2516 2525
all 2526
all 2527
all 2528
s 221
s 2530
* 2531 1399
+ 2532 1234
= 255 2533
imp 2534 89
all 2535
imp 2536 89
imp 2537 1659
all 2538
all 2539
all 2540
* 2531 894
+ 2542 896
s 2543
* 2544 117
s 2545
= 939 2546
imp 2547 89
all 2548
imp 2549 89
* 1 2546
+ 2551 260
= 132 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 2550 2557
imp 2558 89
* 2544 5
s 2560
= 956 2561
imp 2562 89
all 2563
imp 2564 89
* 1 2561
+ 2566 283
= 17 2567
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
imp 2565 2572
imp 2573 89
imp 2574 89
imp 2559 2575
imp 2576 89
imp 2577 89
imp 2541 2578
imp 2579 89
imp 2580 89
imp 253 2581
imp 2582 89
imp 2583 89
imp 237 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
+ 117 2073
+ 283 2075
= 2599 2600
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2598 2607
imp 2005 2608
imp 1942 2609
imp 1877 2610
all 2611
all 2612
all 2613
all 2614
all 2615
all 2616
all 2617
all 2618
all 2619
all 2620
* 896 896
+ 889 51
= 2622 2623
+ 267 295
* 2531 293
= 2625 2626
+ 260 295
= 2628 1798
= 255 1620
imp 2630 89
all 2631
imp 2632 89
v n19
* 17 2634
* 2114 5
+ 2635 2636
s 2637
+ 2638 1
= 2639 302
imp 2640 89
all 2641
imp 2642 89
+ 307 2637
= 267 2644
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 2643 2649
imp 2650 89
* 5 2634
+ 17 2652
s 2653
+ 2654 1
= 2655 321
imp 2656 89
all 2657
imp 2658 89
+ 326 2653
= 283 2660
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
imp 2659 2665
imp 2666 89
imp 2667 89
imp 2651 2668
imp 2669 89
imp 292 2670
imp 276 2671
imp 2633 2672
all 2673
all 2674
all 2675
s 1234
* 2677 117
s 2678
= 1886 2679
imp 2680 89
all 2681
imp 2682 89
* 1 2679
+ 2684 889
= 132 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2683 2690
imp 2691 89
* 2677 5
s 2693
= 1903 2694
imp 2695 89
all 2696
imp 2697 89
* 1 2694
+ 2699 293
= 17 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 2698 2705
imp 2706 89
imp 2707 89
imp 2692 2708
imp 2709 89
imp 2710 89
imp 2676 2711
imp 2712 89
imp 2713 89
imp 253 2714
imp 2715 89
imp 2716 89
imp 237 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2260 2672
all 2732
all 2733
all 2734
= 1443 2267
imp 2736 89
all 2737
imp 2738 89
+ 2272 295
= 132 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2739 2745
imp 2746 89
= 1459 2282
imp 2748 89
all 2749
imp 2750 89
+ 2287 267
= 17 2752
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
imp 2751 2757
imp 2758 89
imp 2759 89
imp 2747 2760
imp 2761 89
imp 2762 89
imp 2735 2763
imp 2764 89
imp 2765 89
imp 253 2766
imp 2767 89
imp 2768 89
imp 237 2769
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
imp 1881 2672
all 2784
all 2785
all 2786
= 939 1889
imp 2788 89
all 2789
imp 2790 89
+ 1894 260
= 132 2792
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
imp 2791 2797
imp 2798 89
= 956 1905
imp 2800 89
all 2801
imp 2802 89
+ 1910 283
= 17 2804
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
imp 2803 2809
imp 2810 89
imp 2811 89
imp 2799 2812
imp 2813 89
imp 2814 89
imp 2787 2815
imp 2816 89
imp 2817 89
imp 253 2818
imp 2819 89
imp 2820 89
imp 237 2821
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
imp 2832 89
all 2833
imp 2834 89
imp 2835 2607
imp 2783 2836
imp 2731 2837
imp 2629 2838
imp 2627 2839
imp 2624 2840
all 2841
all 2842
all 2843
all 2844
all 2845
all 2846
all 2847
all 2848
all 2849
all 2850
all 2851
all 2852
imp 2853 89
imp 2621 2854
imp 2855 89
imp 2856 89
imp 2459 2857
imp 2858 89
imp 2859 89
imp 2097 2860
imp 2861 89
imp 2862 89
imp 1541 2863
imp 2864 89
hyp
mp 1083 2866 2866
mp 1541 2866 2866
mp 2097 2866 2866
mp 2459 2866 2866
mp 2621 2866 2866
mp 2853 2871 2866
intro 2872
mp 2856 2870 2873
intro 2874
mp 2859 2869 2875
intro 2876
mp 2862 2868 2877
intro 2878
mp 2865 2867 2879
intro 2880
intro 2881
v n21
* 17 2883
v n20
* 2885 5
+ 2884 2886
s 2887
+ 2888 1
= 2889 302
imp 2890 89
all 2891
imp 2892 89
+ 307 2887
= 267 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2893 2899
imp 2900 89
* 5 2883
+ 17 2902
s 2903
+ 2904 1
= 2905 321
imp 2906 89
all 2907
imp 2908 89
+ 326 2903
= 283 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2909 2915
imp 2916 89
imp 2917 89
imp 2901 2918
imp 2919 89
imp 292 2920
imp 276 2921
imp 2260 2922
all 2923
all 2924
all 2925
imp 2926 2299
imp 2927 89
imp 2928 89
imp 253 2929
imp 2930 89
imp 2931 89
imp 237 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
v n22
* 17 2952
* 2883 5
+ 2953 2954
s 2955
+ 2956 1
= 2957 302
imp 2958 89
all 2959
imp 2960 89
+ 307 2955
= 267 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 2961 2967
imp 2968 89
* 5 2952
+ 17 2970
s 2971
+ 2972 1
= 2973 321
imp 2974 89
all 2975
imp 2976 89
+ 326 2971
= 283 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2977 2983
imp 2984 89
imp 2985 89
imp 2969 2986
imp 2987 89
imp 292 2988
imp 276 2989
imp 893 2990
all 2991
all 2992
all 2993
imp 2994 975
imp 2995 89
imp 2996 89
imp 253 2997
imp 2998 89
imp 2999 89
imp 237 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
v n23
* 17 3021
+ 3022 897
s 3023
+ 3024 1
= 3025 302
imp 3026 89
all 3027
imp 3028 89
+ 307 3023
= 267 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3029 3035
imp 3036 89
* 5 3021
+ 17 3038
s 3039
+ 3040 1
= 3041 321
imp 3042 89
all 3043
imp 3044 89
+ 326 3039
= 283 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3045 3051
imp 3052 89
imp 3053 89
imp 3037 3054
imp 3055 89
imp 292 3056
imp 276 3057
imp 893 3058
all 3059
all 3060
all 3061
imp 3062 975
imp 3063 89
imp 3064 89
imp 253 3065
imp 3066 89
imp 3067 89
imp 237 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
all 3088
spec 1082 896 2866
spec 3089 889 3090
spec 3020 260 3091
+ 132 296
* 295 1
+ 260 3094
= 3093 3095
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
* 293 5
+ 283 3103
+ 267 2320
= 3104 3105
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
+ 283 117
+ 3113 3103
+ 267 117
+ 3115 2320
= 3114 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
+ 260 17
+ 3124 1085
+ 295 17
* 889 1
+ 3126 3127
= 3125 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
+ 260 1085
+ 295 3127
= 3136 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3135 3144
+ 267 17
+ 3146 897
* 896 1
+ 2462 3148
= 3147 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
+ 267 897
+ 117 3148
= 3157 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3156 3165
all 3166
* 894 5
+ 138 3168
* 894 1
+ 2462 3170
= 3169 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
+ 132 3168
+ 117 3170
= 3179 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3178 3187
all 3188
all 3189
spec 2483 267 2866
spec 3190 117 3191
spec 3167 283 3192
spec 3145 5 3193
+ 0 3103
= 3195 3116
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
+ 0 2320
= 3114 3203
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
+ 260 132
+ 3211 1085
+ 0 3127
= 3212 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
+ 0 1085
+ 17 3127
= 3221 3222
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
= 3212 3222
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3229 3236
imp 3220 3237
+ 267 283
+ 3239 897
= 3240 3158
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
+ 117 897
+ 17 3148
= 3248 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
= 3240 3249
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3256 3263
imp 3247 3264
all 3265
+ 117 3168
+ 17 3170
= 3267 3268
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
= 3179 3268
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3275 3282
imp 3187 3283
all 3284
all 3285
spec 2505 267 2866
spec 3286 140 3287
spec 3266 0 3288
spec 3238 623 3289
* 221 2634
+ 3291 1622
= 255 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 2922
all 3297
all 3298
all 3299
* 221 1622
+ 3301 1236
s 3302
* 3303 117
s 3304
= 1443 3305
imp 3306 89
all 3307
imp 3308 89
* 1 3305
+ 3310 295
= 132 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 3309 3316
imp 3317 89
* 3303 5
s 3319
= 1459 3320
imp 3321 89
all 3322
imp 3323 89
* 1 3320
+ 3325 267
= 17 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3324 3331
imp 3332 89
imp 3333 89
imp 3318 3334
imp 3335 89
imp 3336 89
imp 3300 3337
imp 3338 89
imp 3339 89
imp 253 3340
imp 3341 89
imp 3342 89
imp 237 3343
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
= 255 2634
imp 3358 89
all 3359
imp 3360 89
imp 3361 2922
all 3362
all 3363
all 3364
+ 1887 1
s 1622
* 3367 117
s 3368
= 3366 3369
imp 3370 89
all 3371
imp 3372 89
* 1 3369
+ 3374 894
= 132 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 3373 3380
imp 3381 89
+ 1951 1
* 3367 5
s 3384
= 3383 3385
imp 3386 89
all 3387
imp 3388 89
* 1 3385
+ 3390 896
= 17 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 3389 3396
imp 3397 89
imp 3398 89
imp 3382 3399
imp 3400 89
imp 3401 89
imp 3365 3402
imp 3403 89
imp 3404 89
imp 253 3405
imp 3406 89
imp 3407 89
imp 237 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
* 1236 1236
+ 894 51
= 3423 3424
* 1234 1234
+ 1236 51
= 3426 3427
= 255 2885
imp 3429 89
all 3430
imp 3431 89
imp 3432 2990
all 3433
all 3434
all 3435
+ 2265 1
s 1620
* 3438 117
s 3439
= 3437 3440
imp 3441 89
all 3442
imp 3443 89
* 1 3440
+ 3445 1236
= 132 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3444 3451
imp 3452 89
* 3438 5
s 3454
= 3366 3455
imp 3456 89
all 3457
imp 3458 89
* 1 3455
+ 3460 894
= 17 3461
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 3459 3466
imp 3467 89
imp 3468 89
imp 3453 3469
imp 3470 89
imp 3471 89
imp 3436 3472
imp 3473 89
imp 3474 89
imp 253 3475
imp 3476 89
imp 3477 89
imp 237 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 2633 2990
all 3493
all 3494
all 3495
= 1459 2679
imp 3497 89
all 3498
imp 3499 89
+ 2684 267
= 132 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3500 3506
imp 3507 89
= 939 2694
imp 3509 89
all 3510
imp 3511 89
+ 2699 260
= 17 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3512 3518
imp 3519 89
imp 3520 89
imp 3508 3521
imp 3522 89
imp 3523 89
imp 3496 3524
imp 3525 89
imp 3526 89
imp 253 3527
imp 3528 89
imp 3529 89
imp 237 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
* 221 2885
+ 3545 1620
= 255 3546
imp 3547 89
all 3548
imp 3549 89
imp 3550 2990
all 3551
all 3552
all 3553
* 221 1620
+ 3555 1234
s 3556
* 3557 117
s 3558
= 1903 3559
imp 3560 89
all 3561
imp 3562 89
* 1 3559
+ 3564 293
= 132 3565
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 3563 3570
imp 3571 89
* 3557 5
s 3573
= 956 3574
imp 3575 89
all 3576
imp 3577 89
* 1 3574
+ 3579 283
= 17 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3578 3585
imp 3586 89
imp 3587 89
imp 3572 3588
imp 3589 89
imp 3590 89
imp 3554 3591
imp 3592 89
imp 3593 89
imp 253 3594
imp 3595 89
imp 3596 89
imp 237 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 3220
imp 3544 3612
imp 3492 3613
imp 3428 3614
* 1399 1399
+ 1234 51
= 3616 3617
= 255 2883
imp 3619 89
all 3620
imp 3621 89
* 2952 5
+ 3022 3623
s 3624
+ 3625 1
= 3626 302
imp 3627 89
all 3628
imp 3629 89
+ 307 3624
= 267 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 3630 3636
imp 3637 89
imp 3638 3054
imp 3639 89
imp 292 3640
imp 276 3641
imp 3622 3642
all 3643
all 3644
all 3645
+ 2677 1
s 2114
* 3648 117
s 3649
= 3647 3650
imp 3651 89
all 3652
imp 3653 89
* 1 3650
+ 3655 1234
= 132 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3654 3661
imp 3662 89
* 3648 5
s 3664
= 3437 3665
imp 3666 89
all 3667
imp 3668 89
* 1 3665
+ 3670 1236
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
imp 3646 3682
imp 3683 89
imp 3684 89
imp 253 3685
imp 3686 89
imp 3687 89
imp 237 3688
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
= 255 2114
imp 3703 89
all 3704
imp 3705 89
imp 3706 3642
all 3707
all 3708
all 3709
s 1399
* 3711 117
s 3712
= 1443 3713
imp 3714 89
all 3715
imp 3716 89
* 1 3713
+ 3718 295
= 132 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3717 3724
imp 3725 89
* 3711 5
s 3727
= 1459 3728
imp 3729 89
all 3730
imp 3731 89
* 1 3728
+ 3733 267
= 17 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3732 3739
imp 3740 89
imp 3741 89
imp 3726 3742
imp 3743 89
imp 3744 89
imp 3710 3745
imp 3746 89
imp 3747 89
imp 253 3748
imp 3749 89
imp 3750 89
imp 237 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
* 221 2883
+ 3766 2114
= 255 3767
imp 3768 89
all 3769
imp 3770 89
imp 3771 3642
all 3772
all 3773
all 3774
* 221 2114
+ 3776 1399
s 3777
* 3778 117
s 3779
= 939 3780
imp 3781 89
all 3782
imp 3783 89
* 1 3780
+ 3785 260
= 132 3786
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
imp 3784 3791
imp 3792 89
* 3778 5
s 3794
= 956 3795
imp 3796 89
all 3797
imp 3798 89
* 1 3795
+ 3800 283
= 17 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 3799 3806
imp 3807 89
imp 3808 89
imp 3793 3809
imp 3810 89
imp 3811 89
imp 3775 3812
imp 3813 89
imp 3814 89
imp 253 3815
imp 3816 89
imp 3817 89
imp 237 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
+ 2072 897
+ 0 3148
= 3833 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3832 3841
imp 3765 3842
imp 3702 3843
imp 3618 3844
all 3845
* 1622 1622
+ 1399 51
= 3847 3848
= 255 2952
imp 3850 89
all 3851
imp 3852 89
v n24
* 17 3854
* 3021 5
+ 3855 3856
s 3857
+ 3858 1
= 3859 302
imp 3860 89
all 3861
imp 3862 89
+ 307 3857
= 267 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3863 3869
imp 3870 89
* 5 3854
+ 17 3872
s 3873
+ 3874 1
= 3875 321
imp 3876 89
all 3877
imp 3878 89
+ 326 3873
= 283 3880
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
imp 3879 3885
imp 3886 89
imp 3887 89
imp 3871 3888
imp 3889 89
imp 292 3890
imp 276 3891
imp 3853 3892
all 3893
all 3894
all 3895
+ 3711 1
s 2634
* 3898 117
s 3899
= 3897 3900
imp 3901 89
all 3902
imp 3903 89
* 1 3900
+ 3905 1399
= 132 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3904 3911
imp 3912 89
* 3898 5
s 3914
= 3647 3915
imp 3916 89
all 3917
imp 3918 89
* 1 3915
+ 3920 1234
= 17 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 3919 3926
imp 3927 89
imp 3928 89
imp 3913 3929
imp 3930 89
imp 3931 89
imp 3896 3932
imp 3933 89
imp 3934 89
imp 253 3935
imp 3936 89
imp 3937 89
imp 237 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3361 3892
all 3953
all 3954
all 3955
= 1903 3369
imp 3957 89
all 3958
imp 3959 89
+ 3374 293
= 132 3961
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
imp 3960 3966
imp 3967 89
= 1459 3385
imp 3969 89
all 3970
imp 3971 89
+ 3390 267
= 17 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3972 3978
imp 3979 89
imp 3980 89
imp 3968 3981
imp 3982 89
imp 3983 89
imp 3956 3984
imp 3985 89
imp 3986 89
imp 253 3987
imp 3988 89
imp 3989 89
imp 237 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
* 221 2952
+ 4005 2634
= 255 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 3892
all 4011
all 4012
all 4013
s 3292
* 4015 117
s 4016
= 939 4017
imp 4018 89
all 4019
imp 4020 89
* 1 4017
+ 4022 260
= 132 4023
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
imp 4021 4028
imp 4029 89
* 4015 5
s 4031
= 956 4032
imp 4033 89
all 4034
imp 4035 89
* 1 4032
+ 4037 283
= 17 4038
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 4036 4043
imp 4044 89
imp 4045 89
imp 4030 4046
imp 4047 89
imp 4048 89
imp 4014 4049
imp 4050 89
imp 4051 89
imp 253 4052
imp 4053 89
imp 4054 89
imp 237 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
+ 117 260
+ 4070 3168
+ 0 3170
= 4071 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4069 4079
imp 4004 4080
imp 3952 4081
imp 3849 4082
all 4083
all 4084
* 1620 1620
+ 1622 51
= 4086 4087
= 255 3021
imp 4089 89
all 4090
imp 4091 89
v n25
* 17 4093
* 3854 5
+ 4094 4095
s 4096
+ 4097 1
= 4098 302
imp 4099 89
all 4100
imp 4101 89
+ 307 4096
= 267 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4102 4108
imp 4109 89
* 5 4093
+ 17 4111
s 4112
+ 4113 1
= 4114 321
imp 4115 89
all 4116
imp 4117 89
+ 326 4112
= 283 4119
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
imp 4118 4124
imp 4125 89
imp 4126 89
imp 4110 4127
imp 4128 89
imp 292 4129
imp 276 4130
imp 4092 4131
all 4132
all 4133
all 4134
+ 3367 1
s 2885
* 4137 117
s 4138
= 4136 4139
imp 4140 89
all 4141
imp 4142 89
* 1 4139
+ 4144 1622
= 132 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 4143 4150
imp 4151 89
* 4137 5
s 4153
= 3897 4154
imp 4155 89
all 4156
imp 4157 89
* 1 4154
+ 4159 1399
= 17 4160
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 4158 4165
imp 4166 89
imp 4167 89
imp 4152 4168
imp 4169 89
imp 4170 89
imp 4135 4171
imp 4172 89
imp 4173 89
imp 253 4174
imp 4175 89
imp 4176 89
imp 237 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 3432 4131
all 4192
all 4193
all 4194
= 1443 3440
imp 4196 89
all 4197
imp 4198 89
+ 3445 295
= 132 4200
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 4199 4205
imp 4206 89
= 1459 3455
imp 4208 89
all 4209
imp 4210 89
+ 3460 267
= 17 4212
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 4211 4217
imp 4218 89
imp 4219 89
imp 4207 4220
imp 4221 89
imp 4222 89
imp 4195 4223
imp 4224 89
imp 4225 89
imp 253 4226
imp 4227 89
imp 4228 89
imp 237 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
* 221 3021
+ 4244 2885
= 255 4245
imp 4246 89
all 4247
imp 4248 89
imp 4249 4131
all 4250
all 4251
all 4252
s 3546
* 4254 117
s 4255
= 939 4256
imp 4257 89
all 4258
imp 4259 89
* 1 4256
+ 4261 260
= 132 4262
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 4260 4267
imp 4268 89
* 4254 5
s 4270
= 956 4271
imp 4272 89
all 4273
imp 4274 89
* 1 4271
+ 4276 283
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
imp 4253 4288
imp 4289 89
imp 4290 89
imp 253 4291
imp 4292 89
imp 4293 89
imp 237 4294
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
+ 2072 1237
* 1236 1
+ 0 4310
= 4309 4311
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4308 4318
imp 4243 4319
imp 4191 4320
imp 4088 4321
all 4322
all 4323
all 4324
* 2114 2114
+ 1620 51
= 4326 4327
= 255 3854
imp 4329 89
all 4330
imp 4331 89
v n26
* 17 4333
* 4093 5
+ 4334 4335
s 4336
+ 4337 1
= 4338 302
imp 4339 89
all 4340
imp 4341 89
+ 307 4336
= 267 4343
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 4342 4348
imp 4349 89
* 5 4333
+ 17 4351
s 4352
+ 4353 1
= 4354 321
imp 4355 89
all 4356
imp 4357 89
+ 326 4352
= 283 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 4358 4364
imp 4365 89
imp 4366 89
imp 4350 4367
imp 4368 89
imp 292 4369
imp 276 4370
imp 4332 4371
all 4372
all 4373
all 4374
+ 3438 1
s 2883
* 4377 117
s 4378
= 4376 4379
imp 4380 89
all 4381
imp 4382 89
* 1 4379
+ 4384 1620
= 132 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4383 4390
imp 4391 89
* 4377 5
s 4393
= 1903 4394
imp 4395 89
all 4396
imp 4397 89
* 1 4394
+ 4399 293
= 17 4400
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
imp 4398 4405
imp 4406 89
imp 4407 89
imp 4392 4408
imp 4409 89
imp 4410 89
imp 4375 4411
imp 4412 89
imp 4413 89
imp 253 4414
imp 4415 89
imp 4416 89
imp 237 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 3622 4371
all 4432
all 4433
all 4434
= 1443 3650
imp 4436 89
all 4437
imp 4438 89
+ 3655 295
= 132 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 4439 4445
imp 4446 89
= 1459 3665
imp 4448 89
all 4449
imp 4450 89
+ 3670 267
= 17 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4451 4457
imp 4458 89
imp 4459 89
imp 4447 4460
imp 4461 89
imp 4462 89
imp 4435 4463
imp 4464 89
imp 4465 89
imp 253 4466
imp 4467 89
imp 4468 89
imp 237 4469
imp 4470 89
imp 4471 89
all 4472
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
* 221 3854
+ 4484 2883
= 255 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 4371
all 4490
all 4491
all 4492
s 3767
* 4494 117
s 4495
= 939 4496
imp 4497 89
all 4498
imp 4499 89
* 1 4496
+ 4501 260
= 132 4502
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
imp 4500 4507
imp 4508 89
* 4494 5
s 4510
= 956 4511
imp 4512 89
all 4513
imp 4514 89
* 1 4511
+ 4516 283
= 17 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 4515 4522
imp 4523 89
imp 4524 89
imp 4509 4525
imp 4526 89
imp 4527 89
imp 4493 4528
imp 4529 89
imp 4530 89
imp 253 4531
imp 4532 89
imp 4533 89
imp 237 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
+ 2072 1401
* 1234 1
+ 0 4550
= 4549 4551
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4548 4558
imp 4483 4559
imp 4431 4560
imp 4328 4561
all 4562
all 4563
all 4564
all 4565
* 2634 2634
+ 2114 51
= 4567 4568
= 255 4093
imp 4570 89
all 4571
imp 4572 89
v n27
* 17 4574
* 4333 5
+ 4575 4576
s 4577
+ 4578 1
= 4579 302
imp 4580 89
all 4581
imp 4582 89
+ 307 4577
= 267 4584
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
imp 4583 4589
imp 4590 89
* 5 4574
+ 17 4592
s 4593
+ 4594 1
= 4595 321
imp 4596 89
all 4597
imp 4598 89
+ 326 4593
= 283 4600
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 4599 4605
imp 4606 89
imp 4607 89
imp 4591 4608
imp 4609 89
imp 292 4610
imp 276 4611
imp 4573 4612
all 4613
all 4614
all 4615
s 2952
* 4617 117
s 4618
= 1886 4619
imp 4620 89
all 4621
imp 4622 89
* 1 4619
+ 4624 889
= 132 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4623 4630
imp 4631 89
* 4617 5
s 4633
= 1903 4634
imp 4635 89
all 4636
imp 4637 89
* 1 4634
+ 4639 293
= 17 4640
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 4638 4645
imp 4646 89
imp 4647 89
imp 4632 4648
imp 4649 89
imp 4650 89
imp 4616 4651
imp 4652 89
imp 4653 89
imp 253 4654
imp 4655 89
imp 4656 89
imp 237 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 3853 4612
all 4672
all 4673
all 4674
= 1443 3900
imp 4676 89
all 4677
imp 4678 89
+ 3905 295
= 132 4680
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
imp 4679 4685
imp 4686 89
= 1459 3915
imp 4688 89
all 4689
imp 4690 89
+ 3920 267
= 17 4692
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
imp 4691 4697
imp 4698 89
imp 4699 89
imp 4687 4700
imp 4701 89
imp 4702 89
imp 4675 4703
imp 4704 89
imp 4705 89
imp 253 4706
imp 4707 89
imp 4708 89
imp 237 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
* 221 4093
+ 4724 2952
= 255 4725
imp 4726 89
all 4727
imp 4728 89
imp 4729 4612
all 4730
all 4731
all 4732
s 4006
* 4734 117
s 4735
= 939 4736
imp 4737 89
all 4738
imp 4739 89
* 1 4736
+ 4741 260
= 132 4742
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
imp 4740 4747
imp 4748 89
* 4734 5
s 4750
= 956 4751
imp 4752 89
all 4753
imp 4754 89
* 1 4751
+ 4756 283
= 17 4757
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 4755 4762
imp 4763 89
imp 4764 89
imp 4749 4765
imp 4766 89
imp 4767 89
imp 4733 4768
imp 4769 89
imp 4770 89
imp 253 4771
imp 4772 89
imp 4773 89
imp 237 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 2083
imp 4723 4789
imp 4671 4790
imp 4569 4791
all 4792
all 4793
all 4794
all 4795
all 4796
* 2885 2885
+ 2634 51
= 4798 4799
= 255 4333
imp 4801 89
all 4802
imp 4803 89
v n28
* 17 4805
* 4574 5
+ 4806 4807
s 4808
+ 4809 1
= 4810 302
imp 4811 89
all 4812
imp 4813 89
+ 307 4808
= 267 4815
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 4814 4820
imp 4821 89
* 5 4805
+ 17 4823
s 4824
+ 4825 1
= 4826 321
imp 4827 89
all 4828
imp 4829 89
+ 326 4824
= 283 4831
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
imp 4830 4836
imp 4837 89
imp 4838 89
imp 4822 4839
imp 4840 89
imp 292 4841
imp 276 4842
imp 4804 4843
all 4844
all 4845
all 4846
s 3021
* 4848 117
s 4849
= 1886 4850
imp 4851 89
all 4852
imp 4853 89
* 1 4850
+ 4855 889
= 132 4856
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 4854 4861
imp 4862 89
* 4848 5
s 4864
= 1903 4865
imp 4866 89
all 4867
imp 4868 89
* 1 4865
+ 4870 293
= 17 4871
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
imp 4869 4876
imp 4877 89
imp 4878 89
imp 4863 4879
imp 4880 89
imp 4881 89
imp 4847 4882
imp 4883 89
imp 4884 89
imp 253 4885
imp 4886 89
imp 4887 89
imp 237 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 1946 4843
all 4903
all 4904
all 4905
imp 4906 1985
imp 4907 89
imp 4908 89
imp 253 4909
imp 4910 89
imp 4911 89
imp 237 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
* 221 4333
+ 4927 1234
= 255 4928
imp 4929 89
all 4930
imp 4931 89
imp 4932 4843
all 4933
all 4934
all 4935
+ 4244 896
s 4937
* 4938 117
s 4939
= 939 4940
imp 4941 89
all 4942
imp 4943 89
* 1 4940
+ 4945 260
= 132 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
imp 4944 4951
imp 4952 89
* 4938 5
s 4954
= 956 4955
imp 4956 89
all 4957
imp 4958 89
* 1 4955
+ 4960 283
= 17 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4959 4966
imp 4967 89
imp 4968 89
imp 4953 4969
imp 4970 89
imp 4971 89
imp 4936 4972
imp 4973 89
imp 4974 89
imp 253 4975
imp 4976 89
imp 4977 89
imp 237 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 2083
imp 4926 4993
imp 4902 4994
imp 4800 4995
all 4996
all 4997
all 4998
all 4999
all 5000
all 5001
* 2883 2883
+ 2885 51
= 5003 5004
v n29
* 17 5006
* 4805 5
+ 5007 5008
s 5009
+ 5010 1
= 5011 302
imp 5012 89
all 5013
imp 5014 89
+ 307 5009
= 267 5016
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
imp 5015 5021
imp 5022 89
* 5 5006
+ 17 5024
s 5025
+ 5026 1
= 5027 321
imp 5028 89
all 5029
imp 5030 89
+ 326 5025
= 283 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5031 5037
imp 5038 89
imp 5039 89
imp 5023 5040
imp 5041 89
imp 292 5042
imp 276 5043
imp 1881 5044
all 5045
all 5046
all 5047
imp 5048 1922
imp 5049 89
imp 5050 89
imp 253 5051
imp 5052 89
imp 5053 89
imp 237 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 1946 5044
all 5069
all 5070
all 5071
imp 5072 1985
imp 5073 89
imp 5074 89
imp 253 5075
imp 5076 89
imp 5077 89
imp 237 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 2011 5044
all 5093
all 5094
all 5095
imp 5096 2051
imp 5097 89
imp 5098 89
imp 253 5099
imp 5100 89
imp 5101 89
imp 237 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 2083
imp 5092 5117
imp 5068 5118
imp 5005 5119
all 5120
all 5121
all 5122
all 5123
all 5124
all 5125
all 5126
* 2952 2952
= 5128 1876
v n30
* 17 5130
+ 5131 1623
s 5132
+ 5133 1
= 5134 302
imp 5135 89
all 5136
imp 5137 89
+ 307 5132
= 267 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 5138 5144
imp 5145 89
* 5 5130
+ 17 5147
s 5148
+ 5149 1
= 5150 321
imp 5151 89
all 5152
imp 5153 89
+ 326 5148
= 283 5155
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 5154 5160
imp 5161 89
imp 5162 89
imp 5146 5163
imp 5164 89
imp 292 5165
imp 276 5166
imp 1881 5167
all 5168
all 5169
all 5170
imp 5171 1922
imp 5172 89
imp 5173 89
imp 253 5174
imp 5175 89
imp 5176 89
imp 237 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 1946 5167
all 5192
all 5193
all 5194
imp 5195 1985
imp 5196 89
imp 5197 89
imp 253 5198
imp 5199 89
imp 5200 89
imp 237 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 2011 5167
all 5216
all 5217
all 5218
imp 5219 2051
imp 5220 89
imp 5221 89
imp 253 5222
imp 5223 89
imp 5224 89
imp 237 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 2083
imp 5215 5240
imp 5191 5241
imp 5129 5242
all 5243
all 5244
all 5245
all 5246
all 5247
all 5248
all 5249
all 5250
spec 2096 1236 2866
spec 5251 894 5252
spec 5127 896 5253
spec 5002 295 5254
spec 4797 267 5255
spec 4566 260 5256
spec 4325 5 5257
spec 4085 1 5258
spec 3846 117 5259
spec 3615 17 5260
mp 3425 5261 2866
mp 3422 5262 2866
mp 2946 5263 2866
= 255 295
imp 5265 89
all 5266
imp 5267 89
imp 5268 2990
all 5269
all 5270
all 5271
* 709 117
s 5273
= 1903 5274
imp 5275 89
all 5276
imp 5277 89
* 1 5274
+ 5279 293
= 132 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5278 5285
imp 5286 89
* 709 5
s 5288
= 1443 5289
imp 5290 89
all 5291
imp 5292 89
* 1 5289
+ 5294 295
= 17 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
imp 5293 5300
imp 5301 89
imp 5302 89
imp 5287 5303
imp 5304 89
imp 5305 89
imp 5272 5306
imp 5307 89
imp 5308 89
imp 253 5309
imp 5310 89
imp 5311 89
imp 237 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
* 221 896
+ 5327 295
+ 293 889
+ 5328 889
= 5329 5330
+ 889 1
+ 1789 293
+ 5333 1
= 5332 5334
= 889 5333
imp 5335 5336
+ 896 1
= 5338 8
= 896 5
imp 5339 5340
all 5341
spec 40 293 2866
spec 5342 5328 5343
spec 5337 889 5344
+ 889 896
= 5346 1
* 2531 896
= 2542 1
+ 5327 5327
+ 1789 1789
= 5351 1
+ 295 889
+ 5327 5353
+ 293 896
+ 1789 5355
= 5356 1
+ 896 896
+ 889 5358
+ 295 5359
+ 5333 896
= 1 5361
= 5361 1
+ 295 5358
+ 5364 889
+ 894 894
+ 293 5366
+ 5367 896
= 5368 1
+ 5358 889
+ 295 5370
+ 5366 896
+ 293 5372
+ 293 1
= 5373 5374
= 5372 1
+ 896 5346
+ 894 5338
+ 894 1
+ 896 5379
= 5378 5380
+ 1236 8
+ 1236 1
+ 5 5383
= 5382 5384
all 5385
spec 34 896 2866
spec 5386 889 5387
spec 5381 896 5388
+ 896 889
+ 896 5390
+ 894 896
+ 894 5392
= 5393 5379
+ 1 894
= 5379 5395
spec 15 896 2866
spec 5396 889 5397
refl 5391
law 5399
subst 5394 5390 5346 5398 5400
+ 5366 1
+ 894 5379
= 5402 5403
+ 1236 5
+ 5405 1
= 5406 5382
all 5407
spec 23 896 2866
spec 5408 896 5409
spec 5404 889 5410
subst 5376 5391 5377 5401 5411
subst 5376 5377 5359 5389 5412
refl 5371
law 5414
subst 5375 5370 5359 5413 5415
+ 5367 1
+ 293 5402
= 5417 5418
+ 889 5
+ 5420 1
+ 889 8
= 5421 5422
all 5423
spec 23 295 2866
spec 5424 5358 5425
spec 5419 889 5426
subst 5369 5371 5360 5416 5427
+ 1 896
= 5361 5429
= 5333 1
+ 5358 295
+ 5366 293
= 5433 1
+ 295 896
+ 896 5435
+ 894 5374
+ 293 5379
= 5437 5438
spec 5386 295 5387
spec 5439 896 5440
+ 896 295
+ 896 5442
+ 894 1693
= 5444 5379
spec 5396 295 5397
refl 5443
law 5447
subst 5445 5442 5435 5446 5448
spec 5404 295 5410
subst 5434 5443 5436 5449 5450
subst 5434 5436 5364 5441 5451
+ 1 293
= 5333 5453
= 1789 1
+ 51 51
* 5456 896
* 5456 894
= 5458 1
* 51 896
+ 5460 5460
* 51 894
+ 5462 5462
= 5463 1
+ 896 5460
+ 894 5462
= 5466 5379
spec 56 896 2866
refl 5465
law 5469
subst 5467 5460 896 5468 5470
+ 1 5462
= 5463 5472
refl 5461
law 5474
subst 5473 5460 896 5468 5475
subst 5464 5465 5358 5471 5476
* 5456 1
+ 55 55
= 5478 5479
+ 51 5
* 5481 1
+ 55 59
= 5482 5483
all 5484
spec 80 51 2866
spec 5485 51 5486
spec 5480 896 5487
subst 5459 5461 5358 5477 5488
* 1 894
= 1789 5490
= 1 5456
= 5456 1
+ 51 0
s 5494
= 5495 198
add0 51
law 5497
refl 5495
law 5499
subst 5496 5494 51 5498 5500
addS 51 0
law 5502
subst 5493 5495 221 5501 5503
refl 5456
law 5505
subst 5492 5456 221 5504 5506
refl 5327
law 5508
subst 5491 221 5456 5507 5509
subst 5455 5457 5358 5489 5510
refl 5328
law 5512
subst 5454 5327 5358 5511 5513
subst 5431 5432 5364 5452 5514
refl 5330
law 5516
subst 5430 5328 5364 5515 5517
subst 5363 5365 5360 5428 5518
subst 5362 5330 5360 5519 5517
+ 5358 5353
+ 5366 5355
= 5522 1
+ 295 5346
+ 896 5524
+ 896 894
+ 293 5526
+ 894 5527
= 5528 1
+ 295 5377
+ 894 5526
+ 293 5531
= 5532 5374
refl 5530
law 5534
subst 5533 5377 5359 5389 5535
spec 5439 5346 5440
subst 5529 5530 5360 5536 5537
+ 896 5353
+ 896 5539
+ 894 5355
+ 894 5541
= 5542 5379
= 5541 1
+ 295 5390
+ 293 5392
= 5546 5374
refl 5545
law 5548
subst 5547 5390 5346 5398 5549
spec 5439 889 5440
subst 5544 5545 5524 5550 5551
refl 5540
law 5553
subst 5543 5539 5524 5552 5554
spec 5404 5353 5410
subst 5523 5540 5525 5555 5556
subst 5523 5525 5360 5538 5557
+ 1 5355
= 5356 5559
refl 5354
law 5561
subst 5560 5327 5358 5511 5562
subst 5357 5521 5360 5558 5563
subst 5357 5360 5330 5520 5564
+ 1 1
= 5566 5559
= 1 1789
= 1 5355
refl 5353
law 5570
subst 5569 5353 5327 2866 5571
subst 5568 5327 5353 5572 5509
+ 5353 5353
refl 5574
law 5575
subst 5567 5353 5327 5573 5576
subst 5352 5354 5330 5565 5577
+ 896 5358
+ 896 5579
= 1 5351
+ 5358 5358
spec 5404 5358 5410
+ 5358 5327
+ 5366 1789
= 5585 5402
refl 5584
law 5587
subst 5586 5327 5358 5511 5588
+ 1 1789
= 5351 5590
refl 5350
law 5592
subst 5591 5327 5358 5511 5593
subst 5352 5584 5582 5589 5594
subst 5352 5582 5580 5583 5595
subst 5581 5350 5580 5596 5593
+ 51 5456
+ 51 5598
* 5599 896
* 5599 894
= 5601 1
* 5598 896
+ 5460 5603
* 5598 894
+ 5462 5605
= 5606 1
+ 896 5603
+ 894 5605
= 5609 5379
= 5605 1
+ 5460 5457
+ 5462 5458
= 5613 1
+ 896 5457
+ 894 5458
= 5616 5379
refl 5615
law 5618
subst 5617 5457 5358 5489 5619
+ 1 5458
= 5613 5621
refl 5612
law 5623
subst 5622 5460 896 5468 5624
subst 5614 5615 5579 5620 5625
* 5598 1
+ 55 5478
= 5627 5628
spec 5485 5456 5486
spec 5629 896 5630
subst 5611 5612 5579 5626 5631
refl 5608
law 5633
subst 5610 5603 5579 5632 5634
+ 1 5605
= 5606 5636
refl 5604
law 5638
subst 5637 5460 896 5468 5639
subst 5607 5608 5580 5635 5640
* 5599 1
+ 55 5627
= 5642 5643
spec 5485 5598 5486
spec 5644 896 5645
subst 5602 5604 5580 5641 5646
= 2542 5490
= 2531 1
+ 5598 51
= 5650 1
+ 5456 51
+ 51 5652
= 5653 238
+ 5456 1
+ 51 238
= 5655 5656
+ 5481 1
+ 51 8
= 5658 5659
all 5660
spec 23 51 2866
spec 5661 51 5662
spec 5657 51 5663
refl 5653
law 5665
subst 5654 5652 5598 5664 5666
+ 5598 1
+ 51 5655
= 5668 5669
spec 5661 5456 5662
spec 5670 51 5671
subst 5651 5653 5599 5667 5672
s 5598
= 1 5650
+ 5598 0
s 5676
= 5677 198
add0 5598
law 5679
refl 5677
law 5681
subst 5678 5676 5598 5680 5682
addS 5598 0
law 5684
subst 5651 5677 5674 5683 5685
refl 5650
law 5687
subst 5675 5650 5674 5686 5688
= 2531 198
= 2530 1
s 5456
= 1 5652
= 5652 1
+ 5456 0
s 5695
= 5696 198
add0 5456
law 5698
refl 5696
law 5700
subst 5697 5695 5456 5699 5701
addS 5456 0
law 5703
subst 5694 5696 5692 5702 5704
refl 5652
law 5706
subst 5693 5652 5692 5705 5707
= 2530 198
refl 2530
law 5710
subst 5709 221 5456 5507 5711
subst 5691 5692 5652 5708 5712
subst 5691 5652 5598 5664 5713
refl 2531
law 5715
subst 5690 2530 5598 5714 5716
subst 5649 5674 5650 5689 5717
subst 5649 5650 5599 5673 5718
refl 5348
law 5720
subst 5648 2531 5599 5719 5721
subst 5349 5600 5580 5647 5722
subst 5349 5580 5350 5597 5723
subst 5349 5350 5330 5578 5724
subst 5347 5348 5330 5725 2866
mp 5331 5345 5726
subst 5326 293 5328 5727 2866
mp 3357 5264 5728
mp 3210 3290 5729
+ 3115 3103
= 5731 3203
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
+ 295 132
+ 5739 1085
= 5740 3222
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
+ 17 1085
+ 5739 3127
= 5748 5749
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5747 5756
+ 17 897
= 5758 3158
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 3256 5765
all 5766
spec 2528 267 2866
spec 5767 623 5768
spec 5757 0 5769
refl 0
law 5771
= 5748 3213
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
+ 5 283
= 1 3124
+ 260 1
+ 1 260
= 5782 5783
spec 15 283 2866
spec 5784 5 5785
refl 623
law 5787
subst 5781 623 5780 5786 5788
imp 3706 2922
all 5790
all 5791
all 5792
= 1886 3713
imp 5794 89
all 5795
imp 5796 89
+ 3718 889
= 132 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
imp 5797 5803
imp 5804 89
= 1903 3728
imp 5806 89
all 5807
imp 5808 89
+ 3733 293
= 17 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5809 5815
imp 5816 89
imp 5817 89
imp 5805 5818
imp 5819 89
imp 5820 89
imp 5793 5821
imp 5822 89
imp 5823 89
imp 253 5824
imp 5825 89
imp 5826 89
imp 237 5827
imp 5828 89
imp 5829 89
all 5830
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
= 5353 5327
= 5355 1789
imp 3361 2990
all 5844
all 5845
all 5846
= 3383 3369
imp 5848 89
all 5849
imp 5850 89
+ 3374 896
= 132 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 5851 5857
imp 5858 89
= 1886 3385
imp 5860 89
all 5861
imp 5862 89
+ 3390 889
= 17 5864
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
imp 5863 5869
imp 5870 89
imp 5871 89
imp 5859 5872
imp 5873 89
imp 5874 89
imp 5847 5875
imp 5876 89
imp 5877 89
imp 253 5878
imp 5879 89
imp 5880 89
imp 237 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
= 956 2694
imp 5896 89
all 5897
imp 5898 89
+ 2699 283
= 17 5900
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
imp 5899 5905
imp 5906 89
imp 5907 89
imp 3508 5908
imp 5909 89
imp 5910 89
imp 3496 5911
imp 5912 89
imp 5913 89
imp 253 5914
imp 5915 89
imp 5916 89
imp 237 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
+ 132 295
+ 5932 1085
= 5933 3213
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5931 5940
imp 5895 5941
imp 3492 5942
imp 5843 5943
imp 3428 5944
+ 889 894
* 221 1236
= 5946 5947
imp 3432 3642
all 5949
all 5950
all 5951
= 3366 3440
imp 5953 89
all 5954
imp 5955 89
+ 3445 894
= 132 5957
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
imp 5956 5962
imp 5963 89
= 3383 3455
imp 5965 89
all 5966
imp 5967 89
+ 3460 896
= 17 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 5968 5974
imp 5975 89
imp 5976 89
imp 5964 5977
imp 5978 89
imp 5979 89
imp 5952 5980
imp 5981 89
imp 5982 89
imp 253 5983
imp 5984 89
imp 5985 89
imp 237 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
= 939 3713
imp 6001 89
all 6002
imp 6003 89
+ 3718 260
= 132 6005
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
imp 6004 6010
imp 6011 89
= 956 3728
imp 6013 89
all 6014
imp 6015 89
+ 3733 283
= 17 6017
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
imp 6016 6022
imp 6023 89
imp 6024 89
imp 6012 6025
imp 6026 89
imp 6027 89
imp 3710 6028
imp 6029 89
imp 6030 89
imp 253 6031
imp 6032 89
imp 6033 89
imp 237 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
+ 117 293
+ 6049 897
= 6050 3834
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6048 6057
imp 6000 6058
imp 3702 6059
imp 5948 6060
imp 3618 6061
all 6062
+ 896 1236
* 221 1234
= 6064 6065
imp 3622 3892
all 6067
all 6068
all 6069
= 3437 3650
imp 6071 89
all 6072
imp 6073 89
+ 3655 1236
= 132 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 6074 6080
imp 6081 89
imp 6082 4460
imp 6083 89
imp 6084 89
imp 6070 6085
imp 6086 89
imp 6087 89
imp 253 6088
imp 6089 89
imp 6090 89
imp 237 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
= 939 3369
imp 6106 89
all 6107
imp 6108 89
+ 3374 260
= 132 6110
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
imp 6109 6115
imp 6116 89
= 956 3385
imp 6118 89
all 6119
imp 6120 89
+ 3390 283
= 17 6122
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
imp 6121 6127
imp 6128 89
imp 6129 89
imp 6117 6130
imp 6131 89
imp 6132 89
imp 3956 6133
imp 6134 89
imp 6135 89
imp 253 6136
imp 6137 89
imp 6138 89
imp 237 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
+ 117 889
+ 6154 3168
= 6155 4072
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6153 6162
imp 6105 6163
imp 3952 6164
imp 6066 6165
imp 3849 6166
all 6167
all 6168
+ 894 1234
= 6170 2006
imp 3853 4131
all 6172
all 6173
all 6174
imp 6175 4703
imp 6176 89
imp 6177 89
imp 253 6178
imp 6179 89
imp 6180 89
imp 237 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
= 939 3440
imp 6196 89
all 6197
imp 6198 89
+ 3445 260
= 132 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 6199 6205
imp 6206 89
= 956 3455
imp 6208 89
all 6209
imp 6210 89
+ 3460 283
= 17 6212
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
imp 6211 6217
imp 6218 89
imp 6219 89
imp 6207 6220
imp 6221 89
imp 6222 89
imp 4195 6223
imp 6224 89
imp 6225 89
imp 253 6226
imp 6227 89
imp 6228 89
imp 237 6229
imp 6230 89
imp 6231 89
all 6232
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
imp 6243 4318
imp 6195 6244
imp 4191 6245
imp 6171 6246
imp 4088 6247
all 6248
all 6249
all 6250
+ 1236 1399
= 6252 3301
imp 4092 4371
all 6254
all 6255
all 6256
= 1443 4139
imp 6258 89
all 6259
imp 6260 89
+ 4144 295
= 132 6262
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 6261 6267
imp 6268 89
= 1459 4154
imp 6270 89
all 6271
imp 6272 89
+ 4159 267
= 17 6274
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
imp 6273 6279
imp 6280 89
imp 6281 89
imp 6269 6282
imp 6283 89
imp 6284 89
imp 6257 6285
imp 6286 89
imp 6287 89
imp 253 6288
imp 6289 89
imp 6290 89
imp 237 6291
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
imp 6302 89
all 6303
imp 6304 89
= 939 3650
imp 6306 89
all 6307
imp 6308 89
+ 3655 260
= 132 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 6309 6315
imp 6316 89
= 956 3665
imp 6318 89
all 6319
imp 6320 89
+ 3670 283
= 17 6322
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 6321 6327
imp 6328 89
imp 6329 89
imp 6317 6330
imp 6331 89
imp 6332 89
imp 4435 6333
imp 6334 89
imp 6335 89
imp 253 6336
imp 6337 89
imp 6338 89
imp 237 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6353 4558
imp 6305 6354
imp 4431 6355
imp 6253 6356
imp 4328 6357
all 6358
all 6359
all 6360
all 6361
+ 1234 1622
= 6363 3555
imp 4332 4612
all 6365
all 6366
all 6367
= 1443 4379
imp 6369 89
all 6370
imp 6371 89
+ 4384 295
= 132 6373
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 6372 6378
imp 6379 89
= 1459 4394
imp 6381 89
all 6382
imp 6383 89
+ 4399 267
= 17 6385
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 6384 6390
imp 6391 89
imp 6392 89
imp 6380 6393
imp 6394 89
imp 6395 89
imp 6368 6396
imp 6397 89
imp 6398 89
imp 253 6399
imp 6400 89
imp 6401 89
imp 237 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
= 939 3900
imp 6417 89
all 6418
imp 6419 89
+ 3905 260
= 132 6421
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
imp 6420 6426
imp 6427 89
= 956 3915
imp 6429 89
all 6430
imp 6431 89
+ 3920 283
= 17 6433
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 6432 6438
imp 6439 89
imp 6440 89
imp 6428 6441
imp 6442 89
imp 6443 89
imp 4675 6444
imp 6445 89
imp 6446 89
imp 253 6447
imp 6448 89
imp 6449 89
imp 237 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 2083
imp 6416 6465
imp 4671 6466
imp 6364 6467
imp 4569 6468
all 6469
all 6470
all 6471
all 6472
all 6473
+ 260 1620
= 6475 3776
imp 4573 4843
all 6477
all 6478
all 6479
= 1443 4619
imp 6481 89
all 6482
imp 6483 89
+ 4624 295
= 132 6485
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 6484 6490
imp 6491 89
= 1459 4634
imp 6493 89
all 6494
imp 6495 89
+ 4639 267
= 17 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6496 6502
imp 6503 89
imp 6504 89
imp 6492 6505
imp 6506 89
imp 6507 89
imp 6480 6508
imp 6509 89
imp 6510 89
imp 253 6511
imp 6512 89
imp 6513 89
imp 237 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 4906 2423
imp 6529 89
imp 6530 89
imp 253 6531
imp 6532 89
imp 6533 89
imp 237 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 2083
imp 6528 6549
imp 4902 6550
imp 6476 6551
imp 4800 6552
all 6553
all 6554
all 6555
all 6556
all 6557
all 6558
= 2112 3291
= 255 4574
imp 6561 89
all 6562
imp 6563 89
imp 6564 5044
all 6565
all 6566
all 6567
s 3854
* 6569 117
s 6570
= 1886 6571
imp 6572 89
all 6573
imp 6574 89
* 1 6571
+ 6576 889
= 132 6577
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
imp 6575 6582
imp 6583 89
* 6569 5
s 6585
= 1903 6586
imp 6587 89
all 6588
imp 6589 89
* 1 6586
+ 6591 293
= 17 6592
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
imp 6590 6597
imp 6598 89
imp 6599 89
imp 6584 6600
imp 6601 89
imp 6602 89
imp 6568 6603
imp 6604 89
imp 6605 89
imp 253 6606
imp 6607 89
imp 6608 89
imp 237 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 5048 2236
imp 6624 89
imp 6625 89
imp 253 6626
imp 6627 89
imp 6628 89
imp 237 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 5072 2423
imp 6644 89
imp 6645 89
imp 253 6646
imp 6647 89
imp 6648 89
imp 237 6649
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
imp 6663 2083
imp 6643 6664
imp 6623 6665
imp 6560 6666
imp 5005 6667
all 6668
all 6669
all 6670
all 6671
all 6672
all 6673
all 6674
+ 2883 51
= 5128 6676
* 5006 5
+ 5131 6678
s 6679
+ 6680 1
= 6681 302
imp 6682 89
all 6683
imp 6684 89
+ 307 6679
= 267 6686
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
imp 6685 6691
imp 6692 89
imp 6693 5163
imp 6694 89
imp 292 6695
imp 276 6696
imp 2260 6697
all 6698
all 6699
all 6700
imp 6701 2375
imp 6702 89
imp 6703 89
imp 253 6704
imp 6705 89
imp 6706 89
imp 237 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 1881 6697
all 6722
all 6723
all 6724
imp 6725 2236
imp 6726 89
imp 6727 89
imp 253 6728
imp 6729 89
imp 6730 89
imp 237 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 1946 6697
all 6746
all 6747
all 6748
imp 6749 2423
imp 6750 89
imp 6751 89
imp 253 6752
imp 6753 89
imp 6754 89
imp 237 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 2083
imp 6745 6770
imp 6721 6771
imp 2347 6772
imp 6677 6773
all 6774
all 6775
all 6776
all 6777
all 6778
all 6779
all 6780
all 6781
* 3021 3021
= 6783 2110
v n31
* 17 6785
+ 6786 2116
s 6787
+ 6788 1
= 6789 302
imp 6790 89
all 6791
imp 6792 89
+ 307 6787
= 267 6794
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
imp 6793 6799
imp 6800 89
* 5 6785
+ 17 6802
s 6803
+ 6804 1
= 6805 321
imp 6806 89
all 6807
imp 6808 89
+ 326 6803
= 283 6810
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 6809 6815
imp 6816 89
imp 6817 89
imp 6801 6818
imp 6819 89
imp 292 6820
imp 276 6821
imp 2260 6822
all 6823
all 6824
all 6825
imp 6826 2375
imp 6827 89
imp 6828 89
imp 253 6829
imp 6830 89
imp 6831 89
imp 237 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 1881 6822
all 6847
all 6848
all 6849
imp 6850 2236
imp 6851 89
imp 6852 89
imp 253 6853
imp 6854 89
imp 6855 89
imp 237 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 1946 6822
all 6871
all 6872
all 6873
imp 6874 2423
imp 6875 89
imp 6876 89
imp 253 6877
imp 6878 89
imp 6879 89
imp 237 6880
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
imp 6891 89
all 6892
imp 6893 89
imp 6894 2083
imp 6870 6895
imp 6846 6896
imp 2347 6897
imp 6784 6898
all 6899
all 6900
all 6901
all 6902
all 6903
all 6904
all 6905
all 6906
all 6907
spec 2458 1236 2866
spec 6908 894 6909
spec 6782 896 6910
spec 6675 889 6911
spec 6559 295 6912
spec 6474 267 6913
spec 6362 260 6914
spec 6251 283 6915
spec 6169 132 6916
spec 6063 5 6917
spec 5945 1 6918
mp 3425 6919 2866
mp 5842 6920 2866
mp 3422 6921 2866
mp 5841 6922 2866
mp 2946 6923 2866
subst 5779 5780 623 5789 6924
subst 5747 0 0 5772 6925
mp 5738 5770 6926
mp 3202 5730 6927
mp 3123 3194 6928
mp 3112 2866 6929
intro 6930
gen 6931
mp 2948 2866 6932
intro 6933
dne 6934
mp 3102 2866 6935
intro 6936
gen 6937
mp 2951 3092 6938
intro 6939
dne 6940
intro 6941
intro 6942
intro 6943
intro 6944
intro 6945
intro 6946
gen 6947
gen 6948
gen 6949
gen 6950
gen 6951
gen 6952
gen 6953
gen 6954
gen 6955
gen 6956
gen 6957
gen 6958
mp 2853 2882 6959
intro 6960
+ 3555 1622
= 255 6962
imp 6963 89
all 6964
imp 6965 89
imp 6966 2672
all 6967
all 6968
all 6969
+ 6065 1236
s 6971
* 6972 117
s 6973
= 939 6974
imp 6975 89
all 6976
imp 6977 89
* 1 6974
+ 6979 260
= 132 6980
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 6978 6985
imp 6986 89
* 6972 5
s 6988
= 956 6989
imp 6990 89
all 6991
imp 6992 89
* 1 6989
+ 6994 283
= 17 6995
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
imp 6993 7000
imp 7001 89
imp 7002 89
imp 6987 7003
imp 7004 89
imp 7005 89
imp 6970 7006
imp 7007 89
imp 7008 89
imp 253 7009
imp 7010 89
imp 7011 89
imp 237 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
all 7030
* 17 2885
* 2634 5
+ 7032 7033
s 7034
+ 7035 1
= 7036 302
imp 7037 89
all 7038
imp 7039 89
+ 307 7034
= 267 7041
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
imp 7040 7046
imp 7047 89
* 5 2885
+ 17 7049
s 7050
+ 7051 1
= 7052 321
imp 7053 89
all 7054
imp 7055 89
+ 326 7050
= 283 7057
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
imp 7056 7062
imp 7063 89
imp 7064 89
imp 7048 7065
imp 7066 89
imp 292 7067
imp 276 7068
imp 893 7069
all 7070
all 7071
all 7072
imp 7073 975
imp 7074 89
imp 7075 89
imp 253 7076
imp 7077 89
imp 7078 89
imp 237 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
* 221 267
+ 7100 260
+ 2884 897
s 7102
+ 7103 1
= 7104 302
imp 7105 89
all 7106
imp 7107 89
+ 307 7102
= 267 7109
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 7108 7114
imp 7115 89
imp 7116 2918
imp 7117 89
imp 292 7118
imp 276 7119
imp 893 7120
all 7121
all 7122
all 7123
imp 7124 975
imp 7125 89
imp 7126 89
imp 253 7127
imp 7128 89
imp 7129 89
imp 237 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
all 7150
spec 1082 293 2866
spec 7151 295 7152
spec 7099 7101 7153
+ 3555 6962
= 255 7155
imp 7156 89
all 7157
imp 7158 89
imp 7159 2672
all 7160
all 7161
all 7162
+ 6065 6971
s 7164
* 7165 117
s 7166
= 1443 7167
imp 7168 89
all 7169
imp 7170 89
* 1 7167
+ 7172 295
= 132 7173
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
imp 7171 7178
imp 7179 89
* 7165 5
s 7181
= 1459 7182
imp 7183 89
all 7184
imp 7185 89
* 1 7182
+ 7187 267
= 17 7188
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
imp 7186 7193
imp 7194 89
imp 7195 89
imp 7180 7196
imp 7197 89
imp 7198 89
imp 7163 7199
imp 7200 89
imp 7201 89
imp 253 7202
imp 7203 89
imp 7204 89
imp 237 7205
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
imp 7216 89
all 7217
imp 7218 89
= 3366 2679
imp 7220 89
all 7221
imp 7222 89
+ 2684 894
= 132 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 7223 7229
imp 7230 89
= 3383 2694
imp 7232 89
all 7233
imp 7234 89
+ 2699 896
= 17 7236
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 7235 7241
imp 7242 89
imp 7243 89
imp 7231 7244
imp 7245 89
imp 7246 89
imp 2676 7247
imp 7248 89
imp 7249 89
imp 253 7250
imp 7251 89
imp 7252 89
imp 237 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
* 894 894
+ 896 51
= 7268 7269
imp 3706 7069
all 7271
all 7272
all 7273
= 3437 3713
imp 7275 89
all 7276
imp 7277 89
+ 3718 1236
= 132 7279
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 7278 7284
imp 7285 89
= 3366 3728
imp 7287 89
all 7288
imp 7289 89
+ 3733 894
= 17 7291
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
imp 7290 7296
imp 7297 89
imp 7298 89
imp 7286 7299
imp 7300 89
imp 7301 89
imp 7274 7302
imp 7303 89
imp 7304 89
imp 253 7305
imp 7306 89
imp 7307 89
imp 237 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
+ 3776 1620
= 255 7323
imp 7324 89
all 7325
imp 7326 89
imp 7327 7069
all 7328
all 7329
all 7330
s 2007
* 7332 117
s 7333
= 1459 7334
imp 7335 89
all 7336
imp 7337 89
* 1 7334
+ 7339 267
= 132 7340
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
imp 7338 7345
imp 7346 89
* 7332 5
s 7348
= 939 7349
imp 7350 89
all 7351
imp 7352 89
* 1 7349
+ 7354 260
= 17 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7353 7360
imp 7361 89
imp 7362 89
imp 7347 7363
imp 7364 89
imp 7365 89
imp 7331 7366
imp 7367 89
imp 7368 89
imp 253 7369
imp 7370 89
imp 7371 89
imp 237 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
+ 3776 7323
= 255 7387
imp 7388 89
all 7389
imp 7390 89
imp 7391 7069
all 7392
all 7393
all 7394
+ 2006 2007
s 7396
* 7397 117
s 7398
= 1903 7399
imp 7400 89
all 7401
imp 7402 89
* 1 7399
+ 7404 293
= 132 7405
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 7403 7410
imp 7411 89
* 7397 5
s 7413
= 956 7414
imp 7415 89
all 7416
imp 7417 89
* 1 7414
+ 7419 283
= 17 7420
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
imp 7418 7425
imp 7426 89
imp 7427 89
imp 7412 7428
imp 7429 89
imp 7430 89
imp 7395 7431
imp 7432 89
imp 7433 89
imp 253 7434
imp 7435 89
imp 7436 89
imp 237 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 3220
imp 7386 7452
imp 7322 7453
imp 7270 7454
= 3647 3369
imp 7456 89
all 7457
imp 7458 89
+ 3374 1234
= 132 7460
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 7459 7465
imp 7466 89
= 3437 3385
imp 7468 89
all 7469
imp 7470 89
+ 3390 1236
= 17 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 7471 7477
imp 7478 89
imp 7479 89
imp 7467 7480
imp 7481 89
imp 7482 89
imp 3365 7483
imp 7484 89
imp 7485 89
imp 253 7486
imp 7487 89
imp 7488 89
imp 237 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
+ 3291 2114
= 255 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 2922
all 7509
all 7510
all 7511
+ 3301 1399
s 7513
* 7514 117
s 7515
= 1443 7516
imp 7517 89
all 7518
imp 7519 89
* 1 7516
+ 7521 295
= 132 7522
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 7520 7527
imp 7528 89
* 7514 5
s 7530
= 1459 7531
imp 7532 89
all 7533
imp 7534 89
* 1 7531
+ 7536 267
= 17 7537
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 7535 7542
imp 7543 89
imp 7544 89
imp 7529 7545
imp 7546 89
imp 7547 89
imp 7512 7548
imp 7549 89
imp 7550 89
imp 253 7551
imp 7552 89
imp 7553 89
imp 237 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
+ 3291 7504
= 255 7569
imp 7570 89
all 7571
imp 7572 89
imp 7573 2922
all 7574
all 7575
all 7576
+ 3301 7513
s 7578
* 7579 117
s 7580
= 939 7581
imp 7582 89
all 7583
imp 7584 89
* 1 7581
+ 7586 260
= 132 7587
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
imp 7585 7592
imp 7593 89
* 7579 5
s 7595
= 956 7596
imp 7597 89
all 7598
imp 7599 89
* 1 7596
+ 7601 283
= 17 7602
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 7600 7607
imp 7608 89
imp 7609 89
imp 7594 7610
imp 7611 89
imp 7612 89
imp 7577 7613
imp 7614 89
imp 7615 89
imp 253 7616
imp 7617 89
imp 7618 89
imp 237 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7633 3841
imp 7568 7634
imp 7503 7635
imp 3425 7636
all 7637
= 3897 3440
imp 7639 89
all 7640
imp 7641 89
+ 3445 1399
= 132 7643
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 7642 7648
imp 7649 89
= 3647 3455
imp 7651 89
all 7652
imp 7653 89
+ 3460 1234
= 17 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7654 7660
imp 7661 89
imp 7662 89
imp 7650 7663
imp 7664 89
imp 7665 89
imp 3436 7666
imp 7667 89
imp 7668 89
imp 253 7669
imp 7670 89
imp 7671 89
imp 237 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
+ 3545 2634
= 255 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 2990
all 7692
all 7693
all 7694
s 6962
* 7696 117
s 7697
= 1903 7698
imp 7699 89
all 7700
imp 7701 89
* 1 7698
+ 7703 293
= 132 7704
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
imp 7702 7709
imp 7710 89
* 7696 5
s 7712
= 1459 7713
imp 7714 89
all 7715
imp 7716 89
* 1 7713
+ 7718 267
= 17 7719
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
imp 7717 7724
imp 7725 89
imp 7726 89
imp 7711 7727
imp 7728 89
imp 7729 89
imp 7695 7730
imp 7731 89
imp 7732 89
imp 253 7733
imp 7734 89
imp 7735 89
imp 237 7736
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
+ 3545 7687
= 255 7751
imp 7752 89
all 7753
imp 7754 89
imp 7755 2990
all 7756
all 7757
all 7758
s 7155
* 7760 117
s 7761
= 939 7762
imp 7763 89
all 7764
imp 7765 89
* 1 7762
+ 7767 260
= 132 7768
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 7766 7773
imp 7774 89
* 7760 5
s 7776
= 956 7777
imp 7778 89
all 7779
imp 7780 89
* 1 7777
+ 7782 283
= 17 7783
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
imp 7781 7788
imp 7789 89
imp 7790 89
imp 7775 7791
imp 7792 89
imp 7793 89
imp 7759 7794
imp 7795 89
imp 7796 89
imp 253 7797
imp 7798 89
imp 7799 89
imp 237 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 7814 4079
imp 7750 7815
imp 7686 7816
imp 3428 7817
all 7818
all 7819
= 4136 3650
imp 7821 89
all 7822
imp 7823 89
+ 3655 1622
= 132 7825
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 7824 7830
imp 7831 89
= 3897 3665
imp 7833 89
all 7834
imp 7835 89
+ 3670 1399
= 17 7837
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 7836 7842
imp 7843 89
imp 7844 89
imp 7832 7845
imp 7846 89
imp 7847 89
imp 3646 7848
imp 7849 89
imp 7850 89
imp 253 7851
imp 7852 89
imp 7853 89
imp 237 7854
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
+ 3766 2885
= 255 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 3642
all 7874
all 7875
all 7876
s 7323
* 7878 117
s 7879
= 1443 7880
imp 7881 89
all 7882
imp 7883 89
* 1 7880
+ 7885 295
= 132 7886
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
imp 7884 7891
imp 7892 89
* 7878 5
s 7894
= 1459 7895
imp 7896 89
all 7897
imp 7898 89
* 1 7895
+ 7900 267
= 17 7901
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
imp 7899 7906
imp 7907 89
imp 7908 89
imp 7893 7909
imp 7910 89
imp 7911 89
imp 7877 7912
imp 7913 89
imp 7914 89
imp 253 7915
imp 7916 89
imp 7917 89
imp 237 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
+ 3766 7869
= 255 7933
imp 7934 89
all 7935
imp 7936 89
imp 7937 3642
all 7938
all 7939
all 7940
s 7387
* 7942 117
s 7943
= 939 7944
imp 7945 89
all 7946
imp 7947 89
* 1 7944
+ 7949 260
= 132 7950
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
imp 7948 7955
imp 7956 89
* 7942 5
s 7958
= 956 7959
imp 7960 89
all 7961
imp 7962 89
* 1 7959
+ 7964 283
= 17 7965
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
imp 7963 7970
imp 7971 89
imp 7972 89
imp 7957 7973
imp 7974 89
imp 7975 89
imp 7941 7976
imp 7977 89
imp 7978 89
imp 253 7979
imp 7980 89
imp 7981 89
imp 237 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7996 4318
imp 7932 7997
imp 7868 7998
imp 3618 7999
all 8000
all 8001
all 8002
= 4376 3900
imp 8004 89
all 8005
imp 8006 89
+ 3905 1620
= 132 8008
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
imp 8007 8013
imp 8014 89
= 1903 3915
imp 8016 89
all 8017
imp 8018 89
+ 3920 293
= 17 8020
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 8019 8025
imp 8026 89
imp 8027 89
imp 8015 8028
imp 8029 89
imp 8030 89
imp 3896 8031
imp 8032 89
imp 8033 89
imp 253 8034
imp 8035 89
imp 8036 89
imp 237 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
+ 4005 2883
= 255 8052
imp 8053 89
all 8054
imp 8055 89
imp 8056 3892
all 8057
all 8058
all 8059
s 7504
* 8061 117
s 8062
= 1443 8063
imp 8064 89
all 8065
imp 8066 89
* 1 8063
+ 8068 295
= 132 8069
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
imp 8067 8074
imp 8075 89
* 8061 5
s 8077
= 1459 8078
imp 8079 89
all 8080
imp 8081 89
* 1 8078
+ 8083 267
= 17 8084
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 8082 8089
imp 8090 89
imp 8091 89
imp 8076 8092
imp 8093 89
imp 8094 89
imp 8060 8095
imp 8096 89
imp 8097 89
imp 253 8098
imp 8099 89
imp 8100 89
imp 237 8101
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
imp 8112 89
all 8113
imp 8114 89
+ 4005 8052
= 255 8116
imp 8117 89
all 8118
imp 8119 89
imp 8120 3892
all 8121
all 8122
all 8123
s 7569
* 8125 117
s 8126
= 939 8127
imp 8128 89
all 8129
imp 8130 89
* 1 8127
+ 8132 260
= 132 8133
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
imp 8131 8138
imp 8139 89
* 8125 5
s 8141
= 956 8142
imp 8143 89
all 8144
imp 8145 89
* 1 8142
+ 8147 283
= 17 8148
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 8146 8153
imp 8154 89
imp 8155 89
imp 8140 8156
imp 8157 89
imp 8158 89
imp 8124 8159
imp 8160 89
imp 8161 89
imp 253 8162
imp 8163 89
imp 8164 89
imp 237 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 8179 4558
imp 8115 8180
imp 8051 8181
imp 3849 8182
all 8183
all 8184
all 8185
all 8186
= 1886 4139
imp 8188 89
all 8189
imp 8190 89
+ 4144 889
= 132 8192
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 8191 8197
imp 8198 89
= 1903 4154
imp 8200 89
all 8201
imp 8202 89
+ 4159 293
= 17 8204
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
imp 8203 8209
imp 8210 89
imp 8211 89
imp 8199 8212
imp 8213 89
imp 8214 89
imp 4135 8215
imp 8216 89
imp 8217 89
imp 253 8218
imp 8219 89
imp 8220 89
imp 237 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
+ 4244 2952
= 255 8236
imp 8237 89
all 8238
imp 8239 89
imp 8240 4131
all 8241
all 8242
all 8243
s 7687
* 8245 117
s 8246
= 1443 8247
imp 8248 89
all 8249
imp 8250 89
* 1 8247
+ 8252 295
= 132 8253
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
imp 8251 8258
imp 8259 89
* 8245 5
s 8261
= 1459 8262
imp 8263 89
all 8264
imp 8265 89
* 1 8262
+ 8267 267
= 17 8268
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
imp 8266 8273
imp 8274 89
imp 8275 89
imp 8260 8276
imp 8277 89
imp 8278 89
imp 8244 8279
imp 8280 89
imp 8281 89
imp 253 8282
imp 8283 89
imp 8284 89
imp 237 8285
imp 8286 89
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
+ 4244 8236
= 255 8300
imp 8301 89
all 8302
imp 8303 89
imp 8304 4131
all 8305
all 8306
all 8307
s 7751
* 8309 117
s 8310
= 939 8311
imp 8312 89
all 8313
imp 8314 89
* 1 8311
+ 8316 260
= 132 8317
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
imp 8315 8322
imp 8323 89
* 8309 5
s 8325
= 956 8326
imp 8327 89
all 8328
imp 8329 89
* 1 8326
+ 8331 283
= 17 8332
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
imp 8330 8337
imp 8338 89
imp 8339 89
imp 8324 8340
imp 8341 89
imp 8342 89
imp 8308 8343
imp 8344 89
imp 8345 89
imp 253 8346
imp 8347 89
imp 8348 89
imp 237 8349
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 8363 2083
imp 8299 8364
imp 8235 8365
imp 4088 8366
all 8367
all 8368
all 8369
all 8370
all 8371
= 1886 4379
imp 8373 89
all 8374
imp 8375 89
+ 4384 889
= 132 8377
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 8376 8382
imp 8383 89
imp 8384 4408
imp 8385 89
imp 8386 89
imp 4375 8387
imp 8388 89
imp 8389 89
imp 253 8390
imp 8391 89
imp 8392 89
imp 237 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
imp 1946 4371
all 8408
all 8409
all 8410
imp 8411 1985
imp 8412 89
imp 8413 89
imp 253 8414
imp 8415 89
imp 8416 89
imp 237 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
+ 4484 1234
= 255 8432
imp 8433 89
all 8434
imp 8435 89
imp 8436 4371
all 8437
all 8438
all 8439
+ 3766 896
s 8441
* 8442 117
s 8443
= 939 8444
imp 8445 89
all 8446
imp 8447 89
* 1 8444
+ 8449 260
= 132 8450
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
imp 8448 8455
imp 8456 89
* 8442 5
s 8458
= 956 8459
imp 8460 89
all 8461
imp 8462 89
* 1 8459
+ 8464 283
= 17 8465
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 8463 8470
imp 8471 89
imp 8472 89
imp 8457 8473
imp 8474 89
imp 8475 89
imp 8440 8476
imp 8477 89
imp 8478 89
imp 253 8479
imp 8480 89
imp 8481 89
imp 237 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
imp 8496 2083
imp 8431 8497
imp 8407 8498
imp 4328 8499
all 8500
all 8501
all 8502
all 8503
all 8504
all 8505
+ 1798 295
imp 1881 4612
all 8508
all 8509
all 8510
imp 8511 1922
imp 8512 89
imp 8513 89
imp 253 8514
imp 8515 89
imp 8516 89
imp 237 8517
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
imp 8528 89
all 8529
imp 8530 89
imp 1946 4612
all 8532
all 8533
all 8534
imp 8535 1985
imp 8536 89
imp 8537 89
imp 253 8538
imp 8539 89
imp 8540 89
imp 237 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 2011 4612
all 8556
all 8557
all 8558
imp 8559 2051
imp 8560 89
imp 8561 89
imp 253 8562
imp 8563 89
imp 8564 89
imp 237 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8579 2083
imp 8555 8580
imp 8531 8581
imp 4569 8582
all 8583
all 8584
all 8585
all 8586
all 8587
all 8588
all 8589
= 4798 1876
+ 4806 1623
s 8592
+ 8593 1
= 8594 302
imp 8595 89
all 8596
imp 8597 89
+ 307 8592
= 267 8599
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
imp 8598 8604
imp 8605 89
imp 8606 4839
imp 8607 89
imp 292 8608
imp 276 8609
imp 1881 8610
all 8611
all 8612
all 8613
imp 8614 1922
imp 8615 89
imp 8616 89
imp 253 8617
imp 8618 89
imp 8619 89
imp 237 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
imp 1946 8610
all 8635
all 8636
all 8637
imp 8638 1985
imp 8639 89
imp 8640 89
imp 253 8641
imp 8642 89
imp 8643 89
imp 237 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 2011 8610
all 8659
all 8660
all 8661
imp 8662 2051
imp 8663 89
imp 8664 89
imp 253 8665
imp 8666 89
imp 8667 89
imp 237 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 8682 2083
imp 8658 8683
imp 8634 8684
imp 8591 8685
all 8686
all 8687
all 8688
all 8689
all 8690
all 8691
all 8692
all 8693
spec 2096 896 2866
spec 8694 889 8695
spec 8590 293 8696
spec 8506 8507 8697
spec 8372 267 8698
spec 8187 260 8699
spec 8003 5 8700
spec 7820 1 8701
spec 7638 117 8702
spec 7455 17 8703
mp 2624 8704 2866
mp 7267 8705 2866
mp 7026 8706 2866
imp 5268 7069
all 8708
all 8709
all 8710
imp 8711 5306
imp 8712 89
imp 8713 89
imp 253 8714
imp 8715 89
imp 8716 89
imp 237 8717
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
+ 2626 295
+ 1798 8507
* 2531 889
+ 8734 293
= 8735 1
+ 293 293
+ 293 8737
+ 293 8738
+ 295 8739
* 221 889
+ 8741 293
+ 8741 8742
= 1 8743
= 8743 1
+ 295 8737
+ 8737 8746
+ 889 889
+ 293 8748
+ 8748 8749
= 8750 1
+ 295 8738
+ 293 8752
+ 889 5374
+ 293 5332
= 8754 8755
+ 896 8
+ 5 5338
= 8757 8758
all 8759
spec 34 293 2866
spec 8760 295 8761
spec 8756 8738 8762
+ 293 8746
+ 293 8764
+ 889 8749
+ 889 8766
= 8767 5332
spec 8756 8737 8762
refl 8765
law 8770
subst 8768 8764 8752 8769 8771
+ 8748 1
+ 889 5332
= 8773 8774
+ 896 5
+ 8776 1
= 8777 8757
all 8778
spec 23 293 2866
spec 8779 293 8780
spec 8775 8746 8781
subst 8751 8765 8753 8772 8782
subst 8751 8753 8740 8763 8783
+ 8737 8507
+ 8748 8742
= 8786 8773
= 8742 1
+ 8737 295
+ 8748 293
= 8790 1
+ 295 293
+ 293 8792
spec 8756 293 8762
+ 293 295
+ 293 8795
+ 889 293
+ 889 8797
= 8798 5332
+ 1 889
= 5332 8800
spec 15 293 2866
spec 8801 295 8802
refl 8796
law 8804
subst 8799 8795 8792 8803 8805
spec 8775 295 8781
subst 8791 8796 8793 8806 8807
subst 8791 8793 8746 8794 8808
= 8742 5453
= 8741 1
* 5456 293
* 5456 889
= 8813 1
* 51 293
+ 8815 8815
* 51 889
+ 8817 8817
= 8818 1
+ 293 8815
+ 889 8817
= 8821 5332
spec 56 293 2866
refl 8820
law 8824
subst 8822 8815 293 8823 8825
+ 1 8817
= 8818 8827
refl 8816
law 8829
subst 8828 8815 293 8823 8830
subst 8819 8820 8737 8826 8831
spec 5480 293 5487
subst 8814 8816 8737 8832 8833
* 1 889
= 8741 8835
refl 1798
law 8837
subst 8836 221 5456 5507 8838
subst 8811 8812 8737 8834 8839
refl 8507
law 8841
subst 8810 1798 8737 8840 8842
subst 8788 8789 8746 8809 8843
refl 8785
law 8845
subst 8787 8507 8746 8844 8846
+ 1 8742
= 8743 8848
refl 8733
law 8850
subst 8849 1798 8737 8840 8851
subst 8745 8785 8747 8847 8852
subst 8745 8747 8740 8784 8853
subst 8744 8733 8740 8854 8851
+ 8739 295
+ 889 8748
+ 889 8857
+ 8858 293
= 8859 1
+ 8738 295
+ 293 8861
+ 8857 293
+ 889 8863
= 8864 5332
= 8863 1
+ 293 8789
+ 889 8790
= 8868 5332
refl 8867
law 8870
subst 8869 8789 8746 8809 8871
+ 8857 1
+ 889 8773
= 8873 8874
spec 8779 8737 8780
spec 8875 295 8876
subst 8866 8867 8764 8872 8877
subst 8866 8764 8752 8769 8878
refl 8862
law 8880
subst 8865 8861 8752 8879 8881
+ 8858 1
+ 889 8873
= 8883 8884
spec 8779 8738 8780
spec 8885 295 8886
subst 8860 8862 8753 8882 8887
subst 8860 8753 8740 8763 8888
= 8735 5453
= 8734 1
* 5599 293
* 5599 889
= 8893 1
* 5598 293
+ 8815 8895
* 5598 889
+ 8817 8897
= 8898 1
+ 293 8895
+ 889 8897
= 8901 5332
= 8897 1
+ 8815 8812
+ 8817 8813
= 8905 1
+ 293 8812
+ 889 8813
= 8908 5332
refl 8907
law 8910
subst 8909 8812 8737 8834 8911
+ 1 8813
= 8905 8913
refl 8904
law 8915
subst 8914 8815 293 8823 8916
subst 8906 8907 8738 8912 8917
spec 5629 293 5630
subst 8903 8904 8738 8918 8919
refl 8900
law 8921
subst 8902 8895 8738 8920 8922
+ 1 8897
= 8898 8924
refl 8896
law 8926
subst 8925 8815 293 8823 8927
subst 8899 8900 8739 8923 8928
spec 5644 293 5645
subst 8894 8896 8739 8929 8930
= 8734 8835
refl 2626
law 8933
subst 8932 2531 5599 5719 8934
subst 8891 8892 8739 8931 8935
refl 8732
law 8937
subst 8890 2626 8739 8936 8938
subst 8736 8856 8740 8889 8939
subst 8736 8740 8733 8855 8940
subst 8731 8732 8733 8941 2866
mp 7219 8707 8942
mp 3210 3290 8943
imp 2735 2375
imp 8945 89
imp 8946 89
imp 253 8947
imp 8948 89
imp 8949 89
imp 237 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
imp 2633 7069
all 8965
all 8966
all 8967
= 3383 2679
imp 8969 89
all 8970
imp 8971 89
+ 2684 896
= 132 8973
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
imp 8972 8978
imp 8979 89
= 1886 2694
imp 8981 89
all 8982
imp 8983 89
+ 2699 889
= 17 8985
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
imp 8984 8990
imp 8991 89
imp 8992 89
imp 8980 8993
imp 8994 89
imp 8995 89
imp 8968 8996
imp 8997 89
imp 8998 89
imp 253 8999
imp 9000 89
imp 9001 89
imp 237 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
= 956 7349
imp 9017 89
all 9018
imp 9019 89
+ 7354 283
= 17 9021
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
imp 9020 9026
imp 9027 89
imp 9028 89
imp 7347 9029
imp 9030 89
imp 9031 89
imp 7331 9032
imp 9033 89
imp 9034 89
imp 253 9035
imp 9036 89
imp 9037 89
imp 237 9038
imp 9039 89
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
imp 9049 89
all 9050
imp 9051 89
imp 9052 5940
imp 9016 9053
imp 7322 9054
imp 7270 9055
= 3366 3713
imp 9057 89
all 9058
imp 9059 89
+ 3718 894
= 132 9061
imp 9062 89
all 9063
imp 9064 89
imp 9065 89
imp 9060 9066
imp 9067 89
= 3383 3728
imp 9069 89
all 9070
imp 9071 89
+ 3733 896
= 17 9073
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
imp 9072 9078
imp 9079 89
imp 9080 89
imp 9068 9081
imp 9082 89
imp 9083 89
imp 5793 9084
imp 9085 89
imp 9086 89
imp 253 9087
imp 9088 89
imp 9089 89
imp 237 9090
imp 9091 89
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
all 9102
imp 9103 89
= 939 7516
imp 9105 89
all 9106
imp 9107 89
+ 7521 260
= 132 9109
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
imp 9108 9114
imp 9115 89
= 956 7531
imp 9117 89
all 9118
imp 9119 89
+ 7536 283
= 17 9121
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
imp 9120 9126
imp 9127 89
imp 9128 89
imp 9116 9129
imp 9130 89
imp 9131 89
imp 7512 9132
imp 9133 89
imp 9134 89
imp 253 9135
imp 9136 89
imp 9137 89
imp 237 9138
imp 9139 89
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
imp 9152 6057
imp 9104 9153
imp 7503 9154
imp 3425 9155
all 9156
= 3437 3369
imp 9158 89
all 9159
imp 9160 89
+ 3374 1236
= 132 9162
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
imp 9161 9167
imp 9168 89
imp 9169 3981
imp 9170 89
imp 9171 89
imp 5847 9172
imp 9173 89
imp 9174 89
imp 253 9175
imp 9176 89
imp 9177 89
imp 237 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
all 9190
imp 9191 89
= 939 7698
imp 9193 89
all 9194
imp 9195 89
+ 7703 260
= 132 9197
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
imp 9196 9202
imp 9203 89
= 956 7713
imp 9205 89
all 9206
imp 9207 89
+ 7718 283
= 17 9209
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
imp 9208 9214
imp 9215 89
imp 9216 89
imp 9204 9217
imp 9218 89
imp 9219 89
imp 7695 9220
imp 9221 89
imp 9222 89
imp 253 9223
imp 9224 89
imp 9225 89
imp 237 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 9240 6162
imp 9192 9241
imp 7686 9242
imp 3428 9243
all 9244
all 9245
imp 5952 4223
imp 9247 89
imp 9248 89
imp 253 9249
imp 9250 89
imp 9251 89
imp 237 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
= 939 7880
imp 9267 89
all 9268
imp 9269 89
+ 7885 260
= 132 9271
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
imp 9270 9276
imp 9277 89
= 956 7895
imp 9279 89
all 9280
imp 9281 89
+ 7900 283
= 17 9283
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
imp 9282 9288
imp 9289 89
imp 9290 89
imp 9278 9291
imp 9292 89
imp 9293 89
imp 7877 9294
imp 9295 89
imp 9296 89
imp 253 9297
imp 9298 89
imp 9299 89
imp 237 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 9314 4318
imp 9266 9315
imp 7868 9316
imp 3618 9317
all 9318
all 9319
all 9320
imp 6070 4463
imp 9322 89
imp 9323 89
imp 253 9324
imp 9325 89
imp 9326 89
imp 237 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
= 939 8063
imp 9342 89
all 9343
imp 9344 89
+ 8068 260
= 132 9346
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 9345 9351
imp 9352 89
= 956 8078
imp 9354 89
all 9355
imp 9356 89
+ 8083 283
= 17 9358
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
imp 9357 9363
imp 9364 89
imp 9365 89
imp 9353 9366
imp 9367 89
imp 9368 89
imp 8060 9369
imp 9370 89
imp 9371 89
imp 253 9372
imp 9373 89
imp 9374 89
imp 237 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
all 9387
imp 9388 89
imp 9389 4558
imp 9341 9390
imp 8051 9391
imp 3849 9392
all 9393
all 9394
all 9395
all 9396
= 939 8247
imp 9398 89
all 9399
imp 9400 89
+ 8252 260
= 132 9402
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
imp 9401 9407
imp 9408 89
= 956 8262
imp 9410 89
all 9411
imp 9412 89
+ 8267 283
= 17 9414
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
imp 9413 9419
imp 9420 89
imp 9421 89
imp 9409 9422
imp 9423 89
imp 9424 89
imp 8244 9425
imp 9426 89
imp 9427 89
imp 253 9428
imp 9429 89
imp 9430 89
imp 237 9431
imp 9432 89
imp 9433 89
all 9434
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
imp 9445 2083
imp 6195 9446
imp 8235 9447
imp 4088 9448
all 9449
all 9450
all 9451
all 9452
all 9453
spec 8506 295 8697
spec 9454 267 9455
spec 9397 260 9456
spec 9321 283 9457
spec 9246 132 9458
spec 9157 5 9459
spec 9056 1 9460
mp 2624 9461 2866
mp 7267 9462 2866
mp 8964 9463 2866
mp 7026 9464 2866
subst 5779 5780 623 5789 9465
subst 5747 0 0 5772 9466
mp 5738 5770 9467
mp 3202 8944 9468
mp 3123 3194 9469
mp 3112 2866 9470
intro 9471
gen 9472
mp 7028 2866 9473
intro 9474
dne 9475
mp 3102 2866 9476
intro 9477
gen 9478
mp 7031 7154 9479
intro 9480
dne 9481
intro 9482
intro 9483
intro 9484
intro 9485
gen 9486
gen 9487
gen 9488
gen 9489
gen 9490
gen 9491
gen 9492
gen 9493
gen 9494
gen 9495
mp 2621 6961 9496
intro 9497
+ 132 1334
= 2485 9499
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
* 260 5
+ 132 9507
* 260 1
+ 283 9509
= 9508 9510
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
spec 9515 1 2866
= 2509 2508
spec 9501 5 2866
* 283 17
+ 132 9521
= 1 9522
refl 2508
law 9524
subst 9523 2508 2509 2866 9525
mp 9519 9520 9526
intro 9527
mp 9503 9518 9528
intro 9529
mp 9517 2866 9530
intro 9531
gen 9532
mp 2512 2866 9533
intro 9534
dne 9535
mp 9506 2866 9536
intro 9537
gen 9538
mp 2515 2866 9539
intro 9540
dne 9541
intro 9542
gen 9543
gen 9544
gen 9545
mp 2529 9498 9546
intro 9547
+ 283 9507
+ 117 9509
= 9549 9550
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
+ 260 2073
+ 132 2075
= 9558 9559
imp 9560 89
all 9561
imp 9562 89
imp 9563 89
all 9564
imp 9565 89
+ 283 2073
= 9567 9559
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
all 9572
+ 267 296
+ 283 3094
= 9574 9575
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
+ 295 3103
+ 260 2320
= 9583 9584
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
* 295 138
+ 267 9592
= 9593 9575
imp 9594 89
all 9595
imp 9596 89
spec 9589 140 2866
* 267 140
+ 260 9599
* 267 25
+ 132 9601
= 9600 9602
spec 9595 25 2866
= 9593 1
+ 260 1524
+ 9606 2073
* 295 132
+ 267 9608
* 295 17
+ 9609 9610
= 9611 1
* 267 17
+ 283 9613
+ 9614 2073
* 295 117
+ 260 9616
+ 9617 9610
= 9618 1
+ 9567 9613
+ 260 9610
+ 9621 9616
= 9622 1
+ 9559 9613
+ 283 296
+ 9625 9616
= 9626 1
* 1 267
* 17 267
+ 9629 132
+ 9628 9630
* 295 140
+ 283 9632
= 1 9633
= 9633 1
+ 9628 9629
+ 132 9636
* 5 295
* 117 295
+ 9638 9639
+ 283 9640
= 9641 1
+ 132 9629
+ 9628 9643
+ 283 9639
+ 9638 9645
+ 9638 1
= 9646 9647
+ 283 1
+ 1 283
= 9649 9650
spec 15 132 2866
spec 9651 9629 9652
refl 9644
law 9654
subst 9648 9643 9630 9653 9655
+ 283 9647
+ 9638 9649
= 9657 9658
+ 260 8
+ 5 5782
= 9660 9661
all 9662
spec 34 132 2866
spec 9663 9628 9664
spec 9659 9629 9665
subst 9642 9644 9631 9656 9666
= 9633 9649
= 9632 1
* 267 42
+ 5 117
* 295 9671
= 9672 1
+ 2075 9613
+ 296 9616
= 9675 1
+ 9628 9613
+ 9638 9616
= 9678 9647
* 1 295
= 3094 9680
spec 66 267 2866
spec 9681 17 9682
refl 9677
law 9684
subst 9679 9613 9629 9683 9685
+ 1 9616
= 9675 9687
spec 9681 1 9682
refl 9674
law 9690
subst 9688 2075 9628 9689 9691
subst 9676 9677 9636 9686 9692
* 295 8
+ 296 3094
= 9694 9695
* 293 8
+ 3103 2320
= 9697 9698
all 9699
spec 74 267 2866
spec 9700 1 9701
spec 9696 17 9702
subst 9673 9674 9636 9693 9703
= 9632 3094
+ 1 117
= 118 9706
spec 15 17 2866
spec 9707 1 9708
refl 9601
law 9710
subst 9705 25 42 9709 9711
subst 9669 9670 9636 9704 9712
refl 9602
law 9714
subst 9668 9601 9636 9713 9715
subst 9635 9637 9631 9667 9716
subst 9634 9602 9631 9717 9715
+ 9628 132
+ 9719 9629
+ 9638 283
+ 9721 9639
= 9722 1
+ 9721 1
= 9724 9658
+ 294 5
+ 9726 1
+ 294 8
= 9727 9728
all 9729
spec 23 9628 2866
spec 9730 132 9731
spec 9725 9629 9732
subst 9723 9644 9631 9656 9733
+ 9719 9613
+ 9721 9616
= 9736 9724
refl 9735
law 9738
subst 9737 9613 9629 9683 9739
= 9626 9687
= 9625 1
+ 132 9628
spec 9651 9628 9652
= 9625 9649
refl 9559
law 9746
subst 9745 2075 9628 9689 9747
subst 9742 9743 9719 9744 9748
refl 9624
law 9750
subst 9741 9559 9719 9749 9751
subst 9627 9735 9720 9740 9752
subst 9627 9720 9631 9734 9753
subst 9627 9631 9602 9718 9754
= 9622 9687
refl 9620
law 9757
subst 9756 9567 9559 2866 9758
subst 9623 9624 9602 9755 9759
* 5 267
+ 9629 283
+ 9761 9762
= 1 9622
+ 9761 283
+ 9765 9629
* 17 295
+ 9767 260
+ 9768 9639
= 9769 1
+ 283 9629
+ 9761 9771
+ 260 9639
+ 9767 9773
+ 9767 1
= 9774 9775
spec 5784 9629 5785
refl 9772
law 9778
subst 9776 9771 9762 9777 9779
+ 9768 1
+ 9767 5782
= 9781 9782
* 117 293
+ 9784 5
+ 9785 1
+ 9784 8
= 9786 9787
all 9788
spec 23 9761 2866
spec 9789 283 9790
spec 9783 9629 9791
subst 9770 9772 9763 9780 9792
+ 9765 9613
+ 9768 9616
= 9795 9781
refl 9794
law 9797
subst 9796 9613 9629 9683 9798
= 9621 1
+ 283 9761
spec 5784 9761 5785
= 9621 5782
spec 9681 5 9682
refl 9567
law 9805
subst 9803 2073 9761 9804 9806
subst 9800 9801 9765 9802 9807
subst 9756 9567 9765 9808 9758
subst 9623 9794 9766 9799 9809
subst 9623 9766 9763 9793 9810
subst 9764 9620 9763 9811 9758
+ 9762 9761
+ 9639 260
+ 9814 9767
= 9815 1
+ 9629 9765
+ 9639 9775
+ 9639 1
+ 9767 9819
= 9818 9820
* 132 293
+ 9822 8
+ 9822 1
+ 5 9824
= 9823 9825
all 9826
spec 34 9629 2866
spec 9827 9761 9828
spec 9821 283 9829
+ 9629 9801
+ 260 9767
+ 9639 9832
= 9833 9819
refl 9831
law 9835
subst 9834 9801 9765 9802 9836
+ 9814 1
+ 9639 5782
= 9838 9839
+ 9822 5
+ 9841 1
= 9842 9823
all 9843
spec 23 9629 2866
spec 9844 283 9845
spec 9840 9761 9846
subst 9816 9831 9817 9837 9847
subst 9816 9817 9763 9830 9848
+ 9762 2073
+ 9814 9610
= 9851 9838
refl 9850
law 9853
subst 9852 2073 9761 9804 9854
+ 1 9610
= 9618 9856
= 9617 1
= 9617 5782
refl 9614
law 9860
subst 9859 9613 9629 9683 9861
subst 9858 9771 9762 9777 9862
refl 9615
law 9864
subst 9857 9614 9762 9863 9865
subst 9619 9850 9813 9855 9866
subst 9619 9813 9763 9849 9867
subst 9619 9763 9620 9812 9868
subst 9619 9620 9602 9760 9869
= 9611 9856
refl 9607
law 9872
subst 9871 9606 9614 2866 9873
subst 9612 9615 9602 9870 9874
* 117 267
+ 9876 260
+ 9761 9877
= 1 9611
+ 9877 9761
* 132 295
+ 9881 267
+ 9882 9767
= 9883 1
+ 9761 260
+ 9876 9885
+ 9881 9775
+ 9881 1
+ 9767 9888
= 9887 9889
+ 1026 8
+ 1026 1
+ 5 9892
= 9891 9893
all 9894
spec 34 9876 2866
spec 9895 9761 9896
spec 9890 260 9897
+ 260 9761
+ 9876 9899
+ 267 9767
+ 9881 9901
= 9902 9888
+ 267 1
+ 1 267
= 9904 9905
spec 15 260 2866
spec 9906 9761 9907
refl 9900
law 9909
subst 9903 9899 9885 9908 9910
+ 9882 1
+ 9881 9904
= 9912 9913
+ 1026 5
+ 9915 1
= 9916 9891
all 9917
spec 23 9876 2866
spec 9918 260 9919
spec 9914 9761 9920
subst 9884 9900 9886 9911 9921
subst 9884 9886 9878 9898 9922
+ 9877 2073
+ 9882 9610
= 9925 9912
refl 9924
law 9927
subst 9926 2073 9761 9804 9928
= 9609 1
+ 260 9876
spec 9906 9876 9907
= 9609 9904
spec 9681 117 9682
refl 9606
law 9935
subst 9933 1524 9876 9934 9936
subst 9930 9931 9877 9932 9937
subst 9871 9606 9877 9938 9873
subst 9612 9924 9880 9929 9939
subst 9612 9880 9878 9923 9940
subst 9879 9607 9878 9941 9873
+ 9761 9876
+ 260 9943
+ 9767 9881
+ 267 9945
= 9946 1
+ 9761 9931
+ 267 9881
+ 9767 9949
= 9950 9775
refl 9948
law 9952
subst 9951 9931 9877 9932 9953
+ 267 9775
+ 9767 9904
= 9955 9956
+ 295 8
+ 295 1
+ 5 9959
= 9958 9960
all 9961
spec 34 260 2866
spec 9962 9761 9963
spec 9957 9876 9964
subst 9947 9948 9878 9954 9965
= 9593 9904
= 9592 1
* 267 9671
+ 17 132
* 295 9970
= 9971 1
+ 2073 1524
+ 9610 9608
= 9974 1
+ 9761 1524
+ 9767 9608
= 9977 9775
refl 9976
law 9979
subst 9978 1524 9876 9934 9980
+ 1 9608
= 9974 9982
refl 9973
law 9984
subst 9983 2073 9761 9804 9985
subst 9975 9976 9943 9981 9986
* 295 25
+ 9610 3094
= 9988 9989
spec 9700 5 9701
spec 9990 117 9991
subst 9972 9973 9943 9987 9992
= 9592 3094
+ 1 132
= 133 9995
spec 15 117 2866
spec 9996 5 9997
refl 9599
law 9999
subst 9994 140 9671 9998 10000
subst 9968 9969 9943 9993 10001
refl 9600
law 10003
subst 9967 9599 9943 10002 10004
subst 9605 9944 9878 9966 10005
subst 9605 9878 9607 9942 10006
subst 9605 9607 9602 9875 10007
mp 9603 9604 10008
intro 10009
mp 9597 9598 10010
intro 10011
mp 9591 2866 10012
intro 10013
gen 10014
mp 9570 2866 10015
intro 10016
dne 10017
mp 9582 2866 10018
intro 10019
gen 10020
mp 9573 2866 10021
intro 10022
dne 10023
mp 9566 2866 10024
intro 10025
gen 10026
mp 2475 2866 10027
intro 10028
dne 10029
mp 9557 2866 10030
intro 10031
gen 10032
mp 2478 2866 10033
intro 10034
dne 10035
intro 10036
intro 10037
gen 10038
gen 10039
gen 10040
gen 10041
mp 2506 9548 10042
intro 10043
+ 132 9509
= 9549 10045
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
= 9558 2600
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
+ 283 1753
= 10060 10045
imp 10061 89
all 10062
imp 10063 89
spec 10057 5 2866
spec 10062 1 2866
+ 17 2471
+ 17 2472
= 10067 10068
+ 1 10060
+ 1 9508
= 10070 10071
= 10060 9508
imp 10072 10073
+ 1 9606
= 10075 13
= 9606 5
imp 10076 10077
all 10078
spec 46 2471 2866
spec 10079 2472 10080
spec 10074 17 10081
+ 117 10060
= 10083 1
+ 3113 1753
= 10085 1
+ 132 117
+ 10087 9507
= 10088 1
* 1 283
+ 17 117
+ 10090 10091
+ 117 9508
= 1 10093
= 10093 1
+ 10090 117
+ 17 10096
+ 1333 1
+ 117 10098
+ 1333 118
= 10099 10100
+ 132 8
+ 5 133
= 10102 10103
all 10104
spec 34 17 2866
spec 10105 10090 10106
spec 10101 117 10107
= 10093 118
= 9508 1
+ 117 10090
spec 9996 10090 9997
= 9508 133
= 9509 1337
spec 66 283 2866
spec 10114 1 10115
refl 2472
law 10117
subst 10113 1334 10090 10116 10118
subst 10110 10111 10096 10112 10119
refl 10068
law 10121
subst 10109 2472 10096 10120 10122
subst 10095 10097 10092 10108 10123
subst 10094 10068 10092 10124 10122
+ 10091 10090
+ 117 132
+ 10127 1333
= 10128 1
+ 17 10111
+ 132 1333
+ 117 10131
= 10132 118
refl 10130
law 10134
subst 10133 10111 10096 10112 10135
+ 10127 1
+ 117 133
= 10137 10138
+ 132 5
+ 10140 1
= 10141 10102
all 10142
spec 23 17 2866
spec 10143 117 10144
spec 10139 10090 10145
subst 10129 10130 10097 10136 10146
subst 10129 10097 10092 10108 10147
+ 10091 1334
+ 10127 9507
= 10150 10137
refl 10149
law 10152
subst 10151 1334 10090 10116 10153
+ 1 9507
= 10088 10155
spec 9996 17 9997
refl 2463
law 10158
subst 10156 2462 10091 10157 10159
subst 10089 10149 10126 10154 10160
subst 10089 10126 10092 10148 10161
subst 10089 10092 10068 10125 10162
subst 10086 2463 10068 10163 2866
* 5 283
+ 10165 9970
= 1 10085
+ 9970 10165
* 17 260
+ 2072 10169
= 10170 1
+ 10165 132
+ 17 10172
+ 10169 1
+ 117 10174
+ 10169 118
= 10175 10176
spec 10105 10165 10106
spec 10177 132 10178
+ 132 10165
+ 17 10180
+ 283 10169
+ 117 10182
= 10183 118
spec 9651 10165 9652
refl 10181
law 10186
subst 10184 10180 10172 10185 10187
+ 2072 1
+ 117 9649
= 10189 10190
spec 10143 132 10144
spec 10191 10165 10192
subst 10171 10181 10173 10188 10193
subst 10171 10173 10166 10179 10194
+ 9970 2460
+ 2072 1753
= 10197 10189
spec 10114 5 10115
refl 10196
law 10200
subst 10198 2460 10165 10199 10201
+ 1 1753
= 10085 10203
spec 9651 17 9652
refl 2461
law 10206
subst 10204 138 9970 10205 10207
subst 10086 10196 10168 10202 10208
subst 10086 10168 10166 10195 10209
subst 10167 2461 10166 10210 10207
= 10083 118
= 10060 1
= 10060 9649
refl 2471
law 10215
subst 10214 2460 10165 10199 10216
subst 10213 10180 10172 10185 10217
refl 10067
law 10219
subst 10212 2471 10172 10218 10220
subst 10084 10173 10166 10179 10221
subst 10084 10166 2461 10211 10222
subst 10084 2461 10068 10164 10223
mp 10069 10082 10224
mp 2473 10066 10225
intro 10226
mp 10064 10065 10227
intro 10228
mp 10059 2866 10229
intro 10230
gen 10231
mp 2466 2866 10232
intro 10233
dne 10234
mp 10052 2866 10235
intro 10236
gen 10237
mp 2469 2866 10238
intro 10239
dne 10240
intro 10241
gen 10242
gen 10243
gen 10244
gen 10245
mp 2484 10044 10246
intro 10247
= 255 3776
imp 10249 89
all 10250
imp 10251 89
imp 10252 7069
all 10253
all 10254
all 10255
s 2006
* 10257 117
s 10258
= 939 10259
imp 10260 89
all 10261
imp 10262 89
* 1 10259
+ 10264 260
= 132 10265
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
imp 10263 10270
imp 10271 89
* 10257 5
s 10273
= 956 10274
imp 10275 89
all 10276
imp 10277 89
* 1 10274
+ 10279 283
= 17 10280
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
imp 10278 10285
imp 10286 89
imp 10287 89
imp 10272 10288
imp 10289 89
imp 10290 89
imp 10256 10291
imp 10292 89
imp 10293 89
imp 253 10294
imp 10295 89
imp 10296 89
imp 237 10297
imp 10298 89
imp 10299 89
all 10300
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
imp 10314 89
all 10315
imp 893 2922
all 10317
all 10318
all 10319
imp 10320 975
imp 10321 89
imp 10322 89
imp 253 10323
imp 10324 89
imp 10325 89
imp 237 10326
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
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
+ 2953 897
s 10347
+ 10348 1
= 10349 302
imp 10350 89
all 10351
imp 10352 89
+ 307 10347
= 267 10354
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
imp 10353 10359
imp 10360 89
imp 10361 2986
imp 10362 89
imp 292 10363
imp 276 10364
imp 893 10365
all 10366
all 10367
all 10368
imp 10369 975
imp 10370 89
imp 10371 89
imp 253 10372
imp 10373 89
imp 10374 89
imp 237 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
all 10395
spec 1082 889 2866
spec 10396 293 10397
spec 10346 2346 10398
+ 132 260
+ 10400 296
+ 0 3094
= 10401 10402
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
+ 283 267
+ 10410 3103
= 10411 3203
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
= 3094 10400
imp 10419 89
all 10420
imp 10421 89
= 2320 5
imp 10423 89
all 10424
imp 10425 89
imp 10426 5779
spec 1556 267 2866
spec 10427 2072 10428
* 3168 283
+ 10430 10400
= 3094 10431
imp 10432 89
all 10433
imp 10434 89
= 3094 10430
imp 10436 89
all 10437
imp 10438 89
* 1236 17
* 10440 260
= 2320 10441
imp 10442 89
all 10443
imp 10444 89
+ 10441 5
= 2320 10446
imp 10447 89
all 10448
imp 10449 89
imp 10450 10426
imp 10445 10451
= 3127 17
imp 10453 89
all 10454
imp 10455 89
= 3127 18
imp 10457 89
all 10458
imp 10459 89
= 3127 5
imp 10461 89
all 10462
imp 10463 89
imp 10460 10464
imp 10456 10465
all 10466
* 3148 132
spec 2107 267 2866
spec 10467 10468 10469
spec 10452 2072 10470
* 896 132
* 1 10472
* 894 283
* 5 10474
= 10475 1
* 132 896
* 1 10477
= 1 10430
= 10430 1
* 1 896
* 10481 132
* 913 283
= 10483 1
= 10475 59
= 3170 5490
spec 66 896 2866
spec 10486 132 10487
refl 10473
law 10489
subst 10485 10472 10477 10488 10490
* 913 1
* 5 3170
= 10492 10493
spec 86 1 2866
spec 85 896 10495
spec 10494 132 10496
subst 10484 10473 10478 10491 10497
= 10430 10090
spec 10486 1 10487
refl 10468
law 10501
subst 10499 3148 10481 10500 10502
subst 10480 10482 10478 10498 10503
subst 10479 10468 10478 10504 10502
subst 10476 10478 10468 10505 10491
= 3094 5
imp 10507 89
all 10508
imp 10509 89
= 2320 17
imp 10511 89
all 10512
imp 10513 89
= 2320 69
imp 10515 89
all 10516
imp 10517 89
imp 10514 10518
= 3127 69
imp 10520 89
all 10521
imp 10522 89
imp 10456 10523
all 10524
spec 402 267 2866
spec 10525 1 10526
spec 10519 10472 10527
= 3094 1359
imp 10529 89
all 10530
imp 10531 89
imp 10510 89
imp 10532 10533
imp 7274 9084
imp 10535 89
imp 10536 89
imp 253 10537
imp 10538 89
imp 10539 89
imp 237 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
= 3366 3385
imp 10555 89
all 10556
imp 10557 89
+ 3390 894
= 17 10559
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
imp 10558 10564
imp 10565 89
imp 10566 89
imp 9169 10567
imp 10568 89
imp 10569 89
imp 3365 10570
imp 10571 89
imp 10572 89
imp 253 10573
imp 10574 89
imp 10575 89
imp 237 10576
imp 10577 89
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
= 255 3291
imp 10591 89
all 10592
imp 10593 89
imp 10594 2922
all 10595
all 10596
all 10597
s 3301
* 10599 117
s 10600
= 1459 10601
imp 10602 89
all 10603
imp 10604 89
* 1 10601
+ 10606 267
= 132 10607
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
imp 10605 10612
imp 10613 89
* 10599 5
s 10615
= 956 10616
imp 10617 89
all 10618
imp 10619 89
* 1 10616
+ 10621 283
= 17 10622
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
imp 10620 10627
imp 10628 89
imp 10629 89
imp 10614 10630
imp 10631 89
imp 10632 89
imp 10598 10633
imp 10634 89
imp 10635 89
imp 253 10636
imp 10637 89
imp 10638 89
imp 237 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
+ 117 51
= 2320 10654
imp 10655 89
all 10656
imp 10657 89
imp 10426 89
imp 10658 10659
imp 10660 89
imp 10653 10661
imp 10590 10662
imp 3425 10663
= 3647 3440
imp 10665 89
all 10666
imp 10667 89
+ 3445 1234
= 132 10669
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
imp 10668 10674
imp 10675 89
= 3437 3455
imp 10677 89
all 10678
imp 10679 89
+ 3460 1236
= 17 10681
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
imp 10680 10686
imp 10687 89
imp 10688 89
imp 10676 10689
imp 10690 89
imp 10691 89
imp 3436 10692
imp 10693 89
imp 10694 89
imp 253 10695
imp 10696 89
imp 10697 89
imp 237 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
= 255 3545
imp 10713 89
all 10714
imp 10715 89
imp 10716 2990
all 10717
all 10718
all 10719
s 3555
* 10721 117
s 10722
= 939 10723
imp 10724 89
all 10725
imp 10726 89
* 1 10723
+ 10728 260
= 132 10729
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
imp 10727 10734
imp 10735 89
* 10721 5
s 10737
= 956 10738
imp 10739 89
all 10740
imp 10741 89
* 1 10738
+ 10743 283
= 17 10744
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
imp 10742 10749
imp 10750 89
imp 10751 89
imp 10736 10752
imp 10753 89
imp 10754 89
imp 10720 10755
imp 10756 89
imp 10757 89
imp 253 10758
imp 10759 89
imp 10760 89
imp 237 10761
imp 10762 89
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
all 10773
imp 10774 89
= 3127 1359
imp 10776 89
all 10777
imp 10778 89
imp 10464 89
imp 10779 10780
imp 10781 89
imp 10775 10782
imp 10712 10783
imp 3428 10784
all 10785
= 3897 3650
imp 10787 89
all 10788
imp 10789 89
+ 3655 1399
= 132 10791
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
imp 10790 10796
imp 10797 89
imp 10798 4460
imp 10799 89
imp 10800 89
imp 3646 10801
imp 10802 89
imp 10803 89
imp 253 10804
imp 10805 89
imp 10806 89
imp 237 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
imp 10818 89
all 10819
imp 10820 89
= 255 3766
imp 10822 89
all 10823
imp 10824 89
imp 10825 3642
all 10826
all 10827
all 10828
s 3776
* 10830 117
s 10831
= 939 10832
imp 10833 89
all 10834
imp 10835 89
* 1 10832
+ 10837 260
= 132 10838
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
imp 10836 10843
imp 10844 89
* 10830 5
s 10846
= 956 10847
imp 10848 89
all 10849
imp 10850 89
* 1 10847
+ 10852 283
= 17 10853
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
imp 10851 10858
imp 10859 89
imp 10860 89
imp 10845 10861
imp 10862 89
imp 10863 89
imp 10829 10864
imp 10865 89
imp 10866 89
imp 253 10867
imp 10868 89
imp 10869 89
imp 237 10870
imp 10871 89
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
all 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
= 3148 1359
imp 10885 89
all 10886
imp 10887 89
= 3148 5
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
imp 10888 10893
imp 10894 89
imp 10884 10895
imp 10821 10896
imp 3618 10897
all 10898
all 10899
imp 3896 4703
imp 10901 89
imp 10902 89
imp 253 10903
imp 10904 89
imp 10905 89
imp 237 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
all 10912
imp 10913 89
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
= 255 4005
imp 10921 89
all 10922
imp 10923 89
imp 10924 3892
all 10925
all 10926
all 10927
s 3291
* 10929 117
s 10930
= 939 10931
imp 10932 89
all 10933
imp 10934 89
* 1 10931
+ 10936 260
= 132 10937
imp 10938 89
all 10939
imp 10940 89
imp 10941 89
imp 10935 10942
imp 10943 89
* 10929 5
s 10945
= 956 10946
imp 10947 89
all 10948
imp 10949 89
* 1 10946
+ 10951 283
= 17 10952
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
imp 10950 10957
imp 10958 89
imp 10959 89
imp 10944 10960
imp 10961 89
imp 10962 89
imp 10928 10963
imp 10964 89
imp 10965 89
imp 253 10966
imp 10967 89
imp 10968 89
imp 237 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
imp 10983 1864
imp 10920 10984
imp 3849 10985
all 10986
all 10987
all 10988
imp 1233 4131
all 10990
all 10991
all 10992
imp 10993 1585
imp 10994 89
imp 10995 89
imp 253 10996
imp 10997 89
imp 10998 89
imp 237 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
all 11011
imp 11012 89
imp 1793 4131
all 11014
all 11015
all 11016
imp 11017 1833
imp 11018 89
imp 11019 89
imp 253 11020
imp 11021 89
imp 11022 89
imp 237 11023
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 11037 1864
imp 11013 11038
imp 4088 11039
all 11040
all 11041
all 11042
all 11043
= 4326 1787
+ 4334 1237
s 11046
+ 11047 1
= 11048 302
imp 11049 89
all 11050
imp 11051 89
+ 307 11046
= 267 11053
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 11052 11058
imp 11059 89
imp 11060 4367
imp 11061 89
imp 292 11062
imp 276 11063
imp 1233 11064
all 11065
all 11066
all 11067
imp 11068 1585
imp 11069 89
imp 11070 89
imp 253 11071
imp 11072 89
imp 11073 89
imp 237 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
all 11083
imp 11084 89
imp 11085 89
all 11086
imp 11087 89
imp 1793 11064
all 11089
all 11090
all 11091
imp 11092 1833
imp 11093 89
imp 11094 89
imp 253 11095
imp 11096 89
imp 11097 89
imp 237 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 11112 1864
imp 11088 11113
imp 11045 11114
all 11115
all 11116
all 11117
all 11118
all 11119
spec 1873 894 2866
spec 11120 896 11121
spec 11044 889 11122
spec 10989 267 11123
spec 10900 260 11124
spec 10786 5 11125
spec 10664 1 11126
mp 7270 11127 2866
mp 10554 11128 2866
mp 10311 11129 2866
mp 10510 2866 2866
intro 11131
intro 11132
mp 10534 11130 11133
intro 11134
dne 11135
mp 10510 10528 11136
subst 10426 10473 10468 10506 11137
mp 10439 10471 11138
+ 10165 283
+ 10468 2072
+ 10169 260
= 11142 1
+ 117 10468
+ 11144 283
+ 132 10430
+ 11146 260
= 11147 1
+ 10478 2072
= 1 10431
+ 1 10400
= 10431 11151
refl 11141
law 11153
subst 11152 10468 10478 10504 11154
subst 11150 11141 11149 11155 11154
+ 10478 117
+ 11157 283
* 283 894
* 5 11159
+ 11160 132
+ 11161 1
+ 11160 133
= 11162 11163
* 260 1236
* 17 11165
+ 11166 5
+ 11167 1
+ 11166 8
= 11168 11169
all 11170
spec 23 10478 2866
spec 11171 117 11172
spec 11164 283 11173
= 11147 5783
= 11146 1
+ 117 10478
spec 9996 10478 9997
= 11146 133
refl 11144
law 11180
subst 11179 10468 10478 10504 11181
subst 11176 11177 11157 11178 11182
refl 11145
law 11184
subst 11175 11144 11157 11183 11185
subst 11148 11158 11149 11174 11186
subst 11148 11149 11141 11156 11187
= 5783 11147
= 1 10169
= 1 11146
= 11144 10165
* 5 132
+ 17 11193
= 11194 1334
imp 11195 89
imp 11192 11196
imp 8968 2711
imp 11198 89
imp 11199 89
imp 253 11200
imp 11201 89
imp 11202 89
imp 237 11203
imp 11204 89
imp 11205 89
all 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 2260 7069
all 11218
all 11219
all 11220
imp 11221 2763
imp 11222 89
imp 11223 89
imp 253 11224
imp 11225 89
imp 11226 89
imp 237 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
all 11236
imp 11237 89
imp 11238 89
all 11239
imp 11240 89
= 8792 8741
= 5329 5327
imp 2633 2922
all 11244
all 11245
all 11246
= 1903 2679
imp 11248 89
all 11249
imp 11250 89
+ 2684 293
= 132 11252
imp 11253 89
all 11254
imp 11255 89
imp 11256 89
imp 11251 11257
imp 11258 89
= 1443 2694
imp 11260 89
all 11261
imp 11262 89
+ 2699 295
= 17 11264
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
imp 11263 11269
imp 11270 89
imp 11271 89
imp 11259 11272
imp 11273 89
imp 11274 89
imp 11247 11275
imp 11276 89
imp 11277 89
imp 253 11278
imp 11279 89
imp 11280 89
imp 237 11281
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
imp 11292 89
all 11293
imp 11294 89
= 3383 3713
imp 11296 89
all 11297
imp 11298 89
+ 3718 896
= 132 11300
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
imp 11299 11305
imp 11306 89
= 1886 3728
imp 11308 89
all 11309
imp 11310 89
+ 3733 889
= 17 11312
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
imp 11311 11317
imp 11318 89
imp 11319 89
imp 11307 11320
imp 11321 89
imp 11322 89
imp 5793 11323
imp 11324 89
imp 11325 89
imp 253 11326
imp 11327 89
imp 11328 89
imp 237 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
all 11341
imp 11342 89
* 3170 283
+ 132 11344
= 11345 10169
* 17 283
+ 117 11347
= 11348 9509
imp 11349 89
imp 11346 11350
imp 11351 89
imp 10653 11352
imp 11343 11353
imp 11295 11354
imp 11243 11355
imp 3425 11356
= 5346 1789
imp 3706 2990
all 11359
all 11360
all 11361
imp 11362 5821
imp 11363 89
imp 11364 89
imp 253 11365
imp 11366 89
imp 11367 89
imp 237 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
imp 5847 3402
imp 11383 89
imp 11384 89
imp 253 11385
imp 11386 89
imp 11387 89
imp 237 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
* 4310 260
+ 283 11403
= 11404 9761
= 10131 2075
imp 11406 89
imp 11405 11407
imp 11408 89
imp 10775 11409
imp 11402 11410
imp 11382 11411
imp 11358 11412
imp 3428 11413
all 11414
= 5526 5947
imp 3361 3642
all 11417
all 11418
all 11419
imp 11420 5875
imp 11421 89
imp 11422 89
imp 253 11423
imp 11424 89
imp 11425 89
imp 237 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 3453 4220
imp 11441 89
imp 11442 89
imp 5952 11443
imp 11444 89
imp 11445 89
imp 253 11446
imp 11447 89
imp 11448 89
imp 237 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
* 4550 17
+ 260 11464
= 11465 9638
+ 283 2324
= 11467 3094
imp 11468 89
imp 11466 11469
imp 11470 89
imp 10884 11471
imp 11463 11472
imp 11440 11473
imp 11416 11474
imp 3618 11475
all 11476
all 11477
+ 894 1236
= 11479 6065
imp 3432 3892
all 11481
all 11482
all 11483
imp 11484 5980
imp 11485 89
imp 11486 89
imp 253 11487
imp 11488 89
imp 11489 89
imp 237 11490
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
* 1399 1
* 11505 17
+ 267 11506
= 11507 1365
+ 260 2324
= 11509 391
imp 11510 89
imp 11508 11511
imp 11512 89
imp 10983 11513
imp 9341 11514
imp 11504 11515
imp 11480 11516
imp 3849 11517
all 11518
all 11519
all 11520
+ 1236 1234
= 11522 2006
imp 3622 4131
all 11524
all 11525
all 11526
= 1903 3665
imp 11528 89
all 11529
imp 11530 89
+ 3670 293
= 17 11532
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
imp 11531 11537
imp 11538 89
imp 11539 89
imp 6082 11540
imp 11541 89
imp 11542 89
imp 11527 11543
imp 11544 89
imp 11545 89
imp 253 11546
imp 11547 89
imp 11548 89
imp 237 11549
imp 11550 89
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
all 11558
imp 11559 89
imp 11560 89
all 11561
imp 11562 89
= 255 4244
imp 11564 89
all 11565
imp 11566 89
imp 11567 4131
all 11568
all 11569
all 11570
s 3545
* 11572 117
s 11573
= 939 11574
imp 11575 89
all 11576
imp 11577 89
* 1 11574
+ 11579 260
= 132 11580
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
imp 11578 11585
imp 11586 89
* 11572 5
s 11588
= 956 11589
imp 11590 89
all 11591
imp 11592 89
* 1 11589
+ 11594 283
= 17 11595
imp 11596 89
all 11597
imp 11598 89
imp 11599 89
imp 11593 11600
imp 11601 89
imp 11602 89
imp 11587 11603
imp 11604 89
imp 11605 89
imp 11571 11606
imp 11607 89
imp 11608 89
imp 253 11609
imp 11610 89
imp 11611 89
imp 237 11612
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
* 1622 1
* 11627 17
+ 295 11628
= 11629 1365
imp 11630 2327
imp 11631 89
imp 11626 11632
imp 6195 11633
imp 11563 11634
imp 11523 11635
imp 4088 11636
all 11637
all 11638
all 11639
all 11640
+ 1234 1399
= 11642 3301
imp 3853 4371
all 11644
all 11645
all 11646
= 1886 3900
imp 11648 89
all 11649
imp 11650 89
+ 3905 889
= 132 11652
imp 11653 89
all 11654
imp 11655 89
imp 11656 89
imp 11651 11657
imp 11658 89
imp 11659 8028
imp 11660 89
imp 11661 89
imp 11647 11662
imp 11663 89
imp 11664 89
imp 253 11665
imp 11666 89
imp 11667 89
imp 237 11668
imp 11669 89
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
= 255 4484
imp 11683 89
all 11684
imp 11685 89
imp 11686 4371
all 11687
all 11688
all 11689
s 3766
* 11691 117
s 11692
= 939 11693
imp 11694 89
all 11695
imp 11696 89
* 1 11693
+ 11698 260
= 132 11699
imp 11700 89
all 11701
imp 11702 89
imp 11703 89
imp 11697 11704
imp 11705 89
* 11691 5
s 11707
= 956 11708
imp 11709 89
all 11710
imp 11711 89
* 1 11708
+ 11713 283
= 17 11714
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
imp 11712 11719
imp 11720 89
imp 11721 89
imp 11706 11722
imp 11723 89
imp 11724 89
imp 11690 11725
imp 11726 89
imp 11727 89
imp 253 11728
imp 11729 89
imp 11730 89
imp 237 11731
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
imp 11742 89
all 11743
imp 11744 89
* 1620 1
* 11746 17
+ 283 11747
= 11748 1365
imp 11749 2327
imp 11750 89
imp 11745 11751
imp 6305 11752
imp 11682 11753
imp 11643 11754
imp 4328 11755
all 11756
all 11757
all 11758
all 11759
all 11760
+ 260 1622
= 11762 3555
imp 8535 2184
imp 11764 89
imp 11765 89
imp 253 11766
imp 11767 89
imp 11768 89
imp 237 11769
imp 11770 89
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
all 11781
imp 11782 89
= 255 4724
imp 11784 89
all 11785
imp 11786 89
imp 11787 4612
all 11788
all 11789
all 11790
s 4005
* 11792 117
s 11793
= 939 11794
imp 11795 89
all 11796
imp 11797 89
* 1 11794
+ 11799 260
= 132 11800
imp 11801 89
all 11802
imp 11803 89
imp 11804 89
imp 11798 11805
imp 11806 89
* 11792 5
s 11808
= 956 11809
imp 11810 89
all 11811
imp 11812 89
* 1 11809
+ 11814 283
= 17 11815
imp 11816 89
all 11817
imp 11818 89
imp 11819 89
imp 11813 11820
imp 11821 89
imp 11822 89
imp 11807 11823
imp 11824 89
imp 11825 89
imp 11791 11826
imp 11827 89
imp 11828 89
imp 253 11829
imp 11830 89
imp 11831 89
imp 237 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
all 11838
imp 11839 89
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
all 11844
imp 11845 89
* 2114 1
* 11847 17
+ 283 11848
= 11849 1365
imp 11850 2327
imp 11851 89
imp 11846 11852
imp 6416 11853
imp 11783 11854
imp 11763 11855
imp 4569 11856
all 11857
all 11858
all 11859
all 11860
all 11861
all 11862
= 2112 3776
imp 4906 2184
imp 11865 89
imp 11866 89
imp 253 11867
imp 11868 89
imp 11869 89
imp 237 11870
imp 11871 89
imp 11872 89
all 11873
imp 11874 89
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
all 11879
imp 11880 89
imp 11881 89
all 11882
imp 11883 89
imp 1881 4843
all 11885
all 11886
all 11887
imp 11888 2236
imp 11889 89
imp 11890 89
imp 253 11891
imp 11892 89
imp 11893 89
imp 237 11894
imp 11895 89
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
= 255 4927
imp 11909 89
all 11910
imp 11911 89
imp 11912 4843
all 11913
all 11914
all 11915
s 4244
* 11917 117
s 11918
= 939 11919
imp 11920 89
all 11921
imp 11922 89
* 1 11919
+ 11924 260
= 132 11925
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
imp 11923 11930
imp 11931 89
* 11917 5
s 11933
= 956 11934
imp 11935 89
all 11936
imp 11937 89
* 1 11934
+ 11939 283
= 17 11940
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
imp 11938 11945
imp 11946 89
imp 11947 89
imp 11932 11948
imp 11949 89
imp 11950 89
imp 11916 11951
imp 11952 89
imp 11953 89
imp 253 11954
imp 11955 89
imp 11956 89
imp 237 11957
imp 11958 89
imp 11959 89
all 11960
imp 11961 89
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
all 11969
imp 11970 89
* 2634 1
* 11972 17
+ 283 11973
= 11974 1365
imp 11975 2327
imp 11976 89
imp 11971 11977
imp 11908 11978
imp 11884 11979
imp 11864 11980
imp 4800 11981
all 11982
all 11983
all 11984
all 11985
all 11986
all 11987
all 11988
imp 5072 2184
imp 11990 89
imp 11991 89
imp 253 11992
imp 11993 89
imp 11994 89
imp 237 11995
imp 11996 89
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
all 12007
imp 12008 89
imp 2260 5044
all 12010
all 12011
all 12012
imp 12013 2299
imp 12014 89
imp 12015 89
imp 253 12016
imp 12017 89
imp 12018 89
imp 237 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
* 2885 1
* 12034 17
+ 283 12035
= 12036 1365
imp 12037 2327
imp 12038 89
imp 12033 12039
imp 6643 12040
imp 12009 12041
imp 2113 12042
imp 5005 12043
all 12044
all 12045
all 12046
all 12047
all 12048
all 12049
all 12050
all 12051
= 5128 2110
+ 5131 2116
s 12054
+ 12055 1
= 12056 302
imp 12057 89
all 12058
imp 12059 89
+ 307 12054
= 267 12061
imp 12062 89
all 12063
imp 12064 89
imp 12065 89
imp 12060 12066
imp 12067 89
imp 12068 5163
imp 12069 89
imp 292 12070
imp 276 12071
imp 1946 12072
all 12073
all 12074
all 12075
imp 12076 2184
imp 12077 89
imp 12078 89
imp 253 12079
imp 12080 89
imp 12081 89
imp 237 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
all 12091
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
imp 1881 12072
all 12097
all 12098
all 12099
imp 12100 2236
imp 12101 89
imp 12102 89
imp 253 12103
imp 12104 89
imp 12105 89
imp 237 12106
imp 12107 89
imp 12108 89
all 12109
imp 12110 89
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
imp 2260 12072
all 12121
all 12122
all 12123
imp 12124 2299
imp 12125 89
imp 12126 89
imp 253 12127
imp 12128 89
imp 12129 89
imp 237 12130
imp 12131 89
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
all 12139
imp 12140 89
imp 12141 89
all 12142
imp 12143 89
imp 12144 2329
imp 12120 12145
imp 12096 12146
imp 2113 12147
imp 12053 12148
all 12149
all 12150
all 12151
all 12152
all 12153
all 12154
all 12155
all 12156
all 12157
spec 2344 894 2866
spec 12158 896 12159
spec 12052 8741 12160
spec 11989 293 12161
spec 11863 295 12162
spec 11761 117 12163
spec 11641 17 12164
spec 11521 283 12165
spec 11478 132 12166
spec 11415 5 12167
spec 11357 1 12168
mp 7270 12169 2866
mp 11242 12170 2866
mp 11241 12171 2866
mp 11217 12172 2866
mp 10311 12173 2866
mp 11192 2866 2866
intro 12175
intro 12176
mp 11197 12174 12177
intro 12178
dne 12179
subst 11191 11144 10165 12180 11181
refl 10165
law 12182
subst 11190 10165 11144 12181 12183
subst 11189 11144 10165 12184 11185
subst 11143 11145 11141 11188 12185
+ 5 51
* 12187 283
* 1359 260
= 12189 1
* 5481 283
+ 51 17
* 12192 260
= 12193 1
+ 283 10165
spec 5784 10165 5785
* 51 283
+ 12197 10165
* 51 260
+ 12199 10169
+ 1 10169
= 12200 12201
spec 56 283 2866
refl 12198
law 12204
subst 12202 12197 283 12203 12205
* 12192 1
+ 55 70
= 12207 12208
spec 5485 5 5486
spec 12209 283 12210
subst 12194 12198 12195 12206 12211
subst 12194 12195 11140 12196 12212
= 12189 1337
= 25 42
spec 15 5 2866
spec 12215 51 12216
refl 12188
law 12218
subst 12214 12187 5481 12217 12219
subst 12190 12191 11140 12213 12220
* 10654 5
= 2320 12222
imp 12223 89
all 12224
imp 12225 89
imp 10658 12226
spec 10525 12187 10526
spec 12227 283 12228
mp 10532 2866 2866
intro 12230
intro 12231
mp 10534 11130 12232
intro 12233
dne 12234
mp 10532 12229 12235
subst 10426 12188 11140 12221 12236
subst 10426 11140 11141 12186 12237
mp 10435 11139 12238
mp 10422 10429 12239
mp 10418 2866 12240
intro 12241
gen 12242
mp 10313 2866 12243
intro 12244
dne 12245
mp 10409 2866 12246
intro 12247
gen 12248
mp 10316 10399 12249
intro 12250
dne 12251
intro 12252
intro 12253
intro 12254
intro 12255
intro 12256
gen 12257
gen 12258
gen 12259
gen 12260
gen 12261
gen 12262
gen 12263
gen 12264
gen 12265
gen 12266
gen 12267
mp 2459 10248 12268
intro 12269
* 1085 117
+ 260 12271
* 1 132
= 12272 12273
* 293 132
* 12275 17
+ 1754 12276
= 1 17
= 5 12277
* 132 117
+ 9521 12280
= 1 12281
imp 12282 89
imp 12279 12283
= 255 11642
imp 12285 89
all 12286
imp 12287 89
imp 12288 2152
all 12289
all 12290
all 12291
s 5526
* 12293 117
s 12294
= 939 12295
imp 12296 89
all 12297
imp 12298 89
* 1 12295
+ 12300 260
= 132 12301
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
imp 12299 12306
imp 12307 89
* 12293 5
s 12309
= 956 12310
imp 12311 89
all 12312
imp 12313 89
* 1 12310
+ 12315 283
= 17 12316
imp 12317 89
all 12318
imp 12319 89
imp 12320 89
imp 12314 12321
imp 12322 89
imp 12323 89
imp 12308 12324
imp 12325 89
imp 12326 89
imp 12292 12327
imp 12328 89
imp 12329 89
imp 253 12330
imp 12331 89
imp 12332 89
imp 237 12333
imp 12334 89
imp 12335 89
all 12336
imp 12337 89
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
all 12342
imp 12343 89
imp 12344 89
all 12345
imp 12346 89
= 1903 2267
imp 12348 89
all 12349
imp 12350 89
+ 2272 293
= 132 12352
imp 12353 89
all 12354
imp 12355 89
imp 12356 89
imp 12351 12357
imp 12358 89
= 1443 2282
imp 12360 89
all 12361
imp 12362 89
+ 2287 295
= 17 12364
imp 12365 89
all 12366
imp 12367 89
imp 12368 89
imp 12363 12369
imp 12370 89
imp 12371 89
imp 12359 12372
imp 12373 89
imp 12374 89
imp 2735 12375
imp 12376 89
imp 12377 89
imp 253 12378
imp 12379 89
imp 12380 89
imp 237 12381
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
imp 12392 89
all 12393
imp 12394 89
+ 1399 1622
= 255 12396
imp 12397 89
all 12398
imp 12399 89
imp 12400 2672
all 12401
all 12402
all 12403
s 11479
* 12405 117
s 12406
= 1459 12407
imp 12408 89
all 12409
imp 12410 89
* 1 12407
+ 12412 267
= 132 12413
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
imp 12411 12418
imp 12419 89
* 12405 5
s 12421
= 956 12422
imp 12423 89
all 12424
imp 12425 89
* 1 12422
+ 12427 283
= 17 12428
imp 12429 89
all 12430
imp 12431 89
imp 12432 89
imp 12426 12433
imp 12434 89
imp 12435 89
imp 12420 12436
imp 12437 89
imp 12438 89
imp 12404 12439
imp 12440 89
imp 12441 89
imp 253 12442
imp 12443 89
imp 12444 89
imp 237 12445
imp 12446 89
imp 12447 89
all 12448
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
* 260 132
* 889 283
* 12461 117
+ 12460 12462
= 17 12463
* 283 132
+ 1749 12465
= 1 12466
imp 12467 89
imp 12464 12468
imp 12469 89
imp 12459 12470
imp 12395 12471
+ 1622 1620
= 255 12473
imp 12474 89
all 12475
imp 12476 89
imp 12477 7069
all 12478
all 12479
all 12480
s 11522
* 12482 117
s 12483
= 939 12484
imp 12485 89
all 12486
imp 12487 89
* 1 12484
+ 12489 260
= 132 12490
imp 12491 89
all 12492
imp 12493 89
imp 12494 89
imp 12488 12495
imp 12496 89
* 12482 5
s 12498
= 956 12499
imp 12500 89
all 12501
imp 12502 89
* 1 12499
+ 12504 283
= 17 12505
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
imp 12503 12510
imp 12511 89
imp 12512 89
imp 12497 12513
imp 12514 89
imp 12515 89
imp 12481 12516
imp 12517 89
imp 12518 89
imp 253 12519
imp 12520 89
imp 12521 89
imp 237 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
all 12531
imp 12532 89
imp 12533 89
all 12534
imp 12535 89
* 267 283
* 896 260
* 12538 132
+ 12537 12539
= 5 12540
* 267 132
* 260 283
+ 12542 12543
= 1 12544
imp 12545 89
imp 12541 12546
imp 12547 89
imp 12536 12548
imp 11217 12549
all 12550
imp 11307 3742
imp 12552 89
imp 12553 89
imp 5793 12554
imp 12555 89
imp 12556 89
imp 253 12557
imp 12558 89
imp 12559 89
imp 237 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
all 12572
imp 12573 89
+ 1620 2114
= 255 12575
imp 12576 89
all 12577
imp 12578 89
imp 12579 2922
all 12580
all 12581
all 12582
s 11642
* 12584 117
s 12585
= 939 12586
imp 12587 89
all 12588
imp 12589 89
* 1 12586
+ 12591 260
= 132 12592
imp 12593 89
all 12594
imp 12595 89
imp 12596 89
imp 12590 12597
imp 12598 89
* 12584 5
s 12600
= 956 12601
imp 12602 89
all 12603
imp 12604 89
* 1 12601
+ 12606 283
= 17 12607
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
imp 12605 12612
imp 12613 89
imp 12614 89
imp 12599 12615
imp 12616 89
imp 12617 89
imp 12583 12618
imp 12619 89
imp 12620 89
imp 253 12621
imp 12622 89
imp 12623 89
imp 237 12624
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
all 12630
imp 12631 89
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
all 12636
imp 12637 89
* 295 260
* 894 267
* 12640 17
+ 12639 12641
= 5 12642
* 267 260
+ 9610 12644
= 1 12645
imp 12646 89
imp 12643 12647
imp 12648 89
imp 12638 12649
imp 12574 12650
all 12651
all 12652
= 1443 3369
imp 12654 89
all 12655
imp 12656 89
+ 3374 295
= 132 12658
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
imp 12657 12663
imp 12664 89
imp 12665 3981
imp 12666 89
imp 12667 89
imp 5847 12668
imp 12669 89
imp 12670 89
imp 253 12671
imp 12672 89
imp 12673 89
imp 237 12674
imp 12675 89
imp 12676 89
all 12677
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
all 12686
imp 12687 89
+ 2114 2634
= 255 12689
imp 12690 89
all 12691
imp 12692 89
imp 12693 2990
all 12694
all 12695
all 12696
s 12396
* 12698 117
s 12699
= 939 12700
imp 12701 89
all 12702
imp 12703 89
* 1 12700
+ 12705 260
= 132 12706
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
imp 12704 12711
imp 12712 89
* 12698 5
s 12714
= 956 12715
imp 12716 89
all 12717
imp 12718 89
* 1 12715
+ 12720 283
= 17 12721
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
imp 12719 12726
imp 12727 89
imp 12728 89
imp 12713 12729
imp 12730 89
imp 12731 89
imp 12697 12732
imp 12733 89
imp 12734 89
imp 253 12735
imp 12736 89
imp 12737 89
imp 237 12738
imp 12739 89
imp 12740 89
all 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
* 293 117
* 1236 295
* 12754 17
+ 12753 12755
= 5 12756
* 293 17
+ 12758 9616
= 1 12759
imp 12760 89
imp 12757 12761
imp 12762 89
imp 12752 12763
imp 12688 12764
all 12765
all 12766
all 12767
imp 1233 3642
all 12769
all 12770
all 12771
imp 12772 1585
imp 12773 89
imp 12774 89
imp 253 12775
imp 12776 89
imp 12777 89
imp 237 12778
imp 12779 89
imp 12780 89
all 12781
imp 12782 89
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
all 12787
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
+ 2634 894
= 255 12793
imp 12794 89
all 12795
imp 12796 89
imp 12797 3642
all 12798
all 12799
all 12800
+ 1622 293
s 12802
* 12803 117
s 12804
= 939 12805
imp 12806 89
all 12807
imp 12808 89
* 1 12805
+ 12810 260
= 132 12811
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
imp 12809 12816
imp 12817 89
* 12803 5
s 12819
= 956 12820
imp 12821 89
all 12822
imp 12823 89
* 1 12820
+ 12825 283
= 17 12826
imp 12827 89
all 12828
imp 12829 89
imp 12830 89
imp 12824 12831
imp 12832 89
imp 12833 89
imp 12818 12834
imp 12835 89
imp 12836 89
imp 12801 12837
imp 12838 89
imp 12839 89
imp 253 12840
imp 12841 89
imp 12842 89
imp 237 12843
imp 12844 89
imp 12845 89
all 12846
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
* 889 117
* 1234 293
* 12859 17
+ 12858 12860
= 5 12861
* 889 17
+ 12863 12753
= 1 12864
imp 12865 89
imp 12862 12866
imp 12867 89
imp 12857 12868
imp 12792 12869
all 12870
all 12871
all 12872
all 12873
= 3383 1889
imp 12875 89
all 12876
imp 12877 89
+ 1894 896
= 132 12879
imp 12880 89
all 12881
imp 12882 89
imp 12883 89
imp 12878 12884
imp 12885 89
imp 12886 2812
imp 12887 89
imp 12888 89
imp 2787 12889
imp 12890 89
imp 12891 89
imp 253 12892
imp 12893 89
imp 12894 89
imp 237 12895
imp 12896 89
imp 12897 89
all 12898
imp 12899 89
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 1233 3892
all 12910
all 12911
all 12912
imp 12913 1585
imp 12914 89
imp 12915 89
imp 253 12916
imp 12917 89
imp 12918 89
imp 237 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
all 12925
imp 12926 89
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
+ 2885 894
= 255 12934
imp 12935 89
all 12936
imp 12937 89
imp 12938 3892
all 12939
all 12940
all 12941
+ 1620 293
s 12943
* 12944 117
s 12945
= 939 12946
imp 12947 89
all 12948
imp 12949 89
* 1 12946
+ 12951 260
= 132 12952
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
imp 12950 12957
imp 12958 89
* 12944 5
s 12960
= 956 12961
imp 12962 89
all 12963
imp 12964 89
* 1 12961
+ 12966 283
= 17 12967
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
imp 12965 12972
imp 12973 89
imp 12974 89
imp 12959 12975
imp 12976 89
imp 12977 89
imp 12942 12978
imp 12979 89
imp 12980 89
imp 253 12981
imp 12982 89
imp 12983 89
imp 237 12984
imp 12985 89
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
all 12996
imp 12997 89
* 896 117
* 1399 283
* 13000 17
+ 12999 13001
= 5 13002
* 896 17
+ 13004 1754
= 1 13005
imp 13006 89
imp 13003 13007
imp 13008 89
imp 12998 13009
imp 12933 13010
all 13011
all 13012
all 13013
all 13014
all 13015
imp 12909 13016
imp 11221 2299
imp 13018 89
imp 13019 89
imp 253 13020
imp 13021 89
imp 13022 89
imp 237 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
+ 2883 894
= 255 13038
imp 13039 89
all 13040
imp 13041 89
imp 13042 4131
all 13043
all 13044
all 13045
+ 2114 293
s 13047
* 13048 117
s 13049
= 939 13050
imp 13051 89
all 13052
imp 13053 89
* 1 13050
+ 13055 260
= 132 13056
imp 13057 89
all 13058
imp 13059 89
imp 13060 89
imp 13054 13061
imp 13062 89
* 13048 5
s 13064
= 956 13065
imp 13066 89
all 13067
imp 13068 89
* 1 13065
+ 13070 283
= 17 13071
imp 13072 89
all 13073
imp 13074 89
imp 13075 89
imp 13069 13076
imp 13077 89
imp 13078 89
imp 13063 13079
imp 13080 89
imp 13081 89
imp 13046 13082
imp 13083 89
imp 13084 89
imp 253 13085
imp 13086 89
imp 13087 89
imp 237 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
* 1622 283
* 13103 17
+ 1749 13104
= 5 13105
imp 13106 1757
imp 13107 89
imp 13102 13108
imp 11013 13109
all 13110
all 13111
all 13112
all 13113
all 13114
imp 13037 13115
all 13116
imp 1233 4371
all 13118
all 13119
all 13120
imp 13121 1585
imp 13122 89
imp 13123 89
imp 253 13124
imp 13125 89
imp 13126 89
imp 237 13127
imp 13128 89
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
all 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
imp 1688 4371
all 13142
all 13143
all 13144
imp 13145 1728
imp 13146 89
imp 13147 89
imp 253 13148
imp 13149 89
imp 13150 89
imp 237 13151
imp 13152 89
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
all 13163
imp 13164 89
* 1620 283
* 13166 17
+ 1749 13167
= 5 13168
imp 13169 1757
imp 13170 89
imp 13165 13171
imp 13141 13172
all 13173
all 13174
all 13175
all 13176
all 13177
imp 10340 13178
all 13179
all 13180
+ 4575 1623
s 13182
+ 13183 1
= 13184 302
imp 13185 89
all 13186
imp 13187 89
+ 307 13182
= 267 13189
imp 13190 89
all 13191
imp 13192 89
imp 13193 89
imp 13188 13194
imp 13195 89
imp 13196 4608
imp 13197 89
imp 292 13198
imp 276 13199
imp 1233 13200
all 13201
all 13202
all 13203
imp 13204 1585
imp 13205 89
imp 13206 89
imp 253 13207
imp 13208 89
imp 13209 89
imp 237 13210
imp 13211 89
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
imp 1688 13200
all 13225
all 13226
all 13227
imp 13228 1728
imp 13229 89
imp 13230 89
imp 253 13231
imp 13232 89
imp 13233 89
imp 237 13234
imp 13235 89
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
imp 13248 1759
imp 13224 13249
all 13250
all 13251
all 13252
all 13253
all 13254
imp 10389 13255
all 13256
all 13257
all 13258
spec 1771 889 2866
spec 13259 293 13260
spec 13181 260 13261
spec 13117 283 13262
spec 13017 132 13263
mp 2204 13264 2866
spec 12874 267 13265
spec 12768 117 13266
spec 12653 17 13267
spec 12551 5 13268
spec 12472 1 13269
mp 2256 13270 2866
imp 5268 2672
all 13272
all 13273
all 13274
= 1459 5274
imp 13276 89
all 13277
imp 13278 89
+ 5279 267
= 132 13280
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
imp 13279 13285
imp 13286 89
= 939 5289
imp 13288 89
all 13289
imp 13290 89
+ 5294 260
= 17 13292
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
imp 13291 13297
imp 13298 89
imp 13299 89
imp 13287 13300
imp 13301 89
imp 13302 89
imp 13275 13303
imp 13304 89
imp 13305 89
imp 253 13306
imp 13307 89
imp 13308 89
imp 237 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
all 13321
imp 13322 89
= 1 2625
refl 2112
law 13325
subst 13324 2112 295 2866 13326
subst 13323 295 2112 13327 2866
mp 12347 13271 13328
mp 12279 2866 2866
intro 13330
intro 13331
mp 12284 13329 13332
intro 13333
dne 13334
refl 5
law 13336
subst 12278 5 12277 13335 13337
* 3127 117
+ 260 13339
* 12463 132
= 13340 13341
= 1 5
mp 12282 2866 2866
intro 13344
intro 13345
mp 12284 13329 13346
intro 13347
dne 13348
refl 1
law 13350
subst 13343 1 12281 13349 13351
* 889 12466
* 13353 117
+ 260 13354
= 13355 1
* 293 283
* 13357 17
* 13358 17
+ 283 13359
* 12275 117
* 13361 17
+ 13360 13362
* 12277 117
* 889 260
* 13365 117
* 13366 117
+ 260 13367
* 12461 132
* 13369 117
+ 13368 13370
= 13371 1
* 283 1358
* 12276 117
+ 13373 13374
* 132 132
* 260 13376
* 12462 132
+ 13377 13378
= 13379 1
* 117 9822
* 17 13381
* 117 283
* 117 13383
+ 13382 13384
= 1 13341
= 13341 1
* 17 9822
+ 13388 13383
* 13389 117
* 283 889
* 117 13391
* 132 260
+ 13392 13393
* 13394 132
= 13395 1
* 13388 117
* 13383 117
+ 13397 13398
* 13392 132
* 13393 132
+ 13400 13401
= 13402 1
+ 13382 13398
* 132 13391
* 117 13405
+ 13406 13401
+ 13406 1
= 13407 13408
= 13401 1
* 117 1754
* 132 12460
= 13412 1523
spec 10114 117 10115
refl 13411
law 13415
subst 13413 1754 13383 13414 13416
* 13393 1
* 132 9509
= 13418 13419
* 2460 1
* 283 59
= 13421 13422
all 13423
spec 86 117 2866
spec 13424 283 13425
spec 13420 117 13426
subst 13410 13411 13384 13417 13427
refl 13404
law 13429
subst 13409 13398 13384 13428 13430
+ 1 13401
= 13402 13432
= 13400 1
* 9822 117
* 17 13435
* 13391 132
* 117 13437
= 13438 391
= 13437 1
* 132 9784
* 132 889
* 283 13442
= 13443 1
* 117 132
* 13445 293
* 132 283
* 13447 1
* 132 1334
= 13448 13449
spec 13424 132 13425
spec 13450 293 13451
* 12280 293
* 12465 889
= 13454 8835
= 1334 10090
spec 66 132 2866
spec 13456 117 13457
refl 13453
law 13459
subst 13455 12280 13445 13458 13460
= 1 13454
* 12465 1
* 283 1523
= 13463 13464
* 9507 1
* 260 59
= 13466 13467
all 13468
spec 86 132 2866
spec 13469 117 13470
spec 13465 293 13471
subst 13462 13453 13441 13472 13460
subst 13444 13453 13446 13461 13473
subst 13444 13446 13381 13452 13474
* 132 12753
* 889 132
* 283 13477
= 13478 1334
= 3127 8835
spec 66 293 2866
spec 13480 117 13481
refl 13476
law 13483
subst 13479 12753 9784 13482 13484
* 13391 1
* 283 3127
= 13486 13487
spec 13469 293 13470
spec 13488 117 13489
subst 13440 13476 13441 13485 13490
subst 13440 13441 13381 13475 13491
refl 13436
law 13493
subst 13439 13435 13381 13492 13494
* 13392 1
* 117 13486
= 13496 13497
* 2507 1
* 132 59
= 13499 13500
all 13501
spec 86 17 2866
spec 13502 9822 13503
spec 13498 117 13504
subst 13434 13436 13382 13495 13505
refl 13399
law 13507
subst 13433 13397 13382 13506 13508
subst 13403 13404 13385 13431 13509
* 13394 1
+ 13496 13418
= 13511 13512
* 260 896
* 132 13514
+ 13515 5
* 13516 1
* 13515 1
+ 13518 59
= 13517 13519
all 13520
spec 80 13388 2866
spec 13521 13383 13522
spec 13513 117 13523
subst 13396 13399 13385 13510 13524
= 13341 12273
= 12463 1
+ 13383 13388
+ 13393 1
+ 1 13393
= 13529 13530
spec 15 13383 2866
spec 13531 13388 13532
+ 13383 12276
+ 13393 12462
= 13535 13529
= 12462 1
* 9822 17
* 13391 117
= 13539 1
* 132 294
* 117 889
* 283 13542
= 13543 1
* 17 132
* 13545 293
* 13383 1
* 117 1334
= 13547 13548
spec 13502 132 13503
spec 13549 293 13550
* 151 293
* 1754 889
= 13553 8835
spec 13456 17 13457
refl 13552
law 13556
subst 13554 151 13545 13555 13557
= 1 13553
* 1754 1
* 283 391
= 13560 13561
spec 13469 17 13470
spec 13562 293 13563
subst 13559 13552 13541 13564 13557
subst 13544 13552 13546 13558 13565
subst 13544 13546 13388 13551 13566
* 132 12758
* 283 12858
= 13569 1334
spec 13480 17 13481
refl 13568
law 13572
subst 13570 12758 294 13571 13573
spec 13488 17 13489
subst 13540 13568 13541 13574 13575
subst 13540 13541 13388 13567 13576
= 12462 1368
spec 13480 132 13481
refl 12276
law 13580
subst 13578 12275 9822 13579 13581
subst 13537 13538 13388 13577 13582
refl 13534
law 13584
subst 13536 12276 13388 13583 13585
+ 1 12462
= 12463 13587
refl 12277
law 13589
subst 13588 1754 13383 13414 13590
subst 13527 13534 13528 13586 13591
subst 13527 13528 13389 13533 13592
refl 13364
law 13594
subst 13526 12277 13389 13593 13595
subst 13387 13390 13385 13525 13596
subst 13386 13364 13385 13597 13595
+ 13384 13382
* 132 13393
+ 13600 1
+ 1 13600
= 13601 13602
spec 15 13384 2866
spec 13603 13382 13604
+ 13384 13374
+ 13600 13378
= 13607 13601
= 13378 1
= 13378 12273
refl 13374
law 13611
subst 13610 12276 13388 13583 13612
subst 13609 13397 13382 13506 13613
refl 13606
law 13615
subst 13608 13374 13382 13614 13616
+ 1 13378
= 13379 13618
= 13377 1
* 1754 117
* 12460 132
= 13622 12273
refl 13621
law 13624
subst 13623 1754 13383 13414 13625
= 1 13622
* 12460 1
* 260 1523
= 13628 13629
* 2073 1
* 267 59
= 13631 13632
all 13633
spec 86 283 2866
spec 13634 117 13635
spec 13630 117 13636
subst 13627 13621 13373 13637 13625
subst 13620 13621 13398 13626 13638
subst 13620 13398 13411 13427 13639
subst 13620 13411 13384 13417 13640
refl 13375
law 13642
subst 13619 13373 13384 13641 13643
subst 13380 13606 13599 13617 13644
subst 13380 13599 13385 13605 13645
subst 13380 13385 13364 13598 13646
+ 9509 13378
= 13371 13648
* 17 17
* 293 13650
+ 13651 51
= 1 13376
imp 12359 2296
imp 13654 89
imp 13655 89
imp 2735 13656
imp 13657 89
imp 13658 89
imp 253 13659
imp 13660 89
imp 13661 89
imp 237 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
all 13668
imp 13669 89
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
all 13674
imp 13675 89
* 889 1361
+ 13677 51
= 13376 13678
imp 13676 13679
= 939 2679
imp 13681 89
all 13682
imp 13683 89
+ 2684 260
= 132 13685
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
imp 13684 13690
imp 13691 89
imp 13692 5908
imp 13693 89
imp 13694 89
imp 8968 13695
imp 13696 89
imp 13697 89
imp 253 13698
imp 13699 89
imp 13700 89
imp 237 13701
imp 13702 89
imp 13703 89
all 13704
imp 13705 89
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
all 13713
imp 13714 89
* 896 1361
+ 13716 51
= 491 13717
imp 13715 13718
all 13719
* 894 1361
+ 13721 51
= 491 13722
imp 10340 13723
all 13724
all 13725
= 2622 1380
imp 10389 1384
all 13728
all 13729
all 13730
imp 13727 13731
spec 1390 889 2866
spec 13732 293 13733
mp 2111 13734 2866
spec 13726 267 13735
spec 13720 117 13736
spec 13680 17 13737
mp 2256 13738 2866
refl 1358
law 13740
subst 13653 1358 13652 13739 13741
* 17 1026
* 17 13743
+ 13382 283
+ 13744 13745
* 283 13652
+ 13747 13374
* 889 1358
+ 13749 51
* 260 13750
+ 13751 13378
= 1 13752
= 13752 1
+ 13744 283
+ 13755 13382
* 260 889
* 117 13757
* 117 13758
+ 13759 260
+ 13760 13406
= 13761 1
+ 283 13382
+ 13744 13763
+ 260 13406
+ 13759 13765
+ 13759 1
= 13766 13767
spec 5784 13382 5785
refl 13764
law 13770
subst 13768 13763 13745 13769 13771
+ 13760 1
+ 13759 5782
= 13773 13774
* 267 896
* 132 13776
* 132 13777
+ 13778 5
+ 13779 1
+ 13778 8
= 13780 13781
all 13782
spec 23 13744 2866
spec 13783 283 13784
spec 13775 13382 13785
subst 13762 13764 13746 13772 13786
+ 13755 13374
+ 13760 13378
= 13789 13773
refl 13788
law 13791
subst 13790 13374 13382 13614 13792
= 13752 13618
= 13751 1
* 17 294
+ 51 13796
* 283 13797
* 117 13542
+ 51 13799
* 260 13800
= 13801 1
+ 283 13744
spec 5784 13744 5785
* 283 51
* 283 13796
+ 13805 13806
* 260 51
* 260 13799
+ 13808 13809
= 13810 1
+ 283 13806
+ 260 13809
= 13813 5782
= 13809 1
* 283 294
* 17 13816
* 260 13542
* 117 13818
= 13819 391
= 13818 1
* 11347 293
* 117 260
* 13823 1
* 117 9509
= 13824 13825
spec 13502 283 13503
spec 13826 293 13827
* 9521 293
* 1749 889
= 13830 8835
spec 10114 17 10115
refl 13829
law 13833
subst 13831 9521 11347 13832 13834
= 1 13830
* 1749 1
* 260 391
= 13837 13838
spec 13634 17 13635
spec 13839 293 13840
subst 13836 13829 13816 13841 13834
subst 13821 13829 13822 13835 13842
subst 13821 13822 13743 13828 13843
refl 13817
law 13845
subst 13820 13816 13743 13844 13846
* 11347 294
spec 13826 294 13827
* 9521 294
* 1749 13542
* 1 13542
= 13851 13852
refl 13850
law 13854
subst 13853 9521 11347 13832 13855
= 1 13851
spec 13839 294 13840
subst 13857 13850 13806 13858 13855
subst 13815 13850 13848 13856 13859
subst 13815 13848 13817 13849 13860
subst 13815 13817 13744 13847 13861
refl 13812
law 13863
subst 13814 13806 13744 13862 13864
+ 1 13809
= 13810 13866
spec 53 283 2866
refl 13807
law 13869
subst 13867 13805 283 13868 13870
subst 13811 13812 13803 13865 13871
* 260 238
+ 13808 9509
= 13873 13874
* 267 8
+ 2073 2075
= 13876 13877
all 13878
spec 74 283 2866
spec 13879 51 13880
spec 13875 13796 13881
subst 13802 13807 13803 13872 13882
subst 13802 13803 13755 13804 13883
= 13751 9509
= 13750 1
+ 13796 51
+ 13799 1
+ 1 13799
= 13888 13889
spec 15 13796 2866
spec 13890 51 13891
= 13750 1380
= 13749 1
* 17 12758
* 117 12858
= 13896 391
refl 13895
law 13898
subst 13897 12758 294 13571 13899
* 294 17
* 13542 1
* 117 3127
= 13902 13903
spec 13502 293 13503
spec 13904 17 13905
* 12758 17
* 12858 117
= 13908 1368
refl 13907
law 13910
subst 13909 12758 294 13571 13911
= 1 13908
* 12858 1
* 889 391
= 13914 13915
* 897 1
* 896 59
= 13917 13918
all 13919
spec 86 293 2866
spec 13920 17 13921
spec 13916 17 13922
subst 13913 13907 13651 13923 13911
subst 13894 13907 13901 13912 13924
subst 13894 13901 13895 13906 13925
subst 13894 13895 13796 13900 13926
refl 13652
law 13928
subst 13893 13651 13796 13927 13929
subst 13886 13887 13797 13892 13930
refl 13747
law 13932
subst 13885 13652 13797 13931 13933
subst 13795 13798 13755 13884 13934
refl 13748
law 13936
subst 13794 13747 13755 13935 13937
subst 13754 13788 13756 13793 13938
subst 13754 13756 13746 13787 13939
subst 13753 13748 13746 13940 13937
+ 13755 13362
+ 13760 13370
= 13943 13773
= 13370 1
* 13381 17
* 13405 117
= 13947 1
* 117 13388
* 132 13392
= 13950 1
* 17 117
* 13952 9822
* 13445 1
* 117 1523
= 13954 13955
spec 13502 117 13503
spec 13956 9822 13957
* 500 9822
* 12280 13391
* 1 13391
= 13960 13961
= 1523 12273
spec 66 117 2866
spec 13963 17 13964
refl 13959
law 13966
subst 13962 500 13952 13965 13967
= 1 13960
* 12280 1
* 132 391
= 13970 13971
spec 13424 17 13425
spec 13972 9822 13973
subst 13969 13959 13949 13974 13967
subst 13951 13959 13953 13968 13975
subst 13951 13953 13382 13958 13976
* 117 13538
* 132 13539
= 13979 1523
refl 13978
law 13981
subst 13980 13538 13388 13577 13982
* 13405 1
* 132 13486
= 13984 13985
spec 13424 9822 13425
spec 13986 17 13987
subst 13948 13978 13949 13983 13988
subst 13948 13949 13382 13977 13989
= 13370 1368
= 13369 1
= 13369 12273
refl 13361
law 13994
subst 13993 12275 9822 13579 13995
subst 13992 13435 13381 13492 13996
refl 13362
law 13998
subst 13991 13361 13381 13997 13999
subst 13945 13946 13382 13990 14000
refl 13942
law 14002
subst 13944 13362 13382 14001 14003
+ 1 13370
= 13371 14005
= 13368 1
= 13368 5782
= 13367 1
* 13743 17
* 13758 117
= 14011 1
* 1026 17
* 17 14013
* 13757 117
* 117 14015
= 14016 391
= 14015 1
* 283 12758
* 260 12858
= 14020 9509
refl 14019
law 14022
subst 14021 12758 294 13571 14023
* 13757 1
* 260 3127
= 14025 14026
spec 13634 293 13635
spec 14027 17 14028
subst 14018 14019 13816 14024 14029
subst 14018 13816 13743 13844 14030
refl 14014
law 14032
subst 14017 14013 13743 14031 14033
* 13758 1
* 117 14025
= 14035 14036
spec 13502 1026 13503
spec 14037 17 14038
subst 14012 14014 13744 14034 14039
= 13367 1368
= 13366 1
= 13366 1368
spec 13480 283 13481
refl 13358
law 14045
subst 14043 13357 1026 14044 14046
subst 14042 14013 13743 14031 14047
refl 13359
law 14049
subst 14041 13358 13743 14048 14050
subst 14009 14010 13744 14040 14051
refl 13360
law 14053
subst 14008 13359 13744 14052 14054
subst 14007 13803 13755 13804 14055
refl 13363
law 14057
subst 14006 13360 13755 14056 14058
subst 13372 13942 13756 14004 14059
subst 13372 13756 13746 13787 14060
subst 13372 13746 13748 13941 14061
subst 13649 13652 1358 13742 14062
subst 13372 13375 13364 13647 14063
= 1 13371
subst 14065 13363 13746 14061 14058
+ 13744 13382
+ 283 14067
+ 13759 13406
+ 260 14069
= 14070 1
+ 260 13767
= 14072 13774
+ 267 8
+ 5 9904
= 14074 14075
all 14076
spec 34 283 2866
spec 14077 13744 14078
spec 14073 13382 14079
subst 14071 13764 13746 13772 14080
= 13355 5782
* 293 12281
* 14083 17
= 13354 1
+ 13743 13381
* 14086 17
+ 13758 13405
* 14088 117
= 14089 1
+ 14010 13946
+ 14011 13947
= 14092 1
+ 13744 13946
+ 13759 13947
= 14095 13767
refl 14094
law 14097
subst 14096 13946 13382 13990 14098
+ 1 13947
= 14092 14100
refl 14091
law 14102
subst 14101 14010 13744 14040 14103
subst 14093 14094 14067 14099 14104
* 14088 1
+ 14035 13984
= 14106 14107
+ 13777 5
* 14109 1
* 13777 1
+ 14111 59
= 14110 14112
all 14113
spec 80 13743 2866
spec 14114 13381 14115
spec 14108 17 14116
subst 14090 14091 14067 14105 14117
= 13354 1368
= 13353 1
+ 11347 13445
* 293 14121
+ 13823 13447
* 889 14123
= 14124 1
* 293 11347
* 293 13445
+ 14126 14127
* 889 13823
* 889 13447
+ 14129 14130
= 14131 1
+ 13743 14127
+ 13758 14130
+ 13758 1
= 14134 14135
= 14130 1
* 117 12275
* 132 12461
= 14139 1523
refl 14138
law 14141
subst 14140 12275 9822 13579 14142
* 9784 132
* 13442 1
* 132 3127
= 14145 14146
spec 13424 293 13425
spec 14147 132 14148
* 12753 132
* 13477 283
= 14151 10090
refl 14150
law 14153
subst 14152 12753 9784 13482 14154
= 1 14151
* 13477 1
* 889 1523
= 14157 14158
spec 13920 117 13921
spec 14159 132 14160
subst 14156 14150 14127 14161 14154
subst 14137 14150 14144 14155 14162
subst 14137 14144 14138 14149 14163
subst 14137 14138 13381 14143 14164
refl 14133
law 14166
subst 14136 14127 13381 14165 14167
+ 1 14130
= 14131 14169
= 14129 1
* 17 13357
* 117 13365
= 14173 391
refl 14172
law 14175
subst 14174 13357 1026 14044 14176
* 294 283
spec 13904 283 13905
* 12758 283
* 12858 260
= 14181 1337
refl 14180
law 14183
subst 14182 12758 294 13571 14184
= 1 14181
spec 13916 283 13922
subst 14186 14180 14126 14187 14184
subst 14171 14180 14178 14185 14188
subst 14171 14178 14172 14179 14189
subst 14171 14172 13743 14177 14190
refl 14128
law 14192
subst 14170 14126 13743 14191 14193
subst 14132 14133 14086 14168 14194
+ 13823 1
* 889 14196
+ 14129 3127
= 14197 14198
* 896 8
+ 897 3148
= 14200 14201
all 14202
spec 74 293 2866
spec 14203 11347 14204
spec 14199 13445 14205
subst 14125 14128 14086 14195 14206
= 13353 3127
= 12466 1
+ 11347 12280
+ 13823 12465
= 14211 14196
refl 14210
law 14213
subst 14212 12280 13445 13458 14214
+ 1 12465
= 12466 14216
refl 12281
law 14218
subst 14217 9521 11347 13832 14219
subst 14209 14210 14121 14215 14220
refl 14083
law 14222
subst 14208 12281 14121 14221 14223
subst 14120 14122 14086 14207 14224
refl 14084
law 14226
subst 14119 14083 14086 14225 14227
subst 14085 14087 14067 14118 14228
+ 283 14084
refl 14230
law 14231
subst 14082 14084 14067 14229 14232
subst 13356 14068 13746 14081 14233
subst 13356 13746 13363 14066 14234
subst 13356 13363 13364 14064 14235
subst 13342 12281 1 13352 14236
subst 12274 12277 5 13338 14237
mp 2323 2866 14238
+ 283 1368
= 14240 2507
* 12463 117
+ 283 14242
= 14243 1523
= 14243 1
* 1754 17
+ 132 14246
* 12276 17
+ 14247 14248
* 117 12281
* 12460 117
+ 283 14251
* 12462 117
+ 14252 14253
= 14254 1
* 9521 117
* 132 1358
+ 14256 14257
* 1749 132
* 283 13376
+ 14259 14260
= 14261 1
* 17 13383
* 117 13445
+ 14263 14264
* 132 12466
= 1 14266
= 14266 1
* 117 14121
* 132 14123
= 14270 1
* 117 11347
+ 14272 14264
* 132 13823
* 132 13447
+ 14274 14275
+ 1 14275
= 14276 14277
= 14274 1
* 13952 283
spec 13956 283 13957
* 500 283
* 12280 260
= 14283 1337
refl 14282
law 14285
subst 14284 500 13952 13965 14286
= 1 14283
spec 13972 283 13973
subst 14288 14282 14272 14289 14286
subst 14279 14282 14280 14287 14290
subst 14279 14280 14263 14281 14291
refl 14273
law 14293
subst 14278 14272 14263 14292 14294
* 132 14196
+ 14274 1523
= 14296 14297
* 283 8
+ 2460 1334
= 14299 14300
all 14301
spec 74 117 2866
spec 14302 11347 14303
spec 14298 13445 14304
subst 14271 14273 14265 14295 14305
= 14266 1523
refl 14250
law 14308
subst 14307 12281 14121 14221 14309
subst 14268 14269 14265 14306 14310
subst 14267 14250 14265 14311 14309
+ 14263 14257
* 117 13393
+ 14314 14260
+ 14314 1
= 14315 14316
= 14260 1
* 117 12280
* 132 12465
= 14320 1523
refl 14319
law 14322
subst 14321 12280 13445 13458 14323
* 13445 117
spec 13450 117 13451
* 12280 117
* 12465 132
= 14328 12273
refl 14327
law 14330
subst 14329 12280 13445 13458 14331
= 1 14328
spec 13465 117 13471
subst 14333 14327 14257 14334 14331
subst 14318 14327 14325 14332 14335
subst 14318 14325 14319 14326 14336
subst 14318 14319 14264 14324 14337
refl 14313
law 14339
subst 14317 14257 14264 14338 14340
+ 1 14260
= 14261 14342
= 14259 1
* 11347 117
* 13823 132
= 14346 1
* 17 1754
* 117 12460
= 14349 391
refl 14348
law 14351
subst 14350 1754 13383 13414 14352
spec 13826 117 13827
subst 14347 14348 14263 14353 14354
= 14259 12273
refl 14256
law 14357
subst 14356 9521 11347 13832 14358
subst 14344 14345 14263 14355 14359
refl 14258
law 14361
subst 14343 14256 14263 14360 14362
subst 14262 14313 14265 14341 14363
subst 14262 14265 14250 14312 14364
+ 14259 1334
= 14254 14366
* 17 13388
+ 14263 132
+ 14368 14369
* 132 13652
+ 14256 14371
* 283 13750
+ 14259 14373
= 1 14374
= 14374 1
+ 14368 132
+ 14263 14377
* 117 13392
+ 14379 1
+ 14314 14380
+ 14379 14316
= 14381 14382
* 283 267
* 132 14384
+ 14385 8
+ 14385 1
+ 5 14387
= 14386 14388
all 14389
spec 34 14263 2866
spec 14390 14368 14391
spec 14383 132 14392
+ 14263 14371
+ 14314 14373
= 14395 14316
= 14373 1
* 132 13797
* 283 13800
= 14399 1
+ 132 14368
spec 9651 14368 9652
* 132 51
* 132 13796
+ 14403 14404
* 283 13799
+ 13805 14406
= 14407 1
+ 132 14404
+ 283 14406
= 14410 9649
= 14406 1
* 17 13541
* 117 13543
= 14414 391
refl 14413
law 14416
subst 14415 13541 13388 13567 14417
* 13545 294
spec 13549 294 13550
* 151 294
* 1754 13542
= 14422 13852
refl 14421
law 14424
subst 14423 151 13545 13555 14425
= 1 14422
spec 13562 294 13563
subst 14427 14421 14404 14428 14425
subst 14412 14421 14419 14426 14429
subst 14412 14419 14413 14420 14430
subst 14412 14413 14368 14418 14431
refl 14409
law 14433
subst 14411 14404 14368 14432 14434
+ 1 14406
= 14407 14436
spec 53 132 2866
refl 14405
law 14439
subst 14437 14403 132 14438 14440
subst 14408 14409 14401 14435 14441
* 283 238
+ 13805 1334
= 14443 14444
* 260 8
+ 9507 9509
= 14446 14447
all 14448
spec 74 132 2866
spec 14449 51 14450
spec 14445 13796 14451
subst 14400 14405 14401 14442 14452
subst 14400 14401 14377 14402 14453
= 14373 1334
refl 14371
law 14456
subst 14455 13652 13797 13931 14457
subst 14397 14398 14377 14454 14458
refl 14394
law 14460
subst 14396 14371 14377 14459 14461
+ 1 14373
= 14374 14463
refl 14372
law 14465
subst 14464 14256 14263 14360 14466
subst 14376 14394 14378 14462 14467
subst 14376 14378 14370 14393 14468
subst 14375 14372 14370 14469 14466
+ 14369 14368
+ 14314 283
+ 14472 14379
= 14473 1
+ 14263 14401
+ 283 14379
+ 14314 14476
= 14477 14316
refl 14475
law 14479
subst 14478 14401 14377 14402 14480
+ 14472 1
+ 14314 9649
= 14482 14483
+ 14385 5
+ 14485 1
= 14486 14386
all 14487
spec 23 14263 2866
spec 14488 132 14489
spec 14484 14368 14490
subst 14474 14475 14378 14481 14491
subst 14474 14378 14370 14393 14492
+ 14369 14248
+ 14472 14253
= 14495 14482
= 14253 1
* 13388 17
* 13392 117
= 14499 1
* 17 13538
* 117 13539
= 14502 391
refl 14501
law 14504
subst 14503 13538 13388 13577 14505
spec 13498 17 13504
subst 14500 14501 14368 14506 14507
= 14253 1368
refl 14248
law 14510
subst 14509 12276 13388 13583 14511
subst 14497 14498 14368 14508 14512
refl 14494
law 14514
subst 14496 14248 14368 14513 14515
+ 1 14253
= 14254 14517
= 14252 1
+ 132 14263
spec 9651 14263 9652
= 14252 9649
= 14251 1
* 13383 17
* 13393 117
= 14525 1
* 117 9521
* 132 1749
= 14528 1523
refl 14527
law 14530
subst 14529 9521 11347 13832 14531
spec 13420 17 13426
subst 14526 14527 14272 14532 14533
subst 14526 14272 14263 14292 14534
= 14251 1368
refl 14246
law 14537
subst 14536 1754 13383 13414 14538
subst 14523 14524 14263 14535 14539
refl 14247
law 14541
subst 14522 14246 14263 14540 14542
subst 14519 14520 14369 14521 14543
refl 14249
law 14545
subst 14518 14247 14369 14544 14546
subst 14255 14494 14471 14516 14547
subst 14255 14471 14370 14493 14548
subst 14255 14370 14372 14470 14549
subst 14367 13652 1358 13742 14550
subst 14255 14258 14250 14365 14551
= 1 14254
subst 14553 14249 14370 14549 14546
+ 14368 14263
+ 132 14555
+ 14379 14314
+ 283 14557
= 14558 1
+ 14368 14520
+ 283 14314
+ 14379 14561
= 14562 14380
refl 14560
law 14564
subst 14563 14520 14369 14521 14565
+ 283 14380
+ 14379 9649
= 14567 14568
spec 9663 14368 9664
spec 14569 14263 14570
subst 14559 14560 14370 14566 14571
= 14243 9649
* 12277 17
= 14242 1
* 13389 17
* 13394 117
= 14577 1
+ 14498 14524
+ 14499 14525
= 14580 1
+ 14368 14524
+ 14379 14525
= 14583 14380
refl 14582
law 14585
subst 14584 14524 14263 14535 14586
+ 1 14525
= 14580 14588
refl 14579
law 14590
subst 14589 14498 14368 14508 14591
subst 14581 14582 14555 14587 14592
spec 13513 17 13523
subst 14578 14579 14555 14593 14594
= 14242 1368
refl 14574
law 14597
subst 14596 12277 13389 13593 14598
subst 14575 14576 14555 14595 14599
+ 132 14574
refl 14601
law 14602
subst 14573 14574 14555 14600 14603
subst 14245 14556 14370 14572 14604
subst 14245 14370 14249 14554 14605
subst 14245 14249 14250 14552 14606
subst 14244 12281 1 13352 14607
subst 14241 12277 5 13338 14608
mp 2326 14239 14609
intro 14610
intro 14611
intro 14612
intro 14613
intro 14614
intro 14615
gen 14616
gen 14617
gen 14618
gen 14619
gen 14620
gen 14621
gen 14622
gen 14623
gen 14624
gen 14625
gen 14626
mp 2345 12270 14627
intro 14628
= 1523 17
imp 14630 89
all 14631
imp 14632 89
= 1523 2462
imp 14634 89
all 14635
= 1334 117
imp 14637 89
all 14638
imp 14639 89
+ 10087 1
= 14641 132
imp 14642 89
all 14643
imp 14644 89
= 17 0
= 9509 5
imp 14647 89
all 14648
imp 14649 89
= 1 117
refl 17
law 14652
subst 14651 17 0 2866 14653
spec 92 132 2866
subst 14650 0 17 14654 14655
intro 14656
= 118 0
imp 14658 89
all 14659
imp 14660 89
spec 2102 17 2866
+ 0 132
= 10137 14663
imp 14664 89
all 14665
imp 14666 89
+ 0 5
= 10141 14668
imp 14669 89
all 14670
imp 14671 89
= 133 0
imp 14673 89
all 14674
imp 14675 89
imp 14672 14676
+ 623 1
= 14678 18
imp 14679 89
all 14680
imp 14681 89
= 9649 17
imp 14683 89
all 14684
imp 14685 89
imp 14682 14686
all 14687
spec 171 17 2866
spec 14688 0 14689
spec 14677 117 14690
= 14641 14663
imp 14692 89
all 14693
imp 14694 89
= 10137 10087
imp 14696 89
all 14697
imp 14698 89
+ 132 283
+ 14700 1
+ 283 132
= 14701 14702
imp 14703 89
all 14704
imp 14705 89
+ 14702 1
= 14707 5
imp 14708 89
all 14709
imp 14710 89
= 14701 5
imp 14712 89
all 14713
imp 14714 89
imp 14711 14715
imp 14706 14716
+ 0 117
+ 283 260
+ 14719 1
= 14720 17
imp 14721 89
all 14722
imp 14723 89
= 14720 5
imp 14725 89
all 14726
imp 14727 89
imp 113 14728
imp 14724 14729
all 14730
spec 130 10091 2866
spec 14731 2462 14732
spec 14717 14718 14733
= 10091 2462
= 10127 1
imp 14736 14715
spec 115 10091 2866
spec 14737 2462 14738
= 1 10087
refl 2462
law 14741
subst 14740 2462 10091 10157 14742
mp 14735 14739 14743
mp 14699 14734 14744
= 133 14663
imp 14746 89
all 14747
imp 14748 89
= 14707 283
imp 14750 89
all 14751
imp 14752 89
= 9649 5
imp 14754 89
all 14755
imp 14756 89
imp 14757 14711
imp 14753 14758
+ 260 283
+ 14760 1
= 14761 17
imp 14762 89
all 14763
imp 14764 89
= 14761 5
imp 14766 89
all 14767
imp 14768 89
imp 113 14769
imp 14765 14770
all 14771
spec 130 2462 2866
spec 14772 117 14773
spec 14759 14718 14774
mp 14645 14775 2866
= 117 14718
= 132 1
imp 14778 14757
spec 115 117 2866
spec 14779 14718 14780
= 1 14663
spec 3 117 2866
refl 14718
law 14784
subst 14782 14718 117 14783 14785
mp 14777 14781 14786
mp 14749 14776 14787
mp 14695 14745 14788
mp 14667 14691 14789
mp 14661 14662 14790
mp 14646 14657 14791
intro 14792
+ 2460 1
= 14794 132
imp 14795 89
all 14796
imp 14797 89
= 14641 2460
imp 14799 89
all 14800
imp 14801 89
= 14707 1753
imp 14803 89
all 14804
imp 14805 89
+ 1753 1
= 14807 5
imp 14808 89
all 14809
imp 14810 89
imp 14811 14711
imp 14806 14812
spec 14772 1523 14773
spec 14813 117 14814
= 2462 1523
= 10087 1
imp 14817 14711
spec 115 2462 2866
spec 14818 1523 14819
= 1 2460
refl 1523
law 14822
subst 14821 1523 2462 2866 14823
mp 14816 14820 14824
mp 14802 14815 14825
+ 9521 1
= 14827 132
imp 14828 89
all 14829
imp 14830 89
= 14794 9521
imp 14832 89
all 14833
imp 14834 89
= 14807 1749
imp 14836 89
all 14837
imp 14838 89
+ 1749 1
= 14840 5
imp 14841 89
all 14842
imp 14843 89
imp 14844 14811
imp 14839 14845
+ 1524 1
= 14847 17
imp 14848 89
all 14849
imp 14850 89
= 14847 5
imp 14852 89
all 14853
imp 14854 89
imp 113 14855
imp 14851 14856
all 14857
spec 130 1523 2866
spec 14858 2507 14859
spec 14846 117 14860
= 9649 283
imp 14862 89
all 14863
imp 14864 89
= 5782 260
imp 14866 89
all 14867
imp 14868 89
= 14807 9507
imp 14870 89
all 14871
imp 14872 89
imp 113 14873
imp 14869 14874
= 9904 267
imp 14876 89
all 14877
imp 14878 89
+ 9613 1
= 14880 2073
imp 14881 89
all 14882
imp 14883 89
imp 113 14884
imp 14879 14885
all 14886
= 9959 117
imp 14888 89
all 14889
imp 14890 89
+ 9610 1
= 14892 153
imp 14893 89
all 14894
imp 14895 89
imp 113 14896
imp 14891 14897
all 14898
all 14899
spec 162 132 2866
spec 14900 132 14901
spec 14887 1 14902
spec 14875 5 14903
spec 97 132 2866
mp 14865 14904 14905
imp 425 417
spec 211 5 2866
spec 14907 1 14908
mp 205 14909 2866
mp 209 14906 14910
mp 14835 14861 14911
= 2507 117
= 9521 1
imp 14914 14844
spec 115 2507 2866
spec 14915 117 14916
mp 14913 14917 2866
mp 14831 14912 14918
mp 14798 14826 14919
mp 14645 14793 14920
mp 14640 2866 14921
intro 14922
= 9509 132
imp 14924 89
all 14925
imp 14926 89
spec 14925 1 2866
= 9499 10087
= 10155 9995
= 9507 132
imp 14930 14931
+ 1 9613
= 14933 13
= 9613 5
imp 14934 14935
all 14936
spec 46 1334 2866
spec 14937 117 14938
spec 14932 132 14939
= 9549 1
+ 9521 1334
+ 1749 9507
= 14943 1
* 283 25
* 260 140
= 14946 1
= 14946 9509
refl 14945
law 14949
subst 14948 25 5 2866 14950
subst 14947 2460 10087 2866 14951
= 1 14946
* 260 118
+ 1749 9509
= 14954 14955
spec 13879 17 13880
spec 14956 1 14957
subst 14953 14945 14942 14958 14950
subst 14944 14945 10087 14952 14959
= 9549 10155
= 1 1749
refl 9521
law 14963
subst 14962 9521 132 2866 14964
refl 9499
law 14966
subst 14961 132 9521 14965 14967
subst 14941 14942 10087 14960 14968
mp 14929 14940 14969
mp 14637 14928 14970
intro 14971
mp 14927 2866 14972
intro 14973
gen 14974
mp 112 2866 14975
intro 14976
dne 14977
mp 14640 2866 14978
intro 14979
mp 205 14923 14980
intro 14981
dne 14982
mp 14640 2866 14983
intro 14984
gen 14985
mp 14636 2866 14986
intro 14987
dne 14988
mp 14633 2866 14989
intro 14990
gen 14991
mp 394 2866 14992
intro 14993
dne 14994
intro 14995
intro 14996
gen 14997
gen 14998
gen 14999
mp 2108 14629 15000
intro 15001
spec 219 1 2866
spec 218 0 15003
mp 2101 15004 2866
spec 102 1 2866
mp 102 15005 15006
intro 15007
gen 15008
mp 2103 15002 15009
intro 15010
= 255 3555
imp 15012 89
all 15013
imp 15014 89
imp 15015 2672
all 15016
all 15017
all 15018
s 6065
* 15020 117
s 15021
= 939 15022
imp 15023 89
all 15024
imp 15025 89
* 1 15022
+ 15027 260
= 132 15028
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
imp 15026 15033
imp 15034 89
* 15020 5
s 15036
= 956 15037
imp 15038 89
all 15039
imp 15040 89
* 1 15037
+ 15042 283
= 17 15043
imp 15044 89
all 15045
imp 15046 89
imp 15047 89
imp 15041 15048
imp 15049 89
imp 15050 89
imp 15035 15051
imp 15052 89
imp 15053 89
imp 15019 15054
imp 15055 89
imp 15056 89
imp 253 15057
imp 15058 89
imp 15059 89
imp 237 15060
imp 15061 89
imp 15062 89
all 15063
imp 15064 89
imp 15065 89
all 15066
imp 15067 89
imp 15068 89
all 15069
imp 15070 89
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
all 15078
spec 7099 7100 7153
* 1 13477
+ 12188 15081
* 896 283
* 5 15083
+ 12189 15084
= 15085 1
* 3127 132
+ 10165 15087
+ 15088 283
= 5783 10400
* 897 283
+ 10169 15091
= 1 15092
= 1 132
= 117 15088
+ 11193 10090
= 17 15096
imp 15097 89
imp 15095 15098
= 1443 6974
imp 15100 89
all 15101
imp 15102 89
+ 6979 295
= 132 15104
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
imp 15103 15109
imp 15110 89
= 1459 6989
imp 15112 89
all 15113
imp 15114 89
+ 6994 267
= 17 15116
imp 15117 89
all 15118
imp 15119 89
imp 15120 89
imp 15115 15121
imp 15122 89
imp 15123 89
imp 15111 15124
imp 15125 89
imp 15126 89
imp 6970 15127
imp 15128 89
imp 15129 89
imp 253 15130
imp 15131 89
imp 15132 89
imp 237 15133
imp 15134 89
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
all 15142
imp 15143 89
imp 15144 89
all 15145
imp 15146 89
= 1903 7334
imp 15148 89
all 15149
imp 15150 89
+ 7339 293
= 132 15152
imp 15153 89
all 15154
imp 15155 89
imp 15156 89
imp 15151 15157
imp 15158 89
imp 15159 9029
imp 15160 89
imp 15161 89
imp 7331 15162
imp 15163 89
imp 15164 89
imp 253 15165
imp 15166 89
imp 15167 89
imp 237 15168
imp 15169 89
imp 15170 89
all 15171
imp 15172 89
imp 15173 89
all 15174
imp 15175 89
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
all 15180
imp 15181 89
= 132 15092
+ 11347 1333
= 1 15184
imp 15185 89
imp 15183 15186
imp 15187 89
imp 15182 15188
imp 9016 15189
* 894 17
* 15191 260
+ 9876 15192
= 5 15193
+ 13823 9629
= 1 15195
imp 15196 89
imp 15194 15197
imp 15198 89
imp 9152 15199
imp 9104 15200
all 15201
* 1236 117
* 15203 17
+ 9881 15204
= 5 15205
+ 151 9639
= 1 15207
imp 15208 89
imp 15206 15209
imp 15210 89
imp 9240 15211
imp 9192 15212
all 15213
all 15214
* 1234 132
* 15216 17
+ 1754 15217
= 5 15218
imp 15219 12283
imp 15220 89
imp 9314 15221
imp 9266 15222
all 15223
all 15224
all 15225
+ 4005 894
= 255 15227
imp 15228 89
all 15229
imp 15230 89
imp 15231 3892
all 15232
all 15233
all 15234
+ 3291 293
s 15236
* 15237 117
s 15238
= 939 15239
imp 15240 89
all 15241
imp 15242 89
* 1 15239
+ 15244 260
= 132 15245
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
imp 15243 15250
imp 15251 89
* 15237 5
s 15253
= 956 15254
imp 15255 89
all 15256
imp 15257 89
* 1 15254
+ 15259 283
= 17 15260
imp 15261 89
all 15262
imp 15263 89
imp 15264 89
imp 15258 15265
imp 15266 89
imp 15267 89
imp 15252 15268
imp 15269 89
imp 15270 89
imp 15235 15271
imp 15272 89
imp 15273 89
imp 253 15274
imp 15275 89
imp 15276 89
imp 237 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
all 15283
imp 15284 89
imp 15285 89
all 15286
imp 15287 89
imp 15288 89
all 15289
imp 15290 89
+ 1749 13001
= 5 15292
imp 15293 1757
imp 15294 89
imp 15291 15295
imp 12933 15296
all 15297
all 15298
all 15299
all 15300
= 1459 10259
imp 15302 89
all 15303
imp 15304 89
+ 10264 267
= 132 15306
imp 15307 89
all 15308
imp 15309 89
imp 15310 89
imp 15305 15311
imp 15312 89
imp 15313 10288
imp 15314 89
imp 15315 89
imp 10256 15316
imp 15317 89
imp 15318 89
imp 253 15319
imp 15320 89
imp 15321 89
imp 237 15322
imp 15323 89
imp 15324 89
all 15325
imp 15326 89
imp 15327 89
all 15328
imp 15329 89
imp 15330 89
all 15331
imp 15332 89
imp 15333 89
all 15334
imp 15335 89
+ 4244 894
= 255 15337
imp 15338 89
all 15339
imp 15340 89
imp 15341 4131
all 15342
all 15343
all 15344
+ 3545 293
s 15346
* 15347 117
s 15348
= 939 15349
imp 15350 89
all 15351
imp 15352 89
* 1 15349
+ 15354 260
= 132 15355
imp 15356 89
all 15357
imp 15358 89
imp 15359 89
imp 15353 15360
imp 15361 89
* 15347 5
s 15363
= 956 15364
imp 15365 89
all 15366
imp 15367 89
* 1 15364
+ 15369 283
= 17 15370
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
imp 15368 15375
imp 15376 89
imp 15377 89
imp 15362 15378
imp 15379 89
imp 15380 89
imp 15345 15381
imp 15382 89
imp 15383 89
imp 253 15384
imp 15385 89
imp 15386 89
imp 237 15387
imp 15388 89
imp 15389 89
all 15390
imp 15391 89
imp 15392 89
all 15393
imp 15394 89
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
+ 1524 13104
= 5 15402
+ 9613 1754
= 1 15404
imp 15405 89
imp 15403 15406
imp 15407 89
imp 15401 15408
imp 11013 15409
all 15410
all 15411
all 15412
all 15413
all 15414
imp 15336 15415
= 939 10601
imp 15417 89
all 15418
imp 15419 89
+ 10606 260
= 132 15421
imp 15422 89
all 15423
imp 15424 89
imp 15425 89
imp 15420 15426
imp 15427 89
imp 15428 10630
imp 15429 89
imp 15430 89
imp 10598 15431
imp 15432 89
imp 15433 89
imp 253 15434
imp 15435 89
imp 15436 89
imp 237 15437
imp 15438 89
imp 15439 89
all 15440
imp 15441 89
imp 15442 89
all 15443
imp 15444 89
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
all 15449
imp 15450 89
+ 4484 894
= 255 15452
imp 15453 89
all 15454
imp 15455 89
imp 15456 4371
all 15457
all 15458
all 15459
+ 3766 293
s 15461
* 15462 117
s 15463
= 939 15464
imp 15465 89
all 15466
imp 15467 89
* 1 15464
+ 15469 260
= 132 15470
imp 15471 89
all 15472
imp 15473 89
imp 15474 89
imp 15468 15475
imp 15476 89
* 15462 5
s 15478
= 956 15479
imp 15480 89
all 15481
imp 15482 89
* 1 15479
+ 15484 283
= 17 15485
imp 15486 89
all 15487
imp 15488 89
imp 15489 89
imp 15483 15490
imp 15491 89
imp 15492 89
imp 15477 15493
imp 15494 89
imp 15495 89
imp 15460 15496
imp 15497 89
imp 15498 89
imp 253 15499
imp 15500 89
imp 15501 89
imp 237 15502
imp 15503 89
imp 15504 89
all 15505
imp 15506 89
imp 15507 89
all 15508
imp 15509 89
imp 15510 89
all 15511
imp 15512 89
imp 15513 89
all 15514
imp 15515 89
imp 15516 13171
imp 13141 15517
all 15518
all 15519
all 15520
all 15521
all 15522
imp 15451 15523
all 15524
imp 1233 4612
all 15526
all 15527
all 15528
imp 15529 1585
imp 15530 89
imp 15531 89
imp 253 15532
imp 15533 89
imp 15534 89
imp 237 15535
imp 15536 89
imp 15537 89
all 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
imp 15546 89
all 15547
imp 15548 89
imp 1688 4612
all 15550
all 15551
all 15552
imp 15553 1728
imp 15554 89
imp 15555 89
imp 253 15556
imp 15557 89
imp 15558 89
imp 237 15559
imp 15560 89
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
all 15565
imp 15566 89
imp 15567 89
all 15568
imp 15569 89
imp 15570 89
all 15571
imp 15572 89
* 2114 283
* 15574 17
+ 1749 15575
= 5 15576
imp 15577 1757
imp 15578 89
imp 15573 15579
imp 15549 15580
all 15581
all 15582
all 15583
all 15584
all 15585
imp 3014 15586
all 15587
all 15588
imp 1233 8610
all 15590
all 15591
all 15592
imp 15593 1585
imp 15594 89
imp 15595 89
imp 253 15596
imp 15597 89
imp 15598 89
imp 237 15599
imp 15600 89
imp 15601 89
all 15602
imp 15603 89
imp 15604 89
all 15605
imp 15606 89
imp 15607 89
all 15608
imp 15609 89
imp 15610 89
all 15611
imp 15612 89
imp 1688 8610
all 15614
all 15615
all 15616
imp 15617 1728
imp 15618 89
imp 15619 89
imp 253 15620
imp 15621 89
imp 15622 89
imp 237 15623
imp 15624 89
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
all 15635
imp 15636 89
imp 15637 1759
imp 15613 15638
all 15639
all 15640
all 15641
all 15642
all 15643
imp 3082 15644
all 15645
all 15646
all 15647
spec 1771 896 2866
spec 15648 889 15649
spec 15589 1798 15650
spec 15525 5 15651
spec 15416 1 15652
mp 15074 15653 2866
spec 15301 295 15654
spec 15226 283 15655
spec 15215 132 15656
spec 15202 117 15657
spec 15190 17 15658
mp 8964 15659 2866
mp 15147 15660 2866
mp 15095 2866 2866
intro 15662
intro 15663
mp 15099 15661 15664
intro 15665
dne 15666
refl 117
law 15668
subst 15094 117 15088 15667 15669
refl 15088
law 15671
subst 15093 15088 117 15670 15672
refl 2072
law 15674
subst 15090 117 15088 15673 15675
* 1 13442
+ 15677 11140
+ 15092 260
= 1 15679
= 15679 1
+ 15677 10165
+ 15682 283
* 283 896
* 5 15684
+ 15685 10169
+ 15686 1
+ 15685 10174
= 15687 15688
* 260 894
* 17 15690
+ 15691 5
+ 15692 1
+ 15691 8
= 15693 15694
all 15695
spec 23 15677 2866
spec 15696 10165 15697
spec 15689 283 15698
= 15679 5783
= 15092 1
+ 10165 15677
= 10174 12201
spec 15 10165 2866
spec 15703 15677 15704
= 15092 10174
= 15091 1
* 8835 132
* 1101 283
= 15709 1
= 15084 59
= 3148 10481
spec 66 889 2866
spec 15712 132 15713
refl 15081
law 15715
subst 15711 13477 13442 15714 15716
* 1101 1
* 5 3148
= 15718 15719
spec 85 889 10495
spec 15720 132 15721
subst 15710 15081 15677 15717 15722
= 15091 10090
spec 15712 1 15713
refl 15087
law 15726
subst 15724 3127 8835 15725 15727
subst 15707 15708 15677 15723 15728
subst 15706 15087 15677 15729 15672
subst 15701 15702 15682 15705 15730
refl 15089
law 15732
subst 15700 15088 15682 15731 15733
subst 15681 15683 15678 15699 15734
subst 15680 15089 15678 15735 15733
+ 11140 15677
+ 11142 15685
= 15738 1
+ 15677 283
+ 10165 15740
+ 15685 1
+ 10169 15742
= 15743 15688
+ 9876 8
+ 9876 1
+ 5 15746
= 15745 15747
all 15748
spec 34 10165 2866
spec 15749 15677 15750
spec 15744 283 15751
+ 283 15677
+ 10165 15753
+ 260 15685
+ 10169 15755
= 15756 10174
spec 5784 15677 5785
refl 15754
law 15759
subst 15757 15753 15740 15758 15760
+ 11142 1
+ 10169 5782
= 15762 15763
+ 9876 5
+ 15765 1
= 15766 15745
all 15767
spec 23 10165 2866
spec 15768 283 15769
spec 15764 15677 15770
subst 15739 15754 15741 15761 15771
subst 15739 15741 15678 15752 15772
+ 11140 15081
+ 11142 15084
= 15775 15762
refl 15774
law 15777
subst 15776 15081 15677 15717 15778
+ 1 15084
= 15085 15780
refl 15082
law 15782
subst 15781 12188 11140 12221 15783
subst 15086 15774 15737 15779 15784
subst 15086 15737 15678 15773 15785
subst 15086 15678 15089 15736 15786
subst 15086 15089 2072 15676 15787
= 3094 15084
imp 15789 89
all 15790
imp 15791 89
= 3094 12189
imp 15793 89
all 15794
imp 15795 89
* 10654 267
= 2320 15797
imp 15798 89
all 15799
imp 15800 89
+ 15797 5
= 2320 15802
imp 15803 89
all 15804
imp 15805 89
imp 10426 15806
imp 15801 15807
imp 10464 10460
imp 10456 15809
all 15810
spec 1784 267 2866
spec 15811 12188 15812
spec 15808 15081 15813
imp 15336 10661
imp 7322 15815
imp 7270 15816
imp 15451 10782
imp 7503 15818
imp 3425 15819
all 15820
imp 7650 4220
imp 15822 89
imp 15823 89
imp 3436 15824
imp 15825 89
imp 15826 89
imp 253 15827
imp 15828 89
imp 15829 89
imp 237 15830
imp 15831 89
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
all 15836
imp 15837 89
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
all 15842
imp 15843 89
imp 10775 10895
imp 15844 15845
imp 3428 15846
all 15847
all 15848
imp 3646 4463
imp 15850 89
imp 15851 89
imp 253 15852
imp 15853 89
imp 15854 89
imp 237 15855
imp 15856 89
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
all 15861
imp 15862 89
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
all 15867
imp 15868 89
imp 10884 1864
imp 15869 15870
imp 3618 15871
all 15872
all 15873
all 15874
imp 1793 3892
all 15876
all 15877
all 15878
imp 15879 1833
imp 15880 89
imp 15881 89
imp 253 15882
imp 15883 89
imp 15884 89
imp 237 15885
imp 15886 89
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
all 15891
imp 15892 89
imp 15893 89
all 15894
imp 15895 89
imp 15896 89
all 15897
imp 15898 89
imp 15899 1864
imp 12933 15900
imp 3849 15901
all 15902
all 15903
all 15904
all 15905
= 4086 1787
+ 4094 1237
s 15908
+ 15909 1
= 15910 302
imp 15911 89
all 15912
imp 15913 89
+ 307 15908
= 267 15915
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
imp 15914 15920
imp 15921 89
imp 15922 4127
imp 15923 89
imp 292 15924
imp 276 15925
imp 1233 15926
all 15927
all 15928
all 15929
imp 15930 1585
imp 15931 89
imp 15932 89
imp 253 15933
imp 15934 89
imp 15935 89
imp 237 15936
imp 15937 89
imp 15938 89
all 15939
imp 15940 89
imp 15941 89
all 15942
imp 15943 89
imp 15944 89
all 15945
imp 15946 89
imp 15947 89
all 15948
imp 15949 89
imp 1793 15926
all 15951
all 15952
all 15953
imp 15954 1833
imp 15955 89
imp 15956 89
imp 253 15957
imp 15958 89
imp 15959 89
imp 237 15960
imp 15961 89
imp 15962 89
all 15963
imp 15964 89
imp 15965 89
all 15966
imp 15967 89
imp 15968 89
all 15969
imp 15970 89
imp 15971 89
all 15972
imp 15973 89
imp 15974 1864
imp 15950 15975
imp 15907 15976
all 15977
all 15978
all 15979
all 15980
all 15981
spec 1873 896 2866
spec 15982 889 15983
spec 15906 293 15984
spec 15875 267 15985
spec 15849 260 15986
spec 15821 5 15987
spec 15817 1 15988
mp 2624 15989 2866
mp 7267 15990 2866
mp 15074 15991 2866
mp 10534 15992 12232
intro 15993
dne 15994
mp 10532 12229 15995
mp 15796 15814 15996
spec 10519 13477 10527
mp 10534 15992 11133
intro 15999
dne 16000
mp 10510 15998 16001
mp 15792 15997 16002
subst 10426 15082 2072 15788 16003
mp 10422 10429 16004
mp 10418 2866 16005
intro 16006
gen 16007
mp 15076 2866 16008
intro 16009
dne 16010
mp 10409 2866 16011
intro 16012
gen 16013
mp 15079 15080 16014
intro 16015
dne 16016
intro 16017
intro 16018
intro 16019
intro 16020
gen 16021
gen 16022
gen 16023
gen 16024
gen 16025
gen 16026
gen 16027
gen 16028
gen 16029
gen 16030
mp 2097 15011 16031
intro 16032
* 221 117
* 117 16034
= 16035 12187
spec 1855 16034 2866
* 221 132
* 132 16038
= 16039 1
+ 1358 1358
+ 13376 13376
= 16042 1
* 9521 17
+ 1358 16044
+ 16045 51
= 1380 1359
* 1749 117
+ 13376 16048
= 1 16049
= 5 16045
+ 500 13952
= 1 16052
imp 16053 89
imp 16051 16054
= 255 5366
imp 16056 89
all 16057
imp 16058 89
imp 16059 1273
all 16060
all 16061
all 16062
s 8737
* 16064 117
s 16065
= 939 16066
imp 16067 89
all 16068
imp 16069 89
* 1 16066
+ 16071 260
= 132 16072
imp 16073 89
all 16074
imp 16075 89
imp 16076 89
imp 16070 16077
imp 16078 89
* 16064 5
s 16080
= 956 16081
imp 16082 89
all 16083
imp 16084 89
* 1 16081
+ 16086 283
= 17 16087
imp 16088 89
all 16089
imp 16090 89
imp 16091 89
imp 16085 16092
imp 16093 89
imp 16094 89
imp 16079 16095
imp 16096 89
imp 16097 89
imp 16063 16098
imp 16099 89
imp 16100 89
imp 253 16101
imp 16102 89
imp 16103 89
imp 237 16104
imp 16105 89
imp 16106 89
all 16107
imp 16108 89
imp 16109 89
all 16110
imp 16111 89
imp 16112 89
all 16113
imp 16114 89
imp 16115 89
all 16116
imp 16117 89
= 1903 1445
imp 16119 89
all 16120
imp 16121 89
+ 1450 293
= 132 16123
imp 16124 89
all 16125
imp 16126 89
imp 16127 89
imp 16122 16128
imp 16129 89
= 1443 1461
imp 16131 89
all 16132
imp 16133 89
+ 1466 295
= 17 16135
imp 16136 89
all 16137
imp 16138 89
imp 16139 89
imp 16134 16140
imp 16141 89
imp 16142 89
imp 16130 16143
imp 16144 89
imp 16145 89
imp 1441 16146
imp 16147 89
imp 16148 89
imp 253 16149
imp 16150 89
imp 16151 89
imp 237 16152
imp 16153 89
imp 16154 89
all 16155
imp 16156 89
imp 16157 89
all 16158
imp 16159 89
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
all 16164
imp 16165 89
+ 1236 1236
= 255 16167
imp 16168 89
all 16169
imp 16170 89
imp 16171 1437
all 16172
all 16173
all 16174
s 8748
* 16176 117
s 16177
= 1459 16178
imp 16179 89
all 16180
imp 16181 89
* 1 16178
+ 16183 267
= 132 16184
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
imp 16182 16189
imp 16190 89
* 16176 5
s 16192
= 956 16193
imp 16194 89
all 16195
imp 16196 89
* 1 16193
+ 16198 283
= 17 16199
imp 16200 89
all 16201
imp 16202 89
imp 16203 89
imp 16197 16204
imp 16205 89
imp 16206 89
imp 16191 16207
imp 16208 89
imp 16209 89
imp 16175 16210
imp 16211 89
imp 16212 89
imp 253 16213
imp 16214 89
imp 16215 89
imp 237 16216
imp 16217 89
imp 16218 89
all 16219
imp 16220 89
imp 16221 89
all 16222
imp 16223 89
imp 16224 89
all 16225
imp 16226 89
imp 16227 89
all 16228
imp 16229 89
= 17 16049
+ 12280 13445
= 1 16232
imp 16233 89
imp 16231 16234
imp 16235 89
imp 16230 16236
imp 16166 16237
* 17 1622
* 1399 5
+ 16239 16240
s 16241
+ 16242 1
= 16243 302
imp 16244 89
all 16245
imp 16246 89
+ 307 16241
= 267 16248
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
imp 16247 16253
imp 16254 89
* 5 1622
+ 17 16256
s 16257
+ 16258 1
= 16259 321
imp 16260 89
all 16261
imp 16262 89
+ 326 16257
= 283 16264
imp 16265 89
all 16266
imp 16267 89
imp 16268 89
imp 16263 16269
imp 16270 89
imp 16271 89
imp 16255 16272
imp 16273 89
imp 292 16274
imp 276 16275
imp 1946 16276
all 16277
all 16278
all 16279
imp 16280 2184
imp 16281 89
imp 16282 89
imp 253 16283
imp 16284 89
imp 16285 89
imp 237 16286
imp 16287 89
imp 16288 89
all 16289
imp 16290 89
imp 16291 89
all 16292
imp 16293 89
imp 16294 89
all 16295
imp 16296 89
imp 16297 89
all 16298
imp 16299 89
+ 1234 1234
= 255 16301
imp 16302 89
all 16303
imp 16304 89
imp 16305 16276
all 16306
all 16307
all 16308
s 5358
* 16310 117
s 16311
= 939 16312
imp 16313 89
all 16314
imp 16315 89
* 1 16312
+ 16317 260
= 132 16318
imp 16319 89
all 16320
imp 16321 89
imp 16322 89
imp 16316 16323
imp 16324 89
* 16310 5
s 16326
= 956 16327
imp 16328 89
all 16329
imp 16330 89
* 1 16327
+ 16332 283
= 17 16333
imp 16334 89
all 16335
imp 16336 89
imp 16337 89
imp 16331 16338
imp 16339 89
imp 16340 89
imp 16325 16341
imp 16342 89
imp 16343 89
imp 16309 16344
imp 16345 89
imp 16346 89
imp 253 16347
imp 16348 89
imp 16349 89
imp 237 16350
imp 16351 89
imp 16352 89
all 16353
imp 16354 89
imp 16355 89
all 16356
imp 16357 89
imp 16358 89
all 16359
imp 16360 89
imp 16361 89
all 16362
imp 16363 89
* 283 283
* 12542 132
+ 16365 16366
= 5 16367
+ 12465 13447
= 1 16369
imp 16370 89
imp 16368 16371
imp 16372 89
imp 16364 16373
imp 16300 16374
all 16375
imp 12886 2233
imp 16377 89
imp 16378 89
imp 1885 16379
imp 16380 89
imp 16381 89
imp 253 16382
imp 16383 89
imp 16384 89
imp 237 16385
imp 16386 89
imp 16387 89
all 16388
imp 16389 89
imp 16390 89
all 16391
imp 16392 89
imp 16393 89
all 16394
imp 16395 89
imp 16396 89
all 16397
imp 16398 89
+ 1399 1399
= 255 16400
imp 16401 89
all 16402
imp 16403 89
imp 16404 1659
all 16405
all 16406
all 16407
s 5366
* 16409 117
s 16410
= 939 16411
imp 16412 89
all 16413
imp 16414 89
* 1 16411
+ 16416 260
= 132 16417
imp 16418 89
all 16419
imp 16420 89
imp 16421 89
imp 16415 16422
imp 16423 89
* 16409 5
s 16425
= 956 16426
imp 16427 89
all 16428
imp 16429 89
* 1 16426
+ 16431 283
= 17 16432
imp 16433 89
all 16434
imp 16435 89
imp 16436 89
imp 16430 16437
imp 16438 89
imp 16439 89
imp 16424 16440
imp 16441 89
imp 16442 89
imp 16408 16443
imp 16444 89
imp 16445 89
imp 253 16446
imp 16447 89
imp 16448 89
imp 237 16449
imp 16450 89
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
all 16455
imp 16456 89
imp 16457 89
all 16458
imp 16459 89
imp 16460 89
all 16461
imp 16462 89
+ 1786 1750
= 5 16464
* 283 260
+ 1753 16466
= 1 16467
imp 16468 89
imp 16465 16469
imp 16470 89
imp 16463 16471
imp 16399 16472
all 16473
all 16474
imp 2264 2763
imp 16476 89
imp 16477 89
imp 253 16478
imp 16479 89
imp 16480 89
imp 237 16481
imp 16482 89
imp 16483 89
all 16484
imp 16485 89
imp 16486 89
all 16487
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
all 16493
imp 16494 89
+ 1622 1622
= 255 16496
imp 16497 89
all 16498
imp 16499 89
imp 16500 2152
all 16501
all 16502
all 16503
s 16167
* 16505 117
s 16506
= 939 16507
imp 16508 89
all 16509
imp 16510 89
* 1 16507
+ 16512 260
= 132 16513
imp 16514 89
all 16515
imp 16516 89
imp 16517 89
imp 16511 16518
imp 16519 89
* 16505 5
s 16521
= 956 16522
imp 16523 89
all 16524
imp 16525 89
* 1 16522
+ 16527 283
= 17 16528
imp 16529 89
all 16530
imp 16531 89
imp 16532 89
imp 16526 16533
imp 16534 89
imp 16535 89
imp 16520 16536
imp 16537 89
imp 16538 89
imp 16504 16539
imp 16540 89
imp 16541 89
imp 253 16542
imp 16543 89
imp 16544 89
imp 237 16545
imp 16546 89
imp 16547 89
all 16548
imp 16549 89
imp 16550 89
all 16551
imp 16552 89
imp 16553 89
all 16554
imp 16555 89
imp 16556 89
all 16557
imp 16558 89
* 293 260
* 16560 17
+ 1524 16561
= 5 16562
+ 9613 1749
= 1 16564
imp 16565 89
imp 16563 16566
imp 16567 89
imp 16559 16568
imp 16495 16569
all 16570
all 16571
all 16572
imp 1233 2672
all 16574
all 16575
all 16576
imp 16577 1585
imp 16578 89
imp 16579 89
imp 253 16580
imp 16581 89
imp 16582 89
imp 237 16583
imp 16584 89
imp 16585 89
all 16586
imp 16587 89
imp 16588 89
all 16589
imp 16590 89
imp 16591 89
all 16592
imp 16593 89
imp 16594 89
all 16595
imp 16596 89
+ 1620 894
= 255 16598
imp 16599 89
all 16600
imp 16601 89
imp 16602 2672
all 16603
all 16604
all 16605
+ 1234 293
s 16607
* 16608 117
s 16609
= 939 16610
imp 16611 89
all 16612
imp 16613 89
* 1 16610
+ 16615 260
= 132 16616
imp 16617 89
all 16618
imp 16619 89
imp 16620 89
imp 16614 16621
imp 16622 89
* 16608 5
s 16624
= 956 16625
imp 16626 89
all 16627
imp 16628 89
* 1 16625
+ 16630 283
= 17 16631
imp 16632 89
all 16633
imp 16634 89
imp 16635 89
imp 16629 16636
imp 16637 89
imp 16638 89
imp 16623 16639
imp 16640 89
imp 16641 89
imp 16606 16642
imp 16643 89
imp 16644 89
imp 253 16645
imp 16646 89
imp 16647 89
imp 237 16648
imp 16649 89
imp 16650 89
all 16651
imp 16652 89
imp 16653 89
all 16654
imp 16655 89
imp 16656 89
all 16657
imp 16658 89
imp 16659 89
all 16660
imp 16661 89
* 889 267
* 16663 17
+ 9616 16664
= 5 16665
+ 9610 1524
= 1 16667
imp 16668 89
imp 16666 16669
imp 16670 89
imp 16662 16671
imp 16597 16672
all 16673
all 16674
all 16675
all 16676
= 956 1461
imp 16678 89
all 16679
imp 16680 89
+ 1466 283
= 17 16682
imp 16683 89
all 16684
imp 16685 89
imp 16686 89
imp 16681 16687
imp 16688 89
imp 16689 89
imp 16130 16690
imp 16691 89
imp 16692 89
imp 1441 16693
imp 16694 89
imp 16695 89
imp 253 16696
imp 16697 89
imp 16698 89
imp 237 16699
imp 16700 89
imp 16701 89
all 16702
imp 16703 89
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
all 16708
imp 16709 89
imp 16710 89
all 16711
imp 16712 89
imp 1233 7069
all 16714
all 16715
all 16716
imp 16717 1585
imp 16718 89
imp 16719 89
imp 253 16720
imp 16721 89
imp 16722 89
imp 237 16723
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
imp 16728 89
all 16729
imp 16730 89
imp 16731 89
all 16732
imp 16733 89
imp 16734 89
all 16735
imp 16736 89
+ 2114 894
= 255 16738
imp 16739 89
all 16740
imp 16741 89
imp 16742 7069
all 16743
all 16744
all 16745
+ 1399 293
s 16747
* 16748 117
s 16749
= 939 16750
imp 16751 89
all 16752
imp 16753 89
* 1 16750
+ 16755 260
= 132 16756
imp 16757 89
all 16758
imp 16759 89
imp 16760 89
imp 16754 16761
imp 16762 89
* 16748 5
s 16764
= 956 16765
imp 16766 89
all 16767
imp 16768 89
* 1 16765
+ 16770 283
= 17 16771
imp 16772 89
all 16773
imp 16774 89
imp 16775 89
imp 16769 16776
imp 16777 89
imp 16778 89
imp 16763 16779
imp 16780 89
imp 16781 89
imp 16746 16782
imp 16783 89
imp 16784 89
imp 253 16785
imp 16786 89
imp 16787 89
imp 237 16788
imp 16789 89
imp 16790 89
all 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
* 15083 17
+ 12753 16803
= 5 16804
+ 12758 1754
= 1 16806
imp 16807 89
imp 16805 16808
imp 16809 89
imp 16802 16810
imp 16737 16811
all 16812
all 16813
all 16814
all 16815
all 16816
imp 16713 16817
imp 16280 2423
imp 16819 89
imp 16820 89
imp 253 16821
imp 16822 89
imp 16823 89
imp 237 16824
imp 16825 89
imp 16826 89
all 16827
imp 16828 89
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
all 16833
imp 16834 89
imp 16835 89
all 16836
imp 16837 89
imp 1233 2922
all 16839
all 16840
all 16841
imp 16842 1585
imp 16843 89
imp 16844 89
imp 253 16845
imp 16846 89
imp 16847 89
imp 237 16848
imp 16849 89
imp 16850 89
all 16851
imp 16852 89
imp 16853 89
all 16854
imp 16855 89
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
all 16860
imp 16861 89
imp 12797 2922
all 16863
all 16864
all 16865
imp 16866 12837
imp 16867 89
imp 16868 89
imp 253 16869
imp 16870 89
imp 16871 89
imp 237 16872
imp 16873 89
imp 16874 89
all 16875
imp 16876 89
imp 16877 89
all 16878
imp 16879 89
imp 16880 89
all 16881
imp 16882 89
imp 16883 89
all 16884
imp 16885 89
* 10474 17
+ 1749 16887
= 5 16888
imp 16889 1757
imp 16890 89
imp 16886 16891
imp 16862 16892
all 16893
all 16894
all 16895
all 16896
all 16897
imp 16838 16898
all 16899
imp 893 1659
all 16901
all 16902
all 16903
imp 16904 975
imp 16905 89
imp 16906 89
imp 253 16907
imp 16908 89
imp 16909 89
imp 237 16910
imp 16911 89
imp 16912 89
all 16913
imp 16914 89
imp 16915 89
all 16916
imp 16917 89
imp 16918 89
all 16919
imp 16920 89
imp 16921 89
all 16922
imp 16923 89
imp 1233 2990
all 16925
all 16926
all 16927
imp 16928 1585
imp 16929 89
imp 16930 89
imp 253 16931
imp 16932 89
imp 16933 89
imp 237 16934
imp 16935 89
imp 16936 89
all 16937
imp 16938 89
imp 16939 89
all 16940
imp 16941 89
imp 16942 89
all 16943
imp 16944 89
imp 16945 89
all 16946
imp 16947 89
imp 1688 2990
all 16949
all 16950
all 16951
imp 16952 1728
imp 16953 89
imp 16954 89
imp 253 16955
imp 16956 89
imp 16957 89
imp 237 16958
imp 16959 89
imp 16960 89
all 16961
imp 16962 89
imp 16963 89
all 16964
imp 16965 89
imp 16966 89
all 16967
imp 16968 89
imp 16969 89
all 16970
imp 16971 89
* 1236 283
* 16973 17
+ 1749 16974
= 5 16975
imp 16976 1757
imp 16977 89
imp 16972 16978
imp 16948 16979
all 16980
all 16981
all 16982
all 16983
all 16984
imp 16924 16985
all 16986
all 16987
+ 2115 897
s 16989
+ 16990 1
= 16991 302
imp 16992 89
all 16993
imp 16994 89
+ 307 16989
= 267 16996
imp 16997 89
all 16998
imp 16999 89
imp 17000 89
imp 16995 17001
imp 17002 89
imp 17003 2148
imp 17004 89
imp 292 17005
imp 276 17006
imp 893 17007
all 17008
all 17009
all 17010
imp 17011 975
imp 17012 89
imp 17013 89
imp 253 17014
imp 17015 89
imp 17016 89
imp 237 17017
imp 17018 89
imp 17019 89
all 17020
imp 17021 89
imp 17022 89
all 17023
imp 17024 89
imp 17025 89
all 17026
imp 17027 89
imp 17028 89
all 17029
imp 17030 89
+ 3022 1623
s 17032
+ 17033 1
= 17034 302
imp 17035 89
all 17036
imp 17037 89
+ 307 17032
= 267 17039
imp 17040 89
all 17041
imp 17042 89
imp 17043 89
imp 17038 17044
imp 17045 89
imp 17046 3054
imp 17047 89
imp 292 17048
imp 276 17049
imp 1233 17050
all 17051
all 17052
all 17053
imp 17054 1585
imp 17055 89
imp 17056 89
imp 253 17057
imp 17058 89
imp 17059 89
imp 237 17060
imp 17061 89
imp 17062 89
all 17063
imp 17064 89
imp 17065 89
all 17066
imp 17067 89
imp 17068 89
all 17069
imp 17070 89
imp 17071 89
all 17072
imp 17073 89
imp 1688 17050
all 17075
all 17076
all 17077
imp 17078 1728
imp 17079 89
imp 17080 89
imp 253 17081
imp 17082 89
imp 17083 89
imp 237 17084
imp 17085 89
imp 17086 89
all 17087
imp 17088 89
imp 17089 89
all 17090
imp 17091 89
imp 17092 89
all 17093
imp 17094 89
imp 17095 89
all 17096
imp 17097 89
imp 17098 1759
imp 17074 17099
all 17100
all 17101
all 17102
all 17103
all 17104
imp 17031 17105
all 17106
all 17107
all 17108
spec 1771 260 2866
spec 17109 283 17110
spec 16988 132 17111
spec 16900 117 17112
spec 16818 17 17113
mp 1605 17114 2866
spec 16677 132 17115
spec 16573 117 17116
spec 16475 17 17117
spec 16376 5 17118
spec 16238 1 17119
mp 1605 17120 2866
imp 5268 1437
all 17122
all 17123
all 17124
imp 17125 13303
imp 17126 89
imp 17127 89
imp 253 17128
imp 17129 89
imp 17130 89
imp 237 17131
imp 17132 89
imp 17133 89
all 17134
imp 17135 89
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
+ 132 132
* 221 283
= 17147 1
* 5456 132
* 5456 283
= 17150 1
* 51 132
+ 17152 17152
+ 12197 12197
= 17154 1
+ 132 17152
+ 283 12197
= 17157 9649
spec 56 132 2866
refl 17156
law 17160
subst 17158 17152 132 17159 17161
+ 1 12197
= 17154 17163
refl 17153
law 17165
subst 17164 17152 132 17159 17166
subst 17155 17156 17146 17162 17167
spec 5480 132 5487
subst 17151 17153 17146 17168 17169
= 17147 10090
refl 16038
law 17172
subst 17171 221 5456 5507 17173
subst 17148 17149 17146 17170 17174
subst 17145 16038 17146 17175 2866
mp 16118 17121 17176
mp 16051 2866 2866
intro 17178
intro 17179
mp 16055 17177 17180
intro 17181
dne 17182
subst 12278 5 16045 17183 13337
refl 16045
law 17185
subst 16050 16045 5 17184 17186
refl 12187
law 17188
subst 16047 5 16045 17187 17189
+ 1 16048
+ 17191 51
= 5566 17192
* 283 13650
+ 17194 51
* 260 1361
+ 17196 51
= 13376 17197
imp 16713 17198
* 267 1361
+ 17200 51
= 491 17201
imp 16838 17202
all 17203
* 295 1361
+ 17205 51
= 491 17206
imp 16924 17207
all 17208
all 17209
= 1392 1380
imp 17031 1384
all 17212
all 17213
all 17214
imp 17211 17215
spec 1390 260 2866
spec 17216 283 17217
mp 1788 17218 2866
spec 17210 132 17219
spec 17204 117 17220
spec 17199 17 17221
mp 1605 17222 2866
subst 13653 1358 17195 17223 13741
* 260 1358
+ 17225 51
+ 17226 17226
= 17227 1
* 17 11347
+ 17229 17229
+ 51 17230
+ 51 17231
+ 17195 16044
+ 17233 51
+ 17226 16048
+ 17235 51
= 1 17236
= 17236 1
+ 17231 51
* 117 13823
+ 17240 17240
+ 51 17241
+ 17242 51
= 17243 1
+ 17230 51
+ 51 17245
+ 17241 51
+ 51 17247
= 17248 238
= 17247 1
+ 51 17229
+ 17229 17251
+ 17240 238
+ 17240 1
+ 51 17254
= 17253 17255
* 132 267
* 132 17257
+ 17258 8
+ 17258 1
+ 5 17260
= 17259 17261
all 17262
spec 34 17229 2866
spec 17263 51 17264
spec 17256 17229 17265
+ 17229 51
+ 17229 17267
+ 17240 51
+ 17240 17269
= 17270 17254
+ 1 17240
= 17254 17272
spec 15 17229 2866
spec 17273 51 17274
refl 17268
law 17276
subst 17271 17267 17251 17275 17277
+ 17241 1
+ 17240 17254
= 17279 17280
+ 17258 5
+ 17282 1
= 17283 17259
all 17284
spec 23 17229 2866
spec 17285 17229 17286
spec 17281 51 17287
subst 17250 17268 17252 17278 17288
subst 17250 17252 17231 17266 17289
refl 17246
law 17291
subst 17249 17245 17231 17290 17292
+ 17242 1
+ 51 17279
= 17294 17295
spec 5661 17230 5662
spec 17296 51 17297
subst 17244 17246 17232 17293 17298
= 17236 1380
= 17235 1
+ 17251 17229
+ 51 17240
+ 17303 1
= 17304 17255
spec 5661 17229 5662
spec 17305 17229 17306
+ 17251 16044
+ 17303 16048
= 17309 17304
= 16048 1
* 11347 17
* 13823 117
= 17313 1
* 17 9521
* 117 1749
= 17316 391
refl 17315
law 17318
subst 17317 9521 11347 13832 17319
spec 13826 17 13827
subst 17314 17315 17229 17320 17321
= 16048 1368
refl 16044
law 17324
subst 17323 9521 11347 13832 17325
subst 17311 17312 17229 17322 17326
refl 17308
law 17328
subst 17310 16044 17229 17327 17329
= 17235 17191
= 17226 1
= 17226 1380
= 17225 1
= 1 16048
spec 13839 17 13840
subst 17335 16044 17194 17336 17325
subst 17334 16044 17312 17326 17337
subst 17334 17312 17315 17321 17338
subst 17334 17315 17229 17320 17339
refl 17195
law 17341
subst 17333 17194 17229 17340 17342
subst 17332 17267 17251 17275 17343
refl 17233
law 17345
subst 17331 17195 17251 17344 17346
subst 17301 17308 17302 17330 17347
subst 17301 17302 17231 17307 17348
refl 17234
law 17350
subst 17300 17233 17231 17349 17351
subst 17238 17239 17232 17299 17352
subst 17237 17234 17232 17353 17351
+ 17251 17251
+ 17303 17303
= 17356 1
+ 51 17252
+ 17240 17303
+ 51 17359
= 17360 238
refl 17358
law 17362
subst 17361 17252 17231 17266 17363
spec 17305 17251 17306
subst 17357 17358 17232 17364 17365
+ 17251 17195
+ 17303 17226
= 17368 17304
refl 17367
law 17370
subst 17369 17195 17251 17344 17371
+ 1 17226
= 17227 17373
+ 17195 17195
refl 17375
law 17376
subst 17374 17195 17251 17344 17377
subst 17228 17367 17355 17372 17378
subst 17228 17355 17232 17366 17379
subst 17228 17232 17234 17354 17380
subst 17193 17195 1358 17224 17381
subst 16043 16046 12187 17190 17382
+ 117 117
* 117 17384
* 132 133
+ 13376 1523
= 17386 17387
spec 14302 117 14303
spec 17388 117 17389
= 16039 1523
= 16038 1
* 5456 117
= 17149 1
+ 223 223
= 17153 1
+ 117 223
= 17156 133
spec 56 117 2866
refl 17397
law 17400
subst 17398 223 117 17399 17401
+ 1 17152
= 17153 17403
refl 17395
law 17405
subst 17404 223 117 17399 17406
subst 17396 17397 17384 17402 17407
spec 5480 117 5487
subst 17394 17395 17384 17408 17409
= 16038 12273
refl 16034
law 17412
subst 17411 221 5456 5507 17413
subst 17392 17393 17384 17410 17414
refl 16035
law 17416
subst 17391 16034 17384 17415 17417
subst 16040 17385 16041 17390 17418
subst 16040 16041 12187 17383 17419
mp 16036 16037 17420
intro 17421
mp 1857 2866 17422
* 221 17
* 117 17424
= 17425 1
spec 1859 17424 2866
* 132 16034
= 17428 1
mp 16053 2866 2866
intro 17430
intro 17431
mp 16055 17177 17432
intro 17433
dne 17434
subst 13343 1 16052 17435 13351
+ 13952 13952
+ 1 13445
= 16232 17438
refl 16052
law 17440
subst 17439 500 13952 13965 17441
subst 16233 16052 17437 17442 17441
+ 17 17
* 117 17444
* 132 17384
= 17446 1
+ 500 500
+ 12280 12280
= 17449 1
+ 13952 500
+ 13445 12280
+ 13445 1
= 17452 17453
refl 17451
law 17455
subst 17454 500 13952 13965 17456
+ 1 12280
= 17449 17458
refl 17448
law 17460
subst 17459 500 13952 13965 17461
subst 17450 17451 17437 17457 17462
* 132 118
+ 12280 1523
= 17464 17465
spec 14302 17 14303
spec 17466 17 17467
subst 17447 17448 17437 17463 17468
= 17428 1523
= 16034 1
* 5456 17
= 17393 1
* 51 17
+ 17474 17474
= 17395 1
+ 17 17474
= 17397 118
spec 56 17 2866
refl 17477
law 17480
subst 17478 17474 17 17479 17481
+ 1 223
= 17395 17483
refl 17475
law 17485
subst 17484 17474 17 17479 17486
subst 17476 17477 17444 17482 17487
spec 5480 17 5487
subst 17473 17475 17444 17488 17489
= 16034 1368
refl 17424
law 17492
subst 17491 221 5456 5507 17493
subst 17471 17472 17444 17490 17494
refl 17425
law 17496
subst 17470 17424 17444 17495 17497
subst 17429 17445 17437 17469 17498
subst 17429 17437 16052 17443 17499
subst 17429 16052 1 17436 17500
mp 17426 17427 17501
intro 17502
mp 1861 17423 17503
intro 17504
intro 17505
intro 17506
intro 17507
gen 17508
gen 17509
gen 17510
gen 17511
gen 17512
gen 17513
gen 17514
mp 1874 16033 17515
intro 17516
imp 14636 89
= 1334 10087
imp 17519 89
all 17520
imp 17521 89
* 132 8
= 17523 2462
spec 17520 8 2866
* 283 18
= 17526 1
+ 2507 1523
+ 9521 2460
= 17529 1
= 2471 133
refl 2518
law 17532
subst 17531 1523 17 2866 17533
+ 1 2460
= 17529 17535
refl 17528
law 17537
subst 17536 2507 117 2866 17538
subst 17530 2518 2462 17534 17539
= 14945 14942
spec 14449 5 14450
spec 17541 1 17542
subst 17527 17528 2462 17540 17543
mp 17524 17525 17544
intro 17545
mp 17522 2866 17546
intro 17547
gen 17548
mp 14632 2866 17549
intro 17550
dne 17551
mp 17518 2866 17552
intro 17553
gen 17554
mp 394 2866 17555
intro 17556
dne 17557
intro 17558
intro 17559
gen 17560
gen 17561
gen 17562
mp 1785 17517 17563
intro 17564
= 255 1887
imp 17566 89
all 17567
imp 17568 89
imp 17569 1659
all 17570
all 17571
all 17572
s 1278
* 17574 117
s 17575
= 1443 17576
imp 17577 89
all 17578
imp 17579 89
* 1 17576
+ 17581 295
= 132 17582
imp 17583 89
all 17584
imp 17585 89
imp 17586 89
imp 17580 17587
imp 17588 89
* 17574 5
s 17590
= 1459 17591
imp 17592 89
all 17593
imp 17594 89
* 1 17591
+ 17596 267
= 17 17597
imp 17598 89
all 17599
imp 17600 89
imp 17601 89
imp 17595 17602
imp 17603 89
imp 17604 89
imp 17589 17605
imp 17606 89
imp 17607 89
imp 17573 17608
imp 17609 89
imp 17610 89
imp 253 17611
imp 17612 89
imp 17613 89
imp 237 17614
imp 17615 89
imp 17616 89
all 17617
imp 17618 89
imp 17619 89
all 17620
imp 17621 89
imp 17622 89
all 17623
imp 17624 89
imp 17625 89
all 17626
imp 17627 89
+ 1399 1887
= 255 17629
imp 17630 89
all 17631
imp 17632 89
imp 17633 1659
all 17634
all 17635
all 17636
+ 894 1278
s 17638
* 17639 117
s 17640
= 939 17641
imp 17642 89
all 17643
imp 17644 89
* 1 17641
+ 17646 260
= 132 17647
imp 17648 89
all 17649
imp 17650 89
imp 17651 89
imp 17645 17652
imp 17653 89
* 17639 5
s 17655
= 956 17656
imp 17657 89
all 17658
imp 17659 89
* 1 17656
+ 17661 283
= 17 17662
imp 17663 89
all 17664
imp 17665 89
imp 17666 89
imp 17660 17667
imp 17668 89
imp 17669 89
imp 17654 17670
imp 17671 89
imp 17672 89
imp 17637 17673
imp 17674 89
imp 17675 89
imp 253 17676
imp 17677 89
imp 17678 89
imp 237 17679
imp 17680 89
imp 17681 89
all 17682
imp 17683 89
imp 17684 89
all 17685
imp 17686 89
imp 17687 89
all 17688
imp 17689 89
imp 17690 89
all 17691
imp 17692 89
imp 17693 1759
imp 17628 17694
all 17695
all 17696
all 17697
all 17698
imp 1765 17699
all 17700
imp 259 16276
all 17702
all 17703
all 17704
= 1443 224
imp 17706 89
all 17707
imp 17708 89
+ 229 295
= 132 17710
imp 17711 89
all 17712
imp 17713 89
imp 17714 89
imp 17709 17715
imp 17716 89
= 1459 240
imp 17718 89
all 17719
imp 17720 89
+ 245 267
= 17 17722
imp 17723 89
all 17724
imp 17725 89
imp 17726 89
imp 17721 17727
imp 17728 89
imp 17729 89
imp 17717 17730
imp 17731 89
imp 17732 89
imp 17705 17733
imp 17734 89
imp 17735 89
imp 253 17736
imp 17737 89
imp 17738 89
imp 237 17739
imp 17740 89
imp 17741 89
all 17742
imp 17743 89
imp 17744 89
all 17745
imp 17746 89
imp 17747 89
all 17748
imp 17749 89
imp 17750 89
all 17751
imp 17752 89
+ 1234 0
= 255 17754
imp 17755 89
all 17756
imp 17757 89
imp 17758 16276
all 17759
all 17760
all 17761
+ 896 0
s 17763
* 17764 117
s 17765
= 939 17766
imp 17767 89
all 17768
imp 17769 89
* 1 17766
+ 17771 260
= 132 17772
imp 17773 89
all 17774
imp 17775 89
imp 17776 89
imp 17770 17777
imp 17778 89
* 17764 5
s 17780
= 956 17781
imp 17782 89
all 17783
imp 17784 89
* 1 17781
+ 17786 283
= 17 17787
imp 17788 89
all 17789
imp 17790 89
imp 17791 89
imp 17785 17792
imp 17793 89
imp 17794 89
imp 17779 17795
imp 17796 89
imp 17797 89
imp 17762 17798
imp 17799 89
imp 17800 89
imp 253 17801
imp 17802 89
imp 17803 89
imp 237 17804
imp 17805 89
imp 17806 89
all 17807
imp 17808 89
imp 17809 89
all 17810
imp 17811 89
imp 17812 89
all 17813
imp 17814 89
imp 17815 89
all 17816
imp 17817 89
* 12542 17
+ 1754 17819
= 5 17820
imp 17821 12283
imp 17822 89
imp 17818 17823
imp 17753 17824
all 17825
all 17826
all 17827
all 17828
ind 1765
* 1006 117
+ 9509 17831
= 17 17832
= 117 51
imp 14646 89
imp 17834 17835
imp 259 1659
all 17837
all 17838
all 17839
= 1903 224
imp 17841 89
all 17842
imp 17843 89
+ 229 293
= 132 17845
imp 17846 89
all 17847
imp 17848 89
imp 17849 89
imp 17844 17850
imp 17851 89
imp 17852 1150
imp 17853 89
imp 17854 89
imp 17840 17855
imp 17856 89
imp 17857 89
imp 253 17858
imp 17859 89
imp 17860 89
imp 237 17861
imp 17862 89
imp 17863 89
all 17864
imp 17865 89
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
= 132 51
imp 17876 197
imp 17877 89
imp 17875 17878
imp 259 2152
all 17880
all 17881
all 17882
imp 17883 1153
imp 17884 89
imp 17885 89
imp 253 17886
imp 17887 89
imp 17888 89
imp 237 17889
imp 17890 89
imp 17891 89
all 17892
imp 17893 89
imp 17894 89
all 17895
imp 17896 89
imp 17897 89
all 17898
imp 17899 89
imp 17900 89
all 17901
imp 17902 89
imp 17903 1176
all 17904
+ 2635 1085
s 17906
+ 17907 1
= 17908 302
imp 17909 89
all 17910
imp 17911 89
+ 307 17906
= 267 17913
imp 17914 89
all 17915
imp 17916 89
imp 17917 89
imp 17912 17918
imp 17919 89
imp 17920 2668
imp 17921 89
imp 292 17922
imp 276 17923
imp 259 17924
all 17925
all 17926
all 17927
imp 17928 1153
imp 17929 89
imp 17930 89
imp 253 17931
imp 17932 89
imp 17933 89
imp 237 17934
imp 17935 89
imp 17936 89
all 17937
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
imp 17948 1176
all 17949
all 17950
spec 1180 295 2866
spec 17951 267 17952
spec 17905 117 17953
spec 17879 17 17954
mp 17753 17955 2866
mp 17834 2866 2866
intro 17957
intro 17958
mp 17836 17956 17959
intro 17960
dne 17961
subst 15094 117 51 17962 15669
* 1006 1
+ 13808 17964
= 17 17965
mp 14646 2866 2866
intro 17967
intro 17968
mp 17836 17956 17969
intro 17970
dne 17971
subst 14651 17 0 17972 14653
* 12542 0
+ 13805 17974
* 1006 0
+ 13808 17976
= 1 17977
= 17977 1
+ 283 0
add0 283
law 17981
+ 283 17974
+ 260 17976
= 17984 5782
= 17976 1
* 17257 0
mul0 17257
law 17988
* 1 0
= 17976 17990
spec 9681 132 9682
refl 17974
law 17993
subst 17991 12542 17257 17992 17994
subst 17986 17987 0 17989 17995
refl 17983
law 17997
subst 17985 17974 0 17996 17998
+ 1 17976
= 17977 18000
refl 17975
law 18002
subst 18001 13805 283 13868 18003
subst 17979 17983 17980 17999 18004
subst 17979 17980 283 17982 18005
subst 17978 17975 283 18006 18003
= 5 283
imp 15094 89
imp 18008 18009
= 1459 1889
imp 18011 89
all 18012
imp 18013 89
+ 1894 267
= 132 18015
imp 18016 89
all 18017
imp 18018 89
imp 18019 89
imp 18014 18020
imp 18021 89
= 939 1905
imp 18023 89
all 18024
imp 18025 89
+ 1910 260
= 17 18027
imp 18028 89
all 18029
imp 18030 89
imp 18031 89
imp 18026 18032
imp 18033 89
imp 18034 89
imp 18022 18035
imp 18036 89
imp 18037 89
imp 1885 18038
imp 18039 89
imp 18040 89
imp 253 18041
imp 18042 89
imp 18043 89
imp 237 18044
imp 18045 89
imp 18046 89
all 18047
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
imp 1885 12889
imp 18059 89
imp 18060 89
imp 253 18061
imp 18062 89
imp 18063 89
imp 237 18064
imp 18065 89
imp 18066 89
all 18067
imp 18068 89
imp 18069 89
all 18070
imp 18071 89
imp 18072 89
all 18073
imp 18074 89
imp 18075 89
all 18076
imp 18077 89
= 17 260
imp 18079 192
imp 18080 89
imp 18078 18081
imp 18058 18082
imp 2319 1610
imp 16495 18084
all 18085
= 1459 2694
imp 18087 89
all 18088
imp 18089 89
+ 2699 267
= 17 18091
imp 18092 89
all 18093
imp 18094 89
imp 18095 89
imp 18090 18096
imp 18097 89
imp 18098 89
imp 11259 18099
imp 18100 89
imp 18101 89
imp 2676 18102
imp 18103 89
imp 18104 89
imp 253 18105
imp 18106 89
imp 18107 89
imp 237 18108
imp 18109 89
imp 18110 89
all 18111
imp 18112 89
imp 18113 89
all 18114
imp 18115 89
imp 18116 89
all 18117
imp 18118 89
imp 18119 89
all 18120
imp 18121 89
imp 2676 13695
imp 18123 89
imp 18124 89
imp 253 18125
imp 18126 89
imp 18127 89
imp 237 18128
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
= 132 5
imp 18143 1608
imp 18144 89
imp 18142 18145
imp 18122 18146
all 18147
all 18148
imp 7274 3745
imp 18150 89
imp 18151 89
imp 253 18152
imp 18153 89
imp 18154 89
imp 237 18155
imp 18156 89
imp 18157 89
all 18158
imp 18159 89
imp 18160 89
all 18161
imp 18162 89
imp 18163 89
all 18164
imp 18165 89
imp 18166 89
all 18167
imp 18168 89
imp 7274 6028
imp 18170 89
imp 18171 89
imp 253 18172
imp 18173 89
imp 18174 89
imp 237 18175
imp 18176 89
imp 18177 89
all 18178
imp 18179 89
imp 18180 89
all 18181
imp 18182 89
imp 18183 89
all 18184
imp 18185 89
imp 18186 89
all 18187
imp 18188 89
imp 18189 1610
imp 18169 18190
all 18191
all 18192
all 18193
imp 16842 1312
imp 18195 89
imp 18196 89
imp 253 18197
imp 18198 89
imp 18199 89
imp 237 18200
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
imp 18211 89
all 18212
imp 18213 89
imp 18214 1610
imp 16862 18215
all 18216
all 18217
all 18218
all 18219
+ 2953 1237
s 18221
+ 18222 1
= 18223 302
imp 18224 89
all 18225
imp 18226 89
+ 307 18221
= 267 18228
imp 18229 89
all 18230
imp 18231 89
imp 18232 89
imp 18227 18233
imp 18234 89
imp 18235 2986
imp 18236 89
imp 292 18237
imp 276 18238
imp 1233 18239
all 18240
all 18241
all 18242
imp 18243 1585
imp 18244 89
imp 18245 89
imp 253 18246
imp 18247 89
imp 18248 89
imp 237 18249
imp 18250 89
imp 18251 89
all 18252
imp 18253 89
imp 18254 89
all 18255
imp 18256 89
imp 18257 89
all 18258
imp 18259 89
imp 18260 89
all 18261
imp 18262 89
imp 18243 1312
imp 18264 89
imp 18265 89
imp 253 18266
imp 18267 89
imp 18268 89
imp 237 18269
imp 18270 89
imp 18271 89
all 18272
imp 18273 89
imp 18274 89
all 18275
imp 18276 89
imp 18277 89
all 18278
imp 18279 89
imp 18280 89
all 18281
imp 18282 89
imp 18283 1610
imp 18263 18284
all 18285
all 18286
all 18287
all 18288
all 18289
spec 1618 295 2866
spec 18290 267 18291
spec 18220 260 18292
spec 18194 5 18293
spec 18149 1 18294
spec 18086 283 18295
spec 18083 132 18296
imp 5268 1659
all 18298
all 18299
all 18300
imp 18301 13303
imp 18302 89
imp 18303 89
imp 253 18304
imp 18305 89
imp 18306 89
imp 237 18307
imp 18308 89
imp 18309 89
all 18310
imp 18311 89
imp 18312 89
all 18313
imp 18314 89
imp 18315 89
all 18316
imp 18317 89
imp 18318 89
all 18319
imp 18320 89
+ 260 0
add0 260
law 18323
subst 18321 18322 260 18324 2866
mp 16838 18297 18325
mp 16300 18326 2866
mp 18008 2866 2866
intro 18328
intro 18329
mp 18010 18327 18330
intro 18331
dne 18332
subst 1607 283 17975 18007 18333
subst 17966 0 17 17973 18334
subst 17833 51 117 17963 18335
mp 17821 2866 18336
+ 1749 1334
= 5 18338
+ 9509 13805
= 5 18340
* 283 0
+ 18342 14403
* 260 0
+ 18344 13805
= 1 18345
= 18345 1
spec 3 132 2866
+ 0 14403
+ 0 13805
= 18350 2
refl 18349
law 18352
subst 18351 14403 132 14438 18353
+ 1 13805
= 18345 18355
mul0 283
law 18357
refl 18343
law 18359
subst 18356 18342 0 18358 18360
subst 18347 18349 14663 18354 18361
subst 18347 14663 132 18348 18362
subst 18346 18343 132 18363 18360
mp 15094 2866 2866
intro 18365
intro 18366
mp 18010 18327 18367
intro 18368
dne 18369
subst 109 132 18343 18364 18370
subst 18341 0 17 17973 18371
subst 18339 51 117 17963 18372
mp 12282 18337 18373
intro 18374
intro 18375
intro 18376
gen 18377
gen 18378
gen 18379
gen 18380
mp 17829 17830 18381
imp 1946 2672
all 18383
all 18384
all 18385
imp 18386 2423
imp 18387 89
imp 18388 89
imp 253 18389
imp 18390 89
imp 18391 89
imp 237 18392
imp 18393 89
imp 18394 89
all 18395
imp 18396 89
imp 18397 89
all 18398
imp 18399 89
imp 18400 89
all 18401
imp 18402 89
imp 18403 89
all 18404
imp 18405 89
+ 1101 3127
= 283 18407
+ 5 10481
= 132 18409
imp 18410 89
imp 18408 18411
imp 18412 89
imp 18413 89
imp 18406 18414
imp 18415 89
imp 18416 89
all 18417
imp 18418 89
imp 18419 89
all 18420
= 255 2265
imp 18422 89
all 18423
imp 18424 89
imp 18425 2152
all 18426
all 18427
all 18428
s 996
* 18430 117
s 18431
= 1903 18432
imp 18433 89
all 18434
imp 18435 89
* 1 18432
+ 18437 293
= 132 18438
imp 18439 89
all 18440
imp 18441 89
imp 18442 89
imp 18436 18443
imp 18444 89
* 18430 5
s 18446
= 956 18447
imp 18448 89
all 18449
imp 18450 89
* 1 18447
+ 18452 283
= 17 18453
imp 18454 89
all 18455
imp 18456 89
imp 18457 89
imp 18451 18458
imp 18459 89
imp 18460 89
imp 18445 18461
imp 18462 89
imp 18463 89
imp 18429 18464
imp 18465 89
imp 18466 89
imp 253 18467
imp 18468 89
imp 18469 89
imp 237 18470
imp 18471 89
imp 18472 89
all 18473
imp 18474 89
imp 18475 89
all 18476
imp 18477 89
imp 18478 89
all 18479
imp 18480 89
imp 18481 89
all 18482
imp 18483 89
imp 1881 7069
all 18485
all 18486
all 18487
imp 18488 2815
imp 18489 89
imp 18490 89
imp 253 18491
imp 18492 89
imp 18493 89
imp 237 18494
imp 18495 89
imp 18496 89
all 18497
imp 18498 89
imp 18499 89
all 18500
imp 18501 89
imp 18502 89
all 18503
imp 18504 89
imp 18505 89
all 18506
imp 18507 89
+ 913 3148
= 260 18509
+ 5 5490
= 17 18511
imp 18512 89
imp 18510 18513
imp 18514 89
imp 18515 89
imp 18508 18516
imp 18517 89
imp 18518 89
all 18519
imp 18520 89
imp 18521 89
all 18522
imp 18523 89
imp 18484 18524
= 255 2677
imp 18526 89
all 18527
imp 18528 89
imp 18529 2672
all 18530
all 18531
all 18532
s 1951
* 18534 117
s 18535
= 939 18536
imp 18537 89
all 18538
imp 18539 89
* 1 18536
+ 18541 260
= 132 18542
imp 18543 89
all 18544
imp 18545 89
imp 18546 89
imp 18540 18547
imp 18548 89
* 18534 5
s 18550
= 956 18551
imp 18552 89
all 18553
imp 18554 89
* 1 18551
+ 18556 283
= 17 18557
imp 18558 89
all 18559
imp 18560 89
imp 18561 89
imp 18555 18562
imp 18563 89
imp 18564 89
imp 18549 18565
imp 18566 89
imp 18567 89
imp 18533 18568
imp 18569 89
imp 18570 89
imp 253 18571
imp 18572 89
imp 18573 89
imp 237 18574
imp 18575 89
imp 18576 89
all 18577
imp 18578 89
imp 18579 89
all 18580
imp 18581 89
imp 18582 89
all 18583
imp 18584 89
imp 18585 89
all 18586
imp 18587 89
* 5 1236
+ 18589 3170
= 117 18590
* 1 1236
+ 5 18592
= 17 18593
imp 18594 89
imp 18591 18595
imp 18596 89
imp 18597 89
imp 2946 18598
imp 18599 89
imp 18600 89
all 18601
imp 18602 89
imp 18603 89
all 18604
imp 18605 89
imp 18588 18606
all 18607
imp 1000 7069
all 18609
all 18610
all 18611
imp 18612 1209
imp 18613 89
imp 18614 89
imp 253 18615
imp 18616 89
imp 18617 89
imp 237 18618
imp 18619 89
imp 18620 89
all 18621
imp 18622 89
imp 18623 89
all 18624
imp 18625 89
imp 18626 89
all 18627
imp 18628 89
imp 18629 89
all 18630
imp 18631 89
imp 16928 1312
imp 18633 89
imp 18634 89
imp 253 18635
imp 18636 89
imp 18637 89
imp 237 18638
imp 18639 89
imp 18640 89
all 18641
imp 18642 89
imp 18643 89
all 18644
imp 18645 89
imp 18646 89
all 18647
imp 18648 89
imp 18649 89
all 18650
imp 18651 89
+ 1253 4310
= 117 18653
* 1 1234
+ 5 18655
= 17 18656
imp 18657 89
imp 18654 18658
imp 18659 89
imp 18660 89
imp 18652 18661
imp 18662 89
imp 18663 89
all 18664
imp 18665 89
imp 18666 89
all 18667
imp 18668 89
imp 18632 18669
all 18670
all 18671
imp 1000 7120
all 18673
all 18674
all 18675
imp 18676 1209
imp 18677 89
imp 18678 89
imp 253 18679
imp 18680 89
imp 18681 89
imp 237 18682
imp 18683 89
imp 18684 89
all 18685
imp 18686 89
imp 18687 89
all 18688
imp 18689 89
imp 18690 89
all 18691
imp 18692 89
imp 18693 89
all 18694
imp 18695 89
+ 3022 1237
s 18697
+ 18698 1
= 18699 302
imp 18700 89
all 18701
imp 18702 89
+ 307 18697
= 267 18704
imp 18705 89
all 18706
imp 18707 89
imp 18708 89
imp 18703 18709
imp 18710 89
imp 18711 3054
imp 18712 89
imp 292 18713
imp 276 18714
imp 1233 18715
all 18716
all 18717
all 18718
imp 18719 1312
imp 18720 89
imp 18721 89
imp 253 18722
imp 18723 89
imp 18724 89
imp 237 18725
imp 18726 89
imp 18727 89
all 18728
imp 18729 89
imp 18730 89
all 18731
imp 18732 89
imp 18733 89
all 18734
imp 18735 89
imp 18736 89
all 18737
imp 18738 89
+ 1417 1334
= 117 18740
* 1 1399
+ 5 18742
= 17 18743
imp 18744 89
imp 18741 18745
imp 18746 89
imp 18747 89
imp 18739 18748
imp 18749 89
imp 18750 89
all 18751
imp 18752 89
imp 18753 89
all 18754
imp 18755 89
imp 18696 18756
all 18757
all 18758
all 18759
spec 1356 293 2866
spec 18760 295 18761
spec 18672 132 18762
spec 18608 117 18763
spec 18525 17 18764
mp 17628 18765 2866
* 16560 117
+ 12542 18767
= 17 18768
+ 1524 12460
= 5 18770
imp 18771 89
imp 18769 18772
imp 18773 89
* 16663 132
+ 1006 18775
= 117 18776
+ 9608 12537
= 17 18778
imp 18779 89
imp 18777 18780
imp 18781 89
+ 2634 1622
= 255 18783
imp 18784 89
all 18785
imp 18786 89
imp 18787 2922
all 18788
all 18789
all 18790
+ 1622 1236
s 18792
* 18793 117
s 18794
= 939 18795
imp 18796 89
all 18797
imp 18798 89
* 1 18795
+ 18800 260
= 132 18801
imp 18802 89
all 18803
imp 18804 89
imp 18805 89
imp 18799 18806
imp 18807 89
* 18793 5
s 18809
= 956 18810
imp 18811 89
all 18812
imp 18813 89
* 1 18810
+ 18815 283
= 17 18816
imp 18817 89
all 18818
imp 18819 89
imp 18820 89
imp 18814 18821
imp 18822 89
imp 18823 89
imp 18808 18824
imp 18825 89
imp 18826 89
imp 18791 18827
imp 18828 89
imp 18829 89
imp 253 18830
imp 18831 89
imp 18832 89
imp 237 18833
imp 18834 89
imp 18835 89
all 18836
imp 18837 89
imp 18838 89
all 18839
imp 18840 89
imp 18841 89
all 18842
imp 18843 89
imp 18844 89
all 18845
imp 18846 89
= 283 18590
= 132 18593
imp 18849 89
imp 18848 18850
imp 18851 89
imp 18852 89
imp 18847 18853
imp 18854 89
imp 18855 89
all 18856
imp 18857 89
imp 18858 89
all 18859
+ 1620 1234
s 18861
= 255 18862
imp 18863 89
all 18864
imp 18865 89
imp 18866 2672
all 18867
all 18868
all 18869
+ 1234 896
s 18871
s 18872
* 18873 117
s 18874
= 1443 18875
imp 18876 89
all 18877
imp 18878 89
* 1 18875
+ 18880 295
= 132 18881
imp 18882 89
all 18883
imp 18884 89
imp 18885 89
imp 18879 18886
imp 18887 89
* 18873 5
s 18889
= 1459 18890
imp 18891 89
all 18892
imp 18893 89
* 1 18890
+ 18895 267
= 17 18896
imp 18897 89
all 18898
imp 18899 89
imp 18900 89
imp 18894 18901
imp 18902 89
imp 18903 89
imp 18888 18904
imp 18905 89
imp 18906 89
imp 18870 18907
imp 18908 89
imp 18909 89
imp 253 18910
imp 18911 89
imp 18912 89
imp 237 18913
imp 18914 89
imp 18915 89
all 18916
imp 18917 89
imp 18918 89
all 18919
imp 18920 89
imp 18921 89
all 18922
imp 18923 89
imp 18924 89
all 18925
imp 18926 89
+ 2114 1399
s 18928
= 255 18929
imp 18930 89
all 18931
imp 18932 89
imp 18933 7069
all 18934
all 18935
all 18936
s 1684
s 18938
* 18939 117
s 18940
= 1903 18941
imp 18942 89
all 18943
imp 18944 89
* 1 18941
+ 18946 293
= 132 18947
imp 18948 89
all 18949
imp 18950 89
imp 18951 89
imp 18945 18952
imp 18953 89
* 18939 5
s 18955
= 956 18956
imp 18957 89
all 18958
imp 18959 89
* 1 18956
+ 18961 283
= 17 18962
imp 18963 89
all 18964
imp 18965 89
imp 18966 89
imp 18960 18967
imp 18968 89
imp 18969 89
imp 18954 18970
imp 18971 89
imp 18972 89
imp 18937 18973
imp 18974 89
imp 18975 89
imp 253 18976
imp 18977 89
imp 18978 89
imp 237 18979
imp 18980 89
imp 18981 89
all 18982
imp 18983 89
imp 18984 89
all 18985
imp 18986 89
imp 18987 89
all 18988
imp 18989 89
imp 18990 89
all 18991
imp 18992 89
+ 2885 1620
= 255 18994
imp 18995 89
all 18996
imp 18997 89
imp 18998 2990
all 18999
all 19000
all 19001
* 18862 117
s 19003
= 939 19004
imp 19005 89
all 19006
imp 19007 89
* 1 19004
+ 19009 260
= 132 19010
imp 19011 89
all 19012
imp 19013 89
imp 19014 89
imp 19008 19015
imp 19016 89
* 18862 5
s 19018
= 956 19019
imp 19020 89
all 19021
imp 19022 89
* 1 19019
+ 19024 283
= 17 19025
imp 19026 89
all 19027
imp 19028 89
imp 19029 89
imp 19023 19030
imp 19031 89
imp 19032 89
imp 19017 19033
imp 19034 89
imp 19035 89
imp 19002 19036
imp 19037 89
imp 19038 89
imp 253 19039
imp 19040 89
imp 19041 89
imp 237 19042
imp 19043 89
imp 19044 89
all 19045
imp 19046 89
imp 19047 89
all 19048
imp 19049 89
imp 19050 89
all 19051
imp 19052 89
imp 19053 89
all 19054
imp 19055 89
= 260 18653
imp 19057 18658
imp 19058 89
imp 19059 89
imp 19056 19060
imp 19061 89
imp 19062 89
all 19063
imp 19064 89
imp 19065 89
all 19066
imp 19067 89
imp 18993 19068
s 18783
= 255 19070
imp 19071 89
all 19072
imp 19073 89
imp 19074 2922
all 19075
all 19076
all 19077
s 18793
* 19079 117
s 19080
= 939 19081
imp 19082 89
all 19083
imp 19084 89
* 1 19081
+ 19086 260
= 132 19087
imp 19088 89
all 19089
imp 19090 89
imp 19091 89
imp 19085 19092
imp 19093 89
* 19079 5
s 19095
= 956 19096
imp 19097 89
all 19098
imp 19099 89
* 1 19096
+ 19101 283
= 17 19102
imp 19103 89
all 19104
imp 19105 89
imp 19106 89
imp 19100 19107
imp 19108 89
imp 19109 89
imp 19094 19110
imp 19111 89
imp 19112 89
imp 19078 19113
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
+ 2883 2114
= 255 19134
imp 19135 89
all 19136
imp 19137 89
imp 19138 3642
all 19139
all 19140
all 19141
* 18929 117
s 19143
= 939 19144
imp 19145 89
all 19146
imp 19147 89
* 1 19144
+ 19149 260
= 132 19150
imp 19151 89
all 19152
imp 19153 89
imp 19154 89
imp 19148 19155
imp 19156 89
* 18929 5
s 19158
= 956 19159
imp 19160 89
all 19161
imp 19162 89
* 1 19159
+ 19164 283
= 17 19165
imp 19166 89
all 19167
imp 19168 89
imp 19169 89
imp 19163 19170
imp 19171 89
imp 19172 89
imp 19157 19173
imp 19174 89
imp 19175 89
imp 19142 19176
imp 19177 89
imp 19178 89
imp 253 19179
imp 19180 89
imp 19181 89
imp 237 19182
imp 19183 89
imp 19184 89
all 19185
imp 19186 89
imp 19187 89
all 19188
imp 19189 89
imp 19190 89
all 19191
imp 19192 89
imp 19193 89
all 19194
imp 19195 89
+ 1417 4550
= 117 19197
imp 19198 18745
imp 19199 89
imp 19200 89
imp 19196 19201
imp 19202 89
imp 19203 89
all 19204
imp 19205 89
imp 19206 89
all 19207
imp 19208 89
imp 19133 19209
all 19210
imp 1000 2990
all 19212
all 19213
all 19214
imp 19215 1209
imp 19216 89
imp 19217 89
imp 253 19218
imp 19219 89
imp 19220 89
imp 237 19221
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
imp 12913 1312
imp 19236 89
imp 19237 89
imp 253 19238
imp 19239 89
imp 19240 89
imp 237 19241
imp 19242 89
imp 19243 89
all 19244
imp 19245 89
imp 19246 89
all 19247
imp 19248 89
imp 19249 89
all 19250
imp 19251 89
imp 19252 89
all 19253
imp 19254 89
+ 16256 11505
= 117 19256
* 1 1622
+ 5 19258
= 17 19259
imp 19260 89
imp 19257 19261
imp 19262 89
imp 19263 89
imp 19255 19264
imp 19265 89
imp 19266 89
all 19267
imp 19268 89
imp 19269 89
all 19270
imp 19271 89
imp 19235 19272
all 19273
all 19274
+ 293 260
imp 1000 3058
all 19277
all 19278
all 19279
imp 19280 1209
imp 19281 89
imp 19282 89
imp 253 19283
imp 19284 89
imp 19285 89
imp 237 19286
imp 19287 89
imp 19288 89
all 19289
imp 19290 89
imp 19291 89
all 19292
imp 19293 89
imp 19294 89
all 19295
imp 19296 89
imp 19297 89
all 19298
imp 19299 89
imp 15930 1312
imp 19301 89
imp 19302 89
imp 253 19303
imp 19304 89
imp 19305 89
imp 237 19306
imp 19307 89
imp 19308 89
all 19309
imp 19310 89
imp 19311 89
all 19312
imp 19313 89
imp 19314 89
all 19315
imp 19316 89
imp 19317 89
all 19318
imp 19319 89
+ 1639 1334
= 117 19321
* 1 1620
+ 5 19323
= 17 19324
imp 19325 89
imp 19322 19326
imp 19327 89
imp 19328 89
imp 19320 19329
imp 19330 89
imp 19331 89
all 19332
imp 19333 89
imp 19334 89
all 19335
imp 19336 89
imp 19300 19337
all 19338
all 19339
all 19340
spec 1356 896 2866
spec 19341 889 19342
spec 19275 19276 19343
spec 19211 117 19344
spec 19069 17 19345
+ 293 938
s 19276
+ 889 940
= 19349 1
+ 260 293
+ 51 19351
+ 889 267
s 19353
= 1 19354
= 19354 1
+ 19351 51
+ 267 889
+ 19358 51
= 19359 1
+ 51 293
+ 260 19361
+ 267 238
+ 51 9904
= 19363 19364
spec 9962 51 9963
spec 19365 293 19366
+ 260 2110
+ 267 2623
= 19369 9904
spec 8801 51 8802
refl 19368
law 19372
subst 19370 2110 19361 19371 19373
+ 19358 1
+ 267 5332
= 19375 19376
+ 295 5
+ 19378 1
= 19379 9958
all 19380
spec 23 260 2866
spec 19381 293 19382
spec 19377 51 19383
subst 19360 19368 19362 19374 19384
subst 19360 19362 19352 19367 19385
s 19351
= 1 19359
+ 19351 0
s 19389
+ 19358 0
s 19391
= 19392 198
add0 19351
law 19394
refl 19390
law 19396
subst 19393 19389 19351 19395 19397
addS 19351 0
law 19399
subst 19360 19390 19387 19398 19400
refl 19357
law 19402
subst 19388 19357 19387 19401 19403
= 19354 198
spec 8801 260 8802
refl 19348
law 19407
subst 19405 19276 19351 19406 19408
subst 19356 19387 19357 19404 19409
subst 19356 19357 19352 19386 19410
subst 19355 19348 19352 19411 19408
+ 51 260
+ 293 19413
+ 51 267
+ 889 19415
= 19416 1
+ 51 19276
+ 51 19353
= 19419 238
refl 19418
law 19421
subst 19420 19276 19351 19406 19422
+ 889 238
+ 51 5332
= 19424 19425
spec 8760 51 8761
spec 19426 260 19427
subst 19417 19418 19352 19423 19428
= 19349 5332
= 940 1
spec 9906 51 9907
+ 267 51
= 1 19433
= 19433 1
s 18322
+ 267 0
s 19437
= 19438 198
refl 19436
law 19440
subst 19439 18322 260 18324 19441
addS 260 0
law 19443
subst 19435 19436 938 19442 19444
refl 1393
law 19446
subst 19434 1393 938 19445 19447
subst 19431 1393 19413 19432 19448
refl 19347
law 19450
subst 19430 938 19413 19449 19451
subst 19350 19414 19352 19429 19452
subst 19350 19352 19348 19412 19453
subst 8731 19347 19348 19454 2866
mp 18927 19346 19455
* 896 295
* 19457 283
+ 16560 19458
= 132 19459
+ 13357 12639
= 117 19461
imp 19462 89
imp 19460 19463
imp 19464 89
* 894 293
* 19466 260
+ 16663 19467
= 283 19468
* 293 267
+ 13365 19470
= 132 19471
imp 19472 89
imp 19469 19473
imp 19474 89
* 1236 889
* 19476 267
+ 19457 19477
= 1 19478
= 1 260
refl 283
law 19481
subst 19480 283 18590 2866 19482
+ 18655 1237
= 19484 19478
* 19466 17
+ 12858 19486
= 5 19487
imp 19488 12866
imp 2926 2763
imp 19490 89
imp 19491 89
imp 253 19492
imp 19493 89
imp 19494 89
imp 237 19495
imp 19496 89
imp 19497 89
all 19498
imp 19499 89
imp 19500 89
all 19501
imp 19502 89
imp 19503 89
all 19504
imp 19505 89
imp 19506 89
all 19507
imp 19508 89
imp 3496 11275
imp 19510 89
imp 19511 89
imp 253 19512
imp 19513 89
imp 19514 89
imp 237 19515
imp 19516 89
imp 19517 89
all 19518
imp 19519 89
imp 19520 89
all 19521
imp 19522 89
imp 19523 89
all 19524
imp 19525 89
imp 19526 89
all 19527
imp 19528 89
= 1459 19004
imp 19530 89
all 19531
imp 19532 89
+ 19009 267
= 132 19534
imp 19535 89
all 19536
imp 19537 89
imp 19538 89
imp 19533 19539
imp 19540 89
imp 19541 19033
imp 19542 89
imp 19543 89
imp 19002 19544
imp 19545 89
imp 19546 89
imp 253 19547
imp 19548 89
imp 19549 89
imp 237 19550
imp 19551 89
imp 19552 89
all 19553
imp 19554 89
imp 19555 89
all 19556
imp 19557 89
imp 19558 89
all 19559
imp 19560 89
imp 19561 89
all 19562
imp 19563 89
* 19476 117
+ 10472 19565
= 17 19566
+ 12999 13477
= 1 19568
imp 19569 89
imp 19567 19570
imp 19571 89
imp 19564 19572
imp 19529 19573
imp 3710 5821
imp 19575 89
imp 19576 89
imp 253 19577
imp 19578 89
imp 19579 89
imp 237 19580
imp 19581 89
imp 19582 89
all 19583
imp 19584 89
imp 19585 89
all 19586
imp 19587 89
imp 19588 89
all 19589
imp 19590 89
imp 19591 89
all 19592
imp 19593 89
* 1234 896
* 19595 132
+ 10474 19596
= 5 19597
* 894 132
+ 19599 15083
= 1 19600
imp 19601 89
imp 19598 19602
imp 19603 89
imp 19196 19604
imp 19594 19605
all 19606
imp 5859 3981
imp 19608 89
imp 19609 89
imp 3956 19610
imp 19611 89
imp 19612 89
imp 253 19613
imp 19614 89
imp 19615 89
imp 237 19616
imp 19617 89
imp 19618 89
all 19619
imp 19620 89
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
imp 19627 89
all 19628
imp 19629 89
+ 2952 2634
= 255 19631
imp 19632 89
all 19633
imp 19634 89
imp 19635 3892
all 19636
all 19637
all 19638
* 19070 117
s 19640
= 939 19641
imp 19642 89
all 19643
imp 19644 89
* 1 19641
+ 19646 260
= 132 19647
imp 19648 89
all 19649
imp 19650 89
imp 19651 89
imp 19645 19652
imp 19653 89
* 19070 5
s 19655
= 956 19656
imp 19657 89
all 19658
imp 19659 89
* 1 19656
+ 19661 283
= 17 19662
imp 19663 89
all 19664
imp 19665 89
imp 19666 89
imp 19660 19667
imp 19668 89
imp 19669 89
imp 19654 19670
imp 19671 89
imp 19672 89
imp 19639 19673
imp 19674 89
imp 19675 89
imp 253 19676
imp 19677 89
imp 19678 89
imp 237 19679
imp 19680 89
imp 19681 89
all 19682
imp 19683 89
imp 19684 89
all 19685
imp 19686 89
imp 19687 89
all 19688
imp 19689 89
imp 19690 89
all 19691
imp 19692 89
* 1236 260
* 1399 894
* 19695 17
+ 19694 19696
= 5 19697
* 894 260
+ 10440 19699
= 1 19700
imp 19701 89
imp 19698 19702
imp 19703 89
imp 19693 19704
imp 19630 19705
all 19706
all 19707
+ 3021 2885
= 255 19709
imp 19710 89
all 19711
imp 19712 89
imp 19713 4131
all 19714
all 19715
all 19716
s 18994
* 19718 117
s 19719
= 939 19720
imp 19721 89
all 19722
imp 19723 89
* 1 19720
+ 19725 260
= 132 19726
imp 19727 89
all 19728
imp 19729 89
imp 19730 89
imp 19724 19731
imp 19732 89
* 19718 5
s 19734
= 956 19735
imp 19736 89
all 19737
imp 19738 89
* 1 19735
+ 19740 283
= 17 19741
imp 19742 89
all 19743
imp 19744 89
imp 19745 89
imp 19739 19746
imp 19747 89
imp 19748 89
imp 19733 19749
imp 19750 89
imp 19751 89
imp 19717 19752
imp 19753 89
imp 19754 89
imp 253 19755
imp 19756 89
imp 19757 89
imp 237 19758
imp 19759 89
imp 19760 89
all 19761
imp 19762 89
imp 19763 89
all 19764
imp 19765 89
imp 19766 89
all 19767
imp 19768 89
imp 19769 89
all 19770
imp 19771 89
* 1234 117
* 1622 1236
* 19774 17
+ 19773 19775
= 5 19776
* 1234 17
+ 19778 15203
= 1 19779
imp 19780 89
imp 19777 19781
imp 19782 89
imp 19772 19783
imp 4243 19784
all 19785
all 19786
all 19787
spec 19788 117 2866
spec 19708 17 19789
spec 19607 5 19790
spec 19574 1 19791
mp 19509 19792 2866
mp 18847 19793 2866
mp 19488 2866 2866
intro 19795
intro 19796
mp 19489 19794 19797
intro 19798
dne 19799
subst 12278 5 19487 19800 13337
* 19566 1234
+ 19802 4310
= 19803 19478
mp 12865 2866 2866
intro 19805
intro 19806
mp 19489 19794 19807
intro 19808
dne 19809
subst 13343 1 12864 19810 13351
* 1236 19568
+ 19802 19812
+ 3148 19477
= 19813 19814
* 117 1236
+ 19816 15191
= 1 295
refl 267
law 19819
subst 19818 267 19817 2866 19820
* 132 1234
+ 19822 15203
* 896 19823
* 19476 1
+ 19824 19825
= 19813 19826
* 17 1236
+ 117 19828
= 1 267
refl 260
law 19831
subst 19830 260 19829 2866 19832
= 19813 1
* 894 1236
* 293 19835
* 17 19836
* 889 894
* 17 19838
* 293 894
* 117 19840
* 889 1236
* 117 19842
+ 19841 19843
+ 19839 19844
+ 19837 19845
* 889 19817
* 19466 19829
+ 19847 19848
* 117 1234
+ 132 19850
* 19476 19851
+ 19824 19852
= 1 19853
= 19853 1
+ 19839 19843
+ 19837 19841
+ 19856 19857
* 896 1236
* 117 19859
* 896 1234
* 132 19861
+ 19860 19862
* 1236 1234
* 889 19864
* 117 19865
* 132 19842
+ 19866 19867
+ 19863 19868
= 19869 1
+ 19837 19844
+ 19839 19871
+ 19866 1
+ 19860 19873
+ 19860 1
+ 19866 19875
= 19874 19876
* 894 1234
* 132 19878
+ 19879 8
+ 19879 1
+ 5 19881
= 19880 19882
all 19883
spec 34 19839 2866
spec 19884 19837 19885
spec 19877 19844 19886
+ 19843 19857
+ 19839 19888
+ 19862 19868
+ 19860 19890
= 19891 19875
= 19890 1
+ 19843 19841
+ 19837 19894
+ 19862 19867
+ 19866 19896
= 19897 19873
+ 19862 1
+ 1 19862
= 19899 19900
spec 15 19843 2866
spec 19901 19841 19902
refl 19895
law 19904
subst 19898 19894 19844 19903 19905
+ 19862 19873
+ 19866 19899
= 19907 19908
* 894 1399
* 283 19910
+ 19911 8
+ 19911 1
+ 5 19913
= 19912 19914
all 19915
spec 34 19843 2866
spec 19916 19837 19917
spec 19909 19841 19918
subst 19893 19895 19871 19906 19919
refl 19889
law 19921
subst 19892 19888 19871 19920 19922
+ 19863 1
+ 19860 19899
= 19924 19925
+ 19879 5
+ 19927 1
= 19928 19880
all 19929
spec 23 19839 2866
spec 19930 19843 19931
spec 19926 19857 19932
subst 19870 19889 19872 19923 19933
subst 19870 19872 19846 19887 19934
+ 19856 19848
+ 19863 19852
= 19937 19924
= 19852 1
+ 19828 117
* 19840 19940
+ 19850 132
* 19842 19942
= 19943 1
* 19840 19828
* 19840 117
+ 19945 19946
* 19842 19850
* 19842 132
+ 19948 19949
= 19950 1
+ 19837 19946
+ 19866 19949
= 19953 19873
= 19949 1
* 117 894
* 293 19956
* 132 1236
* 889 19958
= 19959 1
* 9784 894
spec 14147 894 14148
* 12753 894
* 13477 1236
= 19964 18592
refl 19963
law 19966
subst 19965 12753 9784 13482 19967
= 1 19964
spec 14159 894 14160
subst 19969 19963 19957 19970 19967
subst 19960 19963 19961 19968 19971
subst 19960 19961 19841 19962 19972
* 894 117
* 293 19974
* 1236 132
* 889 19976
= 19977 3127
= 4310 18592
spec 66 894 2866
spec 19979 117 19980
refl 19975
law 19982
subst 19978 19974 19956 19981 19983
* 19842 1
* 889 4310
= 19985 19986
spec 13920 894 13921
spec 19987 117 19988
subst 19955 19975 19957 19984 19989
subst 19955 19957 19841 19973 19990
refl 19952
law 19992
subst 19954 19946 19841 19991 19993
+ 1 19949
= 19950 19995
= 19948 1
* 17 19835
* 293 19998
* 117 19864
* 889 20000
= 20001 1
* 294 19835
spec 13904 19835 13905
* 12758 19835
* 12858 19864
* 1 19864
= 20006 20007
refl 20005
law 20009
subst 20008 12758 294 13571 20010
= 1 20006
spec 13916 19835 13922
subst 20012 20005 19999 20013 20010
subst 20002 20005 20003 20011 20014
subst 20002 20003 19837 20004 20015
* 894 19828
* 293 20017
* 1236 19850
* 889 20019
= 20020 3127
= 20019 1
* 895 1236
* 19816 1
* 117 4310
= 20024 20025
spec 13502 894 13503
spec 20026 1236 20027
* 15191 1236
* 15203 1234
= 20030 18655
spec 19979 17 19980
refl 20029
law 20033
subst 20031 15191 895 20032 20034
= 1 20030
* 15203 1
* 1236 391
= 20037 20038
* 1401 1
* 1234 59
= 20040 20041
all 20042
spec 86 894 2866
spec 20043 17 20044
spec 20039 1236 20045
subst 20036 20029 20017 20046 20034
subst 20022 20029 20023 20035 20047
subst 20022 20023 19998 20028 20048
refl 20018
law 20050
subst 20021 20017 19998 20049 20051
spec 19987 19828 19988
subst 19997 20018 19999 20052 20053
subst 19997 19999 19837 20016 20054
refl 19947
law 20056
subst 19996 19945 19837 20055 20057
subst 19951 19952 19857 19994 20058
+ 19850 1
* 19842 20060
+ 19948 19985
= 20061 20062
* 19861 8
* 19861 5
* 19861 1
+ 20065 20066
= 20064 20067
all 20068
spec 74 19840 2866
spec 20069 19828 20070
spec 20063 117 20071
subst 19944 19947 19857 20059 20072
* 19840 19829
* 19842 19851
= 20075 19985
spec 9996 19828 9997
refl 20074
law 20078
subst 20076 19829 19940 20077 20079
* 1 19851
= 19852 20081
spec 19979 293 19980
refl 19848
law 20084
subst 20082 19466 19840 20083 20085
subst 19939 20074 19941 20080 20086
subst 19939 19941 19857 20073 20087
refl 19936
law 20089
subst 19938 19848 19857 20088 20090
+ 1 19852
= 19853 20092
= 19824 1
+ 895 19816
* 889 20095
+ 19816 19822
* 896 20097
= 20098 1
* 889 895
* 889 19816
+ 20100 20101
* 896 19816
* 896 19822
+ 20103 20104
= 20105 1
+ 19839 20101
+ 19860 20104
= 20108 19875
= 20104 1
* 13542 1236
* 10477 1
* 132 3148
= 20112 20113
spec 13424 889 13425
spec 20114 1236 20115
* 12858 1236
* 10472 1234
= 20118 18655
spec 15712 117 15713
refl 20117
law 20121
subst 20119 12858 13542 20120 20122
= 1 20118
* 10472 1
* 896 1523
= 20125 20126
* 3168 1
* 894 59
= 20128 20129
all 20130
spec 86 889 2866
spec 20131 117 20132
spec 20127 1236 20133
subst 20124 20117 20101 20134 20122
subst 20110 20117 20111 20123 20135
subst 20110 20111 19843 20116 20136
refl 20107
law 20138
subst 20109 20101 19843 20137 20139
+ 1 20104
= 20105 20141
= 20103 1
* 17 889
* 20144 894
* 117 896
* 20146 1
* 117 3148
= 20147 20148
spec 13502 889 13503
spec 20149 894 20150
* 12863 894
* 12999 1236
= 20153 18592
spec 15712 17 15713
refl 20152
law 20156
subst 20154 12863 20144 20155 20157
= 1 20153
* 12999 1
* 896 391
= 20160 20161
spec 20131 17 20132
spec 20162 894 20163
subst 20159 20152 20100 20164 20157
subst 20143 20152 20145 20158 20165
subst 20143 20145 19839 20151 20166
refl 20102
law 20168
subst 20142 20100 19839 20167 20169
subst 20106 20107 19856 20140 20170
+ 19816 1
* 896 20172
+ 20103 3148
= 20173 20174
* 894 8
+ 3168 3170
= 20176 20177
all 20178
spec 74 889 2866
spec 20179 895 20180
spec 20175 19816 20181
subst 20099 20102 19856 20171 20182
= 19824 3148
= 19823 1
+ 19816 895
+ 19822 1
+ 1 19822
= 20187 20188
spec 15 19816 2866
spec 20189 895 20190
= 19823 20187
refl 19817
law 20193
subst 20192 15191 895 20032 20194
subst 20185 20186 20095 20191 20195
refl 19847
law 20197
subst 20184 19817 20095 20196 20198
subst 20094 20096 19856 20183 20199
refl 19849
law 20201
subst 20093 19847 19856 20200 20202
subst 19855 19936 19858 20091 20203
subst 19855 19858 19846 19935 20204
subst 19854 19849 19846 20205 20202
+ 19837 19843
+ 19839 19841
+ 20207 20208
+ 19866 19862
+ 19860 19867
+ 20210 20211
= 20212 1
+ 19843 20208
+ 19837 20214
+ 19862 20211
+ 19866 20216
= 20217 19873
= 20216 1
+ 19839 19894
+ 19860 19896
= 20221 19875
refl 20220
law 20223
subst 20222 19894 19844 19903 20224
+ 19862 19875
= 20226 19925
spec 19916 19839 19917
spec 20227 19841 20228
subst 20219 20220 19845 20225 20229
refl 20215
law 20231
subst 20218 20214 19845 20230 20232
+ 20210 1
= 20234 19908
* 1234 1399
* 896 20236
* 132 20237
+ 20238 5
+ 20239 1
+ 20238 8
= 20240 20241
all 20242
spec 23 19837 2866
spec 20243 19843 20244
spec 20235 20208 20245
subst 20213 20215 19846 20233 20246
* 894 12864
+ 20207 20248
+ 20210 19812
= 20250 20234
= 19812 1
+ 20144 9784
* 894 20253
+ 20146 13442
* 1236 20255
= 20256 1
* 894 20144
* 894 9784
+ 20258 20259
* 1236 20146
* 1236 13442
+ 20261 20262
= 20263 1
+ 19839 20259
+ 19860 20262
= 20266 19875
= 20262 1
* 117 19466
* 132 19476
= 20270 1523
refl 20269
law 20272
subst 20271 19466 19840 20083 20273
* 19956 293
* 19958 1
* 132 4310
= 20276 20277
spec 13424 894 13425
spec 20278 293 20279
* 19974 293
* 19976 889
= 20282 8835
refl 20281
law 20284
subst 20283 19974 19956 19981 20285
= 1 20282
* 19976 1
* 1236 1523
= 20288 20289
spec 20043 117 20044
spec 20290 293 20291
subst 20287 20281 20259 20292 20285
subst 20268 20281 20275 20286 20293
subst 20268 20275 20269 20280 20294
subst 20268 20269 19841 20274 20295
refl 20265
law 20297
subst 20267 20259 19841 20296 20298
+ 1 20262
= 20263 20300
= 20261 1
* 894 889
* 17 20303
* 1236 896
* 117 20305
= 20306 391
spec 19979 889 19980
refl 20304
law 20309
subst 20307 20303 19838 20308 20310
* 895 889
spec 20026 889 20027
* 15191 889
* 15203 896
= 20315 10481
refl 20314
law 20317
subst 20316 15191 895 20032 20318
= 1 20315
spec 20039 889 20045
subst 20320 20314 20258 20321 20318
subst 20302 20314 20312 20319 20322
subst 20302 20312 20304 20313 20323
subst 20302 20304 19839 20311 20324
refl 20260
law 20326
subst 20301 20258 19839 20325 20327
subst 20264 20265 20208 20299 20328
+ 20146 1
* 1236 20330
+ 20261 4310
= 20331 20332
* 1234 8
+ 1401 4550
= 20334 20335
all 20336
spec 74 894 2866
spec 20337 20144 20338
spec 20333 9784 20339
subst 20257 20260 20208 20329 20340
= 19812 4310
= 19568 1
+ 20144 12753
+ 20146 13477
= 20345 20330
refl 20344
law 20347
subst 20346 12753 9784 13482 20348
+ 1 13477
= 19568 20350
refl 12864
law 20352
subst 20351 12863 20144 20155 20353
subst 20343 20344 20253 20349 20354
refl 20248
law 20356
subst 20342 12864 20253 20355 20357
subst 20252 20254 20208 20341 20358
refl 20249
law 20360
subst 20251 20248 20208 20359 20361
+ 1 19812
= 19813 20363
* 19487 1236
= 19802 1
* 17 19840
+ 20367 13542
* 20368 1236
+ 19843 10477
* 20370 1234
= 20371 1
* 20367 1236
+ 20373 20111
* 19843 1234
* 10477 1234
+ 20375 20376
= 20377 1
+ 19837 20111
+ 19866 20376
= 20380 19873
refl 20379
law 20382
subst 20381 20111 19843 20116 20383
+ 1 20376
= 20377 20385
= 20375 1
* 19840 1236
* 17 20388
* 19842 1234
* 117 20390
= 20391 391
spec 19987 1236 19988
refl 20389
law 20394
subst 20392 20388 19836 20393 20395
* 19843 1
* 117 19985
= 20397 20398
spec 13502 19840 13503
spec 20399 1236 20400
subst 20387 20389 19837 20396 20401
refl 20374
law 20403
subst 20386 20373 19837 20402 20404
subst 20378 20379 20207 20384 20405
* 20370 1
+ 20397 20112
= 20407 20408
+ 19862 5
* 20410 1
* 19862 1
+ 20412 59
= 20411 20413
all 20414
spec 80 20367 2866
spec 20415 13542 20416
spec 20409 1236 20417
subst 20372 20374 20207 20406 20418
= 19802 18655
= 19566 1
+ 13542 20367
+ 10477 1
+ 1 10477
= 20423 20424
spec 15 13542 2866
spec 20425 20367 20426
+ 13542 19486
+ 10477 19565
= 20429 20423
= 19565 1
* 19840 17
* 19842 117
= 20433 1
* 293 895
= 20101 1
* 294 894
spec 13904 894 13905
* 12758 894
= 20117 18592
refl 20439
law 20441
subst 20440 12758 294 13571 20442
= 1 20117
spec 13916 894 13922
subst 20444 20439 20435 20445 20442
subst 20436 20439 20437 20443 20446
subst 20436 20437 20367 20438 20447
* 293 15191
* 889 15203
= 20450 3127
refl 20449
law 20452
subst 20451 15191 895 20032 20453
spec 19987 17 19988
subst 20434 20449 20435 20454 20455
subst 20434 20435 20367 20448 20456
= 19565 1368
refl 19486
law 20459
subst 20458 19466 19840 20083 20460
subst 20431 20432 20367 20457 20461
refl 20428
law 20463
subst 20430 19486 20367 20462 20464
+ 1 19565
= 19566 20466
refl 19487
law 20468
subst 20467 12858 13542 20120 20469
subst 20421 20428 20422 20465 20470
subst 20421 20422 20368 20427 20471
refl 20365
law 20473
subst 20420 19487 20368 20472 20474
subst 20366 20369 20207 20419 20475
+ 20365 20248
refl 20477
law 20478
subst 20364 20365 20207 20476 20479
subst 19834 20249 20209 20362 20480
subst 19834 20209 19846 20247 20481
subst 19834 19846 19849 20206 20482
subst 19827 19829 260 19833 20483
subst 19815 19817 267 19821 20484
subst 19804 12864 1 19811 20485
subst 19485 19487 5 19801 20486
subst 19479 18590 283 19483 20487
mp 19469 2866 20488
* 896 267
* 889 295
+ 20490 20491
= 1 20492
= 1 283
refl 132
law 20495
subst 20494 132 18593 2866 20496
+ 1 1253
= 20498 20492
+ 19566 18655
= 20500 20492
* 19568 1234
+ 19566 20502
+ 20490 3127
= 20503 20504
* 889 19823
+ 3148 20506
= 20503 20507
= 20503 1
* 17 19842
* 293 1236
* 117 20511
+ 20512 13542
+ 20510 20513
+ 20367 20514
* 889 19829
* 293 19817
+ 20516 20517
* 896 19851
+ 20519 20506
= 1 20520
= 20520 1
+ 20510 13542
+ 20367 20512
+ 20523 20524
* 117 19861
+ 20526 10477
* 889 1234
* 132 20528
+ 19843 20529
+ 20527 20530
= 20531 1
+ 20367 20513
+ 20510 20533
+ 19843 1
+ 20526 20535
+ 20526 1
+ 19843 20537
= 20536 20538
* 132 19910
+ 20540 8
+ 20540 1
+ 5 20542
= 20541 20543
all 20544
spec 34 20510 2866
spec 20545 20367 20546
spec 20539 20513 20547
+ 13542 20524
+ 20510 20549
+ 10477 20530
+ 20526 20551
= 20552 20537
= 20551 1
+ 13542 20512
+ 20367 20555
+ 10477 20529
+ 19843 20557
= 20558 20535
spec 20425 20512 20426
refl 20556
law 20561
subst 20559 20555 20513 20560 20562
+ 10477 20535
+ 19843 20423
= 20564 20565
+ 11159 8
+ 11159 1
+ 5 20568
= 20567 20569
all 20570
spec 34 13542 2866
spec 20571 20367 20572
spec 20566 20512 20573
subst 20554 20556 20533 20563 20574
refl 20550
law 20576
subst 20553 20549 20533 20575 20577
+ 20527 1
+ 20526 20423
= 20579 20580
+ 20540 5
+ 20582 1
= 20583 20541
all 20584
spec 23 20510 2866
spec 20585 13542 20586
spec 20581 20524 20587
subst 20532 20550 20534 20578 20588
subst 20532 20534 20515 20548 20589
+ 20523 20517
+ 20527 20506
= 20592 20579
= 20506 1
* 293 20095
* 889 20097
= 20596 1
* 293 19816
+ 20435 20598
* 889 19822
+ 20101 20600
= 20601 1
+ 20367 20598
+ 19843 20600
= 20604 20535
= 20600 1
* 9784 1236
spec 14147 1236 14148
* 12753 1236
* 13477 1234
= 20610 18655
refl 20609
law 20612
subst 20611 12753 9784 13482 20613
= 1 20610
spec 14159 1236 14160
subst 20615 20609 20598 20616 20613
subst 20606 20609 20607 20614 20617
subst 20606 20607 20512 20608 20618
refl 20603
law 20620
subst 20605 20598 20512 20619 20621
+ 1 20600
= 20601 20623
refl 20599
law 20625
subst 20624 20435 20367 20448 20626
subst 20602 20603 20524 20622 20627
* 889 20172
+ 20101 3127
= 20629 20630
spec 14203 895 14204
spec 20631 19816 20632
subst 20597 20599 20524 20628 20633
= 20506 3127
refl 20517
law 20636
subst 20635 19817 20095 20196 20637
subst 20594 20595 20524 20634 20638
refl 20591
law 20640
subst 20593 20517 20524 20639 20641
+ 1 20506
= 20520 20643
= 20519 1
* 889 19940
* 896 19942
= 20647 1
* 889 19828
+ 20649 12858
* 896 19850
+ 20651 10472
= 20652 1
+ 20510 12858
+ 20526 10472
= 20655 20537
refl 20654
law 20657
subst 20656 12858 13542 20120 20658
+ 1 10472
= 20652 20660
= 20651 1
* 20144 1236
spec 20149 1236 20150
* 12863 1236
* 12999 1234
= 20666 18655
refl 20665
law 20668
subst 20667 12863 20144 20155 20669
= 1 20666
spec 20162 1236 20163
subst 20671 20665 20649 20672 20669
subst 20662 20665 20663 20670 20673
subst 20662 20663 20510 20664 20674
refl 20650
law 20676
subst 20661 20649 20510 20675 20677
subst 20653 20654 20523 20659 20678
* 896 20060
+ 20651 3148
= 20680 20681
spec 20179 19828 20180
spec 20682 117 20683
subst 20648 20650 20523 20679 20684
= 20519 3148
refl 20516
law 20687
subst 20686 19829 19940 20077 20688
subst 20645 20646 20523 20685 20689
refl 20518
law 20691
subst 20644 20516 20523 20690 20692
subst 20522 20591 20525 20642 20693
subst 20522 20525 20515 20590 20694
subst 20521 20518 20515 20695 20692
+ 20510 20512
+ 20368 20697
+ 20526 20529
+ 20370 20699
= 20700 1
+ 13542 20697
+ 20367 20702
+ 10477 20699
+ 19843 20704
= 20705 20535
= 20704 1
+ 20510 20555
+ 20526 20557
= 20709 20537
refl 20708
law 20711
subst 20710 20555 20513 20560 20712
+ 10477 20537
= 20714 20580
spec 20571 20510 20572
spec 20715 20512 20716
subst 20707 20708 20514 20713 20717
refl 20703
law 20719
subst 20706 20702 20514 20718 20720
+ 20370 1
= 20722 20565
+ 20410 1
+ 19862 8
= 20724 20725
all 20726
spec 23 20367 2866
spec 20727 13542 20728
spec 20723 20697 20729
subst 20701 20703 20515 20721 20730
* 12864 1236
+ 20368 20732
+ 20370 20502
= 20734 20722
= 20502 1
* 20253 1236
* 20255 1234
= 20738 1
+ 20663 20607
* 20146 1234
* 13442 1234
+ 20741 20742
= 20743 1
+ 20510 20607
+ 20526 20742
= 20746 20537
refl 20745
law 20748
subst 20747 20607 20512 20608 20749
+ 1 20742
= 20743 20751
refl 20740
law 20753
subst 20752 20663 20510 20664 20754
subst 20744 20745 20697 20750 20755
* 20255 1
+ 20147 14145
= 20757 20758
* 132 894
+ 20760 5
* 20761 1
* 20760 1
+ 20763 59
= 20762 20764
all 20765
spec 80 20144 2866
spec 20766 9784 20767
spec 20759 1236 20768
subst 20739 20740 20697 20756 20769
= 20502 18655
refl 20732
law 20772
subst 20771 12864 20253 20355 20773
subst 20736 20737 20697 20770 20774
refl 20733
law 20776
subst 20735 20732 20697 20775 20777
+ 1 20502
= 20503 20779
+ 19487 20732
refl 20781
law 20782
subst 20780 19487 20368 20472 20783
subst 20509 20733 20698 20778 20784
subst 20509 20698 20515 20731 20785
subst 20509 20515 20518 20696 20786
subst 20508 19829 260 19833 20787
subst 20505 19817 267 19821 20788
subst 20501 12864 1 19811 20789
subst 20499 19487 5 19801 20790
subst 20493 18593 132 20497 20791
mp 19472 20489 20792
intro 20793
intro 20794
mp 18849 2866 2866
intro 20796
intro 20797
mp 18851 2866 20798
intro 20799
dne 20800
mp 18849 20795 20801
intro 20802
mp 18848 2866 2866
intro 20804
intro 20805
mp 18851 2866 20806
intro 20807
dne 20808
mp 18848 20803 20809
intro 20810
mp 18852 2866 2866
intro 20812
intro 20813
mp 18854 2866 20814
intro 20815
dne 20816
mp 18852 20811 20817
intro 20818
mp 18847 2866 2866
intro 20820
intro 20821
mp 18854 2866 20822
intro 20823
dne 20824
mp 18847 20819 20825
intro 20826
mp 18855 20827 2866
mp 19475 2866 20828
intro 20829
gen 20830
mp 18857 2866 20831
intro 20832
dne 20833
mp 19465 2866 20834
intro 20835
gen 20836
mp 18860 19456 20837
intro 20838
dne 20839
intro 20840
mp 18410 2866 2866
intro 20842
intro 20843
mp 18412 2866 20844
intro 20845
dne 20846
mp 18410 20841 20847
intro 20848
mp 18408 2866 2866
intro 20850
intro 20851
mp 18412 2866 20852
intro 20853
dne 20854
mp 18408 20849 20855
intro 20856
mp 18413 2866 2866
intro 20858
intro 20859
mp 18415 2866 20860
intro 20861
dne 20862
mp 18413 20857 20863
intro 20864
mp 18406 2866 2866
intro 20866
intro 20867
mp 18415 2866 20868
intro 20869
dne 20870
mp 18406 20865 20871
intro 20872
mp 18416 20873 2866
mp 18782 2866 20874
intro 20875
gen 20876
mp 18418 2866 20877
intro 20878
dne 20879
mp 18774 2866 20880
intro 20881
gen 20882
mp 18421 18766 20883
intro 20884
dne 20885
intro 20886
intro 20887
gen 20888
gen 20889
gen 20890
gen 20891
intro 20892
gen 20893
mp 17701 18382 20894
intro 20895
gen 20896
gen 20897
gen 20898
gen 20899
gen 20900
mp 1772 17565 20901
intro 20902
imp 17569 1273
all 20904
all 20905
all 20906
imp 20907 17608
imp 20908 89
imp 20909 89
imp 253 20910
imp 20911 89
imp 20912 89
imp 237 20913
imp 20914 89
imp 20915 89
all 20916
imp 20917 89
imp 20918 89
all 20919
imp 20920 89
imp 20921 89
all 20922
imp 20923 89
imp 20924 89
all 20925
imp 20926 89
= 939 17576
imp 20928 89
all 20929
imp 20930 89
+ 17581 260
= 132 20932
imp 20933 89
all 20934
imp 20935 89
imp 20936 89
imp 20931 20937
imp 20938 89
= 956 17591
imp 20940 89
all 20941
imp 20942 89
+ 17596 283
= 17 20944
imp 20945 89
all 20946
imp 20947 89
imp 20948 89
imp 20943 20949
imp 20950 89
imp 20951 89
imp 20939 20952
imp 20953 89
imp 20954 89
imp 20907 20955
imp 20956 89
imp 20957 89
imp 253 20958
imp 20959 89
imp 20960 89
imp 237 20961
imp 20962 89
imp 20963 89
all 20964
imp 20965 89
imp 20966 89
all 20967
imp 20968 89
imp 20969 89
all 20970
imp 20971 89
imp 20972 89
all 20973
imp 20974 89
imp 20975 1610
imp 20927 20976
all 20977
all 20978
all 20979
all 20980
imp 1616 20981
all 20982
+ 19828 3168
s 20984
+ 20985 1
= 20986 302
imp 20987 89
all 20988
imp 20989 89
+ 307 20984
= 267 20991
imp 20992 89
all 20993
imp 20994 89
imp 20995 89
imp 20990 20996
imp 20997 89
+ 17 18589
s 20999
+ 21000 1
= 21001 321
imp 21002 89
all 21003
imp 21004 89
+ 326 20999
= 283 21006
imp 21007 89
all 21008
imp 21009 89
imp 21010 89
imp 21005 21011
imp 21012 89
imp 21013 89
imp 20998 21014
imp 21015 89
imp 292 21016
imp 276 21017
imp 259 21018
all 21019
all 21020
all 21021
imp 21022 17733
imp 21023 89
imp 21024 89
imp 253 21025
imp 21026 89
imp 21027 89
imp 237 21028
imp 21029 89
imp 21030 89
all 21031
imp 21032 89
imp 21033 89
all 21034
imp 21035 89
imp 21036 89
all 21037
imp 21038 89
imp 21039 89
all 21040
imp 21041 89
imp 21022 1153
imp 21043 89
imp 21044 89
imp 253 21045
imp 21046 89
imp 21047 89
imp 237 21048
imp 21049 89
imp 21050 89
all 21051
imp 21052 89
imp 21053 89
all 21054
imp 21055 89
imp 21056 89
all 21057
imp 21058 89
imp 21059 89
all 21060
imp 21061 89
imp 21062 1610
imp 21042 21063
all 21064
all 21065
all 21066
all 21067
ind 1616
imp 259 1273
all 21070
all 21071
all 21072
= 1459 224
imp 21074 89
all 21075
imp 21076 89
+ 229 267
= 132 21078
imp 21079 89
all 21080
imp 21081 89
imp 21082 89
imp 21077 21083
imp 21084 89
imp 21085 1150
imp 21086 89
imp 21087 89
imp 21073 21088
imp 21089 89
imp 21090 89
imp 253 21091
imp 21092 89
imp 21093 89
imp 237 21094
imp 21095 89
imp 21096 89
all 21097
imp 21098 89
imp 21099 89
all 21100
imp 21101 89
imp 21102 89
all 21103
imp 21104 89
imp 21105 89
all 21106
imp 21107 89
= 17 51
imp 21109 197
imp 21110 89
imp 21108 21111
imp 259 1437
all 21113
all 21114
all 21115
imp 21116 1153
imp 21117 89
imp 21118 89
imp 253 21119
imp 21120 89
imp 21121 89
imp 237 21122
imp 21123 89
imp 21124 89
all 21125
imp 21126 89
imp 21127 89
all 21128
imp 21129 89
imp 21130 89
all 21131
imp 21132 89
imp 21133 89
all 21134
imp 21135 89
imp 21136 1176
all 21137
+ 16239 1085
s 21139
+ 21140 1
= 21141 302
imp 21142 89
all 21143
imp 21144 89
+ 307 21139
= 267 21146
imp 21147 89
all 21148
imp 21149 89
imp 21150 89
imp 21145 21151
imp 21152 89
imp 21153 16272
imp 21154 89
imp 292 21155
imp 276 21156
imp 259 21157
all 21158
all 21159
all 21160
imp 21161 1153
imp 21162 89
imp 21163 89
imp 253 21164
imp 21165 89
imp 21166 89
imp 237 21167
imp 21168 89
imp 21169 89
all 21170
imp 21171 89
imp 21172 89
all 21173
imp 21174 89
imp 21175 89
all 21176
imp 21177 89
imp 21178 89
all 21179
imp 21180 89
imp 21181 1176
all 21182
all 21183
spec 1180 283 2866
spec 21184 132 21185
spec 21138 5 21186
spec 21112 1 21187
mp 21062 21188 2866
mp 1174 2866 2866
intro 21190
intro 21191
mp 1175 21189 21192
intro 21193
dne 21194
subst 12278 5 51 21195 13337
imp 21073 17855
imp 21197 89
imp 21198 89
imp 253 21199
imp 21200 89
imp 21201 89
imp 237 21202
imp 21203 89
imp 21204 89
all 21205
imp 21206 89
imp 21207 89
all 21208
imp 21209 89
imp 21210 89
all 21211
imp 21212 89
imp 21213 89
all 21214
imp 21215 89
imp 21216 17878
spec 21138 117 21186
spec 21217 17 21218
mp 21042 21219 2866
mp 17836 21220 17959
intro 21221
dne 21222
subst 14778 51 5 21196 21223
mp 1606 2866 21224
= 117 1
mp 196 2866 2866
intro 21227
intro 21228
mp 1175 21189 21229
intro 21230
dne 21231
subst 13343 1 0 21232 13351
mp 17836 21220 17969
intro 21234
dne 21235
subst 21226 0 1 21233 21236
mp 1607 21225 21237
intro 21238
intro 21239
intro 21240
gen 21241
gen 21242
gen 21243
gen 21244
mp 21068 21069 21245
+ 9638 2075
= 283 21247
+ 5 9680
= 132 21249
imp 21250 89
imp 21248 21251
imp 21252 89
imp 21253 89
imp 16838 21254
imp 21255 89
imp 21256 89
all 21257
imp 21258 89
imp 21259 89
all 21260
imp 18425 1437
all 21262
all 21263
all 21264
imp 21265 18464
imp 21266 89
imp 21267 89
imp 253 21268
imp 21269 89
imp 21270 89
imp 237 21271
imp 21272 89
imp 21273 89
all 21274
imp 21275 89
imp 21276 89
all 21277
imp 21278 89
imp 21279 89
all 21280
imp 21281 89
imp 21282 89
all 21283
imp 21284 89
imp 1885 2815
imp 21286 89
imp 21287 89
imp 253 21288
imp 21289 89
imp 21290 89
imp 237 21291
imp 21292 89
imp 21293 89
all 21294
imp 21295 89
imp 21296 89
all 21297
imp 21298 89
imp 21299 89
all 21300
imp 21301 89
imp 21302 89
all 21303
imp 21304 89
+ 316 3094
= 260 21306
* 1 293
+ 5 21308
= 17 21309
imp 21310 89
imp 21307 21311
imp 21312 89
imp 21313 89
imp 21305 21314
imp 21315 89
imp 21316 89
all 21317
imp 21318 89
imp 21319 89
all 21320
imp 21321 89
imp 21285 21322
imp 18529 16276
all 21324
all 21325
all 21326
imp 21327 18568
imp 21328 89
imp 21329 89
imp 253 21330
imp 21331 89
imp 21332 89
imp 237 21333
imp 21334 89
imp 21335 89
all 21336
imp 21337 89
imp 21338 89
all 21339
imp 21340 89
imp 21341 89
all 21342
imp 21343 89
imp 21344 89
all 21345
imp 21346 89
* 5 889
+ 21348 2320
= 117 21349
+ 5 8835
= 17 21351
imp 21352 89
imp 21350 21353
imp 21354 89
imp 21355 89
imp 2319 21356
imp 21357 89
imp 21358 89
all 21359
imp 21360 89
imp 21361 89
all 21362
imp 21363 89
imp 21347 21364
all 21365
imp 1000 1659
all 21367
all 21368
all 21369
imp 21370 1209
imp 21371 89
imp 21372 89
imp 253 21373
imp 21374 89
imp 21375 89
imp 237 21376
imp 21377 89
imp 21378 89
all 21379
imp 21380 89
imp 21381 89
all 21382
imp 21383 89
imp 21384 89
all 21385
imp 21386 89
imp 21387 89
all 21388
imp 21389 89
imp 16577 1312
imp 21391 89
imp 21392 89
imp 253 21393
imp 21394 89
imp 21395 89
imp 237 21396
imp 21397 89
imp 21398 89
all 21399
imp 21400 89
imp 21401 89
all 21402
imp 21403 89
imp 21404 89
all 21405
imp 21406 89
imp 21407 89
all 21408
imp 21409 89
= 117 18407
= 17 18409
imp 21412 89
imp 21411 21413
imp 21414 89
imp 21415 89
imp 21410 21416
imp 21417 89
imp 21418 89
all 21419
imp 21420 89
imp 21421 89
all 21422
imp 21423 89
imp 21390 21424
all 21425
all 21426
imp 1000 17007
all 21428
all 21429
all 21430
imp 21431 1209
imp 21432 89
imp 21433 89
imp 253 21434
imp 21435 89
imp 21436 89
imp 237 21437
imp 21438 89
imp 21439 89
all 21440
imp 21441 89
imp 21442 89
all 21443
imp 21444 89
imp 21445 89
all 21446
imp 21447 89
imp 21448 89
all 21449
imp 21450 89
+ 7032 1237
s 21452
+ 21453 1
= 21454 302
imp 21455 89
all 21456
imp 21457 89
+ 307 21452
= 267 21459
imp 21460 89
all 21461
imp 21462 89
imp 21463 89
imp 21458 21464
imp 21465 89
imp 21466 7065
imp 21467 89
imp 292 21468
imp 276 21469
imp 1233 21470
all 21471
all 21472
all 21473
imp 21474 1312
imp 21475 89
imp 21476 89
imp 253 21477
imp 21478 89
imp 21479 89
imp 237 21480
imp 21481 89
imp 21482 89
all 21483
imp 21484 89
imp 21485 89
all 21486
imp 21487 89
imp 21488 89
all 21489
imp 21490 89
imp 21491 89
all 21492
imp 21493 89
+ 913 1334
= 117 21495
imp 21496 18513
imp 21497 89
imp 21498 89
imp 21494 21499
imp 21500 89
imp 21501 89
all 21502
imp 21503 89
imp 21504 89
all 21505
imp 21506 89
imp 21451 21507
all 21508
all 21509
all 21510
spec 1356 260 2866
spec 21511 283 21512
spec 21427 132 21513
spec 21366 117 21514
spec 21323 17 21515
mp 20927 21516 2866
= 132 17
imp 1606 89
imp 21518 21519
imp 21520 89
= 283 117
imp 21518 89
imp 21522 21523
imp 21524 89
= 283 21349
= 132 21351
imp 21527 89
imp 21526 21528
imp 21529 89
imp 21530 89
imp 2319 21531
imp 21532 89
imp 21533 89
all 21534
imp 21535 89
imp 21536 89
all 21537
= 1443 18536
imp 21539 89
all 21540
imp 21541 89
+ 18541 295
= 132 21543
imp 21544 89
all 21545
imp 21546 89
imp 21547 89
imp 21542 21548
imp 21549 89
= 1459 18551
imp 21551 89
all 21552
imp 21553 89
+ 18556 267
= 17 21555
imp 21556 89
all 21557
imp 21558 89
imp 21559 89
imp 21554 21560
imp 21561 89
imp 21562 89
imp 21550 21563
imp 21564 89
imp 21565 89
imp 21327 21566
imp 21567 89
imp 21568 89
imp 253 21569
imp 21570 89
imp 21571 89
imp 237 21572
imp 21573 89
imp 21574 89
all 21575
imp 21576 89
imp 21577 89
all 21578
imp 21579 89
imp 21580 89
all 21581
imp 21582 89
imp 21583 89
all 21584
imp 21585 89
= 255 3711
imp 21587 89
all 21588
imp 21589 89
imp 21590 1659
all 21591
all 21592
all 21593
s 1887
* 21595 117
s 21596
= 1903 21597
imp 21598 89
all 21599
imp 21600 89
* 1 21597
+ 21602 293
= 132 21603
imp 21604 89
all 21605
imp 21606 89
imp 21607 89
imp 21601 21608
imp 21609 89
* 21595 5
s 21611
= 956 21612
imp 21613 89
all 21614
imp 21615 89
* 1 21612
+ 21617 283
= 17 21618
imp 21619 89
all 21620
imp 21621 89
imp 21622 89
imp 21616 21623
imp 21624 89
imp 21625 89
imp 21610 21626
imp 21627 89
imp 21628 89
imp 21594 21629
imp 21630 89
imp 21631 89
imp 253 21632
imp 21633 89
imp 21634 89
imp 237 21635
imp 21636 89
imp 21637 89
all 21638
imp 21639 89
imp 21640 89
all 21641
imp 21642 89
imp 21643 89
all 21644
imp 21645 89
imp 21646 89
all 21647
imp 21648 89
= 260 18407
imp 21650 21413
imp 21651 89
imp 21652 89
imp 18142 21653
imp 21654 89
imp 21655 89
all 21656
imp 21657 89
imp 21658 89
all 21659
imp 21660 89
imp 21649 21661
= 255 3367
imp 21663 89
all 21664
imp 21665 89
imp 21666 2152
all 21667
all 21668
all 21669
s 2265
* 21671 117
s 21672
= 939 21673
imp 21674 89
all 21675
imp 21676 89
* 1 21673
+ 21678 260
= 132 21679
imp 21680 89
all 21681
imp 21682 89
imp 21683 89
imp 21677 21684
imp 21685 89
* 21671 5
s 21687
= 956 21688
imp 21689 89
all 21690
imp 21691 89
* 1 21688
+ 21693 283
= 17 21694
imp 21695 89
all 21696
imp 21697 89
imp 21698 89
imp 21692 21699
imp 21700 89
imp 21701 89
imp 21686 21702
imp 21703 89
imp 21704 89
imp 21670 21705
imp 21706 89
imp 21707 89
imp 253 21708
imp 21709 89
imp 21710 89
imp 237 21711
imp 21712 89
imp 21713 89
all 21714
imp 21715 89
imp 21716 89
all 21717
imp 21718 89
imp 21719 89
all 21720
imp 21721 89
imp 21722 89
all 21723
imp 21724 89
= 117 18509
imp 21726 18513
imp 21727 89
imp 21728 89
imp 18189 21729
imp 21730 89
imp 21731 89
all 21732
imp 21733 89
imp 21734 89
all 21735
imp 21736 89
imp 21725 21737
all 21738
imp 1000 2672
all 21740
all 21741
all 21742
imp 21743 1209
imp 21744 89
imp 21745 89
imp 253 21746
imp 21747 89
imp 21748 89
imp 237 21749
imp 21750 89
imp 21751 89
all 21752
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
imp 18214 18598
imp 21764 89
imp 21765 89
all 21766
imp 21767 89
imp 21768 89
all 21769
imp 21770 89
imp 21763 21771
all 21772
all 21773
+ 7032 897
s 21775
+ 21776 1
= 21777 302
imp 21778 89
all 21779
imp 21780 89
+ 307 21775
= 267 21782
imp 21783 89
all 21784
imp 21785 89
imp 21786 89
imp 21781 21787
imp 21788 89
imp 21789 7065
imp 21790 89
imp 292 21791
imp 276 21792
imp 1000 21793
all 21794
all 21795
all 21796
imp 21797 1209
imp 21798 89
imp 21799 89
imp 253 21800
imp 21801 89
imp 21802 89
imp 237 21803
imp 21804 89
imp 21805 89
all 21806
imp 21807 89
imp 21808 89
all 21809
imp 21810 89
imp 21811 89
all 21812
imp 21813 89
imp 21814 89
all 21815
imp 21816 89
+ 1253 1334
= 117 21818
imp 21819 18658
imp 21820 89
imp 21821 89
imp 18283 21822
imp 21823 89
imp 21824 89
all 21825
imp 21826 89
imp 21827 89
all 21828
imp 21829 89
imp 21817 21830
all 21831
all 21832
all 21833
spec 1356 295 2866
spec 21834 267 21835
spec 21774 260 21836
spec 21739 117 21837
spec 21662 17 21838
mp 21586 21839 2866
= 260 132
imp 21522 89
imp 21841 21842
imp 21843 89
= 267 283
imp 21841 89
imp 21845 21846
imp 21847 89
= 295 1
+ 13542 12758
+ 10477 12858
= 21851 1
subst 19480 283 21349 2866 19482
+ 10481 12858
= 21854 1086
imp 2676 11275
imp 21856 89
imp 21857 89
imp 253 21858
imp 21859 89
imp 21860 89
imp 237 21861
imp 21862 89
imp 21863 89
all 21864
imp 21865 89
imp 21866 89
all 21867
imp 21868 89
imp 21869 89
all 21870
imp 21871 89
imp 21872 89
all 21873
imp 21874 89
imp 2676 5911
imp 21876 89
imp 21877 89
imp 253 21878
imp 21879 89
imp 21880 89
imp 237 21881
imp 21882 89
imp 21883 89
all 21884
imp 21885 89
imp 21886 89
all 21887
imp 21888 89
imp 21889 89
all 21890
imp 21891 89
imp 21892 89
all 21893
imp 21894 89
imp 21226 89
imp 21518 21896
imp 21897 89
imp 21895 21898
imp 21875 21899
imp 7274 5821
imp 21901 89
imp 21902 89
imp 253 21903
imp 21904 89
imp 21905 89
imp 237 21906
imp 21907 89
imp 21908 89
all 21909
imp 21910 89
imp 21911 89
all 21912
imp 21913 89
imp 21914 89
all 21915
imp 21916 89
imp 21917 89
all 21918
imp 21919 89
= 283 5
imp 14778 89
imp 21921 21922
imp 21923 89
imp 18189 21924
imp 21920 21925
all 21926
imp 3365 19610
imp 21928 89
imp 21929 89
imp 253 21930
imp 21931 89
imp 21932 89
imp 237 21933
imp 21934 89
imp 21935 89
all 21936
imp 21937 89
imp 21938 89
all 21939
imp 21940 89
imp 21941 89
all 21942
imp 21943 89
imp 21944 89
all 21945
imp 21946 89
imp 3365 6133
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
= 260 5
imp 21968 1608
imp 21969 89
imp 21967 21970
imp 21947 21971
all 21972
all 21973
imp 3436 4223
imp 21975 89
imp 21976 89
imp 253 21977
imp 21978 89
imp 21979 89
imp 237 21980
imp 21981 89
imp 21982 89
all 21983
imp 21984 89
imp 21985 89
all 21986
imp 21987 89
imp 21988 89
all 21989
imp 21990 89
imp 21991 89
all 21992
imp 21993 89
imp 3436 6223
imp 21995 89
imp 21996 89
imp 253 21997
imp 21998 89
imp 21999 89
imp 237 22000
imp 22001 89
imp 22002 89
all 22003
imp 22004 89
imp 22005 89
all 22006
imp 22007 89
imp 22008 89
all 22009
imp 22010 89
imp 22011 89
all 22012
imp 22013 89
imp 22014 1610
imp 21994 22015
all 22016
all 22017
all 22018
spec 22019 117 2866
spec 21974 17 22020
spec 21927 5 22021
spec 21900 1 22022
mp 16495 22023 2866
mp 2319 22024 2866
mp 1606 2866 2866
intro 22026
intro 22027
mp 1609 22025 22028
intro 22029
dne 22030
subst 15094 117 5 22031 15669
+ 1084 3127
= 22033 1086
mp 1607 2866 2866
intro 22035
intro 22036
mp 1609 22025 22037
intro 22038
dne 22039
subst 14651 17 1 22040 14653
refl 21349
law 22042
subst 22034 1 17 22041 22043
subst 21855 5 117 22032 22044
subst 21852 21349 283 21853 22045
subst 21849 21850 283 22046 2866
mp 21845 2866 22047
= 267 1
+ 117 20144
+ 132 20146
= 22051 1
subst 20494 132 21351 2866 20496
+ 1 20146
= 22054 1102
+ 17 10481
= 22056 1102
refl 21351
law 22058
subst 22057 1 17 22041 22059
subst 22055 5 117 22032 22060
subst 22052 21351 132 22053 22061
subst 22049 22050 132 22062 2866
mp 21841 22048 22063
intro 22064
intro 22065
mp 21527 2866 2866
intro 22067
intro 22068
mp 21529 2866 22069
intro 22070
dne 22071
mp 21527 22066 22072
intro 22073
mp 21526 2866 2866
intro 22075
intro 22076
mp 21529 2866 22077
intro 22078
dne 22079
mp 21526 22074 22080
intro 22081
mp 21530 2866 2866
intro 22083
intro 22084
mp 21532 2866 22085
intro 22086
dne 22087
mp 21530 22082 22088
intro 22089
mp 2319 2866 2866
intro 22091
intro 22092
mp 21532 2866 22093
intro 22094
dne 22095
mp 2319 22090 22096
intro 22097
mp 21533 22098 2866
mp 21848 2866 22099
intro 22100
gen 22101
mp 21535 2866 22102
intro 22103
dne 22104
mp 21844 2866 22105
intro 22106
gen 22107
mp 21538 21840 22108
intro 22109
dne 22110
intro 22111
mp 21250 2866 2866
intro 22113
intro 22114
mp 21252 2866 22115
intro 22116
dne 22117
mp 21250 22112 22118
intro 22119
mp 21248 2866 2866
intro 22121
intro 22122
mp 21252 2866 22123
intro 22124
dne 22125
mp 21248 22120 22126
intro 22127
mp 21253 2866 2866
intro 22129
intro 22130
mp 21255 2866 22131
intro 22132
dne 22133
mp 21253 22128 22134
intro 22135
mp 16838 2866 2866
intro 22137
intro 22138
mp 21255 2866 22139
intro 22140
dne 22141
mp 16838 22136 22142
intro 22143
mp 21256 22144 2866
mp 21525 2866 22145
intro 22146
gen 22147
mp 21258 2866 22148
intro 22149
dne 22150
mp 21521 2866 22151
intro 22152
gen 22153
mp 21261 21517 22154
intro 22155
dne 22156
intro 22157
intro 22158
gen 22159
gen 22160
gen 22161
gen 22162
intro 22163
gen 22164
mp 20983 21246 22165
gen 22166
gen 22167
mp 1619 20903 22168
intro 22169
+ 0 1523
= 2508 22171
imp 22172 89
all 22173
imp 22174 89
imp 22175 89
all 22176
imp 22177 89
* 117 0
+ 17 22179
= 22180 1547
imp 22181 89
all 22182
imp 22183 89
spec 22176 0 2866
* 17 0
+ 5 22186
+ 0 70
= 22187 22188
spec 22182 1 2866
= 22180 1
= 153 1
* 1 17
+ 0 153
= 1 22194
= 22194 1
+ 0 22193
spec 3 22193 2866
= 22194 2
= 391 1368
spec 66 17 2866
spec 22200 1 22201
refl 22188
law 22203
subst 22199 70 22193 22202 22204
subst 22196 22197 22193 22198 22205
subst 22195 22188 22193 22206 22204
subst 22192 22193 22188 22207 22202
= 1 153
refl 70
law 22210
subst 22209 70 5 2866 22211
subst 1607 70 22188 22208 22212
+ 5 0
add0 5
law 22215
= 22180 25
mul0 17
law 22218
refl 22187
law 22220
subst 22217 22186 0 22219 22221
subst 22191 22214 5 22216 22222
subst 22191 5 22188 22213 22223
mp 22189 22190 22224
intro 22225
mp 22184 22185 22226
intro 22227
mp 22178 2866 22228
intro 22229
gen 22230
mp 1544 2866 22231
intro 22232
dne 22233
intro 22234
gen 22235
gen 22236
mp 1557 22170 22237
intro 22238
* 117 153
* 1753 69
+ 22241 5
= 22240 22242
spec 1528 153 2866
* 132 151
= 22245 1
* 1358 5
= 22193 1526
* 260 13650
+ 22249 51
= 1903 1953
imp 22251 89
all 22252
imp 22253 89
+ 1958 293
= 132 22255
imp 22256 89
all 22257
imp 22258 89
imp 22259 89
imp 22254 22260
imp 22261 89
imp 22262 2420
imp 22263 89
imp 22264 89
imp 16280 22265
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
= 13376 17201
imp 22285 22286
imp 21305 17207
all 22288
imp 893 2152
all 22290
all 22291
all 22292
imp 22293 975
imp 22294 89
imp 22295 89
imp 253 22296
imp 22297 89
imp 22298 89
imp 237 22299
imp 22300 89
imp 22301 89
all 22302
imp 22303 89
imp 22304 89
all 22305
imp 22306 89
imp 22307 89
all 22308
imp 22309 89
imp 22310 89
all 22311
imp 22312 89
* 293 1361
+ 22314 51
= 491 22315
imp 22313 22316
all 22317
all 22318
* 295 295
= 22320 1380
+ 2635 897
s 22322
+ 22323 1
= 22324 302
imp 22325 89
all 22326
imp 22327 89
+ 307 22322
= 267 22329
imp 22330 89
all 22331
imp 22332 89
imp 22333 89
imp 22328 22334
imp 22335 89
imp 22336 2668
imp 22337 89
imp 292 22338
imp 276 22339
imp 893 22340
all 22341
all 22342
all 22343
imp 22344 975
imp 22345 89
imp 22346 89
imp 253 22347
imp 22348 89
imp 22349 89
imp 237 22350
imp 22351 89
imp 22352 89
all 22353
imp 22354 89
imp 22355 89
all 22356
imp 22357 89
imp 22358 89
all 22359
imp 22360 89
imp 22361 89
all 22362
imp 22363 89
imp 22364 1384
all 22365
all 22366
all 22367
imp 22321 22368
spec 1390 267 2866
spec 22369 260 22370
mp 1394 22371 2866
spec 22319 283 22372
spec 22289 117 22373
spec 22287 17 22374
mp 1498 22375 2866
subst 13653 1358 22250 22376 13741
* 267 1358
+ 22378 51
* 22379 17
= 22380 1
* 17 10169
* 5 22382
+ 5 22383
= 1 1526
= 1526 1
+ 22383 5
* 117 9876
* 17 22388
+ 22389 1
+ 1 22389
= 22390 22391
spec 15 22383 2866
spec 22392 5 22393
= 1526 42
= 1525 1
* 10169 2324
* 9876 13952
= 22398 1
* 5 10169
* 17 22400
* 17 9876
* 117 22402
= 22403 1
* 2324 10169
* 13952 1
* 17 391
= 22406 22407
* 153 1
* 117 59
= 22409 22410
all 22411
spec 86 5 2866
spec 22412 17 22413
spec 22408 10169 22414
* 69 10169
* 500 9876
* 1 9876
= 22417 22418
spec 22200 5 22201
refl 22416
law 22421
subst 22419 69 2324 22420 22422
= 1 22417
* 500 1
* 117 70
= 22425 22426
spec 13502 5 13503
spec 22427 10169 22428
subst 22424 22416 22401 22429 22422
subst 22404 22416 22405 22423 22430
subst 22404 22405 22383 22415 22431
* 260 2324
* 17 22433
* 267 13952
* 117 22435
= 22436 391
= 22435 1
* 5 1753
* 17 1524
= 22440 70
= 2075 9628
spec 66 260 2866
spec 22442 17 22443
refl 22439
law 22445
subst 22441 1753 10169 22444 22446
* 1333 17
* 9629 1
* 17 2075
= 22449 22450
spec 22412 260 22413
spec 22451 17 22452
* 9507 17
* 9613 117
= 22455 1368
spec 22442 5 22443
refl 22454
law 22458
subst 22456 9507 1333 22457 22459
= 1 22455
* 9613 1
* 267 70
= 22462 22463
* 296 1
* 295 59
= 22465 22466
all 22467
spec 86 260 2866
spec 22468 5 22469
spec 22464 17 22470
subst 22461 22454 22433 22471 22459
subst 22438 22454 22448 22460 22472
subst 22438 22448 22439 22453 22473
subst 22438 22439 22400 22447 22474
refl 22434
law 22476
subst 22437 22433 22400 22475 22477
* 9876 1
* 117 2075
= 22479 22480
spec 13502 260 13503
spec 22481 2324 22482
subst 22399 22434 22401 22478 22483
subst 22399 22401 22383 22432 22484
* 10169 69
* 9876 500
= 22487 22479
refl 22486
law 22489
subst 22488 69 2324 22420 22490
* 1 500
= 1525 22492
refl 22241
law 22494
subst 22493 1753 10169 22444 22495
subst 22396 22486 22397 22491 22496
subst 22396 22397 22383 22485 22497
refl 22242
law 22499
subst 22395 22241 22383 22498 22500
subst 22386 22387 22384 22394 22501
subst 22385 22242 22384 22502 22500
+ 51 22382
* 22504 5
+ 51 22388
* 22506 17
= 22507 1
* 22382 5
+ 239 22509
* 22388 17
+ 17474 22511
= 22512 1
+ 5 22509
+ 17 22511
= 22515 25
= 22511 1
* 10169 5
* 17 22518
* 9876 17
* 117 22520
= 22521 391
= 22520 1
* 17 1333
* 117 9629
= 22525 1
* 2324 260
spec 22408 260 22414
* 69 260
* 500 267
= 22530 9628
refl 22529
law 22532
subst 22531 69 2324 22420 22533
= 1 22530
spec 22427 260 22428
subst 22535 22529 22524 22536 22533
subst 22526 22529 22527 22534 22537
subst 22526 22527 22400 22528 22538
* 17 9507
* 117 9613
= 22541 391
refl 22540
law 22543
subst 22542 9507 1333 22457 22544
spec 22481 5 22482
subst 22523 22540 22524 22545 22546
subst 22523 22524 22400 22539 22547
refl 22519
law 22549
subst 22522 22518 22400 22548 22550
* 22388 1
* 117 22479
= 22552 22553
spec 13502 10169 13503
spec 22554 5 22555
subst 22517 22519 22401 22551 22556
subst 22517 22401 22383 22432 22557
refl 22514
law 22559
subst 22516 22509 22383 22558 22560
+ 1 22511
= 22512 22562
spec 56 5 2866
refl 22510
law 22565
subst 22563 239 5 22564 22566
subst 22513 22514 22384 22561 22567
* 22506 1
+ 55 22552
= 22569 22570
spec 5485 22382 5486
spec 22571 5 22572
subst 22508 22510 22384 22568 22573
= 22380 22193
= 22379 1
+ 22382 51
+ 22388 1
+ 1 22388
= 22578 22579
spec 15 22382 2866
spec 22580 51 22581
= 22379 1380
= 22378 1
* 17 1753
* 117 1524
= 22586 391
refl 22585
law 22588
subst 22587 1753 10169 22444 22589
* 10169 17
spec 22481 17 22482
* 1753 17
* 1524 117
= 22594 1368
refl 22593
law 22596
subst 22595 1753 10169 22444 22597
= 1 22594
* 1524 1
* 267 391
= 22600 22601
spec 22468 17 22469
spec 22602 17 22603
subst 22599 22593 22249 22604 22597
subst 22584 22593 22591 22598 22605
subst 22584 22591 22585 22592 22606
subst 22584 22585 22382 22590 22607
refl 22250
law 22609
subst 22583 22249 22382 22608 22610
subst 22576 22577 22504 22582 22611
* 22250 5
refl 22613
law 22614
subst 22575 22250 22504 22612 22615
subst 22381 22505 22384 22574 22616
subst 22381 22384 22242 22503 22617
subst 22248 22250 1358 22377 22618
* 5 1358
* 13376 17
= 1 22621
= 22621 1
* 117 1365
* 132 13545
= 22625 1
* 1365 117
* 13545 1
* 17 1523
= 22628 22629
spec 22412 117 22413
spec 22630 117 22631
* 153 117
* 151 132
= 22634 12273
spec 13963 5 13964
refl 22633
law 22637
subst 22635 153 1365 22636 22638
= 1 22634
* 151 1
* 132 70
= 22641 22642
spec 13424 5 13425
spec 22643 117 22644
subst 22640 22633 22624 22645 22638
subst 22626 22633 22627 22639 22646
subst 22626 22627 22620 22632 22647
= 22245 1523
refl 22240
law 22650
subst 22649 153 1365 22636 22651
* 13376 1
* 132 1523
= 22653 22654
spec 13424 117 13425
spec 22655 5 22656
subst 22623 22240 22624 22652 22657
subst 22623 22624 22620 22648 22658
refl 22247
law 22660
subst 22622 22247 22620 22659 22661
subst 22246 22624 22620 22648 22652
subst 22246 22620 22247 22662 22663
subst 22246 22247 22242 22619 22664
mp 22243 22244 22665
intro 22666
intro 22667
intro 22668
intro 22669
gen 22670
gen 22671
gen 22672
gen 22673
gen 22674
gen 22675
gen 22676
gen 22677
mp 1541 22239 22678
intro 22679
imp 1229 1384
all 22681
all 22682
imp 1387 22683
all 22684
imp 1173 1364
all 22686
all 22687
ind 1387
* 117 491
+ 22690 51
= 1361 22691
imp 259 933
all 22693
all 22694
all 22695
imp 22696 21088
imp 22697 89
imp 22698 89
imp 253 22699
imp 22700 89
imp 22701 89
imp 237 22702
imp 22703 89
imp 22704 89
all 22705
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
imp 22716 21111
imp 21062 1176
all 22718
+ 1235 1085
s 22720
+ 22721 1
= 22722 302
imp 22723 89
all 22724
imp 22725 89
+ 307 22720
= 267 22727
imp 22728 89
all 22729
imp 22730 89
imp 22731 89
imp 22726 22732
imp 22733 89
imp 22734 1269
imp 22735 89
imp 292 22736
imp 276 22737
imp 259 22738
all 22739
all 22740
all 22741
imp 22742 1153
imp 22743 89
imp 22744 89
imp 253 22745
imp 22746 89
imp 22747 89
imp 237 22748
imp 22749 89
imp 22750 89
all 22751
imp 22752 89
imp 22753 89
all 22754
imp 22755 89
imp 22756 89
all 22757
imp 22758 89
imp 22759 89
all 22760
imp 22761 89
imp 22762 1176
all 22763
all 22764
spec 1180 117 2866
spec 22765 17 22766
spec 22719 5 22767
spec 22717 1 22768
mp 1173 22769 2866
mp 1175 22770 21192
intro 22771
dne 22772
subst 12278 5 51 22773 13337
* 51 51
= 22775 1383
mp 1175 22770 21229
intro 22777
dne 22778
subst 13343 1 0 22779 13351
= 22775 1
* 0 0
* 17 22782
+ 22783 51
* 117 22782
+ 22785 51
= 1 22786
= 22786 1
+ 0 51
spec 3 51 2866
= 22786 1380
= 22785 1
= 22785 391
mul0 0
law 22794
refl 22783
law 22796
subst 22793 22782 0 22795 22797
subst 22792 22186 0 22219 22798
refl 22784
law 22800
subst 22791 22783 0 22799 22801
subst 22788 22789 51 22790 22802
subst 22787 22784 51 22803 22801
spec 56 51 2866
subst 22781 51 22784 22804 22805
subst 22776 0 1 22780 22806
subst 22692 51 5 22774 22807
intro 22808
gen 22809
gen 22810
mp 22688 22689 22811
= 255 1951
imp 22813 89
all 22814
imp 22815 89
imp 22816 21018
all 22817
all 22818
all 22819
s 1442
* 22821 117
s 22822
= 1459 22823
imp 22824 89
all 22825
imp 22826 89
* 1 22823
+ 22828 267
= 132 22829
imp 22830 89
all 22831
imp 22832 89
imp 22833 89
imp 22827 22834
imp 22835 89
* 22821 5
s 22837
= 956 22838
imp 22839 89
all 22840
imp 22841 89
* 1 22838
+ 22843 283
= 17 22844
imp 22845 89
all 22846
imp 22847 89
imp 22848 89
imp 22842 22849
imp 22850 89
imp 22851 89
imp 22836 22852
imp 22853 89
imp 22854 89
imp 22820 22855
imp 22856 89
imp 22857 89
imp 253 22858
imp 22859 89
imp 22860 89
imp 237 22861
imp 22862 89
imp 22863 89
all 22864
imp 22865 89
imp 22866 89
all 22867
imp 22868 89
imp 22869 89
all 22870
imp 22871 89
imp 22872 89
all 22873
imp 22874 89
= 939 1445
imp 22876 89
all 22877
imp 22878 89
+ 1450 260
= 132 22880
imp 22881 89
all 22882
imp 22883 89
imp 22884 89
imp 22879 22885
imp 22886 89
imp 22887 16690
imp 22888 89
imp 22889 89
imp 1441 22890
imp 22891 89
imp 22892 89
imp 253 22893
imp 22894 89
imp 22895 89
imp 237 22896
imp 22897 89
imp 22898 89
all 22899
imp 22900 89
imp 22901 89
all 22902
imp 22903 89
imp 22904 89
all 22905
imp 22906 89
imp 22907 89
all 22908
imp 22909 89
+ 9761 9509
= 132 22911
+ 5 9628
= 17 22913
imp 22914 89
imp 22912 22915
imp 22916 89
imp 22917 89
imp 22910 22918
imp 22919 89
imp 22920 89
all 22921
imp 22922 89
imp 22923 89
all 22924
imp 22925 89
imp 22875 22926
= 117 21247
= 17 21249
imp 22929 89
imp 22928 22930
imp 22931 89
imp 22932 89
imp 16838 22933
imp 22934 89
imp 22935 89
all 22936
imp 22937 89
imp 22938 89
all 22939
imp 22940 89
imp 20975 22941
all 22942
imp 1000 1437
all 22944
all 22945
all 22946
imp 22947 1209
imp 22948 89
imp 22949 89
imp 253 22950
imp 22951 89
imp 22952 89
imp 237 22953
imp 22954 89
imp 22955 89
all 22956
imp 22957 89
imp 22958 89
all 22959
imp 22960 89
imp 22961 89
all 22962
imp 22963 89
imp 22964 89
all 22965
imp 22966 89
imp 1663 1312
imp 22968 89
imp 22969 89
imp 253 22970
imp 22971 89
imp 22972 89
imp 237 22973
imp 22974 89
imp 22975 89
all 22976
imp 22977 89
imp 22978 89
all 22979
imp 22980 89
imp 22981 89
all 22982
imp 22983 89
imp 22984 89
all 22985
imp 22986 89
= 117 21306
imp 22988 21311
imp 22989 89
imp 22990 89
imp 22987 22991
imp 22992 89
imp 22993 89
all 22994
imp 22995 89
imp 22996 89
all 22997
imp 22998 89
imp 22967 22999
all 23000
all 23001
+ 16239 897
s 23003
+ 23004 1
= 23005 302
imp 23006 89
all 23007
imp 23008 89
+ 307 23003
= 267 23010
imp 23011 89
all 23012
imp 23013 89
imp 23014 89
imp 23009 23015
imp 23016 89
imp 23017 16272
imp 23018 89
imp 292 23019
imp 276 23020
imp 1000 23021
all 23022
all 23023
all 23024
imp 23025 1209
imp 23026 89
imp 23027 89
imp 253 23028
imp 23029 89
imp 23030 89
imp 237 23031
imp 23032 89
imp 23033 89
all 23034
imp 23035 89
imp 23036 89
all 23037
imp 23038 89
imp 23039 89
all 23040
imp 23041 89
imp 23042 89
all 23043
imp 23044 89
+ 2115 1237
s 23046
+ 23047 1
= 23048 302
imp 23049 89
all 23050
imp 23051 89
+ 307 23046
= 267 23053
imp 23054 89
all 23055
imp 23056 89
imp 23057 89
imp 23052 23058
imp 23059 89
imp 23060 2148
imp 23061 89
imp 292 23062
imp 276 23063
imp 1233 23064
all 23065
all 23066
all 23067
imp 23068 1312
imp 23069 89
imp 23070 89
imp 253 23071
imp 23072 89
imp 23073 89
imp 237 23074
imp 23075 89
imp 23076 89
all 23077
imp 23078 89
imp 23079 89
all 23080
imp 23081 89
imp 23082 89
all 23083
imp 23084 89
imp 23085 89
all 23086
imp 23087 89
+ 21348 1334
= 117 23089
imp 23090 21353
imp 23091 89
imp 23092 89
imp 23088 23093
imp 23094 89
imp 23095 89
all 23096
imp 23097 89
imp 23098 89
all 23099
imp 23100 89
imp 23045 23101
all 23102
all 23103
all 23104
spec 1356 132 2866
spec 23105 117 23106
spec 23002 17 23107
spec 22943 5 23108
spec 22927 1 23109
mp 1229 23110 2866
* 132 491
+ 23112 51
= 13650 23113
= 1358 17195
= 1361 17226
subst 15094 117 1335 2866 15669
+ 9629 9507
* 23118 23118
= 23119 17197
subst 14651 17 1338 2866 14653
* 283 1361
+ 23122 51
= 491 23123
= 13650 17197
+ 9629 9509
* 23126 23126
+ 17 9628
* 23128 23128
* 260 23129
+ 23130 51
= 23127 23131
imp 23125 23132
imp 1394 23133
= 22320 19433
* 21247 21247
* 21249 21249
* 267 23137
+ 23138 51
= 23136 23139
imp 17202 23140
imp 23135 23141
all 23142
= 1875 1359
+ 316 70
* 23145 23145
* 21309 21309
* 17 23147
+ 23148 51
= 23146 23149
imp 1364 23150
imp 23144 23151
all 23152
all 23153
spec 1378 260 2866
spec 23154 283 23155
spec 23143 5 23156
spec 23134 1 23157
mp 1788 23158 2866
= 1459 1445
imp 23160 89
all 23161
imp 23162 89
+ 1450 267
= 132 23164
imp 23165 89
all 23166
imp 23167 89
imp 23168 89
imp 23163 23169
imp 23170 89
imp 23171 16690
imp 23172 89
imp 23173 89
imp 1441 23174
imp 23175 89
imp 23176 89
imp 253 23177
imp 23178 89
imp 23179 89
imp 237 23180
imp 23181 89
imp 23182 89
all 23183
imp 23184 89
imp 23185 89
all 23186
imp 23187 89
imp 23188 89
all 23189
imp 23190 89
imp 23191 89
all 23192
imp 23193 89
imp 23194 23125
spec 17204 5 2866
spec 23195 1 23196
mp 1332 23197 2866
mp 23124 23159 23198
subst 23120 1338 17 23121 23199
subst 23116 1335 117 23117 23200
intro 23201
mp 1339 2866 2866
intro 23203
intro 23204
mp 1341 2866 23205
intro 23206
dne 23207
mp 1339 23202 23208
intro 23209
mp 1336 2866 2866
intro 23211
intro 23212
mp 1341 2866 23213
intro 23214
dne 23215
mp 1336 23210 23216
intro 23217
mp 1342 2866 2866
intro 23219
intro 23220
mp 1344 2866 23221
intro 23222
dne 23223
mp 1342 23218 23224
intro 23225
mp 1332 2866 2866
intro 23227
intro 23228
mp 1344 2866 23229
intro 23230
dne 23231
mp 1332 23226 23232
intro 23233
mp 1345 23234 2866
mp 23115 2866 23235
intro 23236
gen 23237
mp 1347 2866 23238
intro 23239
dne 23240
mp 23114 2866 23241
intro 23242
gen 23243
mp 1350 23111 23244
intro 23245
dne 23246
intro 23247
gen 23248
gen 23249
intro 23250
gen 23251
mp 22685 22812 23252
intro 23253
gen 23254
gen 23255
mp 1391 22680 23256
intro 23257
+ 13545 153
* 23259 23259
= 23260 1
* 1358 491
* 500 5
* 23263 1
* 221 23264
+ 23262 23265
* 13650 1361
+ 23266 23267
* 13376 13650
* 12280 17
* 23270 5
* 221 23271
+ 23269 23272
+ 23273 23262
= 23274 1
* 17 491
+ 23276 23265
* 17 1358
* 23278 1361
+ 23277 23279
+ 23280 51
* 117 13650
+ 23282 23272
* 117 13376
* 23284 491
+ 23283 23285
+ 23286 51
= 23287 1
* 1 23278
* 1 23289
* 5 13952
* 1 23291
* 5 2324
+ 23292 23293
+ 23292 23294
+ 23290 23295
+ 51 23296
* 11194 11194
* 117 23298
+ 23299 51
= 1 23300
= 23300 1
+ 23296 51
* 5 23284
* 5 23304
* 17 13445
* 5 23306
* 17 13952
+ 23307 23308
+ 23307 23309
+ 23305 23310
+ 23311 51
= 23312 1
+ 51 23295
+ 23290 23314
+ 23305 238
+ 23305 1
+ 51 23317
= 23316 23318
* 132 16365
* 17 23320
* 17 23321
+ 23322 8
+ 23322 1
+ 5 23324
= 23323 23325
all 23326
spec 34 23290 2866
spec 23327 51 23328
spec 23319 23295 23329
+ 23295 51
+ 23290 23331
+ 23310 51
+ 23305 23333
= 23334 23317
= 23333 1
+ 51 23294
+ 23292 23337
+ 23307 238
+ 23307 1
+ 51 23340
= 23339 23341
* 117 13447
* 17 23343
+ 23344 8
+ 23344 1
+ 5 23346
= 23345 23347
all 23348
spec 34 23292 2866
spec 23349 51 23350
spec 23342 23294 23351
+ 23294 51
+ 23292 23353
+ 23309 51
+ 23307 23355
= 23356 23340
= 23355 1
+ 51 23293
+ 23292 23359
spec 23342 23293 23351
+ 23293 51
+ 23292 23362
+ 23308 51
+ 23307 23364
= 23365 23340
+ 23308 1
+ 1 23308
= 23367 23368
spec 15 23293 2866
spec 23369 51 23370
refl 23363
law 23372
subst 23366 23362 23359 23371 23373
+ 23309 1
+ 23307 23367
= 23375 23376
+ 23344 5
+ 23378 1
= 23379 23345
all 23380
spec 23 23292 2866
spec 23381 23293 23382
spec 23377 51 23383
subst 23358 23363 23360 23374 23384
subst 23358 23360 23337 23361 23385
refl 23354
law 23387
subst 23357 23353 23337 23386 23388
+ 23310 1
+ 23307 23375
= 23390 23391
spec 23381 23294 23382
spec 23392 51 23393
subst 23336 23354 23338 23389 23394
subst 23336 23338 23314 23352 23395
refl 23332
law 23397
subst 23335 23331 23314 23396 23398
+ 23311 1
+ 23305 23390
= 23400 23401
+ 23322 5
+ 23403 1
= 23404 23323
all 23405
spec 23 23290 2866
spec 23406 23295 23407
spec 23402 51 23408
subst 23313 23332 23315 23399 23409
subst 23313 23315 23297 23330 23410
= 23300 1380
= 23299 1
* 1 1358
* 1 23414
* 1 1365
+ 23416 491
+ 23416 23417
+ 23415 23418
* 17 23419
* 5 13376
* 5 23421
* 5 13545
+ 23423 13650
+ 23423 23424
+ 23422 23425
* 117 23426
= 23427 1
* 17 23415
* 17 23418
+ 23429 23430
* 117 23422
* 117 23425
+ 23432 23433
= 23434 1
+ 23290 23430
+ 23305 23433
= 23437 23317
= 23433 1
* 17 23416
* 17 23417
+ 23440 23441
* 117 23423
* 117 23424
+ 23443 23444
= 23445 1
+ 23292 23441
+ 23307 23444
= 23448 23340
= 23444 1
+ 23440 23276
+ 23443 23282
= 23452 1
+ 23292 23276
+ 23307 23282
= 23455 23340
= 23282 1
* 5 69
* 17 500
= 23459 70
refl 23458
law 23461
subst 23460 69 2324 22420 23462
* 2324 5
spec 22408 5 22414
* 69 5
* 500 17
= 23467 22193
refl 23466
law 23469
subst 23468 69 2324 22420 23470
= 1 23467
spec 22427 5 22428
subst 23472 23466 23276 23473 23470
subst 23457 23466 23464 23471 23474
subst 23457 23464 23458 23465 23475
subst 23457 23458 23293 23463 23476
refl 23454
law 23478
subst 23456 23276 23293 23477 23479
+ 1 23282
= 23452 23481
= 23443 1
* 17 1365
* 1 23484
* 117 13545
* 5 23486
= 23487 59
= 23486 1
* 2324 117
spec 22408 117 22414
* 69 117
* 500 132
= 23493 12273
refl 23492
law 23495
subst 23494 69 2324 22420 23496
= 1 23493
spec 22427 117 22428
subst 23498 23492 23484 23499 23496
subst 23489 23492 23490 23497 23500
subst 23489 23490 23291 23491 23501
refl 23485
law 23503
subst 23488 23484 23291 23502 23504
* 22193 1365
* 1365 1
* 5 391
= 23507 23508
spec 85 17 10495
spec 23509 1365 23510
* 70 1365
* 153 13545
* 1 13545
= 23513 23514
refl 23512
law 23516
subst 23515 70 22193 22202 23517
= 1 23513
spec 13502 1 13503
spec 22411 1365 23520
subst 23519 23512 23440 23521 23517
subst 23483 23512 23506 23518 23522
subst 23483 23506 23485 23511 23523
subst 23483 23485 23292 23505 23524
refl 23451
law 23526
subst 23482 23440 23292 23525 23527
subst 23453 23454 23294 23480 23528
+ 23423 1
* 117 23530
+ 23443 391
= 23531 23532
= 17523 17528
all 23534
spec 74 17 2866
spec 23535 23416 23536
spec 23533 491 23537
subst 23450 23451 23294 23529 23538
refl 23447
law 23540
subst 23449 23441 23294 23539 23541
+ 1 23444
= 23445 23543
refl 23442
law 23545
subst 23544 23440 23292 23525 23546
subst 23446 23447 23295 23542 23547
spec 23533 23417 23537
subst 23439 23442 23295 23548 23549
refl 23436
law 23551
subst 23438 23430 23295 23550 23552
+ 1 23433
= 23434 23554
= 23432 1
* 17 23414
* 1 23557
* 117 23421
* 5 23559
= 23560 59
= 23559 1
* 22193 1358
spec 23509 1358 23510
* 70 1358
* 153 13376
* 1 13376
= 23566 23567
refl 23565
law 23569
subst 23568 70 22193 22202 23570
= 1 23566
spec 22411 1358 23520
subst 23572 23565 23557 23573 23570
subst 23562 23565 23563 23571 23574
subst 23562 23563 23289 23564 23575
refl 23558
law 23577
subst 23561 23557 23289 23576 23578
* 22193 23414
spec 23509 23414 23510
* 70 23414
* 153 23421
* 1 23421
= 23583 23584
refl 23582
law 23586
subst 23585 70 22193 22202 23587
= 1 23583
spec 22411 23414 23520
subst 23589 23582 23429 23590 23587
subst 23556 23582 23580 23588 23591
subst 23556 23580 23558 23581 23592
subst 23556 23558 23290 23579 23593
refl 23431
law 23595
subst 23555 23429 23290 23594 23596
subst 23435 23436 23296 23553 23597
+ 23422 1
* 117 23599
+ 23432 391
= 23600 23601
spec 23535 23415 23536
spec 23602 23418 23603
subst 23428 23431 23296 23598 23604
= 23299 391
= 23298 1
+ 1368 5
* 23608 23608
+ 11193 17
* 23610 23610
= 23611 1
+ 23415 23416
+ 23613 23417
+ 23422 23423
+ 23615 1
+ 23422 23530
= 23616 23617
* 17 16365
* 17 23619
+ 23620 5
+ 23621 1
+ 23620 8
= 23622 23623
all 23624
spec 23 23415 2866
spec 23625 23416 23626
spec 23618 23417 23627
* 1368 23608
* 5 23608
+ 23629 23630
* 11193 23610
* 17 23610
+ 23632 23633
= 23634 1
+ 23613 23630
+ 23615 23633
= 23637 23616
= 23633 1
* 5 1368
+ 23640 491
* 17 11193
+ 23642 13650
+ 1 13650
= 23643 23644
= 23642 1
* 64 117
* 2324 1
* 5 70
= 23648 23649
spec 85 5 10495
spec 23650 117 23651
* 59 117
* 69 132
= 23654 12273
= 70 22193
spec 66 5 2866
spec 23656 1 23657
refl 23653
law 23659
subst 23655 59 64 23658 23660
= 1 23654
spec 22412 1 22413
spec 84 117 23663
subst 23662 23653 23640 23664 23660
subst 23646 23653 23647 23661 23665
subst 23646 23647 23416 23652 23666
refl 23641
law 23668
subst 23645 23640 23416 23667 23669
+ 11193 1
* 17 23671
+ 23642 70
= 23672 23673
* 117 8
+ 153 391
= 23675 23676
all 23677
spec 74 5 2866
spec 23678 1368 23679
spec 23674 5 23680
subst 23639 23641 23417 23670 23681
refl 23636
law 23683
subst 23638 23630 23417 23682 23684
+ 1 23633
= 23634 23686
= 23632 1
* 1368 1368
* 1368 5
+ 23689 23690
* 11193 11193
* 11193 17
+ 23692 23693
= 23694 1
+ 23415 23690
+ 23422 23693
= 23697 23599
= 23693 1
* 1 153
* 5 151
= 23701 59
refl 23700
law 23703
subst 23702 153 1365 22636 23704
* 11193 1
* 5 1523
= 23706 23707
spec 85 117 10495
spec 23708 5 23709
subst 23699 23700 23416 23705 23710
refl 23696
law 23712
subst 23698 23690 23416 23711 23713
+ 1 23693
= 23694 23715
= 23692 1
* 117 1368
* 1 23718
* 132 11193
* 5 23720
= 23721 59
= 23720 1
* 1368 117
spec 23708 117 23709
* 391 117
* 2507 132
= 23727 12273
spec 13963 1 13964
refl 23726
law 23730
subst 23728 391 1368 23729 23731
= 1 23727
spec 13424 1 13425
spec 13501 117 23734
subst 23733 23726 23718 23735 23731
subst 23723 23726 23724 23732 23736
subst 23723 23724 23414 23725 23737
refl 23719
law 23739
subst 23722 23718 23414 23738 23740
spec 23708 1368 23709
subst 23717 23719 23415 23741 23742
refl 23691
law 23744
subst 23716 23689 23415 23743 23745
subst 23695 23696 23613 23714 23746
* 11193 23671
+ 23692 23706
= 23748 23749
* 11347 8
* 11347 5
* 11347 1
+ 23752 23753
= 23751 23754
all 23755
spec 74 1368 2866
spec 23756 1368 23757
spec 23750 5 23758
subst 23688 23691 23613 23747 23759
refl 23631
law 23761
subst 23687 23629 23613 23760 23762
subst 23635 23636 23614 23685 23763
* 23610 1
+ 23706 70
= 23765 23766
+ 11347 5
* 23768 1
+ 23753 59
= 23769 23770
all 23771
spec 80 1368 2866
spec 23772 5 23773
spec 23767 23608 23774
subst 23612 23631 23614 23764 23775
subst 23612 23614 23419 23628 23776
* 23608 1369
* 23610 11194
= 23779 23765
spec 12215 1368 12216
refl 23778
law 23782
subst 23780 1369 23608 23781 23783
* 1 11194
= 23298 23785
refl 1370
law 23787
subst 23786 1369 23608 23781 23788
subst 23607 23778 23609 23784 23789
subst 23607 23609 23419 23777 23790
refl 1371
law 23792
subst 23606 1370 23419 23791 23793
subst 23413 23420 23296 23605 23794
refl 1372
law 23796
subst 23412 1371 23296 23795 23797
subst 23302 23303 23297 23411 23798
subst 23301 1372 23297 23799 23797
= 23287 1380
= 23286 1
+ 23295 23290
+ 23310 23305
= 23804 1
+ 23290 23294
+ 23292 23806
+ 23307 23317
+ 23305 23340
= 23808 23809
spec 23349 23290 23350
spec 23810 23294 23811
+ 23294 23290
+ 23292 23813
+ 23309 23305
+ 23307 23815
= 23816 23340
= 23815 1
+ 23290 23293
+ 23292 23819
spec 23810 23293 23811
+ 23293 23290
+ 23292 23822
+ 23308 23305
+ 23307 23824
= 23825 23340
spec 23369 23290 23370
refl 23823
law 23828
subst 23826 23822 23819 23827 23829
spec 23377 23290 23383
subst 23818 23823 23820 23830 23831
subst 23818 23820 23806 23821 23832
refl 23814
law 23834
subst 23817 23813 23806 23833 23835
spec 23392 23290 23393
subst 23805 23814 23807 23836 23837
subst 23805 23807 23296 23812 23838
+ 23295 23279
+ 23310 23285
= 23841 23390
= 23285 1
* 1358 1361
* 17 23844
* 13376 491
* 117 23846
= 23847 391
= 23846 1
* 1 1368
* 117 23850
* 5 11193
* 132 23852
= 23853 1
* 391 1368
* 2507 11193
* 1 11193
= 23856 23857
refl 23855
law 23859
subst 23858 391 1368 23729 23860
= 1 23856
spec 13501 1368 23734
subst 23862 23855 23851 23863 23860
subst 23854 23855 23689 23861 23864
subst 23854 23689 23719 23742 23865
subst 23854 23719 23415 23741 23866
* 117 1382
* 132 23112
= 23869 1523
= 23112 1
* 1 391
* 5 2507
= 23873 59
refl 23872
law 23875
subst 23874 391 1368 23729 23876
* 1368 1
spec 23708 1 23709
* 391 1
* 2507 5
= 23881 64
refl 23880
law 23883
subst 23882 391 1368 23729 23884
= 1 23881
spec 13501 1 23734
subst 23886 23880 1382 23887 23884
subst 23871 23880 23878 23885 23888
subst 23871 23878 23872 23879 23889
subst 23871 23872 23850 23877 23890
refl 23868
law 23892
subst 23870 1382 23850 23891 23893
spec 22655 1361 22656
subst 23849 23868 23851 23894 23895
subst 23849 23851 23415 23867 23896
refl 23845
law 23898
subst 23848 23844 23415 23897 23899
* 23284 1
* 117 22653
= 23901 23902
spec 13502 1358 13503
spec 23903 1361 23904
subst 23843 23845 23429 23900 23905
subst 23843 23429 23290 23594 23906
refl 23840
law 23908
subst 23842 23279 23290 23907 23909
+ 1 23285
= 23286 23911
= 23283 1
+ 23292 23292
+ 23293 23914
+ 23307 23307
+ 23308 23916
= 23917 1
+ 23293 23292
+ 23292 23919
+ 23308 23307
+ 23307 23921
= 23922 23340
spec 23369 23292 23370
refl 23920
law 23925
subst 23923 23919 23294 23924 23926
+ 23308 23340
= 23928 23376
+ 14264 8
+ 14264 1
+ 5 23931
= 23930 23932
all 23933
spec 34 23293 2866
spec 23934 23292 23935
spec 23929 23292 23936
subst 23918 23920 23295 23927 23937
+ 23293 23265
+ 23308 23272
= 23940 23367
= 23272 1
* 5456 23292
* 5456 23307
= 23944 1
* 51 23292
+ 23946 23946
* 51 23307
+ 23948 23948
= 23949 1
+ 23292 23946
+ 23307 23948
= 23952 23340
spec 56 23292 2866
refl 23951
law 23955
subst 23953 23946 23292 23954 23956
+ 1 23948
= 23949 23958
refl 23947
law 23960
subst 23959 23946 23292 23954 23961
subst 23950 23951 23914 23957 23962
spec 5480 23292 5487
subst 23945 23947 23914 23963 23964
* 5456 23264
* 5456 23271
= 23967 5478
= 23271 1
* 23291 1
* 23306 5
= 23971 1
* 1 13952
* 5 23973
* 5 13445
* 17 23975
= 23976 1
* 64 13952
spec 23650 13952 23651
* 59 13952
* 69 13445
* 1 13445
= 23981 23982
refl 23980
law 23984
subst 23983 59 64 23658 23985
= 1 23981
spec 84 13952 23663
subst 23987 23980 23974 23988 23985
subst 23977 23980 23978 23986 23989
subst 23977 23978 23292 23979 23990
* 5 22406
* 13445 5
* 17 23993
= 23994 70
= 23993 1
* 17 1368
* 117 11193
= 23998 1
* 22193 117
spec 23509 117 23510
* 70 117
* 153 132
= 24003 12273
refl 24002
law 24005
subst 24004 70 22193 22202 24006
= 1 24003
spec 22411 117 23520
subst 24008 24002 23997 24009 24006
subst 23999 24002 24000 24007 24010
subst 23999 24000 23973 24001 24011
* 117 2507
= 24013 391
refl 22407
law 24015
subst 24014 391 1368 23729 24016
spec 13956 1 13957
subst 23996 22407 23997 24017 24018
subst 23996 23997 23973 24012 24019
refl 23992
law 24021
subst 23995 22406 23973 24020 24022
* 23306 1
* 17 13954
= 24024 24025
spec 22412 13952 22413
spec 24026 1 24027
subst 23972 23992 23974 24023 24028
subst 23972 23974 23292 23991 24029
= 23271 64
= 23270 1
* 13952 5
* 13445 17
= 24034 1
* 17 153
* 117 151
= 24037 391
refl 24036
law 24039
subst 24038 153 1365 22636 24040
spec 13956 5 13957
subst 24035 24036 23484 24041 24042
subst 24035 23484 23291 23502 24043
= 23270 22193
refl 23263
law 24046
subst 24045 500 13952 13965 24047
subst 24032 24033 23291 24044 24048
refl 23264
law 24050
subst 24031 23263 23291 24049 24051
subst 23969 23970 23292 24030 24052
refl 23966
law 24054
subst 23968 23264 23292 24053 24055
* 1 23271
= 23272 24057
refl 23265
law 24059
subst 24058 221 5456 5507 24060
subst 23942 23966 23943 24056 24061
subst 23942 23943 23914 23965 24062
refl 23939
law 24064
subst 23941 23265 23914 24063 24065
+ 1 23272
= 23283 24067
refl 23277
law 24069
subst 24068 23276 23293 23477 24070
subst 23913 23939 23915 24066 24071
subst 23913 23915 23295 23938 24072
refl 23280
law 24074
subst 23912 23277 23295 24073 24075
subst 23802 23840 23803 23910 24076
subst 23802 23803 23296 23839 24077
refl 23281
law 24079
subst 23801 23280 23296 24078 24080
subst 23288 23303 23297 23411 24081
subst 23288 23297 1372 23800 24082
* 1 13650
+ 24084 23272
+ 24085 23262
* 391 491
+ 23283 24087
+ 24088 51
= 24086 24089
subst 13653 1358 1359 2866 13741
* 10654 1
+ 24092 23272
+ 24093 23262
+ 391 23272
* 117 10654
* 24096 491
+ 24095 24097
+ 24098 51
= 24094 24099
= 1 13650
refl 491
law 24102
subst 24101 491 1363 2866 24103
* 10654 22691
+ 24105 23272
+ 24106 23262
= 24107 1
* 1 22193
* 1 24084
+ 23292 17
+ 23292 24111
+ 24110 24112
+ 24110 24113
+ 24109 24114
+ 51 24115
* 17 1363
+ 24117 23265
* 17 1359
* 24119 1361
+ 24118 24120
+ 24121 51
* 117 22691
+ 24123 23272
+ 24124 24097
+ 24125 51
= 1 24126
= 24126 1
+ 24115 51
* 5 1365
* 5 22620
+ 23307 117
+ 23307 24132
+ 24131 24133
+ 24131 24134
+ 24130 24135
+ 24136 51
= 24137 1
+ 51 24114
+ 24109 24139
+ 24130 238
+ 24130 1
+ 51 24142
= 24141 24143
* 17 13545
+ 24145 8
+ 24145 1
+ 5 24147
= 24146 24148
all 24149
spec 34 24109 2866
spec 24150 51 24151
spec 24144 24114 24152
+ 24114 51
+ 24109 24154
+ 24135 51
+ 24130 24156
= 24157 24142
= 24156 1
+ 51 24113
+ 24110 24160
+ 24131 238
+ 24131 1
+ 51 24163
= 24162 24164
* 17 13376
* 17 24166
+ 24167 8
+ 24167 1
+ 5 24169
= 24168 24170
all 24171
spec 34 24110 2866
spec 24172 51 24173
spec 24165 24113 24174
+ 24113 51
+ 24110 24176
+ 24134 51
+ 24131 24178
= 24179 24163
= 24178 1
+ 51 24112
+ 24110 24182
spec 24165 24112 24174
+ 24112 51
+ 24110 24185
+ 24133 51
+ 24131 24187
= 24188 24163
= 24187 1
+ 51 24111
+ 23292 24191
spec 23342 24111 23351
+ 24111 51
+ 23292 24194
+ 24132 51
+ 23307 24196
= 24197 23340
= 24196 1
+ 23292 12192
spec 23342 17 23351
+ 23292 1359
+ 23307 10654
= 24203 23340
spec 9707 51 9708
refl 24202
law 24206
subst 24204 1359 12192 24205 24207
+ 24132 1
+ 23307 118
= 24209 24210
spec 23381 17 23382
spec 24211 51 24212
subst 24199 24202 24200 24208 24213
subst 24199 24200 24191 24201 24214
refl 24195
law 24216
subst 24198 24194 24191 24215 24217
+ 24133 1
+ 23307 24209
= 24219 24220
spec 23381 24111 23382
spec 24221 51 24222
subst 24190 24195 24192 24218 24223
subst 24190 24192 24182 24193 24224
refl 24186
law 24226
subst 24189 24185 24182 24225 24227
+ 24134 1
+ 24131 24219
= 24229 24230
+ 24167 5
+ 24232 1
= 24233 24168
all 24234
spec 23 24110 2866
spec 24235 24112 24236
spec 24231 51 24237
subst 24181 24186 24183 24228 24238
subst 24181 24183 24160 24184 24239
refl 24177
law 24241
subst 24180 24176 24160 24240 24242
+ 24135 1
+ 24131 24229
= 24244 24245
spec 24235 24113 24236
spec 24246 51 24247
subst 24159 24177 24161 24243 24248
subst 24159 24161 24139 24175 24249
refl 24155
law 24251
subst 24158 24154 24139 24250 24252
+ 24136 1
+ 24130 24244
= 24254 24255
+ 24145 5
+ 24257 1
= 24258 24146
all 24259
spec 23 24109 2866
spec 24260 24114 24261
spec 24256 51 24262
subst 24138 24155 24140 24253 24263
subst 24138 24140 24116 24153 24264
= 24126 1380
= 24125 1
+ 24109 24110
+ 24113 24268
+ 24130 24131
+ 24134 24270
= 24271 1
+ 24109 24113
+ 24110 24273
+ 24131 24142
+ 24130 24163
= 24275 24276
spec 24172 24109 24173
spec 24277 24113 24278
+ 24112 24268
+ 24110 24280
+ 24133 24270
+ 24131 24282
= 24283 24163
= 24282 1
+ 24110 24111
+ 24109 24286
+ 23292 24287
+ 24131 24132
+ 24130 24289
+ 23307 24290
= 24291 1
+ 23292 24286
+ 24109 24293
+ 23307 24289
+ 24130 24295
= 24296 24142
+ 23307 24163
+ 24131 23340
= 24298 24299
spec 23349 24110 23350
spec 24300 24111 24301
refl 24294
law 24303
subst 24297 24293 24113 24302 24304
+ 23307 24142
+ 24130 23340
= 24306 24307
spec 23349 24109 23350
spec 24308 24286 24309
subst 24292 24294 24273 24305 24310
+ 24111 24268
+ 23292 24312
+ 24132 24270
+ 23307 24314
= 24315 23340
= 24314 1
+ 24110 17
+ 24109 24318
+ 23292 24319
+ 24131 117
+ 24130 24321
+ 23307 24322
= 24323 1
+ 23292 24318
+ 24109 24325
+ 23307 24321
+ 24130 24327
= 24328 24142
spec 24300 17 24301
refl 24326
law 24331
subst 24329 24325 24286 24330 24332
spec 24308 24318 24309
subst 24324 24326 24287 24333 24334
+ 17 24268
+ 23292 24336
+ 117 24270
+ 23307 24338
= 24339 23340
= 24338 1
+ 17 24110
+ 24109 24342
+ 117 24131
+ 24130 24344
= 24345 24142
spec 9707 24110 9708
refl 24343
law 24348
subst 24346 24342 24318 24347 24349
+ 117 24142
+ 24130 118
= 24351 24352
spec 10105 24109 10106
spec 24353 24110 24354
subst 24341 24343 24319 24350 24355
refl 24337
law 24357
subst 24340 24336 24319 24356 24358
spec 24211 24268 24212
subst 24317 24337 24320 24359 24360
subst 24317 24320 24287 24335 24361
refl 24313
law 24363
subst 24316 24312 24287 24362 24364
spec 24221 24268 24222
subst 24285 24313 24288 24365 24366
subst 24285 24288 24273 24311 24367
refl 24281
law 24369
subst 24284 24280 24273 24368 24370
spec 24231 24268 24237
subst 24272 24281 24274 24371 24372
subst 24272 24274 24115 24279 24373
+ 24113 24120
+ 24134 24097
= 24376 24229
= 24097 1
+ 17 13650
* 24379 1361
+ 117 1358
* 24381 491
= 24382 1
+ 1362 23267
+ 22690 23262
= 24385 1
+ 24109 23267
+ 24130 23262
= 24388 24142
= 23262 1
* 17 24109
* 117 24130
= 24392 1
* 17 22193
* 1 24394
* 5 22624
= 24396 59
= 22624 1
* 22193 17
spec 23509 17 23510
* 70 17
= 22633 1368
refl 24401
law 24403
subst 24402 70 22193 22202 24404
= 1 22633
spec 22411 17 23520
subst 24406 24401 24394 24407 24404
subst 24398 24401 24399 24405 24408
subst 24398 24399 24084 24400 24409
refl 24395
law 24411
subst 24397 24394 24084 24410 24412
* 22193 22193
spec 23509 22193 23510
* 70 22193
* 153 1365
= 24417 23416
refl 24416
law 24419
subst 24418 70 22193 22202 24420
= 1 24417
spec 22411 22193 23520
subst 24422 24416 24391 24423 24420
subst 24393 24416 24414 24421 24424
subst 24393 24414 24395 24415 24425
subst 24393 24395 24110 24413 24426
* 17 1362
* 117 22690
= 24429 391
= 22690 1
* 1 70
* 5 153
= 24433 59
refl 24432
law 24435
subst 24434 70 22193 22202 24436
* 22193 1
spec 23509 1 23510
* 70 1
* 153 5
= 24441 64
refl 24440
law 24443
subst 24442 70 22193 22202 24444
= 1 24441
spec 22411 1 23520
subst 24446 24440 1362 24447 24444
subst 24431 24440 24438 24445 24448
subst 24431 24438 24432 24439 24449
subst 24431 24432 24109 24437 24450
refl 24428
law 24452
subst 24430 1362 24109 24451 24453
* 1358 1
* 117 391
= 24455 24456
spec 13502 17 13503
spec 24457 1361 24458
subst 24390 24428 24391 24454 24459
subst 24390 24391 24110 24427 24460
refl 24387
law 24462
subst 24389 23267 24110 24461 24463
+ 1 23262
= 24385 24465
refl 24384
law 24467
subst 24466 1362 24109 24451 24468
subst 24386 24387 24268 24464 24469
* 24381 1
+ 391 24455
= 24471 24472
* 10140 1
+ 1523 59
= 24474 24475
all 24476
spec 80 17 2866
spec 24477 13650 24478
spec 24473 1361 24479
subst 24383 24384 24268 24470 24480
* 1 491
= 24097 24482
= 24096 1
* 17 12192
+ 51 117
* 117 24486
= 24487 1
* 17 51
+ 24489 13650
* 117 51
+ 24491 1358
+ 1 1358
= 24492 24493
spec 53 17 2866
refl 24490
law 24496
subst 24494 24489 17 24495 24497
* 117 238
+ 24491 391
= 24499 24500
spec 23535 51 23536
spec 24501 17 24502
subst 24488 24490 24379 24498 24503
= 24096 391
refl 24119
law 24506
subst 24505 1359 12192 24205 24507
subst 24484 24485 24379 24504 24508
refl 24120
law 24510
subst 24483 24119 24379 24509 24511
subst 24378 24380 24268 24481 24512
refl 24375
law 24514
subst 24377 24120 24268 24513 24515
+ 1 24097
= 24125 24517
= 24124 1
+ 24318 23914
+ 24321 23916
= 24521 1
+ 17 23914
+ 24110 24523
+ 117 23916
+ 24131 24525
= 24526 24163
= 24525 1
+ 17 23292
+ 23292 24529
+ 117 23307
+ 23307 24531
= 24532 23340
spec 9707 23292 9708
refl 24530
law 24535
subst 24533 24529 24111 24534 24536
+ 117 23340
= 24538 24210
spec 10105 23292 10106
spec 24539 23292 24540
subst 24528 24530 24112 24537 24541
refl 24524
law 24543
subst 24527 24523 24112 24542 24544
+ 24321 1
+ 24131 118
= 24546 24547
spec 24235 17 24236
spec 24548 23914 24549
subst 24522 24524 24113 24545 24550
+ 24318 23265
+ 24321 23272
= 24553 24546
refl 24552
law 24555
subst 24554 23265 23914 24063 24556
= 24124 24067
= 24123 1
+ 51 24109
* 17 24560
+ 51 24130
* 117 24562
= 24563 1
+ 24489 24391
+ 24491 24392
= 24566 1
+ 17 24391
+ 117 24392
= 24569 118
refl 24568
law 24571
subst 24570 24391 24110 24427 24572
+ 1 24392
= 24566 24574
refl 24565
law 24576
subst 24575 24489 17 24495 24577
subst 24567 24568 24342 24573 24578
spec 24501 24109 24502
subst 24564 24565 24342 24579 24580
subst 24564 24342 24318 24347 24581
= 24123 391
= 22691 1
+ 24109 51
+ 1 24130
= 24142 24586
spec 15 24109 2866
spec 24587 51 24588
= 22691 1380
refl 1363
law 24591
subst 24590 1362 24109 24451 24592
subst 24584 24585 24560 24589 24593
refl 24117
law 24595
subst 24583 1363 24560 24594 24596
subst 24559 24561 24318 24582 24597
refl 24118
law 24599
subst 24558 24117 24318 24598 24600
subst 24519 24552 24520 24557 24601
subst 24519 24520 24113 24551 24602
refl 24121
law 24604
subst 24518 24118 24113 24603 24605
subst 24267 24375 24269 24516 24606
subst 24267 24269 24115 24374 24607
refl 24122
law 24609
subst 24266 24121 24115 24608 24610
subst 24128 24129 24116 24265 24611
subst 24127 24122 24116 24612 24610
+ 51 24273
+ 24614 24110
+ 24130 24134
+ 51 24616
+ 24617 24131
= 24618 1
+ 24273 24110
+ 51 24620
+ 24616 24131
+ 51 24622
= 24623 238
= 24622 1
+ 24113 24110
+ 24109 24626
+ 24134 24131
+ 24130 24628
= 24629 24142
= 24628 1
+ 24112 24110
+ 24110 24632
+ 24133 24131
+ 24131 24634
= 24635 24163
= 24634 1
+ 24111 24110
+ 23292 24638
+ 24132 24131
+ 23307 24640
= 24641 23340
= 24640 1
+ 23292 24342
+ 23307 24344
= 24645 23340
refl 24644
law 24647
subst 24646 24342 24318 24347 24648
spec 24211 24110 24212
subst 24643 24644 24325 24649 24650
subst 24643 24325 24286 24330 24651
refl 24639
law 24653
subst 24642 24638 24286 24652 24654
spec 24221 24110 24222
subst 24637 24639 24293 24655 24656
subst 24637 24293 24113 24302 24657
refl 24633
law 24659
subst 24636 24632 24113 24658 24660
spec 24231 24110 24237
subst 24631 24633 24114 24661 24662
refl 24627
law 24664
subst 24630 24626 24114 24663 24665
+ 24616 1
+ 24130 24229
= 24667 24668
spec 24260 24113 24261
spec 24669 24110 24670
subst 24625 24627 24115 24666 24671
refl 24621
law 24673
subst 24624 24620 24115 24672 24674
+ 24617 1
+ 51 24667
= 24676 24677
spec 5661 24273 5662
spec 24678 24110 24679
subst 24619 24621 24116 24675 24680
+ 24614 23267
+ 24617 23262
= 24683 24676
refl 24682
law 24685
subst 24684 23267 24110 24461 24686
= 24107 24465
* 1359 1363
+ 24689 23265
= 24106 1
+ 51 24319
+ 24692 23914
+ 51 24322
+ 24694 23916
= 24695 1
+ 24319 23914
+ 51 24697
+ 24322 23916
+ 51 24699
= 24700 238
= 24699 1
+ 24109 24520
+ 24130 24521
= 24704 24142
refl 24703
law 24706
subst 24705 24520 24113 24551 24707
+ 24322 1
+ 24130 24546
= 24709 24710
spec 24260 24318 24261
spec 24711 23914 24712
subst 24702 24703 24273 24708 24713
refl 24698
law 24715
subst 24701 24697 24273 24714 24716
+ 24694 1
+ 51 24709
= 24718 24719
spec 5661 24319 5662
spec 24720 23914 24721
subst 24696 24698 24614 24717 24722
+ 24692 23265
+ 24694 23272
= 24725 24718
refl 24724
law 24727
subst 24726 23265 23914 24063 24728
= 24106 24067
= 24105 1
* 12192 24560
* 24486 24562
= 24733 1
+ 24560 24318
+ 24562 1
= 24736 24143
spec 5661 24109 5662
spec 24737 24318 24738
* 51 24560
+ 24740 24561
* 51 24562
+ 24742 24563
= 24743 1
+ 24560 24561
+ 24562 24563
= 24746 24736
refl 24745
law 24748
subst 24747 24561 24318 24582 24749
+ 1 24563
= 24743 24751
= 24742 1
* 51 24109
+ 22775 24754
* 51 24130
+ 22775 24756
= 24757 1
+ 51 24754
+ 51 24756
= 24760 238
spec 56 24109 2866
refl 24759
law 24763
subst 24761 24754 24109 24762 24764
+ 1 24756
= 24757 24766
refl 24755
law 24768
subst 24767 22775 51 22805 24769
subst 24758 24759 24560 24765 24770
* 51 238
+ 22775 55
= 24772 24773
* 51 8
+ 239 55
= 24775 24776
all 24777
spec 74 51 2866
spec 24778 51 24779
spec 24774 24109 24780
subst 24753 24755 24560 24771 24781
refl 24741
law 24783
subst 24752 24740 24560 24782 24784
subst 24744 24745 24735 24750 24785
* 24486 1
+ 55 391
= 24787 24788
spec 5485 17 5486
spec 24789 24560 24790
subst 24734 24741 24735 24786 24791
subst 24734 24735 24692 24739 24792
* 12192 1363
* 24486 22691
= 24795 24787
refl 24794
law 24797
subst 24796 1363 24560 24594 24798
* 1 22691
= 24105 24800
refl 24689
law 24802
subst 24801 1359 12192 24205 24803
subst 24731 24794 24732 24799 24804
subst 24731 24732 24692 24793 24805
refl 24690
law 24807
subst 24730 24689 24692 24806 24808
subst 24691 24724 24693 24729 24809
subst 24691 24693 24614 24723 24810
+ 24690 23267
refl 24812
law 24813
subst 24688 24690 24614 24811 24814
subst 24108 24682 24615 24687 24815
subst 24108 24615 24116 24681 24816
subst 24108 24116 24122 24613 24817
subst 24100 1363 491 24104 24818
subst 24090 1359 1358 24091 24819
subst 23275 23281 1372 24083 24820
+ 23292 24131
+ 23292 24822
+ 24110 24823
= 1 23274
+ 24823 24110
+ 23307 24167
+ 23307 24827
+ 24828 24131
= 24829 1
+ 24110 24822
+ 23292 24831
spec 24300 24822 24301
+ 24822 24110
+ 23292 24834
+ 24827 24131
+ 23307 24836
= 24837 23340
= 24836 1
+ 24110 24131
+ 23292 24840
spec 24300 24131 24301
+ 24131 24110
+ 23292 24843
+ 24167 24131
+ 23307 24845
= 24846 23340
+ 1 24167
= 24169 24848
spec 15 24131 2866
spec 24849 24110 24850
refl 24844
law 24852
subst 24847 24843 24840 24851 24853
+ 24827 1
+ 23307 24169
= 24855 24856
spec 23381 24131 23382
spec 24857 24110 24858
subst 24839 24844 24841 24854 24859
subst 24839 24841 24831 24842 24860
refl 24835
law 24862
subst 24838 24834 24831 24861 24863
+ 24828 1
+ 23307 24855
= 24865 24866
spec 23381 24822 23382
spec 24867 24110 24868
subst 24830 24835 24832 24864 24869
subst 24830 24832 24824 24833 24870
+ 24823 23267
+ 24828 23262
= 24873 24865
refl 24872
law 24875
subst 24874 23267 24110 24461 24876
= 23274 24465
= 23273 1
+ 24131 23914
+ 24167 23916
= 24881 1
+ 24131 23292
+ 23292 24883
+ 24167 23307
+ 23307 24885
= 24886 23340
spec 24849 23292 24850
refl 24884
law 24889
subst 24887 24883 24822 24888 24890
+ 24167 23340
= 24892 24856
* 117 16365
* 117 24894
+ 24895 8
+ 24895 1
+ 5 24897
= 24896 24898
all 24899
spec 34 24131 2866
spec 24900 23292 24901
spec 24893 23292 24902
subst 24882 24884 24823 24891 24903
+ 24131 23265
+ 24167 23272
= 24906 24169
refl 24905
law 24908
subst 24907 23265 23914 24063 24909
= 23273 24067
= 23269 1
* 132 24145
= 24913 1
* 17 22625
= 24915 70
refl 24396
law 24917
subst 24916 22624 22620 22648 24918
* 1365 1365
spec 22630 1365 22631
* 151 13545
= 24922 23514
refl 24417
law 24924
subst 24923 153 1365 22636 24925
= 1 24922
spec 22643 1365 22644
subst 24927 24417 24392 24928 24925
subst 24914 24417 24920 24926 24929
subst 24914 24920 24396 24921 24930
subst 24914 24396 24131 24919 24931
* 132 13650
* 132 24933
= 24934 1523
= 24933 1
* 17 151
= 24937 70
refl 24433
law 24939
subst 24938 153 1365 22636 24940
* 1365 5
spec 22630 5 22631
* 151 17
= 24944 22193
refl 24441
law 24946
subst 24945 153 1365 22636 24947
= 1 24944
spec 22643 5 22644
subst 24949 24441 22690 24950 24947
subst 24936 24441 24942 24948 24951
subst 24936 24942 24433 24943 24952
subst 24936 24433 24130 24941 24953
refl 24429
law 24955
subst 24935 22690 24130 24954 24956
spec 22655 491 22656
subst 24912 24429 24392 24957 24958
subst 24912 24392 24131 24932 24959
refl 23266
law 24961
subst 24911 23262 24131 24960 24962
subst 24879 24905 24880 24910 24963
subst 24879 24880 24823 24904 24964
refl 23268
law 24966
subst 24878 23266 24823 24965 24967
subst 23275 24872 24826 24877 24968
subst 23275 24826 24824 24871 24969
subst 24825 23268 24824 24970 24967
+ 22193 1365
* 24972 24972
+ 1365 13545
* 24974 24974
= 24975 1
+ 24110 23292
+ 24977 24822
+ 24131 23307
+ 24979 1
= 24980 24299
spec 24235 23292 24236
spec 24981 24822 24982
* 22193 24972
* 1365 24972
+ 24984 24985
* 1365 24974
* 13545 24974
+ 24987 24988
= 24989 1
+ 24977 24985
+ 24979 24988
= 24992 24980
= 24988 1
* 1365 22193
+ 24995 24920
* 13545 1365
* 13545 13545
+ 24997 24998
= 24999 1
+ 23292 24920
+ 23307 24998
= 25002 23340
= 24998 1
subst 25004 24396 24131 24919 24921
refl 25001
law 25006
subst 25003 24920 24131 25005 25007
+ 1 24998
= 24999 25009
= 24997 1
* 117 22193
* 5 25012
* 132 1365
* 17 25014
= 25015 70
= 25014 1
* 5 12280
= 25018 59
refl 22492
law 25020
subst 25019 500 13952 13965 25021
* 1368 17
spec 23708 17 23709
* 391 17
* 2507 117
= 25026 1368
refl 25025
law 25028
subst 25027 391 1368 23729 25029
= 1 25026
spec 13501 17 23734
subst 25031 25025 25012 25032 25029
subst 25017 25025 25023 25030 25033
subst 25017 25023 22492 25024 25034
subst 25017 22492 23973 25022 25035
refl 25013
law 25037
subst 25016 25012 23973 25036 25038
spec 22630 22193 22631
subst 25011 25013 23974 25039 25040
subst 25011 23974 23292 23991 25041
refl 24996
law 25043
subst 25010 24995 23292 25042 25044
subst 25000 25001 24822 25008 25045
+ 1365 1
* 13545 25047
+ 24997 22628
= 25048 25049
* 13383 8
* 13383 5
+ 25052 13547
= 25051 25053
all 25054
spec 74 1365 2866
spec 25055 22193 25056
spec 25050 1365 25057
subst 24994 24996 24822 25046 25058
refl 24991
law 25060
subst 24993 24985 24822 25059 25061
+ 1 24988
= 24989 25063
= 24987 1
+ 24414 23506
* 1365 13545
+ 24920 25067
= 25068 1
+ 24110 23506
+ 24131 25067
= 25071 24163
= 25067 1
subst 25073 23485 23292 23505 23511
refl 25070
law 25075
subst 25072 23506 23292 25074 25076
+ 1 25067
= 25068 25078
= 24920 1
subst 25080 24395 24110 24413 24415
refl 25066
law 25082
subst 25079 24414 24110 25081 25083
subst 25069 25070 24977 25077 25084
* 1365 25047
+ 24920 23507
= 25086 25087
* 13545 8
* 13545 5
+ 25090 22628
= 25089 25091
all 25092
spec 74 22193 2866
spec 25093 22193 25094
spec 25088 1365 25095
subst 25065 25066 24977 25085 25096
refl 24986
law 25098
subst 25064 24984 24977 25097 25099
subst 24990 24991 24978 25062 25100
* 24974 1
+ 23507 22628
= 25102 25103
+ 13545 5
* 25105 1
+ 22628 59
= 25106 25107
all 25108
spec 80 22193 2866
spec 25109 1365 25110
spec 25104 24972 25111
subst 24976 24986 24978 25101 25112
subst 24976 24978 24824 24983 25113
* 24972 1366
* 24974 23259
= 25116 25102
= 23259 1
+ 1365 22193
+ 13545 1
+ 1 13545
= 25120 25121
spec 15 1365 2866
spec 25122 22193 25123
= 23259 25120
refl 1366
law 25126
subst 25125 70 22193 22202 25127
subst 25118 25119 24972 25124 25128
refl 25115
law 25130
subst 25117 1366 24972 25129 25131
* 1 23259
= 23260 25133
refl 1367
law 25135
subst 25134 1366 24972 25129 25136
subst 23261 25115 24973 25132 25137
subst 23261 24973 24824 25114 25138
subst 23261 24824 23268 24971 25139
subst 23261 23268 1372 24821 25140
intro 25141
intro 25142
gen 25143
gen 25144
gen 25145
gen 25146
mp 1379 23258 25147
intro 25148
= 117 22913
imp 25150 89
imp 22912 25151
imp 25152 89
imp 25153 89
imp 22910 25154
imp 25155 89
imp 25156 89
all 25157
imp 25158 89
imp 25159 89
all 25160
imp 25161 89
imp 21261 89
= 283 21309
imp 25164 89
imp 21307 25165
imp 25166 89
imp 25167 89
imp 21305 25168
imp 25169 89
imp 25170 89
all 25171
imp 25172 89
imp 25173 89
all 25174
imp 25175 89
= 267 21349
= 260 21351
imp 25178 89
imp 25177 25179
imp 25180 89
imp 25181 89
imp 2319 25182
imp 25183 89
imp 25184 89
all 25185
imp 25186 89
imp 25187 89
all 25188
imp 25189 89
* 1442 132
s 25191
= 7 25192
imp 25193 89
all 25194
imp 25195 89
* 1 25192
+ 25197 5
= 283 25198
imp 25199 89
all 25200
imp 25201 89
imp 25202 89
imp 25196 25203
imp 25204 89
imp 25205 89
all 25206
= 7 532
imp 25208 89
all 25209
imp 25210 89
* 1 532
+ 25212 5
= 260 25213
imp 25214 89
all 25215
imp 25216 89
imp 25217 89
imp 25211 25218
imp 25219 89
imp 25220 89
all 25221
imp 25222 89
= 267 470
imp 25224 89
all 25225
imp 25226 89
imp 25227 89
imp 459 25228
imp 25229 89
imp 25230 89
all 25231
imp 25232 89
all 25233
spec 487 117 2866
spec 25234 17 25235
spec 25223 260 25236
= 295 18407
= 267 18409
imp 25239 89
imp 25238 25240
imp 25241 89
imp 25242 89
imp 18142 25243
imp 25244 89
imp 25245 89
all 25246
imp 25247 89
imp 25248 89
all 25249
imp 25250 89
= 7 1280
imp 25252 89
all 25253
imp 25254 89
+ 1285 5
= 132 25256
imp 25257 89
all 25258
imp 25259 89
imp 25260 89
imp 25255 25261
imp 25262 89
imp 25263 89
all 25264
imp 878 89
all 25266
imp 25267 89
= 260 470
imp 25269 89
all 25270
imp 25271 89
imp 25272 89
imp 459 25273
imp 25274 89
imp 25275 89
all 25276
imp 25277 89
all 25278
spec 487 17 2866
spec 25279 5 25280
spec 25268 267 25281
= 293 18509
= 295 18511
imp 25284 89
imp 25283 25285
imp 25286 89
imp 25287 89
imp 18189 25288
imp 25289 89
imp 25290 89
all 25291
imp 25292 89
imp 25293 89
all 25294
imp 25295 89
= 295 22033
= 267 22056
imp 25298 89
imp 25297 25299
imp 25300 89
imp 25301 89
imp 21895 25302
imp 25303 89
imp 25304 89
all 25305
imp 25306 89
spec 25294 5 2866
spec 25305 1 2866
= 293 230
imp 25310 89
all 25311
imp 25312 89
imp 25313 89
imp 228 25314
imp 25315 89
= 894 269
imp 25317 89
all 25318
imp 25319 89
imp 25320 89
imp 266 25321
imp 25322 89
= 894 1631
imp 25324 89
all 25325
imp 25326 89
imp 25327 89
imp 1630 25328
imp 25329 89
imp 25330 1655
imp 25331 89
imp 292 25332
imp 25323 25333
imp 1881 25334
all 25335
all 25336
all 25337
= 956 1889
imp 25339 89
all 25340
imp 25341 89
+ 1894 283
= 293 25343
imp 25344 89
all 25345
imp 25346 89
imp 25347 89
imp 25342 25348
imp 25349 89
= 708 1905
imp 25351 89
all 25352
imp 25353 89
+ 1910 132
= 17 25355
imp 25356 89
all 25357
imp 25358 89
imp 25359 89
imp 25354 25360
imp 25361 89
imp 25362 89
imp 25350 25363
imp 25364 89
imp 25365 89
imp 25338 25366
imp 25367 89
imp 25368 89
imp 253 25369
imp 25370 89
imp 25371 89
imp 25316 25372
imp 25373 89
imp 25374 89
all 25375
imp 25376 89
imp 25377 89
all 25378
imp 25379 89
imp 25380 89
all 25381
imp 25382 89
spec 2317 283 2866
* 51 267
s 25385
= 222 25386
imp 25387 89
all 25388
imp 25389 89
* 1 25386
+ 25391 51
= 295 25392
imp 25393 89
all 25394
imp 25395 89
imp 25396 89
imp 25390 25397
imp 25398 89
* 254 889
s 25400
= 174 25401
imp 25402 89
all 25403
imp 25404 89
* 1 25401
+ 25406 17
= 896 25407
imp 25408 89
all 25409
imp 25410 89
imp 25411 89
imp 25405 25412
imp 25413 89
* 300 889
s 25415
= 16243 25416
imp 25417 89
all 25418
imp 25419 89
* 1 25416
+ 25421 16241
= 896 25422
imp 25423 89
all 25424
imp 25425 89
imp 25426 89
imp 25420 25427
imp 25428 89
imp 25429 16272
imp 25430 89
imp 292 25431
imp 25414 25432
imp 1946 25433
all 25434
all 25435
all 25436
* 1951 267
s 25438
= 708 25439
imp 25440 89
all 25441
imp 25442 89
* 1 25439
+ 25444 132
= 295 25445
imp 25446 89
all 25447
imp 25448 89
imp 25449 89
imp 25443 25450
imp 25451 89
= 255 1968
imp 25453 89
all 25454
imp 25455 89
+ 1973 117
= 17 25457
imp 25458 89
all 25459
imp 25460 89
imp 25461 89
imp 25456 25462
imp 25463 89
imp 25464 89
imp 25452 25465
imp 25466 89
imp 25467 89
imp 25437 25468
imp 25469 89
imp 25470 89
imp 253 25471
imp 25472 89
imp 25473 89
imp 25399 25474
imp 25475 89
imp 25476 89
all 25477
imp 25478 89
imp 25479 89
all 25480
imp 25481 89
spec 25381 132 2866
s 12199
= 222 25484
imp 25485 89
all 25486
imp 25487 89
* 1 25484
+ 25489 51
= 267 25490
imp 25491 89
all 25492
imp 25493 89
imp 25494 89
imp 25488 25495
imp 25496 89
= 283 246
imp 25498 89
all 25499
imp 25500 89
imp 25501 89
imp 244 25502
imp 25503 89
* 254 293
s 25505
= 174 25506
imp 25507 89
all 25508
imp 25509 89
* 1 25506
+ 25511 17
= 889 25512
imp 25513 89
all 25514
imp 25515 89
imp 25516 89
imp 25510 25517
imp 25518 89
= 295 285
imp 25520 89
all 25521
imp 25522 89
imp 25523 89
imp 282 25524
imp 25525 89
* 300 293
s 25527
= 1404 25528
imp 25529 89
all 25530
imp 25531 89
* 1 25528
+ 25533 1402
= 889 25534
imp 25535 89
all 25536
imp 25537 89
imp 25538 89
imp 25532 25539
imp 25540 89
= 295 1425
imp 25542 89
all 25543
imp 25544 89
imp 25545 89
imp 1424 25546
imp 25547 89
imp 25548 89
imp 25541 25549
imp 25550 89
imp 25526 25551
imp 25519 25552
imp 1398 25553
all 25554
all 25555
all 25556
* 996 260
s 25558
= 255 25559
imp 25560 89
all 25561
imp 25562 89
* 1 25559
+ 25564 117
= 267 25565
imp 25566 89
all 25567
imp 25568 89
imp 25569 89
imp 25563 25570
imp 25571 89
= 174 1461
imp 25573 89
all 25574
imp 25575 89
+ 1466 17
= 283 25577
imp 25578 89
all 25579
imp 25580 89
imp 25581 89
imp 25576 25582
imp 25583 89
imp 25584 89
imp 25572 25585
imp 25586 89
imp 25587 89
imp 25557 25588
imp 25589 89
imp 25590 89
imp 25504 25591
imp 25592 89
imp 25593 89
imp 25497 25594
imp 25595 89
imp 25596 89
all 25597
imp 25598 89
spec 25480 117 2866
s 12197
= 222 25601
imp 25602 89
all 25603
imp 25604 89
* 1 25601
+ 25606 51
= 260 25607
imp 25608 89
all 25609
imp 25610 89
imp 25611 89
imp 25605 25612
imp 25613 89
= 238 224
imp 25615 89
all 25616
imp 25617 89
+ 229 0
= 132 25619
imp 25620 89
all 25621
imp 25622 89
imp 25623 89
imp 25618 25624
imp 25625 89
* 254 295
s 25627
= 174 25628
imp 25629 89
all 25630
imp 25631 89
* 1 25628
+ 25633 17
= 293 25634
imp 25635 89
all 25636
imp 25637 89
imp 25638 89
imp 25632 25639
imp 25640 89
= 7 262
imp 25642 89
all 25643
imp 25644 89
+ 268 5
= 267 25646
imp 25647 89
all 25648
imp 25649 89
imp 25650 89
imp 25645 25651
imp 25652 89
* 300 295
s 25654
= 1240 25655
imp 25656 89
all 25657
imp 25658 89
* 1 25655
+ 25660 1238
= 293 25661
imp 25662 89
all 25663
imp 25664 89
imp 25665 89
imp 25659 25666
imp 25667 89
= 1256 302
imp 25669 89
all 25670
imp 25671 89
+ 307 1254
= 267 25673
imp 25674 89
all 25675
imp 25676 89
imp 25677 89
imp 25672 25678
imp 25679 89
imp 25680 89
imp 25668 25681
imp 25682 89
imp 25653 25683
imp 25641 25684
imp 1233 25685
all 25686
all 25687
all 25688
* 1278 283
s 25690
= 174 25691
imp 25692 89
all 25693
imp 25694 89
* 1 25691
+ 25696 17
= 260 25697
imp 25698 89
all 25699
imp 25700 89
imp 25701 89
imp 25695 25702
imp 25703 89
imp 25704 25264
imp 25705 89
imp 25706 89
imp 25689 25707
imp 25708 89
imp 25709 89
imp 25626 25710
imp 25711 89
imp 25712 89
imp 25614 25713
imp 25714 89
spec 25597 17 2866
mp 25614 2866 2866
mp 25626 2866 2866
= 708 2265
imp 25719 89
all 25720
imp 25721 89
* 707 293
s 25723
= 255 25724
imp 25725 89
all 25726
imp 25727 89
* 1 25724
+ 25729 117
= 889 25730
imp 25731 89
all 25732
imp 25733 89
imp 25734 89
imp 25728 25735
imp 25736 89
* 707 267
s 25738
= 7 25739
imp 25740 89
all 25741
imp 25742 89
* 1 25739
+ 25744 5
= 295 25745
imp 25746 89
all 25747
imp 25748 89
imp 25749 89
imp 25743 25750
imp 25751 89
* 117 1399
+ 25753 1401
s 25754
+ 25755 1
s 707
* 25757 293
s 25758
= 25756 25759
imp 25760 89
all 25761
imp 25762 89
* 1 25759
+ 25764 25754
= 889 25765
imp 25766 89
all 25767
imp 25768 89
imp 25769 89
imp 25763 25770
imp 25771 89
+ 117 1417
s 25773
+ 25774 1
* 25757 267
s 25776
= 25775 25777
imp 25778 89
all 25779
imp 25780 89
* 1 25777
+ 25782 25773
= 295 25783
imp 25784 89
all 25785
imp 25786 89
imp 25787 89
imp 25781 25788
imp 25789 89
imp 25790 89
imp 25772 25791
imp 25792 89
imp 25752 25793
imp 25737 25794
imp 25722 25795
= 956 2677
imp 25797 89
all 25798
imp 25799 89
* 709 889
s 25801
= 174 25802
imp 25803 89
all 25804
imp 25805 89
* 1 25802
+ 25807 17
= 896 25808
imp 25809 89
all 25810
imp 25811 89
imp 25812 89
imp 25806 25813
imp 25814 89
* 709 295
s 25816
= 7 25817
imp 25818 89
all 25819
imp 25820 89
* 1 25817
+ 25822 5
= 293 25823
imp 25824 89
all 25825
imp 25826 89
imp 25827 89
imp 25821 25828
imp 25829 89
s 709
* 25831 889
s 25832
= 16243 25833
imp 25834 89
all 25835
imp 25836 89
* 1 25833
+ 25838 16241
= 896 25839
imp 25840 89
all 25841
imp 25842 89
imp 25843 89
imp 25837 25844
imp 25845 89
* 25831 295
s 25847
= 16259 25848
imp 25849 89
all 25850
imp 25851 89
* 1 25848
+ 25853 16257
= 293 25854
imp 25855 89
all 25856
imp 25857 89
imp 25858 89
imp 25852 25859
imp 25860 89
imp 25861 89
imp 25846 25862
imp 25863 89
imp 25830 25864
imp 25815 25865
imp 25800 25866
all 25867
* 254 896
s 25869
= 174 25870
imp 25871 89
all 25872
imp 25873 89
* 1 25870
+ 25875 17
= 894 25876
imp 25877 89
all 25878
imp 25879 89
imp 25880 89
imp 25874 25881
imp 25882 89
= 7 25506
imp 25884 89
all 25885
imp 25886 89
+ 25511 5
= 889 25888
imp 25889 89
all 25890
imp 25891 89
imp 25892 89
imp 25887 25893
imp 25894 89
* 300 896
s 25896
= 1626 25897
imp 25898 89
all 25899
imp 25900 89
* 1 25897
+ 25902 1624
= 894 25903
imp 25904 89
all 25905
imp 25906 89
imp 25907 89
imp 25901 25908
imp 25909 89
= 1642 25528
imp 25911 89
all 25912
imp 25913 89
+ 25533 1640
= 889 25915
imp 25916 89
all 25917
imp 25918 89
imp 25919 89
imp 25914 25920
imp 25921 89
imp 25922 89
imp 25910 25923
imp 25924 89
imp 25895 25925
imp 25883 25926
imp 21590 25927
all 25928
all 25929
spec 25930 17 2866
spec 25868 5 25931
spec 25796 1 25932
= 5379 1887
imp 25934 89
all 25935
imp 25936 89
= 708 1236
imp 25938 89
all 25939
imp 25940 89
= 5383 5
imp 25942 89
all 25943
imp 25944 89
= 708 5
imp 25946 89
all 25947
imp 25948 89
imp 25945 25949
imp 25941 25950
= 956 17
imp 25952 89
all 25953
imp 25954 89
= 956 5
imp 25956 89
all 25957
imp 25958 89
imp 113 25959
imp 25955 25960
all 25961
spec 130 173 2866
spec 25962 896 25963
spec 25951 1951 25964
mp 1233 25965 2866
spec 107 896 2866
mp 25937 25966 25967
mp 17569 25933 25968
mp 25641 25969 2866
mp 25653 25970 2866
intro 25971
intro 25972
intro 25973
gen 25974
gen 25975
gen 25976
mp 25689 2866 25977
mp 25704 2866 2866
mp 25263 25979 2866
intro 25980
mp 25706 25978 25981
intro 25982
mp 25709 25718 25983
intro 25984
mp 25712 25717 25985
intro 25986
mp 25715 25716 25987
intro 25988
mp 25599 25600 25989
intro 25990
mp 25482 25483 25991
intro 25992
mp 25383 25384 25993
intro 25994
mp 2319 2866 25995
* 17574 283
s 25997
= 1088 25998
imp 25999 89
all 26000
imp 26001 89
* 1 25998
+ 26003 1086
= 260 26004
imp 26005 89
all 26006
imp 26007 89
imp 26008 89
imp 26002 26009
imp 26010 89
= 1443 25998
imp 26012 89
all 26013
imp 26014 89
+ 26003 295
= 260 26016
imp 26017 89
all 26018
imp 26019 89
imp 26020 89
imp 26015 26021
imp 26022 89
* 18430 260
s 26024
= 1903 26025
imp 26026 89
all 26027
imp 26028 89
* 1 26025
+ 26030 293
= 267 26031
imp 26032 89
all 26033
imp 26034 89
imp 26035 89
imp 26029 26036
imp 26037 89
= 7 26025
imp 26039 89
all 26040
imp 26041 89
+ 26030 5
= 267 26043
imp 26044 89
all 26045
imp 26046 89
imp 26047 89
imp 26042 26048
imp 26049 89
imp 26050 21849
imp 26038 26051
* 18534 267
s 26053
= 174 26054
imp 26055 89
all 26056
imp 26057 89
* 1 26054
+ 26059 17
= 295 26060
imp 26061 89
all 26062
imp 26063 89
imp 26064 89
imp 26058 26065
imp 26066 89
= 7 26054
imp 26068 89
all 26069
imp 26070 89
+ 26059 5
= 295 26072
imp 26073 89
all 26074
imp 26075 89
imp 26076 89
imp 26071 26077
imp 26078 89
imp 26079 109
imp 26067 26080
all 26081
= 7 25628
imp 26083 89
all 26084
imp 26085 89
+ 25633 5
= 293 26087
imp 26088 89
all 26089
imp 26090 89
imp 26091 89
imp 26086 26092
imp 26093 89
imp 26094 109
imp 25641 26095
all 26096
all 26097
= 889 610
imp 26099 89
all 26100
imp 26101 89
imp 26102 89
imp 609 26103
imp 26104 89
= 889 285
imp 26106 89
all 26107
imp 26108 89
imp 26109 89
imp 282 26110
imp 26111 89
imp 26112 109
imp 26105 26113
all 26114
all 26115
all 26116
spec 764 283 2866
spec 26117 132 26118
spec 26098 1442 26119
spec 26082 267 26120
spec 26052 21349 26121
mp 26023 26122 2866
= 1104 17576
imp 26124 89
all 26125
imp 26126 89
+ 17581 1102
= 132 26128
imp 26129 89
all 26130
imp 26131 89
imp 26132 89
imp 26127 26133
imp 26134 89
imp 26135 89
imp 26011 26136
= 1903 1278
imp 26138 89
all 26139
imp 26140 89
= 1886 996
imp 26142 89
all 26143
imp 26144 89
* 996 132
s 26146
= 7 26147
imp 26148 89
all 26149
imp 26150 89
* 1 26147
+ 26152 5
= 283 26153
imp 26154 89
all 26155
imp 26156 89
imp 26157 89
imp 26151 26158
imp 26159 89
+ 19956 897
s 26161
+ 26162 1
= 26163 26025
imp 26164 89
all 26165
imp 26166 89
+ 26030 26161
= 267 26168
imp 26169 89
all 26170
imp 26171 89
imp 26172 89
imp 26167 26173
imp 26174 89
+ 117 913
s 26176
+ 26177 1
* 18430 132
s 26179
= 26178 26180
imp 26181 89
all 26182
imp 26183 89
* 1 26180
+ 26185 26176
= 283 26186
imp 26187 89
all 26188
imp 26189 89
imp 26190 89
imp 26184 26191
imp 26192 89
imp 26193 89
imp 26175 26194
imp 26195 89
imp 26160 26196
imp 25572 26197
imp 26145 26198
= 3383 1951
imp 26200 89
all 26201
imp 26202 89
= 174 25439
imp 26204 89
all 26205
imp 26206 89
+ 25444 17
= 295 26208
imp 26209 89
all 26210
imp 26211 89
imp 26212 89
imp 26207 26213
imp 26214 89
* 1951 283
s 26216
= 7 26217
imp 26218 89
all 26219
imp 26220 89
* 1 26217
+ 26222 5
= 260 26223
imp 26224 89
all 26225
imp 26226 89
imp 26227 89
imp 26221 26228
imp 26229 89
= 20986 26054
imp 26231 89
all 26232
imp 26233 89
+ 26059 20984
= 295 26235
imp 26236 89
all 26237
imp 26238 89
imp 26239 89
imp 26234 26240
imp 26241 89
* 18534 283
s 26243
= 21001 26244
imp 26245 89
all 26246
imp 26247 89
* 1 26244
+ 26249 20999
= 260 26250
imp 26251 89
all 26252
imp 26253 89
imp 26254 89
imp 26248 26255
imp 26256 89
imp 26257 89
imp 26242 26258
imp 26259 89
imp 26230 26260
imp 26215 26261
imp 26203 26262
all 26263
imp 17569 25685
all 26265
all 26266
spec 26267 295 2866
spec 26264 5 26268
spec 26199 1 26269
spec 97 1442 2866
mp 26141 26270 26271
mp 25704 26272 2866
mp 25263 26273 2866
mp 26011 2866 2866
intro 26275
intro 26276
mp 26137 26274 26277
intro 26278
dne 26279
mp 26011 26123 26280
mp 25177 2866 26281
= 1459 17576
imp 26283 89
all 26284
imp 26285 89
+ 17581 267
= 132 26287
imp 26288 89
all 26289
imp 26290 89
imp 26291 89
imp 26286 26292
imp 26293 89
= 1443 26180
imp 26295 89
all 26296
imp 26297 89
+ 26185 295
= 283 26299
imp 26300 89
all 26301
imp 26302 89
imp 26303 89
imp 26298 26304
imp 26305 89
= 7 26180
imp 26307 89
all 26308
imp 26309 89
+ 26185 5
= 283 26311
imp 26312 89
all 26313
imp 26314 89
imp 26315 89
imp 26310 26316
imp 26317 89
imp 26318 22049
imp 26306 26319
= 174 26244
imp 26321 89
all 26322
imp 26323 89
+ 26249 17
= 260 26325
imp 26326 89
all 26327
imp 26328 89
imp 26329 89
imp 26324 26330
imp 26331 89
= 7 26244
imp 26333 89
all 26334
imp 26335 89
+ 26249 5
= 260 26337
imp 26338 89
all 26339
imp 26340 89
imp 26341 89
imp 26336 26342
imp 26343 89
imp 26344 109
imp 26332 26345
all 26346
imp 25653 109
imp 276 26348
all 26349
all 26350
= 295 610
imp 26352 89
all 26353
imp 26354 89
imp 26355 89
imp 609 26356
imp 26357 89
imp 25526 109
imp 26358 26359
all 26360
all 26361
all 26362
spec 764 117 2866
spec 26363 17 26364
spec 26351 1442 26365
spec 26347 260 26366
spec 26320 21351 26367
mp 26294 26368 2866
mp 26135 2866 2866
intro 26370
intro 26371
mp 26137 26274 26372
intro 26373
dne 26374
mp 26135 26369 26375
mp 25178 26282 26376
intro 26377
mp 25181 25996 26378
intro 26379
mp 25184 25309 26380
intro 26381
mp 25307 25308 26382
intro 26383
mp 25296 2866 26384
intro 26385
gen 26386
mp 25265 25282 26387
intro 26388
dne 26389
mp 25251 2866 26390
intro 26391
gen 26392
mp 25207 25237 26393
intro 26394
dne 26395
intro 26396
mp 1205 2866 2866
intro 26398
intro 26399
mp 1207 2866 26400
intro 26401
dne 26402
mp 1205 26397 26403
intro 26404
mp 1193 2866 2866
intro 26406
intro 26407
mp 1207 2866 26408
intro 26409
dne 26410
mp 1193 26405 26411
intro 26412
mp 1208 2866 2866
intro 26414
intro 26415
mp 1210 2866 26416
intro 26417
dne 26418
mp 1208 26413 26419
intro 26420
mp 1004 2866 2866
intro 26422
intro 26423
mp 1210 2866 26424
intro 26425
dne 26426
mp 1004 26421 26427
intro 26428
mp 1211 2866 2866
intro 26430
intro 26431
mp 1213 2866 26432
intro 26433
dne 26434
mp 1211 26429 26435
intro 26436
mp 253 2866 2866
intro 26438
intro 26439
mp 1213 2866 26440
intro 26441
dne 26442
mp 253 26437 26443
intro 26444
mp 1214 2866 2866
intro 26446
intro 26447
mp 1216 2866 26448
intro 26449
dne 26450
mp 1214 26445 26451
intro 26452
mp 237 2866 2866
intro 26454
intro 26455
mp 1216 2866 26456
intro 26457
dne 26458
mp 237 26453 26459
intro 26460
mp 1217 26461 2866
mp 25190 2866 26462
intro 26463
gen 26464
mp 1219 2866 26465
intro 26466
dne 26467
mp 25176 2866 26468
intro 26469
gen 26470
mp 1222 2866 26471
intro 26472
dne 26473
mp 25163 2866 26474
intro 26475
gen 26476
mp 1225 2866 26477
intro 26478
dne 26479
mp 25162 2866 26480
intro 26481
gen 26482
mp 1228 2866 26483
intro 26484
dne 26485
intro 26486
gen 26487
gen 26488
gen 26489
gen 26490
gen 26491
mp 1357 25149 26492
intro 26493
= 5 0
imp 26495 89
imp 21109 26496
imp 26497 89
imp 17836 89
= 117 0
imp 26500 89
imp 17876 26501
imp 26502 89
= 283 51
= 132 0
imp 26505 89
imp 26504 26506
imp 26507 89
s 17152
= 1459 26509
imp 26510 89
all 26511
imp 26512 89
* 1 26509
+ 26514 267
= 283 26515
imp 26516 89
all 26517
imp 26518 89
imp 26519 89
imp 26513 26520
imp 26521 89
= 7 26509
imp 26523 89
all 26524
imp 26525 89
+ 26514 5
= 283 26527
imp 26528 89
all 26529
imp 26530 89
imp 26531 89
imp 26526 26532
imp 26533 89
= 260 1
imp 26534 26535
imp 26522 26536
= 174 25601
imp 26538 89
all 26539
imp 26540 89
+ 25606 17
= 260 26542
imp 26543 89
all 26544
imp 26545 89
imp 26546 89
imp 26541 26547
imp 26548 89
= 7 25601
imp 26550 89
all 26551
imp 26552 89
+ 25606 5
= 260 26554
imp 26555 89
all 26556
imp 26557 89
imp 26558 89
imp 26553 26559
imp 26560 89
imp 26561 109
imp 26549 26562
all 26563
spec 26351 0 26365
spec 26564 283 26565
spec 26537 51 26566
mp 1137 26567 2866
mp 237 26568 2866
mp 26504 2866 26569
s 17474
= 939 26571
imp 26572 89
all 26573
imp 26574 89
* 1 26571
+ 26576 260
= 117 26577
imp 26578 89
all 26579
imp 26580 89
imp 26581 89
imp 26575 26582
imp 26583 89
= 7 26571
imp 26585 89
all 26586
imp 26587 89
+ 26576 5
= 117 26589
imp 26590 89
all 26591
imp 26592 89
imp 26593 89
imp 26588 26594
imp 26595 89
= 283 1
imp 26596 26597
imp 26584 26598
= 174 224
imp 26600 89
all 26601
imp 26602 89
+ 229 17
= 132 26604
imp 26605 89
all 26606
imp 26607 89
imp 26608 89
imp 26603 26609
imp 26610 89
= 7 224
imp 26612 89
all 26613
imp 26614 89
+ 229 5
= 132 26616
imp 26617 89
all 26618
imp 26619 89
imp 26620 89
imp 26615 26621
imp 26622 89
imp 26623 109
imp 26611 26624
all 26625
= 260 610
imp 26627 89
all 26628
imp 26629 89
imp 26630 89
imp 609 26631
imp 26632 89
= 260 285
imp 26634 89
all 26635
imp 26636 89
imp 26637 89
imp 282 26638
imp 26639 89
imp 26640 109
imp 26633 26641
all 26642
all 26643
all 26644
spec 764 5 2866
spec 26645 1 26646
spec 762 0 26647
spec 26626 132 26648
spec 26599 0 26649
mp 1149 26650 2866
mp 253 26651 2866
mp 26505 26570 26652
intro 26653
intro 26654
mp 1149 2866 2866
intro 26656
intro 26657
mp 1151 2866 26658
intro 26659
dne 26660
mp 1149 26655 26661
intro 26662
mp 1137 2866 2866
intro 26664
intro 26665
mp 1151 2866 26666
intro 26667
dne 26668
mp 1137 26663 26669
intro 26670
mp 1152 2866 2866
intro 26672
intro 26673
mp 1154 2866 26674
intro 26675
dne 26676
mp 1152 26671 26677
intro 26678
mp 1125 2866 2866
intro 26680
intro 26681
mp 1154 2866 26682
intro 26683
dne 26684
mp 1125 26679 26685
intro 26686
mp 1155 2866 2866
intro 26688
intro 26689
mp 1157 2866 26690
intro 26691
dne 26692
mp 1155 26687 26693
intro 26694
mp 1157 2866 26440
intro 26696
dne 26697
mp 253 26695 26698
intro 26699
mp 1158 2866 2866
intro 26701
intro 26702
mp 1160 2866 26703
intro 26704
dne 26705
mp 1158 26700 26706
intro 26707
mp 1160 2866 26456
intro 26709
dne 26710
mp 237 26708 26711
intro 26712
mp 1161 26713 2866
mp 26508 2866 26714
intro 26715
gen 26716
mp 1163 2866 26717
intro 26718
dne 26719
mp 26503 2866 26720
intro 26721
gen 26722
mp 1166 2866 26723
intro 26724
dne 26725
mp 26499 2866 26726
intro 26727
gen 26728
mp 1169 2866 26729
intro 26730
dne 26731
mp 26498 2866 26732
intro 26733
gen 26734
mp 1172 2866 26735
intro 26736
dne 26737
intro 26738
gen 26739
gen 26740
gen 26741
gen 26742
mp 1181 26494 26743
intro 26744
imp 1229 89
all 26746
imp 26747 89
imp 26748 89
all 26749
imp 26750 89
imp 1080 26751
all 26752
imp 1173 89
all 26754
imp 26755 89
imp 26756 89
all 26757
imp 26758 89
ind 1080
+ 20144 3103
s 26761
+ 26762 1
= 26763 302
imp 26764 89
all 26765
imp 26766 89
+ 307 26761
= 267 26768
imp 26769 89
all 26770
imp 26771 89
imp 26772 89
imp 26767 26773
imp 26774 89
+ 17 21348
s 26776
+ 26777 1
= 26778 321
imp 26779 89
all 26780
imp 26781 89
+ 326 26776
= 283 26783
imp 26784 89
all 26785
imp 26786 89
imp 26787 89
imp 26782 26788
imp 26789 89
imp 26790 89
imp 26775 26791
imp 26792 89
imp 292 26793
imp 276 26794
imp 259 26795
all 26796
all 26797
all 26798
imp 237 1150
imp 26800 89
imp 26801 89
imp 26799 26802
imp 26803 89
imp 26804 89
imp 253 26805
imp 26806 89
imp 26807 89
imp 237 26808
imp 26809 89
imp 26810 89
all 26811
imp 26812 89
imp 26813 89
all 26814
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
spec 26757 51 2866
spec 26823 0 2866
+ 20144 296
s 26828
+ 26829 1
= 26830 302
imp 26831 89
all 26832
imp 26833 89
+ 307 26828
= 267 26835
imp 26836 89
all 26837
imp 26838 89
imp 26839 89
imp 26834 26840
imp 26841 89
imp 26842 26791
imp 26843 89
imp 292 26844
imp 276 26845
imp 259 26846
all 26847
all 26848
all 26849
imp 26850 347
imp 26851 89
imp 26852 89
imp 253 26853
imp 26854 89
imp 26855 89
imp 237 26856
imp 26857 89
imp 26858 89
all 26859
imp 26860 89
imp 26861 89
all 26862
imp 26863 89
imp 26864 89
all 26865
imp 26866 89
imp 26867 89
all 26868
imp 26869 89
spec 368 5 2866
spec 26870 1 26871
mp 367 26827 26872
intro 26873
mp 26825 26826 26874
intro 26875
mp 26759 26760 26876
= 939 22823
imp 26878 89
all 26879
imp 26880 89
+ 22828 260
= 132 26882
imp 26883 89
all 26884
imp 26885 89
imp 26886 89
imp 26881 26887
imp 26888 89
imp 26889 22852
imp 26890 89
imp 26891 89
imp 22820 26892
imp 26893 89
imp 26894 89
imp 253 26895
imp 26896 89
imp 26897 89
imp 237 26898
imp 26899 89
imp 26900 89
all 26901
imp 26902 89
imp 26903 89
all 26904
imp 26905 89
imp 26906 89
all 26907
imp 26908 89
imp 26909 89
all 26910
imp 26911 89
imp 26912 89
all 26913
imp 26914 89
imp 26915 89
all 26916
imp 26917 89
imp 20975 89
all 26919
imp 26920 89
imp 26921 89
all 26922
imp 26923 89
* 267 889
+ 26925 16560
s 26926
+ 26927 1
= 26928 22823
imp 26929 89
all 26930
imp 26931 89
+ 22828 26926
= 132 26933
imp 26934 89
all 26935
imp 26936 89
imp 26937 89
imp 26932 26938
imp 26939 89
imp 26940 22852
imp 26941 89
imp 26942 89
imp 22820 26943
imp 26944 89
imp 26945 89
imp 253 26946
imp 26947 89
imp 26948 89
imp 237 26949
imp 26950 89
imp 26951 89
all 26952
imp 26953 89
imp 26954 89
all 26955
imp 26956 89
imp 26957 89
all 26958
imp 26959 89
imp 26960 89
all 26961
imp 26962 89
imp 26963 89
all 26964
imp 26965 89
+ 11193 391
spec 26922 26967 2866
+ 5 12273
spec 26964 26969 2866
= 255 896
imp 26971 89
all 26972
imp 26973 89
imp 26974 21018
all 26975
all 26976
all 26977
* 1442 117
s 26979
= 1459 26980
imp 26981 89
all 26982
imp 26983 89
* 1 26980
+ 26985 267
= 132 26986
imp 26987 89
all 26988
imp 26989 89
imp 26990 89
imp 26984 26991
imp 26992 89
* 1442 5
s 26994
= 956 26995
imp 26996 89
all 26997
imp 26998 89
* 1 26995
+ 27000 283
= 17 27001
imp 27002 89
all 27003
imp 27004 89
imp 27005 89
imp 26999 27006
imp 27007 89
imp 27008 89
imp 26993 27009
imp 27010 89
imp 27011 89
imp 26978 27012
imp 27013 89
imp 27014 89
imp 253 27015
imp 27016 89
imp 27017 89
imp 237 27018
imp 27019 89
imp 27020 89
all 27021
imp 27022 89
imp 27023 89
all 27024
imp 27025 89
imp 27026 89
all 27027
imp 27028 89
imp 27029 89
all 27030
imp 27031 89
+ 26925 13357
s 27033
+ 27034 1
= 27035 22823
imp 27036 89
all 27037
imp 27038 89
+ 22828 27033
= 132 27040
imp 27041 89
all 27042
imp 27043 89
imp 27044 89
imp 27039 27045
imp 27046 89
+ 267 13391
s 27048
+ 27049 1
= 27050 22838
imp 27051 89
all 27052
imp 27053 89
+ 22843 27048
= 17 27055
imp 27056 89
all 27057
imp 27058 89
imp 27059 89
imp 27054 27060
imp 27061 89
imp 27062 89
imp 27047 27063
imp 27064 89
imp 27065 89
imp 22820 27066
imp 27067 89
imp 27068 89
imp 253 27069
imp 27070 89
imp 27071 89
imp 237 27072
imp 27073 89
imp 27074 89
all 27075
imp 27076 89
imp 27077 89
all 27078
imp 27079 89
imp 27080 89
all 27081
imp 27082 89
imp 27083 89
all 27084
imp 27085 89
imp 27032 27086
+ 13514 12461
s 27088
+ 27089 1
= 27090 17576
imp 27091 89
all 27092
imp 27093 89
+ 17581 27088
= 132 27095
imp 27096 89
all 27097
imp 27098 89
imp 27099 89
imp 27094 27100
imp 27101 89
+ 260 15684
s 27103
+ 27104 1
= 27105 17591
imp 27106 89
all 27107
imp 27108 89
+ 17596 27103
= 17 27110
imp 27111 89
all 27112
imp 27113 89
imp 27114 89
imp 27109 27115
imp 27116 89
imp 27117 89
imp 27102 27118
imp 27119 89
imp 27120 89
imp 20907 27121
imp 27122 89
imp 27123 89
imp 253 27124
imp 27125 89
imp 27126 89
imp 237 27127
imp 27128 89
imp 27129 89
all 27130
imp 27131 89
imp 27132 89
all 27133
imp 27134 89
imp 27135 89
all 27136
imp 27137 89
imp 27138 89
all 27139
imp 27140 89
imp 1332 27141
all 27142
imp 893 1437
all 27144
all 27145
all 27146
imp 27147 975
imp 27148 89
imp 27149 89
imp 253 27150
imp 27151 89
imp 27152 89
imp 237 27153
imp 27154 89
imp 27155 89
all 27156
imp 27157 89
imp 27158 89
all 27159
imp 27160 89
imp 27161 89
all 27162
imp 27163 89
imp 27164 89
all 27165
imp 27166 89
+ 15690 15083
s 27168
+ 27169 1
= 27170 1012
imp 27171 89
all 27172
imp 27173 89
+ 1017 27168
= 132 27175
imp 27176 89
all 27177
imp 27178 89
imp 27179 89
imp 27174 27180
imp 27181 89
+ 260 11159
s 27183
+ 27184 1
= 27185 1031
imp 27186 89
all 27187
imp 27188 89
+ 1036 27183
= 17 27190
imp 27191 89
all 27192
imp 27193 89
imp 27194 89
imp 27189 27195
imp 27196 89
imp 27197 89
imp 27182 27198
imp 27199 89
imp 27200 89
imp 22947 27201
imp 27202 89
imp 27203 89
imp 253 27204
imp 27205 89
imp 27206 89
imp 237 27207
imp 27208 89
imp 27209 89
all 27210
imp 27211 89
imp 27212 89
all 27213
imp 27214 89
imp 27215 89
all 27216
imp 27217 89
imp 27218 89
all 27219
imp 27220 89
imp 27167 27221
all 27222
all 27223
imp 893 23021
all 27225
all 27226
all 27227
imp 27228 975
imp 27229 89
imp 27230 89
imp 253 27231
imp 27232 89
imp 27233 89
imp 237 27234
imp 27235 89
imp 27236 89
all 27237
imp 27238 89
imp 27239 89
all 27240
imp 27241 89
imp 27242 89
all 27243
imp 27244 89
imp 27245 89
all 27246
imp 27247 89
+ 11165 1006
s 27249
+ 27250 1
= 27251 1012
imp 27252 89
all 27253
imp 27254 89
+ 1017 27249
= 132 27256
imp 27257 89
all 27258
imp 27259 89
imp 27260 89
imp 27255 27261
imp 27262 89
* 283 1236
+ 260 27264
s 27265
+ 27266 1
= 27267 1031
imp 27268 89
all 27269
imp 27270 89
+ 1036 27265
= 17 27272
imp 27273 89
all 27274
imp 27275 89
imp 27276 89
imp 27271 27277
imp 27278 89
imp 27279 89
imp 27263 27280
imp 27281 89
imp 27282 89
imp 23025 27283
imp 27284 89
imp 27285 89
imp 253 27286
imp 27287 89
imp 27288 89
imp 237 27289
imp 27290 89
imp 27291 89
all 27292
imp 27293 89
imp 27294 89
all 27295
imp 27296 89
imp 27297 89
all 27298
imp 27299 89
imp 27300 89
all 27301
imp 27302 89
imp 27248 27303
all 27304
all 27305
all 27306
spec 1073 132 2866
spec 27307 117 27308
spec 27224 17 27309
spec 27143 5 27310
spec 27087 1 27311
mp 995 27312 2866
mp 1068 26970 27313
intro 27314
mp 26966 26968 27315
intro 27316
mp 26924 2866 27317
intro 27318
gen 27319
mp 1076 2866 27320
intro 27321
dne 27322
mp 26918 2866 27323
intro 27324
gen 27325
mp 1079 2866 27326
intro 27327
dne 27328
intro 27329
gen 27330
mp 26753 26877 27331
gen 27332
gen 27333
mp 1083 26745 27334
intro 27335
+ 267 13757
s 27337
+ 27338 1
= 27339 22838
imp 27340 89
all 27341
imp 27342 89
+ 22843 27337
= 17 27344
imp 27345 89
all 27346
imp 27347 89
imp 27348 89
imp 27343 27349
imp 27350 89
imp 27351 89
imp 26940 27352
imp 27353 89
imp 27354 89
imp 22820 27355
imp 27356 89
imp 27357 89
imp 253 27358
imp 27359 89
imp 27360 89
imp 237 27361
imp 27362 89
imp 27363 89
all 27364
imp 27365 89
imp 27366 89
all 27367
imp 27368 89
imp 27369 89
all 27370
imp 27371 89
imp 27372 89
all 27373
imp 27374 89
* 295 896
+ 27376 16663
s 27377
+ 27378 1
= 27379 17576
imp 27380 89
all 27381
imp 27382 89
+ 17581 27377
= 132 27384
imp 27385 89
all 27386
imp 27387 89
imp 27388 89
imp 27383 27389
imp 27390 89
+ 295 13776
s 27392
+ 27393 1
= 27394 17591
imp 27395 89
all 27396
imp 27397 89
+ 17596 27392
= 17 27399
imp 27400 89
all 27401
imp 27402 89
imp 27403 89
imp 27398 27404
imp 27405 89
imp 27406 89
imp 27391 27407
imp 27408 89
imp 27409 89
imp 20907 27410
imp 27411 89
imp 27412 89
imp 253 27413
imp 27414 89
imp 27415 89
imp 237 27416
imp 27417 89
imp 27418 89
all 27419
imp 27420 89
imp 27421 89
all 27422
imp 27423 89
imp 27424 89
all 27425
imp 27426 89
imp 27427 89
all 27428
imp 27429 89
+ 19840 19457
s 27431
+ 27432 1
= 27433 18432
imp 27434 89
all 27435
imp 27436 89
+ 18437 27431
= 132 27438
imp 27439 89
all 27440
imp 27441 89
imp 27442 89
imp 27437 27443
imp 27444 89
* 295 894
+ 293 27446
s 27447
+ 27448 1
= 27449 18447
imp 27450 89
all 27451
imp 27452 89
+ 18452 27447
= 17 27454
imp 27455 89
all 27456
imp 27457 89
imp 27458 89
imp 27453 27459
imp 27460 89
imp 27461 89
imp 27445 27462
imp 27463 89
imp 27464 89
imp 21265 27465
imp 27466 89
imp 27467 89
imp 253 27468
imp 27469 89
imp 27470 89
imp 237 27471
imp 27472 89
imp 27473 89
all 27474
imp 27475 89
imp 27476 89
all 27477
imp 27478 89
imp 27479 89
all 27480
imp 27481 89
imp 27482 89
all 27483
imp 27484 89
+ 19842 19466
s 27486
+ 27487 1
= 27488 18536
imp 27489 89
all 27490
imp 27491 89
+ 18541 27486
= 132 27493
imp 27494 89
all 27495
imp 27496 89
imp 27497 89
imp 27492 27498
imp 27499 89
+ 889 20511
s 27501
+ 27502 1
= 27503 18551
imp 27504 89
all 27505
imp 27506 89
+ 18556 27501
= 17 27508
imp 27509 89
all 27510
imp 27511 89
imp 27512 89
imp 27507 27513
imp 27514 89
imp 27515 89
imp 27500 27516
imp 27517 89
imp 27518 89
imp 21327 27519
imp 27520 89
imp 27521 89
imp 253 27522
imp 27523 89
imp 27524 89
imp 237 27525
imp 27526 89
imp 27527 89
all 27528
imp 27529 89
imp 27530 89
all 27531
imp 27532 89
imp 27533 89
all 27534
imp 27535 89
imp 27536 89
all 27537
imp 27538 89
= 27379 17591
imp 27540 89
all 27541
imp 27542 89
+ 17596 27377
= 17 27544
imp 27545 89
all 27546
imp 27547 89
imp 27548 89
imp 27543 27549
imp 27550 89
= 174 1951
imp 27552 89
all 27553
imp 27554 89
imp 27555 832
all 27556
all 27557
imp 27558 89
imp 27551 27559
imp 27560 89
imp 27561 89
all 27562
imp 27563 89
imp 27564 89
all 27565
= 255 18447
imp 27567 89
all 27568
imp 27569 89
+ 18452 117
= 17 27571
imp 27572 89
all 27573
imp 27574 89
imp 27575 89
imp 27570 27576
imp 27577 89
= 174 1887
imp 27579 89
all 27580
imp 27581 89
imp 863 477
imp 27582 27583
all 27584
all 27585
imp 27586 89
imp 27578 27587
imp 27588 89
imp 27589 89
all 27590
imp 27591 89
imp 27592 89
all 27593
imp 27594 89
* 283 295
+ 27596 12542
* 173 293
s 27598
= 7 27599
imp 27600 89
all 27601
imp 27602 89
* 1 27599
+ 27604 5
= 889 27605
imp 27606 89
all 27607
imp 27608 89
imp 27609 89
imp 27603 27610
imp 27611 89
imp 27612 477
imp 816 27613
all 27614
all 27615
imp 27616 89
imp 812 27617
imp 27618 89
imp 27619 89
all 27620
imp 27621 89
imp 27622 89
all 27623
imp 27624 89
all 27625
= 896 824
imp 27627 89
all 27628
imp 27629 89
imp 27630 89
imp 822 27631
imp 27632 89
imp 27633 477
imp 816 27634
all 27635
all 27636
imp 27637 89
imp 812 27638
imp 27639 89
imp 27640 89
all 27641
imp 27642 89
imp 27643 89
all 27644
imp 27645 89
all 27646
all 27647
spec 847 117 2866
spec 27648 17 27649
spec 27626 938 27650
spec 27595 27597 27651
+ 19861 19476
s 27653
+ 27654 1
= 27655 21597
imp 27656 89
all 27657
imp 27658 89
+ 21602 27653
= 132 27660
imp 27661 89
all 27662
imp 27663 89
imp 27664 89
imp 27659 27665
imp 27666 89
+ 896 20528
s 27668
+ 27669 1
= 27670 21612
imp 27671 89
all 27672
imp 27673 89
+ 21617 27668
= 17 27675
imp 27676 89
all 27677
imp 27678 89
imp 27679 89
imp 27674 27680
imp 27681 89
imp 27682 89
imp 27667 27683
imp 27684 89
imp 27685 89
imp 21594 27686
imp 27687 89
imp 27688 89
imp 253 27689
imp 27690 89
imp 27691 89
imp 237 27692
imp 27693 89
imp 27694 89
all 27695
imp 27696 89
imp 27697 89
all 27698
imp 27699 89
imp 27700 89
all 27701
imp 27702 89
imp 27703 89
all 27704
imp 27705 89
+ 19910 19595
s 27707
+ 27708 1
= 27709 21673
imp 27710 89
all 27711
imp 27712 89
+ 21678 27707
= 132 27714
imp 27715 89
all 27716
imp 27717 89
imp 27718 89
imp 27713 27719
imp 27720 89
* 896 1399
+ 894 27722
s 27723
+ 27724 1
= 27725 21688
imp 27726 89
all 27727
imp 27728 89
+ 21693 27723
= 17 27730
imp 27731 89
all 27732
imp 27733 89
imp 27734 89
imp 27729 27735
imp 27736 89
imp 27737 89
imp 27721 27738
imp 27739 89
imp 27740 89
imp 21670 27741
imp 27742 89
imp 27743 89
imp 253 27744
imp 27745 89
imp 27746 89
imp 237 27747
imp 27748 89
imp 27749 89
all 27750
imp 27751 89
imp 27752 89
all 27753
imp 27754 89
imp 27755 89
all 27756
imp 27757 89
imp 27758 89
all 27759
imp 27760 89
= 174 2265
imp 27762 89
all 27763
imp 27764 89
imp 27765 832
all 27766
all 27767
imp 27768 89
imp 27515 27769
imp 27770 89
imp 27771 89
all 27772
imp 27773 89
imp 27774 89
all 27775
= 255 21612
imp 27777 89
all 27778
imp 27779 89
+ 21617 117
= 17 27781
imp 27782 89
all 27783
imp 27784 89
imp 27785 89
imp 27780 27786
imp 27787 89
= 174 2677
imp 27789 89
all 27790
imp 27791 89
imp 27792 27583
all 27793
all 27794
imp 27795 89
imp 27788 27796
imp 27797 89
imp 27798 89
all 27799
imp 27800 89
imp 27801 89
all 27802
imp 27803 89
spec 27626 1442 27650
spec 27804 27337 27805
= 255 3438
imp 27807 89
all 27808
imp 27809 89
imp 27810 2672
all 27811
all 27812
all 27813
* 1236 1622
+ 27815 19695
s 27816
+ 27817 1
s 2677
* 27819 117
s 27820
= 27818 27821
imp 27822 89
all 27823
imp 27824 89
* 1 27821
+ 27826 27816
= 132 27827
imp 27828 89
all 27829
imp 27830 89
imp 27831 89
imp 27825 27832
imp 27833 89
* 894 1622
+ 1236 27835
s 27836
+ 27837 1
* 27819 5
s 27839
= 27838 27840
imp 27841 89
all 27842
imp 27843 89
* 1 27840
+ 27845 27836
= 17 27846
imp 27847 89
all 27848
imp 27849 89
imp 27850 89
imp 27844 27851
imp 27852 89
imp 27853 89
imp 27834 27854
imp 27855 89
imp 27856 89
imp 27814 27857
imp 27858 89
imp 27859 89
imp 253 27860
imp 27861 89
imp 27862 89
imp 237 27863
imp 27864 89
imp 27865 89
all 27866
imp 27867 89
imp 27868 89
all 27869
imp 27870 89
imp 27871 89
all 27872
imp 27873 89
imp 27874 89
all 27875
imp 27876 89
= 255 3648
imp 27878 89
all 27879
imp 27880 89
imp 27881 7069
all 27882
all 27883
all 27884
* 1234 1620
+ 27886 19774
s 27887
+ 27888 1
s 3711
* 27890 117
s 27891
= 27889 27892
imp 27893 89
all 27894
imp 27895 89
* 1 27892
+ 27897 27887
= 132 27898
imp 27899 89
all 27900
imp 27901 89
imp 27902 89
imp 27896 27903
imp 27904 89
* 1236 1620
+ 1234 27906
s 27907
+ 27908 1
* 27890 5
s 27910
= 27909 27911
imp 27912 89
all 27913
imp 27914 89
* 1 27911
+ 27916 27907
= 17 27917
imp 27918 89
all 27919
imp 27920 89
imp 27921 89
imp 27915 27922
imp 27923 89
imp 27924 89
imp 27905 27925
imp 27926 89
imp 27927 89
imp 27885 27928
imp 27929 89
imp 27930 89
imp 253 27931
imp 27932 89
imp 27933 89
imp 237 27934
imp 27935 89
imp 27936 89
all 27937
imp 27938 89
imp 27939 89
all 27940
imp 27941 89
imp 27942 89
all 27943
imp 27944 89
imp 27945 89
all 27946
imp 27947 89
= 267 230
imp 27949 89
all 27950
imp 27951 89
imp 27952 89
imp 228 27953
imp 27954 89
= 889 269
imp 27956 89
all 27957
imp 27958 89
imp 27959 89
imp 266 27960
imp 27961 89
= 889 2644
imp 27963 89
all 27964
imp 27965 89
imp 27966 89
imp 2643 27967
imp 27968 89
imp 27969 2668
imp 27970 89
imp 292 27971
imp 27962 27972
imp 27810 27973
all 27974
all 27975
all 27976
= 267 27827
imp 27978 89
all 27979
imp 27980 89
imp 27981 89
imp 27825 27982
imp 27983 89
imp 27984 27854
imp 27985 89
imp 27986 89
imp 27977 27987
imp 27988 89
imp 27989 89
imp 253 27990
imp 27991 89
imp 27992 89
imp 27955 27993
imp 27994 89
imp 27995 89
all 27996
imp 27997 89
imp 27998 89
all 27999
imp 28000 89
imp 28001 89
all 28002
imp 28003 89
spec 27946 117 2866
= 2119 25655
imp 28006 89
all 28007
imp 28008 89
+ 25660 2117
= 293 28010
imp 28011 89
all 28012
imp 28013 89
imp 28014 89
imp 28009 28015
imp 28016 89
imp 28017 2148
imp 28018 89
imp 292 28019
imp 25641 28020
imp 21666 28021
all 28022
all 28023
all 28024
* 21671 283
s 28026
= 27709 28027
imp 28028 89
all 28029
imp 28030 89
* 1 28027
+ 28032 27707
= 260 28033
imp 28034 89
all 28035
imp 28036 89
imp 28037 89
imp 28031 28038
imp 28039 89
imp 28040 27738
imp 28041 89
imp 28042 89
imp 28025 28043
imp 28044 89
imp 28045 89
imp 253 28046
imp 28047 89
imp 28048 89
imp 25614 28049
imp 28050 89
imp 28051 89
all 28052
imp 28053 89
imp 28054 89
all 28055
imp 28056 89
spec 28002 17 2866
= 222 26509
imp 28059 89
all 28060
imp 28061 89
+ 26514 51
= 283 28063
imp 28064 89
all 28065
imp 28066 89
imp 28067 89
imp 28062 28068
imp 28069 89
= 117 246
imp 28071 89
all 28072
imp 28073 89
imp 28074 89
imp 244 28075
imp 28076 89
* 254 267
s 28078
= 174 28079
imp 28080 89
all 28081
imp 28082 89
* 1 28079
+ 28084 17
= 295 28085
imp 28086 89
all 28087
imp 28088 89
imp 28089 89
imp 28083 28090
imp 28091 89
* 300 267
s 28093
= 1626 28094
imp 28095 89
all 28096
imp 28097 89
* 1 28094
+ 28099 1624
= 295 28100
imp 28101 89
all 28102
imp 28103 89
imp 28104 89
imp 28098 28105
imp 28106 89
= 260 1647
imp 28108 89
all 28109
imp 28110 89
imp 28111 89
imp 1646 28112
imp 28113 89
imp 28114 89
imp 28107 28115
imp 28116 89
imp 26640 28117
imp 28092 28118
imp 21590 28119
all 28120
all 28121
all 28122
* 21595 132
s 28124
= 27655 28125
imp 28126 89
all 28127
imp 28128 89
* 1 28125
+ 28130 27653
= 283 28131
imp 28132 89
all 28133
imp 28134 89
imp 28135 89
imp 28129 28136
imp 28137 89
= 117 27675
imp 28139 89
all 28140
imp 28141 89
imp 28142 89
imp 27674 28143
imp 28144 89
imp 28145 89
imp 28138 28146
imp 28147 89
imp 28148 89
imp 28123 28149
imp 28150 89
imp 28151 89
imp 28077 28152
imp 28153 89
imp 28154 89
imp 28070 28155
imp 28156 89
imp 28157 89
all 28158
imp 28159 89
spec 28055 5 2866
spec 28158 1 2866
= 238 1951
imp 28163 89
all 28164
imp 28165 89
= 238 1887
imp 28167 89
all 28168
imp 28169 89
* 51 295
s 28171
= 7 28172
imp 28173 89
all 28174
imp 28175 89
* 1 28172
+ 28177 5
= 293 28178
imp 28179 89
all 28180
imp 28181 89
imp 28182 89
imp 28176 28183
imp 28184 89
imp 28185 26534
imp 28170 28186
imp 27612 25220
imp 27765 28188
all 28189
spec 28190 0 2866
spec 28187 51 28191
spec 373 889 2866
mp 28166 28192 28193
mp 25399 28194 2866
mp 237 2866 28195
= 238 25601
imp 28197 89
all 28198
imp 28199 89
+ 25606 0
= 260 28201
imp 28202 89
all 28203
imp 28204 89
imp 28205 89
imp 28200 28206
imp 28207 89
= 7 25484
imp 28209 89
all 28210
imp 28211 89
+ 25489 5
= 267 28213
imp 28214 89
all 28215
imp 28216 89
imp 28217 89
imp 28212 28218
imp 28219 89
imp 28220 26596
imp 28170 28221
spec 27767 0 2866
spec 28222 0 28223
mp 28166 28224 28193
mp 28208 28225 2866
mp 253 2866 28226
= 17 1236
imp 28228 89
+ 300 1
= 28230 2677
imp 28231 89
all 28232
imp 28233 89
+ 25757 1
= 28235 3711
imp 28236 89
all 28237
imp 28238 89
* 25757 896
s 28240
= 7 28241
imp 28242 89
all 28243
imp 28244 89
* 1 28241
+ 28246 5
= 894 28247
imp 28248 89
all 28249
imp 28250 89
imp 28251 89
imp 28245 28252
imp 28253 89
= 7 25777
imp 28255 89
all 28256
imp 28257 89
+ 25782 5
= 295 28259
imp 28260 89
all 28261
imp 28262 89
imp 28263 89
imp 28258 28264
imp 28265 89
imp 28254 28266
imp 28239 28267
= 174 3367
imp 28269 89
all 28270
imp 28271 89
* 173 894
s 28273
= 7 28274
imp 28275 89
all 28276
imp 28277 89
* 1 28274
+ 28279 5
= 1236 28280
imp 28281 89
all 28282
imp 28283 89
imp 28284 89
imp 28278 28285
imp 28286 89
imp 28287 863
imp 28272 28288
all 28289
spec 28290 173 2866
spec 28268 19197 28291
= 28235 6
imp 28293 89
all 28294
imp 28295 89
imp 25949 28296
spec 180 173 2866
spec 28297 1236 28298
mp 1946 28299 2866
mp 28234 28292 28300
= 16259 25655
imp 28302 89
all 28303
imp 28304 89
+ 25660 16257
= 293 28306
imp 28307 89
all 28308
imp 28309 89
imp 28310 89
imp 28305 28311
imp 28312 89
imp 28313 89
imp 25429 28314
= 708 1399
imp 28316 89
all 28317
imp 28318 89
* 707 896
s 28320
= 255 28321
imp 28322 89
all 28323
imp 28324 89
* 1 28321
+ 28326 117
= 894 28327
imp 28328 89
all 28329
imp 28330 89
imp 28331 89
imp 28325 28332
imp 28333 89
= 7 25724
imp 28335 89
all 28336
imp 28337 89
+ 25729 5
= 889 28339
imp 28340 89
all 28341
imp 28342 89
imp 28343 89
imp 28338 28344
imp 28345 89
* 117 1620
+ 28347 1623
s 28348
+ 28349 1
= 28350 28241
imp 28351 89
all 28352
imp 28353 89
+ 28246 28348
= 894 28355
imp 28356 89
all 28357
imp 28358 89
imp 28359 89
imp 28354 28360
imp 28361 89
+ 117 1639
s 28363
+ 28364 1
= 28365 25759
imp 28366 89
all 28367
imp 28368 89
+ 25764 28363
= 889 28370
imp 28371 89
all 28372
imp 28373 89
imp 28374 89
imp 28369 28375
imp 28376 89
imp 28377 89
imp 28362 28378
imp 28379 89
imp 28346 28380
imp 28334 28381
imp 28319 28382
= 956 1622
imp 28384 89
all 28385
imp 28386 89
* 709 894
s 28388
= 174 28389
imp 28390 89
all 28391
imp 28392 89
* 1 28389
+ 28394 17
= 1236 28395
imp 28396 89
all 28397
imp 28398 89
imp 28399 89
imp 28393 28400
imp 28401 89
= 7 25802
imp 28403 89
all 28404
imp 28405 89
+ 25807 5
= 896 28407
imp 28408 89
all 28409
imp 28410 89
imp 28411 89
imp 28406 28412
imp 28413 89
* 25831 894
s 28415
= 2119 28416
imp 28417 89
all 28418
imp 28419 89
* 1 28416
+ 28421 2117
= 1236 28422
imp 28423 89
all 28424
imp 28425 89
imp 28426 89
imp 28420 28427
imp 28428 89
= 2135 25833
imp 28430 89
all 28431
imp 28432 89
+ 25838 2133
= 896 28434
imp 28435 89
all 28436
imp 28437 89
imp 28438 89
imp 28433 28439
imp 28440 89
imp 28441 89
imp 28429 28442
imp 28443 89
imp 28414 28444
imp 28402 28445
imp 28387 28446
all 28447
* 254 1236
s 28449
= 174 28450
imp 28451 89
all 28452
imp 28453 89
* 1 28450
+ 28455 17
= 1234 28456
imp 28457 89
all 28458
imp 28459 89
imp 28460 89
imp 28454 28461
imp 28462 89
= 7 25870
imp 28464 89
all 28465
imp 28466 89
+ 25875 5
= 894 28468
imp 28469 89
all 28470
imp 28471 89
imp 28472 89
imp 28467 28473
imp 28474 89
* 300 1236
s 28476
= 2639 28477
imp 28478 89
all 28479
imp 28480 89
* 1 28477
+ 28482 2637
= 1234 28483
imp 28484 89
all 28485
imp 28486 89
imp 28487 89
imp 28481 28488
imp 28489 89
= 2655 25897
imp 28491 89
all 28492
imp 28493 89
+ 25902 2653
= 894 28495
imp 28496 89
all 28497
imp 28498 89
imp 28499 89
imp 28494 28500
imp 28501 89
imp 28502 89
imp 28490 28503
imp 28504 89
imp 28475 28505
imp 28463 28506
imp 2633 28507
all 28508
all 28509
spec 28510 17 2866
spec 28448 5 28511
spec 28383 1 28512
mp 1946 28513 2866
all 28290
= 174 3438
imp 28516 89
all 28517
imp 28518 89
* 173 1236
s 28520
= 7 28521
imp 28522 89
all 28523
imp 28524 89
* 1 28521
+ 28526 5
= 1234 28527
imp 28528 89
all 28529
imp 28530 89
imp 28531 89
imp 28525 28532
imp 28533 89
imp 28534 27612
imp 28519 28535
all 28536
all 28537
= 708 3711
imp 28539 89
all 28540
imp 28541 89
= 7 28321
imp 28543 89
all 28544
imp 28545 89
+ 28326 5
= 894 28547
imp 28548 89
all 28549
imp 28550 89
imp 28551 89
imp 28546 28552
imp 28553 89
imp 25752 28554
imp 28542 28555
imp 28538 28556
= 174 3648
imp 28558 89
all 28559
imp 28560 89
* 173 1234
s 28562
= 7 28563
imp 28564 89
all 28565
imp 28566 89
* 1 28563
+ 28568 5
= 1399 28569
imp 28570 89
all 28571
imp 28572 89
imp 28573 89
imp 28567 28574
imp 28575 89
* 173 889
s 28577
= 7 28578
imp 28579 89
all 28580
imp 28581 89
* 1 28578
+ 28583 5
= 896 28584
imp 28585 89
all 28586
imp 28587 89
imp 28588 89
imp 28582 28589
imp 28590 89
imp 28576 28591
imp 28561 28592
all 28593
all 28594
imp 863 28287
imp 28272 28596
imp 28595 28597
all 28598
* 173 1399
s 28600
= 7 28601
imp 28602 89
all 28603
imp 28604 89
* 1 28601
+ 28606 5
= 1622 28607
imp 28608 89
all 28609
imp 28610 89
imp 28611 89
imp 28605 28612
imp 28613 89
* 173 896
s 28615
= 7 28616
imp 28617 89
all 28618
imp 28619 89
* 1 28616
+ 28621 5
= 894 28622
imp 28623 89
all 28624
imp 28625 89
imp 28626 89
imp 28620 28627
imp 28628 89
imp 28614 28629
imp 659 28630
all 28631
all 28632
imp 27612 28534
imp 871 28634
imp 28633 28635
all 28636
all 28637
* 173 1622
s 28639
= 7 28640
imp 28641 89
all 28642
imp 28643 89
* 1 28640
+ 28645 5
= 1620 28646
imp 28647 89
all 28648
imp 28649 89
imp 28650 89
imp 28644 28651
imp 28652 89
= 1236 667
imp 28654 89
all 28655
imp 28656 89
imp 28657 89
imp 665 28658
imp 28659 89
imp 28653 28660
imp 659 28661
all 28662
all 28663
= 896 777
imp 28665 89
all 28666
imp 28667 89
imp 28668 89
imp 775 28669
imp 28670 89
imp 28671 28576
imp 871 28672
imp 28664 28673
all 28674
all 28675
all 28676
* 173 1620
s 28678
= 7 28679
imp 28680 89
all 28681
imp 28682 89
* 1 28679
+ 28684 5
= 2114 28685
imp 28686 89
all 28687
imp 28688 89
imp 28689 89
imp 28683 28690
imp 28691 89
imp 28692 674
imp 659 28693
all 28694
all 28695
imp 878 28614
imp 871 28697
imp 28696 28698
all 28699
all 28700
all 28701
all 28702
= 2634 856
imp 28704 89
all 28705
imp 28706 89
imp 28707 89
imp 854 28708
imp 28709 89
imp 28710 674
imp 659 28711
all 28712
all 28713
= 1620 667
imp 28715 89
all 28716
imp 28717 89
imp 28718 89
imp 665 28719
imp 28720 89
imp 878 28721
imp 871 28722
imp 28714 28723
all 28724
all 28725
all 28726
all 28727
all 28728
spec 887 889 2866
spec 28729 293 28730
spec 28703 260 28731
spec 28677 283 28732
spec 28638 2265 28733
spec 28599 17 28734
spec 28557 5 28735
mp 28515 28736 2866
mp 18529 28737 2866
mp 276 28738 2866
mp 25414 28514 28739
imp 28591 674
imp 28272 28741
all 28742
all 28743
imp 28629 831
imp 28519 28745
all 28746
all 28747
* 707 283
s 28749
= 7 28750
imp 28751 89
all 28752
imp 28753 89
* 1 28750
+ 28755 5
= 260 28756
imp 28757 89
all 28758
imp 28759 89
imp 28760 89
imp 28754 28761
imp 28762 89
imp 28763 28346
imp 28542 28764
imp 28748 28765
imp 28561 28288
all 28767
all 28768
imp 674 28591
imp 28272 28770
imp 28769 28771
all 28772
imp 659 28535
all 28774
all 28775
imp 831 28629
imp 871 28777
imp 28776 28778
all 28779
all 28780
= 896 667
imp 28782 89
all 28783
imp 28784 89
imp 28785 89
imp 665 28786
imp 28787 89
imp 28576 28788
imp 659 28789
all 28790
all 28791
= 293 777
imp 28793 89
all 28794
imp 28795 89
imp 28796 89
imp 775 28797
imp 28798 89
imp 28799 28287
imp 871 28800
imp 28792 28801
all 28802
all 28803
all 28804
imp 28614 674
imp 659 28806
all 28807
all 28808
imp 878 28534
imp 871 28810
imp 28809 28811
all 28812
all 28813
all 28814
all 28815
= 1620 856
imp 28817 89
all 28818
imp 28819 89
imp 28820 89
imp 854 28821
imp 28822 89
imp 28823 674
imp 659 28824
all 28825
all 28826
= 1399 667
imp 28828 89
all 28829
imp 28830 89
imp 28831 89
imp 665 28832
imp 28833 89
imp 878 28834
imp 871 28835
imp 28827 28836
all 28837
all 28838
all 28839
all 28840
all 28841
spec 887 295 2866
spec 28842 267 28843
spec 28816 132 28844
spec 28805 117 28845
spec 28781 2265 28846
spec 28773 17 28847
spec 28766 1 28848
mp 28744 28849 2866
mp 18529 28850 2866
mp 292 28851 2866
mp 26094 28740 28852
mp 25429 2866 2866
intro 28854
intro 28855
mp 28315 28853 28856
intro 28857
dne 28858
mp 25429 28301 28859
mp 16255 2866 28860
= 7 25759
imp 28862 89
all 28863
imp 28864 89
+ 25764 5
= 889 28866
imp 28867 89
all 28868
imp 28869 89
imp 28870 89
imp 28865 28871
imp 28872 89
* 25757 283
s 28874
= 7 28875
imp 28876 89
all 28877
imp 28878 89
* 1 28875
+ 28880 5
= 260 28881
imp 28882 89
all 28883
imp 28884 89
imp 28885 89
imp 28879 28886
imp 28887 89
imp 28873 28888
imp 28239 28889
spec 28743 173 2866
spec 28890 18743 28891
mp 28234 28892 28300
mp 28313 2866 2866
intro 28894
intro 28895
mp 28315 28853 28896
intro 28897
dne 28898
mp 28313 28893 28899
mp 16271 28861 28900
intro 28901
intro 28902
= 118 1234
imp 28904 89
all 28905
imp 28906 89
imp 21896 25949
imp 769 28908
spec 215 17 2866
spec 28909 1236 28910
= 708 6
imp 28912 89
all 28913
imp 28914 89
imp 28915 769
spec 405 17 2866
spec 28916 1236 28917
mp 18529 28918 2866
mp 28907 28911 28919
mp 28229 28920 2866
mp 1946 28903 28921
mp 16274 2866 28922
intro 28923
* 1622 17
+ 28347 28925
s 28926
+ 28927 1
s 6
* 28929 267
s 28930
= 28928 28931
imp 28932 89
all 28933
imp 28934 89
* 1 28931
+ 28936 28926
= 295 28937
imp 28938 89
all 28939
imp 28940 89
imp 28941 89
imp 28935 28942
imp 28943 89
+ 117 1621
s 28945
+ 28946 1
* 28929 283
s 28948
= 28947 28949
imp 28950 89
all 28951
imp 28952 89
* 1 28949
+ 28954 28945
= 260 28955
imp 28956 89
all 28957
imp 28958 89
imp 28959 89
imp 28953 28960
imp 28961 89
imp 28962 89
imp 28944 28963
imp 28964 89
subst 14651 17 1236 2866 14653
+ 1639 28925
s 28967
+ 28968 1
* 27890 267
s 28970
= 28969 28971
imp 28972 89
all 28973
imp 28974 89
* 1 28971
+ 28976 28967
= 295 28977
imp 28978 89
all 28979
imp 28980 89
imp 28981 89
imp 28975 28982
imp 28983 89
+ 5 1621
s 28985
+ 28986 1
* 27890 283
s 28988
= 28987 28989
imp 28990 89
all 28991
imp 28992 89
* 1 28989
+ 28994 28985
= 260 28995
imp 28996 89
all 28997
imp 28998 89
imp 28999 89
imp 28993 29000
imp 29001 89
imp 29002 89
imp 28984 29003
imp 29004 89
* 2677 260
s 29006
= 174 29007
imp 29008 89
all 29009
imp 29010 89
* 1 29007
+ 29012 17
= 267 29013
imp 29014 89
all 29015
imp 29016 89
imp 29017 89
imp 29011 29018
imp 29019 89
= 3437 29007
imp 29021 89
all 29022
imp 29023 89
+ 29012 1236
= 267 29025
imp 29026 89
all 29027
imp 29028 89
imp 29029 89
imp 29024 29030
imp 29031 89
* 3711 267
s 29033
= 3647 29034
imp 29035 89
all 29036
imp 29037 89
* 1 29034
+ 29039 1234
= 295 29040
imp 29041 89
all 29042
imp 29043 89
imp 29044 89
imp 29038 29045
imp 29046 89
= 7 29034
imp 29048 89
all 29049
imp 29050 89
+ 29039 5
= 295 29052
imp 29053 89
all 29054
imp 29055 89
imp 29056 89
imp 29051 29057
imp 29058 89
= 1236 1
imp 29059 29060
imp 29047 29061
* 3367 295
s 29063
= 174 29064
imp 29065 89
all 29066
imp 29067 89
* 1 29064
+ 29069 17
= 293 29070
imp 29071 89
all 29072
imp 29073 89
imp 29074 89
imp 29068 29075
imp 29076 89
= 7 29064
imp 29078 89
all 29079
imp 29080 89
+ 29069 5
= 293 29082
imp 29083 89
all 29084
imp 29085 89
imp 29086 89
imp 29081 29087
imp 29088 89
imp 29089 109
imp 29077 29090
all 29091
imp 25895 109
imp 25519 29093
all 29094
all 29095
= 896 610
imp 29097 89
all 29098
imp 29099 89
imp 29100 89
imp 609 29101
imp 29102 89
= 896 285
imp 29104 89
all 29105
imp 29106 89
imp 29107 89
imp 282 29108
imp 29109 89
imp 29110 109
imp 29103 29111
all 29112
all 29113
all 29114
spec 764 260 2866
spec 29115 283 29116
spec 29096 1236 29117
spec 29092 894 29118
spec 29062 5 29119
* 2677 889
s 29121
= 3437 29122
imp 29123 89
all 29124
imp 29125 89
* 1 29122
+ 29127 1236
= 896 29128
imp 29129 89
all 29130
imp 29131 89
imp 29132 89
imp 29126 29133
imp 29134 89
= 3647 2677
imp 29136 89
all 29137
imp 29138 89
= 3897 3711
imp 29140 89
all 29141
imp 29142 89
* 3711 896
s 29144
= 7 29145
imp 29146 89
all 29147
imp 29148 89
* 1 29145
+ 29150 5
= 894 29151
imp 29152 89
all 29153
imp 29154 89
imp 29155 89
imp 29149 29156
imp 29157 89
imp 29158 29059
imp 29143 29159
spec 28290 1236 2866
spec 29160 894 29161
spec 97 2265 2866
mp 29139 29162 29163
mp 29135 29164 2866
mp 29032 29120 29165
* 6 267
s 29167
= 255 29168
imp 29169 89
all 29170
imp 29171 89
* 1 29168
+ 29173 117
= 295 29174
imp 29175 89
all 29176
imp 29177 89
imp 29178 89
imp 29172 29179
imp 29180 89
subst 29181 17 1236 2866 2866
mp 29020 29166 29182
+ 27886 1623
s 29184
+ 29185 1
= 29186 28971
imp 29187 89
all 29188
imp 29189 89
+ 28976 29184
= 295 29191
imp 29192 89
all 29193
imp 29194 89
imp 29195 89
imp 29190 29196
imp 29197 89
+ 1234 1639
s 29199
+ 29200 1
= 29201 28989
imp 29202 89
all 29203
imp 29204 89
+ 28994 29199
= 260 29206
imp 29207 89
all 29208
imp 29209 89
imp 29210 89
imp 29205 29211
imp 29212 89
imp 29213 89
imp 29198 29214
imp 29215 89
* 2677 132
s 29217
= 7 29218
imp 29219 89
all 29220
imp 29221 89
* 1 29218
+ 29223 5
= 283 29224
imp 29225 89
all 29226
imp 29227 89
imp 29228 89
imp 29222 29229
imp 29230 89
= 3366 29218
imp 29232 89
all 29233
imp 29234 89
+ 29223 894
= 283 29236
imp 29237 89
all 29238
imp 29239 89
imp 29240 89
imp 29235 29241
imp 29242 89
* 3711 283
s 29244
= 3437 29245
imp 29246 89
all 29247
imp 29248 89
* 1 29245
+ 29250 1236
= 260 29251
imp 29252 89
all 29253
imp 29254 89
imp 29255 89
imp 29249 29256
imp 29257 89
= 7 29245
imp 29259 89
all 29260
imp 29261 89
+ 29250 5
= 260 29263
imp 29264 89
all 29265
imp 29266 89
imp 29267 89
imp 29262 29268
imp 29269 89
= 894 1
imp 29270 29271
imp 29258 29272
* 3367 260
s 29274
= 174 29275
imp 29276 89
all 29277
imp 29278 89
* 1 29275
+ 29280 17
= 267 29281
imp 29282 89
all 29283
imp 29284 89
imp 29285 89
imp 29279 29286
imp 29287 89
= 7 29275
imp 29289 89
all 29290
imp 29291 89
+ 29280 5
= 267 29293
imp 29294 89
all 29295
imp 29296 89
imp 29297 89
imp 29292 29298
imp 29299 89
imp 29300 109
imp 29288 29301
all 29302
= 7 28079
imp 29304 89
all 29305
imp 29306 89
+ 28084 5
= 295 29308
imp 29309 89
all 29310
imp 29311 89
imp 29312 89
imp 29307 29313
imp 29314 89
imp 29315 109
imp 28092 29316
all 29317
all 29318
= 293 610
imp 29320 89
all 29321
imp 29322 89
imp 29323 89
imp 609 29324
imp 29325 89
= 293 285
imp 29327 89
all 29328
imp 29329 89
imp 29330 89
imp 282 29331
imp 29332 89
imp 29333 109
imp 29326 29334
all 29335
all 29336
all 29337
spec 764 132 2866
spec 29338 117 29339
spec 29319 1236 29340
spec 29303 896 29341
spec 29273 1 29342
* 2677 295
s 29344
= 3366 29345
imp 29346 89
all 29347
imp 29348 89
* 1 29345
+ 29350 894
= 293 29351
imp 29352 89
all 29353
imp 29354 89
imp 29355 89
imp 29349 29356
imp 29357 89
* 3711 293
s 29359
= 7 29360
imp 29361 89
all 29362
imp 29363 89
* 1 29360
+ 29365 5
= 889 29366
imp 29367 89
all 29368
imp 29369 89
imp 29370 89
imp 29364 29371
imp 29372 89
imp 29373 29270
imp 29143 29374
spec 28743 1236 2866
spec 29375 896 29376
mp 29139 29377 29163
mp 29358 29378 2866
mp 29243 29343 29379
* 6 283
s 29381
= 174 29382
imp 29383 89
all 29384
imp 29385 89
* 1 29382
+ 29387 17
= 260 29388
imp 29389 89
all 29390
imp 29391 89
imp 29392 89
imp 29386 29393
imp 29394 89
subst 29395 17 1236 2866 2866
mp 29231 29380 29396
* 27819 132
s 29398
= 27838 29399
imp 29400 89
all 29401
imp 29402 89
* 1 29399
+ 29404 27836
= 283 29405
imp 29406 89
all 29407
imp 29408 89
imp 29409 89
imp 29403 29410
imp 29411 89
* 27819 260
s 29413
= 27818 29414
imp 29415 89
all 29416
imp 29417 89
* 1 29414
+ 29419 27816
= 267 29420
imp 29421 89
all 29422
imp 29423 89
imp 29424 89
imp 29418 29425
imp 29426 89
mp 29427 2866 2866
mp 29412 29428 2866
intro 29429
subst 29216 896 1 29397 29430
subst 29005 894 5 29183 29431
subst 28965 1236 17 28966 29432
mp 16274 2866 29433
intro 29434
mp 28229 28924 29435
intro 29436
dne 29437
intro 29438
intro 29439
intro 29440
gen 29441
gen 29442
gen 29443
mp 21327 2866 29444
mp 27500 2866 2866
mp 27515 29446 2866
intro 29447
mp 27518 29445 29448
intro 29449
mp 27521 28227 29450
intro 29451
mp 27524 28196 29452
intro 29453
mp 27527 28162 29454
intro 29455
mp 28160 28161 29456
intro 29457
mp 28057 28058 29458
intro 29459
mp 28004 28005 29460
intro 29461
intro 29462
mp 27768 2866 2866
intro 29464
intro 29465
mp 27770 2866 29466
intro 29467
dne 29468
mp 27768 29463 29469
intro 29470
mp 27515 2866 2866
intro 29472
intro 29473
mp 27770 2866 29474
intro 29475
dne 29476
mp 27515 29471 29477
intro 29478
mp 27771 29479 2866
mp 27948 2866 29480
intro 29481
gen 29482
mp 27773 2866 29483
intro 29484
dne 29485
mp 27877 2866 29486
intro 29487
gen 29488
mp 27776 27806 29489
intro 29490
dne 29491
intro 29492
mp 27558 2866 2866
intro 29494
intro 29495
mp 27560 2866 29496
intro 29497
dne 29498
mp 27558 29493 29499
intro 29500
mp 27551 2866 2866
intro 29502
intro 29503
mp 27560 2866 29504
intro 29505
dne 29506
mp 27551 29501 29507
intro 29508
mp 27561 29509 2866
mp 27761 2866 29510
intro 29511
gen 29512
mp 27563 2866 29513
intro 29514
dne 29515
mp 27706 2866 29516
intro 29517
gen 29518
mp 27566 27652 29519
intro 29520
dne 29521
intro 29522
mp 971 2866 2866
intro 29524
intro 29525
mp 973 2866 29526
intro 29527
dne 29528
mp 971 29523 29529
intro 29530
mp 955 2866 2866
intro 29532
intro 29533
mp 973 2866 29534
intro 29535
dne 29536
mp 955 29531 29537
intro 29538
mp 974 2866 2866
intro 29540
intro 29541
mp 976 2866 29542
intro 29543
dne 29544
mp 974 29539 29545
intro 29546
mp 937 2866 2866
intro 29548
intro 29549
mp 976 2866 29550
intro 29551
dne 29552
mp 937 29547 29553
intro 29554
mp 977 2866 2866
intro 29556
intro 29557
mp 979 2866 29558
intro 29559
dne 29560
mp 977 29555 29561
intro 29562
mp 979 2866 26440
intro 29564
dne 29565
mp 253 29563 29566
intro 29567
mp 980 2866 2866
intro 29569
intro 29570
mp 982 2866 29571
intro 29572
dne 29573
mp 980 29568 29574
intro 29575
mp 982 2866 26456
intro 29577
dne 29578
mp 237 29576 29579
intro 29580
mp 983 29581 2866
mp 27539 2866 29582
intro 29583
gen 29584
mp 985 2866 29585
intro 29586
dne 29587
mp 27485 2866 29588
intro 29589
gen 29590
mp 988 2866 29591
intro 29592
dne 29593
mp 27430 2866 29594
intro 29595
gen 29596
mp 991 2866 29597
intro 29598
dne 29599
mp 27375 2866 29600
intro 29601
gen 29602
mp 994 2866 29603
intro 29604
dne 29605
intro 29606
gen 29607
gen 29608
gen 29609
gen 29610
gen 29611
mp 1074 27336 29612
intro 29613
imp 29315 89
all 29615
imp 863 89
all 29617
imp 29618 89
= 889 470
imp 29620 89
all 29621
imp 29622 89
imp 29623 89
imp 459 29624
imp 29625 89
imp 29626 89
all 29627
imp 29628 89
all 29629
spec 487 260 2866
spec 29630 283 29631
spec 29619 5 29632
* 707 295
s 29634
= 7 29635
imp 29636 89
all 29637
imp 29638 89
* 1 29635
+ 29640 5
= 293 29641
imp 29642 89
all 29643
imp 29644 89
imp 29645 89
imp 29639 29646
imp 29647 89
= 174 535
imp 29649 89
all 29650
imp 29651 89
* 1 535
+ 29653 17
= 260 29654
imp 29655 89
all 29656
imp 29657 89
imp 29658 89
imp 29652 29659
imp 29660 89
= 7 535
imp 29662 89
all 29663
imp 29664 89
+ 29653 5
= 260 29666
imp 29667 89
all 29668
imp 29669 89
imp 29670 89
imp 29665 29671
imp 29672 89
* 707 260
s 29674
= 174 29675
imp 29676 89
all 29677
imp 29678 89
* 1 29675
+ 29680 17
= 267 29681
imp 29682 89
all 29683
imp 29684 89
imp 29685 89
imp 29679 29686
imp 29687 89
= 7 29675
imp 29689 89
all 29690
imp 29691 89
+ 29680 5
= 267 29693
imp 29694 89
all 29695
imp 29696 89
imp 29697 89
imp 29692 29698
imp 29699 89
imp 29700 109
imp 29688 29701
* 709 267
s 29703
= 174 29704
imp 29705 89
all 29706
imp 29707 89
* 1 29704
+ 29709 17
= 295 29710
imp 29711 89
all 29712
imp 29713 89
imp 29714 89
imp 29708 29715
imp 29716 89
= 7 29704
imp 29718 89
all 29719
imp 29720 89
+ 29709 5
= 295 29722
imp 29723 89
all 29724
imp 29725 89
imp 29726 89
imp 29721 29727
imp 29728 89
imp 29729 109
imp 29717 29730
all 29731
spec 26098 17 26119
spec 29732 1 29733
spec 29702 5 29734
= 255 132
imp 29736 89
all 29737
imp 29738 89
= 708 283
imp 29740 89
all 29741
imp 29742 89
imp 29648 29700
imp 29743 29744
imp 27612 831
imp 816 29746
all 29747
spec 29748 17 2866
spec 29745 1 29749
mp 29739 29750 2866
mp 29315 29751 2866
mp 29673 29735 29752
mp 29661 29753 2866
subst 29648 1 5 29754 2866
mp 28092 2866 29755
intro 29756
gen 29757
mp 29616 29633 29758
intro 29759
dne 29760
intro 29761
intro 29762
intro 29763
gen 29764
gen 29765
gen 29766
gen 29767
gen 29768
gen 29769
gen 29770
mp 888 29614 29771
intro 29772
imp 515 421
imp 382 29774
all 29775
+ 283 17
+ 29777 1
= 29778 5
imp 29779 89
all 29780
imp 29781 89
imp 29782 89
imp 29776 29783
imp 29784 89
imp 29785 89
imp 382 29786
imp 29787 89
imp 29788 89
all 29789
+ 260 117
+ 29791 1
= 29792 5
imp 29793 89
all 29794
imp 29795 89
imp 29796 89
imp 424 29797
imp 29798 89
imp 29799 89
imp 382 29800
imp 29801 89
imp 29802 89
all 29803
imp 29804 89
spec 434 118 2866
spec 29805 5 29806
= 708 5289
imp 29808 89
all 29809
imp 29810 89
+ 5294 132
= 17 29812
imp 29813 89
all 29814
imp 29815 89
imp 29816 89
imp 29811 29817
imp 29818 89
= 174 267
imp 29820 89
all 29821
imp 29822 89
imp 29823 27583
all 29824
all 29825
imp 29826 89
imp 29819 29827
imp 29828 89
imp 29829 89
all 29830
imp 29831 89
imp 29832 89
all 29833
imp 29834 89
imp 831 784
imp 816 29836
all 29837
all 29838
imp 29839 89
all 29840
= 8 283
imp 29842 89
all 29843
imp 29844 89
imp 29845 421
imp 382 29846
all 29847
= 5782 5
imp 29849 89
all 29850
imp 29851 89
imp 863 784
imp 29823 29853
all 29854
all 29855
imp 29856 89
all 29857
imp 29858 89
imp 29852 29859
imp 29848 29860
imp 382 29861
= 9904 5
imp 29863 89
all 29864
imp 29865 89
imp 27612 784
imp 659 29867
all 29868
all 29869
imp 29870 89
all 29871
imp 29872 89
imp 29866 29873
imp 424 29874
imp 382 29875
all 29876
= 9959 5
imp 29878 89
all 29879
imp 29880 89
imp 28788 784
imp 659 29882
all 29883
all 29884
imp 29885 89
all 29886
imp 29887 89
imp 29881 29888
imp 424 29889
imp 382 29890
all 29891
all 29892
spec 797 132 2866
spec 29893 117 29894
spec 29877 17 29895
spec 29862 1 29896
mp 382 29897 2866
mp 29776 29898 2866
= 9649 29777
imp 29900 89
all 29901
imp 29902 89
= 5782 29791
imp 29904 89
all 29905
imp 29906 89
imp 29796 29852
imp 29907 29908
= 9904 17
imp 29910 89
all 29911
imp 29912 89
imp 113 29866
imp 29913 29914
all 29915
spec 130 132 2866
spec 29916 10140 29917
spec 29909 1 29918
= 10140 10140
spec 29901 5 2866
refl 10140
law 29922
mp 29920 29921 29923
intro 29924
mp 29903 29919 29925
mp 29782 29926 2866
mp 14757 29899 29927
* 938 5
s 29929
= 956 29930
imp 29931 89
all 29932
imp 29933 89
* 1 29930
+ 29935 283
= 17 29936
imp 29937 89
all 29938
imp 29939 89
imp 29940 89
imp 29934 29941
imp 29942 89
= 174 295
imp 29944 89
all 29945
imp 29946 89
imp 29947 27613
all 29948
all 29949
imp 29950 89
imp 29943 29951
imp 29952 89
imp 29953 89
all 29954
imp 29955 89
imp 29956 89
all 29957
imp 29958 89
= 708 5274
imp 29960 89
all 29961
imp 29962 89
+ 5279 132
= 5 29964
imp 29965 89
all 29966
imp 29967 89
imp 29968 89
imp 29963 29969
imp 29970 89
= 132 25213
imp 29972 89
all 29973
imp 29974 89
imp 29975 89
imp 25211 29976
imp 29977 89
= 117 25213
imp 29979 89
all 29980
imp 29981 89
imp 29982 89
imp 25211 29983
imp 29984 89
imp 29978 29985
imp 29823 29986
all 29987
all 29988
imp 29989 89
imp 29971 29990
imp 29991 89
imp 29992 89
all 29993
imp 29845 567
imp 382 29995
all 29996
= 8 260
imp 29998 89
all 29999
imp 30000 89
imp 30001 645
imp 382 30002
all 30003
* 938 132
s 30005
= 174 30006
imp 30007 89
all 30008
imp 30009 89
* 1 30006
+ 30011 17
= 5 30012
imp 30013 89
all 30014
imp 30015 89
imp 30016 89
imp 30010 30017
imp 30018 89
= 283 667
imp 30020 89
all 30021
imp 30022 89
imp 30023 89
imp 665 30024
imp 30025 89
imp 30026 681
imp 29947 30027
all 30028
all 30029
imp 30030 89
imp 30019 30031
imp 30032 89
imp 30033 89
all 30034
imp 30035 89
imp 417 30036
imp 30004 30037
imp 641 30038
imp 417 519
imp 382 30040
all 30041
= 5 29654
imp 30043 89
all 30044
imp 30045 89
imp 30046 89
imp 29652 30047
imp 30048 89
= 260 824
imp 30050 89
all 30051
imp 30052 89
imp 30053 89
imp 822 30054
imp 30055 89
= 117 824
imp 30057 89
all 30058
imp 30059 89
imp 30060 89
imp 822 30061
imp 30062 89
imp 30056 30063
imp 659 30064
all 30065
all 30066
imp 30067 89
imp 30049 30068
imp 30069 89
imp 30070 89
all 30071
imp 30072 89
imp 515 30073
imp 30042 30074
imp 511 30075
all 30076
spec 697 1 2866
spec 696 5 30078
spec 30077 117 30079
spec 30039 17 30080
mp 378 30081 2866
mp 29997 30082 2866
= 29792 17
imp 30084 89
all 30085
imp 30086 89
= 118 29791
imp 30088 89
all 30089
imp 30090 89
+ 267 132
= 133 30092
imp 30093 89
all 30094
imp 30095 89
+ 30092 1
= 30097 5
imp 30098 89
all 30099
imp 30100 89
imp 30101 769
imp 30096 30102
imp 113 14757
imp 14686 30104
all 30105
spec 130 17 2866
spec 30106 29777 30107
spec 30103 5 30108
+ 17 283
= 30110 29777
spec 30089 283 2866
spec 9707 283 9708
mp 30111 30112 30113
intro 30114
mp 30091 30109 30115
mp 30087 30116 2866
mp 122 30083 30117
= 939 958
imp 30119 89
all 30120
imp 30121 89
+ 963 260
= 17 30123
imp 30124 89
all 30125
imp 30126 89
imp 30127 89
imp 30122 30128
imp 30129 89
= 174 293
imp 30131 89
all 30132
imp 30133 89
imp 28591 477
imp 30134 30135
all 30136
all 30137
imp 30138 89
imp 30130 30139
imp 30140 89
imp 30141 89
all 30142
imp 30143 89
imp 30144 89
all 30145
imp 30146 89
spec 30145 1 2866
imp 863 29985
imp 29823 30149
all 30150
all 30151
imp 30152 89
imp 29971 30153
imp 30154 89
spec 29954 17 2866
mp 29971 2866 2866
= 283 25646
imp 30158 89
all 30159
imp 30160 89
imp 30161 89
imp 25645 30162
imp 30163 89
= 132 25646
imp 30165 89
all 30166
imp 30167 89
imp 30168 89
imp 25645 30169
imp 30170 89
imp 30164 30171
imp 5268 30172
= 283 824
imp 30174 89
all 30175
imp 30176 89
imp 30177 89
imp 822 30178
imp 30179 89
imp 30056 30180
imp 30134 30181
all 30182
spec 30183 5 2866
spec 30173 1 30184
mp 29823 30185 2866
imp 25895 30164
imp 5268 30187
imp 28591 30056
imp 30134 30189
all 30190
spec 30191 5 2866
spec 30188 1 30192
mp 29823 30193 2866
mp 863 30194 2866
mp 29978 30186 30195
intro 30196
intro 30197
gen 30198
gen 30199
mp 30152 30157 30200
intro 30201
mp 30155 30156 30202
intro 30203
mp 29956 30148 30204
intro 30205
intro 30206
mp 29989 2866 2866
intro 30208
intro 30209
mp 29991 2866 30210
intro 30211
dne 30212
mp 29989 30207 30213
intro 30214
intro 30157
intro 30216
mp 29991 2866 30217
intro 30218
dne 30219
mp 29971 30215 30220
intro 30221
mp 29992 30222 2866
mp 30147 2866 30223
intro 30224
gen 30225
mp 29994 30118 30226
intro 30227
dne 30228
mp 29959 2866 30229
intro 30230
gen 30231
mp 29841 29928 30232
intro 30233
dne 30234
intro 30235
mp 29782 2866 2866
intro 30237
intro 30238
mp 29784 2866 30239
intro 30240
dne 30241
mp 29782 30236 30242
intro 30243
mp 29776 2866 2866
intro 30245
intro 30246
mp 29784 2866 30247
intro 30248
dne 30249
mp 29776 30244 30250
intro 30251
mp 29785 2866 2866
intro 30253
intro 30254
mp 29787 2866 30255
intro 30256
dne 30257
mp 29785 30252 30258
intro 30259
mp 382 2866 2866
intro 30261
intro 30262
mp 29787 2866 30263
intro 30264
dne 30265
mp 382 30260 30266
intro 30267
mp 29788 30268 2866
mp 29835 2866 30269
intro 30270
gen 30271
mp 29790 29807 30272
intro 30273
dne 30274
gen 30275
gen 30276
gen 30277
gen 30278
mp 848 29773 30279
intro 30280
= 174 132
imp 30282 89
all 30283
imp 30284 89
imp 831 29985
imp 30285 30286
all 30287
all 30288
imp 30289 89
all 30290
imp 30291 89
imp 417 30292
all 30293
= 25 17
imp 30295 89
all 30296
imp 30297 89
spec 30293 5 2866
spec 97 5 2866
mp 30298 30299 30300
intro 30301
= 174 707
imp 30303 89
all 30304
imp 30305 89
imp 30306 30286
all 30307
all 30308
imp 30309 89
all 30310
imp 30311 89
imp 574 30312
imp 30293 30313
all 30314
= 2 17
imp 30316 89
all 30317
imp 30318 89
= 174 0
imp 30320 89
all 30321
imp 30322 89
imp 30323 785
all 30324
all 30325
imp 30326 89
all 30327
imp 30328 89
imp 30319 30329
ind 30293
= 0 470
imp 30332 89
all 30333
imp 30334 89
imp 30335 89
imp 459 30336
imp 30337 89
imp 25220 30338
imp 30323 30339
all 30340
all 30341
spec 30327 0 2866
= 174 17
imp 30344 89
all 30345
imp 30346 89
spec 186 5 2866
= 255 5
imp 30349 89
all 30350
imp 30351 89
imp 102 30352
imp 259 30353
= 708 17
imp 30355 89
all 30356
imp 30357 89
imp 113 25949
imp 30358 30359
all 30360
spec 130 6 2866
spec 30361 0 30362
spec 30354 5 30363
mp 30323 30364 2866
spec 102 5 2866
mp 30319 30365 30366
mp 30347 30348 30367
intro 30368
dne 30369
intro 30370
intro 30371
gen 30372
gen 30373
mp 30342 30343 30374
intro 30375
intro 30376
mp 30330 30331 30377
mp 417 2866 2866
= 174 709
imp 30380 89
all 30381
imp 30382 89
imp 863 681
imp 30383 30384
all 30385
all 30386
imp 30387 89
all 30388
imp 30389 89
imp 25653 89
all 30391
imp 831 89
all 30393
imp 30394 89
= 293 470
imp 30396 89
all 30397
imp 30398 89
imp 30399 89
imp 459 30400
imp 30401 89
imp 30402 89
all 30403
imp 30404 89
all 30405
spec 487 283 2866
spec 30406 132 30407
spec 30395 5 30408
= 174 938
imp 30410 89
all 30411
imp 30412 89
imp 27612 30063
imp 30413 30414
all 30415
all 30416
imp 30417 89
all 30418
imp 30419 89
= 174 28750
imp 30421 89
all 30422
imp 30423 89
+ 28755 17
= 5 30425
imp 30426 89
all 30427
imp 30428 89
imp 30429 89
imp 30424 30430
imp 30431 89
imp 30180 30063
imp 816 30433
all 30434
all 30435
imp 30436 89
imp 30432 30437
imp 30438 89
imp 30439 89
all 30440
= 238 283
imp 30442 89
all 30443
imp 30444 89
= 59 260
imp 30446 89
all 30447
imp 30448 89
imp 29845 30449
imp 382 30450
all 30451
* 709 260
s 30453
= 174 30454
imp 30455 89
all 30456
imp 30457 89
* 1 30454
+ 30459 17
= 5 30460
imp 30461 89
all 30462
imp 30463 89
imp 30464 89
imp 30458 30465
imp 30466 89
= 260 856
imp 30468 89
all 30469
imp 30470 89
imp 30471 89
imp 854 30472
imp 30473 89
= 117 856
imp 30475 89
all 30476
imp 30477 89
imp 30478 89
imp 854 30479
imp 30480 89
imp 30474 30481
imp 29823 30482
all 30483
all 30484
imp 30485 89
imp 30467 30486
imp 30487 89
imp 30488 89
all 30489
imp 30490 89
imp 29845 30491
imp 30452 30492
imp 30445 30493
= 238 260
imp 30495 89
all 30496
imp 30497 89
= 59 267
imp 30499 89
all 30500
imp 30501 89
imp 417 30502
imp 382 30503
all 30504
= 5 28085
imp 30506 89
all 30507
imp 30508 89
imp 30509 89
imp 28083 30510
imp 30511 89
= 267 27605
imp 30513 89
all 30514
imp 30515 89
imp 30516 89
imp 27603 30517
imp 30518 89
= 117 27605
imp 30520 89
all 30521
imp 30522 89
imp 30523 89
imp 27603 30524
imp 30525 89
imp 30519 30526
imp 659 30527
all 30528
all 30529
imp 30530 89
imp 30512 30531
imp 30532 89
imp 30533 89
all 30534
imp 30535 89
imp 30001 30536
imp 30505 30537
imp 30498 30538
all 30539
= 295 667
imp 30541 89
all 30542
imp 30543 89
imp 30544 89
imp 665 30545
imp 30546 89
imp 30547 681
imp 659 30548
all 30549
all 30550
imp 30551 89
imp 655 30552
imp 30553 89
imp 30554 89
all 30555
imp 30556 89
imp 417 30557
imp 648 30558
imp 641 30559
all 30560
all 30561
spec 697 5 2866
spec 30562 117 30563
spec 30540 17 30564
spec 30494 1 30565
mp 511 30566 2866
= 8 267
imp 30568 89
all 30569
imp 30570 89
imp 30571 30449
imp 382 30572
spec 30573 1 2866
mp 382 30574 2866
= 133 260
imp 30576 89
all 30577
imp 30578 89
= 25 283
imp 30580 89
all 30581
imp 30582 89
imp 14757 113
imp 30583 30584
spec 130 1 2866
spec 129 117 30586
spec 30585 283 30587
mp 515 30588 2866
mp 30579 30589 2866
mp 30001 30575 30590
intro 30591
intro 30592
gen 30593
mp 522 30567 30594
= 9904 132
imp 30596 89
all 30597
imp 30598 89
= 25 295
imp 30600 89
all 30601
imp 30602 89
imp 29881 113
imp 30603 30604
spec 129 260 30586
spec 30605 117 30606
= 8 295
imp 30608 89
all 30609
imp 30610 89
imp 25752 30611
= 8 293
imp 30613 89
all 30614
imp 30615 89
imp 863 30616
all 30617
= 8 889
imp 30619 89
all 30620
imp 30621 89
imp 29626 30622
all 30623
all 30624
spec 702 260 2866
spec 30625 283 30626
spec 30618 17 30627
spec 30612 1 30628
mp 25653 30629 2866
mp 30571 30607 30630
mp 30599 30631 2866
mp 515 30595 30632
= 174 940
imp 30634 89
all 30635
imp 30636 89
imp 28591 30481
imp 30637 30638
all 30639
all 30640
imp 30641 89
all 30642
imp 30643 89
spec 30642 1 2866
imp 18008 89
= 255 267
imp 30647 89
all 30648
imp 30649 89
= 260 26087
imp 30651 89
all 30652
imp 30653 89
imp 30654 89
imp 26086 30655
imp 30656 89
= 132 26087
imp 30658 89
all 30659
imp 30660 89
imp 30661 89
imp 26086 30662
imp 30663 89
imp 30657 30664
imp 30650 30665
= 283 27605
imp 30667 89
all 30668
imp 30669 89
imp 30670 89
imp 27603 30671
imp 30672 89
imp 30519 30673
imp 29947 30674
all 30675
spec 30676 5 2866
spec 30666 1 30677
mp 816 30678 2866
= 7 25401
imp 30680 89
all 30681
imp 30682 89
+ 25406 5
= 896 30684
imp 30685 89
all 30686
imp 30687 89
imp 30688 89
imp 30683 30689
imp 30690 89
imp 30691 30657
imp 30650 30692
imp 28629 30519
imp 29947 30694
all 30695
spec 30696 5 2866
spec 30693 1 30697
mp 816 30698 2866
mp 27612 30699 2866
mp 30180 30679 30700
intro 30701
= 25 260
imp 30703 89
all 30704
imp 30705 89
imp 1608 30352
imp 126 30707
spec 215 5 2866
spec 30708 283 30709
= 255 6
imp 30711 89
all 30712
imp 30713 89
imp 30714 126
spec 405 5 2866
spec 30715 283 30716
mp 30413 30717 2866
mp 30706 30710 30718
mp 30646 30719 2866
mp 816 30702 30720
mp 30063 2866 30721
intro 30722
* 6 295
s 30724
= 174 30725
imp 30726 89
all 30727
imp 30728 89
* 1 30725
+ 30730 17
= 132 30731
imp 30732 89
all 30733
imp 30734 89
imp 30735 89
imp 30729 30736
imp 30737 89
subst 12278 5 283 2866 13337
* 938 293
s 30740
= 7 30741
imp 30742 89
all 30743
imp 30744 89
* 1 30741
+ 30746 5
= 889 30747
imp 30748 89
all 30749
imp 30750 89
imp 30751 89
imp 30745 30752
imp 30753 89
* 940 295
s 30755
= 7 30756
imp 30757 89
all 30758
imp 30759 89
* 1 30756
+ 30761 5
= 132 30762
imp 30763 89
all 30764
imp 30765 89
imp 30766 89
imp 30760 30767
imp 30768 89
= 708 30741
imp 30770 89
all 30771
imp 30772 89
+ 30746 132
= 889 30774
imp 30775 89
all 30776
imp 30777 89
imp 30778 89
imp 30773 30779
imp 30780 89
* 940 889
s 30782
= 956 30783
imp 30784 89
all 30785
imp 30786 89
* 1 30783
+ 30788 283
= 896 30789
imp 30790 89
all 30791
imp 30792 89
imp 30793 89
imp 30787 30794
imp 30795 89
= 7 30783
imp 30797 89
all 30798
imp 30799 89
+ 30788 5
= 896 30801
imp 30802 89
all 30803
imp 30804 89
imp 30805 89
imp 30800 30806
imp 30807 89
imp 30808 14778
imp 30796 30809
* 1442 896
s 30811
= 174 30812
imp 30813 89
all 30814
imp 30815 89
* 1 30812
+ 30817 17
= 894 30818
imp 30819 89
all 30820
imp 30821 89
imp 30822 89
imp 30816 30823
imp 30824 89
= 7 30812
imp 30826 89
all 30827
imp 30828 89
+ 30817 5
= 894 30830
imp 30831 89
all 30832
imp 30833 89
imp 30834 89
imp 30829 30835
imp 30836 89
imp 30837 109
imp 30825 30838
all 30839
* 254 894
s 30841
= 174 30842
imp 30843 89
all 30844
imp 30845 89
* 1 30842
+ 30847 17
= 1236 30848
imp 30849 89
all 30850
imp 30851 89
imp 30852 89
imp 30846 30853
imp 30854 89
= 7 30842
imp 30856 89
all 30857
imp 30858 89
+ 30847 5
= 1236 30860
imp 30861 89
all 30862
imp 30863 89
imp 30864 89
imp 30859 30865
imp 30866 89
imp 30867 109
imp 30855 30868
all 30869
all 30870
= 1234 610
imp 30872 89
all 30873
imp 30874 89
imp 30875 89
imp 609 30876
imp 30877 89
= 1234 285
imp 30879 89
all 30880
imp 30881 89
imp 30882 89
imp 282 30883
imp 30884 89
imp 30885 109
imp 30878 30886
all 30887
all 30888
all 30889
spec 764 293 2866
spec 30890 295 30891
spec 30871 283 30892
spec 30840 117 30893
spec 30810 1 30894
mp 30781 30895 2866
mp 30754 30896 2866
subst 30769 117 1 30897 2866
intro 30898
* 6 889
s 30900
= 174 30901
imp 30902 89
all 30903
imp 30904 89
* 1 30901
+ 30906 17
= 896 30907
imp 30908 89
all 30909
imp 30910 89
imp 30911 89
imp 30905 30912
imp 30913 89
subst 19480 283 5 30739 19482
subst 30914 5 283 30915 2866
mp 30754 30899 30916
subst 30738 283 5 30739 30917
mp 30063 2866 30918
intro 30919
mp 30646 30723 30920
intro 30921
dne 30922
intro 30923
intro 30924
gen 30925
gen 30926
mp 30417 30645 30927
intro 30928
intro 30929
mp 30436 2866 2866
intro 30931
intro 30932
mp 30438 2866 30933
intro 30934
dne 30935
mp 30436 30930 30936
intro 30937
mp 30432 2866 2866
intro 30939
intro 30940
mp 30438 2866 30941
intro 30942
dne 30943
mp 30432 30938 30944
intro 30945
mp 30439 30946 2866
mp 30644 2866 30947
intro 30948
gen 30949
mp 30441 30633 30950
intro 30951
dne 30952
mp 30420 2866 30953
intro 30954
gen 30955
mp 30392 30409 30956
intro 30957
dne 30958
mp 30390 2866 30959
intro 30960
gen 30961
mp 30291 30379 30962
intro 30963
dne 30964
intro 30965
= 25 173
imp 30967 89
all 30968
imp 30969 89
imp 191 113
imp 30970 30971
spec 129 198 30586
spec 30972 17 30973
spec 107 1 2866
mp 107 30974 30975
mp 574 30976 2866
mp 417 30966 30977
intro 30978
intro 30979
gen 30980
mp 30315 30378 30981
mp 30294 30302 30982
intro 30983
intro 30984
intro 30985
gen 30986
gen 30987
gen 30988
gen 30989
mp 798 30281 30990
intro 30991
+ 618 5
= 30993 283
imp 30994 89
all 30995
imp 30996 89
imp 30997 89
imp 282 30998
imp 30999 89
+ 618 17
= 31001 283
imp 31002 89
all 31003
imp 31004 89
imp 31005 89
imp 609 31006
imp 31007 89
= 255 28750
imp 31009 89
all 31010
imp 31011 89
* 28750 1
+ 31013 117
= 31014 260
imp 31015 89
all 31016
imp 31017 89
imp 31018 89
imp 31012 31019
imp 31020 89
+ 31013 5
= 31022 260
imp 31023 89
all 31024
imp 31025 89
imp 31026 89
imp 28754 31027
imp 31028 89
imp 31029 1607
imp 31021 31030
* 30454 1
+ 31032 17
= 31033 267
imp 31034 89
all 31035
imp 31036 89
imp 31037 89
imp 30458 31038
imp 31039 89
= 7 30454
imp 31041 89
all 31042
imp 31043 89
+ 31032 5
= 31045 267
imp 31046 89
all 31047
imp 31048 89
imp 31049 89
imp 31044 31050
imp 31051 89
imp 31052 109
imp 31040 31053
all 31054
= 733 295
imp 31056 89
all 31057
imp 31058 89
imp 31059 89
imp 732 31060
imp 31061 89
= 441 295
imp 31063 89
all 31064
imp 31065 89
imp 31066 89
imp 439 31067
imp 31068 89
imp 31069 109
imp 31062 31070
all 31071
all 31072
spec 752 132 2866
spec 31073 454 31074
spec 31055 5 31075
spec 31031 1 31076
imp 28763 31029
* 661 1
+ 31079 5
= 31080 267
imp 31081 89
all 31082
imp 31083 89
imp 31084 89
imp 665 31085
imp 31086 89
imp 674 31087
all 31088
= 295 470
imp 31090 89
all 31091
imp 31092 89
imp 31093 89
imp 459 31094
imp 31095 89
= 461 295
imp 31097 89
all 31098
imp 31099 89
imp 31100 89
imp 459 31101
imp 31102 89
imp 31096 31103
all 31104
all 31105
spec 757 132 2866
spec 31106 117 31107
spec 31089 17 31108
spec 31078 5 31109
mp 617 31110 2866
mp 31008 31077 31111
spec 31078 1 31109
mp 292 31113 2866
mp 31000 31112 31114
intro 31115
intro 31116
gen 31117
gen 31118
gen 31119
gen 31120
gen 31121
mp 765 30992 31122
intro 31123
mp 459 2866 2866
intro 31125
intro 31126
mp 476 2866 31127
intro 31128
dne 31129
mp 459 2866 31130
mp 474 2866 2866
intro 31132
intro 31133
mp 476 2866 31134
intro 31135
dne 31136
spec 31003 1 2866
* 278 5
+ 31139 17
= 31140 1
subst 20494 132 470 2866 20496
= 31140 42
= 618 284
spec 66 455 2866
spec 31144 1 31145
refl 461
law 31147
subst 31143 460 469 31146 31148
subst 31141 470 132 31142 31149
mp 462 31138 31150
intro 31151
mp 31005 2866 31152
intro 31153
gen 31154
mp 473 31137 31155
intro 31156
dne 31157
mp 465 31131 31158
intro 31159
intro 31160
gen 31161
gen 31162
gen 31163
gen 31164
mp 758 31124 31165
intro 31166
imp 719 89
all 31168
= 117 17
+ 714 17
= 715 31171
= 9995 9706
= 132 117
imp 31173 31174
= 9650 13
imp 31176 21921
all 31177
spec 46 117 2866
spec 31178 17 31179
spec 31175 714 31180
* 709 17
+ 31182 132
= 31183 1
* 709 1
+ 31185 117
+ 31182 117
= 31186 31187
imp 417 1607
imp 126 31189
spec 219 5 2866
spec 31190 1 31191
= 255 709
imp 31193 89
all 31194
imp 31195 89
= 708 938
imp 31197 89
all 31198
imp 31199 89
+ 5288 117
= 31201 260
+ 31185 132
= 31203 260
imp 31204 209
imp 31202 31205
imp 31200 31206
= 956 940
imp 31208 89
all 31209
imp 31210 89
+ 29929 132
= 31212 267
* 938 1
+ 31214 283
= 31215 267
imp 31216 209
imp 31213 31217
imp 31211 31218
all 31219
= 939 1442
imp 31221 89
all 31222
imp 31223 89
+ 957 283
= 31225 295
* 940 1
+ 31227 17
= 31228 295
imp 31229 209
imp 31226 31230
imp 31224 31231
all 31232
all 31233
= 708 1278
imp 31235 89
all 31236
imp 31237 89
+ 26994 117
= 31239 293
* 1442 1
+ 31241 17
= 31242 293
imp 31243 209
imp 31240 31244
imp 31238 31245
all 31246
all 31247
all 31248
= 715 889
= 718 889
imp 31251 209
imp 31250 31252
imp 713 31253
all 31254
all 31255
all 31256
all 31257
spec 727 283 2866
spec 31258 132 31259
spec 31249 17 31260
spec 31234 117 31261
spec 31220 1 31262
spec 31207 5 31263
mp 31196 31264 2866
mp 719 31265 2866
mp 716 31266 2866
mp 113 31192 31267
= 956 938
imp 31269 89
all 31270
imp 31271 89
= 31183 260
= 31186 260
imp 31274 417
imp 31273 31275
imp 31272 31276
= 939 940
imp 31278 89
all 31279
imp 31280 89
+ 29929 283
= 31282 267
+ 31214 132
= 31284 267
imp 31285 209
imp 31283 31286
imp 31281 31287
all 31288
= 1459 1442
imp 31290 89
all 31291
imp 31292 89
+ 957 260
= 31294 295
imp 31295 31230
imp 31293 31296
all 31297
all 31298
spec 31249 117 31260
spec 31299 17 31300
spec 31289 5 31301
spec 31277 1 31302
mp 713 31303 2866
mp 716 31304 2866
mp 719 31305 2866
mp 209 31268 31306
subst 12278 5 1 31307 13337
subst 13343 1 5 31308 13351
refl 31171
law 31310
subst 31188 5 1 31309 31311
= 1 31201
refl 718
law 31314
subst 31313 718 283 2866 31315
subst 26535 718 31171 31312 31316
subst 31184 283 31171 31317 2866
mp 31172 31181 31318
mp 31170 2866 31319
intro 31320
gen 31321
mp 31169 2866 31322
intro 31323
dne 31324
mp 37 2866 31325
intro 31326
gen 31327
mp 736 2866 31328
intro 31329
dne 31330
intro 31331
mp 744 2866 2866
intro 31333
intro 31334
mp 746 2866 31335
intro 31336
dne 31337
mp 744 31332 31338
intro 31339
mp 439 2866 2866
intro 31341
intro 31342
mp 746 2866 31343
intro 31344
dne 31345
mp 439 31340 31346
intro 31347
mp 747 31348 2866
intro 31349
mp 737 2866 2866
intro 31351
intro 31352
mp 739 2866 31353
intro 31354
dne 31355
mp 737 31350 31356
intro 31357
mp 732 2866 2866
intro 31359
intro 31360
mp 739 2866 31361
intro 31362
dne 31363
mp 732 31358 31364
intro 31365
mp 740 31366 2866
intro 31367
intro 31368
gen 31369
gen 31370
gen 31371
gen 31372
mp 753 31167 31373
intro 31374
s 31183
+ 31376 1
= 31377 31183
imp 31378 89
all 31379
imp 31380 89
spec 186 715 2866
+ 31201 1
= 31383 31183
imp 31384 89
all 31385
imp 31386 89
= 31377 31201
imp 31388 89
all 31389
imp 31390 89
* 938 117
+ 31392 283
s 31393
+ 31394 1
* 938 17
+ 31396 132
= 31395 31397
imp 31398 89
all 31399
imp 31400 89
+ 31397 1
= 31402 5
imp 31403 89
all 31404
imp 31405 89
= 31395 5
imp 31407 89
all 31408
imp 31409 89
imp 31406 31410
imp 31401 31411
* 940 132
+ 31413 260
s 31414
+ 31415 1
= 31416 17
imp 31417 89
all 31418
imp 31419 89
= 31416 5
imp 31421 89
all 31422
imp 31423 89
imp 113 31424
imp 31420 31425
all 31426
s 715
spec 130 31428 2866
spec 31427 718 31429
spec 31412 715 31430
+ 31182 709
+ 31432 1
= 31433 31201
imp 31434 89
all 31435
imp 31436 89
= 31377 31432
imp 31438 89
all 31439
imp 31440 89
+ 31392 938
= 31395 31442
imp 31443 89
all 31444
imp 31445 89
+ 31442 1
= 31447 5
imp 31448 89
all 31449
imp 31450 89
imp 31451 31410
imp 31446 31452
+ 714 707
spec 31427 31454 31429
spec 31453 718 31455
+ 31182 707
+ 31457 1
= 31458 31432
imp 31459 89
all 31460
imp 31461 89
= 31377 31457
imp 31463 89
all 31464
imp 31465 89
+ 31392 709
= 31395 31467
imp 31468 89
all 31469
imp 31470 89
+ 31467 1
= 31472 5
imp 31473 89
all 31474
imp 31475 89
imp 31476 31410
imp 31471 31477
+ 714 254
spec 31427 31479 31429
spec 31478 31454 31480
= 31428 31479
= 31376 1
imp 31483 31410
spec 115 31428 2866
spec 31484 31479 31485
= 1 31457
addS 714 117
law 31488
refl 31479
law 31490
subst 31487 31479 31428 31489 31491
mp 31482 31486 31492
mp 31466 31481 31493
+ 31182 1
= 31495 31182
imp 31496 89
all 31497
imp 31498 89
+ 31392 1
= 31500 31392
imp 31501 89
all 31502
imp 31503 89
+ 31392 5
= 31472 31505
imp 31506 89
all 31507
imp 31508 89
imp 25959 31509
imp 31504 31510
+ 31413 1
= 31512 31413
imp 31513 89
all 31514
imp 31515 89
+ 31413 17
+ 31517 1
+ 31413 5
= 31518 31519
imp 31520 89
all 31521
imp 31522 89
imp 113 31523
imp 31516 31524
all 31525
* 1442 283
+ 31527 1
= 31528 117
imp 31529 89
all 31530
imp 31531 89
+ 31527 17
+ 31533 1
= 31534 140
imp 31535 89
all 31536
imp 31537 89
imp 113 31538
imp 31532 31539
all 31540
all 31541
spec 149 714 2866
spec 31542 714 31543
spec 31526 254 31544
spec 31511 707 31545
spec 97 714 2866
mp 31499 31546 31547
mp 713 31548 2866
mp 31462 31494 31549
mp 31441 31456 31550
+ 5288 1
= 31552 31201
imp 31553 89
all 31554
imp 31555 89
= 31433 5288
imp 31557 89
all 31558
imp 31559 89
= 31447 31396
imp 31561 89
all 31562
imp 31563 89
+ 31396 1
= 31565 5
imp 31566 89
all 31567
imp 31568 89
imp 31569 31451
imp 31564 31570
+ 31413 940
+ 31572 1
= 31573 17
imp 31574 89
all 31575
imp 31576 89
= 31573 5
imp 31578 89
all 31579
imp 31580 89
imp 113 31581
imp 31577 31582
all 31583
spec 130 31454 2866
spec 31584 717 31585
spec 31571 718 31586
* 709 173
+ 31588 1
= 31589 5288
imp 31590 89
all 31591
imp 31592 89
= 31433 31588
imp 31594 89
all 31595
imp 31596 89
* 938 254
= 31447 31598
imp 31599 89
all 31600
imp 31601 89
+ 31598 1
= 31603 5
imp 31604 89
all 31605
imp 31606 89
imp 31607 31451
imp 31602 31608
* 707 6
spec 31584 31610 31585
spec 31609 717 31611
= 31454 31610
= 31432 1
imp 31614 31451
spec 115 31454 2866
spec 31615 31610 31616
= 1 31588
mulS 707 5
law 31619
refl 31610
law 31621
subst 31618 31610 31454 31620 31622
mp 31613 31617 31623
mp 31597 31612 31624
= 956 709
imp 31626 89
all 31627
imp 31628 89
= 939 938
imp 31630 89
all 31631
imp 31632 89
= 31603 29929
imp 31634 89
all 31635
imp 31636 89
imp 30352 31637
imp 31633 31638
= 1459 940
imp 31640 89
all 31641
imp 31642 89
* 940 17
+ 31644 1
= 31645 957
imp 31646 89
all 31647
imp 31648 89
imp 113 31649
imp 31643 31650
all 31651
= 1443 117
imp 31653 89
all 31654
imp 31655 89
* 1442 17
+ 31657 1
= 31658 153
imp 31659 89
all 31660
imp 31661 89
imp 113 31662
imp 31656 31663
all 31664
all 31665
spec 162 707 2866
spec 31666 707 31667
spec 31652 6 31668
spec 31639 1 31669
spec 97 707 2866
mp 31629 31670 31671
mp 191 31672 2866
mp 31593 31625 31673
mp 31560 31587 31674
= 718 718
spec 31554 17 2866
mp 31676 31677 31315
intro 31678
mp 31556 31675 31679
mp 31437 31551 31680
mp 31391 31431 31681
= 718 715
= 31201 1
imp 31684 31406
spec 115 718 2866
spec 31685 715 31686
= 1 31183
refl 715
law 31689
subst 31688 715 283 2866 31690
subst 31684 283 715 31691 2866
mp 31683 31687 31692
mp 31387 31682 31693
mp 31381 31382 31694
intro 31695
imp 209 89
spec 705 1 2866
spec 704 5 31698
mp 31697 31699 2866
mp 191 31696 31700
intro 31701
dne 31702
intro 31703
intro 31704
intro 31705
gen 31706
gen 31707
gen 31708
gen 31709
gen 31710
gen 31711
mp 728 31375 31712
intro 31713
imp 13343 89
spec 215 1 2866
spec 214 5 31716
mp 209 31717 14910
imp 1607 126
spec 115 5 2866
spec 31719 1 31720
subst 13343 1 5 2866 13351
mp 109 31721 31722
mp 113 2866 31723
intro 31724
mp 31715 31718 31725
intro 31726
gen 31727
gen 31728
mp 706 31714 31729
intro 31730
+ 5 469
= 31732 132
spec 30581 469 2866
* 5 278
+ 17 31735
= 31736 1
spec 12215 469 12216
subst 31737 470 132 31142 31738
mp 31733 31734 31739
intro 31740
mp 30583 2866 31741
intro 31742
gen 31743
mp 473 31137 31744
intro 31745
dne 31746
intro 31747
gen 31748
gen 31749
gen 31750
gen 31751
mp 703 31731 31752
intro 31753
= 7 132
imp 31755 89
all 31756
imp 31757 89
* 29382 1
* 28750 17
s 31760
= 31759 31761
imp 31762 89
all 31763
imp 31764 89
imp 31758 31765
all 31766
imp 31767 89
all 31768
imp 209 519
imp 382 31770
all 31771
* 6 260
s 31773
* 31774 1
* 262 17
s 31776
= 31775 31777
imp 31778 89
all 31779
imp 31780 89
imp 574 31781
all 31782
imp 31783 89
all 31784
imp 31785 89
imp 31772 31786
imp 511 31787
spec 591 17 2866
spec 31788 5 31789
mp 641 31790 2866
mp 648 31791 2866
+ 28755 117
= 5 31793
imp 31794 89
all 31795
imp 31796 89
imp 31797 89
imp 31012 31798
imp 31799 89
imp 831 30063
imp 816 31801
all 31802
all 31803
imp 31804 89
imp 31800 31805
imp 31806 89
imp 31807 89
all 31808
imp 31809 89
s 31139
* 277 283
+ 31812 17
* 31811 31813
+ 283 31814
= 31815 610
imp 31816 89
all 31817
imp 31818 89
imp 31819 89
imp 609 31820
imp 31821 89
* 30454 117
s 31823
* 30453 267
+ 31825 132
* 31824 31826
+ 267 31827
= 31828 667
imp 31829 89
all 31830
imp 31831 89
imp 31832 89
imp 665 31833
imp 31834 89
imp 674 31835
imp 659 31836
all 31837
all 31838
imp 31839 89
imp 31822 31840
imp 31841 89
s 460
* 454 132
+ 31844 5
* 31843 31845
+ 132 31846
spec 31808 31847 2866
= 25 277
imp 31849 89
all 31850
imp 31851 89
imp 126 30714
spec 180 5 2866
spec 31853 454 31854
= 133 277
imp 31856 89
all 31857
imp 31858 89
= 25 132
imp 31860 89
all 31861
imp 31862 89
= 118 283
imp 31864 89
all 31865
imp 31866 89
imp 14757 126
imp 31867 31868
= 133 17
imp 31870 89
all 31871
imp 31872 89
imp 113 769
imp 31873 31874
all 31875
spec 130 5 2866
spec 31876 117 31877
spec 31869 454 31878
mp 31863 31879 2866
+ 17152 1
= 31881 277
imp 31882 89
all 31883
imp 31884 89
= 133 17152
imp 31886 89
all 31887
imp 31888 89
= 9649 12197
imp 31890 89
all 31891
imp 31892 89
+ 12197 1
= 31894 5
imp 31895 89
all 31896
imp 31897 89
imp 31898 14757
imp 31893 31899
= 5782 17
imp 31901 89
all 31902
imp 31903 89
imp 113 29852
imp 31904 31905
all 31906
spec 130 117 2866
spec 31907 223 31908
spec 31900 454 31909
= 117 223
spec 14779 223 14780
= 1 17152
refl 223
law 31914
subst 31913 223 117 17399 31915
mp 31911 31912 31916
mp 31889 31910 31917
= 133 132
imp 31919 89
all 31920
imp 31921 89
= 238 254
imp 31923 89
all 31924
imp 31925 89
= 238 707
imp 31927 89
all 31928
imp 31929 89
= 31894 714
imp 31931 89
all 31932
imp 31933 89
imp 14757 31934
imp 31930 31935
= 238 709
imp 31937 89
all 31938
imp 31939 89
+ 17474 1
= 31941 5288
imp 31942 89
all 31943
imp 31944 89
imp 113 31945
imp 31940 31946
all 31947
= 31941 153
imp 31949 89
all 31950
imp 31951 89
imp 113 31952
imp 641 31953
all 31954
all 31955
spec 162 51 2866
spec 31956 173 31957
spec 31948 117 31958
spec 31936 117 31959
spec 373 17 2866
mp 31926 31960 31961
spec 97 117 2866
mp 31922 31962 31963
mp 31885 31918 31964
mp 31859 31880 31965
mp 31852 31855 31966
mp 609 2866 31967
* 1 31845
+ 31969 132
* 31970 455
+ 31971 5
= 31847 31972
spec 31817 31970 2866
s 618
* 31975 31813
+ 283 31976
* 1 31813
+ 31978 283
* 31979 278
+ 31980 17
= 31977 31981
s 31013
* 28749 260
+ 31984 5
* 31983 31985
+ 260 31986
* 1 31985
+ 31988 260
* 31989 28750
+ 31990 5
= 31987 31991
all 31992
s 31032
* 30453 17
+ 31995 5
* 31994 31996
+ 17 31997
* 1 31996
+ 31999 17
* 32000 30454
+ 32001 5
= 31998 32002
all 32003
all 32004
spec 604 454 2866
spec 32005 132 32006
spec 31993 5 32007
spec 31982 1 32008
mp 31973 31974 32009
intro 32010
mp 31819 31968 32011
intro 32012
mp 31822 2866 32013
= 31079 31827
imp 32015 89
all 32016
imp 32017 89
* 28079 1
= 32019 5
imp 32020 89
all 32021
imp 32022 89
= 19378 28085
imp 32024 89
all 32025
imp 32026 89
imp 32027 89
imp 28083 32028
imp 32029 89
imp 32023 32030
imp 28092 32031
+ 31984 117
* 31761 32033
= 174 29635
imp 32035 89
all 32036
imp 32037 89
+ 29640 17
= 293 32039
imp 32040 89
all 32041
imp 32042 89
imp 32043 89
imp 32038 32044
imp 32045 89
* 29635 1
= 32047 5
imp 32048 89
all 32049
imp 32050 89
+ 293 5
= 32052 32039
imp 32053 89
all 32054
imp 32055 89
imp 32056 89
imp 32038 32057
imp 32058 89
imp 32051 32059
imp 32046 32060
all 32061
* 25506 1
= 32063 5
imp 32064 89
all 32065
imp 32066 89
= 5420 25512
imp 32068 89
all 32069
imp 32070 89
imp 32071 89
imp 25510 32072
imp 32073 89
imp 32067 32074
imp 25519 32075
all 32076
all 32077
= 8776 610
imp 32079 89
all 32080
imp 32081 89
imp 32082 89
imp 609 32083
imp 32084 89
imp 622 32085
imp 29103 32086
all 32087
all 32088
all 32089
spec 636 260 2866
spec 32090 283 32091
spec 32078 5 32092
spec 32062 1 32093
spec 32032 32034 32094
mp 674 32095 2866
= 31079 31824
imp 32097 89
all 32098
imp 32099 89
* 938 267
s 32101
* 32102 132
s 32103
= 32019 32104
imp 32105 89
all 32106
imp 32107 89
* 32104 5
= 32019 32109
imp 32110 89
all 32111
imp 32112 89
imp 32108 32113
= 32047 17
imp 32115 89
all 32116
imp 32117 89
= 32047 69
imp 32119 89
all 32120
imp 32121 89
imp 32118 32122
all 32123
spec 402 29382 2866
spec 32124 31761 32125
spec 32114 32033 32126
= 7 260
imp 32128 89
all 32129
imp 32130 89
* 29168 1
= 32132 32104
imp 32133 89
all 32134
imp 32135 89
imp 32131 32136
spec 32137 5 2866
mp 659 32138 2866
mp 32100 32127 32139
mp 32018 32096 32140
intro 32141
intro 32142
gen 32143
gen 32144
mp 31839 32014 32145
intro 32146
mp 31842 31848 32147
intro 32148
mp 31810 2866 32149
intro 32150
gen 32151
mp 31769 31792 32152
intro 32153
dne 32154
intro 32155
intro 32156
intro 32157
gen 32158
gen 32159
gen 32160
gen 32161
mp 698 31754 32162
intro 32163
mp 609 2866 2866
intro 32165
intro 32166
mp 616 2866 32167
intro 32168
dne 32169
mp 609 2866 32170
mp 614 2866 2866
intro 32172
intro 32173
mp 616 2866 32174
intro 32175
dne 32176
= 3124 31793
imp 32178 89
all 32179
imp 32180 89
= 31013 17
imp 32182 89
all 32183
+ 30459 132
= 3115 32185
imp 32186 89
all 32187
imp 32188 89
* 8 28750
+ 32190 117
= 3124 32191
spec 32187 8 2866
* 18 30454
+ 32194 132
= 9706 32195
* 5 28750
+ 32197 117
subst 19830 260 32198 2866 19832
* 17 30454
+ 32200 132
+ 32201 1
= 32202 32195
* 30454 5
= 1 32204
refl 31013
law 32206
subst 32205 31013 17 2866 32207
subst 14651 17 31013 32208 14653
+ 32201 32204
= 32210 1
* 1 13447
* 5 13447
+ 10165 117
+ 32213 32214
+ 5 32215
+ 10090 32216
+ 32212 32217
+ 1 32218
= 1 32195
= 32195 1
+ 32213 10165
+ 5 32222
+ 10090 32223
+ 32212 32224
+ 1 32225
+ 32226 117
* 5 16466
* 17 16466
+ 32229 10169
+ 17 32230
+ 1333 32231
+ 32228 32232
+ 5 32233
+ 32234 132
= 32235 1
+ 32225 117
+ 1 32237
+ 32233 132
+ 5 32239
= 32240 8
= 32239 1
+ 32224 117
+ 32212 32243
+ 32232 132
+ 32228 32245
+ 32228 1
= 32246 32247
= 32245 1
+ 32223 117
+ 10090 32250
+ 32231 132
+ 1333 32252
= 32253 10098
= 32252 1
+ 32222 117
+ 5 32256
+ 32230 132
+ 17 32258
= 32259 25
+ 32230 1
+ 32229 10174
= 32261 32262
* 260 267
* 117 32264
+ 32265 5
+ 32266 1
+ 32265 8
= 32267 32268
all 32269
spec 23 32213 2866
spec 32270 10165 32271
spec 32263 117 32272
refl 32257
law 32274
subst 32260 32256 32215 32273 32275
+ 32231 1
+ 17 32261
= 32277 32278
+ 117 8
= 164 32280
all 32281
spec 23 5 2866
spec 32282 32222 32283
spec 32279 117 32284
subst 32255 32257 32216 32276 32285
refl 32251
law 32287
subst 32254 32250 32216 32286 32288
+ 32232 1
+ 1333 32277
= 32290 32291
+ 9629 5
+ 32293 1
+ 9629 8
= 32294 32295
all 32296
spec 23 10090 2866
spec 32297 32223 32298
spec 32292 117 32299
subst 32249 32251 32217 32289 32300
refl 32244
law 32302
subst 32248 32243 32217 32301 32303
+ 32233 1
+ 32228 32290
= 32305 32306
* 17 32264
+ 32308 5
+ 32309 1
+ 32308 8
= 32310 32311
all 32312
spec 23 32212 2866
spec 32313 32224 32314
spec 32307 117 32315
subst 32242 32244 32218 32304 32316
refl 32238
law 32318
subst 32241 32237 32218 32317 32319
+ 32234 1
+ 5 32305
= 32321 32322
spec 23 1 2866
spec 22 32225 32324
spec 32323 117 32325
subst 32236 32238 32219 32320 32326
= 32195 9995
= 32194 1
+ 13447 283
+ 51 32330
* 13 32331
+ 5 17
+ 16466 260
+ 51 32334
* 32333 32335
= 32336 1
+ 32212 10090
+ 1 32338
+ 32339 32223
+ 32228 1333
+ 5 32341
+ 32342 32231
= 32343 1
+ 32338 32223
+ 1 32345
+ 32341 32231
+ 5 32347
= 32348 8
+ 32341 1
+ 32228 10098
= 32350 32351
spec 32313 10090 32314
spec 32352 32223 32353
refl 32346
law 32355
subst 32349 32345 32225 32354 32356
+ 32342 1
+ 5 32350
= 32358 32359
spec 22 32338 32324
spec 32360 32223 32361
subst 32344 32346 32226 32357 32362
* 1 32331
* 5 32331
+ 32364 32365
* 5 32335
* 17 32335
+ 32367 32368
= 32369 1
+ 32339 32365
+ 32342 32368
= 32372 32358
= 32368 1
* 5 51
* 5 32330
+ 32375 32376
* 17 32334
+ 24489 32378
= 32379 1
+ 5 32376
+ 17 32378
= 32382 25
+ 16466 1
* 17 32384
+ 32229 70
= 32385 32386
spec 23678 13447 23679
spec 32387 283 32388
refl 32381
law 32390
subst 32383 32376 32222 32389 32391
+ 1 32378
= 32379 32393
spec 53 5 2866
refl 32377
law 32396
subst 32394 32375 5 32395 32397
subst 32380 32381 32223 32392 32398
* 17 238
+ 24489 70
= 32400 32401
spec 23678 51 23679
spec 32402 32330 32403
subst 32374 32377 32223 32399 32404
refl 32371
law 32406
subst 32373 32365 32223 32405 32407
+ 1 32368
= 32369 32409
= 32367 1
* 1 32330
+ 52 32412
* 5 32334
+ 32375 32414
= 32415 1
+ 1 32412
+ 5 32414
= 32418 8
* 5 32384
+ 32228 59
= 32420 32421
spec 74 1 2866
spec 73 13447 32423
spec 32422 283 32424
refl 32417
law 32426
subst 32419 32412 32338 32425 32427
+ 1 32414
= 32415 32429
spec 53 1 2866
refl 32413
law 32432
subst 32430 52 1 32431 32433
subst 32416 32417 32339 32428 32434
* 5 238
+ 32375 59
= 32436 32437
spec 73 51 32423
spec 32438 32330 32439
subst 32411 32413 32339 32435 32440
refl 32366
law 32442
subst 32410 32364 32339 32441 32443
subst 32370 32371 32340 32408 32444
* 32333 1
+ 59 70
= 32446 32447
spec 80 1 2866
spec 79 5 32449
spec 32448 32331 32450
subst 32337 32366 32340 32445 32451
subst 32337 32340 32226 32363 32452
* 13 28750
* 32333 30454
= 32455 32446
= 30454 1
+ 32330 51
+ 32334 51
= 32459 1
+ 51 283
+ 13447 32461
+ 16466 238
+ 51 32384
= 32463 32464
+ 32264 8
+ 32264 1
+ 5 32467
= 32466 32468
all 32469
spec 34 13447 2866
spec 32470 51 32471
spec 32465 283 32472
+ 13447 1787
+ 16466 1393
= 32475 32384
spec 5784 51 5785
refl 32474
law 32478
subst 32476 1787 32461 32477 32479
+ 32334 1
+ 16466 5782
= 32481 32482
+ 32264 5
+ 32484 1
= 32485 32466
all 32486
spec 23 13447 2866
spec 32487 283 32488
spec 32483 51 32489
subst 32460 32474 32462 32480 32490
subst 32460 32462 32331 32473 32491
s 32330
= 1 32459
+ 32330 0
s 32495
+ 32334 0
s 32497
= 32498 198
add0 32330
law 32500
refl 32496
law 32502
subst 32499 32495 32330 32501 32503
addS 32330 0
law 32505
subst 32460 32496 32493 32504 32506
refl 32458
law 32508
subst 32494 32458 32493 32507 32509
= 30454 198
= 30453 1
+ 51 132
* 32513 283
* 32461 260
= 32515 1
+ 283 13447
spec 5784 13447 5785
+ 12197 13447
+ 12199 16466
+ 1 16466
= 32520 32521
refl 32519
law 32523
subst 32522 12197 283 12203 32524
* 32461 1
+ 55 1334
= 32526 32527
spec 5485 132 5486
spec 32528 283 32529
subst 32516 32519 32517 32525 32530
subst 32516 32517 32330 32518 32531
= 30453 1337
= 709 1
+ 132 51
spec 9651 51 9652
= 1 1787
= 1787 1
+ 132 0
s 32539
s 17980
= 32541 198
add0 132
law 32543
refl 32540
law 32545
subst 32542 32539 132 32544 32546
addS 132 0
law 32548
subst 32538 32540 707 32547 32549
refl 32535
law 32551
subst 32537 32535 707 32550 32552
subst 32534 32535 32513 32536 32553
refl 28749
law 32555
subst 32533 707 32513 32554 32556
subst 32512 32514 32330 32532 32557
refl 28750
law 32559
subst 32511 28749 32330 32558 32560
subst 32457 32493 32458 32510 32561
subst 32457 32458 32331 32492 32562
refl 32454
law 32564
subst 32456 28750 32331 32563 32565
= 32194 30459
spec 12215 1 12216
refl 32190
law 32569
subst 32567 8 13 32568 32570
subst 32329 32454 32332 32566 32571
subst 32329 32332 32226 32453 32572
refl 32191
law 32574
subst 32328 32190 32226 32573 32575
subst 32221 32227 32219 32327 32576
subst 32220 32191 32219 32577 32575
+ 32216 32339
+ 10169 132
+ 32229 32580
+ 17 32581
+ 32582 32342
= 32583 1
+ 10090 32215
+ 32212 32585
+ 1 32586
+ 5 32587
+ 1333 32581
+ 32228 32589
+ 5 32590
+ 17 32591
= 32592 1
+ 5 32586
+ 1 32594
+ 17 32590
+ 5 32596
= 32597 8
= 32596 1
+ 5 32585
+ 32212 32600
+ 17 32589
+ 32228 32602
= 32603 32247
+ 17 10098
+ 1333 25
= 32605 32606
+ 5 118
= 32280 32608
all 32609
spec 34 5 2866
spec 32610 10090 32611
spec 32607 32215 32612
refl 32601
law 32614
subst 32604 32600 32217 32613 32615
+ 17 32247
+ 32228 25
= 32617 32618
spec 32610 32212 32611
spec 32619 32585 32620
subst 32599 32601 32218 32616 32621
refl 32595
law 32623
subst 32598 32594 32218 32622 32624
spec 32610 1 32611
spec 32 32586 32626
subst 32593 32595 32219 32625 32627
+ 32215 32339
+ 5 32629
+ 32581 32342
+ 17 32631
= 32632 25
= 32631 1
+ 10090 32214
+ 32212 32635
+ 1 32636
+ 32213 32637
+ 1333 32580
+ 32228 32639
+ 5 32640
+ 32229 32641
= 32642 1
+ 32213 32636
+ 1 32644
+ 32229 32640
+ 5 32646
= 32647 8
= 32646 1
+ 32213 32635
+ 32212 32650
+ 32229 32639
+ 32228 32652
= 32653 32247
+ 32229 10098
+ 32229 1
+ 1333 32656
= 32655 32657
+ 32265 1
+ 5 32659
= 32268 32660
all 32661
spec 34 32213 2866
spec 32662 10090 32663
spec 32658 32214 32664
refl 32651
law 32666
subst 32654 32650 32585 32665 32667
+ 32229 32247
+ 32228 32656
= 32669 32670
spec 32662 32212 32663
spec 32671 32635 32672
subst 32649 32651 32586 32668 32673
refl 32645
law 32675
subst 32648 32644 32586 32674 32676
+ 32229 8
+ 5 32656
= 32678 32679
spec 32662 1 32663
spec 32680 32636 32681
subst 32643 32645 32587 32677 32682
+ 32214 32339
+ 32213 32684
+ 32580 32342
+ 32229 32686
= 32687 32656
= 32686 1
+ 32212 10096
+ 1 32690
+ 10165 32691
+ 1333 132
+ 32228 32693
+ 5 32694
+ 10169 32695
= 32696 1
+ 10165 32690
+ 1 32698
+ 10169 32694
+ 5 32700
= 32701 8
= 32700 1
+ 10165 10096
+ 32212 32704
+ 10169 32693
+ 32228 32706
= 32707 32247
+ 10169 10098
+ 1333 10174
= 32709 32710
spec 15749 10090 15750
spec 32711 117 32712
refl 32705
law 32714
subst 32708 32704 32635 32713 32715
+ 10169 32247
+ 32228 10174
= 32717 32718
spec 15749 32212 15750
spec 32719 10096 32720
subst 32703 32705 32636 32716 32721
refl 32699
law 32723
subst 32702 32698 32636 32722 32724
+ 10169 8
+ 5 10174
= 32726 32727
spec 15749 1 15750
spec 32728 32690 32729
subst 32697 32699 32637 32725 32730
+ 117 32339
+ 10165 32732
+ 132 32342
+ 10169 32734
= 32735 10174
= 32734 1
+ 117 32338
+ 1 32738
+ 132 32341
+ 5 32740
= 32741 8
= 32740 1
+ 32212 10111
+ 32228 10131
= 32745 32247
refl 32744
law 32747
subst 32746 10111 10096 10112 32748
+ 132 32247
+ 32228 133
= 32750 32751
+ 283 8
+ 5 9649
= 32753 32754
all 32755
spec 34 117 2866
spec 32756 32212 32757
spec 32752 10090 32758
subst 32743 32744 32690 32749 32759
refl 32739
law 32761
subst 32742 32738 32690 32760 32762
spec 32756 1 32757
spec 10104 32338 32764
subst 32737 32739 32691 32763 32765
refl 32733
law 32767
subst 32736 32732 32691 32766 32768
+ 32580 1
+ 10169 133
= 32770 32771
spec 15768 117 15769
spec 32772 32339 32773
subst 32689 32733 32692 32769 32774
subst 32689 32692 32637 32731 32775
refl 32685
law 32777
subst 32688 32684 32637 32776 32778
+ 32581 1
+ 32229 32770
= 32780 32781
spec 32270 32214 32271
spec 32782 32339 32783
subst 32634 32685 32638 32779 32784
subst 32634 32638 32587 32683 32785
refl 32630
law 32787
subst 32633 32629 32587 32786 32788
+ 32582 1
+ 17 32780
= 32790 32791
spec 32282 32215 32283
spec 32792 32339 32793
subst 32584 32630 32588 32789 32794
subst 32584 32588 32219 32628 32795
+ 32216 31013
+ 32582 32204
= 32798 32790
= 32204 1
* 32331 1
* 32335 5
= 32802 1
* 32330 1
+ 55 32804
* 32334 5
+ 239 32806
= 32807 1
+ 1 32804
+ 5 32806
= 32810 8
= 32806 1
+ 13448 1334
* 16466 5
+ 32814 9507
= 32815 1
+ 32212 1334
+ 32228 9507
= 32818 32247
refl 32817
law 32820
subst 32819 1334 10090 10116 32821
= 32815 10155
= 32814 1
* 132 10090
* 283 1333
= 32826 1
* 12273 283
* 10165 1
* 5 1334
= 32829 32830
spec 85 132 10495
spec 32831 283 32832
* 1523 283
* 2460 260
= 32835 1337
spec 13456 1 13457
refl 32834
law 32838
subst 32836 1523 12273 32837 32839
= 1 32835
spec 13469 1 13470
spec 13423 283 32842
subst 32841 32834 32825 32843 32839
subst 32827 32834 32828 32840 32844
subst 32827 32828 32212 32833 32845
* 283 9507
= 32847 1334
refl 13449
law 32849
subst 32848 1334 10090 10116 32850
* 16466 1
* 283 9509
= 32852 32853
spec 13469 283 13470
spec 32854 1 32855
subst 32824 13449 32825 32851 32856
subst 32824 32825 32212 32846 32857
refl 32813
law 32859
subst 32823 13448 32212 32858 32860
subst 32816 32817 32338 32822 32861
* 32334 1
+ 32852 9509
= 32863 32864
* 32484 1
* 32264 1
+ 32867 59
= 32866 32868
all 32869
spec 80 13447 2866
spec 32870 283 32871
spec 32865 1 32872
subst 32812 32813 32338 32862 32873
refl 32809
law 32875
subst 32811 32804 32338 32874 32876
+ 1 32806
= 32807 32878
spec 56 1 2866
refl 32805
law 32881
subst 32879 55 1 32880 32882
subst 32808 32809 32339 32877 32883
* 32335 1
+ 55 32863
= 32885 32886
spec 5485 32330 5486
spec 32887 1 32888
subst 32803 32805 32339 32884 32889
= 32204 64
subst 32891 28750 32331 32563 32207
subst 32800 32801 32339 32890 32892
refl 32797
law 32894
subst 32799 31013 32339 32893 32895
+ 1 32204
= 32210 32897
= 32201 1
= 32201 9995
= 32200 1
= 32200 70
refl 32197
law 32903
subst 32902 28750 32331 32563 32904
subst 32901 32365 32223 32405 32905
refl 32198
law 32907
subst 32900 32197 32223 32906 32908
subst 32899 32250 32216 32286 32909
+ 32198 31013
refl 32911
law 32912
subst 32898 32198 32216 32910 32913
subst 32211 32797 32579 32896 32914
subst 32211 32579 32219 32796 32915
subst 32211 32219 32191 32578 32916
subst 32203 31013 17 32209 32917
subst 32196 32198 260 32199 32918
mp 32192 32193 32919
intro 32920
mp 32189 2866 32921
intro 32922
gen 32923
mp 32184 2866 32924
intro 32925
dne 32926
mp 32181 2866 32927
intro 32928
gen 32929
mp 613 32177 32930
intro 32931
dne 32932
mp 627 32171 32933
intro 32934
intro 32935
intro 32936
gen 32937
gen 32938
gen 32939
gen 32940
gen 32941
mp 637 32164 32942
intro 32943
+ 12280 17
* 799 32945
+ 117 32946
= 32947 1
+ 17 13952
+ 5 32949
+ 23289 32950
+ 23973 32951
+ 23416 32952
+ 64 32953
* 5 32945
+ 32955 117
* 32956 707
+ 32957 17
= 1 32958
= 32958 1
+ 23289 32949
+ 23973 32961
+ 23416 32962
+ 64 32963
+ 32964 5
+ 117 13445
+ 23304 32966
+ 23975 32967
+ 23423 32968
+ 2324 32969
+ 32970 17
= 32971 1
+ 32963 5
+ 64 32973
+ 32969 17
+ 2324 32975
+ 2324 1
= 32976 32977
= 32975 1
+ 32962 5
+ 23416 32980
+ 32968 17
+ 23423 32982
= 32983 23530
= 32982 1
+ 32961 5
+ 23973 32986
+ 32967 17
+ 23975 32988
+ 23975 1
= 32989 32990
= 32988 1
+ 32949 5
+ 23289 32993
+ 32966 17
+ 23304 32995
+ 23304 1
= 32996 32997
= 32995 1
+ 5 13952
+ 17 33000
+ 117 25
+ 17 118
= 33002 33003
spec 10105 5 10106
spec 33004 13952 33005
+ 13952 5
+ 17 33007
+ 13445 17
+ 117 33009
= 33010 118
= 17453 17438
spec 15 13952 2866
spec 33012 5 33013
refl 33008
law 33015
subst 33011 33007 33000 33014 33016
+ 32966 1
+ 117 17453
= 33018 33019
spec 10143 13952 10144
spec 33020 5 33021
subst 32999 33008 33001 33017 33022
subst 32999 33001 32950 33006 33023
refl 32994
law 33025
subst 32998 32993 32950 33024 33026
+ 32967 1
+ 23304 33018
= 33028 33029
+ 23321 5
+ 33031 1
+ 23321 8
= 33032 33033
all 33034
spec 23 23289 2866
spec 33035 32949 33036
spec 33030 5 33037
subst 32992 32994 32951 33027 33038
refl 32987
law 33040
subst 32991 32986 32951 33039 33041
+ 32968 1
+ 23975 33028
= 33043 33044
* 17 13447
+ 33046 5
+ 33047 1
+ 33046 8
= 33048 33049
all 33050
spec 23 23973 2866
spec 33051 32961 33052
spec 33045 5 33053
subst 32985 32987 32952 33042 33054
refl 32981
law 33056
subst 32984 32980 32952 33055 33057
+ 32969 1
+ 23423 33043
= 33059 33060
+ 14263 5
+ 33062 1
+ 14263 8
= 33063 33064
all 33065
spec 23 23416 2866
spec 33066 32962 33067
spec 33061 5 33068
subst 32979 32981 32953 33058 33069
refl 32974
law 33071
subst 32978 32973 32953 33070 33072
+ 32970 1
+ 2324 33059
= 33074 33075
+ 33007 1
+ 13952 8
= 33077 33078
all 33079
spec 23 64 2866
spec 33080 32963 33081
spec 33076 5 33082
subst 32972 32974 32954 33073 33083
= 32958 42
= 32957 1
+ 23973 17
+ 64 33087
* 33088 24486
+ 23975 117
+ 2324 33090
* 33091 32513
= 33092 1
+ 64 23416
+ 33094 32962
+ 2324 23423
+ 33096 1
+ 2324 23530
= 33097 33098
spec 33080 23416 33081
spec 33099 32962 33100
* 64 24486
* 33087 24486
+ 33102 33103
* 2324 32513
* 33090 32513
+ 33105 33106
= 33107 1
+ 33094 33103
+ 33096 33106
= 33110 33097
= 33106 1
+ 23973 23289
+ 33113 32949
+ 23975 23304
+ 33115 1
+ 23975 32997
= 33116 33117
spec 33051 23289 33052
spec 33118 32949 33119
* 23973 24486
* 17 24486
+ 33121 33122
* 23975 32513
* 117 32513
+ 33124 33125
= 33126 1
+ 33113 33122
+ 33115 33125
= 33129 33116
= 33125 1
+ 24489 13952
+ 24491 13445
= 33133 17438
refl 33132
law 33135
subst 33134 24489 17 24495 33136
spec 24501 117 24502
subst 33131 33132 32949 33137 33138
refl 33128
law 33140
subst 33130 33122 32949 33139 33141
+ 1 33125
= 33126 33143
= 33124 1
* 23973 51
* 23973 117
+ 33146 33147
* 23975 51
* 23975 132
+ 33149 33150
= 33151 1
+ 23973 33147
+ 23975 33150
= 33154 32990
= 33150 1
* 13952 117
* 1 33157
* 13445 132
* 5 33159
= 33160 59
spec 13956 117 13957
refl 33158
law 33163
subst 33161 33157 23278 33162 33164
* 23975 1
* 5 13954
= 33166 33167
spec 85 13952 10495
spec 33168 117 33169
subst 33156 33158 23289 33165 33170
refl 33153
law 33172
subst 33155 33147 23289 33171 33173
+ 1 33150
= 33151 33175
spec 53 23973 2866
refl 33148
law 33178
subst 33176 33146 23973 33177 33179
subst 33152 33153 33113 33174 33180
* 23975 238
+ 33149 33166
= 33182 33183
* 33046 8
* 33046 5
* 33046 1
+ 33186 33187
= 33185 33188
all 33189
spec 74 23973 2866
spec 33190 51 33191
spec 33184 117 33192
subst 33145 33148 33113 33181 33193
refl 33123
law 33195
subst 33144 33121 33113 33194 33196
subst 33127 33128 33114 33142 33197
* 33090 1
+ 33166 391
= 33199 33200
* 33047 1
+ 33187 59
= 33202 33203
all 33204
spec 80 23973 2866
spec 33205 17 33206
spec 33201 24486 33207
subst 33112 33123 33114 33198 33208
subst 33112 33114 32962 33120 33209
refl 33109
law 33211
subst 33111 33103 32962 33210 33212
+ 1 33106
= 33107 33214
= 33105 1
* 64 51
+ 33217 23647
* 2324 51
* 2324 132
+ 33219 33220
= 33221 1
+ 64 23647
+ 2324 33220
= 33224 32977
refl 33223
law 33226
subst 33225 23647 23416 23652 33227
+ 1 33220
= 33221 33229
spec 53 64 2866
refl 33218
law 33232
subst 33230 33217 64 33231 33233
subst 33222 33223 33094 33228 33234
* 2324 238
+ 33219 23648
= 33236 33237
* 13952 8
+ 24033 22406
= 33239 33240
all 33241
spec 74 64 2866
spec 33242 51 33243
spec 33238 117 33244
subst 33216 33218 33094 33235 33245
refl 33104
law 33247
subst 33215 33102 33094 33246 33248
subst 33108 33109 33095 33213 33249
* 33091 1
+ 23648 33199
= 33251 33252
* 33007 1
+ 22406 59
= 33254 33255
all 33256
spec 80 64 2866
spec 33257 33087 33258
spec 33253 24486 33259
subst 33093 33104 33095 33250 33260
subst 33093 33095 32964 33101 33261
* 33088 254
* 33091 707
= 33264 33251
= 707 1
spec 9996 51 9997
= 1 32535
= 32535 1
+ 117 0
s 33270
= 32540 198
add0 117
law 33273
refl 33271
law 33275
subst 33272 33270 117 33274 33276
addS 117 0
law 33278
subst 33269 33271 254 33277 33279
refl 10654
law 33281
subst 33268 10654 254 33280 33282
subst 33266 10654 24486 33267 33283
refl 33263
law 33285
subst 33265 254 24486 33284 33286
* 1 707
= 32957 33288
= 32956 1
+ 64 23973
+ 33291 17
+ 2324 23975
+ 33293 1
+ 2324 32990
= 33294 33295
spec 33080 23973 33081
spec 33296 17 33297
= 32956 9706
= 32955 1
* 1 33000
* 5 25
+ 2324 59
= 33302 33303
spec 73 5 32423
spec 33304 13952 33305
= 32955 59
= 32945 1
= 32945 42
refl 594
law 33310
subst 33309 500 13952 13965 33311
subst 33308 33007 33000 33014 33312
refl 597
law 33314
subst 33307 594 33000 33313 33315
subst 33300 33301 33291 33306 33316
refl 598
law 33318
subst 33299 597 33291 33317 33319
subst 33290 33292 33088 33298 33320
refl 599
law 33322
subst 33289 598 33088 33321 33323
subst 33086 33263 33089 33287 33324
subst 33086 33089 32964 33262 33325
refl 600
law 33327
subst 33085 599 32964 33326 33328
subst 32960 32965 32954 33084 33329
subst 32959 600 32954 33330 33328
+ 23289 33000
+ 23973 33332
+ 23416 33333
+ 64 33334
+ 17 33335
+ 17 13445
+ 23304 33337
+ 23975 33338
+ 23423 33339
+ 2324 33340
+ 117 33341
= 33342 1
+ 17 33334
+ 64 33344
+ 117 33340
+ 2324 33346
= 33347 32977
= 33346 1
+ 17 33333
+ 23416 33350
+ 117 33339
+ 23423 33352
= 33353 23530
= 33352 1
+ 17 33332
+ 23973 33356
+ 117 33338
+ 23975 33358
= 33359 32990
= 33358 1
+ 23289 33001
+ 117 33337
+ 23304 33363
= 33364 32997
refl 33362
law 33366
subst 33365 33001 32950 33006 33367
+ 117 32997
+ 23304 118
= 33369 33370
spec 10105 23289 10106
spec 33371 33000 33372
subst 33361 33362 32951 33368 33373
refl 33357
law 33375
subst 33360 33356 32951 33374 33376
+ 117 32990
+ 23975 118
= 33378 33379
spec 10105 23973 10106
spec 33380 33332 33381
subst 33355 33357 32952 33377 33382
refl 33351
law 33384
subst 33354 33350 32952 33383 33385
+ 117 23530
+ 23423 118
= 33387 33388
spec 10105 23416 10106
spec 33389 33333 33390
subst 33349 33351 32953 33386 33391
refl 33345
law 33393
subst 33348 33344 32953 33392 33394
+ 117 32977
+ 2324 118
= 33396 33397
spec 10105 64 10106
spec 33398 33334 33399
subst 33343 33345 32954 33395 33400
= 32947 118
= 32946 1
+ 1 1368
+ 51 33404
* 33405 33000
+ 5 11193
+ 51 33407
* 33408 33337
= 33409 1
+ 23416 33113
+ 64 33411
+ 33000 33412
+ 23423 33115
+ 2324 33414
+ 33337 33415
= 33416 1
+ 23289 13952
+ 23973 33418
+ 23416 33419
+ 64 33420
+ 5 33421
+ 23304 13445
+ 23975 33423
+ 23423 33424
+ 2324 33425
+ 17 33426
= 33427 1
+ 5 33420
+ 64 33429
+ 17 33425
+ 2324 33431
= 33432 32977
= 33431 1
+ 5 33419
+ 23416 33435
+ 17 33424
+ 23423 33437
= 33438 23530
= 33437 1
+ 5 33418
+ 23973 33441
+ 17 33423
+ 23975 33443
= 33444 32990
+ 17 32997
+ 23304 25
= 33446 33447
spec 32610 23289 32611
spec 33448 13952 33449
refl 33442
law 33451
subst 33445 33441 33332 33450 33452
+ 17 32990
+ 23975 25
= 33454 33455
spec 32610 23973 32611
spec 33456 33418 33457
subst 33440 33442 33333 33453 33458
refl 33436
law 33460
subst 33439 33435 33333 33459 33461
+ 17 23530
+ 23423 25
= 33463 33464
spec 32610 23416 32611
spec 33465 33419 33466
subst 33434 33436 33334 33462 33467
refl 33430
law 33469
subst 33433 33429 33334 33468 33470
+ 17 32977
+ 2324 25
= 33472 33473
spec 32610 64 32611
spec 33474 33420 33475
subst 33428 33430 33335 33471 33476
+ 13952 33412
+ 5 33478
+ 13445 33415
+ 17 33480
= 33481 25
= 33480 1
+ 13952 33411
+ 64 33484
+ 13445 33414
+ 2324 33486
= 33487 32977
= 33486 1
+ 13952 33113
+ 23416 33490
+ 13445 33115
+ 23423 33492
= 33493 23530
= 33492 1
+ 13952 23289
+ 23973 33496
+ 13445 23304
+ 23975 33498
= 33499 32990
spec 33012 23289 33013
refl 33497
law 33502
subst 33500 33496 33418 33501 33503
+ 13445 32990
+ 23975 17453
= 33505 33506
+ 13447 8
+ 13447 1
+ 5 33509
= 33508 33510
all 33511
spec 34 13952 2866
spec 33512 23973 33513
spec 33507 23289 33514
subst 33495 33497 33419 33504 33515
refl 33491
law 33517
subst 33494 33490 33419 33516 33518
+ 13445 23530
+ 23423 17453
= 33520 33521
spec 33512 23416 33513
spec 33522 33113 33523
subst 33489 33491 33420 33519 33524
refl 33485
law 33526
subst 33488 33484 33420 33525 33527
+ 13445 32977
+ 2324 17453
= 33529 33530
spec 33512 64 33513
spec 33531 33411 33532
subst 33483 33485 33421 33528 33533
refl 33479
law 33535
subst 33482 33478 33421 33534 33536
+ 33337 1
+ 17 17453
= 33538 33539
spec 32282 13952 32283
spec 33540 33412 33541
subst 33417 33479 33422 33537 33542
subst 33417 33422 33335 33477 33543
* 51 33000
* 33404 33000
+ 33545 33546
* 51 33337
* 33407 33337
+ 33548 33549
= 33550 1
+ 33000 33546
+ 33337 33549
= 33553 33538
= 33549 1
+ 23416 23289
+ 33291 33556
+ 23423 23304
+ 33293 33558
= 33559 1
+ 23973 33556
+ 64 33561
+ 23975 33558
+ 2324 33563
= 33564 32977
+ 23975 23530
+ 23423 32990
= 33566 33567
+ 33046 1
+ 5 33569
= 33049 33570
all 33571
spec 34 23973 2866
spec 33572 23416 33573
spec 33568 23289 33574
refl 33562
law 33576
subst 33565 33561 33411 33575 33577
spec 33296 33556 33297
subst 33560 33562 33412 33578 33579
* 1368 33000
+ 33301 33581
* 5 33337
* 11193 33337
+ 33583 33584
= 33585 1
+ 33291 33581
+ 33293 33584
= 33588 33294
= 33584 1
* 1368 13952
+ 23690 33591
* 11193 13445
+ 23693 33593
= 33594 1
+ 23416 33591
+ 23423 33593
= 33597 23530
= 33593 1
* 117 13952
* 1 33600
* 132 13445
* 5 33602
= 33603 59
= 33602 1
* 500 117
* 12280 132
= 33607 12273
refl 33606
law 33609
subst 33608 500 13952 13965 33610
= 1 33607
spec 13972 117 13973
subst 33612 33606 33600 33613 33610
subst 33605 33606 33157 33611 33614
subst 33605 33157 23278 33162 33615
refl 33601
law 33617
subst 33604 33600 23278 33616 33618
spec 23708 13952 23709
subst 33599 33601 23289 33619 33620
refl 33596
law 33622
subst 33598 33591 23289 33621 33623
+ 1 33593
= 33594 33625
refl 33592
law 33627
subst 33626 23690 23416 23711 33628
subst 33595 33596 33556 33624 33629
* 11193 25
+ 23693 23706
= 33631 33632
spec 23756 5 23757
spec 33633 13952 33634
subst 33590 33592 33556 33630 33635
refl 33587
law 33637
subst 33589 33581 33556 33636 33638
+ 1 33584
= 33585 33640
refl 33582
law 33642
subst 33641 33301 33291 33306 33643
subst 33586 33587 33557 33639 33644
* 33407 1
+ 59 23706
= 33646 33647
spec 79 1368 32449
spec 33648 33000 33649
subst 33555 33582 33557 33645 33650
subst 33555 33557 33412 33580 33651
refl 33552
law 33653
subst 33554 33546 33412 33652 33654
+ 1 33549
= 33550 33656
= 33548 1
* 51 13952
+ 239 33659
* 51 13445
+ 17474 33661
= 33662 1
+ 5 33659
+ 17 33661
= 33665 25
spec 56 13952 2866
refl 33664
law 33668
subst 33666 33659 13952 33667 33669
+ 1 33661
= 33662 33671
refl 33660
law 33673
subst 33672 239 5 22564 33674
subst 33663 33664 33000 33670 33675
* 51 25
+ 17474 55
= 33677 33678
spec 24778 5 24779
spec 33679 13952 33680
subst 33658 33660 33000 33676 33681
refl 33547
law 33683
subst 33657 33545 33000 33682 33684
subst 33551 33552 33413 33655 33685
* 33408 1
+ 55 33646
= 33687 33688
spec 5485 33404 5486
spec 33689 33000 33690
subst 33410 33547 33413 33686 33691
subst 33410 33413 33335 33544 33692
* 33405 594
* 33408 32945
= 33695 33687
refl 33694
law 33697
subst 33696 594 33000 33313 33698
* 1 32945
= 32946 33700
= 799 1
+ 33404 51
+ 33407 51
= 33704 1
+ 51 1368
+ 1 33706
+ 5 238
= 33708 5659
spec 34 1 2866
spec 33 51 33710
spec 33709 1368 33711
+ 1368 51
+ 1 33713
+ 11193 51
+ 5 33715
= 33716 8
+ 1 11193
= 23671 33718
spec 15 1368 2866
spec 33719 51 33720
refl 33714
law 33722
subst 33717 33713 33706 33721 33723
+ 33407 1
+ 5 23671
= 33725 33726
spec 22 1368 32324
spec 33727 51 33728
subst 33705 33714 33707 33724 33729
subst 33705 33707 33405 33712 33730
s 33404
= 1 33704
+ 33404 0
s 33734
+ 33407 0
s 33736
= 33737 198
add0 33404
law 33739
refl 33735
law 33741
subst 33738 33734 33404 33740 33742
addS 33404 0
law 33744
subst 33705 33735 33732 33743 33745
refl 33703
law 33747
subst 33733 33703 33732 33746 33748
= 799 198
= 714 1
* 32513 5
= 33752 1
+ 239 2507
= 33754 1
+ 1 391
+ 5 2507
= 33757 8
refl 33756
law 33759
subst 33758 391 1368 23729 33760
+ 1 2507
= 33754 33762
refl 24788
law 33764
subst 33763 55 1 32880 33765
subst 33755 33756 33404 33761 33766
* 32513 1
+ 55 1523
= 33768 33769
spec 5485 117 5486
spec 33770 1 33771
subst 33753 24788 33404 33767 33772
= 714 64
refl 440
law 33775
subst 33774 254 24486 33284 33776
subst 33751 24787 33404 33773 33777
refl 593
law 33779
subst 33750 440 33404 33778 33780
subst 33702 33732 33703 33749 33781
subst 33702 33703 33405 33731 33782
refl 595
law 33784
subst 33701 593 33405 33783 33785
subst 33403 33694 33406 33699 33786
subst 33403 33406 33335 33693 33787
refl 596
law 33789
subst 33402 595 33335 33788 33790
subst 32948 33336 32954 33401 33791
subst 32948 32954 600 33331 33792
gen 33793
gen 33794
gen 33795
gen 33796
mp 605 32944 33797
intro 33798
imp 574 31765
all 33800
imp 33801 89
all 33802
imp 33803 89
imp 209 33804
all 33805
spec 33805 1 2866
spec 97 1 2866
mp 97 33807 33808
intro 33809
imp 439 31765
all 33811
imp 33812 89
all 33813
imp 33814 89
imp 530 33815
imp 33805 33816
all 33817
= 7 0
imp 33819 89
all 33820
imp 33821 89
imp 33822 583
all 33823
imp 33824 89
all 33825
imp 33826 89
imp 102 33827
ind 33805
* 6 117
s 33830
* 33831 1
* 455 0
s 33833
= 33832 33834
imp 33835 89
all 33836
imp 33837 89
imp 33822 33838
all 33839
spec 33825 0 2866
spec 186 1 2866
imp 102 191
imp 30323 33843
= 255 17
imp 33845 89
all 33846
imp 33847 89
imp 113 30352
imp 33848 33849
all 33850
spec 130 198 2866
spec 33851 0 33852
spec 33844 1 33853
mp 33822 33854 2866
mp 102 33855 15006
mp 185 33842 33856
intro 33857
dne 33858
intro 33859
gen 33860
mp 33840 33841 33861
intro 33862
intro 33863
mp 33828 33829 33864
spec 30972 5 30973
mp 107 33866 30975
mp 530 33867 2866
mp 209 2866 33868
= 7 707
imp 33870 89
all 33871
imp 33872 89
* 30454 17
s 33874
= 31775 33875
imp 33876 89
all 33877
imp 33878 89
imp 33873 33879
all 33880
imp 33881 89
all 33882
imp 33883 89
* 535 5
= 33885 31983
imp 33886 89
all 33887
imp 33888 89
imp 33889 89
all 33890
= 118 117
imp 33892 89
all 33893
imp 33894 89
* 661 5
= 33896 31994
imp 33897 89
all 33898
imp 33899 89
imp 33900 89
all 33901
imp 33902 89
imp 31758 33903
imp 31922 33904
imp 30452 33905
imp 30445 33906
imp 30001 30502
imp 382 33908
all 33909
* 818 5
s 32019
= 33911 33912
imp 33913 89
all 33914
imp 33915 89
imp 33916 89
all 33917
imp 33918 89
imp 530 33919
imp 30583 33920
imp 33910 33921
imp 30498 33922
all 33923
= 238 267
imp 33925 89
all 33926
imp 33927 89
= 59 295
imp 33929 89
all 33930
imp 33931 89
imp 515 33932
imp 382 33933
all 33934
* 850 5
* 25628 1
s 33937
= 33936 33938
imp 33939 89
all 33940
imp 33941 89
imp 33942 89
all 33943
imp 33944 89
imp 530 33945
imp 526 33946
imp 33935 33947
imp 33928 33948
all 33949
all 33950
spec 551 117 2866
spec 33951 17 33952
spec 33924 17 33953
spec 33907 5 33954
mp 511 33955 2866
mp 522 33956 2866
spec 97 17 2866
mp 33895 33957 33958
mp 871 33959 2866
= 7 709
imp 33961 89
all 33962
imp 33963 89
* 32102 17
s 33965
= 32132 33966
imp 33967 89
all 33968
imp 33969 89
imp 33964 33970
all 33971
imp 33972 89
all 33973
imp 33974 89
= 7 938
imp 33976 89
all 33977
imp 33978 89
* 30725 1
* 30756 17
s 33981
= 33980 33982
imp 33983 89
all 33984
imp 33985 89
imp 33979 33986
all 33987
imp 33988 89
all 33989
imp 33990 89
* 132 33966
+ 33992 17
* 32102 33993
s 33994
= 32132 33995
imp 33996 89
all 33997
imp 33998 89
imp 33964 33999
all 34000
* 17 31983
+ 34002 1
spec 33989 34003 2866
* 850 1
= 34005 5
imp 34006 89
all 34007
imp 34008 89
s 32204
* 31824 34010
* 117 34010
+ 34012 5
* 30454 34013
s 34014
= 1 33995
* 32102 1
s 34017
* 132 34018
+ 34019 1
* 32102 34020
s 34021
* 32104 34018
= 34022 34023
* 30756 1
s 34025
* 5 34026
+ 34027 1
* 30756 34028
s 34029
* 30756 5
s 34031
* 34032 34026
= 34030 34033
all 34034
spec 562 30454 2866
spec 34035 117 34036
spec 34024 5 34037
refl 34015
law 34039
subst 34016 34015 34011 34038 34040
* 32104 33966
= 32132 34042
imp 34043 89
all 34044
imp 34045 89
* 30756 283
s 34047
= 34005 34048
imp 34049 89
all 34050
imp 34051 89
* 34048 5
= 34005 34053
imp 34054 89
all 34055
imp 34056 89
imp 34052 34057
= 32063 17
imp 34059 89
all 34060
imp 34061 89
= 32063 69
imp 34063 89
all 34064
imp 34065 89
imp 34062 34066
all 34067
* 198 260
s 34069
spec 402 34070 2866
spec 34068 31824 34071
spec 34058 34010 34072
= 7 283
imp 34074 89
all 34075
imp 34076 89
= 33980 34048
imp 34078 89
all 34079
imp 34080 89
imp 32131 34081
spec 34082 1 2866
spec 214 132 31716
spec 405 1 2866
spec 404 132 34085
mp 33964 34086 2866
mp 29845 34084 34087
mp 18009 34088 2866
mp 34077 34083 34089
mp 32136 34073 34090
mp 34046 2866 34091
intro 34092
* 30756 117
s 34094
* 34048 34095
= 33980 34096
imp 34097 89
all 34098
imp 34099 89
subst 13343 1 132 2866 13351
* 938 295
s 34102
* 34103 1
= 34104 5
imp 34105 89
all 34106
imp 34107 89
* 34010 31824
= 1 34042
* 32104 1
* 1 32104
= 34111 34112
spec 66 31824 2866
spec 34113 34010 34114
refl 34011
law 34116
subst 34110 34011 34109 34115 34117
* 29704 1
= 34119 33966
imp 34120 89
all 34121
imp 34122 89
= 34104 34095
imp 34124 89
all 34125
imp 34126 89
* 34095 5
= 34104 34128
imp 34129 89
all 34130
imp 34131 89
imp 34127 34132
* 940 293
s 34134
* 34135 1
= 34136 17
imp 34137 89
all 34138
imp 34139 89
= 34136 69
imp 34141 89
all 34142
imp 34143 89
imp 34140 34144
all 34145
spec 402 29675 2866
spec 34146 34010 34147
spec 34133 31824 34148
* 29675 17
= 34150 34010
spec 34121 17 2866
mp 34151 34152 2866
intro 34153
mp 34123 34149 34154
subst 34108 34109 34011 34118 34155
subst 34100 132 1 34101 34156
mp 34046 2866 34157
intro 34158
mp 18009 34093 34159
intro 34160
dne 34161
subst 34009 34011 34015 34041 34162
intro 34163
gen 34164
mp 34001 34004 34165
intro 34166
mp 33991 2866 34167
intro 34168
gen 34169
mp 33888 2866 34170
intro 34171
dne 34172
mp 33975 2866 34173
intro 34174
gen 34175
mp 33891 33960 34176
intro 34177
dne 34178
mp 33884 2866 34179
intro 34180
gen 34181
mp 33803 33869 34182
intro 34183
dne 34184
intro 34185
intro 34186
gen 34187
mp 33818 33865 34188
mp 33806 33810 34189
intro 34190
intro 34191
gen 34192
gen 34193
mp 592 33799 34194
intro 34195
s 153
* 17 34197
+ 34198 5
* 117 34199
s 34200
= 34201 1
* 5 13650
* 1 34203
+ 22193 2324
+ 34204 34205
+ 51 34206
s 500
* 34208 34197
= 1 34209
= 34209 1
+ 51 2324
+ 51 22193
* 34212 34213
+ 51 13952
+ 51 1365
* 34215 34216
= 34217 1
+ 34204 2324
+ 34213 34219
* 5 23278
+ 34221 13952
+ 34216 34222
= 34223 1
+ 22193 34219
+ 51 34225
+ 1365 34222
+ 51 34227
= 34228 238
+ 34221 1
+ 1365 34230
+ 34221 25047
= 34231 34232
+ 13545 8
+ 5 25120
= 34234 34235
all 34236
spec 34 22193 2866
spec 34237 34204 34238
spec 34233 2324 34239
refl 34226
law 34241
subst 34229 34225 34206 34240 34242
+ 34216 1
+ 51 25047
= 34244 34245
spec 5661 22193 5662
spec 34246 34219 34247
subst 34224 34226 34207 34243 34248
* 51 34213
* 2324 34213
+ 34250 34251
* 51 34216
* 13952 34216
+ 34253 34254
= 34255 1
+ 34213 34251
+ 34216 34254
= 34258 34244
= 34254 1
+ 2324 34204
+ 13952 1
+ 1 13952
= 34262 34263
spec 15 2324 2866
spec 34264 34204 34265
* 2324 22193
+ 33219 34267
* 13952 51
* 13952 1365
+ 34269 34270
= 34271 1
+ 2324 34267
+ 13952 34270
= 34274 34262
= 34270 1
* 5 24084
* 17 22620
= 34278 1
* 64 13650
spec 23650 13650 23651
* 59 13650
* 69 1358
= 34283 23414
refl 34282
law 34285
subst 34284 59 64 23658 34286
= 1 34283
spec 84 13650 23663
subst 34288 34282 34277 34289 34286
subst 34279 34282 34280 34287 34290
subst 34279 34280 34204 34281 34291
* 5 24394
* 17 22624
= 34294 70
refl 34293
law 34296
subst 34295 24394 24084 24410 34297
spec 22408 22193 22414
subst 34276 34293 34277 34298 34299
subst 34276 34277 34204 34292 34300
refl 34273
law 34302
subst 34275 34267 34204 34301 34303
+ 1 34270
= 34271 34305
spec 53 2324 2866
refl 34268
law 34308
subst 34306 33219 2324 34307 34309
subst 34272 34273 34261 34304 34310
* 13952 238
+ 34269 22406
= 34312 34313
* 13445 8
+ 23993 13954
= 34315 34316
all 34317
spec 74 2324 2866
spec 34318 51 34319
spec 34314 22193 34320
subst 34260 34268 34261 34311 34321
subst 34260 34261 34219 34266 34322
refl 34257
law 34324
subst 34259 34251 34219 34323 34325
+ 1 34254
= 34255 34327
= 34253 1
* 51 22193
+ 22775 34330
* 51 1365
+ 22775 34332
= 34333 1
+ 51 34330
+ 51 34332
= 34336 238
spec 56 22193 2866
refl 34335
law 34339
subst 34337 34330 22193 34338 34340
+ 1 34332
= 34333 34342
refl 34331
law 34344
subst 34343 22775 51 22805 34345
subst 34334 34335 34213 34341 34346
spec 24774 22193 24780
subst 34329 34331 34213 34347 34348
refl 34252
law 34350
subst 34328 34250 34213 34349 34351
subst 34256 34257 34220 34326 34352
* 34215 1
+ 55 22406
= 34354 34355
spec 5485 2324 5486
spec 34356 34213 34357
subst 34218 34252 34220 34353 34358
subst 34218 34220 34207 34249 34359
* 34212 553
* 34215 34197
= 34362 34354
= 34197 1
+ 22193 51
+ 1 1365
= 25047 34366
spec 15 22193 2866
spec 34367 51 34368
s 22193
+ 1365 51
= 1 34371
= 34371 1
+ 22193 0
s 34374
+ 1365 0
s 34376
= 34377 198
add0 22193
law 34379
refl 34375
law 34381
subst 34378 34374 22193 34380 34382
addS 22193 0
law 34384
subst 34373 34375 34370 34383 34385
refl 34365
law 34387
subst 34372 34365 34370 34386 34388
= 34197 198
refl 553
law 34391
subst 34390 70 22193 22202 34392
subst 34364 34370 34365 34389 34393
subst 34364 34365 34213 34369 34394
refl 34361
law 34396
subst 34363 553 34213 34395 34397
* 1 34197
= 34209 34399
= 34208 1
+ 2324 51
spec 34264 51 34265
s 2324
+ 13952 51
= 1 34405
= 34405 1
+ 2324 0
s 34408
+ 13952 0
s 34410
= 34411 198
add0 2324
law 34413
refl 34409
law 34415
subst 34412 34408 2324 34414 34416
addS 2324 0
law 34418
subst 34407 34409 34404 34417 34419
refl 34402
law 34421
subst 34406 34402 34404 34420 34422
= 34208 198
refl 558
law 34425
subst 34424 69 2324 22420 34426
subst 34401 34404 34402 34423 34427
subst 34401 34402 34212 34403 34428
refl 559
law 34430
subst 34400 558 34212 34429 34431
subst 34211 34361 34214 34398 34432
subst 34211 34214 34207 34360 34433
subst 34210 559 34207 34434 34431
+ 34206 51
+ 1365 13952
+ 34221 34437
+ 34438 51
= 34439 1
+ 51 34205
+ 34204 34441
+ 34221 238
+ 51 34230
= 34443 34444
* 17 23284
+ 34446 8
+ 34446 1
+ 5 34448
= 34447 34449
all 34450
spec 34 34204 2866
spec 34451 51 34452
spec 34445 34205 34453
+ 34205 51
+ 34204 34455
+ 34437 51
+ 34221 34457
= 34458 34230
= 34457 1
+ 22193 34212
+ 1365 238
= 34462 34245
spec 34237 51 34238
spec 34463 2324 34464
+ 22193 34402
+ 1365 34405
= 34467 25047
refl 34466
law 34469
subst 34468 34402 34212 34403 34470
+ 34437 1
+ 1365 34262
= 34472 34473
+ 25105 1
= 34475 34234
all 34476
spec 23 22193 2866
spec 34477 2324 34478
spec 34474 51 34479
subst 34460 34466 34461 34471 34480
subst 34460 34461 34441 34465 34481
refl 34456
law 34483
subst 34459 34455 34441 34482 34484
+ 34438 1
+ 34221 34472
= 34486 34487
+ 34446 5
+ 34489 1
= 34490 34447
all 34491
spec 23 34204 2866
spec 34492 34205 34493
spec 34488 51 34494
subst 34440 34456 34442 34485 34495
subst 34440 34442 34207 34454 34496
s 34206
= 1 34439
+ 34206 0
s 34500
+ 34438 0
s 34502
= 34503 198
add0 34206
law 34505
refl 34501
law 34507
subst 34504 34500 34206 34506 34508
addS 34206 0
law 34510
subst 34440 34501 34498 34509 34511
refl 34436
law 34513
subst 34499 34436 34498 34512 34514
= 34201 198
= 34200 1
* 1 2324
+ 34518 5
+ 1 34519
* 17 34520
+ 23291 17
+ 5 34522
* 117 34523
= 34524 1
* 17 34519
+ 70 34526
* 117 34522
+ 153 34528
= 34529 1
+ 22193 34526
+ 1365 34528
= 34532 25047
= 34528 1
* 17 34518
+ 34535 69
* 117 23291
+ 34537 500
= 34538 1
+ 34204 69
+ 34221 500
= 34541 34230
refl 34540
law 34543
subst 34542 69 2324 22420 34544
+ 1 500
= 34538 34546
= 34537 1
* 17 2324
* 1 34549
* 5 33600
= 34551 59
= 33600 1
* 2324 17
spec 22408 17 22414
* 69 17
= 33606 1368
refl 34556
law 34558
subst 34557 69 2324 22420 34559
= 1 33606
spec 22427 17 22428
subst 34561 34556 34549 34562 34559
subst 34553 34556 34554 34560 34563
subst 34553 34554 34203 34555 34564
refl 34550
law 34566
subst 34552 34549 34203 34565 34567
* 22193 2324
spec 23509 2324 23510
* 70 2324
* 153 13952
= 34572 23973
refl 34571
law 34574
subst 34573 70 22193 22202 34575
= 1 34572
spec 22411 2324 23520
subst 34577 34571 34535 34578 34575
subst 34548 34571 34569 34576 34579
subst 34548 34569 34550 34570 34580
subst 34548 34550 34204 34568 34581
refl 34536
law 34583
subst 34547 34535 34204 34582 34584
subst 34539 34540 34219 34545 34585
+ 23291 1
* 117 34587
+ 34537 391
= 34588 34589
spec 23535 34518 23536
spec 34590 5 34591
subst 34534 34536 34219 34586 34592
refl 34531
law 34594
subst 34533 34526 34219 34593 34595
+ 1 34528
= 34529 34597
refl 34527
law 34599
subst 34598 70 22193 22202 34600
subst 34530 34531 34225 34596 34601
spec 23535 1 23536
spec 23677 34519 34603
subst 34525 34527 34225 34602 34604
subst 34525 34225 34206 34240 34605
= 34200 391
= 34199 1
+ 34519 1
+ 34522 5
= 34610 1
+ 34518 13
+ 23291 8
+ 5 34587
= 34613 34614
+ 23306 8
+ 23306 1
+ 5 34617
= 34616 34618
all 34619
spec 34 34518 2866
spec 34620 1 34621
spec 34615 5 34622
+ 34518 8
+ 23291 18
= 34625 34587
refl 34624
law 34627
subst 34626 8 13 32568 34628
+ 34522 1
+ 23291 25
= 34630 34631
+ 23306 5
+ 34633 1
= 34634 34616
all 34635
spec 23 34518 2866
spec 34636 5 34637
spec 34632 1 34638
subst 34611 34624 34612 34629 34639
subst 34611 34612 34520 34623 34640
= 34199 13
= 34198 1
* 5 34213
* 17 34216
= 34645 1
+ 5 34518
spec 12215 34518 12216
* 5 22193
+ 32375 34649
+ 24489 23484
= 34651 1
+ 5 34649
+ 17 23484
= 34654 25
= 23484 1
* 64 17
spec 23650 17 23651
* 59 17
= 23492 1368
refl 34659
law 34661
subst 34660 59 64 23658 34662
= 1 23492
spec 84 17 23663
subst 34664 34659 34649 34665 34662
subst 34656 34659 34657 34663 34666
subst 34656 34657 34518 34658 34667
refl 34653
law 34669
subst 34655 34649 34518 34668 34670
+ 1 23484
= 34651 34672
refl 34650
law 34674
subst 34673 32375 5 32395 34675
subst 34652 34653 34647 34671 34676
spec 32402 22193 32403
subst 34646 34650 34647 34677 34678
subst 34646 34647 34519 34648 34679
= 34198 70
refl 554
law 34682
subst 34681 553 34213 34395 34683
subst 34643 34644 34519 34680 34684
refl 555
law 34686
subst 34642 554 34519 34685 34687
subst 34608 34609 34520 34641 34688
refl 556
law 34690
subst 34607 555 34520 34689 34691
subst 34517 34521 34206 34606 34692
refl 557
law 34694
subst 34516 556 34206 34693 34695
subst 34202 34498 34436 34515 34696
subst 34202 34436 34207 34497 34697
subst 34202 34207 559 34435 34698
gen 34699
gen 34700
gen 34701
mp 563 34196 34702
intro 34703
* 262 5
* 29675 1
s 34706
= 34705 34707
imp 34708 89
all 34709
imp 34710 89
imp 34711 89
all 34712
imp 34713 89
= 58 283
imp 34715 89
all 34716
spec 30451 198 2866
spec 373 1 2866
mp 373 34718 34719
= 118 132
imp 34721 89
all 34722
imp 34723 89
imp 769 191
imp 30285 34725
spec 33851 17 33852
spec 34726 117 34727
+ 198 5
= 34729 17
spec 572 5 2866
+ 6 17
= 34732 1
+ 51 13
+ 173 5
= 1 34735
= 34735 1
+ 12192 5
= 34738 1
+ 51 18
= 34740 238
refl 5659
law 34742
subst 34741 8 13 32568 34743
+ 12192 1
+ 51 25
= 34745 34746
spec 5661 5 5662
spec 34747 1 34748
subst 34739 5659 34734 34744 34749
= 34735 13
= 173 1
= 1 1359
= 1359 1
s 22214
+ 17 0
s 34756
= 34757 198
refl 34755
law 34759
subst 34758 22214 5 22216 34760
addS 5 0
law 34762
subst 34754 34755 6 34761 34763
subst 34753 12187 6 34764 17189
subst 34752 12187 5481 12217 34765
refl 7
law 34767
subst 34751 6 5481 34766 34768
subst 34737 5658 34734 34750 34769
subst 34736 7 34734 34770 34768
+ 238 5
spec 5661 1 5662
spec 5660 5 34773
= 34732 42
= 6 1
spec 15 1 2866
spec 14 51 34777
= 1 12187
= 12187 1
+ 1 0
s 34781
= 34755 198
add0 1
law 34784
refl 34782
law 34786
subst 34783 34781 1 34785 34787
addS 1 0
law 34789
subst 34780 34782 198 34788 34790
refl 1380
law 34792
subst 34779 1380 198 34791 34793
subst 34776 1380 238 34778 34794
refl 34729
law 34796
subst 34775 198 238 34795 34797
subst 34733 34772 34734 34774 34798
subst 34733 34734 7 34771 34799
subst 34733 7 17 2866 34800
mp 34730 34731 34801
intro 34802
mp 574 34728 34803
mp 34724 34804 2866
mp 31758 34720 34805
* 25739 5
s 34119
= 34807 34808
imp 34809 89
all 34810
imp 34811 89
imp 34812 89
all 34813
imp 34814 89
* 262 1
* 261 261
* 261 34817
s 34818
= 34816 34819
imp 34820 89
all 34821
= 238 261
imp 34823 89
all 34824
imp 34825 89
spec 498 531 2866
= 238 714
imp 34828 89
all 34829
imp 34830 89
imp 382 34831
imp 31930 34832
spec 389 173 2866
spec 34833 283 34834
mp 31926 34835 31961
mp 30498 34836 2866
mp 34826 34827 34837
* 25817 5
s 34104
= 34839 34840
imp 34841 89
all 34842
imp 34843 89
imp 34844 89
all 34845
imp 34846 89
* 707 17
* 707 25738
* 34848 34849
+ 34850 5
* 25739 34851
= 34852 34808
imp 34853 89
all 34854
imp 34855 89
* 254 5
* 254 261
* 34857 34858
+ 34859 1
spec 34845 34860 2866
* 262 34860
* 29675 34859
s 34863
= 34862 34864
spec 34854 34859 2866
= 34852 1
* 262 34859
+ 34868 34816
* 25739 34850
+ 34870 34807
= 34871 1
+ 34868 34819
* 25738 25738
* 25738 34874
s 34875
+ 34870 34876
= 34877 1
* 660 34859
s 34879
+ 34868 34880
* 28078 34850
s 34882
+ 34870 34883
= 34884 1
+ 262 660
* 34886 34859
s 34887
+ 25739 28078
* 34889 34850
s 34890
* 1 34850
s 34892
= 34891 34893
= 1 29704
= 29704 1
+ 254 173
* 34897 260
s 34898
+ 707 254
* 34900 267
s 34901
= 34902 1
+ 261 660
s 34904
= 1 34889
+ 25739 1
+ 25738 1
s 34908
= 34907 34909
spec 11 261 2866
spec 34910 660 34911
refl 34886
law 34913
subst 34906 34886 34905 34912 34914
= 34902 198
* 34900 1
+ 717 440
= 34917 34918
+ 709 5
* 34920 1
+ 31185 59
= 34921 34922
all 34923
spec 80 254 2866
spec 34924 173 34925
spec 34919 260 34926
refl 34899
law 34928
subst 34916 34898 34904 34927 34929
subst 34903 34905 34886 34915 34930
s 9628
= 29704 34932
+ 254 17
s 34934
= 1 34900
addS 254 17
law 34937
refl 34897
law 34939
subst 34936 34897 34935 34938 34940
= 709 198
+ 707 117
= 1 34943
refl 34934
law 34945
subst 34944 34934 132 2866 34946
refl 707
law 34948
subst 34942 132 34934 34947 34949
subst 32534 34935 34897 34941 34950
refl 29675
law 34952
subst 34933 707 34897 34951 34953
subst 34896 34899 34886 34931 34954
subst 34895 29675 34886 34955 34953
refl 34888
law 34957
subst 34894 34886 29675 34956 34958
+ 34868 34879
s 34960
+ 34870 34882
s 34962
= 34963 198
= 1 34890
* 34889 1
* 25739 1
* 28078 1
+ 34967 34968
= 34966 34969
+ 25817 5
* 34971 1
* 25817 1
+ 34973 59
= 34972 34974
all 34975
spec 80 262 2866
spec 34976 660 34977
spec 34970 34859 34978
refl 34887
law 34980
subst 34965 34887 34960 34979 34981
refl 34961
law 34983
subst 34964 34960 34887 34982 34984
addS 34868 34879
law 34986
subst 34885 34961 34888 34985 34987
subst 34885 34888 34864 34959 34988
+ 34870 198
= 34877 34990
= 1 34882
= 34882 1
* 173 34857
* 260 34858
* 34994 34995
* 267 34849
* 1 34997
= 34998 34875
* 254 34848
= 1 35000
= 35000 1
* 173 5
* 254 35003
* 254 17
* 707 35005
= 35006 717
refl 35004
law 35008
subst 35007 35003 260 2866 35009
+ 23291 1365
+ 2324 35011
+ 5 35012
= 1 35006
= 35006 1
+ 5 2324
* 24486 35016
* 32513 32949
= 35018 1
+ 35016 35011
+ 32949 1
+ 17 34262
= 35021 35022
spec 32282 2324 32283
spec 35023 35011 35024
* 51 35016
* 117 35016
+ 35026 35027
* 51 32949
* 132 32949
+ 35029 35030
= 35031 1
+ 35016 35027
+ 32949 35030
= 35034 35021
= 35030 1
+ 1365 23291
spec 25122 23291 25123
* 117 2324
+ 153 35039
* 132 13952
+ 151 35041
= 35042 1
+ 1365 35039
+ 13545 35041
= 35045 25120
= 35041 1
* 5 500
* 17 12280
= 35049 70
refl 35048
law 35051
subst 35050 500 13952 13965 35052
* 1365 17
spec 22630 17 22631
* 153 17
* 151 117
= 35057 1368
refl 35056
law 35059
subst 35058 153 1365 22636 35060
= 1 35057
spec 22643 17 22644
subst 35062 35056 35039 35063 35060
subst 35047 35056 35054 35061 35064
subst 35047 35054 35048 35055 35065
subst 35047 35048 23291 35053 35066
refl 35044
law 35068
subst 35046 35039 23291 35067 35069
+ 1 35041
= 35042 35071
refl 35040
law 35073
subst 35072 153 1365 22636 35074
subst 35043 35044 35037 35070 35075
* 132 25
+ 151 1523
= 35077 35078
spec 14302 5 14303
spec 35079 2324 35080
subst 35036 35040 35037 35076 35081
subst 35036 35037 35011 35038 35082
refl 35033
law 35084
subst 35035 35027 35011 35083 35085
+ 1 35030
= 35031 35087
= 35029 1
* 51 2324
+ 239 35090
+ 17474 33659
= 35092 1
+ 5 35090
+ 17 33659
= 35095 25
spec 56 2324 2866
refl 35094
law 35098
subst 35096 35090 2324 35097 35099
+ 1 33659
= 35092 35101
refl 35091
law 35103
subst 35102 239 5 22564 35104
subst 35093 35094 35016 35100 35105
spec 33679 2324 33680
subst 35089 35091 35016 35106 35107
refl 35028
law 35109
subst 35088 35026 35016 35108 35110
subst 35032 35033 35020 35086 35111
spec 33770 35016 33771
subst 35019 35028 35020 35112 35113
subst 35019 35020 35013 35025 35114
* 24486 35003
* 32513 35005
= 35117 33768
= 35005 1
* 12192 5
* 24486 17
= 35121 1
+ 239 69
+ 17474 500
= 35124 1
+ 5 69
+ 17 500
= 35127 25
refl 35126
law 35129
subst 35128 69 2324 22420 35130
= 35124 34546
refl 35123
law 35133
subst 35132 239 5 22564 35134
subst 35125 35126 35016 35131 35135
spec 24789 5 24790
subst 35122 35123 35016 35136 35137
= 35005 22193
= 254 1
= 1 10654
= 10654 1
= 33271 198
add0 17
law 35144
refl 34757
law 35146
subst 35143 34756 17 35145 35147
addS 17 0
law 35149
subst 35142 34757 173 35148 35150
refl 1359
law 35152
subst 35141 1359 173 35151 35153
subst 35140 1359 12192 24205 35154
refl 35003
law 35156
subst 35139 173 12192 35155 35157
subst 35119 35120 35016 35138 35158
refl 35116
law 35160
subst 35118 35003 35016 35159 35161
* 1 35005
= 35006 35163
subst 35164 254 24486 33284 35009
subst 35015 35116 35017 35162 35165
subst 35015 35017 35013 35115 35166
subst 35014 35004 35013 35167 35009
+ 5 1365
* 12192 35169
+ 17 13545
* 24486 35171
= 35172 1
+ 2324 23291
+ 35169 35174
+ 13952 23306
+ 35171 35176
= 35177 1
+ 1365 35174
+ 5 35179
+ 13545 35176
+ 17 35181
= 35182 25
= 35181 1
+ 2324 35037
+ 13545 23306
+ 13952 35186
= 35187 34262
refl 35185
law 35189
subst 35188 35037 35011 35038 35190
+ 13545 34262
+ 13952 25120
= 35192 35193
+ 13383 8
+ 13383 1
+ 5 35196
= 35195 35197
all 35198
spec 34 1365 2866
spec 35199 2324 35200
spec 35194 23291 35201
subst 35184 35185 35012 35191 35202
refl 35180
law 35204
subst 35183 35179 35012 35203 35205
+ 35171 1
+ 17 25120
= 35207 35208
spec 32282 1365 32283
spec 35209 35174 35210
subst 35178 35180 35013 35206 35211
* 51 35169
* 17 35169
+ 35213 35214
* 51 35171
* 117 35171
+ 35216 35217
= 35218 1
+ 35169 35214
+ 35171 35217
= 35221 35207
= 35217 1
+ 69 23484
+ 500 23486
= 35225 1
+ 2324 23484
+ 13952 23486
= 35228 34262
refl 35227
law 35230
subst 35229 23484 23291 23502 35231
+ 1 23486
= 35225 35233
refl 35224
law 35235
subst 35234 69 2324 22420 35236
subst 35226 35227 35174 35232 35237
* 117 25
+ 500 391
= 35239 35240
spec 23535 5 23536
spec 35241 1365 35242
subst 35223 35224 35174 35238 35243
refl 35220
law 35245
subst 35222 35214 35174 35244 35246
+ 1 35217
= 35218 35248
= 35216 1
+ 239 34332
* 51 13545
+ 17474 35252
= 35253 1
+ 5 34332
+ 17 35252
= 35256 25
spec 56 1365 2866
refl 35255
law 35259
subst 35257 34332 1365 35258 35260
+ 1 35252
= 35253 35262
refl 35251
law 35264
subst 35263 239 5 22564 35265
subst 35254 35255 35169 35261 35266
spec 33679 1365 33680
subst 35250 35251 35169 35267 35268
refl 35215
law 35270
subst 35249 35213 35169 35269 35271
subst 35219 35220 35175 35247 35272
spec 24789 35169 24790
subst 35173 35215 35175 35273 35274
subst 35173 35175 35013 35212 35275
* 12192 34857
* 24486 34848
= 35278 24787
= 34848 1
* 24486 5
* 32513 17
= 35282 1
+ 239 153
+ 17474 151
= 35285 1
+ 5 153
+ 17 151
= 35288 25
refl 35287
law 35290
subst 35289 153 1365 22636 35291
+ 1 151
= 35285 35293
refl 35284
law 35295
subst 35294 239 5 22564 35296
subst 35286 35287 35169 35292 35297
spec 33770 5 33771
subst 35283 35284 35169 35298 35299
= 34848 22193
refl 34857
law 35302
subst 35301 254 24486 33284 35303
subst 35280 35281 35169 35300 35304
refl 35277
law 35306
subst 35279 34857 35169 35305 35307
* 1 34848
= 35000 35309
refl 34994
law 35311
subst 35310 173 12192 35155 35312
subst 35002 35277 35170 35308 35313
subst 35002 35170 35013 35276 35314
subst 35002 35013 35004 35168 35315
subst 35002 35004 261 35010 35316
subst 35001 34994 261 35317 35312
* 25738 1
= 35319 34875
= 1 34997
= 34997 1
* 260 254
* 35323 261
* 267 707
* 35325 25738
* 1 25738
= 35326 35327
spec 22442 254 22443
refl 35324
law 35330
subst 35328 35323 261 35329 35331
= 1 35326
* 35325 1
* 267 717
= 35334 35335
spec 22468 254 22469
spec 35336 261 35337
subst 35333 35324 34995 35338 35331
subst 35322 35324 34817 35332 35339
refl 34995
law 35341
subst 35321 34995 34817 35340 35342
refl 34818
law 35344
subst 35320 34817 34995 35343 35345
subst 34999 261 34994 35318 35346
* 34848 1
* 28078 35348
* 35000 2075
= 35349 35350
* 29634 59
* 714 3094
= 35352 35353
all 35354
* 31182 59
* 5288 70
= 35356 35357
all 35358
all 35359
spec 506 173 2866
spec 35360 260 35361
spec 35355 34857 35362
spec 35351 34858 35363
subst 34993 34996 34818 35347 35364
refl 34879
law 35366
subst 34992 34879 34818 35365 35367
refl 34873
law 35369
subst 34991 34818 34879 35368 35370
subst 34878 34881 34864 34989 35371
+ 34870 1
= 34871 35373
refl 34869
law 35375
subst 35374 34816 34819 2866 35376
subst 34872 34873 34864 35372 35377
+ 34850 1
* 25739 35379
+ 34870 34967
= 35380 35381
* 25817 8
+ 34839 34973
= 35383 35384
all 35385
spec 74 262 2866
spec 35386 34859 35387
spec 35382 1 35388
subst 34867 34869 34864 35378 35389
mp 34865 34866 35390
intro 35391
mp 34856 34861 35392
intro 35393
mp 34847 2866 35394
intro 35395
gen 35396
mp 34822 34838 35397
intro 35398
dne 35399
mp 34815 2866 35400
intro 35401
gen 35402
mp 34717 34806 35403
intro 35404
dne 35405
mp 34714 2866 35406
intro 35407
gen 35408
mp 529 2866 35409
intro 35410
dne 35411
intro 35412
intro 35413
intro 35414
intro 35415
gen 35416
gen 35417
gen 35418
gen 35419
mp 552 34704 35420
intro 35421
* 12280 69
= 35423 1
* 117 83
* 117 69
* 132 35426
= 35427 1
* 117 23649
* 151 153
= 1 35430
spec 22643 70 22644
refl 502
law 35433
subst 35431 502 35429 35432 35434
= 35427 1523
= 35426 1
= 1 24036
= 24036 1
= 24036 70
refl 23649
law 35441
subst 35440 70 22193 22202 35442
subst 35439 34649 34518 34668 35443
subst 35438 23649 34518 35444 35442
* 17 64
= 35039 1
* 1 69
= 35048 59
refl 35448
law 35450
subst 35449 69 2324 22420 35451
* 22193 5
spec 23509 5 23510
* 70 5
= 35056 22193
refl 35455
law 35457
subst 35456 70 22193 22202 35458
= 1 35056
spec 22411 5 23520
subst 35460 35455 35446 35461 35458
subst 35447 35455 35453 35459 35462
subst 35447 35453 35448 35454 35463
subst 35447 35448 34518 35452 35464
= 35426 391
refl 83
law 35467
subst 35466 59 64 23658 35468
subst 35437 35446 34518 35465 35469
subst 35437 34518 23649 35445 35470
refl 35425
law 35472
subst 35436 83 23649 35471 35473
subst 35428 35429 502 35435 35474
spec 13972 59 13973
subst 35424 35425 502 35475 35476
gen 35477
gen 35478
gen 35479
gen 35480
mp 507 35422 35481
intro 35482
spec 489 1 2866
mp 382 35484 2866
* 173 1
* 17 13650
s 35487
= 35486 35488
imp 35489 89
all 35490
imp 35491 89
s 59
* 6 35493
= 35494 493
spec 35490 35493 2866
s 64
* 198 35497
* 1 1361
s 35499
= 35498 35500
subst 12278 5 198 2866 13337
* 6 5
s 35503
* 28929 35504
= 35505 1
+ 1361 35499
+ 1361 35507
+ 1361 35508
+ 1 35509
+ 1 35510
+ 1 35511
+ 51 35512
+ 51 35513
* 198 198
* 198 35515
s 35516
* 6 6
* 6 35518
s 35519
= 1 35520
= 35520 1
+ 35513 51
+ 491 492
+ 491 35524
+ 491 35525
+ 5 35526
+ 5 35527
+ 5 35528
+ 51 35529
+ 35530 51
= 35531 1
+ 35512 51
+ 51 35533
+ 35529 51
+ 51 35535
= 35536 238
= 35535 1
+ 51 35511
+ 1 35539
spec 33709 35511 33711
+ 35511 51
+ 1 35542
+ 35528 51
+ 5 35544
= 35545 8
= 35544 1
+ 51 35510
+ 1 35548
spec 33709 35510 33711
+ 35510 51
+ 1 35551
+ 35527 51
+ 5 35553
= 35554 8
= 35553 1
+ 51 35509
+ 1 35557
spec 33709 35509 33711
+ 35509 51
+ 1 35560
+ 35526 51
+ 5 35562
= 35563 8
= 35562 1
+ 51 35508
+ 1361 35566
+ 491 238
+ 491 1
+ 51 35569
= 35568 35570
+ 13650 8
+ 13650 1
+ 5 35573
= 35572 35574
all 35575
spec 34 1361 2866
spec 35576 51 35577
spec 35571 35508 35578
+ 35508 51
+ 1361 35580
+ 35525 51
+ 491 35582
= 35583 35569
= 35582 1
+ 51 35507
+ 1361 35586
spec 35571 35507 35578
+ 35507 51
+ 1361 35589
+ 35524 51
+ 491 35591
= 35592 35569
= 35591 1
+ 51 35499
+ 1361 35595
spec 35571 35499 35578
+ 35499 51
+ 1361 35598
+ 492 51
+ 491 35600
= 35601 35569
+ 492 1
+ 1 492
= 35603 35604
spec 15 35499 2866
spec 35605 51 35606
refl 35599
law 35608
subst 35602 35598 35595 35607 35609
+ 35524 1
+ 491 35603
= 35611 35612
+ 13650 5
+ 35614 1
= 35615 35572
all 35616
spec 23 1361 2866
spec 35617 35499 35618
spec 35613 51 35619
subst 35594 35599 35596 35610 35620
subst 35594 35596 35586 35597 35621
refl 35590
law 35623
subst 35593 35589 35586 35622 35624
+ 35525 1
+ 491 35611
= 35626 35627
spec 35617 35507 35618
spec 35628 51 35629
subst 35585 35590 35587 35625 35630
subst 35585 35587 35566 35588 35631
refl 35581
law 35633
subst 35584 35580 35566 35632 35634
+ 35526 1
+ 491 35626
= 35636 35637
spec 35617 35508 35618
spec 35638 51 35639
subst 35565 35581 35567 35635 35640
subst 35565 35567 35557 35579 35641
refl 35561
law 35643
subst 35564 35560 35557 35642 35644
+ 35527 1
+ 5 35636
= 35646 35647
spec 22 35509 32324
spec 35648 51 35649
subst 35556 35561 35558 35645 35650
subst 35556 35558 35548 35559 35651
refl 35552
law 35653
subst 35555 35551 35548 35652 35654
+ 35528 1
+ 5 35646
= 35656 35657
spec 22 35510 32324
spec 35658 51 35659
subst 35547 35552 35549 35655 35660
subst 35547 35549 35539 35550 35661
refl 35543
law 35663
subst 35546 35542 35539 35662 35664
+ 35529 1
+ 5 35656
= 35666 35667
spec 22 35511 32324
spec 35668 51 35669
subst 35538 35543 35540 35665 35670
subst 35538 35540 35513 35541 35671
refl 35534
law 35673
subst 35537 35533 35513 35672 35674
+ 35530 1
+ 51 35666
= 35676 35677
spec 5661 35512 5662
spec 35678 51 35679
subst 35532 35534 35514 35675 35680
s 35513
= 1 35531
+ 35513 0
s 35684
+ 35530 0
s 35686
= 35687 198
add0 35513
law 35689
refl 35685
law 35691
subst 35688 35684 35513 35690 35692
addS 35513 0
law 35694
subst 35532 35685 35682 35693 35695
refl 35523
law 35697
subst 35683 35523 35682 35696 35698
= 35520 198
= 35519 1
+ 1 1361
+ 1 35702
+ 51 35703
* 238 35704
+ 5 491
+ 5 35706
+ 51 35707
* 5481 35708
= 35709 1
+ 1 35508
+ 35704 35711
+ 5 35525
+ 35708 35713
= 35714 1
+ 35703 35711
+ 51 35716
+ 35707 35713
+ 51 35718
= 35719 238
= 35718 1
+ 35702 35711
+ 1 35722
+ 35706 35713
+ 5 35724
= 35725 8
= 35724 1
+ 1361 35711
+ 1 35728
+ 491 35713
+ 5 35730
= 35731 8
+ 491 8
+ 5 35569
= 35733 35734
spec 35576 1 35577
spec 35735 35508 35736
refl 35729
law 35738
subst 35732 35728 35510 35737 35739
+ 35706 1
= 35741 35734
spec 22 1361 32324
spec 35742 35711 35743
subst 35727 35729 35511 35740 35744
refl 35723
law 35746
subst 35726 35722 35511 35745 35747
+ 35707 1
+ 5 35741
= 35749 35750
spec 22 35702 32324
spec 35751 35711 35752
subst 35721 35723 35512 35748 35753
refl 35717
law 35755
subst 35720 35716 35512 35754 35756
+ 35708 1
+ 51 35749
= 35758 35759
spec 5661 35703 5662
spec 35760 35711 35761
subst 35715 35717 35513 35757 35762
* 51 35704
* 1 35704
+ 35764 35765
* 51 35708
* 5 35708
+ 35767 35768
= 35769 1
+ 35704 35765
+ 35708 35768
= 35772 35758
= 35768 1
* 1 35703
+ 52 35775
* 5 35707
+ 32375 35777
= 35778 1
+ 1 35775
+ 5 35777
= 35781 8
= 35777 1
* 1 35702
+ 1361 35784
* 5 35706
+ 491 35786
= 35787 35569
* 5 8
+ 491 59
= 35789 35790
spec 73 1 32423
spec 35791 1361 35792
refl 35785
law 35794
subst 35788 35784 35507 35793 35795
spec 35791 35702 35792
subst 35783 35785 35508 35796 35797
refl 35780
law 35799
subst 35782 35775 35508 35798 35800
+ 1 35777
= 35778 35802
refl 35776
law 35804
subst 35803 52 1 32431 35805
subst 35779 35780 35711 35801 35806
spec 32438 35703 32439
subst 35774 35776 35711 35807 35808
refl 35771
law 35810
subst 35773 35765 35711 35809 35811
+ 1 35768
= 35769 35813
= 35767 1
* 51 35703
+ 22775 35816
* 51 35707
+ 22775 35818
= 35819 1
+ 51 35816
+ 51 35818
= 35822 238
= 35818 1
* 51 35702
+ 55 35825
* 51 35706
+ 239 35827
= 35828 1
+ 1 35825
+ 5 35827
= 35831 8
= 35827 1
* 51 1361
+ 55 35834
* 51 491
+ 239 35836
= 35837 1
+ 1 35834
+ 5 35836
= 35840 8
spec 56 1361 2866
refl 35839
law 35843
subst 35841 35834 1361 35842 35844
+ 1 35836
= 35837 35846
refl 35835
law 35848
subst 35847 55 1 32880 35849
subst 35838 35839 35702 35845 35850
spec 24778 1 24779
spec 24777 1361 35852
subst 35833 35835 35702 35851 35853
refl 35830
law 35855
subst 35832 35825 35702 35854 35856
+ 1 35827
= 35828 35858
refl 35826
law 35860
subst 35859 55 1 32880 35861
subst 35829 35830 35703 35857 35862
spec 24777 35702 35852
subst 35824 35826 35703 35863 35864
refl 35821
law 35866
subst 35823 35816 35703 35865 35867
+ 1 35818
= 35819 35869
refl 35817
law 35871
subst 35870 22775 51 22805 35872
subst 35820 35821 35704 35868 35873
spec 24774 35703 24780
subst 35815 35817 35704 35874 35875
refl 35766
law 35877
subst 35814 35764 35704 35876 35878
subst 35770 35771 35712 35812 35879
spec 5485 1 5486
spec 5484 35704 35881
subst 35710 35766 35712 35880 35882
subst 35710 35712 35513 35763 35883
* 238 35515
* 5481 35518
= 35886 5482
= 35518 1
* 238 238
* 5481 5481
= 35890 1
+ 238 35702
spec 5660 35702 34773
* 1 238
+ 24772 35894
* 51 5481
* 5 5481
+ 35896 35897
= 35898 1
+ 238 35894
+ 5481 35897
= 35901 5658
= 35897 1
+ 52 1361
+ 32375 491
+ 1 491
= 35905 35906
refl 35904
law 35908
subst 35907 52 1 32431 35909
spec 32438 1 32439
subst 35903 35904 35702 35910 35911
refl 35900
law 35913
subst 35902 35894 35702 35912 35914
+ 1 35897
= 35898 35916
= 35896 1
+ 22775 239
= 35919 1
+ 51 55
+ 51 239
= 35922 238
refl 35921
law 35924
subst 35923 55 1 32880 35925
+ 1 239
= 35919 35927
refl 24773
law 35929
subst 35928 22775 51 22805 35930
subst 35920 35921 238 35926 35931
spec 24774 1 24780
subst 35918 24773 238 35932 35933
refl 35895
law 35935
subst 35917 24772 238 35934 35936
subst 35899 35900 35892 35915 35937
spec 5484 238 35881
subst 35891 35895 35892 35938 35939
subst 35891 35892 35704 35893 35940
* 238 198
* 5481 6
= 35943 5482
refl 35942
law 35945
subst 35944 198 238 34795 35946
* 1 6
= 35518 35948
refl 35515
law 35950
subst 35949 198 238 34795 35951
subst 35888 35942 35889 35947 35952
subst 35888 35889 35704 35941 35953
refl 35885
law 35955
subst 35887 35515 35704 35954 35956
* 1 35518
= 35519 35958
refl 35516
law 35960
subst 35959 198 238 34795 35961
subst 35701 35885 35705 35957 35962
subst 35701 35705 35513 35884 35963
refl 35517
law 35965
subst 35700 35516 35513 35964 35966
subst 35522 35682 35523 35699 35967
subst 35522 35523 35514 35681 35968
subst 35521 35517 35514 35969 35966
+ 51 35702
* 5656 35971
+ 51 5481
+ 51 35706
* 35973 35974
= 35975 1
+ 1 35711
+ 51 35977
+ 35971 35978
+ 5 35713
+ 51 35980
+ 35974 35981
= 35982 1
+ 35702 35978
+ 51 35984
+ 35706 35981
+ 51 35986
= 35987 238
= 35986 1
+ 1361 35978
+ 1 35990
+ 491 35981
+ 5 35992
= 35993 8
= 35992 1
+ 1361 35977
+ 51 35996
+ 491 35980
+ 51 35998
= 35999 238
= 35998 1
spec 35735 35711 35736
subst 36001 35729 35511 35740 36002
refl 35997
law 36004
subst 36000 35996 35511 36003 36005
spec 35571 35977 35578
subst 35995 35997 35539 36006 36007
refl 35991
law 36009
subst 35994 35990 35539 36008 36010
spec 35742 35978 35743
subst 35989 35991 35540 36011 36012
subst 35989 35540 35513 35541 36013
refl 35985
law 36015
subst 35988 35984 35513 36014 36016
+ 35974 1
+ 51 35741
= 36018 36019
spec 5661 35702 5662
spec 36020 35978 36021
subst 35983 35985 35514 36017 36022
* 51 35971
* 238 35971
+ 36024 36025
* 51 35974
* 5481 35974
+ 36027 36028
= 36029 1
+ 35971 36025
+ 35974 36028
= 36032 36018
= 36028 1
+ 1 35507
+ 35971 36035
+ 5 35524
+ 35974 36037
= 36038 1
+ 35702 36035
+ 51 36040
+ 35706 36037
+ 51 36042
= 36043 238
= 36042 1
+ 1361 36035
+ 1 36046
+ 491 36037
+ 5 36048
= 36049 8
spec 35735 35507 35736
refl 36047
law 36052
subst 36050 36046 35711 36051 36053
spec 35742 36035 35743
subst 36045 36047 35977 36054 36055
refl 36041
law 36057
subst 36044 36040 35977 36056 36058
spec 36020 36035 36021
subst 36039 36041 35978 36059 36060
* 1 35971
+ 36024 36062
* 5 35974
+ 36027 36064
= 36065 1
+ 35971 36062
+ 35974 36064
= 36068 36018
= 36064 1
+ 52 35784
+ 32375 35786
= 36072 1
+ 1 35784
+ 5 35786
= 36075 8
refl 36074
law 36077
subst 36076 35784 35507 35793 36078
+ 1 35786
= 36072 36080
refl 36071
law 36082
subst 36081 52 1 32431 36083
subst 36073 36074 36035 36079 36084
spec 32438 35702 32439
subst 36070 36071 36035 36085 36086
refl 36067
law 36088
subst 36069 36062 36035 36087 36089
+ 1 36064
= 36065 36091
= 36027 1
+ 22775 35825
+ 22775 35827
= 36095 1
+ 51 35825
+ 51 35827
= 36098 238
refl 36097
law 36100
subst 36099 35825 35702 35854 36101
= 36095 35858
refl 36094
law 36104
subst 36103 22775 51 22805 36105
subst 36096 36097 35971 36102 36106
spec 24774 35702 24780
subst 36093 36094 35971 36107 36108
refl 36063
law 36110
subst 36092 36024 35971 36109 36111
subst 36066 36067 36036 36090 36112
spec 5484 35971 35881
subst 36034 36063 36036 36113 36114
subst 36034 36036 35978 36061 36115
refl 36031
law 36117
subst 36033 36025 35978 36116 36118
+ 1 36028
= 36029 36120
refl 36026
law 36122
subst 36121 36024 35971 36109 36123
subst 36030 36031 35979 36119 36124
* 35973 1
+ 55 5482
= 36126 36127
spec 5485 238 5486
spec 36128 35971 36129
subst 35976 36026 35979 36125 36130
subst 35976 35979 35514 36023 36131
* 198 1
s 36133
* 5656 36134
* 35973 35504
= 36136 36126
= 35504 1
+ 35702 51
+ 35706 51
= 36140 1
+ 51 1361
+ 1 36142
spec 33709 1361 33711
+ 1361 51
+ 1 36145
+ 491 51
+ 5 36147
= 36148 8
= 35569 35906
spec 15 1361 2866
spec 36150 51 36151
refl 36146
law 36153
subst 36149 36145 36142 36152 36154
spec 35742 51 35743
subst 36141 36146 36143 36155 36156
subst 36141 36143 35971 36144 36157
s 35702
= 1 36140
+ 35702 0
s 36161
+ 35706 0
s 36163
= 36164 198
add0 35702
law 36166
refl 36162
law 36168
subst 36165 36161 35702 36167 36169
addS 35702 0
law 36171
subst 36141 36162 36159 36170 36172
refl 36139
law 36174
subst 36160 36139 36159 36173 36175
= 35504 198
= 35503 1
* 238 1
* 5481 5
= 36180 1
+ 55 1361
+ 239 491
= 36183 35906
refl 36182
law 36185
subst 36184 55 1 32880 36186
spec 5484 1 35881
subst 36181 36182 35702 36187 36188
= 35503 64
refl 36133
law 36191
subst 36190 198 238 34795 36192
subst 36178 36179 35702 36189 36193
refl 36134
law 36195
subst 36177 36133 35702 36194 36196
subst 36138 36159 36139 36176 36197
subst 36138 36139 35971 36158 36198
refl 36135
law 36200
subst 36137 36134 35971 36199 36201
* 1 35504
= 35505 36203
s 198
= 28929 1
+ 238 51
+ 5481 51
= 36208 1
+ 51 1380
+ 51 12187
= 36211 238
refl 36210
law 36213
subst 36212 1380 238 34778 36214
spec 5660 51 34773
subst 36209 36210 5656 36215 36216
s 238
= 1 36208
+ 238 0
s 36220
+ 5481 0
s 36222
= 36223 198
add0 238
law 36225
refl 36221
law 36227
subst 36224 36220 238 36226 36228
addS 238 0
law 36230
subst 36209 36221 36218 36229 36231
refl 36207
law 36233
subst 36219 36207 36218 36232 36234
= 28929 198
refl 36205
law 36237
subst 36236 198 238 34795 36238
subst 36206 36218 36207 36235 36239
subst 36206 36207 5656 36217 36240
* 36205 36134
refl 36242
law 36243
subst 36204 36205 5656 36241 36244
subst 35506 36135 35972 36202 36245
subst 35506 35972 35514 36132 36246
subst 35506 35514 35517 35970 36247
subst 35501 198 5 35502 36248
mp 35495 35496 36249
intro 36250
mp 35492 2866 36251
intro 36252
gen 36253
mp 201 35485 36254
intro 36255
dne 36256
intro 36257
gen 36258
mp 499 35483 36259
intro 36260
spec 203 1 2866
= 0 1
imp 36263 89
imp 382 36264
spec 194 0 2866
spec 36265 1 36266
mp 382 36267 2866
subst 13343 1 0 2866 13351
mp 36263 36268 36269
intro 36270
mp 197 36262 36271
intro 36272
gen 36273
mp 490 36261 36274
intro 36275
imp 468 89
all 36277
= 30993 17
imp 36279 89
all 36280
imp 36281 89
imp 36282 89
imp 282 36283
imp 36284 89
imp 36285 89
all 36286
imp 36287 89
* 198 5
spec 452 36289 2866
spec 36288 17 36290
imp 292 89
all 36292
imp 36293 89
spec 36292 1 2866
imp 31000 292
* 532 1
+ 36297 5
= 36298 260
imp 36299 89
all 36300
imp 36301 89
imp 36302 89
imp 25211 36303
imp 36304 89
imp 36305 25220
all 36306
= 461 267
imp 36308 89
all 36309
imp 36310 89
imp 36311 89
imp 459 36312
imp 36313 89
imp 36314 25230
all 36315
all 36316
spec 481 117 2866
spec 36317 17 36318
spec 36307 5 36319
spec 36296 1 36320
mp 468 36321 2866
mp 477 36295 36322
intro 36323
mp 36294 2866 36324
intro 36325
gen 36326
mp 36278 36291 36327
intro 36328
dne 36329
gen 36330
gen 36331
gen 36332
mp 488 36276 36333
intro 36334
mp 467 2866 31127
intro 36336
dne 36337
mp 459 2866 36338
mp 465 2866 2866
intro 36340
intro 36341
mp 467 2866 36342
intro 36343
dne 36344
spec 612 1 2866
= 1 31140
subst 36347 461 132 2866 31148
subst 26597 461 470 31149 36348
mp 471 36346 36349
intro 36350
mp 614 2866 36351
intro 36352
gen 36353
mp 464 36345 36354
intro 36355
dne 36356
mp 474 36339 36357
intro 36358
intro 36359
gen 36360
gen 36361
gen 36362
gen 36363
mp 482 36335 36364
intro 36365
= 441 173
imp 36367 89
all 36368
imp 36369 89
imp 36370 89
imp 439 36371
imp 36372 89
imp 36373 89
all 36374
imp 36375 89
imp 451 36376
all 36377
= 7 173
imp 36379 89
all 36380
imp 36381 89
+ 35486 5
= 36383 0
imp 36384 89
all 36385
imp 36386 89
imp 36387 89
imp 36382 36388
imp 36389 89
imp 36390 89
all 36391
imp 36392 89
ind 451
+ 58 0
= 36395 0
imp 36396 89
all 36397
imp 36398 89
imp 36399 89
imp 373 36400
imp 36401 89
spec 36391 0 2866
mp 373 2866 34719
* 198 0
+ 36405 0
= 36406 0
spec 36397 0 2866
* 6 0
+ 36409 0
= 36410 1
mul0 198
law 36412
add0 36405
law 36414
subst 36411 36405 0 36413 36415
mp 36407 36408 36416
intro 36417
mp 36399 36404 36418
intro 36419
mp 36402 36403 36420
intro 36421
mp 36393 36394 36422
+ 717 5
= 36424 254
imp 36425 89
all 36426
imp 36427 89
imp 36428 89
imp 33873 36429
imp 36430 89
imp 36431 89
all 36432
imp 36433 89
mp 445 2866 2866
intro 36435
intro 36436
mp 447 2866 36437
intro 36438
dne 36439
+ 31185 5
= 36441 707
imp 36442 89
all 36443
imp 36444 89
imp 36445 89
imp 33964 36446
imp 36447 89
imp 36448 89
all 36449
imp 36450 89
= 6 254
imp 36452 89
s 173
+ 36454 1
= 36455 707
imp 36456 89
all 36457
imp 36458 89
+ 717 173
= 36460 254
imp 36461 89
all 36462
imp 36463 89
imp 36464 89
imp 36459 36465
imp 36466 89
spec 36449 6 2866
imp 34752 89
= 28230 5
imp 36470 89
all 36471
imp 36472 89
imp 36469 36473
imp 30352 36474
spec 215 6 2866
spec 36475 254 36476
mp 30306 36477 2866
mp 36453 36478 2866
mp 36459 2866 36479
+ 440 6
= 36481 173
spec 36462 1 2866
+ 714 173
= 36484 1
s 441
s 31171
= 36487 198
refl 36486
law 36489
subst 36488 441 17 2866 36490
addS 440 5
law 36492
subst 36485 36486 173 36491 36493
mp 36482 36483 36494
intro 36495
mp 36464 36480 36496
intro 36497
mp 36467 36468 36498
intro 36499
mp 36451 2866 36500
intro 36501
+ 717 0
= 36503 254
imp 36504 89
all 36505
imp 36506 89
imp 36507 89
imp 31930 36508
imp 36509 89
spec 36449 0 2866
spec 373 117 2866
mp 31930 2866 36512
* 254 198
+ 36514 0
= 36515 173
spec 36505 198 2866
+ 31610 0
= 36518 1
+ 440 254
= 31454 1
+ 64 1
+ 64 173
= 36522 36523
= 1 707
= 1 173
refl 6
law 36527
subst 36526 6 254 2866 36528
refl 254
law 36530
subst 36525 254 6 36529 36531
+ 58 6
refl 36533
law 36534
subst 36524 6 254 36532 36535
subst 36521 36481 173 36494 36536
mulS 254 1
law 36538
add0 36514
law 36540
subst 36519 36514 36520 36539 36541
subst 36519 36520 173 36537 36542
mp 36516 36517 36543
intro 36544
mp 36507 36513 36545
intro 36546
mp 36510 36511 36547
intro 36548
mp 36451 2866 36549
intro 36550
mp 36453 36502 36551
intro 36552
dne 36553
mp 36451 2866 36554
intro 36555
gen 36556
mp 444 36440 36557
intro 36558
dne 36559
intro 36560
mp 447 2866 31343
intro 36562
dne 36563
mp 439 36561 36564
mp 36434 2866 36565
intro 36566
gen 36567
mp 450 2866 36568
intro 36569
dne 36570
intro 36571
gen 36572
mp 36378 36423 36573
gen 36574
mp 453 36366 36575
intro 36576
= 8 254
imp 36578 89
all 36579
imp 36580 89
imp 36581 421
imp 382 36582
all 36583
imp 36584 425
imp 36585 89
imp 36586 89
imp 382 36587
imp 36588 89
imp 36589 89
all 36590
imp 36591 89
imp 433 36592
all 36593
imp 2101 421
imp 382 36595
all 36596
imp 36597 205
imp 36598 89
imp 36599 89
imp 382 36600
imp 36601 89
imp 36602 89
all 36603
imp 36604 89
ind 433
= 59 173
imp 36607 89
all 36608
imp 36609 89
imp 2101 36610
imp 382 36611
all 36612
imp 107 89
imp 36613 36614
imp 36615 89
imp 36616 89
imp 373 36617
imp 36618 89
spec 36603 198 2866
= 238 0
imp 36621 89
all 36622
imp 36623 89
spec 186 0 2866
imp 113 382
imp 378 36626
all 36627
spec 130 51 2866
spec 36628 1 36629
spec 36627 0 36630
mp 382 36631 2866
mp 2101 36632 2866
mp 36624 36625 36633
intro 36634
dne 36635
intro 36636
intro 36637
gen 36638
mp 36613 2866 36639
mp 107 36640 30975
intro 36641
mp 36616 36404 36642
intro 36643
mp 36619 36620 36644
intro 36645
mp 36605 36606 36646
= 8 707
imp 36648 89
all 36649
imp 36650 89
imp 36651 421
imp 382 36652
all 36653
imp 769 89
imp 36654 36655
imp 36656 89
imp 36657 89
imp 382 36658
imp 36659 89
imp 36660 89
all 36661
imp 36662 89
* 5 173
= 238 36664
imp 36665 89
all 36666
imp 36667 89
* 17 254
= 59 36669
imp 36670 89
all 36671
imp 36672 89
imp 36581 36673
imp 382 36674
all 36675
= 118 36664
imp 36677 89
all 36678
imp 36679 89
imp 36680 89
imp 36676 36681
imp 36682 89
imp 36683 89
imp 36668 36684
imp 36685 89
spec 36661 35948 2866
= 238 173
imp 36688 89
all 36689
imp 36690 89
spec 389 1 2866
spec 388 6 36692
mp 382 36693 2866
spec 373 5 2866
mp 36691 36694 36695
mp 36668 2866 36696
imp 36526 89
= 70 117
imp 36699 89
all 36700
imp 36701 89
= 70 153
imp 36703 89
all 36704
imp 36705 89
imp 36702 36706
spec 402 1 2866
spec 401 5 36708
spec 36707 173 36709
imp 515 567
imp 382 36711
spec 36712 1 2866
mp 382 36713 2866
spec 404 17 34085
spec 214 173 31716
mp 36581 36716 2866
mp 36698 36717 2866
mp 439 36715 36718
mp 417 36714 36719
mp 421 36710 36720
mp 36673 2866 36721
intro 36722
= 64 36664
spec 36671 5 2866
= 22193 36669
subst 13343 1 173 2866 13351
* 1 254
= 440 36728
spec 66 173 2866
spec 36729 5 36730
subst 36726 173 1 36727 36731
mp 36724 36725 36732
intro 36733
mp 36673 2866 36734
intro 36735
mp 36698 36723 36736
intro 36737
dne 36738
intro 36739
intro 36740
gen 36741
mp 36676 2866 36742
= 8 36664
imp 36744 89
all 36745
imp 36746 89
spec 30106 1 30107
spec 31875 35948 36748
mp 126 36749 2866
spec 412 1 2866
spec 411 6 36751
mp 36691 36752 36695
mp 36747 36750 36753
mp 36680 36743 36754
intro 36755
mp 36683 36697 36756
intro 36757
mp 36686 36687 36758
intro 36759
intro 36760
mp 126 2866 2866
intro 36762
intro 36763
mp 426 2866 36764
intro 36765
dne 36766
mp 126 36761 36767
intro 36768
mp 424 2866 2866
intro 36770
intro 36771
mp 426 2866 36772
intro 36773
dne 36774
mp 424 36769 36775
intro 36776
mp 427 2866 2866
intro 36778
intro 36779
mp 429 2866 36780
intro 36781
dne 36782
mp 427 36777 36783
intro 36784
mp 429 2866 30263
intro 36786
dne 36787
mp 382 36785 36788
intro 36789
mp 430 36790 2866
mp 36663 2866 36791
intro 36792
gen 36793
mp 432 2866 36794
intro 36795
dne 36796
intro 36797
gen 36798
mp 36594 36647 36799
gen 36800
mp 435 36577 36801
intro 36802
+ 24489 1
= 36804 69
imp 36805 89
all 36806
imp 36807 89
= 25 24489
imp 36809 89
all 36810
imp 36811 89
= 118 24491
imp 36813 89
all 36814
imp 36815 89
+ 24491 1
= 36817 5
imp 36818 89
all 36819
imp 36820 89
imp 36821 126
imp 36816 36822
spec 31876 32375 31877
spec 36823 59 36824
= 5 32375
spec 31719 32375 31720
= 1 24489
refl 32375
law 36829
subst 36828 32375 5 32395 36830
mp 36826 36827 36831
mp 36812 36825 36832
= 36817 153
imp 36834 89
all 36835
imp 36836 89
imp 382 36837
imp 33895 36838
= 152 2507
imp 36840 89
all 36841
imp 36842 89
imp 113 36843
imp 31922 36844
all 36845
= 9649 117
imp 36847 89
all 36848
imp 36849 89
= 14827 153
imp 36851 89
all 36852
imp 36853 89
imp 113 36854
imp 36850 36855
all 36856
all 36857
spec 162 5 2866
spec 36858 5 36859
spec 36846 51 36860
spec 36839 1 36861
mp 30298 36862 30300
mp 382 36863 2866
mp 36808 36833 36864
intro 36865
gen 36866
gen 36867
mp 413 36803 36868
intro 36869
+ 1359 1
= 36871 12187
imp 36872 89
all 36873
imp 36874 89
= 10141 18
imp 36876 89
all 36877
imp 36878 89
imp 36879 31873
all 36880
spec 171 5 2866
spec 36881 1 36882
spec 169 51 36883
= 174 12187
imp 36885 89
all 36886
imp 36887 89
= 36871 173
imp 36889 89
all 36890
imp 36891 89
+ 10654 1
= 36893 254
imp 36894 89
all 36895
imp 36896 89
= 36893 5
imp 36898 89
all 36899
imp 36900 89
imp 30352 36901
imp 36897 36902
+ 32535 1
= 36904 17
imp 36905 89
all 36906
imp 36907 89
= 36904 5
imp 36909 89
all 36910
imp 36911 89
imp 113 36912
imp 36908 36913
all 36914
spec 130 12187 2866
spec 36915 6 36916
spec 36903 1380 36917
= 12187 6
imp 34754 36901
spec 115 12187 2866
spec 36920 6 36921
subst 36526 6 5481 34766 36528
subst 34754 5481 6 36923 12217
mp 36919 36922 36924
mp 36892 36918 36925
= 7 12187
imp 36927 89
all 36928
imp 36929 89
= 255 173
imp 36931 89
all 36932
imp 36933 89
imp 191 30352
imp 36934 36935
spec 30361 198 30362
spec 36936 1380 36937
mp 178 36938 2866
= 198 1380
imp 34776 191
spec 115 198 2866
spec 36941 1380 36942
subst 34779 1380 238 34778 34793
subst 34776 238 1380 36944 34795
mp 36940 36943 36945
mp 36930 36939 36946
mp 36888 36926 36947
mp 36875 36884 36948
intro 36949
gen 36950
gen 36951
mp 406 36870 36952
intro 36953
= 1523 500
imp 36955 89
all 36956
imp 36957 89
* 117 64
= 36959 69
spec 36956 64 2866
* 132 2324
= 36962 1
* 391 5
* 2507 17
= 36965 22193
refl 36964
law 36967
subst 36966 391 17 2866 36968
= 1 36965
spec 13501 5 23734
subst 36970 36964 36959 36971 36968
subst 36963 36964 69 36969 36972
mp 36960 36961 36973
intro 36974
mp 36958 2866 36975
intro 36976
gen 36977
mp 394 2866 36978
intro 36979
dne 36980
intro 36981
gen 36982
gen 36983
gen 36984
mp 403 36954 36985
intro 36986
+ 22775 1
= 36988 69
imp 36989 89
all 36990
imp 36991 89
= 238 22775
imp 36993 89
all 36994
imp 36995 89
= 36988 5
imp 36997 89
all 36998
imp 36999 89
imp 37000 382
imp 36996 37001
spec 36628 22775 36629
spec 37002 59 37003
= 51 22775
= 51 1
imp 37006 382
spec 115 51 2866
spec 37007 22775 37008
= 1 22775
refl 22775
law 37011
subst 37010 22775 51 22805 37012
mp 37005 37009 37013
mp 36996 37004 37014
= 36988 153
imp 37016 89
all 37017
imp 37018 89
imp 382 37019
imp 641 37020
= 31941 2507
imp 37022 89
all 37023
imp 37024 89
imp 113 37025
imp 511 37026
all 37027
spec 31956 5 31957
spec 37028 51 37029
spec 37021 1 37030
mp 378 37031 2866
mp 382 37032 2866
mp 36992 37015 37033
intro 37034
intro 37035
gen 37036
gen 37037
mp 390 36987 37038
intro 37039
imp 102 373
spec 180 0 2866
spec 37041 1 37042
mp 102 37043 15006
gen 37044
mp 374 37040 37045
intro 37046
= 51 230
imp 37048 89
all 37049
imp 37050 89
imp 37051 89
imp 228 37052
imp 37053 89
= 51 269
imp 37055 89
all 37056
imp 37057 89
imp 37058 89
imp 266 37059
imp 37060 89
+ 9767 2073
s 37062
+ 37063 1
= 37064 302
imp 37065 89
all 37066
imp 37067 89
+ 307 37062
= 51 37069
imp 37070 89
all 37071
imp 37072 89
imp 37073 89
imp 37068 37074
imp 37075 89
+ 17 9638
s 37077
+ 37078 1
= 37079 321
imp 37080 89
all 37081
imp 37082 89
+ 326 37077
= 283 37084
imp 37085 89
all 37086
imp 37087 89
imp 37088 89
imp 37083 37089
imp 37090 89
imp 37091 89
imp 37076 37092
imp 37093 89
imp 292 37094
imp 37061 37095
imp 259 37096
all 37097
all 37098
all 37099
imp 37054 344
imp 37101 89
imp 37102 89
imp 37100 37103
imp 37104 89
imp 37105 89
imp 253 37106
imp 37107 89
imp 37108 89
imp 37054 37109
imp 37110 89
imp 37111 89
all 37112
imp 37113 89
imp 37114 89
all 37115
imp 37116 89
imp 37117 89
all 37118
imp 37119 89
spec 365 51 2866
s 22775
= 222 37122
imp 37123 89
all 37124
imp 37125 89
* 1 37122
+ 37127 51
= 51 37128
imp 37129 89
all 37130
imp 37131 89
imp 37132 89
imp 37126 37133
imp 37134 89
* 254 51
s 37136
= 174 37137
imp 37138 89
all 37139
imp 37140 89
* 1 37137
+ 37142 17
= 51 37143
imp 37144 89
all 37145
imp 37146 89
imp 37147 89
imp 37141 37148
imp 37149 89
s 23118
+ 37151 1
* 300 51
s 37153
= 37152 37154
imp 37155 89
all 37156
imp 37157 89
* 1 37154
+ 37159 23118
= 51 37160
imp 37161 89
all 37162
imp 37163 89
imp 37164 89
imp 37158 37165
imp 37166 89
+ 17 9761
s 37168
+ 37169 1
= 37170 321
imp 37171 89
all 37172
imp 37173 89
+ 326 37168
= 283 37175
imp 37176 89
all 37177
imp 37178 89
imp 37179 89
imp 37174 37180
imp 37181 89
imp 37182 89
imp 37167 37183
imp 37184 89
imp 292 37185
imp 37150 37186
imp 259 37187
all 37188
all 37189
all 37190
imp 37135 344
imp 37192 89
imp 37193 89
imp 37191 37194
imp 37195 89
imp 37196 89
imp 253 37197
imp 37198 89
imp 37199 89
imp 37135 37200
imp 37201 89
imp 37202 89
all 37203
imp 37204 89
imp 37205 89
all 37206
imp 37207 89
spec 37118 51 2866
= 0 246
imp 37210 89
all 37211
imp 37212 89
imp 37213 89
imp 244 37214
imp 37215 89
= 0 285
imp 37217 89
all 37218
imp 37219 89
imp 37220 89
imp 282 37221
imp 37222 89
+ 10169 2460
s 37224
+ 37225 1
= 37226 37154
imp 37227 89
all 37228
imp 37229 89
+ 37159 37224
= 51 37231
imp 37232 89
all 37233
imp 37234 89
imp 37235 89
imp 37230 37236
imp 37237 89
+ 17 1333
s 37239
+ 37240 1
= 37241 321
imp 37242 89
all 37243
imp 37244 89
+ 326 37239
= 0 37246
imp 37247 89
all 37248
imp 37249 89
imp 37250 89
imp 37245 37251
imp 37252 89
imp 37253 89
imp 37238 37254
imp 37255 89
imp 37223 37256
imp 37150 37257
imp 259 37258
all 37259
all 37260
all 37261
imp 37216 89
imp 37135 37263
imp 37264 89
imp 37265 89
imp 37262 37266
imp 37267 89
imp 37268 89
imp 37216 37269
imp 37270 89
imp 37271 89
imp 37135 37272
imp 37273 89
imp 37274 89
all 37275
imp 37276 89
spec 37206 0 2866
= 238 37122
imp 37279 89
all 37280
imp 37281 89
+ 37127 0
= 0 37283
imp 37284 89
all 37285
imp 37286 89
imp 37287 89
imp 37282 37288
imp 37289 89
= 7 37137
imp 37291 89
all 37292
imp 37293 89
+ 37142 5
= 0 37295
imp 37296 89
all 37297
imp 37298 89
imp 37299 89
imp 37294 37300
imp 37301 89
+ 11347 2507
s 37303
+ 37304 1
= 37305 37154
imp 37306 89
all 37307
imp 37308 89
+ 37159 37303
= 51 37310
imp 37311 89
all 37312
imp 37313 89
imp 37314 89
imp 37309 37315
imp 37316 89
+ 17 10165
s 37318
+ 37319 1
= 37320 37154
imp 37321 89
all 37322
imp 37323 89
+ 37159 37318
= 0 37325
imp 37326 89
all 37327
imp 37328 89
imp 37329 89
imp 37324 37330
imp 37331 89
imp 37332 89
imp 37317 37333
imp 37334 89
imp 37302 37335
imp 37150 37336
imp 259 37337
all 37338
all 37339
all 37340
imp 37290 89
imp 37135 37342
imp 37343 89
imp 37344 89
imp 37341 37345
imp 37346 89
imp 37347 89
imp 37290 37348
imp 37349 89
imp 37350 89
imp 37135 37351
imp 37352 89
spec 37275 51 2866
+ 221 0
= 37355 37122
spec 37124 0 2866
= 37355 1
= 1 37122
= 37122 1
= 37122 198
refl 37122
law 37362
subst 37361 22775 51 22805 37363
subst 37360 221 5456 5507 37364
subst 37359 37122 5456 37365 37363
= 37355 34781
refl 37355
law 37368
subst 37367 221 5456 5507 37369
subst 37358 5695 5456 5699 37370
subst 37358 5456 37122 37366 37371
mp 37356 37357 37372
intro 37373
mp 37126 2866 37374
* 0 37122
+ 37376 51
= 51 37377
spec 37130 0 2866
= 1 37377
= 37377 1
= 37377 1380
= 37376 1
* 0 5456
spec 49 5456 2866
= 37376 48
refl 37376
law 37387
subst 37386 37122 5456 37365 37388
subst 37383 37384 0 37385 37389
refl 37377
law 37391
subst 37382 37376 0 37390 37392
subst 37381 22789 51 22790 37393
subst 37380 37377 51 37394 37392
mp 37378 37379 37395
intro 37396
mp 37132 37375 37397
intro 37398
mp 37135 2866 37399
= 5456 37122
spec 37280 51 2866
mp 37401 37402 37366
intro 37403
mp 37282 2866 37404
+ 37376 0
= 0 37406
spec 37285 0 2866
= 1 37406
= 37406 1
+ 0 0
add0 0
law 37412
= 37406 34781
refl 37406
law 37415
subst 37414 37376 0 37390 37416
subst 37410 37411 0 37413 37417
subst 37409 37406 0 37418 37416
mp 37407 37408 37419
intro 37420
mp 37287 37405 37421
intro 37422
mp 37290 2866 37423
= 255 117
imp 37425 89
all 37426
imp 37427 89
spec 186 17 2866
= 2 117
imp 37430 89
all 37431
imp 37432 89
= 708 0
imp 37434 89
all 37435
imp 37436 89
imp 102 25949
imp 37437 37438
spec 25962 0 25963
spec 37439 17 37440
mp 259 37441 2866
spec 102 17 2866
mp 37433 37442 37443
mp 37428 37429 37444
intro 37445
dne 37446
intro 37447
intro 37448
intro 37449
gen 37450
gen 37451
gen 37452
mp 37341 2866 37453
mp 37290 37400 37423
intro 37455
mp 37344 37454 37456
intro 37457
mp 37347 37424 37458
intro 37459
mp 37350 37400 37460
intro 37461
mp 37353 37354 37462
intro 37463
mp 37277 37278 37464
intro 37465
mp 37208 37209 37466
intro 37467
mp 37120 37121 37468
intro 37469
gen 37470
gen 37471
mp 369 37047 37472
intro 37473
spec 30361 1 30362
spec 33850 5 37475
spec 30708 1 30709
mp 113 37477 2866
mp 192 37478 2866
mp 191 37476 37479
mp 209 37480 2866
mp 30347 30348 37481
intro 37482
dne 37483
intro 37484
intro 37485
gen 37486
gen 37487
mp 220 37474 37488
intro 37489
mp 197 36262 2866
= 708 117
imp 37492 89
all 37493
imp 37494 89
spec 37493 1 2866
+ 707 5
= 37497 1
= 1 138
refl 140
law 37500
subst 37499 140 17 2866 37501
subst 14651 17 140 37502 14653
= 37497 133
+ 51 9706
+ 117 198
+ 132 6
= 1 37507
= 37507 1
+ 117 238
+ 132 5481
= 37511 1
+ 51 118
+ 51 10140
= 37514 238
spec 9996 1 9997
refl 37513
law 37517
subst 37515 118 9706 37516 37518
+ 132 238
+ 51 133
= 37520 37521
spec 32756 51 32757
spec 37522 1 37523
subst 37512 37513 37505 37519 37524
= 37507 133
refl 37506
law 37527
subst 37526 198 238 34795 37528
subst 37509 37510 37505 37525 37529
subst 37508 37506 37505 37530 37528
+ 24486 1
+ 32513 5
= 37533 1
+ 32513 1
= 37535 37521
spec 5661 117 5662
spec 37536 1 37537
subst 37534 37513 37505 37519 37538
= 37497 13
refl 255
law 37541
subst 37540 254 24486 33284 37542
subst 37498 37532 37505 37539 37543
subst 37498 37505 37506 37531 37544
subst 37504 198 5 35502 37545
subst 37498 140 17 37503 37546
mp 33845 37496 37547
intro 37548
mp 37495 2866 37549
intro 37550
gen 37551
mp 201 37491 37552
intro 37553
dne 37554
mp 33848 2866 37555
intro 37556
= 117 118
= 1 33270
refl 34756
law 37560
subst 37559 34756 17 35145 37561
subst 37558 0 1 36269 37562
subst 21226 25 5 2866 37563
mp 37 2866 37564
intro 37565
dne 37566
mp 33848 2866 37567
intro 37568
mp 197 37557 37569
intro 37570
dne 37571
mp 33848 2866 37572
intro 37573
gen 37574
mp 112 2866 37575
intro 37576
dne 37577
intro 37578
intro 37579
gen 37580
gen 37581
mp 216 37490 37582
intro 37583
imp 191 89
= 8 173
imp 37586 89
all 37587
imp 37588 89
imp 37585 37589
all 37590
imp 211 37591
all 37592
imp 102 89
imp 37594 2101
all 37595
ind 211
mp 102 2866 15006
intro 37598
dne 37599
intro 37600
gen 37601
mp 37596 37597 37602
= 25 254
imp 37604 89
all 37605
imp 37606 89
spec 180 1 2866
spec 179 17 37608
imp 36655 515
spec 37610 1 2866
imp 769 28915
spec 180 17 2866
spec 37612 1 37613
mp 126 37614 2866
subst 25949 198 5 35502 37615
mp 33848 2866 37616
intro 37617
mp 425 37611 37618
mp 417 37609 37619
subst 36651 198 5 35502 37620
mp 37607 2866 37621
intro 37622
gen 37623
mp 201 37491 37624
intro 37625
dne 37626
mp 37589 2866 37627
intro 37628
spec 102 6 2866
subst 36581 0 1 36269 37630
mp 37589 2866 37631
intro 37632
mp 197 37629 37633
intro 37634
dne 37635
intro 37636
gen 37637
intro 37638
gen 37639
mp 37593 37603 37640
mp 212 37584 37641
intro 37642
= 198 0
imp 37644 89
= 6 198
imp 37646 89
all 37647
imp 37648 89
imp 37645 37649
imp 203 37650
all 37651
= 0 0
imp 37653 89
= 0 198
imp 37655 89
all 37656
imp 37657 89
imp 37654 37658
ind 203
mp 37653 2866 5772
intro 37661
dne 37662
intro 37663
mp 37659 37660 37664
= 198 198
spec 37647 1 2866
refl 198
law 37668
mp 37666 37667 37669
intro 37670
intro 37671
intro 37672
gen 37673
mp 37652 37665 37674
mp 204 37643 37675
intro 37676
mp 191 37476 2866
spec 115 1 2866
spec 114 5 37679
subst 12278 5 1 2866 13337
mp 13343 37680 37681
mp 209 37678 37682
mp 30347 30348 37683
intro 37684
intro 37685
gen 37686
gen 37687
mp 195 37677 37688
intro 37689
nz 1
law 37691
+ 5 198
= 37693 22214
+ 1 6
= 37695 34781
= 6 0
imp 37696 37697
+ 1 173
= 37699 13
= 173 5
imp 37700 37701
all 37702
spec 46 198 2866
spec 37703 0 37704
spec 37698 5 37705
+ 17 6
= 37707 1
= 1 34756
refl 22214
law 37710
subst 37709 22214 5 22216 37711
subst 34737 5 22214 37712 2866
+ 17 5481
= 37714 1
+ 17 238
= 37716 34746
spec 32610 51 32611
spec 37717 1 37718
subst 37715 5659 34734 34744 37719
= 37707 25
refl 37693
law 37722
subst 37721 198 238 34795 37723
subst 37708 33708 34734 37720 37724
subst 37708 34734 7 34771 37725
subst 37708 7 22214 37713 37726
mp 37694 37706 37727
mp 37644 37692 37728
mp 89 2866 37729
intro 37730
gen 37731
mp 184 2866 37732
intro 37733
dne 37734
intro 37735
gen 37736
mp 187 37690 37737
intro 37738
spec 36932 1 2866
+ 254 5
= 37741 198
= 1 140
refl 25
law 37744
subst 37743 25 5 2866 37745
subst 12278 5 25 37746 13337
= 37741 1
+ 51 42
s 25
s 140
= 1 37751
= 37751 1
+ 42 51
+ 9671 51
= 37755 1
+ 1 12192
spec 33709 17 33711
+ 1 1359
+ 5 10654
= 37760 8
refl 37759
law 37762
subst 37761 1359 12192 24205 37763
+ 9671 1
= 37765 32608
spec 22 17 32324
spec 37766 51 37767
subst 37756 37759 37757 37764 37768
subst 37756 37757 37749 37758 37769
s 42
= 1 37755
+ 42 0
s 37773
+ 9671 0
s 37775
= 37776 198
add0 42
law 37778
refl 37774
law 37780
subst 37777 37773 42 37779 37781
addS 42 0
law 37783
subst 37756 37774 37771 37782 37784
refl 37754
law 37786
subst 37772 37754 37771 37785 37787
= 37751 198
refl 37750
law 37790
subst 37789 25 42 9709 37791
subst 37753 37771 37754 37788 37792
subst 37753 37754 37749 37770 37793
subst 37752 37750 37749 37794 37791
+ 24486 5
= 37796 1
+ 51 140
= 37798 238
refl 34746
law 37800
subst 37799 25 42 9709 37801
= 37532 37513
spec 5661 17 5662
spec 37803 1 37804
subst 37797 34746 37749 37802 37805
= 37741 13
refl 174
law 37808
subst 37807 173 12192 35155 37809
subst 37748 34745 37749 37806 37810
subst 37748 37749 37750 37795 37811
subst 37742 25 5 37747 37812
mp 175 37740 37813
intro 37814
mp 36934 2866 37815
intro 37816
gen 37817
mp 112 2866 37818
intro 37819
dne 37820
intro 37821
gen 37822
gen 37823
mp 181 37739 37824
intro 37825
spec 135 1 2866
+ 118 5
= 37828 18
= 10141 118
= 10140 117
imp 37830 37831
= 29778 8
= 29777 5
imp 37833 37834
all 37835
spec 40 118 2866
spec 37836 17 37837
spec 37832 5 37838
+ 10140 17
= 37840 1
+ 1 9671
+ 138 5
= 1 37843
= 37843 1
+ 9970 5
= 37846 1
+ 5 9706
spec 32 117 32626
+ 17 10140
= 37850 25
refl 32608
law 37852
subst 37851 118 9706 37516 37853
+ 9970 1
+ 17 133
= 37855 37856
spec 32282 117 32283
spec 37857 1 37858
subst 37847 32608 37848 37854 37859
subst 37847 37848 37842 37849 37860
= 37843 13
refl 164
law 37863
subst 37862 140 9671 9998 37864
subst 37845 37765 37842 37861 37865
subst 37844 164 37842 37866 37864
+ 9706 5
+ 5 132
+ 37869 17
= 37870 1
+ 1 140
+ 5 138
= 37873 8
refl 37872
law 37875
subst 37874 140 9671 9998 37876
+ 37869 1
= 37878 10103
spec 22 117 32324
spec 37879 5 37880
subst 37871 37872 37842 37877 37881
= 37840 42
refl 37828
law 37884
subst 37883 118 9706 37516 37885
subst 37841 37868 37842 37882 37886
subst 37841 37842 164 37867 37887
subst 37841 164 18 2866 37888
mp 37829 37839 37889
mp 119 37827 37890
intro 37891
mp 137 2866 37892
intro 37893
gen 37894
mp 167 2866 37895
intro 37896
dne 37897
intro 37898
gen 37899
gen 37900
gen 37901
mp 172 37826 37902
intro 37903
+ 1754 1
= 37905 151
imp 37906 89
all 37907
imp 37908 89
+ 12460 1
= 37910 1754
imp 37911 89
all 37912
imp 37913 89
+ 1365 1523
+ 1754 37915
= 37916 151
spec 37912 37915 2866
+ 13545 64
+ 12460 37919
= 37920 1368
subst 5781 623 132 2866 5788
subst 20494 132 623 37922 20496
* 3124 5
+ 13545 37924
+ 12460 37925
* 3124 1
= 37926 37927
= 1 10140
refl 118
law 37930
subst 37929 118 17 2866 37931
subst 14651 17 118 37932 14653
= 37926 1
+ 1365 13383
+ 10090 37935
+ 64 37936
* 623 118
* 3124 10140
= 1 37939
= 37939 1
* 5780 9706
+ 17 260
* 37943 37869
= 37944 1
+ 64 1365
+ 10090 13383
+ 37946 37947
+ 2324 13545
+ 1333 13393
+ 37949 37950
= 37951 1
+ 1365 37947
+ 64 37953
+ 13545 37950
+ 2324 37955
= 37956 32977
+ 13545 10098
+ 1333 25120
= 37958 37959
spec 35199 10090 35200
spec 37960 13383 37961
refl 37954
law 37963
subst 37957 37953 37936 37962 37964
+ 37949 1
+ 2324 25120
= 37966 37967
spec 33080 1365 33081
spec 37968 37947 37969
subst 37952 37954 37937 37965 37970
* 5 9706
* 283 9706
+ 37972 37973
* 17 37869
* 260 37869
+ 37975 37976
= 37977 1
+ 37946 37973
+ 37949 37976
= 37980 37966
= 37976 1
+ 1334 1754
+ 9507 12460
= 37984 1
+ 10090 1754
+ 1333 12460
= 37987 10098
refl 37986
law 37989
subst 37988 1754 13383 13414 37990
+ 1 12460
= 37984 37992
refl 37983
law 37994
subst 37993 1334 10090 10116 37995
subst 37985 37986 37947 37991 37996
spec 13879 1 13880
spec 14448 117 37998
subst 37982 37983 37947 37997 37999
refl 37979
law 38001
subst 37981 37973 37947 38000 38002
+ 1 37976
= 37977 38004
= 37975 1
+ 59 1365
+ 69 13545
= 38008 25121
refl 38007
law 38010
subst 38009 59 64 23658 38011
spec 23678 1 23679
spec 72 117 38013
subst 38006 38007 37946 38012 38014
refl 37974
law 38016
subst 38005 37972 37946 38015 38017
subst 37978 37979 37948 38003 38018
* 37943 1
+ 70 9509
= 38020 38021
* 140 1
+ 391 59
= 38023 38024
all 38025
spec 80 5 2866
spec 38026 283 38027
spec 38022 9706 38028
subst 37945 37974 37948 38019 38029
subst 37945 37948 37937 37971 38030
* 5780 118
* 37943 10140
= 38033 38020
refl 38032
law 38035
subst 38034 118 9706 37516 38036
* 1 10140
= 37939 38038
refl 37938
law 38040
subst 38039 623 5780 5786 38041
subst 37941 38032 37942 38037 38042
subst 37941 37942 37937 38031 38043
subst 37940 37938 37937 38044 38041
+ 10090 1365
+ 64 38046
+ 13383 38047
+ 1333 13545
+ 2324 38049
+ 13393 38050
= 38051 1
+ 13383 38046
+ 64 38053
+ 13393 38049
+ 2324 38055
= 38056 32977
= 38055 1
+ 13383 1365
+ 10090 38059
+ 13393 13545
+ 1333 38061
= 38062 10098
spec 13531 1365 13532
refl 38060
law 38065
subst 38063 38059 37935 38064 38066
+ 13393 10098
+ 1333 13529
= 38068 38069
+ 14384 8
+ 14384 1
+ 5 38072
= 38071 38073
all 38074
spec 34 13383 2866
spec 38075 10090 38076
spec 38070 1365 38077
subst 38058 38060 37936 38067 38078
refl 38054
law 38080
subst 38057 38053 37936 38079 38081
+ 13393 32977
+ 2324 13529
= 38083 38084
spec 38075 64 38076
spec 38085 38046 38086
subst 38052 38054 37937 38082 38087
* 623 1
+ 1365 38089
+ 13383 38090
+ 13393 37925
= 38092 13529
= 37925 1
+ 64 10090
+ 1365 38095
+ 2324 1333
+ 13545 38097
= 38098 1
+ 1365 10090
+ 64 38100
+ 13545 1333
+ 2324 38102
= 38103 32977
spec 25122 10090 25123
refl 38101
law 38106
subst 38104 38100 38046 38105 38107
+ 13545 32977
= 38109 37967
spec 35199 64 35200
spec 38110 10090 38111
subst 38099 38101 38047 38108 38112
= 37925 25120
= 37924 1
* 5780 1
* 37943 5
= 38117 1
+ 59 1334
+ 69 9507
= 38120 1
+ 64 1334
+ 2324 9507
= 38123 32977
refl 38122
law 38125
subst 38124 1334 10090 10116 38126
= 38120 10155
refl 38119
law 38129
subst 38128 59 64 23658 38130
subst 38121 38122 38095 38127 38131
spec 38022 1 38028
subst 38118 38119 38095 38132 38133
= 37924 64
refl 38089
law 38136
subst 38135 623 5780 5786 38137
subst 38115 38116 38095 38134 38138
refl 38090
law 38140
subst 38114 38089 38095 38139 38141
subst 38094 38096 38047 38113 38142
refl 38091
law 38144
subst 38093 38090 38047 38143 38145
+ 1 37925
= 37926 38147
+ 1754 38090
refl 38149
law 38150
subst 38148 1754 13383 13414 38151
subst 37934 38091 38048 38146 38152
subst 37934 38048 37937 38088 38153
subst 37934 37937 37938 38045 38154
subst 37928 118 17 37933 38155
subst 37921 623 132 37923 38156
mp 37917 37918 38157
intro 38158
mp 37914 2866 38159
intro 38160
gen 38161
mp 121 2866 38162
intro 38163
dne 38164
mp 37909 2866 38165
intro 38166
gen 38167
mp 136 2866 38168
intro 38169
dne 38170
intro 38171
intro 38172
gen 38173
gen 38174
gen 38175
gen 38176
mp 163 37904 38177
intro 38178
+ 3113 1
= 38180 138
imp 38181 89
all 38182
imp 38183 89
+ 3211 1
= 38185 3113
imp 38186 89
all 38187
imp 38188 89
+ 3113 8
= 38190 138
spec 38187 8 2866
+ 3211 18
= 38193 9706
+ 3124 1
= 38193 38195
= 38193 1
+ 5 2072
+ 1 38198
+ 623 118
+ 3124 10140
= 1 38201
= 38201 1
+ 5780 9706
+ 37943 37869
= 38205 1
+ 1 2072
+ 5 38207
spec 32 2072 32626
+ 283 9706
+ 5 38210
+ 260 37869
+ 17 38212
= 38213 25
= 38212 1
+ 1 3113
+ 5 3211
= 38217 8
spec 5784 117 5785
refl 38216
law 38220
subst 38218 3113 2072 38219 38221
spec 14077 1 14078
spec 9662 117 38223
subst 38215 38216 38207 38222 38224
refl 38211
law 38226
subst 38214 38210 38207 38225 38227
+ 37943 1
+ 17 5782
= 38229 38230
spec 32282 283 32283
spec 38231 9706 38232
subst 38206 38211 38208 38228 38233
subst 38206 38208 38199 38209 38234
+ 5780 118
+ 37943 10140
= 38237 38229
refl 38236
law 38239
subst 38238 118 9706 37516 38240
+ 1 10140
= 38201 38242
refl 38200
law 38244
subst 38243 623 5780 5786 38245
subst 38203 38236 38204 38241 38246
subst 38203 38204 38199 38235 38247
subst 38202 38200 38199 38248 38245
+ 2072 13
+ 10400 32333
= 38251 1
+ 1 5780
+ 117 38253
+ 5 37943
+ 132 38255
= 38256 1
+ 117 5780
+ 1 38258
+ 132 37943
+ 5 38260
= 38261 8
+ 132 25
= 38263 37856
spec 32756 5 32757
spec 38264 283 38265
refl 38259
law 38267
subst 38262 38258 38198 38266 38268
spec 10104 5780 32764
subst 38257 38259 38199 38269 38270
+ 283 13
+ 117 38272
+ 260 32333
+ 132 38274
= 38275 133
= 38274 1
+ 1 623
+ 5 3124
= 38279 8
refl 38278
law 38281
subst 38280 623 5780 5786 38282
spec 9662 5 38223
subst 38277 38278 38253 38283 38284
refl 38273
law 38286
subst 38276 38272 38253 38285 38287
+ 10400 1
+ 132 5782
= 38289 38290
= 14678 32753
all 38292
spec 23 117 2866
spec 38293 283 38294
spec 38291 13 38295
subst 38252 38273 38254 38288 38296
subst 38252 38254 38199 38271 38297
+ 2072 8
+ 10400 18
= 38300 38289
refl 38299
law 38302
subst 38301 8 13 32568 38303
+ 1 18
= 38193 38305
refl 38190
law 38307
subst 38306 3113 2072 38219 38308
subst 38197 38299 38250 38304 38309
subst 38197 38250 38199 38298 38310
subst 38197 38199 38200 38249 38311
subst 38196 118 17 37933 38312
subst 38194 623 132 37923 38313
mp 38191 38192 38314
intro 38315
mp 38189 2866 38316
intro 38317
gen 38318
mp 121 2866 38319
intro 38320
dne 38321
mp 38184 2866 38322
intro 38323
gen 38324
mp 136 2866 38325
intro 38326
dne 38327
intro 38328
intro 38329
gen 38330
gen 38331
gen 38332
gen 38333
mp 150 38179 38334
intro 38335
= 10102 17
spec 36848 8 2866
+ 283 18
= 38339 1
= 38339 13
= 1 29777
subst 38342 10140 117 2866 29923
subst 15094 117 10140 38343 15669
+ 1 37869
+ 29777 5
= 1 38346
= 38346 1
+ 30110 5
= 38349 1
+ 5 9995
spec 32 132 32626
+ 17 623
= 38353 25
spec 9651 1 9652
refl 10103
law 38356
subst 38354 133 9995 38355 38357
+ 30110 1
+ 17 9649
= 38359 38360
spec 32282 132 32283
spec 38361 1 38362
subst 38350 10103 38351 38358 38363
subst 38350 38351 38345 38352 38364
= 38346 13
spec 9651 5 9652
refl 10141
law 38368
subst 38366 10140 37869 38367 38369
subst 38348 37878 38345 38365 38370
subst 38347 10141 38345 38371 38369
+ 132 13
+ 283 32333
= 38374 1
+ 5 29777
= 38376 8
refl 38242
law 38378
subst 38377 10140 37869 38367 38379
spec 9663 1 9664
spec 32755 5 38381
subst 38375 38242 38345 38380 38382
= 38339 9649
refl 10102
law 38385
subst 38384 8 13 32568 38386
subst 38340 38373 38345 38383 38387
subst 38340 38345 10141 38372 38388
subst 38341 10140 117 38344 38389
subst 38340 118 17 37933 38390
mp 38337 38338 38391
intro 38392
mp 36850 2866 38393
intro 38394
gen 38395
mp 121 2866 38396
intro 38397
dne 38398
mp 31873 2866 38399
intro 38400
gen 38401
mp 121 2866 38402
intro 38403
dne 38404
intro 38405
intro 38406
gen 38407
gen 38408
gen 38409
mp 131 38336 38410
intro 38411
= 22214 1
spec 111 0 2866
= 34756 1
subst 38415 5 1 2866 22216
mp 38413 38414 38416
intro 38417
intro 38418
gen 38419
gen 38420
mp 116 38412 38421
intro 38422
= 1380 198
spec 105 51 2866
= 1 6
subst 38426 198 238 34795 37669
subst 34780 238 198 38427 34778
mp 38424 38425 38428
intro 38429
gen 38430
mp 108 38423 38431
intro 38432
spec 100 1 2866
spec 3 1 2866
mp 3 38434 38435
intro 38436
gen 38437
mp 103 38433 38438
intro 38439
= 34781 1
spec 95 0 2866
mp 38441 38442 34785
intro 38443
gen 38444
mp 98 38440 38445
intro 38446
= 17990 0
spec 90 0 2866
mul0 1
law 38450
mp 38448 38449 38451
intro 38452
gen 38453
mp 93 38447 38454
intro 38455
* 69 198
* 5 198
* 17 38458
= 38457 38459
imp 84 38460
all 38461
* 59 0
* 5 17990
= 38463 38464
ind 84
* 69 0
= 38467 1
* 5 0
= 22186 70
= 1 38469
refl 17990
law 38472
subst 38471 17990 0 38451 38473
refl 38469
law 38475
subst 38470 0 17990 38474 38476
= 1 22186
mul0 5
law 38479
subst 38478 38469 0 38480 38476
subst 36263 38469 38464 38477 38481
mul0 59
law 38483
subst 38468 0 38464 38482 38484
mp 38465 38466 38485
* 500 6
= 38487 1
+ 82 69
+ 23263 500
= 38490 1
+ 83 69
+ 35426 500
= 38493 1
+ 59 5
* 17 38495
+ 69 17
* 117 38497
= 38498 391
* 17 6
= 1 38500
mulS 5 1
law 38502
refl 38458
law 38504
subst 38501 38458 38495 38503 38505
refl 38496
law 38507
subst 38499 38495 38458 38506 38508
= 1 38498
+ 69 1
* 117 38511
+ 35426 391
= 38512 38513
spec 23535 59 23536
spec 38514 5 38515
subst 38510 38496 38492 38516 38508
subst 38494 38496 38459 38509 38517
= 38490 34546
refl 38489
law 38520
subst 38519 82 83 2866 38521
subst 38491 38492 38459 38518 38522
mulS 69 1
law 38524
subst 38488 38489 38459 38523 38525
intro 38526
gen 38527
mp 38462 38486 38528
gen 38529
gen 38530
mp 87 38456 38531
intro 38532
* 2462 5
= 38534 1
* 1 18
* 5 2462
= 38537 1
+ 22193 64
+ 1365 2324
= 38540 1
+ 70 64
+ 153 2324
+ 153 1
= 38543 38544
spec 66 1 2866
spec 65 5 38546
refl 38542
law 38548
subst 38545 64 59 38547 38549
+ 1 2324
= 38540 38551
spec 65 17 38546
refl 38539
law 38554
subst 38552 22193 70 38553 38555
subst 38541 38542 77 38550 38556
* 5 118
+ 1365 59
= 38558 38559
spec 73 17 32423
spec 38560 5 38561
subst 38538 38539 77 38557 38562
* 2462 1
* 1 2462
= 38564 38565
spec 66 18 2866
spec 38566 1 38567
subst 38535 38536 77 38563 38568
gen 38569
gen 38570
gen 38571
mp 81 38533 38572
intro 38573
* 17 37693
* 17 198
+ 69 38576
= 38575 38577
imp 72 38578
all 38579
* 5 34781
+ 59 38469
= 38581 38582
ind 72
* 17 22214
= 38585 1
= 69 1
+ 59 0
+ 69 0
= 38589 38511
refl 38588
law 38591
subst 38590 0 38469 38481 38592
= 1 38589
add0 59
law 38595
subst 38594 38588 59 38596 38592
subst 38587 38588 38582 38593 38597
= 38585 70
refl 38581
law 38600
subst 38599 34781 1 34785 38601
subst 38586 59 38582 38598 38602
mp 38583 38584 38603
* 117 37707
= 38605 1
* 17 9
s 18
* 117 38608
= 38609 1
+ 68 17
* 117 18
+ 38612 117
= 38613 1
+ 71 17
+ 500 153
+ 38616 117
= 38617 1
+ 70 17
+ 69 38619
+ 153 117
+ 500 38621
+ 500 1
= 38622 38623
* 117 6
= 1 38625
mulS 17 1
law 38627
refl 38576
law 38629
subst 38626 38576 38619 38628 38630
refl 38620
law 38632
subst 38624 38619 38576 38631 38633
+ 38616 1
+ 500 38544
= 38635 38636
+ 12280 5
+ 38638 1
+ 12280 8
= 38639 38640
all 38641
spec 23 69 2866
spec 38642 70 38643
spec 38637 17 38644
subst 38618 38620 38577 38634 38645
= 38613 9706
refl 38611
law 38648
subst 38647 68 71 2866 38649
subst 38614 38615 38577 38646 38650
mulS 17 8
law 38652
subst 38610 38611 38577 38651 38653
= 38605 391
addS 5 1
law 38656
refl 38575
law 38658
subst 38655 37693 9 38657 38659
subst 38606 38607 38577 38654 38660
intro 38661
gen 38662
mp 38580 38604 38663
gen 38664
gen 38665
mp 75 38574 38666
intro 38667
= 38458 36289
imp 65 38669
all 38670
= 17990 48
ind 65
= 38469 1
* 0 5
= 1 38675
spec 49 1 2866
refl 48
law 38678
subst 38676 48 0 38677 38679
subst 38674 0 48 38680 38451
mp 38672 38673 38681
= 38500 1
= 38497 1
+ 64 5
* 6 17
= 1 38686
spec 62 1 2866
spec 61 5 38688
refl 36289
law 38690
subst 38687 36289 38685 38689 38691
= 38497 42
refl 38495
law 38694
subst 38693 59 64 2866 38695
subst 38684 38685 36289 38692 38696
subst 38683 38495 36289 38697 38503
intro 38698
gen 38699
mp 38671 38682 38700
gen 38701
mp 67 38668 38702
intro 38703
* 6 198
+ 38458 198
= 38705 38706
imp 61 38707
all 38708
+ 17990 0
= 36405 38710
ind 61
= 36409 1
+ 38469 0
= 1 38714
add0 17990
law 38716
refl 38710
law 38718
subst 38715 38710 17990 38717 38719
subst 36263 17990 38710 38720 38474
subst 38713 0 38710 38721 36413
mp 38711 38712 38722
* 173 6
= 38724 1
+ 35003 173
= 38726 1
+ 60 6
+ 69 5
+ 38729 173
= 38730 1
+ 60 5
s 38732
+ 38729 17
s 38734
= 38735 1
+ 38495 1
s 38737
+ 38497 5
s 38739
= 38740 1
+ 38495 198
+ 38497 6
= 38743 37695
refl 38742
law 38745
subst 38744 38495 38458 38506 38746
= 1 38743
addS 38495 1
law 38749
subst 38748 38742 38738 38750 38746
subst 38741 38742 38706 38747 38751
= 38735 198
+ 38729 1
+ 38511 5
= 38754 38755
+ 594 1
+ 38623 5
= 38757 38758
all 38759
spec 29 59 2866
spec 38760 1 38761
spec 38756 5 38762
refl 38733
law 38764
subst 38753 38732 38737 38763 38765
subst 38736 38738 38706 38752 38766
addS 60 5
law 38768
subst 38731 38733 38706 38767 38769
= 38726 37699
subst 38771 58 60 2866 36535
subst 38727 38728 38706 38770 38772
mulS 6 1
law 38774
subst 38725 36533 38706 38773 38775
intro 38776
gen 38777
mp 38709 38723 38778
gen 38779
mp 63 38704 38780
intro 38781
* 51 198
= 38783 198
imp 56 38784
all 38785
* 51 0
= 38787 0
ind 56
mul0 51
law 38790
mp 38788 38789 38791
* 51 6
= 38793 1
+ 55 51
+ 239 51
= 38796 1
+ 55 0
s 38798
+ 239 0
s 38800
= 38801 1
s 55
= 240 198
refl 38803
law 38805
subst 38804 55 1 2866 38806
= 38801 198
add0 55
law 38809
refl 38799
law 38811
subst 38808 38798 55 38810 38812
subst 38802 38803 198 38807 38813
addS 55 0
law 38815
subst 38797 38799 198 38814 38816
mulS 51 1
law 38818
subst 38794 38795 198 38817 38819
intro 38820
gen 38821
mp 38786 38792 38822
mp 57 38782 38823
intro 38824
= 32375 1
+ 17990 1
+ 38469 5
= 38828 1
= 38828 13
refl 38827
law 38831
subst 38830 17990 0 38451 38832
subst 38829 2 1 38435 38833
mulS 1 0
law 38835
subst 38826 38827 1 38834 38836
gen 38837
mp 54 38825 38838
intro 38839
* 0 198
= 38841 0
imp 49 38842
all 38843
= 22782 0
ind 49
mp 38845 38846 22795
* 0 6
= 38848 1
+ 48 0
+ 38675 0
= 38851 1
add0 48
law 38853
subst 38852 48 0 2866 38854
mulS 0 1
law 38856
subst 38849 38850 0 38855 38857
intro 38858
gen 38859
mp 38844 38847 38860
mp 50 38840 38861
intro 38862
= 118 25
imp 38864 31170
= 133 8
imp 38866 18143
all 38867
spec 40 17 2866
spec 38868 5 38869
spec 38865 1 38870
= 140 1
= 9671 1
spec 14 5 34777
subst 38873 13 8 38874 2866
subst 38872 42 8 38875 9709
mp 36 38871 38876
intro 38877
gen 38878
gen 38879
gen 38880
mp 47 38863 38881
intro 38882
+ 17 198
= 38884 37693
imp 38885 37
imp 38 38886
all 38887
= 22214 34781
imp 38889 109
ind 38
subst 38415 34781 1 34785 2866
subst 1607 22214 1 38892 37712
intro 38893
mp 38890 38891 38894
= 37750 9
inj 25 8
law 38897
+ 117 6
= 38899 1
subst 38900 37693 9 38657 2866
= 1 38899
addS 17 1
law 38903
refl 38884
law 38905
subst 38902 38884 37750 38904 38906
subst 37753 38884 9 38901 38907
mp 38896 38898 38908
mp 36 2866 38909
intro 38910
intro 38911
gen 38912
mp 38888 38895 38913
gen 38914
gen 38915
mp 41 38883 38916
intro 38917
+ 117 18
= 38919 1
+ 2462 5
= 38921 1
+ 32333 1
+ 10091 1
= 38924 33003
spec 32282 17 32283
spec 38925 1 38926
= 38921 13
spec 9707 5 9708
refl 19
law 38930
subst 38928 18 32333 38929 38931
subst 38922 38923 31 38927 38932
= 1 38921
+ 2462 1
= 38935 33002
spec 10143 5 10144
spec 38936 1 38937
subst 38934 19 20 38938 38931
subst 38920 19 31 38933 38939
gen 38940
gen 38941
gen 38942
mp 35 38918 38943
intro 38944
+ 17 13
+ 140 17
= 1 38947
spec 10143 1 10144
spec 32281 5 38949
refl 26
law 38951
subst 38948 26 38946 38950 38952
= 38919 118
refl 20
law 38955
subst 38954 8 13 32568 38956
subst 38920 38946 26 38953 38957
subst 38922 20 26 38958 38938
gen 38959
gen 38960
gen 38961
mp 30 38945 38962
intro 38963
+ 18 198
+ 17 37693
= 38965 38966
imp 21 38967
all 38968
+ 8 0
+ 5 34781
= 38970 38971
ind 21
+ 18 0
= 38974 1
= 18 25
= 1 22214
refl 34781
law 38978
subst 38977 34781 1 34785 38979
refl 8
law 38981
subst 38976 1 34781 38980 38982
add0 8
law 38984
subst 38975 8 38971 38983 38985
mp 38972 38973 38986
+ 2462 6
= 38988 1
s 19
s 38921
= 38991 1
s 20
s 38919
= 38994 1
+ 17 9
+ 117 38608
= 38997 118
= 1 37707
subst 38999 37693 9 38657 37723
refl 38996
law 39001
subst 38998 9 37693 39000 39002
= 1 38997
addS 17 8
law 39005
subst 39004 38996 38993 39006 39002
subst 38995 38996 38966 39003 39007
= 38991 198
refl 38990
law 39010
subst 39009 19 20 2866 39011
subst 38992 38993 38966 39008 39012
addS 18 1
law 39014
subst 38989 38990 38966 39013 39015
intro 39016
gen 39017
mp 38969 38987 39018
gen 39019
gen 39020
mp 24 38964 39021
intro 39022
= 37693 34729
imp 14 39024
all 39025
= 34781 2
ind 14
= 1 14668
refl 2
law 39030
subst 39029 2 1 38435 39031
subst 38413 1 2 39032 34785
mp 39027 39028 39033
= 38608 1
s 13
= 1 34732
spec 11 1 2866
spec 10 5 39038
subst 39037 34729 39036 39039 34797
= 38608 198
refl 9
law 39042
subst 39041 8 13 2866 39043
subst 39035 39036 34729 39040 39044
subst 37708 9 34729 39045 38657
intro 39046
gen 39047
mp 39026 39034 39048
gen 39049
mp 16 39023 39050
intro 39051
+ 6 198
s 37693
= 39053 39054
imp 10 39055
all 39056
+ 198 0
= 39058 34782
ind 10
+ 6 0
= 39061 1
subst 37646 1 34781 38980 37669
add0 198
law 39064
subst 39062 198 34782 39063 39065
mp 39059 39060 39066
+ 173 6
= 39068 1
s 7
s 34735
= 39071 1
s 9
s 38608
= 39074 198
refl 39073
law 39076
subst 39075 9 37693 39000 39077
= 39071 198
refl 39070
law 39080
subst 39079 7 9 2866 39081
subst 39072 39073 39054 39078 39082
addS 6 1
law 39084
subst 39069 39070 39054 39083 39085
intro 39086
gen 39087
mp 39057 39067 39088
gen 39089
mp 12 39052 39090
intro 39091
+ 0 198
= 39093 198
imp 3 39094
all 39095
= 37411 0
ind 3
mp 39097 39098 37413
+ 0 6
= 39100 1
s 2
s 14668
= 39103 198
refl 39102
law 39105
subst 39104 2 1 2866 39106
addS 0 1
law 39108
subst 39101 39102 198 39107 39109
intro 39110
gen 39111
mp 39096 39099 39112
mp 4 39092 39113"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n12) * n9))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ ((n13 * n0) + (n1 * n14))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + ((n13 * n0) + (n1 * n14)))) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + (n14 * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + (n14 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n12 : Nat, ((((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n2) * n9))) + n4)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n12) * n9))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ ((n13 * n0) + (n1 * n14))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + ((n13 * n0) + (n1 * n14)))) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + (n14 * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + (n14 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n3) * n9))) + n6)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n4 * n8) = (((n1 * n5) * (n5 * n6)) + n6)) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((((Nat.succ ((n15 * n0) + (n1 * n16))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + ((n15 * n0) + (n1 * n16)))) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + (n16 * n0))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + (n16 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n14 : Nat, ((((Nat.succ n4) + n14) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n2) * n11))) + n4)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((((Nat.succ ((n15 * n0) + (n1 * n16))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + ((n15 * n0) + (n1 * n16)))) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + (n16 * n0))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + (n16 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n14 : Nat, ((((Nat.succ n6) + n14) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n3) * n11))) + n6)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ n3) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (((Nat.succ (Nat.succ 0)) * n2) + n3)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((((Nat.succ ((n15 * n0) + (n1 * n16))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + ((n15 * n0) + (n1 * n16)))) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + (n16 * n0))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + (n16 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n2) + n3)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n2) + n3)) * n11))) + n8)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n2) + n3)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n2) + n3)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((n8 + n6) + (n4 * n10)) = (0 + (n4 * n11))) → False)) → False) → False)) → False))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → (((n4 + n3) = ((Nat.succ (Nat.succ 0)) * n2)) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → ((((((∀ n18 : Nat, ((((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n15 : Nat, ((((Nat.succ n5) + n15) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n2) * n12))) + n5)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n3) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → ((((((∀ n18 : Nat, ((((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n15 : Nat, ((((Nat.succ n7) + n15) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n3) * n12))) + n7)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n8) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → ((((((∀ n18 : Nat, ((((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n15 : Nat, ((((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ n4) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n4) * n12))) + n9)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n4) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n4) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((n9 + n7) + (n5 * n11)) = (0 + (n5 * n12))) → False)) → False) → False)) → False))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((((Nat.succ ((n15 * n0) + (n1 * n16))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + ((n15 * n0) + (n1 * n16)))) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + (n16 * n0))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + (n16 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n14 : Nat, ((((Nat.succ n4) + n14) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n2) * n11))) + n4)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((((Nat.succ ((n15 * n0) + (n1 * n16))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + ((n15 * n0) + (n1 * n16)))) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + (n16 * n0))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + (n16 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n14 : Nat, ((((Nat.succ n6) + n14) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n3) * n11))) + n6)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ n3) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n3)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((((Nat.succ ((n15 * n0) + (n1 * n16))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + ((n15 * n0) + (n1 * n16)))) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + (n16 * n0))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + (n16 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n3)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n3)) * n11))) + n8)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n3)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n3)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + (n4 * n10)) = (n6 + (n4 * n11))) → False)) → False) → False)) → False))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → (((n4 + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) → (((n5 + n3) = ((Nat.succ (Nat.succ 0)) * n2)) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + 0)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n16) + n19) = n2) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n16) * n13))) → False)) → False) → (((∀ n19 : Nat, ((n12 = ((n19 * (Nat.succ ((Nat.succ n16) * n13))) + n17)) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n19 : Nat, ((n14 = ((n19 * (Nat.succ ((Nat.succ n16) * n15))) + n18)) → False)) → False) → False)) → False) → ((((((∀ n19 : Nat, ((((Nat.succ ((n17 * n0) + (n1 * n18))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n13))) → False)) → False) → (((∀ n19 : Nat, ((n12 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n13))) + ((n17 * n0) + (n1 * n18)))) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ (n17 + (n18 * n0))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n19 : Nat, ((n14 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 + (n18 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n16 : Nat, ((((Nat.succ n6) + n16) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n2) * n13))) + n6)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n7) + n16) = (Nat.succ ((Nat.succ n2) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + 0)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n16) + n19) = n3) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n16) * n13))) → False)) → False) → (((∀ n19 : Nat, ((n12 = ((n19 * (Nat.succ ((Nat.succ n16) * n13))) + n17)) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n19 : Nat, ((n14 = ((n19 * (Nat.succ ((Nat.succ n16) * n15))) + n18)) → False)) → False) → False)) → False) → ((((((∀ n19 : Nat, ((((Nat.succ ((n17 * n0) + (n1 * n18))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n13))) → False)) → False) → (((∀ n19 : Nat, ((n12 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n13))) + ((n17 * n0) + (n1 * n18)))) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ (n17 + (n18 * n0))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n19 : Nat, ((n14 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 + (n18 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n16 : Nat, ((((Nat.succ n8) + n16) = (Nat.succ ((Nat.succ n3) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n3) * n13))) + n8)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n9) + n16) = (Nat.succ ((Nat.succ n3) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n3) * n15))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + 0)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n16) + n19) = n4) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n16) * n13))) → False)) → False) → (((∀ n19 : Nat, ((n12 = ((n19 * (Nat.succ ((Nat.succ n16) * n13))) + n17)) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n19 : Nat, ((n14 = ((n19 * (Nat.succ ((Nat.succ n16) * n15))) + n18)) → False)) → False) → False)) → False) → ((((((∀ n19 : Nat, ((((Nat.succ ((n17 * n0) + (n1 * n18))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n13))) → False)) → False) → (((∀ n19 : Nat, ((n12 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n13))) + ((n17 * n0) + (n1 * n18)))) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ (n17 + (n18 * n0))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n19 : Nat, ((n14 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 + (n18 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n16 : Nat, ((((Nat.succ n10) + n16) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n4) * n13))) + n10)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n4) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n10 + (n6 * n12)) = (n8 + (n6 * n13))) → False)) → False) → False)) → False))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n12) * n9))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ ((n13 * n0) + (n1 * n14))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + ((n13 * n0) + (n1 * n14)))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + (n14 * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + (n14 * n0))))))))))))) ∧ (((∃ n12 : Nat, (((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n2) * n9))) + n4)))) ∧ ((∃ n12 : Nat, (((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n5)))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n12) * n9))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ ((n13 * n0) + (n1 * n14))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + ((n13 * n0) + (n1 * n14)))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + (n14 * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + (n14 * n0))))))))))))) ∧ (((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n3) * n9))) + n6)))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n7)))))))))))) → (∃ n8 : Nat, ((n4 * n8) = (((n1 * n5) * (n5 * n6)) + n6)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)))) → (((∃ n17 : Nat, (((Nat.succ ((n15 * n0) + (n1 * n16))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + ((n15 * n0) + (n1 * n16)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + (n16 * n0))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + (n16 * n0))))))))))))) ∧ (((∃ n14 : Nat, (((Nat.succ n4) + n14) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n2) * n11))) + n4)))) ∧ ((∃ n14 : Nat, (((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n5)))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)))) → (((∃ n17 : Nat, (((Nat.succ ((n15 * n0) + (n1 * n16))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + ((n15 * n0) + (n1 * n16)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + (n16 * n0))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + (n16 * n0))))))))))))) ∧ (((∃ n14 : Nat, (((Nat.succ n6) + n14) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n3) * n11))) + n6)))) ∧ ((∃ n14 : Nat, (((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ n3) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n7)))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (((Nat.succ (Nat.succ 0)) * n2) + n3))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)))) → (((∃ n17 : Nat, (((Nat.succ ((n15 * n0) + (n1 * n16))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + ((n15 * n0) + (n1 * n16)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + (n16 * n0))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + (n16 * n0))))))))))))) ∧ (((∃ n14 : Nat, (((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n2) + n3)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n2) + n3)) * n11))) + n8)))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n2) + n3)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n2) + n3)) * n13))) + n9)))))))))))) → (∃ n10 : Nat, (∃ n11 : Nat, (((n8 + n6) + (n4 * n10)) = (0 + (n4 * n11))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → (((n4 + n3) = ((Nat.succ (Nat.succ 0)) * n2)) → ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n2)) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) → (((∃ n18 : Nat, (((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n5) + n15) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n2) * n12))) + n5)))) ∧ ((∃ n15 : Nat, (((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n6)))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n3)) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) → (((∃ n18 : Nat, (((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n7) + n15) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n3) * n12))) + n7)))) ∧ ((∃ n15 : Nat, (((Nat.succ n8) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n8)))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) → (((∃ n18 : Nat, (((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ n4) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n4) * n12))) + n9)))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n4) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n4) * n14))) + n10)))))))))))) → (∃ n11 : Nat, (∃ n12 : Nat, (((n9 + n7) + (n5 * n11)) = (0 + (n5 * n12))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)))) → (((∃ n17 : Nat, (((Nat.succ ((n15 * n0) + (n1 * n16))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + ((n15 * n0) + (n1 * n16)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + (n16 * n0))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + (n16 * n0))))))))))))) ∧ (((∃ n14 : Nat, (((Nat.succ n4) + n14) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n2) * n11))) + n4)))) ∧ ((∃ n14 : Nat, (((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n5)))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)))) → (((∃ n17 : Nat, (((Nat.succ ((n15 * n0) + (n1 * n16))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + ((n15 * n0) + (n1 * n16)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + (n16 * n0))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + (n16 * n0))))))))))))) ∧ (((∃ n14 : Nat, (((Nat.succ n6) + n14) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n3) * n11))) + n6)))) ∧ ((∃ n14 : Nat, (((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ n3) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n7)))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n3))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)))) → (((∃ n17 : Nat, (((Nat.succ ((n15 * n0) + (n1 * n16))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + ((n15 * n0) + (n1 * n16)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + (n16 * n0))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + (n16 * n0))))))))))))) ∧ (((∃ n14 : Nat, (((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n3)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n3)) * n11))) + n8)))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n3)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n3)) * n13))) + n9)))))))))))) → (∃ n10 : Nat, (∃ n11 : Nat, ((n8 + (n4 * n10)) = (n6 + (n4 * n11))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → (((n4 + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) → (((n5 + n3) = ((Nat.succ (Nat.succ 0)) * n2)) → ((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ (((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + 0)))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n16) + n19) = n2)) → (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n16) * n13)))) ∧ (∃ n19 : Nat, (n12 = ((n19 * (Nat.succ ((Nat.succ n16) * n13))) + n17)))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n19 : Nat, (n14 = ((n19 * (Nat.succ ((Nat.succ n16) * n15))) + n18)))) → (((∃ n19 : Nat, (((Nat.succ ((n17 * n0) + (n1 * n18))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n13)))) ∧ (∃ n19 : Nat, (n12 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n13))) + ((n17 * n0) + (n1 * n18)))))) ∧ ((∃ n19 : Nat, (((Nat.succ (n17 + (n18 * n0))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n19 : Nat, (n14 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 + (n18 * n0))))))))))))) ∧ (((∃ n16 : Nat, (((Nat.succ n6) + n16) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n2) * n13))) + n6)))) ∧ ((∃ n16 : Nat, (((Nat.succ n7) + n16) = (Nat.succ ((Nat.succ n2) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n7)))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ (((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + 0)))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n16) + n19) = n3)) → (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n16) * n13)))) ∧ (∃ n19 : Nat, (n12 = ((n19 * (Nat.succ ((Nat.succ n16) * n13))) + n17)))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n19 : Nat, (n14 = ((n19 * (Nat.succ ((Nat.succ n16) * n15))) + n18)))) → (((∃ n19 : Nat, (((Nat.succ ((n17 * n0) + (n1 * n18))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n13)))) ∧ (∃ n19 : Nat, (n12 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n13))) + ((n17 * n0) + (n1 * n18)))))) ∧ ((∃ n19 : Nat, (((Nat.succ (n17 + (n18 * n0))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n19 : Nat, (n14 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 + (n18 * n0))))))))))))) ∧ (((∃ n16 : Nat, (((Nat.succ n8) + n16) = (Nat.succ ((Nat.succ n3) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n3) * n13))) + n8)))) ∧ ((∃ n16 : Nat, (((Nat.succ n9) + n16) = (Nat.succ ((Nat.succ n3) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n3) * n15))) + n9)))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ (((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + 0)))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n16) + n19) = n4)) → (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n16) * n13)))) ∧ (∃ n19 : Nat, (n12 = ((n19 * (Nat.succ ((Nat.succ n16) * n13))) + n17)))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n19 : Nat, (n14 = ((n19 * (Nat.succ ((Nat.succ n16) * n15))) + n18)))) → (((∃ n19 : Nat, (((Nat.succ ((n17 * n0) + (n1 * n18))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n13)))) ∧ (∃ n19 : Nat, (n12 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n13))) + ((n17 * n0) + (n1 * n18)))))) ∧ ((∃ n19 : Nat, (((Nat.succ (n17 + (n18 * n0))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n19 : Nat, (n14 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 + (n18 * n0))))))))))))) ∧ (((∃ n16 : Nat, (((Nat.succ n10) + n16) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n4) * n13))) + n10)))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n4) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n11)))))))))))) → (∃ n12 : Nat, (∃ n13 : Nat, ((n10 + (n6 * n12)) = (n8 + (n6 * n13)))))))))))))))))))))))))))) :=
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
