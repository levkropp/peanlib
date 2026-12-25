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
  peanis_table% "v n7
v n5
* 0 1
v n6
v n4
* 3 4
+ 2 5
v n3
z
* 7 8
v n2
* 10 8
+ 9 11
v n1
* 12 13
+ 11 9
v n0
* 15 16
+ 14 17
+ 6 18
* 3 1
* 0 4
+ 20 21
+ 19 22
* 15 13
* 12 16
+ 24 25
+ 22 26
+ 27 6
= 23 28
all 29
all 30
all 31
all 32
all 33
all 34
all 35
all 36
* 1 7
* 4 10
+ 38 39
* 8 13
* 8 16
+ 41 42
+ 40 43
* 4 7
* 1 10
+ 45 46
+ 44 47
+ 47 43
+ 49 40
= 48 50
all 51
all 52
all 53
all 54
all 55
all 56
* 8 1
* 8 4
+ 58 59
s 8
* 7 61
+ 62 11
* 63 13
* 10 61
+ 65 9
* 66 16
+ 64 67
+ 60 68
* 10 13
* 7 16
+ 70 71
+ 69 72
* 66 13
* 63 16
+ 74 75
+ 60 76
* 7 13
* 10 16
+ 78 79
+ 77 80
= 73 81
all 82
all 83
all 84
all 85
all 86
all 87
* 8 7
* 8 10
+ 89 90
* 61 13
+ 92 42
+ 91 93
+ 94 16
* 61 16
+ 41 96
+ 91 97
+ 98 13
= 95 99
all 100
all 101
all 102
all 103
* 8 8
+ 105 105
* 13 61
* 16 8
+ 107 108
* 109 61
* 16 61
* 13 8
+ 111 112
* 113 8
+ 110 114
+ 106 115
+ 116 16
* 113 61
* 109 8
+ 118 119
+ 106 120
+ 121 13
= 117 122
all 123
all 124
* 8 61
+ 126 105
* 61 8
+ 128 105
+ 127 129
+ 130 8
+ 105 128
+ 127 132
+ 133 8
= 131 134
* 8 0
* 8 3
+ 136 137
* 1 61
* 4 8
+ 139 140
* 141 8
* 4 61
* 1 8
+ 143 144
* 145 8
+ 142 146
+ 138 147
* 148 7
+ 146 142
+ 138 150
* 151 10
+ 149 152
* 61 0
+ 154 137
+ 106 155
* 1 156
* 61 3
+ 136 158
+ 106 159
* 4 160
+ 157 161
* 162 13
* 4 156
* 1 160
+ 164 165
* 166 16
+ 163 167
+ 153 168
* 4 0
* 1 3
+ 170 171
* 172 13
* 1 0
* 4 3
+ 174 175
* 176 16
+ 173 177
+ 169 178
* 151 7
* 148 10
+ 180 181
* 166 13
* 162 16
+ 183 184
+ 182 185
* 176 13
* 172 16
+ 187 188
+ 186 189
= 179 190
all 191
all 192
all 193
all 194
all 195
all 196
all 197
all 198
* 156 13
* 160 16
+ 200 201
+ 153 202
* 3 13
* 0 16
+ 204 205
+ 203 206
* 160 13
* 156 16
+ 208 209
+ 182 210
* 0 13
* 3 16
+ 212 213
+ 211 214
= 207 215
all 216
all 217
all 218
all 219
all 220
all 221
all 222
all 223
+ 114 119
+ 91 225
+ 4 226
+ 1 227
+ 119 114
+ 91 229
+ 1 230
+ 4 231
= 228 232
all 233
all 234
all 235
all 236
all 237
all 238
+ 106 97
+ 8 240
+ 13 241
+ 106 93
+ 8 243
+ 16 244
= 242 245
all 246
all 247
+ 13 16
+ 16 13
= 249 250
all 251
all 252
+ 8 8
= 254 254
bot
imp 255 256
imp 253 257
imp 258 256
imp 259 256
imp 255 260
imp 261 256
imp 262 256
imp 253 263
imp 264 256
imp 265 256
imp 255 266
imp 267 256
imp 268 256
imp 253 269
imp 270 256
imp 271 256
imp 57 272
imp 273 256
imp 274 256
imp 37 275
imp 276 256
imp 277 256
imp 248 278
imp 279 256
imp 280 256
imp 239 281
imp 282 256
imp 283 256
imp 224 284
imp 285 256
imp 286 256
imp 199 287
imp 288 256
imp 289 256
imp 135 290
imp 291 256
imp 292 256
imp 125 293
imp 294 256
imp 295 256
imp 104 296
imp 297 256
imp 298 256
imp 88 299
imp 300 256
imp 301 256
imp 57 302
imp 303 256
imp 304 256
imp 37 305
imp 306 256
imp 307 256
imp 57 308
imp 309 256
imp 310 256
imp 37 311
imp 312 256"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
v n7
v n5
* 76 77
v n6
v n4
* 79 80
+ 78 81
v n3
* 83 0
* 17 0
+ 84 85
* 86 5
+ 85 84
* 88 1
+ 87 89
+ 82 90
* 79 77
* 76 80
+ 92 93
+ 91 94
* 88 5
* 86 1
+ 96 97
+ 94 98
+ 99 82
= 95 100
all 101
all 102
all 103
all 104
all 105
all 106
all 107
all 108
* 77 83
* 80 17
+ 110 111
* 0 5
+ 113 36
+ 112 114
* 80 83
* 77 17
+ 116 117
+ 115 118
+ 118 114
+ 120 112
= 119 121
all 122
all 123
all 124
all 125
all 126
all 127
* 0 77
* 0 80
+ 129 130
* 83 39
+ 132 85
* 133 5
* 17 39
+ 135 84
* 136 1
+ 134 137
+ 131 138
* 83 1
+ 57 140
+ 139 141
* 136 5
* 133 1
+ 143 144
+ 131 145
* 83 5
+ 147 58
+ 146 148
= 142 149
all 150
all 151
all 152
all 153
all 154
all 155
* 0 83
* 0 17
+ 157 158
* 39 5
+ 160 36
+ 159 161
+ 162 1
+ 113 43
+ 159 164
+ 165 5
= 163 166
all 167
all 168
all 169
all 170
* 0 0
+ 172 172
* 5 39
* 1 0
+ 174 175
* 176 39
* 5 0
+ 40 178
* 179 0
+ 177 180
+ 173 181
+ 182 1
* 179 39
* 176 0
+ 184 185
+ 173 186
+ 187 5
= 183 188
all 189
all 190
* 0 39
+ 192 172
* 39 0
+ 194 172
+ 193 195
+ 196 0
+ 172 194
+ 193 198
+ 199 0
= 197 200
* 0 76
* 0 79
+ 202 203
* 77 39
* 80 0
+ 205 206
* 207 0
* 80 39
* 77 0
+ 209 210
* 211 0
+ 208 212
+ 204 213
* 214 83
+ 212 208
+ 204 216
* 217 17
+ 215 218
* 39 76
+ 220 203
+ 173 221
* 77 222
* 39 79
+ 202 224
+ 173 225
* 80 226
+ 223 227
* 228 5
* 80 222
* 77 226
+ 230 231
* 232 1
+ 229 233
+ 219 234
* 80 76
* 77 79
+ 236 237
* 238 5
* 77 76
* 80 79
+ 240 241
* 242 1
+ 239 243
+ 235 244
* 217 83
* 214 17
+ 246 247
* 232 5
* 228 1
+ 249 250
+ 248 251
* 242 5
* 238 1
+ 253 254
+ 252 255
= 245 256
all 257
all 258
all 259
all 260
all 261
all 262
all 263
all 264
* 222 5
* 226 1
+ 266 267
+ 219 268
* 79 5
* 76 1
+ 270 271
+ 269 272
* 226 5
* 222 1
+ 274 275
+ 248 276
* 76 5
* 79 1
+ 278 279
+ 277 280
= 273 281
all 282
all 283
all 284
all 285
all 286
all 287
all 288
all 289
+ 180 185
+ 159 291
+ 80 292
+ 77 293
+ 185 180
+ 159 295
+ 77 296
+ 80 297
= 294 298
all 299
all 300
all 301
all 302
all 303
all 304
+ 173 164
+ 0 306
+ 5 307
+ 173 161
+ 0 309
+ 1 310
= 308 311
all 312
all 313
+ 0 0
= 315 315
bot
imp 316 317
imp 16 318
imp 319 317
imp 320 317
imp 316 321
imp 322 317
imp 323 317
imp 16 324
imp 325 317
imp 326 317
imp 316 327
imp 328 317
imp 329 317
imp 16 330
imp 331 317
imp 332 317
imp 128 333
imp 334 317
imp 335 317
imp 109 336
imp 337 317
imp 338 317
imp 314 339
imp 340 317
imp 341 317
imp 305 342
imp 343 317
imp 344 317
imp 290 345
imp 346 317
imp 347 317
imp 265 348
imp 349 317
imp 350 317
imp 201 351
imp 352 317
imp 353 317
imp 191 354
imp 355 317
imp 356 317
imp 171 357
imp 358 317
imp 359 317
imp 156 360
imp 361 317
imp 362 317
imp 128 363
imp 364 317
imp 365 317
imp 109 366
imp 367 317
imp 368 317
imp 128 369
imp 370 317
hyp
mp 109 372 372
mp 128 372 372
mp 156 372 372
mp 171 372 372
mp 191 372 372
mp 201 372 372
mp 265 372 372
mp 290 372 372
mp 305 372 372
mp 314 372 372
mp 16 372 372
mp 316 372 372
mp 316 383 372
intro 385
mp 320 384 386
intro 387
mp 323 383 388
intro 389
mp 326 384 390
intro 391
mp 329 383 392
intro 393
mp 332 374 394
intro 395
mp 335 373 396
intro 397
mp 338 382 398
intro 399
mp 341 381 400
intro 401
mp 344 380 402
intro 403
mp 347 379 404
intro 405
mp 350 378 406
intro 407
mp 353 377 408
intro 409
mp 356 376 410
intro 411
mp 359 375 412
intro 413
mp 362 374 414
intro 415
mp 365 373 416
intro 417
mp 368 374 418
intro 419
mp 371 373 420
intro 421
intro 422
mp 316 423 372
intro 424
+ 1 17
= 25 426
spec 15 5 372
spec 427 1 428
gen 429
gen 430
mp 16 425 431
intro 432
mp 316 433 372
intro 434
mp 16 435 431
intro 436
refl 315
law 438
mp 316 437 439
intro 440
mp 16 441 431
intro 442
+ 81 110
+ 158 113
+ 444 445
* 77 80
* 79 83
+ 447 448
+ 446 449
= 450 1
* 17 80
* 17 77
* 83 80
* 83 77
+ 454 455
+ 453 456
+ 452 457
+ 449 445
+ 459 444
= 1 460
= 460 1
+ 453 454
+ 452 455
+ 463 464
* 83 79
* 80 77
+ 466 467
+ 455 241
+ 468 469
= 470 1
+ 452 456
+ 453 472
+ 455 1
+ 466 474
+ 466 1
+ 455 476
= 475 477
+ 236 8
+ 236 1
+ 5 480
= 479 481
all 482
spec 34 453 372
spec 483 452 484
spec 478 456 485
+ 454 464
+ 453 487
+ 467 469
+ 466 489
= 490 476
+ 467 474
+ 467 1
+ 455 493
= 492 494
+ 237 8
+ 237 1
+ 5 497
= 496 498
all 499
spec 34 454 372
spec 500 452 501
spec 495 455 502
refl 488
law 504
subst 491 487 472 503 505
+ 468 1
+ 466 493
= 507 508
+ 236 5
+ 510 1
= 511 479
all 512
spec 23 453 372
spec 513 454 514
spec 509 464 515
subst 471 488 473 506 516
subst 471 473 458 486 517
+ 463 112
+ 468 444
= 520 507
= 444 1
+ 455 452
+ 241 1
+ 1 241
= 524 525
spec 15 455 372
spec 526 452 527
+ 455 111
+ 241 110
= 530 524
* 77 1
* 1 77
= 532 533
spec 54 80 372
spec 534 17 535
refl 529
law 537
subst 531 111 452 536 538
+ 1 110
= 444 540
* 1 79
= 279 542
spec 54 77 372
spec 543 83 544
refl 112
law 546
subst 541 110 455 545 547
subst 522 529 523 539 548
subst 522 523 464 528 549
refl 519
law 551
subst 521 112 464 550 552
+ 1 444
= 460 554
= 459 1
+ 463 0
add0 463
law 558
+ 463 114
+ 468 445
= 561 507
= 445 1
add0 0
law 564
+ 0 36
+ 0 113
= 567 2
spec 37 1 372
refl 566
law 570
subst 568 36 0 569 571
+ 1 113
= 445 573
spec 37 5 372
refl 114
law 576
subst 574 113 0 575 577
subst 563 566 315 572 578
subst 563 315 0 565 579
refl 560
law 581
subst 562 114 0 580 582
+ 1 445
= 459 584
= 449 1
+ 454 453
+ 1 467
= 493 588
spec 15 454 372
spec 589 453 590
+ 454 117
+ 467 448
= 593 493
spec 543 17 544
refl 592
law 596
subst 594 117 453 595 597
+ 1 448
= 449 599
spec 534 83 535
refl 118
law 602
subst 600 116 454 601 603
subst 586 592 587 598 604
subst 586 587 463 591 605
refl 120
law 607
subst 585 118 463 606 608
subst 556 560 557 583 609
subst 556 557 463 559 610
refl 121
law 612
subst 555 120 463 611 613
subst 462 519 465 553 614
subst 462 465 458 518 615
subst 461 121 458 616 613
+ 464 463
+ 469 468
= 619 1
+ 455 463
+ 452 621
+ 241 468
+ 455 623
= 624 474
= 623 1
+ 455 454
+ 453 627
+ 241 467
+ 466 629
= 630 476
spec 526 454 527
refl 628
law 633
subst 631 627 456 632 634
+ 241 476
+ 466 524
= 636 637
+ 240 8
+ 240 1
+ 5 640
= 639 641
all 642
spec 34 455 372
spec 643 453 644
spec 638 454 645
subst 626 628 457 635 646
refl 622
law 648
subst 625 621 457 647 649
+ 469 1
+ 455 524
= 651 652
+ 241 5
+ 654 1
+ 241 8
= 655 656
all 657
spec 23 452 372
spec 658 455 659
spec 653 463 660
subst 620 622 458 650 661
+ 464 118
+ 469 449
= 664 651
refl 663
law 666
subst 665 118 463 606 667
+ 1 449
= 450 669
= 446 1
+ 464 0
add0 464
law 673
+ 464 114
+ 469 445
= 676 651
refl 675
law 678
subst 677 114 0 580 679
= 446 584
refl 115
law 682
subst 681 112 464 550 683
subst 671 675 672 680 684
subst 671 672 464 674 685
refl 119
law 687
subst 670 115 464 686 688
subst 451 663 618 668 689
subst 451 618 458 662 690
subst 451 458 121 617 691
gen 692
gen 693
gen 694
gen 695
gen 696
gen 697
mp 128 443 698
intro 699
v n8
* 701 79
+ 702 78
+ 206 84
* 704 17
+ 84 206
* 706 5
+ 705 707
+ 703 708
* 76 79
* 701 77
+ 710 711
+ 709 712
= 713 1
+ 237 240
+ 236 715
+ 241 716
* 706 17
* 704 5
+ 718 719
+ 712 720
+ 721 703
= 1 722
= 722 1
+ 241 240
+ 238 725
* 77 701
* 79 76
+ 727 728
* 79 701
+ 240 730
+ 729 731
= 732 1
+ 241 715
+ 236 734
+ 727 640
+ 727 1
+ 240 737
= 736 738
v n9
* 79 740
+ 741 8
+ 741 1
+ 5 743
= 742 744
all 745
spec 34 236 372
spec 746 241 747
spec 739 715 748
+ 237 725
+ 236 750
+ 728 731
+ 727 752
= 753 737
+ 728 640
+ 728 1
+ 240 756
= 755 757
* 76 701
+ 759 8
+ 759 1
+ 5 761
= 760 762
all 763
spec 34 237 372
spec 764 241 765
spec 758 240 766
refl 751
law 768
subst 754 750 734 767 769
+ 729 1
+ 727 756
= 771 772
+ 741 5
+ 774 1
= 775 742
all 776
spec 23 236 372
spec 777 237 778
spec 773 725 779
subst 733 751 735 770 780
subst 733 735 717 749 781
+ 238 82
+ 729 703
= 784 771
= 703 1
+ 730 1
+ 1 730
= 787 788
spec 15 240 372
spec 789 241 790
+ 240 81
+ 730 78
= 793 787
* 1 76
= 271 795
spec 54 79 372
spec 796 80 797
refl 792
law 799
subst 794 81 241 798 800
+ 1 78
= 703 802
* 701 1
* 1 701
= 804 805
spec 54 76 372
spec 806 77 807
refl 82
law 809
subst 803 78 240 808 810
subst 786 792 242 801 811
subst 786 242 725 791 812
refl 783
law 814
subst 785 82 725 813 815
+ 1 703
= 722 817
= 721 1
+ 238 0
add0 238
law 821
+ 238 98
+ 729 720
= 824 771
= 720 1
+ 0 97
+ 0 719
= 828 2
= 719 1
= 719 52
= 704 1
+ 0 85
+ 0 84
= 834 2
mul0 17
law 836
refl 833
law 838
subst 835 85 0 837 839
+ 1 84
= 704 841
mul0 83
law 843
refl 86
law 845
subst 842 84 0 844 846
subst 832 833 315 840 847
subst 832 315 0 565 848
refl 97
law 850
subst 831 86 0 849 851
subst 830 36 0 569 852
refl 827
law 854
subst 829 97 0 853 855
+ 1 719
= 720 857
= 718 1
* 1 17
= 718 860
= 706 1
+ 0 206
= 863 2
refl 834
law 865
subst 864 84 0 844 866
+ 1 206
= 706 868
refl 88
law 870
subst 869 85 0 837 871
subst 862 834 315 867 872
subst 862 315 0 565 873
refl 96
law 875
subst 861 88 0 874 876
subst 859 113 0 575 877
refl 98
law 879
subst 858 96 0 878 880
subst 826 827 315 856 881
subst 826 315 0 565 882
refl 823
law 884
subst 825 98 0 883 885
+ 1 720
= 721 887
= 712 1
+ 237 236
+ 1 728
= 756 891
spec 15 237 372
spec 892 236 893
+ 237 93
+ 728 711
= 896 756
spec 806 80 807
refl 895
law 899
subst 897 93 236 898 900
+ 1 711
= 712 902
spec 796 77 797
refl 94
law 905
subst 903 92 237 904 906
subst 889 895 890 901 907
subst 889 890 238 894 908
refl 99
law 910
subst 888 94 238 909 911
subst 819 823 820 886 912
subst 819 820 238 822 913
refl 100
law 915
subst 818 99 238 914 916
subst 724 783 726 816 917
subst 724 726 717 782 918
subst 723 100 717 919 916
+ 725 238
+ 731 729
= 922 1
+ 240 238
+ 241 924
+ 730 729
+ 240 926
= 927 640
= 926 1
+ 240 237
+ 236 930
+ 730 728
+ 727 932
= 933 737
spec 789 237 790
refl 931
law 936
subst 934 930 715 935 937
+ 730 737
+ 727 787
= 939 940
* 76 740
+ 942 8
+ 942 1
+ 5 944
= 943 945
all 946
spec 34 240 372
spec 947 236 948
spec 941 237 949
subst 929 931 716 938 950
refl 925
law 952
subst 928 924 716 951 953
+ 731 1
+ 240 787
= 955 956
+ 730 5
+ 958 1
+ 730 8
= 959 960
all 961
spec 23 241 372
spec 962 240 963
spec 957 238 964
subst 923 925 717 954 965
+ 725 94
+ 731 712
= 968 955
refl 967
law 970
subst 969 94 238 909 971
+ 1 712
= 713 973
= 709 1
+ 725 0
add0 725
law 977
+ 725 90
+ 731 708
= 980 955
= 708 1
+ 0 89
+ 0 707
= 984 2
= 707 1
= 707 52
refl 89
law 988
subst 987 88 0 874 989
subst 986 36 0 569 990
refl 983
law 992
subst 985 89 0 991 993
+ 1 707
= 708 995
= 705 1
= 705 860
refl 87
law 999
subst 998 86 0 849 1000
subst 997 113 0 575 1001
refl 90
law 1003
subst 996 87 0 1002 1004
subst 982 983 315 994 1005
subst 982 315 0 565 1006
refl 979
law 1008
subst 981 90 0 1007 1009
+ 1 708
= 709 1011
refl 91
law 1013
subst 1012 82 725 813 1014
subst 975 979 976 1010 1015
subst 975 976 725 978 1016
refl 95
law 1018
subst 974 91 725 1017 1019
subst 714 967 921 972 1020
subst 714 921 717 966 1021
subst 714 717 100 920 1022
gen 1023
gen 1024
gen 1025
gen 1026
gen 1027
gen 1028
gen 1029
gen 1030
mp 109 700 1031
intro 1032
+ 158 160
+ 173 1034
+ 0 1035
+ 17 1036
= 1037 1
* 39 17
+ 1039 113
+ 173 1040
+ 0 1041
+ 5 1042
= 1 1043
= 1043 8
= 1042 1
+ 0 5
spec 3 5 372
= 1042 2
= 1041 1
+ 0 161
+ 0 1040
= 1052 2
= 1040 1
+ 5 0
add0 5
law 1056
+ 5 36
+ 17 113
= 1059 25
refl 1058
law 1061
subst 1060 36 0 569 1062
= 1040 573
spec 44 5 372
refl 161
law 1066
subst 1064 160 5 1065 1067
subst 1054 1058 1055 1063 1068
subst 1054 1055 5 1057 1069
refl 1051
law 1071
subst 1053 161 5 1070 1072
+ 1 1040
= 1041 1074
= 173 1
+ 0 172
= 1077 2
mul0 0
law 1079
refl 1077
law 1081
subst 1078 172 0 1080 1082
+ 1 172
= 173 1084
refl 173
law 1086
subst 1085 172 0 1080 1087
subst 1076 1077 315 1083 1088
subst 1076 315 0 565 1089
refl 309
law 1091
subst 1075 173 0 1090 1092
subst 1050 1051 1047 1073 1093
subst 1050 1047 5 1048 1094
refl 310
law 1096
subst 1049 309 5 1095 1097
subst 1046 1047 5 1048 1098
refl 311
law 1100
subst 1045 310 5 1099 1101
subst 1044 311 13 1102 1101
= 1037 25
= 1036 1
spec 3 1 372
= 1036 2
= 1035 1
+ 0 164
+ 0 1034
= 1110 2
= 1034 1
+ 0 43
+ 0 160
= 1114 2
spec 44 1 372
refl 1113
law 1117
subst 1115 43 1 1116 1118
+ 1 160
= 1034 1120
refl 164
law 1122
subst 1121 113 0 575 1123
subst 1112 1113 2 1119 1124
subst 1112 2 1 1106 1125
refl 1109
law 1127
subst 1111 164 1 1126 1128
+ 1 1034
= 1035 1130
refl 306
law 1132
subst 1131 173 0 1090 1133
subst 1108 1109 2 1129 1134
subst 1108 2 1 1106 1135
refl 307
law 1137
subst 1107 306 1 1136 1138
subst 1105 2 1 1106 1139
refl 308
law 1141
subst 1104 307 1 1140 1142
subst 1038 8 13 429 1143
subst 1038 13 311 1103 1144
gen 1145
gen 1146
mp 314 1033 1147
intro 1148
+ 130 157
+ 174 85
* 1151 0
+ 135 178
* 1153 0
+ 1152 1154
+ 1150 1155
+ 77 1156
+ 79 1157
= 1158 1
+ 80 77
+ 1154 1152
+ 1150 1161
+ 79 1162
+ 77 1163
= 1 1164
+ 77 1
= 1164 1166
= 1163 1
+ 77 0
add0 77
law 1170
+ 79 1
= 1163 1172
= 1162 1
+ 0 295
+ 0 1161
= 1176 2
= 1161 1
+ 0 180
+ 0 1152
= 1180 2
= 1152 1
mul0 1
law 1183
= 1152 175
= 1151 1
+ 1 0
add0 1
law 1188
+ 1 178
+ 5 85
= 1191 8
mul0 5
law 1193
refl 1190
law 1195
subst 1192 178 0 1194 1196
+ 1 85
= 1151 1198
spec 41 1 372
refl 179
law 1201
subst 1199 40 1 1200 1202
subst 1186 1190 1187 1197 1203
subst 1186 1187 1 1189 1204
refl 180
law 1206
subst 1185 179 1 1205 1207
subst 1182 175 0 1184 1208
refl 1179
law 1210
subst 1181 180 0 1209 1211
+ 1 1152
= 1161 1213
= 1154 1
= 1154 175
= 1153 1
+ 5 175
+ 17 178
= 1219 25
refl 1218
law 1221
subst 1220 175 0 1184 1222
= 1153 1190
spec 41 5 372
refl 176
law 1226
subst 1224 174 5 1225 1227
subst 1217 1218 1055 1223 1228
subst 1217 1055 5 1057 1229
refl 185
law 1231
subst 1216 176 5 1230 1232
subst 1215 178 0 1194 1233
refl 295
law 1235
subst 1214 185 0 1234 1236
subst 1178 1179 315 1212 1237
subst 1178 315 0 565 1238
refl 1175
law 1240
subst 1177 295 0 1239 1241
+ 1 1161
= 1162 1243
= 1150 1
+ 0 158
+ 0 157
= 1247 2
spec 37 17 372
refl 1246
law 1250
subst 1248 158 0 1249 1251
+ 1 157
= 1150 1253
spec 37 83 372
refl 159
law 1256
subst 1254 157 0 1255 1257
subst 1245 1246 315 1252 1258
subst 1245 315 0 565 1259
refl 296
law 1261
subst 1244 159 0 1260 1262
subst 1174 1175 315 1242 1263
subst 1174 315 0 565 1264
refl 297
law 1266
subst 1173 296 0 1265 1267
subst 1168 1169 77 1171 1268
refl 298
law 1270
subst 1167 297 77 1269 1271
subst 1165 298 1160 1272 1271
+ 77 80
+ 1 79
= 1172 1275
spec 15 77 372
spec 1276 80 1277
= 1158 1172
= 1157 1
+ 80 0
add0 80
law 1282
= 1157 1166
= 1156 1
+ 0 291
+ 0 1155
= 1287 2
= 1155 1
+ 0 185
+ 0 1154
= 1291 2
refl 1290
law 1293
subst 1292 185 0 1234 1294
+ 1 1154
= 1155 1296
refl 291
law 1298
subst 1297 180 0 1209 1299
subst 1289 1290 315 1295 1300
subst 1289 315 0 565 1301
refl 1286
law 1303
subst 1288 291 0 1302 1304
+ 1 1155
= 1156 1306
refl 292
law 1308
subst 1307 159 0 1260 1309
subst 1285 1286 315 1305 1310
subst 1285 315 0 565 1311
refl 293
law 1313
subst 1284 292 0 1312 1314
subst 1280 1281 80 1283 1315
refl 294
law 1317
subst 1279 293 80 1316 1318
subst 1159 1274 1160 1278 1319
subst 1159 1160 298 1273 1320
gen 1321
gen 1322
gen 1323
gen 1324
gen 1325
gen 1326
mp 305 1149 1327
intro 1328
* 0 701
+ 1330 202
* 79 39
+ 1332 210
* 1333 0
* 79 0
+ 205 1335
* 1336 0
+ 1334 1337
+ 1331 1338
* 1339 80
+ 1337 1334
+ 1331 1341
* 1342 83
+ 1340 1343
* 39 701
+ 1345 202
+ 173 1346
* 1347 17
+ 1330 220
+ 173 1349
* 1350 5
+ 1348 1351
+ 1344 1352
* 76 17
* 701 5
+ 1354 1355
+ 1353 1356
= 1357 1
* 5 79
* 5 76
+ 1359 1360
+ 795 1361
+ 542 1362
* 1342 80
* 1339 83
+ 1364 1365
* 1350 17
* 1347 5
+ 1367 1368
+ 1366 1369
* 701 17
+ 1371 278
+ 1370 1372
= 1 1373
= 1373 1
+ 795 1359
+ 542 1360
+ 1376 1377
* 5 701
* 17 76
+ 1379 1380
* 17 701
+ 1360 1382
+ 1381 1383
= 1384 1
+ 542 1361
+ 795 1386
+ 1360 1
+ 1379 1388
+ 1379 1
+ 1360 1390
= 1389 1391
* 17 740
+ 1393 8
+ 1393 1
+ 5 1395
= 1394 1396
all 1397
spec 34 795 372
spec 1398 542 1399
spec 1392 1361 1400
+ 1359 1377
+ 795 1402
+ 1380 1383
+ 1379 1404
= 1405 1390
+ 1380 1388
+ 1380 1
+ 1360 1408
= 1407 1409
* 83 701
+ 1411 8
+ 1411 1
+ 5 1413
= 1412 1414
all 1415
spec 34 1359 372
spec 1416 542 1417
spec 1410 1360 1418
refl 1403
law 1420
subst 1406 1402 1386 1419 1421
+ 1381 1
+ 1379 1408
= 1423 1424
+ 1393 5
+ 1426 1
= 1427 1394
all 1428
spec 23 795 372
spec 1429 1359 1430
spec 1425 1377 1431
subst 1385 1403 1387 1422 1432
subst 1385 1387 1363 1401 1433
+ 1376 280
+ 1381 1372
= 1436 1423
= 1372 1
+ 1360 542
+ 1382 1
+ 1 1382
= 1440 1441
spec 15 1360 372
spec 1442 542 1443
+ 1360 279
+ 1382 278
= 1446 1440
spec 796 1 797
refl 1445
law 1449
subst 1447 279 542 1448 1450
+ 1 278
= 1372 1452
spec 806 5 807
refl 280
law 1455
subst 1453 278 1360 1454 1456
subst 1438 1445 1439 1451 1457
subst 1438 1439 1377 1444 1458
refl 1435
law 1460
subst 1437 280 1377 1459 1461
+ 1 1372
= 1373 1463
= 1370 1
+ 0 1376
spec 3 1376 372
+ 0 276
+ 0 1369
= 1469 2
= 1369 1
+ 1359 795
+ 1 1380
= 1408 1473
spec 15 1359 372
spec 1474 795 1475
+ 1359 275
+ 1380 1368
= 1478 1408
= 1368 1
spec 806 1 807
= 1368 52
= 1347 1
+ 0 76
spec 3 76 372
+ 0 221
+ 0 1346
= 1487 2
= 1346 1
+ 76 0
add0 76
law 1491
+ 76 203
+ 701 202
+ 701 1
= 1494 1495
spec 37 79 372
refl 1493
law 1498
subst 1496 203 0 1497 1499
+ 1 202
= 1346 1501
spec 44 76 372
refl 221
law 1504
subst 1502 220 76 1503 1505
subst 1489 1493 1490 1500 1506
subst 1489 1490 76 1492 1507
refl 1486
law 1509
subst 1488 221 76 1508 1510
+ 1 1346
= 1347 1512
refl 222
law 1514
subst 1513 173 0 1090 1515
subst 1483 1486 1484 1511 1516
subst 1483 1484 76 1485 1517
refl 275
law 1519
subst 1482 222 76 1518 1520
subst 1480 271 795 1481 1521
refl 1477
law 1523
subst 1479 275 795 1522 1524
+ 1 1368
= 1369 1526
= 1367 1
spec 796 5 797
= 1367 860
= 1350 1
+ 0 79
spec 3 79 372
+ 0 225
+ 0 1349
= 1535 2
= 1349 1
+ 0 224
+ 0 220
= 1539 2
spec 44 79 372
refl 1538
law 1542
subst 1540 224 79 1541 1543
+ 1 220
= 1349 1545
spec 37 76 372
refl 225
law 1548
subst 1546 202 0 1547 1549
subst 1537 1538 1532 1544 1550
subst 1537 1532 79 1533 1551
refl 1534
law 1553
subst 1536 225 79 1552 1554
+ 1 1349
= 1350 1556
refl 226
law 1558
subst 1557 173 0 1090 1559
subst 1531 1534 1532 1555 1560
subst 1531 1532 79 1533 1561
refl 274
law 1563
subst 1530 226 79 1562 1564
subst 1528 270 1359 1529 1565
refl 276
law 1567
subst 1527 274 1359 1566 1568
subst 1471 1477 1472 1525 1569
subst 1471 1472 1376 1476 1570
refl 1468
law 1572
subst 1470 276 1376 1571 1573
+ 1 1369
= 1370 1575
= 1366 1
+ 0 247
+ 0 1365
= 1579 2
= 1365 1
* 1 83
= 1365 1582
= 1339 1
+ 0 213
+ 0 1338
= 1586 2
= 1338 1
+ 0 212
+ 0 1337
= 1590 2
= 1337 1
mul0 80
law 1593
= 1337 175
= 1336 1
+ 80 210
+ 77 1335
= 1598 1166
mul0 77
law 1600
refl 1597
law 1602
subst 1599 210 0 1601 1603
+ 1 1335
= 1336 1605
spec 41 80 372
refl 211
law 1608
subst 1606 209 80 1607 1609
subst 1596 1597 1281 1604 1610
subst 1596 1281 80 1283 1611
refl 212
law 1613
subst 1595 211 80 1612 1614
subst 1592 206 0 1594 1615
refl 1589
law 1617
subst 1591 212 0 1616 1618
+ 1 1337
= 1338 1620
= 1334 1
= 1334 175
= 1333 1
+ 77 206
+ 79 210
= 1626 1172
refl 1625
law 1628
subst 1627 206 0 1594 1629
+ 1 210
= 1333 1631
spec 41 77 372
refl 207
law 1634
subst 1632 205 77 1633 1635
subst 1624 1625 1169 1630 1636
subst 1624 1169 77 1171 1637
refl 208
law 1639
subst 1623 207 77 1638 1640
subst 1622 210 0 1601 1641
refl 213
law 1643
subst 1621 208 0 1642 1644
subst 1588 1589 315 1619 1645
subst 1588 315 0 565 1646
refl 1585
law 1648
subst 1587 213 0 1647 1649
+ 1 1338
= 1339 1651
= 1331 1
+ 0 203
+ 0 202
= 1655 2
refl 1654
law 1657
subst 1656 203 0 1497 1658
= 1331 1501
refl 204
law 1661
subst 1660 202 0 1547 1662
subst 1653 1654 315 1659 1663
subst 1653 315 0 565 1664
refl 214
law 1666
subst 1652 204 0 1665 1667
subst 1584 1585 315 1650 1668
subst 1584 315 0 565 1669
refl 247
law 1671
subst 1583 214 0 1670 1672
subst 1581 158 0 1249 1673
refl 1578
law 1675
subst 1580 247 0 1674 1676
+ 1 1365
= 1366 1678
= 1364 1
* 1 80
= 1364 1681
= 1342 1
+ 0 216
+ 0 1341
= 1685 2
= 1341 1
+ 0 208
+ 0 1334
= 1689 2
refl 1688
law 1691
subst 1690 208 0 1642 1692
+ 1 1334
= 1341 1694
refl 216
law 1696
subst 1695 212 0 1616 1697
subst 1687 1688 315 1693 1698
subst 1687 315 0 565 1699
refl 1684
law 1701
subst 1686 216 0 1700 1702
+ 1 1341
= 1342 1704
refl 217
law 1706
subst 1705 204 0 1665 1707
subst 1683 1684 315 1703 1708
subst 1683 315 0 565 1709
refl 246
law 1711
subst 1682 217 0 1710 1712
subst 1680 157 0 1255 1713
refl 248
law 1715
subst 1679 246 0 1714 1716
subst 1577 1578 315 1677 1717
subst 1577 315 0 565 1718
refl 277
law 1720
subst 1576 248 0 1719 1721
subst 1465 1468 1466 1574 1722
subst 1465 1466 1376 1467 1723
refl 281
law 1725
subst 1464 277 1376 1724 1726
subst 1375 1435 1378 1462 1727
subst 1375 1378 1363 1434 1728
subst 1374 281 1363 1729 1726
+ 1377 1376
+ 1383 1381
= 1732 1
+ 1360 1376
+ 542 1734
+ 1382 1381
+ 1360 1736
= 1737 1388
= 1736 1
+ 1360 1359
+ 795 1740
+ 1382 1380
+ 1379 1742
= 1743 1390
spec 1442 1359 1443
refl 1741
law 1746
subst 1744 1740 1361 1745 1747
+ 1382 1390
+ 1379 1440
= 1749 1750
* 83 740
+ 1752 8
+ 1752 1
+ 5 1754
= 1753 1755
all 1756
spec 34 1360 372
spec 1757 795 1758
spec 1751 1359 1759
subst 1739 1741 1362 1748 1760
refl 1735
law 1762
subst 1738 1734 1362 1761 1763
+ 1383 1
+ 1360 1440
= 1765 1766
+ 1382 5
+ 1768 1
+ 1382 8
= 1769 1770
all 1771
spec 23 542 372
spec 1772 1360 1773
spec 1767 1376 1774
subst 1733 1735 1363 1764 1775
+ 1377 272
+ 1383 1356
= 1778 1765
= 1356 1
+ 1359 271
+ 1380 1355
= 1782 1408
refl 1781
law 1784
subst 1783 271 795 1481 1785
+ 1 1355
= 1356 1787
refl 272
law 1789
subst 1788 270 1359 1529 1790
subst 1780 1781 1472 1786 1791
subst 1780 1472 1376 1476 1792
refl 1777
law 1794
subst 1779 272 1376 1793 1795
+ 1 1356
= 1357 1797
= 1353 1
+ 0 1377
spec 3 1377 372
+ 0 268
+ 0 1352
= 1803 2
= 1352 1
+ 1360 267
+ 1382 1351
= 1807 1440
= 1351 1
= 1351 52
refl 267
law 1811
subst 1810 226 79 1562 1812
subst 1809 279 542 1448 1813
refl 1806
law 1815
subst 1808 267 542 1814 1816
+ 1 1351
= 1352 1818
= 1348 1
= 1348 860
refl 266
law 1822
subst 1821 222 76 1518 1823
subst 1820 278 1360 1454 1824
refl 268
law 1826
subst 1819 266 1360 1825 1827
subst 1805 1806 1439 1817 1828
subst 1805 1439 1377 1444 1829
refl 1802
law 1831
subst 1804 268 1377 1830 1832
+ 1 1352
= 1353 1834
= 1344 1
+ 0 218
+ 0 1343
= 1838 2
= 1343 1
= 1343 1582
refl 218
law 1842
subst 1841 217 0 1710 1843
subst 1840 158 0 1249 1844
refl 1837
law 1846
subst 1839 218 0 1845 1847
+ 1 1343
= 1344 1849
= 1340 1
= 1340 1681
refl 215
law 1853
subst 1852 214 0 1670 1854
subst 1851 157 0 1255 1855
refl 219
law 1857
subst 1850 215 0 1856 1858
subst 1836 1837 315 1848 1859
subst 1836 315 0 565 1860
refl 269
law 1862
subst 1835 219 0 1861 1863
subst 1799 1802 1800 1833 1864
subst 1799 1800 1377 1801 1865
refl 273
law 1867
subst 1798 269 1377 1866 1868
subst 1358 1777 1731 1796 1869
subst 1358 1731 1363 1776 1870
subst 1358 1363 281 1730 1871
gen 1872
gen 1873
gen 1874
gen 1875
gen 1876
gen 1877
gen 1878
gen 1879
mp 290 1329 1880
intro 1881
* 79 1347
* 77 1350
+ 1883 1884
* 1885 17
* 77 1347
* 79 1350
+ 1887 1888
* 1889 5
+ 1886 1890
+ 1344 1891
* 729 17
+ 730 240
* 1894 5
+ 1893 1895
+ 1892 1896
= 1897 1
* 1 241
* 1 236
* 1 237
* 1 240
* 5 241
* 5 236
* 5 237
* 5 240
+ 1905 1906
+ 1904 1907
+ 1903 1908
+ 1902 1909
+ 1901 1910
+ 1900 1911
+ 1899 1912
* 1889 17
* 1885 5
+ 1914 1915
+ 1366 1916
* 1894 17
* 729 5
+ 1918 1919
+ 1917 1920
= 1 1921
= 1921 1
+ 1904 1905
+ 1902 1924
+ 1899 1925
+ 1903 1906
+ 1901 1927
+ 1900 1928
+ 1926 1929
* 5 730
* 17 727
* 17 728
+ 1932 1933
+ 1931 1934
+ 1906 1935
* 5 727
* 5 728
* 17 240
* 17 730
+ 1939 1940
+ 1938 1941
+ 1937 1942
+ 1936 1943
= 1944 1
+ 1925 1929
+ 1899 1946
+ 1935 1943
+ 1906 1948
+ 1906 1
= 1949 1950
= 1948 1
+ 1901 1909
+ 1900 1953
+ 1902 1954
+ 1933 1940
+ 1932 1956
+ 1939 1957
+ 1938 1958
+ 1937 1959
+ 1931 1960
= 1961 1
+ 1902 1953
+ 1900 1963
+ 1931 1959
+ 1937 1965
+ 1937 1
= 1966 1967
+ 1938 1
+ 1931 1969
+ 1931 1
+ 1938 1971
= 1970 1972
* 17 942
+ 1974 8
+ 1974 1
+ 5 1976
= 1975 1977
all 1978
spec 34 1902 372
spec 1979 1901 1980
spec 1973 1909 1981
refl 1964
law 1983
subst 1968 1963 1911 1982 1984
+ 1931 1967
+ 1937 1971
= 1986 1987
spec 1979 1900 1980
spec 1988 1953 1989
subst 1962 1964 1912 1985 1990
+ 1924 1929
+ 1902 1992
+ 1934 1943
+ 1931 1994
= 1995 1971
= 1994 1
+ 1903 1907
+ 1901 1998
+ 1900 1999
+ 1904 2000
+ 1939 1956
+ 1938 2002
+ 1937 2003
+ 1932 2004
= 2005 1
+ 1904 1999
+ 1900 2007
+ 1932 2003
+ 1937 2009
= 2010 1967
= 2009 1
+ 1904 1998
+ 1901 2013
+ 1932 2002
+ 1938 2015
= 2016 1969
+ 1939 1
+ 1932 2018
+ 1932 1
+ 1939 2020
= 2019 2021
* 83 741
+ 2023 8
+ 2023 1
+ 5 2025
= 2024 2026
all 2027
spec 34 1904 372
spec 2028 1903 2029
spec 2022 1907 2030
refl 2014
law 2032
subst 2017 2013 1909 2031 2033
+ 1932 1969
+ 1938 2020
= 2035 2036
spec 2028 1901 2029
spec 2037 1998 2038
subst 2012 2014 1953 2034 2039
refl 2008
law 2041
subst 2011 2007 1953 2040 2042
+ 1932 1967
+ 1937 2020
= 2044 2045
spec 2028 1900 2029
spec 2046 1999 2047
subst 2006 2008 1954 2043 2048
+ 1905 1929
+ 1904 2050
+ 1933 1943
+ 1932 2052
= 2053 2020
= 2052 1
+ 1905 1928
+ 1900 2056
+ 1933 1942
+ 1937 2058
= 2059 1967
= 2058 1
+ 1905 1927
+ 1901 2062
+ 1933 1941
+ 1938 2064
= 2065 1969
+ 1933 2018
+ 1933 1
+ 1939 2068
= 2067 2069
* 83 759
+ 2071 8
+ 2071 1
+ 5 2073
= 2072 2074
all 2075
spec 34 1905 372
spec 2076 1903 2077
spec 2070 1906 2078
refl 2063
law 2080
subst 2066 2062 1998 2079 2081
+ 1933 1969
+ 1938 2068
= 2083 2084
spec 2076 1901 2077
spec 2085 1927 2086
subst 2061 2063 1999 2082 2087
refl 2057
law 2089
subst 2060 2056 1999 2088 2090
+ 1933 1967
+ 1937 2068
= 2092 2093
spec 2076 1900 2077
spec 2094 1928 2095
subst 2055 2057 2000 2091 2096
refl 2051
law 2098
subst 2054 2050 2000 2097 2099
+ 1934 1
+ 1932 2068
= 2101 2102
+ 2023 5
+ 2104 1
= 2105 2024
all 2106
spec 23 1904 372
spec 2107 1905 2108
spec 2103 1929 2109
subst 1997 2051 2001 2100 2110
subst 1997 2001 1954 2049 2111
refl 1993
law 2113
subst 1996 1992 1954 2112 2114
+ 1935 1
+ 1931 2101
= 2116 2117
+ 1974 5
+ 2119 1
= 2120 1975
all 2121
spec 23 1902 372
spec 2122 1924 2123
spec 2118 1929 2124
subst 1952 1993 1955 2115 2125
subst 1952 1955 1912 1991 2126
refl 1947
law 2128
subst 1951 1946 1912 2127 2129
+ 1936 1
+ 1906 2116
= 2131 2132
+ 1940 5
+ 2134 1
+ 1940 8
= 2135 2136
all 2137
spec 23 1899 372
spec 2138 1925 2139
spec 2133 1929 2140
subst 1945 1947 1913 2130 2141
+ 1926 255
+ 1936 1920
= 2144 2131
= 1920 1
+ 1900 1901
+ 1927 2147
+ 1937 1938
+ 1941 2149
= 2150 1
+ 1901 1906
+ 1900 2152
+ 1903 2153
+ 1938 1940
+ 1937 2155
+ 1939 2156
= 2157 1
+ 1903 2152
+ 1900 2159
+ 1939 2155
+ 1937 2161
= 2162 1967
+ 1939 1969
+ 1938 2018
= 2164 2165
* 83 730
+ 2167 8
+ 2167 1
+ 5 2169
= 2168 2170
all 2171
spec 34 1903 372
spec 2172 1901 2173
spec 2166 1906 2174
refl 2160
law 2176
subst 2163 2159 1928 2175 2177
+ 1939 1967
+ 1937 2018
= 2179 2180
spec 2172 1900 2173
spec 2181 2152 2182
subst 2158 2160 1929 2178 2183
+ 1906 2147
+ 1903 2185
+ 1940 2149
+ 1939 2187
= 2188 2018
= 2187 1
+ 1906 1901
+ 1900 2191
+ 1940 1938
+ 1937 2193
= 2194 1967
+ 1940 1
+ 1 1940
= 2196 2197
spec 15 1906 372
spec 2198 1901 2199
refl 2192
law 2201
subst 2195 2191 2152 2200 2202
+ 1940 1967
+ 1937 2196
= 2204 2205
* 83 942
+ 2207 8
+ 2207 1
+ 5 2209
= 2208 2210
all 2211
spec 34 1906 372
spec 2212 1900 2213
spec 2206 1901 2214
subst 2190 2192 2153 2203 2215
refl 2186
law 2217
subst 2189 2185 2153 2216 2218
+ 1941 1
+ 1939 2196
= 2220 2221
+ 2167 5
+ 2223 1
= 2224 2168
all 2225
spec 23 1903 372
spec 2226 1906 2227
spec 2222 2147 2228
subst 2151 2186 2154 2219 2229
subst 2151 2154 1929 2184 2230
+ 1927 254
+ 1941 1919
= 2233 2220
= 1919 1
* 236 1
* 237 1
+ 2236 2237
* 727 5
* 728 5
+ 2239 2240
= 2241 1
+ 1900 2237
+ 1937 2240
= 2244 1967
= 2240 1
* 77 542
* 79 1360
= 2248 1
* 533 79
* 1359 1
* 5 279
= 2251 2252
spec 74 1 372
spec 73 77 2254
spec 2253 79 2255
* 532 79
* 270 76
= 2258 795
spec 543 1 544
refl 2257
law 2261
subst 2259 532 533 2260 2262
= 1 2258
* 270 1
* 79 47
= 2265 2266
* 278 1
* 76 47
= 2268 2269
all 2270
spec 74 77 372
spec 2271 1 2272
spec 2267 79 2273
subst 2264 2257 2247 2274 2262
subst 2249 2257 2250 2263 2275
subst 2249 2250 1901 2256 2276
* 77 279
* 79 278
= 2279 279
refl 2278
law 2281
subst 2280 279 542 1448 2282
* 728 1
* 79 271
= 2284 2285
spec 2271 79 2272
spec 2286 1 2287
subst 2246 2278 2247 2283 2288
subst 2246 2247 1901 2277 2289
refl 2243
law 2291
subst 2245 2237 1901 2290 2292
+ 1 2240
= 2241 2294
= 2239 1
* 80 795
* 77 1379
= 2298 1
* 1681 76
* 5 77
* 2301 1
* 5 532
= 2302 2303
spec 73 80 2254
spec 2304 76 2305
* 80 1
* 2307 76
* 77 5
* 2309 701
= 2310 805
spec 534 1 535
refl 2308
law 2313
subst 2311 2307 1681 2312 2314
= 1 2310
* 2309 1
* 77 47
= 2317 2318
all 2267
spec 74 80 372
spec 2320 1 2321
spec 2319 76 2322
subst 2316 2308 2297 2323 2314
subst 2299 2308 2300 2315 2324
subst 2299 2300 1900 2306 2325
* 80 271
* 77 1355
= 2328 532
refl 2327
law 2330
subst 2329 271 795 1481 2331
* 727 1
* 77 804
= 2333 2334
spec 2320 76 2321
spec 2335 1 2336
subst 2296 2327 2297 2332 2337
subst 2296 2297 1900 2326 2338
refl 2238
law 2340
subst 2295 2236 1900 2339 2341
subst 2242 2243 2147 2293 2342
* 729 1
+ 2333 2284
= 2344 2345
* 774 1
* 741 1
+ 2348 47
= 2347 2349
all 2350
spec 68 236 372
spec 2351 237 2352
spec 2346 1 2353
subst 2235 2238 2147 2343 2354
refl 2232
law 2356
subst 2234 254 2147 2355 2357
+ 1 1919
= 1920 2359
= 1918 1
* 725 5
* 731 17
= 2363 1
* 241 5
* 240 5
+ 2365 2366
* 240 17
* 730 17
+ 2368 2369
= 2370 1
+ 1903 2366
+ 1939 2369
= 2373 2018
= 2369 1
* 77 1360
* 79 1382
= 2377 1
* 2301 76
* 17 79
* 2380 1
* 17 279
= 2381 2382
* 147 1
* 83 47
= 2384 2385
all 2386
spec 74 5 372
spec 2387 77 2388
spec 2383 76 2389
* 2309 76
* 79 17
* 2392 701
= 2393 805
spec 543 5 544
refl 2391
law 2396
subst 2394 2309 2301 2395 2397
= 1 2393
* 2392 1
* 79 58
= 2400 2401
spec 2271 5 2272
spec 2402 76 2403
subst 2399 2391 2376 2404 2397
subst 2378 2391 2379 2398 2405
subst 2378 2379 1906 2390 2406
* 77 278
* 79 1371
= 2409 279
refl 2408
law 2411
subst 2410 278 1360 1454 2412
* 730 1
* 79 804
= 2414 2415
spec 2271 76 2272
spec 2416 5 2417
subst 2375 2408 2376 2413 2418
subst 2375 2376 1906 2407 2419
refl 2372
law 2421
subst 2374 2366 1906 2420 2422
+ 1 2369
= 2370 2424
= 2368 1
* 80 1359
* 77 1380
= 2428 1
* 5 80
* 2430 79
* 453 1
* 17 532
= 2432 2433
spec 2387 80 2388
spec 2434 79 2435
* 80 5
* 2437 79
* 117 76
= 2439 795
spec 534 5 535
refl 2438
law 2442
subst 2440 2437 2430 2441 2443
= 1 2439
* 117 1
* 77 58
= 2446 2447
spec 2320 5 2321
spec 2448 79 2449
subst 2445 2438 2427 2450 2443
subst 2429 2438 2431 2444 2451
subst 2429 2431 1903 2436 2452
* 80 270
* 77 1354
= 2455 532
refl 2454
law 2457
subst 2456 270 1359 1529 2458
* 240 1
* 77 271
= 2460 2461
spec 2320 79 2321
spec 2462 5 2463
subst 2426 2454 2427 2459 2464
subst 2426 2427 1903 2453 2465
refl 2367
law 2467
subst 2425 2365 1903 2466 2468
subst 2371 2372 1927 2423 2469
* 731 1
+ 2460 2414
= 2471 2472
* 958 1
+ 2414 47
= 2474 2475
all 2476
spec 68 241 372
spec 2477 240 2478
spec 2473 5 2479
subst 2364 2367 1927 2470 2480
= 1918 860
refl 253
law 2483
subst 2482 242 725 791 2484
subst 2361 2362 1927 2481 2485
refl 255
law 2487
subst 2360 253 1927 2486 2488
subst 2146 2232 2148 2358 2489
subst 2146 2148 1929 2231 2490
refl 2143
law 2492
subst 2145 255 1929 2491 2493
+ 1 1920
= 1921 2495
= 1917 1
+ 0 1926
spec 3 1926 372
+ 0 251
+ 0 1916
= 2501 2
= 1916 1
+ 1899 1902
+ 1924 2504
+ 1906 1931
+ 1934 2506
= 2507 1
+ 1902 1905
+ 1899 2509
+ 1904 2510
+ 1931 1933
+ 1906 2512
+ 1932 2513
= 2514 1
+ 1904 2509
+ 1899 2516
+ 1932 2512
+ 1906 2518
= 2519 1950
+ 1932 1971
+ 1931 2020
= 2521 2522
spec 2028 1902 2029
spec 2523 1905 2524
refl 2517
law 2526
subst 2520 2516 1925 2525 2527
+ 1932 1950
+ 1906 2020
= 2529 2530
spec 2028 1899 2029
spec 2531 2509 2532
subst 2515 2517 1926 2528 2533
+ 1905 2504
+ 1904 2535
+ 1933 2506
+ 1932 2537
= 2538 2020
= 2537 1
+ 1905 1902
+ 1899 2541
+ 1933 1931
+ 1906 2543
= 2544 1950
+ 1 1933
= 2068 2546
spec 15 1905 372
spec 2547 1902 2548
refl 2542
law 2550
subst 2545 2541 2509 2549 2551
+ 1933 1950
+ 1906 2068
= 2553 2554
spec 2076 1899 2077
spec 2555 1902 2556
subst 2540 2542 2510 2552 2557
refl 2536
law 2559
subst 2539 2535 2510 2558 2560
spec 2103 2504 2109
subst 2508 2536 2511 2561 2562
subst 2508 2511 1926 2534 2563
+ 1924 250
+ 1934 1915
= 2566 2101
= 1915 1
* 725 1
* 731 5
= 2570 1
* 241 1
+ 2572 2460
* 730 5
+ 2366 2574
= 2575 1
+ 1899 2460
+ 1906 2574
= 2578 1950
= 2574 1
* 77 795
* 79 1379
= 2582 1
* 533 76
spec 2253 76 2255
* 532 76
* 270 701
= 2587 805
refl 2586
law 2589
subst 2588 532 533 2260 2590
= 1 2587
spec 2267 76 2273
subst 2592 2586 2581 2593 2590
subst 2583 2586 2584 2591 2594
subst 2583 2584 1902 2585 2595
* 79 1355
= 2597 279
refl 2461
law 2599
subst 2598 271 795 1481 2600
spec 2416 1 2417
subst 2580 2461 2581 2601 2602
subst 2580 2581 1902 2596 2603
refl 2577
law 2605
subst 2579 2460 1902 2604 2606
+ 1 2574
= 2575 2608
= 2366 1
* 80 542
= 2376 1
* 1681 79
spec 2304 79 2305
* 2307 79
= 2391 795
refl 2615
law 2617
subst 2616 2307 1681 2312 2618
= 1 2391
spec 2319 79 2322
subst 2620 2615 2611 2621 2618
subst 2612 2615 2613 2619 2622
subst 2612 2613 1899 2614 2623
* 80 279
= 2408 532
refl 2625
law 2627
subst 2626 279 542 1448 2628
spec 2462 1 2463
subst 2610 2625 2611 2629 2630
subst 2610 2611 1899 2624 2631
refl 2573
law 2633
subst 2609 2572 1899 2632 2634
subst 2576 2577 2504 2607 2635
spec 2473 1 2479
subst 2571 2573 2504 2636 2637
= 1915 52
= 1885 1
+ 240 227
+ 730 1884
= 2642 787
= 1884 532
refl 227
law 2645
subst 2644 226 79 1562 2646
refl 2641
law 2648
subst 2643 227 241 2647 2649
+ 1 1884
= 1885 2651
= 1883 279
refl 223
law 2654
subst 2653 222 76 1518 2655
refl 228
law 2657
subst 2652 223 240 2656 2658
subst 2640 2641 242 2650 2659
subst 2640 242 725 791 2660
refl 250
law 2662
subst 2639 228 725 2661 2663
subst 2568 2569 2504 2638 2664
refl 2565
law 2666
subst 2567 250 2504 2665 2667
+ 1 1915
= 1916 2669
= 1914 1
= 1893 1
* 236 5
* 237 5
+ 2673 2674
* 727 17
* 728 17
+ 2676 2677
= 2678 1
+ 1904 2674
+ 1932 2677
= 2681 2020
= 2677 1
* 77 1359
* 79 1380
= 2685 1
* 2301 79
spec 2383 79 2389
* 2309 79
* 2392 76
= 2690 795
refl 2689
law 2692
subst 2691 2309 2301 2395 2693
= 1 2690
spec 2402 79 2403
subst 2695 2689 2684 2696 2693
subst 2686 2689 2687 2694 2697
subst 2686 2687 1905 2688 2698
* 77 270
* 79 1354
= 2701 279
refl 2700
law 2703
subst 2702 270 1359 1529 2704
spec 2286 5 2287
subst 2683 2700 2684 2705 2706
subst 2683 2684 1905 2699 2707
refl 2680
law 2709
subst 2682 2674 1905 2708 2710
+ 1 2677
= 2678 2712
= 2676 1
* 80 1360
* 77 1382
= 2716 1
* 2430 76
spec 2434 76 2435
* 2437 76
* 117 701
= 2721 805
refl 2720
law 2723
subst 2722 2437 2430 2441 2724
= 1 2721
spec 2448 76 2449
subst 2726 2720 2715 2727 2724
subst 2717 2720 2718 2725 2728
subst 2717 2718 1904 2719 2729
* 80 278
* 77 1371
= 2732 532
refl 2731
law 2734
subst 2733 278 1360 1454 2735
spec 2335 5 2336
subst 2714 2731 2715 2736 2737
subst 2714 2715 1904 2730 2738
refl 2675
law 2740
subst 2713 2673 1904 2739 2741
subst 2679 2680 1924 2711 2742
spec 2346 5 2353
subst 2672 2675 1924 2743 2744
= 1914 860
= 1889 1
+ 236 231
+ 727 1888
= 2749 737
= 1888 279
refl 231
law 2752
subst 2751 226 79 1562 2753
refl 2748
law 2755
subst 2750 231 237 2754 2756
+ 1 1888
= 1889 2758
= 1887 532
refl 230
law 2761
subst 2760 222 76 1518 2762
refl 232
law 2764
subst 2759 230 236 2763 2765
subst 2747 2748 238 2757 2766
refl 249
law 2768
subst 2746 232 238 2767 2769
subst 2671 239 1924 2745 2770
refl 251
law 2772
subst 2670 249 1924 2771 2773
subst 2503 2565 2505 2668 2774
subst 2503 2505 1926 2564 2775
refl 2500
law 2777
subst 2502 251 1926 2776 2778
+ 1 1916
= 1917 2780
refl 252
law 2782
subst 2781 248 0 1719 2783
subst 2497 2500 2498 2779 2784
subst 2497 2498 1926 2499 2785
refl 256
law 2787
subst 2496 252 1926 2786 2788
subst 1923 2143 1930 2494 2789
subst 1923 1930 1913 2142 2790
subst 1922 256 1913 2791 2788
+ 1929 1926
+ 1943 1936
= 2794 1
+ 1899 1911
+ 1900 2796
+ 1937 1950
+ 1906 1967
= 2798 2799
* 17 741
+ 2801 8
+ 2801 1
+ 5 2803
= 2802 2804
all 2805
spec 34 1900 372
spec 2806 1899 2807
spec 2800 1911 2808
+ 1928 1926
+ 1900 2810
+ 1942 1936
+ 1937 2812
= 2813 1967
= 2812 1
+ 1899 1910
+ 1901 2816
+ 1938 1950
+ 1906 1969
= 2818 2819
* 17 759
+ 2821 8
+ 2821 1
+ 5 2823
= 2822 2824
all 2825
spec 34 1901 372
spec 2826 1899 2827
spec 2820 1910 2828
+ 1927 1926
+ 1901 2830
+ 1941 1936
+ 1938 2832
= 2833 1969
= 2832 1
+ 1902 1908
+ 1899 2836
+ 1903 2837
+ 1931 1957
+ 1906 2839
+ 1939 2840
= 2841 1
+ 1903 2836
+ 1899 2843
+ 1939 2839
+ 1906 2845
= 2846 1950
+ 1939 1971
+ 1931 2018
= 2848 2849
spec 2172 1902 2173
spec 2850 1908 2851
refl 2844
law 2853
subst 2847 2843 1910 2852 2854
+ 1939 1950
+ 1906 2018
= 2856 2857
spec 2172 1899 2173
spec 2858 2836 2859
subst 2842 2844 2816 2855 2860
+ 1906 1926
+ 1903 2862
+ 1940 1936
+ 1939 2864
= 2865 2018
= 2864 1
+ 1906 1925
+ 1899 2868
+ 1940 1935
+ 1906 2870
= 2871 1950
= 2870 1
+ 1906 1924
+ 1902 2874
+ 1940 1934
+ 1931 2876
= 2877 1971
= 2876 1
+ 1906 1905
+ 1904 2880
+ 1940 1933
+ 1932 2882
= 2883 2020
spec 2198 1905 2199
refl 2881
law 2886
subst 2884 2880 1907 2885 2887
+ 1940 2020
+ 1932 2196
= 2889 2890
spec 2212 1904 2213
spec 2891 1905 2892
subst 2879 2881 1908 2888 2893
refl 2875
law 2895
subst 2878 2874 1908 2894 2896
+ 1940 1971
+ 1931 2196
= 2898 2899
spec 2212 1902 2213
spec 2900 1924 2901
subst 2873 2875 2836 2897 2902
refl 2869
law 2904
subst 2872 2868 2836 2903 2905
+ 1940 1950
+ 1906 2196
= 2907 2908
spec 2212 1899 2213
spec 2909 1925 2910
subst 2867 2869 2837 2906 2911
refl 2863
law 2913
subst 2866 2862 2837 2912 2914
spec 2222 1926 2228
subst 2835 2863 2838 2915 2916
subst 2835 2838 2816 2861 2917
refl 2831
law 2919
subst 2834 2830 2816 2918 2920
+ 1942 1
+ 1938 2220
= 2922 2923
+ 2821 5
+ 2925 1
= 2926 2822
all 2927
spec 23 1901 372
spec 2928 1927 2929
spec 2924 1926 2930
subst 2815 2831 2817 2921 2931
subst 2815 2817 2796 2829 2932
refl 2811
law 2934
subst 2814 2810 2796 2933 2935
+ 1943 1
+ 1937 2922
= 2937 2938
+ 2801 5
+ 2940 1
= 2941 2802
all 2942
spec 23 1900 372
spec 2943 1928 2944
spec 2939 1926 2945
subst 2795 2811 2797 2936 2946
subst 2795 2797 1913 2809 2947
+ 1929 244
+ 1943 1896
= 2950 2937
= 1896 1
+ 1924 243
+ 1934 1895
= 2954 2101
= 1895 1
= 1895 52
refl 243
law 2958
subst 2957 242 725 791 2959
subst 2956 2569 2504 2638 2960
refl 2953
law 2962
subst 2955 243 2504 2961 2963
+ 1 1895
= 1896 2965
refl 244
law 2967
subst 2966 239 1924 2745 2968
subst 2952 2953 2505 2964 2969
subst 2952 2505 1926 2564 2970
refl 2949
law 2972
subst 2951 244 1926 2971 2973
+ 1 1896
= 1897 2975
= 1892 1
+ 0 1929
spec 3 1929 372
+ 0 234
+ 0 1891
= 2981 2
= 1891 1
+ 1927 233
+ 1941 1890
= 2985 2220
= 1890 1
= 1890 52
refl 233
law 2989
subst 2988 232 238 2767 2990
subst 2987 254 2147 2355 2991
refl 2984
law 2993
subst 2986 233 2147 2992 2994
+ 1 1890
= 1891 2996
= 1886 1
= 1886 860
refl 229
law 3000
subst 2999 228 725 2661 3001
subst 2998 2362 1927 2481 3002
refl 234
law 3004
subst 2997 229 1927 3003 3005
subst 2983 2984 2148 2995 3006
subst 2983 2148 1929 2231 3007
refl 2980
law 3009
subst 2982 234 1929 3008 3010
+ 1 1891
= 1892 3012
refl 235
law 3014
subst 3013 219 0 1861 3015
subst 2977 2980 2978 3011 3016
subst 2977 2978 1929 2979 3017
refl 245
law 3019
subst 2976 235 1929 3018 3020
subst 1898 2949 2793 2974 3021
subst 1898 2793 1913 2948 3022
subst 1898 1913 256 2792 3023
gen 3024
gen 3025
gen 3026
gen 3027
gen 3028
gen 3029
gen 3030
gen 3031
mp 265 1882 3032
intro 3033
= 197 1
= 1 200
= 200 1
= 200 1187
= 199 1
+ 0 198
= 3040 2
= 198 1
+ 0 194
= 3043 2
mul0 39
law 3045
refl 3043
law 3047
subst 3044 194 0 3046 3048
+ 1 194
= 198 3050
refl 198
law 3052
subst 3051 172 0 1080 3053
subst 3042 3043 315 3049 3054
subst 3042 315 0 565 3055
refl 3040
law 3057
subst 3041 198 0 3056 3058
+ 1 198
= 199 3060
= 193 1
= 193 1084
spec 37 39 372
refl 193
law 3065
subst 3063 192 0 3064 3066
subst 3062 1077 315 1083 3067
subst 3062 315 0 565 3068
refl 199
law 3070
subst 3061 193 0 3069 3071
subst 3039 3040 315 3059 3072
subst 3039 315 0 565 3073
refl 200
law 3075
subst 3038 199 0 3074 3076
subst 3037 315 0 565 3077
subst 3036 200 0 3078 3076
= 197 1187
= 196 1
+ 0 195
= 3082 2
= 195 1
= 195 1084
refl 195
law 3086
subst 3085 194 0 3046 3087
subst 3084 1077 315 1083 3088
subst 3084 315 0 565 3089
refl 3082
law 3091
subst 3083 195 0 3090 3092
+ 1 195
= 196 3094
refl 196
law 3096
subst 3095 193 0 3069 3097
subst 3081 3082 315 3093 3098
subst 3081 315 0 565 3099
refl 197
law 3101
subst 3080 196 0 3100 3102
subst 3035 315 0 565 3103
subst 3035 0 200 3079 3104
mp 201 3034 3105
intro 3106
* 1153 39
+ 3108 1152
+ 173 3109
+ 3110 5
= 3111 1
* 1151 39
+ 3113 1154
+ 173 3114
+ 3115 17
= 1 3116
= 3116 426
= 3115 1
+ 0 186
+ 0 3114
= 3121 2
= 3114 1
+ 1 185
+ 5 1154
= 3125 8
refl 3124
law 3127
subst 3126 185 0 1234 3128
= 3114 1296
= 3113 1
= 3113 40
refl 184
law 3133
subst 3132 179 1 1205 3134
subst 3131 40 1 1200 3135
refl 186
law 3137
subst 3130 184 1 3136 3138
subst 3123 3124 1187 3129 3139
subst 3123 1187 1 1189 3140
refl 3120
law 3142
subst 3122 186 1 3141 3143
+ 1 3114
= 3115 3145
refl 187
law 3147
subst 3146 173 0 1090 3148
subst 3119 3120 2 3144 3149
subst 3119 2 1 1106 3150
refl 188
law 3152
subst 3118 187 1 3151 3153
subst 3117 188 13 3154 3153
= 3111 13
= 3110 1
+ 0 181
+ 0 3109
= 3159 2
= 3109 1
+ 5 180
+ 17 1152
= 3163 25
refl 3162
law 3165
subst 3164 180 0 1209 3166
= 3109 1213
= 3108 1
= 3108 40
refl 177
law 3171
subst 3170 176 5 1230 3172
subst 3169 174 5 1225 3173
refl 181
law 3175
subst 3168 177 5 3174 3176
subst 3161 3162 1055 3167 3177
subst 3161 1055 5 1057 3178
refl 3158
law 3180
subst 3160 181 5 3179 3181
+ 1 3109
= 3110 3183
refl 182
law 3185
subst 3184 173 0 1090 3186
subst 3157 3158 1047 3182 3187
subst 3157 1047 5 1048 3188
refl 183
law 3190
subst 3156 182 5 3189 3191
subst 3112 8 13 429 3192
subst 3112 13 188 3155 3193
gen 3194
gen 3195
mp 191 3107 3196
intro 3197
+ 1150 1040
+ 3199 5
= 3200 1
+ 1150 1034
+ 3202 17
= 1 3203
= 3203 426
= 3202 1
= 3202 1130
refl 165
law 3208
subst 3207 159 0 1260 3209
subst 3206 1109 2 1129 3210
subst 3206 2 1 1106 3211
refl 166
law 3213
subst 3205 165 1 3212 3214
subst 3204 166 13 3215 3214
= 3200 13
= 3199 1
= 3199 1074
refl 162
law 3220
subst 3219 159 0 1260 3221
subst 3218 1051 1047 1073 3222
subst 3218 1047 5 1048 3223
refl 163
law 3225
subst 3217 162 5 3224 3226
subst 3201 8 13 429 3227
subst 3201 13 166 3216 3228
gen 3229
gen 3230
gen 3231
gen 3232
mp 171 3198 3233
intro 3234
+ 203 129
+ 209 84
* 3237 17
+ 132 206
* 3239 5
+ 3238 3240
+ 3236 3241
* 83 17
+ 3243 2437
+ 3242 3244
= 3245 1
* 5 17
* 5 83
+ 3247 3248
+ 1582 3249
+ 860 3250
* 3239 17
* 3237 5
+ 3252 3253
+ 3236 3254
+ 111 147
+ 3255 3256
= 1 3257
= 3257 1
+ 1582 3247
+ 860 3248
+ 3260 3261
* 17 83
+ 2430 3263
+ 3248 452
+ 3264 3265
= 3266 1
+ 860 3249
+ 1582 3268
+ 3248 1
+ 2430 3270
+ 2430 1
+ 3248 3272
= 3271 3273
+ 453 8
+ 453 1
+ 5 3276
= 3275 3277
all 3278
spec 34 1582 372
spec 3279 860 3280
spec 3274 3249 3281
+ 3247 3261
+ 1582 3283
+ 3263 3265
+ 2430 3285
= 3286 3272
+ 3263 3270
+ 3263 1
+ 3248 3289
= 3288 3290
+ 454 8
+ 454 1
+ 5 3293
= 3292 3294
all 3295
spec 34 3247 372
spec 3296 860 3297
spec 3291 3248 3298
refl 3284
law 3300
subst 3287 3283 3268 3299 3301
+ 3264 1
+ 2430 3289
= 3303 3304
+ 453 5
+ 3306 1
= 3307 3275
all 3308
spec 23 1582 372
spec 3309 3247 3310
spec 3305 3261 3311
subst 3267 3284 3269 3302 3312
subst 3267 3269 3251 3282 3313
+ 3260 148
+ 3264 3256
= 3316 3303
= 3256 1
+ 3248 860
+ 452 1
+ 1 452
= 3320 3321
spec 15 3248 372
spec 3322 860 3323
+ 3248 58
+ 452 147
= 3326 3320
= 140 1582
spec 54 17 372
spec 3328 1 3329
refl 3325
law 3331
subst 3327 58 860 3330 3332
+ 1 147
= 3256 3334
= 2307 1681
spec 54 83 372
spec 3336 5 3337
refl 148
law 3339
subst 3335 147 3248 3338 3340
subst 3318 3325 3319 3333 3341
subst 3318 3319 3261 3324 3342
refl 3315
law 3344
subst 3317 148 3261 3343 3345
+ 1 3256
= 3257 3347
= 3255 1
+ 0 3260
spec 3 3260 372
+ 0 145
+ 0 3254
= 3353 2
= 3254 1
+ 3247 1582
+ 1 3263
= 3289 3357
spec 15 3247 372
spec 3358 1582 3359
+ 3247 144
+ 3263 3253
= 3362 3289
= 3253 1
spec 3336 1 3337
= 3253 52
= 3237 1
+ 83 0
add0 83
law 3369
+ 83 85
+ 80 84
+ 80 1
= 3372 3373
refl 3371
law 3375
subst 3374 85 0 837 3376
= 3237 841
spec 41 83 372
refl 133
law 3380
subst 3378 132 83 3379 3381
subst 3367 3371 3368 3377 3382
subst 3367 3368 83 3370 3383
refl 144
law 3385
subst 3366 133 83 3384 3386
subst 3364 140 1582 3365 3387
refl 3361
law 3389
subst 3363 144 1582 3388 3390
+ 1 3253
= 3254 3392
= 3252 1
spec 3328 5 3329
= 3252 860
= 3239 1
+ 17 0
add0 17
law 3399
+ 17 84
+ 83 206
+ 83 1
= 3402 3403
refl 3401
law 3405
subst 3404 84 0 844 3406
= 3239 868
spec 41 17 372
refl 136
law 3410
subst 3408 135 17 3409 3411
subst 3397 3401 3398 3407 3412
subst 3397 3398 17 3400 3413
refl 143
law 3415
subst 3396 136 17 3414 3416
subst 3394 57 3247 3395 3417
refl 145
law 3419
subst 3393 143 3247 3418 3420
subst 3355 3361 3356 3391 3421
subst 3355 3356 3260 3360 3422
refl 3352
law 3424
subst 3354 145 3260 3423 3425
+ 1 3254
= 3255 3427
= 3236 1
+ 0 130
+ 0 129
= 3431 2
spec 37 80 372
refl 3430
law 3434
subst 3432 130 0 3433 3435
+ 1 129
= 3236 3437
spec 37 77 372
refl 131
law 3440
subst 3438 129 0 3439 3441
subst 3429 3430 315 3436 3442
subst 3429 315 0 565 3443
refl 146
law 3445
subst 3428 131 0 3444 3446
subst 3349 3352 3350 3426 3447
subst 3349 3350 3260 3351 3448
refl 149
law 3450
subst 3348 146 3260 3449 3451
subst 3259 3315 3262 3346 3452
subst 3259 3262 3251 3314 3453
subst 3258 149 3251 3454 3451
+ 3261 3260
+ 3265 3264
= 3457 1
+ 3248 3260
+ 860 3459
+ 452 3264
+ 3248 3461
= 3462 3270
= 3461 1
+ 3248 3247
+ 1582 3465
+ 452 3263
+ 2430 3467
= 3468 3272
spec 3322 3247 3323
refl 3466
law 3471
subst 3469 3465 3249 3470 3472
+ 452 3272
+ 2430 3320
= 3474 3475
+ 455 8
+ 5 474
= 3477 3478
all 3479
spec 34 3248 372
spec 3480 1582 3481
spec 3476 3247 3482
subst 3464 3466 3250 3473 3483
refl 3460
law 3485
subst 3463 3459 3250 3484 3486
+ 3265 1
+ 3248 3320
= 3488 3489
+ 452 5
+ 3491 1
+ 452 8
= 3492 3493
all 3494
spec 23 860 372
spec 3495 3248 3496
spec 3490 3260 3497
subst 3458 3460 3251 3487 3498
+ 3261 141
+ 3265 3244
= 3501 3488
= 3244 1
+ 3247 140
+ 3263 2437
= 3505 3289
refl 3504
law 3507
subst 3506 140 1582 3365 3508
+ 1 2437
= 3244 3510
refl 141
law 3512
subst 3511 57 3247 3395 3513
subst 3503 3504 3356 3509 3514
subst 3503 3356 3260 3360 3515
refl 3500
law 3517
subst 3502 141 3260 3516 3518
+ 1 3244
= 3245 3520
= 3242 1
+ 0 3261
spec 3 3261 372
+ 0 138
+ 0 3241
= 3526 2
= 3241 1
+ 3248 137
+ 452 3240
= 3530 3320
= 3240 1
= 3240 52
refl 137
law 3534
subst 3533 136 17 3414 3535
subst 3532 58 860 3330 3536
refl 3529
law 3538
subst 3531 137 860 3537 3539
+ 1 3240
= 3241 3541
= 3238 1
= 3238 860
refl 134
law 3545
subst 3544 133 83 3384 3546
subst 3543 147 3248 3338 3547
refl 138
law 3549
subst 3542 134 3248 3548 3550
subst 3528 3529 3319 3540 3551
subst 3528 3319 3261 3324 3552
refl 3525
law 3554
subst 3527 138 3261 3553 3555
+ 1 3241
= 3242 3557
refl 139
law 3559
subst 3558 131 0 3444 3560
subst 3522 3525 3523 3556 3561
subst 3522 3523 3261 3524 3562
refl 142
law 3564
subst 3521 139 3261 3563 3565
subst 3246 3500 3456 3519 3566
subst 3246 3456 3251 3499 3567
subst 3246 3251 149 3455 3568
gen 3569
gen 3570
gen 3571
gen 3572
gen 3573
gen 3574
mp 156 3235 3575
intro 3576
mp 128 3577 698
intro 3578
mp 109 3579 1031
intro 3580
mp 128 3581 698
intro 3582
mp 109 3583 1031
intro 3584
s 1
* 57 3586
* 5 3586
* 17 3588
= 3587 3589
imp 72 3590
all 3591
* 47 0
* 5 175
= 3593 3594
ind 72
* 57 0
= 3597 1
= 0 1
= 85 58
= 1 178
refl 175
law 3602
subst 3601 175 0 1184 3603
refl 178
law 3605
subst 3600 0 175 3604 3606
= 1 85
subst 3608 178 0 1194 3606
subst 3599 178 3594 3607 3609
mul0 47
law 3611
subst 3598 0 3594 3610 3612
mp 3595 3596 3613
* 3243 6
= 3615 1
+ 70 57
* 3243 5
+ 3618 3243
= 3619 1
+ 71 57
* 83 57
+ 3622 3243
= 3623 1
+ 47 5
* 17 3625
+ 57 17
* 83 3627
= 3628 140
* 17 6
= 1 3630
mulS 5 1
law 3632
refl 3588
law 3634
subst 3631 3588 3625 3633 3635
refl 3626
law 3637
subst 3629 3625 3588 3636 3638
= 1 3628
+ 57 1
* 83 3641
+ 3622 140
= 3642 3643
* 80 8
+ 2437 2307
= 3645 3646
all 3647
spec 62 17 372
spec 3648 47 3649
spec 3644 5 3650
subst 3640 3626 3621 3651 3638
subst 3624 3626 3589 3639 3652
+ 1 3243
= 3619 3654
refl 3617
law 3656
subst 3655 70 71 372 3657
subst 3620 3621 3589 3653 3658
mulS 57 1
law 3660
subst 3616 3617 3589 3659 3661
intro 3662
gen 3663
mp 3592 3614 3664
gen 3665
gen 3666
mp 75 3585 3667
intro 3668
+ 83 17
* 3670 5
= 3671 1
* 1 18
* 5 3670
= 3674 1
+ 860 52
= 3465 1
+ 58 52
+ 147 3247
+ 147 1
= 3679 3680
spec 54 1 372
spec 53 5 3682
refl 3678
law 3684
subst 3681 52 47 3683 3685
+ 1 3247
= 3465 3687
spec 53 17 3682
refl 3676
law 3690
subst 3688 860 58 3689 3691
subst 3677 3678 65 3686 3692
* 5 3403
+ 3248 47
= 3694 3695
spec 62 1 372
spec 61 17 3697
spec 3696 5 3698
subst 3675 3676 65 3693 3699
* 3670 1
* 1 3670
= 3701 3702
spec 54 18 372
spec 3703 1 3704
subst 3672 3673 65 3700 3705
gen 3706
gen 3707
gen 3708
mp 69 3669 3709
intro 3710
+ 5 3586
* 17 3712
* 17 3586
+ 57 3714
= 3713 3715
imp 60 3716
all 3717
* 5 1187
+ 47 178
= 3719 3720
ind 60
* 17 1055
= 3723 1
= 57 1
+ 47 0
+ 57 0
= 3727 3641
refl 3726
law 3729
subst 3728 0 178 3609 3730
= 1 3727
add0 47
law 3733
subst 3732 3726 47 3734 3730
subst 3725 3726 3720 3731 3735
= 3723 58
refl 3719
law 3738
subst 3737 1187 1 1189 3739
subst 3724 47 3720 3736 3740
mp 3721 3722 3741
+ 17 6
* 83 3743
= 3744 1
* 17 9
s 18
* 83 3747
= 3748 1
+ 56 17
* 83 18
+ 3751 83
= 3752 1
+ 59 17
+ 3243 147
+ 3755 83
= 3756 1
+ 58 17
+ 57 3758
+ 147 83
+ 3243 3760
+ 3243 1
= 3761 3762
* 83 6
= 1 3764
mulS 17 1
law 3766
refl 3714
law 3768
subst 3765 3714 3758 3767 3769
refl 3759
law 3771
subst 3763 3758 3714 3770 3772
+ 3755 1
+ 3243 3680
= 3774 3775
+ 116 5
+ 3777 1
+ 116 8
= 3778 3779
all 3780
spec 23 57 372
spec 3781 58 3782
spec 3776 17 3783
subst 3757 3759 3715 3773 3784
+ 1 83
= 3752 3786
refl 3750
law 3788
subst 3787 56 59 372 3789
subst 3753 3754 3715 3785 3790
mulS 17 8
law 3792
subst 3749 3750 3715 3791 3793
= 3744 140
addS 5 1
law 3796
refl 3713
law 3798
subst 3795 3712 9 3797 3799
subst 3745 3746 3715 3794 3800
intro 3801
gen 3802
mp 3718 3742 3803
gen 3804
gen 3805
mp 63 3711 3806
intro 3807
* 3586 5
= 3588 3809
imp 53 3810
all 3811
= 175 36
ind 53
= 178 1
= 1 113
refl 36
law 3817
subst 3816 36 0 569 3818
subst 3815 0 36 3819 1184
mp 3813 3814 3820
= 3630 1
= 3627 1
+ 52 5
* 6 17
= 1 3825
spec 50 1 372
spec 49 5 3827
refl 3809
law 3829
subst 3826 3809 3824 3828 3830
= 3627 426
refl 3625
law 3833
subst 3832 47 52 372 3834
subst 3823 3824 3809 3831 3835
subst 3822 3625 3809 3836 3633
intro 3837
gen 3838
mp 3812 3821 3839
gen 3840
mp 55 3808 3841
intro 3842
* 6 3586
+ 3588 3586
= 3844 3845
imp 49 3846
all 3847
* 3586 0
+ 175 0
= 3849 3850
ind 49
* 6 0
= 3853 1
+ 178 0
= 1 3855
add0 175
law 3857
refl 3850
law 3859
subst 3856 3850 175 3858 3860
subst 3599 175 3850 3861 3604
mul0 3586
law 3863
subst 3854 0 3850 3862 3864
mp 3851 3852 3865
s 17
* 3867 6
= 3868 1
+ 46 6
* 3867 5
+ 3871 3867
= 3872 1
+ 48 6
+ 57 5
+ 3875 3867
= 3876 1
+ 48 5
s 3878
+ 3875 17
s 3880
= 3881 1
+ 3625 1
s 3883
+ 3627 5
s 3885
= 3886 1
+ 3625 3586
+ 3627 6
+ 1 6
= 3889 3890
refl 3888
law 3892
subst 3891 3625 3588 3636 3893
= 1 3889
addS 3625 1
law 3896
subst 3895 3888 3884 3897 3893
subst 3887 3888 3845 3894 3898
= 3881 3586
+ 3875 1
+ 3641 5
= 3901 3902
+ 3243 5
+ 3904 1
+ 3762 5
= 3905 3906
all 3907
spec 29 47 372
spec 3908 1 3909
spec 3903 5 3910
refl 3879
law 3912
subst 3900 3878 3883 3911 3913
subst 3882 3884 3845 3899 3914
addS 48 5
law 3916
subst 3877 3879 3845 3915 3917
+ 1 3867
= 3872 3919
refl 3870
law 3921
subst 3920 46 48 372 3922
subst 3873 3874 3845 3918 3923
mulS 6 1
law 3925
subst 3869 3870 3845 3924 3926
intro 3927
gen 3928
mp 3848 3866 3929
gen 3930
mp 51 3843 3931
intro 3932
* 39 3586
= 3934 3586
imp 44 3935
all 3936
= 194 0
ind 44
mp 3938 3939 3046
* 39 6
= 3941 1
+ 43 39
+ 160 39
= 3944 1
+ 43 0
s 3946
+ 160 0
s 3948
= 3949 1
s 43
s 160
= 3952 3586
refl 3951
law 3954
subst 3953 43 1 372 3955
= 3949 3586
add0 43
law 3958
refl 3947
law 3960
subst 3957 3946 43 3959 3961
subst 3950 3951 3586 3956 3962
addS 43 0
law 3964
subst 3945 3947 3586 3963 3965
mulS 39 1
law 3967
subst 3942 3943 3586 3966 3968
intro 3969
gen 3970
mp 3937 3940 3971
mp 45 3933 3972
intro 3973
= 174 1
+ 175 1
+ 178 5
= 3977 1
= 3977 13
refl 3976
law 3980
subst 3979 175 0 1184 3981
subst 3978 2 1 1106 3982
mulS 1 0
law 3984
subst 3975 3976 1 3983 3985
gen 3986
mp 42 3974 3987
intro 3988
* 0 3586
= 3990 0
imp 37 3991
all 3992
= 172 0
ind 37
mp 3994 3995 1080
* 0 6
= 3997 1
+ 36 0
+ 113 0
= 4000 1
add0 36
law 4002
subst 4001 36 0 372 4003
mulS 0 1
law 4005
subst 3998 3999 0 4004 4006
intro 4007
gen 4008
mp 3993 3996 4009
mp 38 3989 4010
intro 4011
+ 83 18
= 4013 1
+ 3670 5
= 4015 1
+ 5 17
+ 4017 1
+ 17 83
+ 4019 1
+ 17 3403
= 4020 4021
+ 83 5
+ 4023 1
+ 83 8
= 4024 4025
all 4026
spec 23 5 372
spec 4027 17 4028
spec 4022 1 4029
= 4015 13
= 3403 3786
spec 15 17 372
spec 4032 5 4033
refl 19
law 4035
subst 4031 18 4017 4034 4036
subst 4016 4018 31 4030 4037
= 1 4015
+ 3670 1
+ 83 25
= 4040 4041
+ 80 5
+ 4043 1
+ 80 8
= 4044 4045
all 4046
spec 23 17 372
spec 4047 5 4048
spec 4042 1 4049
subst 4039 19 20 4050 4036
subst 4014 19 31 4038 4051
gen 4052
gen 4053
gen 4054
mp 35 4012 4055
intro 4056
+ 17 13
+ 4023 17
= 1 4059
spec 4047 1 4048
spec 4026 5 4061
refl 26
law 4063
subst 4060 26 4058 4062 4064
= 4013 3403
refl 20
law 4067
subst 4066 8 13 429 4068
subst 4014 4058 26 4065 4069
subst 4016 20 26 4070 4050
gen 4071
gen 4072
gen 4073
mp 30 4057 4074
intro 4075
+ 18 3586
+ 17 3712
= 4077 4078
imp 21 4079
all 4080
+ 8 0
+ 5 1187
= 4082 4083
ind 21
+ 18 0
= 4086 1
= 18 25
= 1 1055
refl 1187
law 4090
subst 4089 1187 1 1189 4091
refl 8
law 4093
subst 4088 1 1187 4092 4094
add0 8
law 4096
subst 4087 8 4083 4095 4097
mp 4084 4085 4098
+ 3670 6
= 4100 1
s 19
s 4015
= 4103 1
s 20
s 4013
= 4106 1
+ 17 9
+ 83 3747
= 4109 3403
= 1 3743
refl 3712
law 4112
subst 4111 3712 9 3797 4113
refl 4108
law 4115
subst 4110 9 3712 4114 4116
= 1 4109
addS 17 8
law 4119
subst 4118 4108 4105 4120 4116
subst 4107 4108 4078 4117 4121
= 4103 3586
refl 4102
law 4124
subst 4123 19 20 372 4125
subst 4104 4105 4078 4122 4126
addS 18 1
law 4128
subst 4101 4102 4078 4127 4129
intro 4130
gen 4131
mp 4081 4099 4132
gen 4133
gen 4134
mp 24 4076 4135
intro 4136
+ 3586 5
= 3712 4138
imp 14 4139
all 4140
= 1187 2
ind 14
= 1055 1
= 1 1047
refl 2
law 4146
subst 4145 2 1 1106 4147
subst 4144 1 2 4148 1189
mp 4142 4143 4149
= 3743 1
= 3747 1
s 13
+ 6 17
= 1 4154
spec 11 1 372
spec 10 5 4156
refl 4138
law 4158
subst 4155 4138 4153 4157 4159
= 3747 3586
refl 9
law 4162
subst 4161 8 13 372 4163
subst 4152 4153 4138 4160 4164
subst 4151 9 4138 4165 3797
intro 4166
gen 4167
mp 4141 4150 4168
gen 4169
mp 16 4137 4170
intro 4171
+ 6 3586
s 3712
= 4173 4174
imp 10 4175
all 4176
+ 3586 0
s 1187
= 4178 4179
ind 10
+ 6 0
= 4182 1
= 6 3586
refl 3586
law 4185
subst 4184 1 1187 4092 4186
add0 3586
law 4188
subst 4183 3586 4179 4187 4189
mp 4180 4181 4190
+ 3867 6
= 4192 1
s 7
+ 3867 5
s 4195
= 4196 1
s 9
s 3747
= 4199 3586
refl 4198
law 4201
subst 4200 9 3712 4114 4202
= 4196 3586
refl 4194
law 4205
subst 4204 7 9 372 4206
subst 4197 4198 4174 4203 4207
addS 6 1
law 4209
subst 4193 4194 4174 4208 4210
intro 4211
gen 4212
mp 4177 4191 4213
gen 4214
mp 12 4172 4215
intro 4216
+ 0 3586
= 4218 3586
imp 3 4219
all 4220
= 315 0
ind 3
mp 4222 4223 565
+ 0 6
= 4225 1
s 2
s 1047
= 4228 3586
refl 4227
law 4230
subst 4229 2 1 372 4231
addS 0 1
law 4233
subst 4226 4227 3586 4232 4234
intro 4235
gen 4236
mp 4221 4224 4237
mp 4 4217 4238"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((n0 * n2) + (n1 * n3)) + ((((n4 * 0) + (n5 * 0)) * n6) + (((n5 * 0) + (n4 * 0)) * n7))) + ((n1 * n2) + (n0 * n3))) = ((((n1 * n2) + (n0 * n3)) + ((((n5 * 0) + (n4 * 0)) * n6) + (((n4 * 0) + (n5 * 0)) * n7))) + ((n0 * n2) + (n1 * n3)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n2) + (n1 * n3)) + ((0 * n4) + (0 * n5))) + ((n1 * n2) + (n0 * n3))) = ((((n1 * n2) + (n0 * n3)) + ((0 * n4) + (0 * n5))) + ((n0 * n2) + (n1 * n3)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((n0 * n2) + (n1 * n3)) + ((((n4 * 0) + (n5 * 0)) * n6) + (((n5 * 0) + (n4 * 0)) * n7))) + ((n1 * n2) + (n0 * n3))) = ((((n1 * n2) + (n0 * n3)) + ((((n5 * 0) + (n4 * 0)) * n6) + (((n4 * 0) + (n5 * 0)) * n7))) + ((n0 * n2) + (n1 * n3)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n2) + (n1 * n3)) + ((0 * n4) + (0 * n5))) + ((n1 * n2) + (n0 * n3))) = ((((n1 * n2) + (n0 * n3)) + ((0 * n4) + (0 * n5))) + ((n0 * n2) + (n1 * n3)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((0 * n0) + (0 * n1)) + ((((n2 * (Nat.succ 0)) + (n3 * 0)) * n4) + (((n3 * (Nat.succ 0)) + (n2 * 0)) * n5))) + ((n3 * n4) + (n2 * n5))) = ((((0 * n0) + (0 * n1)) + ((((n3 * (Nat.succ 0)) + (n2 * 0)) * n4) + (((n2 * (Nat.succ 0)) + (n3 * 0)) * n5))) + ((n2 * n4) + (n3 * n5)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((0 * n0) + (0 * n1)) + (((Nat.succ 0) * n2) + (0 * n3))) + n3) = ((((0 * n0) + (0 * n1)) + ((0 * n2) + ((Nat.succ 0) * n3))) + n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((0 * 0) + (0 * 0)) + ((((n0 * (Nat.succ 0)) + (n1 * 0)) * (Nat.succ 0)) + (((n1 * (Nat.succ 0)) + (n0 * 0)) * 0))) + n1) = ((((0 * 0) + (0 * 0)) + ((((n1 * (Nat.succ 0)) + (n0 * 0)) * (Nat.succ 0)) + (((n0 * (Nat.succ 0)) + (n1 * 0)) * 0))) + n0)))) → ((((((((0 * (Nat.succ 0)) + (0 * 0)) + (((Nat.succ 0) * 0) + (0 * 0))) + 0) = ((((0 * (Nat.succ 0)) + (0 * 0)) + ((0 * 0) + ((Nat.succ 0) * 0))) + 0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((((((0 * n0) + (0 * n1)) + ((((n2 * (Nat.succ 0)) + (n3 * 0)) * 0) + (((n3 * (Nat.succ 0)) + (n2 * 0)) * 0))) * n4) + ((((0 * n0) + (0 * n1)) + ((((n3 * (Nat.succ 0)) + (n2 * 0)) * 0) + (((n2 * (Nat.succ 0)) + (n3 * 0)) * 0))) * n5)) + ((((n2 * (((0 * 0) + (0 * 0)) + (((Nat.succ 0) * n0) + (0 * n1)))) + (n3 * (((0 * 0) + (0 * 0)) + ((0 * n0) + ((Nat.succ 0) * n1))))) * n6) + (((n3 * (((0 * 0) + (0 * 0)) + (((Nat.succ 0) * n0) + (0 * n1)))) + (n2 * (((0 * 0) + (0 * 0)) + ((0 * n0) + ((Nat.succ 0) * n1))))) * n7))) + ((((n3 * n0) + (n2 * n1)) * n6) + (((n2 * n0) + (n3 * n1)) * n7))) = (((((((0 * n0) + (0 * n1)) + ((((n3 * (Nat.succ 0)) + (n2 * 0)) * 0) + (((n2 * (Nat.succ 0)) + (n3 * 0)) * 0))) * n4) + ((((0 * n0) + (0 * n1)) + ((((n2 * (Nat.succ 0)) + (n3 * 0)) * 0) + (((n3 * (Nat.succ 0)) + (n2 * 0)) * 0))) * n5)) + ((((n3 * (((0 * 0) + (0 * 0)) + (((Nat.succ 0) * n0) + (0 * n1)))) + (n2 * (((0 * 0) + (0 * 0)) + ((0 * n0) + ((Nat.succ 0) * n1))))) * n6) + (((n2 * (((0 * 0) + (0 * 0)) + (((Nat.succ 0) * n0) + (0 * n1)))) + (n3 * (((0 * 0) + (0 * 0)) + ((0 * n0) + ((Nat.succ 0) * n1))))) * n7))) + ((((n2 * n0) + (n3 * n1)) * n6) + (((n3 * n0) + (n2 * n1)) * n7)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((((((0 * n0) + (0 * n1)) + ((((n2 * (Nat.succ 0)) + (n3 * 0)) * 0) + (((n3 * (Nat.succ 0)) + (n2 * 0)) * 0))) * n4) + ((((0 * n0) + (0 * n1)) + ((((n3 * (Nat.succ 0)) + (n2 * 0)) * 0) + (((n2 * (Nat.succ 0)) + (n3 * 0)) * 0))) * n5)) + (((((0 * 0) + (0 * 0)) + (((Nat.succ 0) * n0) + (0 * n1))) * n6) + ((((0 * 0) + (0 * 0)) + ((0 * n0) + ((Nat.succ 0) * n1))) * n7))) + ((n1 * n6) + (n0 * n7))) = (((((((0 * n0) + (0 * n1)) + ((((n3 * (Nat.succ 0)) + (n2 * 0)) * 0) + (((n2 * (Nat.succ 0)) + (n3 * 0)) * 0))) * n4) + ((((0 * n0) + (0 * n1)) + ((((n2 * (Nat.succ 0)) + (n3 * 0)) * 0) + (((n3 * (Nat.succ 0)) + (n2 * 0)) * 0))) * n5)) + (((((0 * 0) + (0 * 0)) + ((0 * n0) + ((Nat.succ 0) * n1))) * n6) + ((((0 * 0) + (0 * 0)) + (((Nat.succ 0) * n0) + (0 * n1))) * n7))) + ((n0 * n6) + (n1 * n7)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((n0 + (n1 + (((0 * n2) + (0 * n3)) + ((((n5 * (Nat.succ 0)) + (n4 * 0)) * 0) + (((n4 * (Nat.succ 0)) + (n5 * 0)) * 0))))) = (n1 + (n0 + (((0 * n2) + (0 * n3)) + ((((n4 * (Nat.succ 0)) + (n5 * 0)) * 0) + (((n5 * (Nat.succ 0)) + (n4 * 0)) * 0)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (0 + (((0 * 0) + (0 * 0)) + ((0 * n0) + ((Nat.succ 0) * n1))))) = (n1 + (0 + (((0 * 0) + (0 * 0)) + (((Nat.succ 0) * n0) + (0 * n1)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((n0 * n2) + (n1 * n3)) + ((((n4 * 0) + (n5 * 0)) * n6) + (((n5 * 0) + (n4 * 0)) * n7))) + ((n1 * n2) + (n0 * n3))) = ((((n1 * n2) + (n0 * n3)) + ((((n5 * 0) + (n4 * 0)) * n6) + (((n4 * 0) + (n5 * 0)) * n7))) + ((n0 * n2) + (n1 * n3)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n2) + (n1 * n3)) + ((0 * n4) + (0 * n5))) + ((n1 * n2) + (n0 * n3))) = ((((n1 * n2) + (n0 * n3)) + ((0 * n4) + (0 * n5))) + ((n0 * n2) + (n1 * n3)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → (((((0 + 0) = (0 + 0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → (((((0 + 0) = (0 + 0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → (((0 + 0) = (0 + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((n0 * n2) + (n1 * n3)) + ((((n4 * 0) + (n5 * 0)) * n6) + (((n5 * 0) + (n4 * 0)) * n7))) + ((n1 * n2) + (n0 * n3))) = ((((n1 * n2) + (n0 * n3)) + ((((n5 * 0) + (n4 * 0)) * n6) + (((n4 * 0) + (n5 * 0)) * n7))) + ((n0 * n2) + (n1 * n3)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n2) + (n1 * n3)) + ((0 * n4) + (0 * n5))) + ((n1 * n2) + (n0 * n3))) = ((((n1 * n2) + (n0 * n3)) + ((0 * n4) + (0 * n5))) + ((n0 * n2) + (n1 * n3)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((n0 * n2) + (n1 * n3)) + ((((n4 * 0) + (n5 * 0)) * n6) + (((n5 * 0) + (n4 * 0)) * n7))) + ((n1 * n2) + (n0 * n3))) = ((((n1 * n2) + (n0 * n3)) + ((((n5 * 0) + (n4 * 0)) * n6) + (((n4 * 0) + (n5 * 0)) * n7))) + ((n0 * n2) + (n1 * n3)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n2) + (n1 * n3)) + ((0 * n4) + (0 * n5))) + ((n1 * n2) + (n0 * n3))) = ((((n1 * n2) + (n0 * n3)) + ((0 * n4) + (0 * n5))) + ((n0 * n2) + (n1 * n3)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((0 * n0) + (0 * n1)) + ((((n2 * (Nat.succ 0)) + (n3 * 0)) * n4) + (((n3 * (Nat.succ 0)) + (n2 * 0)) * n5))) + ((n3 * n4) + (n2 * n5))) = ((((0 * n0) + (0 * n1)) + ((((n3 * (Nat.succ 0)) + (n2 * 0)) * n4) + (((n2 * (Nat.succ 0)) + (n3 * 0)) * n5))) + ((n2 * n4) + (n3 * n5)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((0 * n0) + (0 * n1)) + (((Nat.succ 0) * n2) + (0 * n3))) + n3) = ((((0 * n0) + (0 * n1)) + ((0 * n2) + ((Nat.succ 0) * n3))) + n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((0 * 0) + (0 * 0)) + ((((n0 * (Nat.succ 0)) + (n1 * 0)) * (Nat.succ 0)) + (((n1 * (Nat.succ 0)) + (n0 * 0)) * 0))) + n1) = ((((0 * 0) + (0 * 0)) + ((((n1 * (Nat.succ 0)) + (n0 * 0)) * (Nat.succ 0)) + (((n0 * (Nat.succ 0)) + (n1 * 0)) * 0))) + n0)))) ∧ ((((((0 * (Nat.succ 0)) + (0 * 0)) + (((Nat.succ 0) * 0) + (0 * 0))) + 0) = ((((0 * (Nat.succ 0)) + (0 * 0)) + ((0 * 0) + ((Nat.succ 0) * 0))) + 0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((((((0 * n0) + (0 * n1)) + ((((n2 * (Nat.succ 0)) + (n3 * 0)) * 0) + (((n3 * (Nat.succ 0)) + (n2 * 0)) * 0))) * n4) + ((((0 * n0) + (0 * n1)) + ((((n3 * (Nat.succ 0)) + (n2 * 0)) * 0) + (((n2 * (Nat.succ 0)) + (n3 * 0)) * 0))) * n5)) + ((((n2 * (((0 * 0) + (0 * 0)) + (((Nat.succ 0) * n0) + (0 * n1)))) + (n3 * (((0 * 0) + (0 * 0)) + ((0 * n0) + ((Nat.succ 0) * n1))))) * n6) + (((n3 * (((0 * 0) + (0 * 0)) + (((Nat.succ 0) * n0) + (0 * n1)))) + (n2 * (((0 * 0) + (0 * 0)) + ((0 * n0) + ((Nat.succ 0) * n1))))) * n7))) + ((((n3 * n0) + (n2 * n1)) * n6) + (((n2 * n0) + (n3 * n1)) * n7))) = (((((((0 * n0) + (0 * n1)) + ((((n3 * (Nat.succ 0)) + (n2 * 0)) * 0) + (((n2 * (Nat.succ 0)) + (n3 * 0)) * 0))) * n4) + ((((0 * n0) + (0 * n1)) + ((((n2 * (Nat.succ 0)) + (n3 * 0)) * 0) + (((n3 * (Nat.succ 0)) + (n2 * 0)) * 0))) * n5)) + ((((n3 * (((0 * 0) + (0 * 0)) + (((Nat.succ 0) * n0) + (0 * n1)))) + (n2 * (((0 * 0) + (0 * 0)) + ((0 * n0) + ((Nat.succ 0) * n1))))) * n6) + (((n2 * (((0 * 0) + (0 * 0)) + (((Nat.succ 0) * n0) + (0 * n1)))) + (n3 * (((0 * 0) + (0 * 0)) + ((0 * n0) + ((Nat.succ 0) * n1))))) * n7))) + ((((n2 * n0) + (n3 * n1)) * n6) + (((n3 * n0) + (n2 * n1)) * n7)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((((((0 * n0) + (0 * n1)) + ((((n2 * (Nat.succ 0)) + (n3 * 0)) * 0) + (((n3 * (Nat.succ 0)) + (n2 * 0)) * 0))) * n4) + ((((0 * n0) + (0 * n1)) + ((((n3 * (Nat.succ 0)) + (n2 * 0)) * 0) + (((n2 * (Nat.succ 0)) + (n3 * 0)) * 0))) * n5)) + (((((0 * 0) + (0 * 0)) + (((Nat.succ 0) * n0) + (0 * n1))) * n6) + ((((0 * 0) + (0 * 0)) + ((0 * n0) + ((Nat.succ 0) * n1))) * n7))) + ((n1 * n6) + (n0 * n7))) = (((((((0 * n0) + (0 * n1)) + ((((n3 * (Nat.succ 0)) + (n2 * 0)) * 0) + (((n2 * (Nat.succ 0)) + (n3 * 0)) * 0))) * n4) + ((((0 * n0) + (0 * n1)) + ((((n2 * (Nat.succ 0)) + (n3 * 0)) * 0) + (((n3 * (Nat.succ 0)) + (n2 * 0)) * 0))) * n5)) + (((((0 * 0) + (0 * 0)) + ((0 * n0) + ((Nat.succ 0) * n1))) * n6) + ((((0 * 0) + (0 * 0)) + (((Nat.succ 0) * n0) + (0 * n1))) * n7))) + ((n0 * n6) + (n1 * n7)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((n0 + (n1 + (((0 * n2) + (0 * n3)) + ((((n5 * (Nat.succ 0)) + (n4 * 0)) * 0) + (((n4 * (Nat.succ 0)) + (n5 * 0)) * 0))))) = (n1 + (n0 + (((0 * n2) + (0 * n3)) + ((((n4 * (Nat.succ 0)) + (n5 * 0)) * 0) + (((n5 * (Nat.succ 0)) + (n4 * 0)) * 0)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (0 + (((0 * 0) + (0 * 0)) + ((0 * n0) + ((Nat.succ 0) * n1))))) = (n1 + (0 + (((0 * 0) + (0 * 0)) + (((Nat.succ 0) * n0) + (0 * n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((n0 * n2) + (n1 * n3)) + ((((n4 * 0) + (n5 * 0)) * n6) + (((n5 * 0) + (n4 * 0)) * n7))) + ((n1 * n2) + (n0 * n3))) = ((((n1 * n2) + (n0 * n3)) + ((((n5 * 0) + (n4 * 0)) * n6) + (((n4 * 0) + (n5 * 0)) * n7))) + ((n0 * n2) + (n1 * n3)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n2) + (n1 * n3)) + ((0 * n4) + (0 * n5))) + ((n1 * n2) + (n0 * n3))) = ((((n1 * n2) + (n0 * n3)) + ((0 * n4) + (0 * n5))) + ((n0 * n2) + (n1 * n3)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) ∧ (((0 + 0) = (0 + 0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) ∧ (((0 + 0) = (0 + 0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) ∧ ((0 + 0) = (0 + 0))))))))))))))))))))) :=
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
