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
v n4
* 1 2
* 3 2
v n0
+ 4 5
v n5
v n3
* 7 8
* 9 8
= 6 10
bot
imp 11 12
all 13
imp 14 12
v n2
* 1 16
* 17 16
+ 18 5
v n1
* 7 20
* 21 20
= 19 22
imp 23 12
all 24
imp 25 12
* 2 20
* 8 16
+ 27 28
* 7 29
* 30 29
+ 31 5
* 2 16
* 9 20
+ 33 34
* 1 35
* 36 35
= 32 37
imp 38 12
all 39
imp 40 12
imp 26 41
imp 15 42
all 43
all 44
all 45
all 46
all 47
+ 22 5
= 49 18
imp 50 12
all 51
imp 52 12
+ 37 5
= 54 31
imp 55 12
all 56
imp 57 12
imp 53 58
imp 15 59
all 60
all 61
all 62
all 63
all 64
+ 10 5
= 66 4
imp 67 12
all 68
imp 69 12
imp 26 58
imp 70 71
all 72
all 73
all 74
all 75
all 76
imp 53 41
imp 70 78
all 79
all 80
all 81
all 82
all 83
imp 84 12
imp 77 85
imp 86 12
imp 87 12
imp 65 88
imp 89 12
imp 90 12
imp 48 91
imp 92 12"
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
* 0 1
= 42 0
all 43
s 0
* 45 1
= 46 1
all 47
* 6 1
* 5 1
+ 50 1
= 49 51
all 52
all 53
* 1 5
= 50 55
all 56
all 57
* 17 8
* 17 5
* 17 1
+ 60 61
= 59 62
all 63
all 64
all 65
* 18 1
+ 61 50
= 67 68
all 69
all 70
all 71
* 60 1
* 17 50
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 5 1
= 25 5
imp 86 80
all 87
imp 88 80
imp 85 89
all 90
all 91
v n3
+ 93 1
= 94 17
imp 95 80
all 96
imp 97 80
= 94 5
imp 99 80
all 100
imp 101 80
imp 89 102
imp 98 103
all 104
all 105
all 106
v n4
+ 108 1
= 109 93
imp 110 80
all 111
imp 112 80
+ 108 17
+ 114 1
+ 93 5
= 115 116
imp 117 80
all 118
imp 119 80
imp 89 120
imp 113 121
all 122
all 123
all 124
all 125
+ 116 1
= 127 18
imp 128 80
all 129
imp 130 80
imp 131 98
all 132
all 133
all 134
* 108 5
* 93 17
+ 136 137
+ 138 1
* 108 17
* 93 5
+ 140 141
= 139 142
imp 143 80
all 144
imp 145 80
imp 89 146
imp 113 147
all 148
all 149
all 150
all 151
* 45 108
* 153 108
+ 154 1
v n5
* 156 93
* 157 93
= 155 158
imp 159 80
all 160
imp 161 80
* 45 17
* 163 17
+ 164 1
* 156 5
* 166 5
= 165 167
imp 168 80
all 169
imp 170 80
* 156 138
* 172 138
+ 173 1
* 157 5
+ 140 175
* 45 176
* 177 176
= 174 178
imp 179 80
all 180
imp 181 80
imp 171 182
imp 162 183
all 184
all 185
all 186
all 187
all 188
+ 167 1
= 190 164
imp 191 80
all 192
imp 193 80
+ 178 1
= 195 173
imp 196 80
all 197
imp 198 80
imp 194 199
imp 162 200
all 201
all 202
all 203
all 204
all 205
+ 158 1
= 207 154
imp 208 80
all 209
imp 210 80
imp 171 199
imp 211 212
all 213
all 214
all 215
all 216
all 217
imp 194 182
imp 211 219
all 220
all 221
all 222
all 223
all 224
imp 225 80
imp 218 226
imp 227 80
imp 228 80
imp 206 229
imp 230 80
hyp
mp 189 232 232
mp 206 232 232
mp 218 232 232
mp 225 235 232
intro 236
mp 228 234 237
intro 238
mp 231 233 239
intro 240
intro 241
* 154 167
* 158 164
+ 243 244
+ 173 245
+ 246 1
+ 178 245
= 247 248
imp 249 80
all 250
imp 251 80
v n6
* 156 17
* 108 93
+ 254 255
* 253 256
* 257 256
+ 258 5
+ 259 1
* 253 108
* 261 17
+ 157 262
* 45 263
* 264 263
+ 265 5
= 260 266
imp 267 80
all 268
imp 269 80
+ 258 1
= 271 265
imp 272 80
all 273
imp 274 80
imp 270 275
* 45 93
* 277 93
* 108 1
* 279 1
* 278 280
* 140 17
* 45 5
* 283 5
* 282 284
+ 281 285
v n7
* 253 93
* 156 108
+ 288 289
* 287 290
* 291 290
+ 292 5
+ 293 1
= 294 18
imp 295 80
all 296
imp 297 80
+ 292 1
= 299 17
imp 300 80
all 301
imp 302 80
imp 298 303
all 304
* 140 1
+ 141 306
* 45 307
* 308 307
* 93 1
+ 310 60
* 108 311
* 312 311
spec 134 313 232
spec 305 309 314
spec 276 286 315
+ 244 243
+ 317 173
+ 318 1
= 319 248
imp 320 80
all 321
imp 322 80
= 247 318
imp 324 80
all 325
imp 326 80
* 45 156
* 328 156
* 253 17
* 330 17
* 329 331
* 261 108
* 333 278
+ 332 334
+ 258 335
+ 336 1
+ 334 332
+ 338 258
= 337 339
imp 340 80
all 341
imp 342 80
+ 339 1
= 344 5
imp 345 80
all 346
imp 347 80
= 337 5
imp 349 80
all 350
imp 351 80
imp 348 352
imp 343 353
+ 309 286
* 45 253
* 356 253
* 287 93
* 358 93
* 357 359
* 287 156
* 361 156
* 362 154
+ 360 363
+ 292 364
+ 365 1
= 366 17
imp 367 80
all 368
imp 369 80
= 366 5
imp 371 80
all 372
imp 373 80
imp 89 374
imp 370 375
all 376
+ 285 281
+ 378 313
+ 313 286
spec 106 380 232
spec 377 379 381
spec 354 355 382
= 380 379
= 246 1
imp 385 352
spec 91 380 232
spec 386 379 387
* 93 108
* 93 389
* 1 390
* 1 391
* 17 389
* 5 393
* 1 394
* 17 108
* 17 396
* 5 397
* 5 398
+ 399 399
+ 395 400
+ 395 401
+ 392 402
+ 392 403
= 1 318
= 318 1
+ 392 399
+ 395 399
+ 395 408
+ 392 409
+ 407 410
* 108 156
* 108 412
* 5 413
* 5 414
* 93 156
* 93 416
* 17 417
* 17 418
+ 415 419
* 93 412
* 17 421
* 5 422
+ 423 419
+ 423 424
+ 415 425
+ 420 426
= 427 1
+ 399 410
+ 392 429
+ 419 426
+ 415 431
+ 415 1
= 432 433
= 431 1
+ 399 409
+ 392 436
+ 419 425
+ 415 438
= 439 433
= 438 1
+ 399 408
+ 395 442
+ 419 424
+ 423 444
+ 423 1
= 445 446
+ 419 446
+ 419 1
+ 423 449
= 448 450
* 108 253
* 108 452
* 93 453
* 93 454
+ 455 8
+ 455 1
+ 5 457
= 456 458
all 459
spec 34 399 232
spec 460 395 461
spec 451 399 462
refl 443
law 464
subst 447 442 401 463 465
spec 451 408 462
subst 441 443 402 466 467
refl 437
law 469
subst 440 436 402 468 470
+ 419 433
+ 415 449
= 472 473
spec 460 392 461
spec 474 409 475
subst 435 437 403 471 476
refl 430
law 478
subst 434 429 403 477 479
+ 420 1
= 481 473
* 156 253
* 156 483
* 17 484
* 17 485
+ 486 5
+ 487 1
+ 486 8
= 488 489
all 490
spec 23 392 232
spec 491 399 492
spec 482 410 493
subst 428 430 404 480 494
+ 407 313
+ 420 173
= 497 481
= 173 1
* 1 389
* 5 396
+ 500 501
* 1 93
* 5 17
+ 503 504
* 502 505
* 5 412
* 17 416
+ 507 508
* 5 108
* 17 93
+ 510 511
* 509 512
= 513 1
+ 392 395
+ 515 408
+ 415 423
+ 517 1
+ 415 446
= 518 519
spec 491 395 492
spec 520 408 521
* 500 505
* 501 505
+ 523 524
* 507 512
* 508 512
+ 526 527
= 528 1
+ 515 524
+ 517 527
= 531 518
= 527 1
* 501 503
* 501 504
+ 534 535
* 508 510
* 508 511
+ 537 538
= 539 1
+ 395 535
+ 423 538
= 542 446
= 538 1
* 396 504
* 5 545
* 416 511
* 17 547
= 548 61
= 547 1
* 17 501
* 93 508
= 552 1
* 504 396
* 511 1
* 17 310
= 555 556
* 141 1
* 93 50
= 558 559
all 560
spec 77 5 232
spec 561 17 562
spec 557 396 563
* 60 396
* 137 416
* 1 416
= 566 567
= 310 503
spec 57 17 232
spec 569 5 570
refl 565
law 572
subst 568 60 504 571 573
= 1 566
* 137 1
* 93 61
= 576 577
* 136 1
* 108 50
= 579 580
all 581
spec 77 17 232
spec 582 5 583
spec 578 396 584
subst 575 565 551 585 573
subst 553 565 554 574 586
subst 553 554 398 564 587
* 108 504
* 17 589
* 156 511
* 93 591
= 592 310
= 591 1
* 5 140
* 17 157
= 596 61
* 156 1
* 1 156
= 598 599
spec 57 108 232
spec 600 17 601
refl 595
law 603
subst 597 140 396 602 604
* 510 17
* 17 156
* 607 1
* 17 598
= 608 609
spec 561 108 562
spec 610 17 611
* 136 17
* 254 93
= 614 503
spec 600 5 601
refl 613
law 617
subst 615 136 510 616 618
= 1 614
* 254 1
* 156 61
= 621 622
* 253 5
* 624 1
* 253 50
= 625 626
all 627
spec 77 108 232
spec 628 5 629
spec 623 17 630
subst 620 613 589 631 618
subst 594 613 606 619 632
subst 594 606 595 612 633
subst 594 595 501 605 634
refl 590
law 636
subst 593 589 501 635 637
* 416 1
* 93 598
= 639 640
spec 582 108 583
spec 641 504 642
subst 550 590 551 638 643
subst 550 551 398 588 644
refl 546
law 646
subst 549 545 398 645 647
* 508 1
* 17 639
= 649 650
spec 561 396 562
spec 651 504 652
subst 544 546 399 648 653
refl 541
law 655
subst 543 535 399 654 656
+ 1 538
= 539 658
= 537 1
* 1 393
* 5 661
* 5 421
* 17 663
= 664 1
* 55 393
* 504 1
* 5 61
= 667 668
spec 77 1 232
spec 76 5 670
spec 669 393 671
* 50 393
* 60 421
* 1 421
= 674 675
* 1 17
= 61 677
spec 57 5 232
spec 678 1 679
refl 673
law 681
subst 676 50 55 680 682
= 1 674
spec 561 1 562
spec 75 393 685
subst 684 673 662 686 682
subst 665 673 666 683 687
subst 665 666 395 672 688
* 396 503
* 5 690
* 416 510
* 17 692
= 693 61
= 692 1
* 17 500
* 93 507
= 697 1
* 677 389
* 5 93
* 700 1
* 5 310
= 701 702
spec 76 17 670
spec 703 389 704
* 61 389
* 141 412
* 1 412
= 707 708
spec 569 1 570
refl 706
law 711
subst 709 61 677 710 712
= 1 707
spec 582 1 583
spec 560 389 715
subst 714 706 696 716 712
subst 698 706 699 713 717
subst 698 699 661 705 718
* 108 503
* 17 720
* 156 510
* 93 722
= 723 310
= 722 1
* 1 255
* 5 289
= 727 50
spec 600 93 601
refl 726
law 730
subst 728 255 389 729 731
* 1 108
* 733 93
* 5 156
* 735 1
* 5 598
= 736 737
spec 76 108 670
spec 738 93 739
* 279 93
* 166 108
= 742 733
spec 600 1 601
refl 741
law 745
subst 743 279 733 744 746
= 1 742
* 166 1
* 156 50
= 749 750
spec 628 1 629
spec 751 93 752
subst 748 741 720 753 746
subst 725 741 734 747 754
subst 725 734 726 740 755
subst 725 726 500 732 756
refl 721
law 758
subst 724 720 500 757 759
spec 641 503 642
subst 695 721 696 760 761
subst 695 696 661 719 762
refl 691
law 764
subst 694 690 661 763 765
spec 651 503 652
subst 660 691 662 766 767
subst 660 662 395 689 768
refl 536
law 770
subst 659 534 395 769 771
subst 540 541 408 657 772
+ 510 1
* 508 774
+ 537 649
= 775 776
* 93 452
* 778 8
* 778 5
* 778 1
+ 780 781
= 779 782
all 783
spec 65 501 232
spec 784 503 785
spec 777 504 786
subst 533 536 408 773 787
refl 530
law 789
subst 532 524 408 788 790
+ 1 527
= 528 792
= 526 1
* 500 503
* 500 504
+ 795 796
* 507 510
* 507 511
+ 798 799
= 800 1
+ 392 796
+ 415 799
= 803 433
= 799 1
* 389 504
* 1 806
* 412 511
* 5 808
= 809 50
= 808 1
* 93 501
* 108 508
= 813 1
* 93 396
* 5 815
* 108 416
* 17 817
= 818 61
= 817 1
* 511 108
* 389 1
* 93 279
= 822 823
spec 582 93 583
spec 824 108 825
* 137 108
* 255 156
= 828 599
= 279 733
spec 57 93 232
spec 830 17 831
refl 827
law 833
subst 829 137 511 832 834
= 1 828
* 255 1
* 108 310
= 837 838
all 751
spec 77 93 232
spec 840 17 841
spec 839 108 842
subst 836 827 815 843 834
subst 820 827 821 835 844
subst 820 821 393 826 845
refl 816
law 847
subst 819 815 393 846 848
* 700 396
* 396 1
* 17 279
= 851 852
spec 561 93 562
spec 853 396 854
* 141 396
* 140 416
= 857 567
spec 830 5 831
refl 856
law 860
subst 858 141 700 859 861
= 1 857
* 108 61
= 306 864
spec 840 5 841
spec 865 396 866
subst 863 856 812 867 861
subst 814 856 850 862 868
subst 814 850 816 855 869
subst 814 816 394 849 870
* 93 589
* 108 591
= 873 279
refl 872
law 875
subst 874 589 501 635 876
* 412 1
* 108 598
= 878 879
spec 840 108 841
spec 880 504 881
subst 811 872 812 877 882
subst 811 812 394 871 883
refl 807
law 885
subst 810 806 394 884 886
* 507 1
* 5 878
= 888 889
spec 76 389 670
spec 890 504 891
subst 805 807 395 887 892
refl 802
law 894
subst 804 796 395 893 895
+ 1 799
= 800 897
= 798 1
* 389 503
* 1 900
* 412 510
* 5 902
= 903 50
= 902 1
* 93 500
* 108 507
= 907 1
* 503 389
* 510 1
* 5 279
= 910 911
spec 76 93 670
spec 912 389 913
* 310 389
* 136 412
= 916 708
spec 830 1 831
refl 915
law 919
subst 917 310 503 918 920
= 1 916
spec 840 1 841
spec 581 389 923
subst 922 915 906 924 920
subst 908 915 909 921 925
subst 908 909 391 914 926
* 93 720
* 108 722
= 929 279
refl 928
law 931
subst 930 720 500 757 932
spec 880 503 881
subst 905 928 906 933 934
subst 905 906 391 927 935
refl 901
law 937
subst 904 900 391 936 938
spec 890 503 891
subst 899 901 392 939 940
refl 797
law 942
subst 898 795 392 941 943
subst 801 802 515 896 944
* 507 774
+ 798 888
= 946 947
* 17 483
* 949 8
* 949 5
* 949 1
+ 951 952
= 950 953
all 954
spec 65 500 232
spec 955 503 956
spec 948 504 957
subst 794 797 515 945 958
refl 525
law 960
subst 793 523 515 959 961
subst 529 530 516 791 962
* 509 1
+ 888 649
= 964 965
+ 949 5
* 967 1
+ 952 50
= 968 969
all 970
spec 71 500 232
spec 971 501 972
spec 966 505 973
subst 514 525 516 963 974
subst 514 516 410 522 975
* 502 311
* 509 138
= 978 964
= 138 1
+ 503 60
+ 510 137
= 982 774
refl 981
law 984
subst 983 60 504 571 985
+ 1 137
= 138 987
refl 311
law 989
subst 988 310 503 918 990
subst 980 981 505 986 991
refl 977
law 993
subst 979 311 505 992 994
* 1 138
= 173 996
= 172 1
* 108 505
* 156 512
= 1000 1
+ 720 589
+ 722 591
= 1003 1
+ 500 589
+ 507 591
+ 507 1
= 1006 1007
refl 1005
law 1009
subst 1008 589 501 635 1010
+ 1 591
= 1003 1012
refl 1002
law 1014
subst 1013 720 500 757 1015
subst 1004 1005 502 1011 1016
* 156 774
+ 722 598
= 1018 1019
* 253 8
* 253 1
+ 624 1022
= 1021 1023
all 1024
spec 65 108 232
spec 1025 503 1026
spec 1020 504 1027
subst 1001 1002 502 1017 1028
= 172 598
refl 312
law 1031
subst 1030 311 505 992 1032
subst 998 999 502 1029 1033
refl 313
law 1035
subst 997 312 502 1034 1036
subst 499 977 506 995 1037
subst 499 506 410 976 1038
refl 496
law 1040
subst 498 313 410 1039 1041
+ 1 173
= 318 1043
= 317 1
+ 399 392
+ 1 419
= 449 1047
spec 15 399 232
spec 1048 392 1049
+ 399 281
+ 419 243
= 1052 449
= 243 1
* 93 93
* 1 733
* 1055 1056
* 108 108
* 5 735
* 1058 1059
= 1060 1
* 1 500
* 93 1062
* 5 507
* 108 1064
= 1065 1
* 1 906
* 5 907
= 1068 50
refl 1067
law 1070
subst 1069 906 391 927 1071
* 503 500
spec 912 500 913
* 310 500
* 136 507
* 1 507
= 1076 1077
refl 1075
law 1079
subst 1078 310 503 918 1080
= 1 1076
spec 581 500 923
subst 1082 1075 1063 1083 1080
subst 1066 1075 1073 1081 1084
subst 1066 1073 1067 1074 1085
subst 1066 1067 392 1072 1086
* 93 1056
* 93 1088
* 108 1059
* 108 1090
= 1091 279
= 1090 1
* 93 733
* 1 1094
* 108 735
* 5 1096
= 1097 50
= 1096 1
* 503 108
spec 912 108 913
* 310 108
* 136 156
= 1103 599
refl 1102
law 1105
subst 1104 310 503 918 1106
= 1 1103
spec 581 108 923
subst 1108 1102 1094 1109 1106
subst 1099 1102 1100 1107 1110
subst 1099 1100 500 1101 1111
refl 1095
law 1113
subst 1098 1094 500 1112 1114
* 503 733
spec 912 733 913
* 310 733
* 136 735
* 1 735
= 1119 1120
refl 1118
law 1122
subst 1121 310 503 918 1123
= 1 1119
spec 581 733 923
subst 1125 1118 1088 1126 1123
subst 1093 1118 1116 1124 1127
subst 1093 1116 1095 1117 1128
subst 1093 1095 1062 1115 1129
refl 1089
law 1131
subst 1092 1088 1062 1130 1132
* 1058 1
* 108 279
= 1134 1135
spec 840 93 841
spec 1136 1056 1137
subst 1061 1089 1063 1133 1138
subst 1061 1063 392 1087 1139
* 1055 280
* 1058 167
= 1142 1134
= 167 1
* 733 1
* 735 5
= 1146 1
* 1 279
* 5 166
= 1149 50
refl 1148
law 1151
subst 1150 279 733 744 1152
spec 738 1 739
subst 1147 1148 1056 1153 1154
= 167 55
refl 280
law 1157
subst 1156 279 733 744 1158
subst 1144 1145 1056 1155 1159
refl 1141
law 1161
subst 1143 280 1056 1160 1162
* 1 167
= 243 1164
= 154 733
spec 47 93 232
refl 278
law 1168
subst 1166 277 93 1167 1169
refl 281
law 1171
subst 1165 278 1055 1170 1172
subst 1054 1141 1057 1163 1173
subst 1054 1057 392 1140 1174
refl 1051
law 1176
subst 1053 281 392 1175 1177
+ 1 243
= 317 1179
= 244 1
* 5 5
* 397 1182
* 17 17
* 417 1184
= 1185 1
* 5 501
* 17 1187
* 17 508
* 93 1189
= 1190 1
* 5 551
* 17 552
= 1193 61
refl 1192
law 1195
subst 1194 551 398 588 1196
* 504 501
spec 557 501 563
* 60 501
* 137 508
* 1 508
= 1201 1202
refl 1200
law 1204
subst 1203 60 504 571 1205
= 1 1201
spec 578 501 584
subst 1207 1200 1188 1208 1205
subst 1191 1200 1198 1206 1209
subst 1191 1198 1192 1199 1210
subst 1191 1192 399 1197 1211
* 396 1182
* 17 1213
* 416 1184
* 93 1215
= 1216 310
= 1215 1
* 5 510
* 17 1219
* 17 607
* 93 1221
= 1222 1
* 17 510
* 5 1224
* 93 607
* 17 1226
= 1227 61
= 1226 1
* 504 108
spec 557 108 563
* 60 108
* 137 156
= 1233 599
refl 1232
law 1235
subst 1234 60 504 571 1236
= 1 1233
spec 578 108 584
subst 1238 1232 1224 1239 1236
subst 1229 1232 1230 1237 1240
subst 1229 1230 501 1231 1241
refl 1225
law 1243
subst 1228 1224 501 1242 1244
* 504 510
spec 557 510 563
* 60 510
* 137 607
* 1 607
= 1249 1250
refl 1248
law 1252
subst 1251 60 504 571 1253
= 1 1249
spec 578 510 584
subst 1255 1248 1220 1256 1253
subst 1223 1248 1246 1254 1257
subst 1223 1246 1225 1247 1258
subst 1223 1225 1187 1245 1259
* 108 1182
* 17 1261
* 156 1184
* 93 1263
= 1264 310
= 1263 1
* 5 136
* 17 254
= 1268 61
refl 1267
law 1270
subst 1269 136 510 616 1271
* 510 5
spec 610 5 611
* 136 5
* 254 17
= 1276 677
refl 1275
law 1278
subst 1277 136 510 616 1279
= 1 1276
spec 623 5 630
subst 1281 1275 1261 1282 1279
subst 1266 1275 1273 1280 1283
subst 1266 1273 1267 1274 1284
subst 1266 1267 1219 1272 1285
refl 1262
law 1287
subst 1265 1261 1219 1286 1288
spec 641 1182 642
subst 1218 1262 1220 1289 1290
subst 1218 1220 1187 1260 1291
refl 1214
law 1293
subst 1217 1213 1187 1292 1294
* 417 1
* 93 639
= 1296 1297
spec 582 396 583
spec 1298 1182 1299
subst 1186 1214 1188 1295 1300
subst 1186 1188 399 1212 1301
* 397 284
* 417 164
= 1304 1296
= 164 677
spec 47 5 232
refl 284
law 1308
subst 1306 283 5 1307 1309
refl 1303
law 1311
subst 1305 284 1182 1310 1312
* 1 164
= 244 1314
= 158 1
* 396 17
* 416 93
= 1318 1
* 17 140
* 93 157
= 1321 310
refl 1320
law 1323
subst 1322 140 396 602 1324
spec 641 17 642
subst 1319 1320 397 1325 1326
= 158 503
refl 282
law 1329
subst 1328 140 396 602 1330
subst 1316 1317 397 1327 1331
refl 285
law 1333
subst 1315 282 397 1332 1334
subst 1181 1303 1183 1313 1335
subst 1181 1183 399 1302 1336
refl 378
law 1338
subst 1180 285 399 1337 1339
subst 1045 1051 1046 1178 1340
subst 1045 1046 407 1050 1341
refl 379
law 1343
subst 1044 378 407 1342 1344
subst 406 496 411 1042 1345
subst 406 411 404 495 1346
subst 405 379 404 1347 1344
+ 410 407
+ 426 420
= 1350 1
+ 409 407
+ 392 1352
+ 425 420
+ 415 1354
= 1355 433
= 1354 1
+ 392 401
+ 395 1358
+ 423 433
= 1360 519
* 108 483
* 93 1362
* 17 1363
+ 1364 8
+ 1364 1
+ 5 1366
= 1365 1367
all 1368
spec 34 395 232
spec 1369 392 1370
spec 1361 401 1371
+ 408 407
+ 395 1373
+ 424 420
+ 423 1375
= 1376 446
= 1375 1
+ 392 400
+ 395 1379
spec 1361 400 1371
+ 399 407
+ 395 1382
+ 419 420
+ 423 1384
= 1385 446
spec 474 399 475
refl 1383
law 1388
subst 1386 1382 1379 1387 1389
+ 424 1
= 1391 450
+ 1364 5
+ 1393 1
= 1394 1365
all 1395
spec 23 395 232
spec 1396 399 1397
spec 1392 407 1398
subst 1378 1383 1380 1390 1399
subst 1378 1380 1358 1381 1400
refl 1374
law 1402
subst 1377 1373 1358 1401 1403
+ 425 1
+ 423 1391
= 1405 1406
spec 1396 408 1397
spec 1407 407 1408
subst 1357 1374 1359 1404 1409
subst 1357 1359 403 1372 1410
refl 1353
law 1412
subst 1356 1352 403 1411 1413
+ 426 1
+ 415 1405
= 1415 1416
spec 491 409 492
spec 1417 407 1418
subst 1351 1353 404 1414 1419
+ 410 286
+ 426 245
= 1422 1415
= 245 1
+ 392 285
+ 415 244
= 1426 433
refl 1425
law 1428
subst 1427 285 399 1337 1429
+ 1 244
= 245 1431
refl 286
law 1433
subst 1432 281 392 1175 1434
subst 1424 1425 407 1430 1435
refl 1421
law 1437
subst 1423 286 407 1436 1438
+ 1 245
= 246 1440
refl 380
law 1442
subst 1441 313 410 1039 1443
subst 385 1421 1349 1439 1444
subst 385 1349 404 1420 1445
subst 385 404 379 1348 1446
mp 384 388 1447
mp 327 383 1448
* 158 167
* 154 164
+ 1450 1451
+ 1452 173
+ 1453 1
= 1454 248
imp 1455 80
all 1456
imp 1457 80
= 319 1453
imp 1459 80
all 1460
imp 1461 80
* 333 331
* 329 278
+ 1463 1464
+ 1465 258
= 344 1466
imp 1467 80
all 1468
imp 1469 80
+ 1466 1
= 1471 5
imp 1472 80
all 1473
imp 1474 80
imp 1475 348
imp 1470 1476
+ 363 360
+ 1478 292
+ 1479 1
= 1480 17
imp 1481 80
all 1482
imp 1483 80
= 1480 5
imp 1485 80
all 1486
imp 1487 80
imp 89 1488
imp 1484 1489
all 1490
* 282 280
* 278 284
+ 1492 1493
+ 1494 313
spec 106 379 232
spec 1491 1495 1496
spec 1477 355 1497
= 174 173
imp 1499 80
all 1500
imp 1501 80
+ 317 1
= 1503 1452
imp 1504 80
all 1505
imp 1506 80
+ 338 1
= 1508 1465
imp 1509 80
all 1510
imp 1511 80
= 271 5
imp 1513 80
all 1514
imp 1515 80
+ 1465 5
= 344 1517
imp 1518 80
all 1519
imp 1520 80
imp 1516 1521
imp 1512 1522
+ 1478 1
* 362 359
* 357 154
+ 1525 1526
= 1524 1527
imp 1528 80
all 1529
imp 1530 80
+ 1478 17
+ 1532 1
+ 1527 5
= 1533 1534
imp 1535 80
all 1536
imp 1537 80
imp 89 1538
imp 1531 1539
all 1540
v n8
* 1542 253
* 1543 253
* 1544 329
* 45 287
* 1546 287
* 1542 108
* 1548 108
* 1547 1549
+ 1545 1550
+ 1551 1
= 1552 93
imp 1553 80
all 1554
imp 1555 80
+ 1551 17
+ 1557 1
= 1558 116
imp 1559 80
all 1560
imp 1561 80
imp 89 1562
imp 1556 1563
all 1564
all 1565
spec 125 378 232
spec 1566 1494 1567
spec 1541 313 1568
spec 1523 313 1569
+ 333 1
= 1571 329
imp 1572 80
all 1573
imp 1574 80
+ 331 1
= 1576 5
imp 1577 80
all 1578
imp 1579 80
* 333 5
+ 1581 332
+ 1582 1
* 329 5
+ 1463 1584
= 1583 1585
imp 1586 80
all 1587
imp 1588 80
imp 1580 1589
imp 1575 1590
+ 362 1
= 1592 357
imp 1593 80
all 1594
imp 1595 80
* 362 5
* 357 17
+ 1597 1598
+ 1599 1
* 362 17
* 357 5
+ 1601 1602
= 1600 1603
imp 1604 80
all 1605
imp 1606 80
imp 89 1607
imp 1596 1608
all 1609
+ 1544 1
= 1611 93
imp 1612 80
all 1613
imp 1614 80
* 1544 5
+ 1616 137
+ 1617 1
* 1544 17
+ 1619 141
= 1618 1620
imp 1621 80
all 1622
imp 1623 80
imp 89 1624
imp 1615 1625
all 1626
all 1627
spec 151 282 232
spec 1628 278 1629
spec 1610 280 1630
spec 1591 284 1631
mp 211 1632 232
mp 194 1633 232
mp 1507 1570 1634
spec 83 313 232
mp 1502 1635 1636
mp 1462 1498 1637
= 1495 355
= 1453 1
imp 1640 1475
spec 91 1495 232
spec 1641 355 1642
* 17 1058
* 17 1644
* 1 1645
* 1 1646
* 5 1055
* 5 1648
+ 399 1649
+ 395 1650
+ 395 1651
+ 392 1652
+ 1647 1653
= 1 248
= 248 1
+ 395 1649
+ 395 1657
+ 1647 1658
+ 1659 407
* 156 156
* 93 1661
* 93 1662
* 5 1663
* 5 1664
+ 423 1645
+ 423 1666
+ 1665 1667
+ 1668 420
= 1669 1
+ 1658 407
+ 1647 1671
+ 1667 420
+ 1665 1673
+ 1665 1
= 1674 1675
= 1673 1
+ 392 1651
+ 395 1678
spec 1361 1651 1371
+ 1657 407
+ 395 1681
+ 1666 420
+ 423 1683
= 1684 446
= 1683 1
+ 392 1650
+ 395 1687
spec 1361 1650 1371
+ 1649 407
+ 395 1690
+ 1645 420
+ 423 1692
= 1693 446
= 1692 1
+ 1649 399
+ 392 1696
+ 1645 419
+ 415 1698
= 1699 433
+ 1645 1
+ 1 1645
= 1701 1702
spec 15 1649 232
spec 1703 399 1704
refl 1697
law 1706
subst 1700 1696 1650 1705 1707
+ 1645 433
+ 415 1701
= 1709 1710
+ 1663 8
+ 1663 1
+ 5 1713
= 1712 1714
all 1715
spec 34 1649 232
spec 1716 392 1717
spec 1711 399 1718
subst 1695 1697 1687 1708 1719
refl 1691
law 1721
subst 1694 1690 1687 1720 1722
+ 1666 1
+ 423 1701
= 1724 1725
spec 1396 1649 1397
spec 1726 407 1727
subst 1686 1691 1688 1723 1728
subst 1686 1688 1678 1689 1729
refl 1682
law 1731
subst 1685 1681 1678 1730 1732
+ 1667 1
+ 423 1724
= 1734 1735
spec 1396 1657 1397
spec 1736 407 1737
subst 1677 1682 1679 1733 1738
subst 1677 1679 1653 1680 1739
refl 1672
law 1741
subst 1676 1671 1653 1740 1742
+ 1668 1
+ 1665 1734
= 1744 1745
* 253 253
* 108 1747
* 108 1748
* 17 1749
* 17 1750
+ 1751 5
+ 1752 1
+ 1751 8
= 1753 1754
all 1755
spec 23 1647 232
spec 1756 1658 1757
spec 1746 407 1758
subst 1670 1672 1654 1743 1759
+ 1659 286
+ 1668 245
= 1762 1744
refl 1761
law 1764
subst 1763 286 407 1436 1765
= 248 1440
= 178 1
* 1 396
+ 1769 700
* 1770 1770
* 5 416
+ 1772 396
* 1773 1773
= 1774 1
+ 1647 395
+ 1776 1657
+ 1665 423
+ 1778 1
+ 1665 446
= 1779 1780
spec 1756 395 1757
spec 1781 1657 1782
* 1769 1770
* 700 1770
+ 1784 1785
* 1772 1773
* 396 1773
+ 1787 1788
= 1789 1
+ 1776 1785
+ 1778 1788
= 1792 1779
= 1788 1
* 700 1769
* 700 700
+ 1795 1796
* 396 1772
* 396 396
+ 1798 1799
= 1800 1
+ 395 1796
+ 423 1799
= 1803 446
= 1799 1
* 93 700
* 5 1806
* 108 396
* 17 1808
= 1809 61
= 1808 1
* 700 93
spec 853 93 854
* 141 93
* 140 108
= 1815 733
refl 1814
law 1817
subst 1816 141 700 859 1818
= 1 1815
spec 865 93 866
subst 1820 1814 1806 1821 1818
subst 1811 1814 1812 1819 1822
subst 1811 1812 1648 1813 1823
refl 1807
law 1825
subst 1810 1806 1648 1824 1826
spec 853 700 854
subst 1805 1807 1649 1827 1828
refl 1802
law 1830
subst 1804 1796 1649 1829 1831
+ 1 1799
= 1800 1833
= 1798 1
* 93 1769
* 5 1836
* 108 1772
* 17 1838
= 1839 61
= 1838 1
* 1 815
* 5 817
= 1843 50
refl 1842
law 1845
subst 1844 815 393 846 1846
* 503 396
spec 912 396 913
* 310 396
* 136 416
= 1851 567
refl 1850
law 1853
subst 1852 310 503 918 1854
= 1 1851
spec 581 396 923
subst 1856 1850 1836 1857 1854
subst 1841 1850 1848 1855 1858
subst 1841 1848 1842 1849 1859
subst 1841 1842 661 1847 1860
refl 1837
law 1862
subst 1840 1836 661 1861 1863
spec 853 1769 854
subst 1835 1837 662 1864 1865
subst 1835 662 395 689 1866
refl 1797
law 1868
subst 1834 1795 395 1867 1869
subst 1801 1802 1657 1832 1870
+ 1772 1
* 396 1872
+ 1798 851
= 1873 1874
* 416 8
* 416 5
+ 1877 639
= 1876 1878
all 1879
spec 65 700 232
spec 1880 1769 1881
spec 1875 700 1882
subst 1794 1797 1657 1871 1883
refl 1791
law 1885
subst 1793 1785 1657 1884 1886
+ 1 1788
= 1789 1888
= 1787 1
* 1769 1769
* 1769 700
+ 1891 1892
* 1772 1772
* 1772 396
+ 1894 1895
= 1896 1
+ 1647 1892
+ 1665 1895
= 1899 1675
= 1895 1
* 396 700
* 1 1902
* 416 396
* 5 1904
= 1905 50
= 1904 1
* 5 389
* 17 1908
* 17 412
* 93 1910
= 1911 1
* 504 389
spec 557 389 563
* 60 389
* 137 412
= 1916 708
refl 1915
law 1918
subst 1917 60 504 571 1919
= 1 1916
spec 578 389 584
subst 1921 1915 1909 1922 1919
subst 1912 1915 1913 1920 1923
subst 1912 1913 394 1914 1924
* 108 700
* 17 1926
* 156 396
* 93 1928
= 1929 310
= 1928 1
* 5 255
* 17 289
= 1933 61
refl 1932
law 1935
subst 1934 255 389 729 1936
* 510 93
spec 610 93 611
* 136 93
* 254 108
= 1941 733
refl 1940
law 1943
subst 1942 136 510 616 1944
= 1 1941
spec 623 93 630
subst 1946 1940 1926 1947 1944
subst 1931 1940 1938 1945 1948
subst 1931 1938 1932 1939 1949
subst 1931 1932 1908 1937 1950
refl 1927
law 1952
subst 1930 1926 1908 1951 1953
spec 641 700 642
subst 1907 1927 1909 1954 1955
subst 1907 1909 394 1925 1956
refl 1903
law 1958
subst 1906 1902 394 1957 1959
* 1772 1
* 5 639
= 1961 1962
spec 76 396 670
spec 1963 700 1964
subst 1901 1903 395 1960 1965
refl 1898
law 1967
subst 1900 1892 395 1966 1968
+ 1 1895
= 1896 1970
= 1894 1
* 396 1769
* 1 1973
* 416 1772
* 5 1975
= 1976 50
= 1975 1
* 1 1644
* 17 1979
* 5 1662
* 93 1981
= 1982 1
* 677 1644
spec 703 1644 704
* 61 1644
* 141 1662
* 1 1662
= 1987 1988
refl 1986
law 1990
subst 1989 61 677 710 1991
= 1 1987
spec 560 1644 715
subst 1993 1986 1980 1994 1991
subst 1983 1986 1984 1992 1995
subst 1983 1984 1646 1985 1996
* 108 1769
* 17 1998
* 156 1772
* 93 2000
= 2001 310
= 2000 1
* 1 1808
* 156 416
* 5 2005
= 2006 50
= 2005 1
* 396 108
spec 641 108 642
* 157 156
= 2011 599
refl 1815
law 2013
subst 2012 140 396 602 2014
= 1 2011
* 157 1
* 156 310
= 2017 2018
spec 628 17 629
spec 2019 108 2020
subst 2016 1815 1808 2021 2014
subst 2008 1815 2009 2015 2022
subst 2008 2009 1644 2010 2023
refl 2004
law 2025
subst 2007 1808 1644 2024 2026
* 733 396
spec 738 396 739
* 279 396
* 166 416
= 2031 567
refl 2030
law 2033
subst 2032 279 733 744 2034
= 1 2031
spec 751 396 752
subst 2036 2030 1998 2037 2034
subst 2003 2030 2028 2035 2038
subst 2003 2028 2004 2029 2039
subst 2003 2004 1979 2027 2040
refl 1999
law 2042
subst 2002 1998 1979 2041 2043
spec 641 1769 642
subst 1978 1999 1980 2044 2045
subst 1978 1980 1646 1997 2046
refl 1974
law 2048
subst 1977 1973 1646 2047 2049
spec 1963 1769 1964
subst 1972 1974 1647 2050 2051
refl 1893
law 2053
subst 1971 1891 1647 2052 2054
subst 1897 1898 1776 1969 2055
* 1772 1872
+ 1894 1961
= 2057 2058
* 17 452
* 2060 8
* 2060 5
* 2060 1
+ 2062 2063
= 2061 2064
all 2065
spec 65 1769 232
spec 2066 1769 2067
spec 2059 700 2068
subst 1890 1893 1776 2056 2069
refl 1786
law 2071
subst 1889 1784 1776 2070 2072
subst 1790 1791 1777 1887 2073
* 1773 1
+ 1961 851
= 2075 2076
+ 2060 5
* 2078 1
+ 2063 50
= 2079 2080
all 2081
spec 71 1769 232
spec 2082 700 2083
spec 2077 1770 2084
subst 1775 1786 1777 2074 2085
subst 1775 1777 1659 1783 2086
* 1770 307
* 1773 176
= 2089 2075
= 176 1
+ 700 1769
+ 396 1
+ 1 396
= 2093 2094
spec 15 700 232
spec 2095 1769 2096
+ 700 306
+ 396 175
= 2099 2093
= 175 1
= 1877 1
* 17 733
* 93 735
= 2104 1
* 677 108
spec 703 108 704
* 61 108
* 141 156
= 2109 599
refl 2108
law 2111
subst 2110 61 677 710 2112
= 1 2109
spec 560 108 715
subst 2114 2108 2103 2115 2112
subst 2105 2108 2106 2113 2116
subst 2105 2106 1769 2107 2117
* 93 166
= 2119 310
refl 852
law 2121
subst 2120 279 733 744 2122
spec 641 1 642
subst 2102 852 2103 2123 2124
subst 2102 2103 1769 2118 2125
= 175 55
refl 306
law 2128
subst 2127 140 396 602 2129
subst 2101 851 1769 2126 2130
refl 2098
law 2132
subst 2100 306 1769 2131 2133
+ 1 175
= 176 2135
refl 307
law 2137
subst 2136 141 700 859 2138
subst 2091 2098 2092 2134 2139
subst 2091 2092 1770 2097 2140
refl 2088
law 2142
subst 2090 307 1770 2141 2143
* 1 176
= 178 2145
= 177 1
* 45 1770
* 45 1773
= 2149 1
* 45 1769
* 45 700
+ 2151 2152
* 45 1772
* 45 396
+ 2154 2155
= 2156 1
+ 1769 2152
+ 1772 2155
= 2159 1872
spec 47 700 232
refl 2158
law 2162
subst 2160 2152 700 2161 2163
+ 1 2155
= 2156 2165
spec 47 1769 232
refl 2153
law 2168
subst 2166 2151 1769 2167 2169
subst 2157 2158 1770 2164 2170
* 45 1872
+ 2154 46
= 2172 2173
* 45 8
+ 283 46
= 2175 2176
all 2177
spec 65 45 232
spec 2178 1769 2179
spec 2174 700 2180
subst 2150 2153 1770 2171 2181
= 177 46
refl 308
law 2184
subst 2183 307 1770 2141 2185
subst 2147 2148 1770 2182 2186
refl 309
law 2188
subst 2146 308 1770 2187 2189
subst 1768 2088 1771 2144 2190
subst 1768 1771 1659 2087 2191
refl 355
law 2193
subst 1767 309 1659 2192 2194
subst 1656 1761 1660 1766 2195
subst 1656 1660 1654 1760 2196
subst 1655 355 1654 2197 2194
+ 1647 1649
+ 2199 410
+ 1665 1645
+ 2201 426
= 2202 1
+ 1649 410
+ 1647 2204
+ 1645 426
+ 1665 2206
= 2207 1675
= 2206 1
+ 1649 409
+ 392 2210
+ 1645 425
+ 415 2212
= 2213 433
= 2212 1
+ 1649 408
+ 395 2216
+ 1645 424
+ 423 2218
= 2219 446
= 2218 1
+ 395 1696
+ 423 1698
= 2223 446
refl 2222
law 2225
subst 2224 1696 1650 1705 2226
+ 1645 446
= 2228 1725
spec 1716 395 1717
spec 2229 399 2230
subst 2221 2222 1651 2227 2231
refl 2217
law 2233
subst 2220 2216 1651 2232 2234
spec 2229 408 2230
subst 2215 2217 1652 2235 2236
refl 2211
law 2238
subst 2214 2210 1652 2237 2239
spec 1711 409 1718
subst 2209 2211 1653 2240 2241
refl 2205
law 2243
subst 2208 2204 1653 2242 2244
+ 2201 1
+ 1665 1701
= 2246 2247
spec 1756 1649 1757
spec 2248 410 2249
subst 2203 2205 1654 2245 2250
+ 2199 313
+ 2201 173
= 2253 2246
refl 2252
law 2255
subst 2254 313 410 1039 2256
= 1453 1043
= 1452 1
+ 1647 1493
+ 1665 1451
= 2261 1675
= 1451 1
* 1055 1182
* 1058 1184
= 2265 1
* 5 700
* 93 2267
* 108 397
= 2269 1
* 141 700
* 140 396
= 2272 1769
refl 2271
law 2274
subst 2273 141 700 859 2275
= 1 2272
spec 865 700 866
subst 2277 2271 2268 2278 2275
subst 2270 2271 1796 2276 2279
subst 2270 1796 1807 1828 2280
subst 2270 1807 1649 1827 2281
* 93 1182
* 93 2283
* 108 1184
* 108 2285
= 2286 279
= 2285 1
* 5 141
= 1320 61
refl 2289
law 2291
subst 2290 141 700 859 2292
* 700 5
spec 853 5 854
* 141 5
= 282 677
refl 2296
law 2298
subst 2297 141 700 859 2299
= 1 282
spec 865 5 866
subst 2301 2296 2283 2302 2299
subst 2288 2296 2294 2300 2303
subst 2288 2294 2289 2295 2304
subst 2288 2289 2267 2293 2305
refl 2284
law 2307
subst 2287 2283 2267 2306 2308
spec 1136 1182 1137
subst 2266 2284 2268 2309 2310
subst 2266 2268 1649 2282 2311
* 1055 284
* 1058 164
= 2314 1134
refl 2313
law 2316
subst 2315 284 1182 1310 2317
= 1451 1314
refl 1493
law 2320
subst 2319 278 1055 1170 2321
subst 2263 2313 2264 2318 2322
subst 2263 2264 1649 2312 2323
refl 2260
law 2325
subst 2262 1493 1649 2324 2326
+ 1 1451
= 1452 2328
= 1450 1
* 397 1056
* 417 1059
= 2332 1
* 1 1979
* 17 2334
* 5 1981
* 93 2336
= 2337 1
* 1 1980
* 5 1982
= 2340 50
refl 2339
law 2342
subst 2341 1980 1646 1997 2343
* 677 1979
spec 703 1979 704
* 61 1979
* 141 1981
* 1 1981
= 2348 2349
refl 2347
law 2351
subst 2350 61 677 710 2352
= 1 2348
spec 560 1979 715
subst 2354 2347 2335 2355 2352
subst 2338 2347 2345 2353 2356
subst 2338 2345 2339 2346 2357
subst 2338 2339 1647 2344 2358
* 396 1056
* 17 2360
* 416 1059
* 93 2362
= 2363 310
= 2362 1
* 1 1058
* 1 2366
* 17 2367
* 5 1661
* 5 2369
* 93 2370
= 2371 1
* 17 2366
* 1 2373
* 93 2369
* 5 2375
= 2376 50
= 2375 1
* 677 1058
spec 703 1058 704
* 61 1058
* 141 1661
* 1 1661
= 2382 2383
refl 2381
law 2385
subst 2384 61 677 710 2386
= 1 2382
spec 560 1058 715
subst 2388 2381 2373 2389 2386
subst 2378 2381 2379 2387 2390
subst 2378 2379 1979 2380 2391
refl 2374
law 2393
subst 2377 2373 1979 2392 2394
* 677 2366
spec 703 2366 704
* 61 2366
* 141 2369
* 1 2369
= 2399 2400
refl 2398
law 2402
subst 2401 61 677 710 2403
= 1 2399
spec 560 2366 715
subst 2405 2398 2368 2406 2403
subst 2372 2398 2396 2404 2407
subst 2372 2396 2374 2397 2408
subst 2372 2374 2334 2395 2409
* 108 1056
* 17 2411
* 156 1059
* 93 2413
= 2414 310
= 2413 1
* 108 733
* 1 2417
* 156 735
* 5 2419
= 2420 50
= 2419 1
* 733 108
spec 738 108 739
* 279 108
* 166 156
= 2426 599
refl 2425
law 2428
subst 2427 279 733 744 2429
= 1 2426
spec 751 108 752
subst 2431 2425 2417 2432 2429
subst 2422 2425 2423 2430 2433
subst 2422 2423 2366 2424 2434
refl 2418
law 2436
subst 2421 2417 2366 2435 2437
* 733 733
spec 738 733 739
* 279 733
* 166 735
= 2442 1120
refl 2441
law 2444
subst 2443 279 733 744 2445
= 1 2442
spec 751 733 752
subst 2447 2441 2411 2448 2445
subst 2416 2441 2439 2446 2449
subst 2416 2439 2418 2440 2450
subst 2416 2418 2367 2438 2451
refl 2412
law 2453
subst 2415 2411 2367 2452 2454
spec 641 1056 642
subst 2365 2412 2368 2455 2456
subst 2365 2368 2334 2410 2457
refl 2361
law 2459
subst 2364 2360 2334 2458 2460
spec 1298 1056 1299
subst 2333 2361 2335 2461 2462
subst 2333 2335 1647 2359 2463
* 397 280
* 417 167
= 2466 1296
refl 2465
law 2468
subst 2467 280 1056 1160 2469
= 1450 1164
refl 1492
law 2472
subst 2471 282 397 1332 2473
subst 2330 2465 2331 2470 2474
subst 2330 2331 1647 2464 2475
refl 1494
law 2477
subst 2329 1492 1647 2476 2478
subst 2259 2260 2199 2327 2479
refl 1495
law 2481
subst 2258 1494 2199 2480 2482
subst 1640 2252 2200 2257 2483
subst 1640 2200 1654 2251 2484
subst 1640 1654 355 2198 2485
mp 1639 1643 2486
mp 1458 1638 2487
mp 323 1449 2488
mp 252 316 2489
intro 2490
intro 2491
gen 2492
gen 2493
gen 2494
gen 2495
gen 2496
mp 225 242 2497
intro 2498
+ 1451 1450
+ 178 2500
+ 2501 1
+ 173 2500
= 2502 2503
imp 2504 80
all 2505
imp 2506 80
+ 266 1
= 2508 259
imp 2509 80
all 2510
imp 2511 80
+ 265 1
= 2513 258
imp 2514 80
all 2515
imp 2516 80
imp 2512 2517
+ 1493 1492
* 361 93
+ 261 2520
* 45 2521
* 2522 2521
+ 2523 5
+ 2524 1
= 2525 18
imp 2526 80
all 2527
imp 2528 80
+ 2523 1
= 2530 17
imp 2531 80
all 2532
imp 2533 80
imp 2529 2534
all 2535
spec 134 309 232
spec 2536 313 2537
spec 2518 2519 2538
+ 1452 178
+ 2540 1
= 2541 2503
imp 2542 80
all 2543
imp 2544 80
= 2502 2540
imp 2546 80
all 2547
imp 2548 80
+ 1464 1463
+ 265 2550
+ 2551 1
+ 1465 265
= 2552 2553
imp 2554 80
all 2555
imp 2556 80
+ 2553 1
= 2558 5
imp 2559 80
all 2560
imp 2561 80
= 2552 5
imp 2563 80
all 2564
imp 2565 80
imp 2562 2566
imp 2557 2567
+ 313 2519
+ 1526 1525
+ 2523 2570
+ 2571 1
= 2572 17
imp 2573 80
all 2574
imp 2575 80
= 2572 5
imp 2577 80
all 2578
imp 2579 80
imp 89 2580
imp 2576 2581
all 2582
+ 1494 309
+ 309 2519
spec 106 2585 232
spec 2583 2584 2586
spec 2568 2569 2587
= 2585 2584
= 2501 1
imp 2590 2566
spec 91 2585 232
spec 2591 2584 2592
+ 1649 1649
+ 395 2594
+ 395 2595
+ 1647 2596
+ 1647 2597
= 1 2540
= 2540 1
+ 2199 1659
+ 2201 1668
= 2602 1
+ 1649 1659
+ 1647 2604
+ 1645 1668
+ 1665 2606
= 2607 1675
= 2606 1
+ 1649 1658
+ 1647 2610
+ 1645 1667
+ 1665 2612
= 2613 1675
= 2612 1
+ 1649 1657
+ 395 2616
+ 1645 1666
+ 423 2618
= 2619 446
spec 2229 1649 2230
refl 2617
law 2622
subst 2620 2616 2595 2621 2623
spec 2229 1657 2230
subst 2615 2617 2596 2624 2625
refl 2611
law 2627
subst 2614 2610 2596 2626 2628
+ 1645 1675
= 2630 2247
spec 1716 1647 1717
spec 2631 1658 2632
subst 2609 2611 2597 2629 2633
refl 2605
law 2635
subst 2608 2604 2597 2634 2636
spec 2248 1659 2249
subst 2603 2605 2598 2637 2638
+ 2199 309
+ 2201 178
= 2641 2246
refl 2640
law 2643
subst 2642 309 1659 2192 2644
+ 1 178
= 2540 2646
refl 2584
law 2648
subst 2647 1494 2199 2480 2649
subst 2600 2640 2601 2645 2650
subst 2600 2601 2598 2639 2651
subst 2599 2584 2598 2652 2649
+ 1659 2199
+ 1668 2201
= 2655 1
+ 1658 2199
+ 1647 2657
+ 1667 2201
+ 1665 2659
= 2660 1675
= 2659 1
+ 1647 2595
+ 395 2663
+ 423 1675
= 2665 1780
spec 1369 1647 1370
spec 2666 2595 2667
+ 1657 2199
+ 395 2669
+ 1666 2201
+ 423 2671
= 2672 446
= 2671 1
+ 1647 2594
+ 395 2675
spec 2666 2594 2667
+ 1649 2199
+ 395 2678
+ 1645 2201
+ 423 2680
= 2681 446
spec 2631 1649 2632
refl 2679
law 2684
subst 2682 2678 2675 2683 2685
spec 1726 2199 1727
subst 2674 2679 2676 2686 2687
subst 2674 2676 2663 2677 2688
refl 2670
law 2690
subst 2673 2669 2663 2689 2691
spec 1736 2199 1737
subst 2662 2670 2664 2692 2693
subst 2662 2664 2597 2668 2694
refl 2658
law 2696
subst 2661 2657 2597 2695 2697
spec 1746 2199 1758
subst 2656 2658 2598 2698 2699
+ 1659 2519
+ 1668 2500
= 2702 1744
= 2500 1
+ 1649 1647
spec 1703 1647 1704
+ 1649 1492
+ 1645 1450
= 2708 1701
refl 2707
law 2710
subst 2709 1492 1647 2476 2711
+ 1 1450
= 2500 2713
refl 2519
law 2715
subst 2714 1493 1649 2324 2716
subst 2704 2707 2705 2712 2717
subst 2704 2705 2199 2706 2718
refl 2701
law 2720
subst 2703 2519 2199 2719 2721
+ 1 2500
= 2501 2723
refl 2585
law 2725
subst 2724 309 1659 2192 2726
subst 2590 2701 2654 2722 2727
subst 2590 2654 2598 2700 2728
subst 2590 2598 2584 2653 2729
mp 2589 2593 2730
mp 2549 2588 2731
+ 317 178
+ 2733 1
= 2734 2503
imp 2735 80
all 2736
imp 2737 80
= 2541 2733
imp 2739 80
all 2740
imp 2741 80
+ 338 265
= 2558 2743
imp 2744 80
all 2745
imp 2746 80
+ 2743 1
= 2748 5
imp 2749 80
all 2750
imp 2751 80
imp 2752 2562
imp 2747 2753
+ 1527 2523
+ 2755 1
= 2756 17
imp 2757 80
all 2758
imp 2759 80
= 2756 5
imp 2761 80
all 2762
imp 2763 80
imp 89 2764
imp 2760 2765
all 2766
+ 378 309
spec 106 2584 232
spec 2767 2768 2769
spec 2754 2569 2770
= 195 178
imp 2772 80
all 2773
imp 2774 80
+ 1452 1
= 2776 317
imp 2777 80
all 2778
imp 2779 80
+ 1465 1
= 2781 338
imp 2782 80
all 2783
imp 2784 80
= 2513 5
imp 2786 80
all 2787
imp 2788 80
+ 338 5
= 2558 2790
imp 2791 80
all 2792
imp 2793 80
imp 2789 2794
imp 2785 2795
+ 1527 1
= 2797 1478
imp 2798 80
all 2799
imp 2800 80
+ 1527 17
+ 2802 1
+ 1478 5
= 2803 2804
imp 2805 80
all 2806
imp 2807 80
imp 89 2808
imp 2801 2809
all 2810
* 1544 1549
* 1547 329
+ 2812 2813
+ 2814 1
= 2815 93
imp 2816 80
all 2817
imp 2818 80
+ 2814 17
+ 2820 1
= 2821 116
imp 2822 80
all 2823
imp 2824 80
imp 89 2825
imp 2819 2826
all 2827
all 2828
spec 125 1494 232
spec 2829 378 2830
spec 2811 309 2831
spec 2796 309 2832
+ 278 1
= 2834 5
imp 2835 80
all 2836
imp 2837 80
+ 1581 1464
+ 2839 1
+ 334 1584
= 2840 2841
imp 2842 80
all 2843
imp 2844 80
imp 2838 2845
imp 1575 2846
spec 1610 284 1630
spec 2847 280 2848
mp 211 2849 232
mp 171 2850 232
mp 2780 2833 2851
spec 83 309 232
mp 2775 2852 2853
mp 2742 2771 2854
= 2768 2569
= 2733 1
imp 2857 2752
spec 91 2768 232
spec 2858 2569 2859
= 1 2503
= 2503 1
+ 410 2199
+ 426 2201
= 2864 1
+ 1647 1652
+ 392 2866
+ 415 1675
+ 1665 433
= 2868 2869
+ 486 1
+ 5 2871
= 489 2872
all 2873
spec 34 392 232
spec 2874 1647 2875
spec 2870 1652 2876
+ 409 2199
+ 392 2878
+ 425 2201
+ 415 2880
= 2881 433
= 2880 1
+ 1647 1651
+ 395 2884
spec 2666 1651 2667
+ 408 2199
+ 395 2887
+ 424 2201
+ 423 2889
= 2890 446
= 2889 1
+ 1647 1650
+ 395 2893
spec 2666 1650 2667
+ 399 2199
+ 395 2896
+ 419 2201
+ 423 2898
= 2899 446
+ 419 1675
+ 1665 449
= 2901 2902
spec 460 1647 461
spec 2903 1649 2904
refl 2897
law 2906
subst 2900 2896 2893 2905 2907
spec 1392 2199 1398
subst 2892 2897 2894 2908 2909
subst 2892 2894 2884 2895 2910
refl 2888
law 2912
subst 2891 2887 2884 2911 2913
spec 1407 2199 1408
subst 2883 2888 2885 2914 2915
subst 2883 2885 2866 2886 2916
refl 2879
law 2918
subst 2882 2878 2866 2917 2919
spec 1417 2199 1418
subst 2865 2879 2867 2920 2921
subst 2865 2867 1654 2877 2922
+ 410 2519
+ 426 2500
= 2925 1415
refl 2924
law 2927
subst 2926 2519 2199 2719 2928
= 2503 2723
refl 2569
law 2931
subst 2930 313 410 1039 2932
subst 2862 2924 2863 2929 2933
subst 2862 2863 1654 2923 2934
subst 2861 2569 1654 2935 2932
+ 407 1659
+ 420 1668
= 2938 1
+ 399 1659
+ 392 2940
+ 419 1668
+ 415 2942
= 2943 433
= 2942 1
+ 399 1658
+ 1647 2946
+ 419 1667
+ 1665 2948
= 2949 1675
= 2948 1
+ 399 1657
+ 395 2952
+ 419 1666
+ 423 2954
= 2955 446
spec 451 1649 462
refl 2953
law 2958
subst 2956 2952 1651 2957 2959
spec 451 1657 462
subst 2951 2953 1652 2960 2961
refl 2947
law 2963
subst 2950 2946 1652 2962 2964
spec 2903 1658 2904
subst 2945 2947 2866 2965 2966
refl 2941
law 2968
subst 2944 2940 2866 2967 2969
spec 482 1659 493
subst 2939 2941 2867 2970 2971
subst 2939 2867 1654 2877 2972
+ 407 309
+ 420 178
= 2975 481
refl 2974
law 2977
subst 2976 309 1659 2192 2978
= 2733 2646
refl 2768
law 2981
subst 2980 378 407 1342 2982
subst 2857 2974 2937 2979 2983
subst 2857 2937 1654 2973 2984
subst 2857 1654 2569 2936 2985
mp 2856 2860 2986
mp 2738 2855 2987
mp 2545 2732 2988
mp 2507 2539 2989
intro 2990
intro 2991
gen 2992
gen 2993
gen 2994
gen 2995
gen 2996
mp 218 2499 2997
intro 2998
+ 2500 178
+ 3000 1
= 3001 2503
imp 3002 80
all 3003
imp 3004 80
= 2502 3000
imp 3006 80
all 3007
imp 3008 80
+ 2550 265
= 2552 3010
imp 3011 80
all 3012
imp 3013 80
+ 3010 1
= 3015 5
imp 3016 80
all 3017
imp 3018 80
imp 3019 2566
imp 3014 3020
+ 2519 309
spec 2583 3022 2586
spec 3021 2569 3023
= 2585 3022
spec 2591 3022 2592
= 1 3000
= 3000 1
= 3000 2646
refl 3022
law 3030
subst 3029 2519 2199 2719 3031
subst 3028 2640 2601 2645 3032
subst 3028 2601 2598 2639 3033
subst 3027 3022 2598 3034 3031
subst 2590 2598 3022 3035 2729
mp 3025 3026 3036
mp 3009 3024 3037
+ 245 178
+ 3039 1
= 3040 2503
imp 3041 80
all 3042
imp 3043 80
= 3001 3039
imp 3045 80
all 3046
imp 3047 80
+ 335 265
= 3015 3049
imp 3050 80
all 3051
imp 3052 80
+ 3049 1
= 3054 5
imp 3055 80
all 3056
imp 3057 80
imp 3058 3019
imp 3053 3059
+ 2570 2523
+ 3061 1
= 3062 17
imp 3063 80
all 3064
imp 3065 80
= 3062 5
imp 3067 80
all 3068
imp 3069 80
imp 89 3070
imp 3066 3071
all 3072
+ 286 309
spec 106 3022 232
spec 3073 3074 3075
spec 3060 2569 3076
+ 2500 1
= 3078 245
imp 3079 80
all 3080
imp 3081 80
+ 2550 1
= 3083 335
imp 3084 80
all 3085
imp 3086 80
+ 335 5
= 3015 3088
imp 3089 80
all 3090
imp 3091 80
imp 2789 3092
imp 3087 3093
+ 2570 1
= 3095 364
imp 3096 80
all 3097
imp 3098 80
+ 2570 17
+ 3100 1
+ 364 5
= 3101 3102
imp 3103 80
all 3104
imp 3105 80
imp 89 3106
imp 3099 3107
all 3108
+ 2813 2812
+ 3110 1
= 3111 93
imp 3112 80
all 3113
imp 3114 80
+ 3110 17
+ 3116 1
= 3117 116
imp 3118 80
all 3119
imp 3120 80
imp 89 3121
imp 3115 3122
all 3123
all 3124
spec 125 2519 232
spec 3125 286 3126
spec 3109 309 3127
spec 3094 309 3128
+ 329 1
= 3130 333
imp 3131 80
all 3132
imp 3133 80
+ 1584 1463
+ 3135 1
+ 332 1581
= 3136 3137
imp 3138 80
all 3139
imp 3140 80
imp 1580 3141
imp 3134 3142
+ 357 1
= 3144 362
imp 3145 80
all 3146
imp 3147 80
+ 1602 1601
+ 3149 1
+ 1598 1597
= 3150 3151
imp 3152 80
all 3153
imp 3154 80
imp 89 3155
imp 3148 3156
all 3157
+ 1547 1
= 3159 93
imp 3160 80
all 3161
imp 3162 80
* 1547 5
+ 3164 137
+ 3165 1
* 1547 17
+ 3167 141
= 3166 3168
imp 3169 80
all 3170
imp 3171 80
imp 89 3172
imp 3163 3173
all 3174
all 3175
spec 151 278 232
spec 3176 282 3177
spec 3158 280 3178
spec 3143 284 3179
mp 162 3180 232
mp 194 3181 232
mp 3082 3129 3182
mp 2775 3183 2853
mp 3048 3077 3184
= 3074 2569
= 3039 1
imp 3187 3058
spec 91 3074 232
spec 3188 2569 3189
= 3039 2646
refl 3074
law 3192
subst 3191 286 407 1436 3193
subst 3187 2974 2937 2979 3194
subst 3187 2937 1654 2973 3195
subst 3187 1654 2569 2936 3196
mp 3186 3190 3197
mp 3044 3185 3198
mp 3005 3038 3199
mp 2507 2539 3200
intro 3201
intro 3202
gen 3203
gen 3204
gen 3205
gen 3206
gen 3207
mp 206 2999 3208
intro 3209
+ 245 173
+ 3211 1
= 3212 248
imp 3213 80
all 3214
imp 3215 80
= 247 3211
imp 3217 80
all 3218
imp 3219 80
+ 335 258
= 337 3221
imp 3222 80
all 3223
imp 3224 80
+ 3221 1
= 3226 5
imp 3227 80
all 3228
imp 3229 80
imp 3230 352
imp 3225 3231
+ 286 313
spec 377 3233 381
spec 3232 355 3234
= 380 3233
spec 386 3233 387
= 1 3211
= 3211 1
= 3211 1043
refl 3233
law 3241
subst 3240 286 407 1436 3242
subst 3239 496 411 1042 3243
subst 3239 411 404 495 3244
subst 3238 3233 404 3245 3242
subst 385 404 3233 3246 1446
mp 3236 3237 3247
mp 3220 3235 3248
+ 2500 173
+ 3250 1
= 3251 248
imp 3252 80
all 3253
imp 3254 80
= 3212 3250
imp 3256 80
all 3257
imp 3258 80
+ 2550 258
= 3226 3260
imp 3261 80
all 3262
imp 3263 80
+ 3260 1
= 3265 5
imp 3266 80
all 3267
imp 3268 80
imp 3269 3230
imp 3264 3270
+ 364 292
+ 3272 1
= 3273 17
imp 3274 80
all 3275
imp 3276 80
= 3273 5
imp 3278 80
all 3279
imp 3280 80
imp 89 3281
imp 3277 3282
all 3283
+ 2519 313
spec 106 3233 232
spec 3284 3285 3286
spec 3271 355 3287
+ 245 1
= 3289 2500
imp 3290 80
all 3291
imp 3292 80
+ 335 1
= 3294 2550
imp 3295 80
all 3296
imp 3297 80
+ 2550 5
= 3226 3299
imp 3300 80
all 3301
imp 3302 80
imp 1516 3303
imp 3298 3304
+ 364 1
= 3306 2570
imp 3307 80
all 3308
imp 3309 80
+ 364 17
+ 3311 1
+ 2570 5
= 3312 3313
imp 3314 80
all 3315
imp 3316 80
imp 89 3317
imp 3310 3318
all 3319
+ 1550 1545
+ 3321 1
= 3322 93
imp 3323 80
all 3324
imp 3325 80
+ 3321 17
+ 3327 1
= 3328 116
imp 3329 80
all 3330
imp 3331 80
imp 89 3332
imp 3326 3333
all 3334
all 3335
spec 125 286 232
spec 3336 2519 3337
spec 3320 313 3338
spec 3305 313 3339
+ 1584 334
+ 3341 1
+ 1464 1581
= 3342 3343
imp 3344 80
all 3345
imp 3346 80
imp 2838 3347
imp 3134 3348
spec 3158 284 3178
spec 3349 280 3350
mp 162 3351 232
mp 171 3352 232
mp 3293 3340 3353
mp 1502 3354 1636
mp 3259 3288 3355
= 3285 355
= 3250 1
imp 3358 3269
spec 91 3285 232
spec 3359 355 3360
= 3250 1043
refl 3285
law 3363
subst 3362 2519 2199 2719 3364
subst 3358 2252 2200 2257 3365
subst 3358 2200 1654 2251 3366
subst 3358 1654 355 2198 3367
mp 3357 3361 3368
mp 3255 3356 3369
mp 3216 3249 3370
mp 252 316 3371
intro 3372
intro 3373
gen 3374
gen 3375
gen 3376
gen 3377
gen 3378
mp 189 3210 3379
intro 3380
+ 256 1
+ 157 140
= 3382 3383
imp 3384 80
all 3385
imp 3386 80
+ 290 1
+ 261 157
= 3388 3389
imp 3390 80
all 3391
imp 3392 80
+ 256 50
= 3394 3383
spec 3391 50 232
+ 288 733
+ 3397 60
+ 261 503
= 3398 3399
+ 156 5
= 1 156
+ 253 17
= 1 3403
refl 3401
law 3405
subst 3404 3401 108 232 3406
refl 108
law 3408
subst 3402 108 3401 3407 3409
* 3403 108
+ 1022 3411
+ 3412 60
* 3403 1
+ 261 3414
= 3413 3415
= 1 93
+ 108 5
= 1 3418
refl 94
law 3420
subst 3419 94 17 232 3421
refl 17
law 3423
subst 3417 17 94 3422 3424
* 253 3418
+ 3426 3411
+ 3427 60
= 3428 1
+ 416 416
+ 700 3430
+ 599 3431
+ 55 3432
* 3401 94
+ 157 3434
* 3403 3418
+ 261 3436
= 1 3437
= 3437 1
+ 700 416
+ 599 3440
+ 55 3441
+ 416 3442
* 5 253
+ 396 452
+ 3444 3445
+ 504 3446
+ 452 3447
= 3448 1
+ 416 3441
+ 55 3450
+ 452 3446
+ 504 3452
+ 504 1
= 3453 3454
= 3452 1
+ 416 3440
+ 599 3457
+ 452 3445
+ 3444 3459
+ 3444 1
= 3460 3461
+ 452 2093
+ 452 1
+ 396 3464
= 3463 3465
* 156 287
+ 3467 8
+ 3467 1
+ 5 3469
= 3468 3470
all 3471
spec 34 416 232
spec 3472 700 3473
spec 3466 416 3474
refl 3458
law 3476
subst 3462 3457 3431 3475 3477
+ 452 3461
+ 3444 3464
= 3479 3480
spec 3472 599 3473
spec 3481 3440 3482
subst 3456 3458 3432 3478 3483
refl 3451
law 3485
subst 3455 3450 3432 3484 3486
+ 452 3454
+ 504 3464
= 3488 3489
spec 3472 55 3473
spec 3490 3441 3491
subst 3449 3451 3433 3487 3492
+ 416 3434
+ 452 3436
= 3495 3464
= 3436 1
+ 5 156
+ 1 93
* 3498 3499
+ 17 253
+ 5 108
* 3501 3502
= 3503 1
+ 55 700
+ 599 416
+ 3505 3506
+ 504 396
+ 3444 452
+ 3508 3509
= 3510 1
+ 700 3506
+ 55 3512
+ 396 3509
+ 504 3514
= 3515 3454
+ 396 3461
+ 3444 2093
= 3517 3518
+ 416 8
+ 416 1
+ 5 3521
= 3520 3522
all 3523
spec 34 700 232
spec 3524 599 3525
spec 3519 416 3526
refl 3513
law 3528
subst 3516 3512 3441 3527 3529
+ 3508 1
+ 504 2093
= 3531 3532
+ 511 5
+ 3534 1
+ 511 8
= 3535 3536
all 3537
spec 23 55 232
spec 3538 700 3539
spec 3533 3506 3540
subst 3511 3513 3442 3530 3541
* 5 3499
* 156 3499
+ 3543 3544
* 17 3502
* 253 3502
+ 3546 3547
= 3548 1
+ 3505 3544
+ 3508 3547
= 3551 3531
= 3547 1
+ 598 157
+ 624 261
= 3555 1
+ 599 157
+ 3444 261
= 3558 3461
* 1 253
= 1022 3560
spec 57 156 232
spec 3561 93 3562
refl 3557
law 3564
subst 3559 157 416 3563 3565
+ 1 261
= 3555 3567
spec 3561 1 3562
refl 3554
law 3570
subst 3568 598 599 3569 3571
subst 3556 3557 3506 3566 3572
* 287 8
* 287 5
* 287 1
+ 3575 3576
= 3574 3577
all 3578
spec 65 156 232
spec 3579 1 3580
spec 1024 93 3581
subst 3553 3554 3506 3573 3582
refl 3550
law 3584
subst 3552 3544 3506 3583 3585
+ 1 3547
= 3548 3587
= 3546 1
+ 50 700
+ 60 396
= 3591 2094
refl 3590
law 3593
subst 3592 50 55 680 3594
* 93 8
+ 141 310
= 3596 3597
all 3598
spec 65 5 232
spec 3599 1 3600
spec 63 93 3601
subst 3589 3590 3505 3595 3602
refl 3545
law 3604
subst 3588 3543 3505 3603 3605
subst 3549 3550 3507 3586 3606
* 3501 1
+ 61 1022
= 3608 3609
* 116 1
+ 310 50
= 3611 3612
all 3613
spec 71 5 232
spec 3614 156 3615
spec 3610 3499 3616
subst 3504 3545 3507 3607 3617
subst 3504 3507 3442 3542 3618
* 3498 94
* 3501 3418
= 3621 3608
+ 1 108
= 109 3623
spec 15 93 232
spec 3624 1 3625
refl 3620
law 3627
subst 3622 94 3499 3626 3628
* 1 3418
= 3436 3630
+ 253 1
+ 1 253
= 3632 3633
spec 15 156 232
spec 3634 5 3635
refl 3434
law 3637
subst 3631 3401 3498 3636 3638
subst 3497 3620 3500 3629 3639
subst 3497 3500 3442 3619 3640
refl 3494
law 3642
subst 3496 3434 3442 3641 3643
+ 1 3436
= 3437 3645
refl 3435
law 3647
subst 3646 157 416 3563 3648
subst 3439 3494 3443 3644 3649
subst 3439 3443 3433 3493 3650
subst 3438 3435 3433 3651 3648
+ 3432 55
+ 452 452
+ 396 3654
+ 3444 3655
+ 3656 504
= 3657 1
+ 55 3431
+ 599 3659
+ 3444 3454
+ 504 3461
= 3661 3662
* 17 287
+ 3664 8
+ 3664 1
+ 5 3666
= 3665 3667
all 3668
spec 34 599 232
spec 3669 55 3670
spec 3663 3431 3671
+ 3431 55
+ 599 3673
+ 3655 504
+ 3444 3675
= 3676 3461
= 3675 1
+ 55 3430
+ 700 3679
+ 396 3454
= 3681 3532
spec 3524 55 3525
spec 3682 3430 3683
+ 3430 55
+ 700 3685
+ 3654 504
+ 396 3687
= 3688 2093
= 3687 1
+ 55 416
+ 416 3691
spec 3490 416 3491
+ 416 55
+ 416 3694
+ 452 504
+ 452 3696
= 3697 3464
+ 1 452
= 3464 3699
spec 15 416 232
spec 3700 55 3701
refl 3695
law 3703
subst 3698 3694 3691 3702 3704
+ 3654 1
+ 452 3464
= 3706 3707
+ 3467 5
+ 3709 1
= 3710 3468
all 3711
spec 23 416 232
spec 3712 416 3713
spec 3708 55 3714
subst 3690 3695 3692 3705 3715
subst 3690 3692 3679 3693 3716
refl 3686
law 3718
subst 3689 3685 3679 3717 3719
+ 3655 1
+ 396 3706
= 3721 3722
+ 416 5
+ 3724 1
= 3725 3520
all 3726
spec 23 700 232
spec 3727 3430 3728
spec 3723 55 3729
subst 3678 3686 3680 3720 3730
subst 3678 3680 3659 3684 3731
refl 3674
law 3733
subst 3677 3673 3659 3732 3734
+ 3656 1
+ 3444 3721
= 3736 3737
+ 3664 5
+ 3739 1
= 3740 3665
all 3741
spec 23 599 232
spec 3742 3431 3743
spec 3738 55 3744
subst 3658 3674 3660 3735 3745
subst 3658 3660 3433 3672 3746
+ 3432 50
+ 3656 60
= 3749 3736
refl 3748
law 3751
subst 3750 50 55 680 3752
+ 1 60
= 3428 3754
* 156 94
* 3401 93
+ 3756 3757
= 3427 1
+ 3506 3440
+ 3509 3445
= 3761 1
+ 3509 1
= 3763 3480
spec 3742 416 3743
spec 3764 3440 3765
subst 3762 3458 3432 3478 3766
+ 3506 3757
+ 3509 3411
= 3769 3763
= 3411 1
* 3498 93
* 3501 108
= 3773 1
+ 700 157
+ 396 261
= 3776 2093
refl 3775
law 3778
subst 3777 157 416 3563 3779
spec 3610 93 3616
subst 3774 3775 3440 3780 3781
= 3411 733
refl 3757
law 3784
subst 3783 3401 3498 3636 3785
subst 3771 3772 3440 3782 3786
refl 3768
law 3788
subst 3770 3757 3440 3787 3789
+ 1 3411
= 3427 3791
= 3426 1
= 3426 1022
refl 3756
law 3795
subst 3794 94 3499 3626 3796
subst 3793 3544 3506 3583 3797
refl 3758
law 3799
subst 3792 3756 3506 3798 3800
subst 3759 3768 3760 3790 3801
subst 3759 3760 3432 3767 3802
+ 3758 50
refl 3804
law 3805
subst 3755 3758 3432 3803 3806
subst 3429 3748 3653 3753 3807
subst 3429 3653 3433 3747 3808
subst 3429 3433 3435 3652 3809
subst 3416 94 17 3425 3810
subst 3400 3401 108 3410 3811
mp 3395 3396 3812
intro 3813
mp 3393 232 3814
intro 3815
gen 3816
mp 97 232 3817
intro 3818
dne 3819
mp 3387 232 3820
intro 3821
gen 3822
mp 112 232 3823
intro 3824
dne 3825
intro 3826
intro 3827
gen 3828
gen 3829
gen 3830
gen 3831
mp 152 3381 3832
intro 3833
spec 111 1 232
+ 94 5
= 3836 18
+ 3418 1
= 3838 94
= 3418 93
imp 3839 3840
+ 156 17
+ 3842 1
= 3843 8
= 3842 5
imp 3844 3845
all 3846
spec 40 94 232
spec 3847 17 3848
spec 3841 5 3849
+ 3418 17
= 3851 1
+ 5 93
+ 1 3853
+ 114 5
= 1 3855
= 3855 1
+ 3853 1
+ 17 108
+ 3859 5
= 3860 1
+ 5 3499
+ 93 8
+ 5 94
= 3863 3864
all 3865
spec 34 5 232
spec 3866 1 3867
spec 32 93 3868
+ 17 3418
= 3870 25
refl 3864
law 3872
subst 3871 94 3499 3626 3873
+ 3859 1
+ 17 109
= 3875 3876
= 127 3863
all 3878
spec 23 5 232
spec 3879 93 3880
spec 3877 1 3881
subst 3861 3864 3862 3874 3882
subst 3861 3862 3854 3869 3883
= 3855 13
spec 3624 5 3625
refl 127
law 3887
subst 3885 116 3853 3886 3888
subst 3857 3858 3854 3884 3889
subst 3856 127 3854 3890 3888
+ 3499 5
+ 3502 17
= 3893 1
+ 1 116
+ 5 114
= 3896 8
refl 3895
law 3898
subst 3897 116 3853 3886 3899
+ 3502 1
+ 5 109
= 3901 3902
spec 23 1 232
spec 22 93 3904
spec 3903 5 3905
subst 3894 3895 3854 3900 3906
+ 1 17
= 3851 3908
refl 3836
law 3910
subst 3909 94 3499 3626 3911
subst 3852 3892 3854 3907 3912
subst 3852 3854 127 3891 3913
subst 3852 127 18 232 3914
mp 3837 3850 3915
mp 95 3835 3916
intro 3917
mp 113 232 3918
intro 3919
gen 3920
mp 130 232 3921
intro 3922
dne 3923
intro 3924
gen 3925
gen 3926
gen 3927
mp 135 3834 3928
intro 3929
+ 156 93
+ 3931 1
= 3932 114
imp 3933 80
all 3934
imp 3935 80
+ 253 108
+ 3937 1
= 3938 3931
imp 3939 80
all 3940
imp 3941 80
+ 3931 8
= 3943 114
spec 3940 8 232
+ 3937 18
= 3946 3499
+ 3403 1
= 3946 3948
= 3946 1
+ 93 156
+ 5 3951
+ 1 3952
+ 3401 94
+ 3403 3418
= 1 3955
= 3955 1
+ 3498 3499
+ 3501 3502
= 3959 1
+ 1 3951
+ 5 3961
spec 32 3951 3868
+ 156 3499
+ 5 3964
+ 253 3502
+ 17 3966
= 3967 25
= 3966 1
+ 1 3931
+ 5 3937
= 3971 8
spec 3634 93 3635
refl 3970
law 3974
subst 3972 3931 3951 3973 3975
+ 253 8
+ 5 3632
= 3977 3978
+ 287 8
+ 287 1
+ 5 3981
= 3980 3982
all 3983
spec 34 156 232
spec 3984 1 3985
spec 3979 93 3986
subst 3969 3970 3961 3976 3987
refl 3965
law 3989
subst 3968 3964 3961 3988 3990
+ 3501 1
+ 17 3632
= 3992 3993
spec 3879 156 3880
spec 3994 3499 3995
subst 3960 3965 3962 3991 3996
subst 3960 3962 3953 3963 3997
+ 3498 94
+ 3501 3418
= 4000 3992
refl 3999
law 4002
subst 4001 94 3499 3626 4003
+ 1 3418
= 3955 4005
refl 3954
law 4007
subst 4006 3401 3498 3636 4008
subst 3957 3999 3958 4004 4009
subst 3957 3958 3953 3998 4010
subst 3956 3954 3953 4011 4008
+ 3951 13
+ 108 253
+ 5 17
+ 4014 4015
= 4016 1
+ 1 3498
+ 93 4018
+ 5 3501
+ 108 4020
= 4021 1
+ 93 3498
+ 1 4023
+ 108 3501
+ 5 4025
= 4026 8
+ 108 25
= 4028 3876
+ 156 8
+ 156 1
+ 5 4031
= 4030 4032
all 4033
spec 34 93 232
spec 4034 5 4035
spec 4029 156 4036
refl 4024
law 4038
subst 4027 4023 3952 4037 4039
+ 108 8
= 4041 3902
spec 4034 1 4035
spec 4042 3498 4043
subst 4022 4024 3953 4040 4044
+ 156 13
+ 93 4046
+ 253 4015
+ 108 4048
= 4049 109
= 4048 1
+ 1 3401
+ 5 3403
= 4053 8
refl 4052
law 4055
subst 4054 3401 3498 3636 4056
spec 3979 5 3986
subst 4051 4052 4018 4057 4058
refl 4047
law 4060
subst 4050 4046 4018 4059 4061
+ 4014 1
+ 108 3632
= 4063 4064
+ 3401 1
= 4066 4030
all 4067
spec 23 93 232
spec 4068 156 4069
spec 4065 13 4070
subst 4017 4047 4019 4062 4071
subst 4017 4019 3953 4045 4072
+ 3951 8
+ 4014 18
= 4075 4063
= 25 3908
spec 15 5 232
spec 4077 1 4078
refl 4074
law 4080
subst 4076 8 13 4079 4081
+ 1 18
= 3946 4083
refl 3943
law 4085
subst 4084 3931 3951 3973 4086
subst 3950 4074 4013 4082 4087
subst 3950 4013 3953 4073 4088
subst 3950 3953 3954 4012 4089
subst 3949 94 17 3425 4090
subst 3947 3401 108 3410 4091
mp 3944 3945 4092
intro 4093
mp 3942 232 4094
intro 4095
gen 4096
mp 97 232 4097
intro 4098
dne 4099
mp 3936 232 4100
intro 4101
gen 4102
mp 112 232 4103
intro 4104
dne 4105
intro 4106
intro 4107
gen 4108
gen 4109
gen 4110
gen 4111
mp 126 3930 4112
intro 4113
= 109 17
imp 4115 80
all 4116
imp 4117 80
= 4031 93
imp 4119 80
all 4120
imp 4121 80
= 4041 17
spec 4120 8 232
+ 156 18
= 4125 1
= 4125 13
= 1 108
= 1 3842
refl 3418
law 4130
subst 4129 3418 93 232 4131
refl 93
law 4133
subst 4128 93 3418 4132 4134
+ 1 3502
+ 3842 5
= 1 4137
= 4137 1
+ 17 156
+ 4140 5
= 4141 1
+ 5 3623
spec 32 108 3868
+ 17 3401
= 4145 25
+ 1 156
= 4031 4147
spec 15 108 232
spec 4148 1 4149
refl 3902
law 4151
subst 4146 109 3623 4150 4152
+ 4140 1
+ 17 4031
= 4154 4155
spec 3879 108 3880
spec 4156 1 4157
subst 4142 3902 4143 4153 4158
subst 4142 4143 4136 4144 4159
= 4137 13
spec 4148 5 4149
refl 3838
law 4163
subst 4161 3418 3502 4162 4164
subst 4139 3901 4136 4160 4165
subst 4138 3838 4136 4166 4164
+ 108 13
+ 156 4015
= 4169 1
+ 5 3842
= 4171 8
refl 4005
law 4173
subst 4172 3418 3502 4162 4174
all 3979
spec 34 108 232
spec 4176 1 4177
spec 4033 5 4178
subst 4170 4005 4136 4175 4179
= 4125 4031
refl 4041
law 4182
subst 4181 8 13 4079 4183
subst 4126 4168 4136 4180 4184
subst 4126 4136 3838 4167 4185
subst 4127 3418 93 4135 4186
subst 4126 94 17 3425 4187
mp 4123 4124 4188
intro 4189
mp 4122 232 4190
intro 4191
gen 4192
mp 97 232 4193
intro 4194
dne 4195
mp 4118 232 4196
intro 4197
gen 4198
mp 97 232 4199
intro 4200
dne 4201
intro 4202
intro 4203
gen 4204
gen 4205
gen 4206
mp 107 4114 4207
intro 4208
+ 5 0
= 4210 1
spec 87 0 232
+ 17 0
= 4213 1
add0 5
law 4215
subst 4214 5 1 232 4216
mp 4211 4212 4217
intro 4218
intro 4219
gen 4220
gen 4221
mp 92 4209 4222
intro 4223
+ 1 0
= 4225 1
spec 81 0 232
add0 1
law 4228
mp 4226 4227 4229
intro 4230
gen 4231
mp 84 4224 4232
intro 4233
s 1
* 60 4235
* 5 4235
* 17 4237
= 4236 4238
imp 75 4239
all 4240
* 50 0
* 1 0
* 5 4243
= 4242 4244
ind 75
* 60 0
= 4247 1
= 0 1
* 5 0
* 17 0
= 4251 61
= 1 4250
mul0 1
law 4254
refl 4243
law 4256
subst 4253 4243 0 4255 4257
refl 4250
law 4259
subst 4252 0 4243 4258 4260
= 1 4251
mul0 5
law 4263
subst 4262 4250 0 4264 4260
subst 4249 4250 4244 4261 4265
mul0 50
law 4267
subst 4248 0 4244 4266 4268
mp 4245 4246 4269
* 137 6
= 4271 1
+ 73 60
* 137 5
+ 4274 137
= 4275 1
+ 74 60
* 93 60
+ 4278 137
= 4279 1
+ 50 5
* 17 4281
+ 60 17
* 93 4283
= 4284 310
* 17 6
= 1 4286
mulS 5 1
law 4288
refl 4237
law 4290
subst 4287 4237 4281 4289 4291
refl 4282
law 4293
subst 4285 4281 4237 4292 4294
= 1 4284
+ 60 1
* 93 4297
+ 4278 310
= 4298 4299
* 108 8
+ 136 279
= 4301 4302
all 4303
spec 65 17 232
spec 4304 50 4305
spec 4300 5 4306
subst 4296 4282 4277 4307 4294
subst 4280 4282 4238 4295 4308
= 4275 987
refl 4273
law 4311
subst 4310 73 74 232 4312
subst 4276 4277 4238 4309 4313
mulS 60 1
law 4315
subst 4272 4273 4238 4314 4316
intro 4317
gen 4318
mp 4241 4270 4319
gen 4320
gen 4321
mp 78 4234 4322
intro 4323
+ 93 17
* 4325 5
= 4326 1
* 1 18
* 5 4325
= 4329 1
+ 677 55
+ 700 504
= 4332 1
+ 61 55
+ 141 504
+ 141 1
= 4335 4336
spec 57 1 232
spec 56 5 4338
refl 4334
law 4340
subst 4337 55 50 4339 4341
+ 1 504
= 4332 4343
spec 56 17 4338
refl 4331
law 4346
subst 4344 677 61 4345 4347
subst 4333 4334 68 4342 4348
* 5 94
+ 700 50
= 4350 4351
spec 65 1 232
spec 64 17 4353
spec 4352 5 4354
subst 4330 4331 68 4349 4355
* 4325 1
* 1 4325
= 4357 4358
spec 57 18 232
spec 4359 1 4360
subst 4327 4328 68 4356 4361
gen 4362
gen 4363
gen 4364
mp 72 4324 4365
intro 4366
+ 5 4235
* 17 4368
* 17 4235
+ 60 4370
= 4369 4371
imp 63 4372
all 4373
* 5 4225
+ 50 4250
= 4375 4376
ind 63
* 17 4210
= 4379 1
= 60 1
+ 50 0
+ 60 0
= 4383 4297
refl 4382
law 4385
subst 4384 0 4250 4265 4386
= 1 4383
add0 50
law 4389
subst 4388 4382 50 4390 4386
subst 4381 4382 4376 4387 4391
= 4379 61
refl 4375
law 4394
subst 4393 4225 1 4229 4395
subst 4380 50 4376 4392 4396
mp 4377 4378 4397
+ 17 6
* 93 4399
= 4400 1
* 17 9
s 18
* 93 4403
= 4404 1
+ 59 17
* 93 18
+ 4407 93
= 4408 1
+ 62 17
+ 137 141
+ 4411 93
= 4412 1
+ 61 17
+ 60 4414
+ 141 93
+ 137 4416
+ 137 1
= 4417 4418
* 93 6
= 1 4420
mulS 17 1
law 4422
refl 4370
law 4424
subst 4421 4370 4414 4423 4425
refl 4415
law 4427
subst 4419 4414 4370 4426 4428
+ 4411 1
+ 137 4336
= 4430 4431
+ 255 5
+ 4433 1
+ 255 8
= 4434 4435
all 4436
spec 23 60 232
spec 4437 61 4438
spec 4432 17 4439
subst 4413 4415 4371 4429 4440
= 4408 3499
refl 4406
law 4443
subst 4442 59 62 232 4444
subst 4409 4410 4371 4441 4445
mulS 17 8
law 4447
subst 4405 4406 4371 4446 4448
= 4400 310
addS 5 1
law 4451
refl 4369
law 4453
subst 4450 4368 9 4452 4454
subst 4401 4402 4371 4449 4455
intro 4456
gen 4457
mp 4374 4398 4458
gen 4459
gen 4460
mp 66 4367 4461
intro 4462
* 4235 5
= 4237 4464
imp 56 4465
all 4466
= 4243 42
ind 56
= 4250 1
* 0 5
= 1 4471
spec 43 1 232
refl 42
law 4474
subst 4472 42 0 4473 4475
subst 4470 0 42 4476 4255
mp 4468 4469 4477
= 4286 1
= 4283 1
+ 55 5
* 6 17
= 1 4482
spec 53 1 232
spec 52 5 4484
refl 4464
law 4486
subst 4483 4464 4481 4485 4487
= 4283 3908
refl 4281
law 4490
subst 4489 50 55 232 4491
subst 4480 4481 4464 4488 4492
subst 4479 4281 4464 4493 4289
intro 4494
gen 4495
mp 4467 4478 4496
gen 4497
mp 58 4463 4498
intro 4499
* 6 4235
+ 4237 4235
= 4501 4502
imp 52 4503
all 4504
* 4235 0
+ 4243 0
= 4506 4507
ind 52
* 6 0
= 4510 1
+ 4250 0
= 1 4512
add0 4243
law 4514
refl 4507
law 4516
subst 4513 4507 4243 4515 4517
subst 4249 4243 4507 4518 4258
mul0 4235
law 4520
subst 4511 0 4507 4519 4521
mp 4508 4509 4522
s 17
* 4524 6
= 4525 1
+ 49 6
* 4524 5
+ 4528 4524
= 4529 1
+ 51 6
+ 60 5
+ 4532 4524
= 4533 1
+ 51 5
s 4535
+ 4532 17
s 4537
= 4538 1
+ 4281 1
s 4540
+ 4283 5
s 4542
= 4543 1
+ 4281 4235
+ 4283 6
+ 1 6
= 4546 4547
refl 4545
law 4549
subst 4548 4281 4237 4292 4550
= 1 4546
addS 4281 1
law 4553
subst 4552 4545 4541 4554 4550
subst 4544 4545 4502 4551 4555
= 4538 4235
+ 4532 1
+ 4297 5
= 4558 4559
+ 137 5
+ 4561 1
+ 4418 5
= 4562 4563
all 4564
spec 29 50 232
spec 4565 1 4566
spec 4560 5 4567
refl 4536
law 4569
subst 4557 4535 4540 4568 4570
subst 4539 4541 4502 4556 4571
addS 51 5
law 4573
subst 4534 4536 4502 4572 4574
+ 1 4524
= 4529 4576
refl 4527
law 4578
subst 4577 49 51 232 4579
subst 4530 4531 4502 4575 4580
mulS 6 1
law 4582
subst 4526 4527 4502 4581 4583
intro 4584
gen 4585
mp 4505 4523 4586
gen 4587
mp 54 4500 4588
intro 4589
* 45 4235
= 4591 4235
imp 47 4592
all 4593
* 45 0
= 4595 0
ind 47
mul0 45
law 4598
mp 4596 4597 4599
* 45 6
= 4601 1
+ 46 45
+ 283 45
= 4604 1
+ 46 0
s 4606
+ 283 0
s 4608
= 4609 1
s 46
s 283
= 4612 4235
refl 4611
law 4614
subst 4613 46 1 232 4615
= 4609 4235
add0 46
law 4618
refl 4607
law 4620
subst 4617 4606 46 4619 4621
subst 4610 4611 4235 4616 4622
addS 46 0
law 4624
subst 4605 4607 4235 4623 4625
mulS 45 1
law 4627
subst 4602 4603 4235 4626 4628
intro 4629
gen 4630
mp 4594 4600 4631
mp 48 4590 4632
intro 4633
* 0 4235
= 4635 0
imp 43 4636
all 4637
* 0 0
= 4639 0
ind 43
mul0 0
law 4642
mp 4640 4641 4643
* 0 6
= 4645 1
+ 42 0
+ 4471 0
= 4648 1
add0 42
law 4650
subst 4649 42 0 232 4651
mulS 0 1
law 4653
subst 4646 4647 0 4652 4654
intro 4655
gen 4656
mp 4638 4644 4657
mp 44 4634 4658
intro 4659
+ 17 4235
= 4661 4368
imp 4662 37
imp 38 4663
all 4664
= 4210 4225
imp 4666 85
ind 38
= 17 1
subst 4214 4225 1 4229 232
= 1 4213
refl 4210
law 4672
subst 4671 4210 5 4216 4673
subst 4669 4210 1 4670 4674
intro 4675
mp 4667 4668 4676
s 25
= 4678 9
inj 25 8
law 4680
s 116
= 4682 1
+ 93 6
= 4684 1
subst 4685 4368 9 4452 232
= 1 4684
addS 17 1
law 4688
refl 4661
law 4690
subst 4687 4661 4678 4689 4691
subst 4683 4661 9 4686 4692
mp 4679 4681 4693
mp 36 232 4694
intro 4695
intro 4696
gen 4697
mp 4665 4677 4698
gen 4699
gen 4700
mp 41 4660 4701
intro 4702
+ 93 18
= 4704 1
+ 4325 5
= 4706 1
+ 4015 1
+ 17 93
+ 4709 1
+ 17 94
= 4710 4711
spec 3879 17 3880
spec 4712 1 4713
= 4706 13
= 94 3499
spec 15 17 232
spec 4716 5 4717
refl 19
law 4719
subst 4715 18 4015 4718 4720
subst 4707 4708 31 4714 4721
= 1 4706
+ 4325 1
+ 93 25
= 4724 4725
= 3838 4041
all 4727
spec 23 17 232
spec 4728 5 4729
spec 4726 1 4730
subst 4723 19 20 4731 4720
subst 4705 19 31 4722 4732
gen 4733
gen 4734
gen 4735
mp 35 4703 4736
intro 4737
+ 17 13
+ 116 17
= 1 4740
spec 4728 1 4729
spec 3878 5 4742
refl 26
law 4744
subst 4741 26 4739 4743 4745
= 4704 94
refl 20
law 4748
subst 4747 8 13 4079 4749
subst 4705 4739 26 4746 4750
subst 4707 20 26 4751 4731
gen 4752
gen 4753
gen 4754
mp 30 4738 4755
intro 4756
+ 18 4235
+ 17 4368
= 4758 4759
imp 21 4760
all 4761
+ 8 0
+ 5 4225
= 4763 4764
ind 21
+ 18 0
= 4767 1
= 18 25
= 1 4210
refl 4225
law 4771
subst 4770 4225 1 4229 4772
refl 8
law 4774
subst 4769 1 4225 4773 4775
add0 8
law 4777
subst 4768 8 4764 4776 4778
mp 4765 4766 4779
+ 4325 6
= 4781 1
s 19
s 4706
= 4784 1
s 20
s 4704
= 4787 1
+ 17 9
+ 93 4403
= 4790 94
= 1 4399
refl 4368
law 4793
subst 4792 4368 9 4452 4794
refl 4789
law 4796
subst 4791 9 4368 4795 4797
= 1 4790
addS 17 8
law 4800
subst 4799 4789 4786 4801 4797
subst 4788 4789 4759 4798 4802
= 4784 4235
refl 4783
law 4805
subst 4804 19 20 232 4806
subst 4785 4786 4759 4803 4807
addS 18 1
law 4809
subst 4782 4783 4759 4808 4810
intro 4811
gen 4812
mp 4762 4780 4813
gen 4814
gen 4815
mp 24 4757 4816
intro 4817
+ 4235 5
= 4368 4819
imp 14 4820
all 4821
= 4225 2
ind 14
+ 0 5
= 1 4825
spec 3 1 232
refl 2
law 4828
subst 4826 2 1 4827 4829
subst 4211 1 2 4830 4229
mp 4823 4824 4831
= 4399 1
= 4403 1
s 13
+ 6 17
= 1 4836
spec 11 1 232
spec 10 5 4838
refl 4819
law 4840
subst 4837 4819 4835 4839 4841
= 4403 4235
refl 9
law 4844
subst 4843 8 13 232 4845
subst 4834 4835 4819 4842 4846
subst 4833 9 4819 4847 4452
intro 4848
gen 4849
mp 4822 4832 4850
gen 4851
mp 16 4818 4852
intro 4853
+ 6 4235
s 4368
= 4855 4856
imp 10 4857
all 4858
+ 4235 0
s 4225
= 4860 4861
ind 10
+ 6 0
= 4864 1
= 6 4235
refl 4235
law 4867
subst 4866 1 4225 4773 4868
add0 4235
law 4870
subst 4865 4235 4861 4869 4871
mp 4862 4863 4872
+ 4524 6
= 4874 1
s 7
+ 4524 5
s 4877
= 4878 1
s 9
s 4403
= 4881 4235
refl 4880
law 4883
subst 4882 9 4368 4795 4884
= 4878 4235
refl 4876
law 4887
subst 4886 7 9 232 4888
subst 4879 4880 4856 4885 4889
addS 6 1
law 4891
subst 4875 4876 4856 4890 4892
intro 4893
gen 4894
mp 4859 4873 4895
gen 4896
mp 12 4854 4897
intro 4898
+ 0 4235
= 4900 4235
imp 3 4901
all 4902
+ 0 0
= 4904 0
ind 3
add0 0
law 4907
mp 4905 4906 4908
+ 0 6
= 4910 1
s 2
s 4825
= 4913 4235
refl 4912
law 4915
subst 4914 2 1 232 4916
addS 0 1
law 4918
subst 4911 4912 4235 4917 4919
intro 4920
gen 4921
mp 4903 4909 4922
mp 4 4899 4923"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((((Nat.succ 0) * n1) * n1) + n5) = ((n0 * n2) * n2)) → False)) → False) → (((∀ n5 : Nat, ((((((Nat.succ 0) * n3) * n3) + n5) = ((n0 * n4) * n4)) → False)) → False) → ((∀ n5 : Nat, (((((n0 * ((n1 * n4) + (n2 * n3))) * ((n1 * n4) + (n2 * n3))) + n5) = (((Nat.succ 0) * ((n1 * n3) + ((n0 * n2) * n4))) * ((n1 * n3) + ((n0 * n2) * n4)))) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((((Nat.succ 0) * n1) * n1) + n5) = ((n0 * n2) * n2)) → False)) → False) → (((∀ n5 : Nat, (((((n0 * n4) * n4) + n5) = (((Nat.succ 0) * n3) * n3)) → False)) → False) → ((∀ n5 : Nat, ((((((Nat.succ 0) * ((n1 * n3) + ((n0 * n2) * n4))) * ((n1 * n3) + ((n0 * n2) * n4))) + n5) = ((n0 * ((n1 * n4) + (n2 * n3))) * ((n1 * n4) + (n2 * n3)))) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((((n0 * n2) * n2) + n5) = (((Nat.succ 0) * n1) * n1)) → False)) → False) → (((∀ n5 : Nat, ((((((Nat.succ 0) * n3) * n3) + n5) = ((n0 * n4) * n4)) → False)) → False) → ((∀ n5 : Nat, ((((((Nat.succ 0) * ((n1 * n3) + ((n0 * n2) * n4))) * ((n1 * n3) + ((n0 * n2) * n4))) + n5) = ((n0 * ((n1 * n4) + (n2 * n3))) * ((n1 * n4) + (n2 * n3)))) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((((n0 * n2) * n2) + n5) = (((Nat.succ 0) * n1) * n1)) → False)) → False) → (((∀ n5 : Nat, (((((n0 * n4) * n4) + n5) = (((Nat.succ 0) * n3) * n3)) → False)) → False) → ((∀ n5 : Nat, (((((n0 * ((n1 * n4) + (n2 * n3))) * ((n1 * n4) + (n2 * n3))) + n5) = (((Nat.succ 0) * ((n1 * n3) + ((n0 * n2) * n4))) * ((n1 * n3) + ((n0 * n2) * n4)))) → False)) → False)))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((((Nat.succ 0) * n1) * n1) + n5) = ((n0 * n2) * n2))) → ((∃ n5 : Nat, (((((Nat.succ 0) * n3) * n3) + n5) = ((n0 * n4) * n4))) → (∃ n5 : Nat, ((((n0 * ((n1 * n4) + (n2 * n3))) * ((n1 * n4) + (n2 * n3))) + n5) = (((Nat.succ 0) * ((n1 * n3) + ((n0 * n2) * n4))) * ((n1 * n3) + ((n0 * n2) * n4)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((((Nat.succ 0) * n1) * n1) + n5) = ((n0 * n2) * n2))) → ((∃ n5 : Nat, ((((n0 * n4) * n4) + n5) = (((Nat.succ 0) * n3) * n3))) → (∃ n5 : Nat, (((((Nat.succ 0) * ((n1 * n3) + ((n0 * n2) * n4))) * ((n1 * n3) + ((n0 * n2) * n4))) + n5) = ((n0 * ((n1 * n4) + (n2 * n3))) * ((n1 * n4) + (n2 * n3)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((((n0 * n2) * n2) + n5) = (((Nat.succ 0) * n1) * n1))) → ((∃ n5 : Nat, (((((Nat.succ 0) * n3) * n3) + n5) = ((n0 * n4) * n4))) → (∃ n5 : Nat, (((((Nat.succ 0) * ((n1 * n3) + ((n0 * n2) * n4))) * ((n1 * n3) + ((n0 * n2) * n4))) + n5) = ((n0 * ((n1 * n4) + (n2 * n3))) * ((n1 * n4) + (n2 * n3)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((((n0 * n2) * n2) + n5) = (((Nat.succ 0) * n1) * n1))) → ((∃ n5 : Nat, ((((n0 * n4) * n4) + n5) = (((Nat.succ 0) * n3) * n3))) → (∃ n5 : Nat, ((((n0 * ((n1 * n4) + (n2 * n3))) * ((n1 * n4) + (n2 * n3))) + n5) = (((Nat.succ 0) * ((n1 * n3) + ((n0 * n2) * n4))) * ((n1 * n3) + ((n0 * n2) * n4))))))))))))))) :=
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
