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
  peanis_table% "v n2
v n1
* 1 1
v n0
* 3 3
+ 2 4
= 0 5
* 1 3
v n3
= 7 8
bot
imp 9 10
all 11
imp 12 10
= 7 0
imp 14 10
all 15
imp 16 10
z
s 18
= 3 19
imp 17 20
imp 13 21
all 22
* 0 0
+ 24 19
v n5
* 26 1
+ 25 27
* 26 3
+ 18 29
= 28 30
imp 31 10
all 32
imp 33 10
imp 34 10
all 35
imp 36 10
imp 37 10
all 38
imp 39 10
imp 23 40
imp 6 41
all 42
all 43
all 44
v n4
* 2 3
= 46 47
* 8 1
+ 25 49
* 8 3
+ 18 51
= 50 52
imp 53 10
all 54
imp 55 10
imp 56 10
all 57
imp 58 10
imp 59 10
all 60
imp 61 10
imp 62 10
imp 48 63
imp 64 10
imp 65 10
all 66
imp 67 10
imp 68 10
all 69
imp 70 10
imp 6 71
all 72
all 73
all 74
imp 75 10
imp 45 76
imp 77 10"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
imp 188 123
all 246
all 247
s 51
+ 249 1
= 250 5
imp 251 89
all 252
imp 253 89
= 59 17
imp 255 89
all 256
imp 257 89
= 1 51
imp 259 89
= 1 5
imp 260 261
imp 258 262
all 263
imp 264 89
imp 254 265
imp 266 89
imp 267 89
imp 261 89
imp 269 89
imp 260 270
imp 271 89
imp 272 89
imp 258 273
imp 274 89
imp 275 89
all 276
imp 277 89
imp 268 278
imp 254 279
all 280
= 48 5
imp 282 89
all 283
imp 284 89
imp 285 206
all 286
= 70 5
imp 288 89
all 289
imp 290 89
= 5 0
imp 292 89
imp 207 293
imp 291 294
all 295
all 296
+ 51 1
= 298 5
imp 299 89
all 300
imp 301 89
= 25 69
imp 303 89
all 304
imp 305 89
imp 302 306
all 307
all 308
imp 207 123
imp 291 310
all 311
all 312
= 7 17
imp 314 89
all 315
imp 316 89
imp 317 89
imp 254 318
imp 319 89
imp 320 89
imp 258 321
imp 322 89
imp 323 89
all 324
imp 325 89
imp 268 326
imp 254 327
all 328
* 127 1
= 330 17
imp 331 89
all 332
imp 333 89
= 330 5
imp 335 89
all 336
imp 337 89
imp 291 338
imp 334 339
all 340
all 341
all 342
* 0 0
+ 344 1
= 345 0
imp 346 89
all 347
imp 348 89
* 51 51
= 298 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 349 355
imp 356 89
imp 215 317
all 358
all 359
imp 201 89
imp 361 219
all 362
all 363
* 5 5
s 365
+ 366 1
* 6 6
= 367 368
imp 369 89
all 370
imp 371 89
all 372
+ 365 1
= 374 365
imp 375 89
all 376
imp 377 89
imp 372 89
imp 378 379
imp 380 89
all 381
= 374 17
imp 383 89
all 384
imp 385 89
= 184 368
imp 387 89
all 388
imp 389 89
imp 390 89
imp 386 391
imp 392 89
s 127
= 374 394
imp 395 89
all 396
imp 397 89
s 394
+ 399 1
= 400 368
imp 401 89
all 402
imp 403 89
imp 404 89
imp 398 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 393 410
all 411
all 412
imp 393 89
all 414
imp 415 89
all 416
= 5 51
imp 418 89
imp 202 268
imp 419 420
imp 291 421
all 422
all 423
= 250 17
imp 425 89
all 426
imp 427 89
imp 201 268
imp 428 429
imp 291 430
all 431
all 432
s 142
+ 434 1
= 435 127
imp 436 89
all 437
imp 438 89
= 298 17
imp 440 89
all 441
imp 442 89
s 161
+ 444 1
= 445 163
imp 446 89
all 447
imp 448 89
imp 123 449
imp 443 450
imp 439 451
all 452
all 453
all 454
all 455
= 7 365
imp 457 89
all 458
imp 459 89
imp 254 460
all 461
imp 393 317
imp 428 463
all 464
all 465
all 463
imp 254 467
all 468
* 17 17
+ 470 1
= 471 127
imp 472 89
all 473
imp 474 89
= 374 127
imp 476 89
all 477
imp 478 89
+ 394 1
= 480 368
imp 481 89
all 482
imp 483 89
imp 484 89
imp 479 485
imp 486 89
imp 487 123
imp 475 488
all 489
all 490
all 491
all 488
imp 258 89
imp 493 494
imp 254 495
all 496
imp 497 89
imp 254 498
imp 499 89
imp 267 500
imp 500 267
imp 502 89
imp 501 503
imp 504 89
all 505
= 59 127
imp 507 89
all 508
imp 509 89
imp 510 89
imp 219 511
imp 254 512
all 513
= 1 17
imp 260 515
imp 510 516
all 517
imp 518 89
imp 428 519
imp 520 89
imp 514 521
imp 390 522
imp 428 523
all 524
all 525
= 250 249
imp 527 89
all 528
imp 529 89
= 59 249
imp 531 89
all 532
imp 533 89
= 1 249
imp 260 535
imp 534 536
all 537
imp 538 89
imp 530 539
imp 540 89
imp 267 494
imp 542 89
imp 543 89
all 544
imp 545 89
imp 260 546
all 547
imp 510 494
imp 267 549
all 550
imp 258 259
imp 510 552
all 553
imp 551 554
all 555
all 556
imp 231 89
all 558
imp 559 89
imp 560 206
all 561
imp 258 258
imp 102 563
all 564
imp 565 89
imp 92 566
imp 567 89
imp 568 89
imp 102 569
imp 570 89
all 571
imp 302 212
all 573
= 298 6
imp 575 89
all 576
imp 577 89
all 578
= 7 394
imp 580 89
all 581
imp 582 89
* 394 1
+ 584 5
= 585 17
imp 586 89
all 587
imp 588 89
imp 589 89
imp 583 590
imp 591 89
imp 592 89
all 593
imp 594 89
all 595
all 596
= 7 127
imp 598 89
all 599
imp 600 89
+ 69 1
= 602 127
imp 603 89
imp 601 604
imp 605 89
imp 606 89
all 607
imp 608 89
imp 609 89
all 610
imp 611 89
imp 302 612
all 613
all 614
= 17 0
= 1 127
imp 616 617
= 298 127
imp 619 89
all 620
imp 621 89
+ 330 5
= 623 142
imp 624 89
all 625
imp 626 89
imp 627 89
imp 601 628
imp 629 89
imp 622 630
imp 631 89
imp 618 632
imp 633 89
imp 606 634
all 635
all 636
all 637
all 638
imp 292 515
+ 70 5
= 641 127
imp 642 89
all 643
imp 644 89
imp 645 89
imp 317 646
imp 647 89
imp 443 648
imp 649 89
imp 640 650
imp 651 89
imp 652 89
all 653
imp 654 89
all 655
all 656
= 59 142
imp 658 89
all 659
imp 660 89
imp 510 258
imp 661 662
all 663
imp 664 89
imp 258 665
imp 666 89
imp 667 89
imp 510 668
imp 669 89
imp 661 258
imp 510 671
all 672
imp 673 89
imp 510 674
imp 675 89
imp 676 89
imp 258 677
imp 678 89
imp 670 679
all 680
all 681
all 682
= 330 18
imp 684 89
all 685
imp 686 89
imp 687 338
imp 334 688
all 689
all 690
all 691
imp 687 334
imp 338 693
all 694
all 695
all 696
+ 17 163
+ 0 330
= 698 699
imp 700 89
all 701
imp 702 89
imp 703 89
all 704
imp 705 89
imp 706 291
all 707
all 708
v n5
* 710 5
+ 142 711
* 710 1
+ 127 713
= 712 714
imp 715 89
all 716
imp 717 89
imp 718 89
all 719
imp 720 89
+ 127 711
+ 17 713
= 722 723
imp 724 89
all 725
imp 726 89
imp 727 89
all 728
imp 729 89
= 712 723
imp 731 89
all 732
imp 733 89
imp 734 89
all 735
imp 736 89
imp 730 737
imp 721 738
all 739
all 740
all 741
all 742
* 142 5
+ 127 744
* 142 1
+ 17 746
= 745 747
imp 748 89
all 749
imp 750 89
imp 751 89
all 752
imp 753 89
+ 17 744
+ 127 746
= 755 756
imp 757 89
all 758
imp 759 89
imp 760 89
all 761
imp 762 89
imp 754 763
all 764
all 765
all 766
= 746 127
imp 768 89
all 769
imp 770 89
imp 754 730
imp 771 772
all 773
all 774
all 775
all 776
imp 291 706
all 778
all 779
= 59 710
imp 781 89
all 782
imp 783 89
imp 784 258
imp 661 785
all 786
imp 787 89
imp 661 788
imp 789 89
imp 790 89
imp 510 791
imp 792 89
imp 510 785
all 794
imp 795 89
imp 661 796
imp 797 89
imp 798 89
imp 258 799
imp 800 89
imp 793 801
imp 721 802
all 803
all 804
all 805
all 806
imp 616 292
= 7 142
imp 809 89
all 810
imp 811 89
* 127 17
+ 813 1
= 814 142
imp 815 89
imp 812 816
imp 817 89
imp 818 89
all 819
imp 820 89
imp 622 821
imp 822 89
imp 808 823
imp 824 89
imp 606 825
all 826
all 827
all 828
all 829
imp 292 206
imp 443 609
imp 832 89
imp 831 833
imp 834 89
imp 835 89
all 836
imp 837 89
all 838
all 839
s 710
= 435 841
imp 842 89
all 843
imp 844 89
* 434 5
+ 846 127
= 847 710
* 434 1
+ 849 17
= 850 710
imp 851 219
imp 848 852
imp 845 853
all 854
all 855
all 856
all 857
all 858
all 859
= 480 710
imp 861 89
all 862
imp 863 89
* 142 127
+ 865 17
= 866 710
imp 867 89
imp 864 868
imp 869 89
= 7 710
imp 871 89
all 872
imp 873 89
+ 744 1
= 875 710
imp 876 89
imp 874 877
imp 878 89
= 127 5
= 17 1
imp 881 89
imp 880 882
imp 883 89
imp 879 884
imp 870 885
all 886
all 887
all 888
all 889
all 890
all 891
imp 634 606
imp 825 893
imp 622 894
all 895
all 896
all 897
all 898
imp 634 603
imp 825 900
all 901
all 902
all 903
all 904
+ 142 330
= 698 906
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 652 913
all 914
all 915
all 916
= 127 0
= 5 17
imp 918 919
= 298 142
imp 921 89
all 922
imp 923 89
= 184 142
imp 925 89
all 926
imp 927 89
+ 746 17
= 929 127
imp 930 89
all 931
imp 932 89
imp 933 89
imp 928 934
imp 935 89
imp 924 936
imp 937 89
imp 920 938
imp 939 89
imp 784 671
all 941
imp 942 89
imp 510 943
imp 944 89
imp 945 89
imp 661 946
imp 947 89
imp 801 948
imp 940 949
all 950
all 951
all 952
all 953
= 25 127
imp 955 89
all 956
imp 957 89
imp 670 89
all 959
imp 960 89
imp 958 961
all 962
all 963
all 964
all 961
all 966
* 813 1
= 968 163
imp 969 89
all 970
imp 971 89
imp 291 972
all 973
all 974
all 975
imp 616 89
imp 972 291
imp 977 978
all 979
all 980
all 981
= 330 710
imp 983 89
all 984
imp 985 89
= 330 142
imp 987 89
all 988
imp 989 89
v n6
= 59 991
imp 992 89
all 993
imp 994 89
imp 784 661
imp 995 996
all 997
imp 998 89
imp 990 999
imp 1000 89
imp 1001 89
imp 986 1002
imp 1003 89
* 17 710
= 59 1005
imp 1006 89
all 1007
imp 1008 89
* 17 142
= 59 1010
imp 1011 89
all 1012
imp 1013 89
* 17 127
= 59 1015
imp 1016 89
all 1017
imp 1018 89
imp 1014 1019
imp 1009 1020
imp 1004 1021
all 1022
all 1023
all 1024
all 1025
all 1026
imp 119 291
all 1028
all 1029
= 55 17
imp 1031 89
all 1032
imp 1033 89
= 59 51
imp 1035 89
all 1036
imp 1037 89
imp 258 1038
imp 510 1039
all 1040
imp 1041 89
imp 97 1042
imp 1043 89
imp 1044 89
imp 1034 1045
imp 1046 89
imp 554 1047
all 1048
all 1049
= 330 69
imp 1051 89
all 1052
imp 1053 89
imp 334 1054
all 1055
all 1056
all 1057
imp 510 259
imp 258 1059
all 1060
= 59 813
imp 1062 89
all 1063
imp 1064 89
imp 1065 510
imp 510 1065
imp 1067 89
imp 1066 1068
imp 1069 89
imp 1061 1070
all 1071
all 1072
all 1073
imp 661 259
imp 258 1075
all 1076
imp 1065 258
imp 258 1065
imp 1079 89
imp 1078 1080
imp 1081 89
imp 1077 1082
all 1083
all 1084
all 1085
* 1 1
+ 365 1087
= 17 1088
imp 510 1075
all 1090
imp 554 1091
imp 1089 1092
all 1093
all 1094
all 1095
imp 258 119
imp 291 1097
all 1098
all 1099
= 70 142
imp 1101 89
all 1102
imp 1103 89
= 70 127
imp 1105 89
all 1106
imp 1107 89
imp 661 510
imp 784 1109
all 1110
imp 1111 89
imp 1108 1112
imp 1113 89
imp 1114 89
imp 1104 1115
imp 1116 89
imp 948 119
imp 1117 1118
all 1119
all 1120
all 1121
all 1122
v n8
* 1124 710
+ 1125 142
v n7
= 1126 1127
* 1124 17
+ 865 1129
* 1124 1
+ 744 1131
+ 1132 991
= 1130 1133
+ 17 711
* 1124 1135
* 1127 127
+ 1136 1137
* 710 127
+ 1 1139
* 1124 1140
* 1127 5
+ 1141 1142
+ 1143 991
= 1138 1144
imp 1134 1145
imp 1128 1146
all 1147
all 1148
all 1149
all 1150
all 1151
all 1152
all 1153
all 1154
all 1155
= 128 142
imp 1157 89
all 1158
imp 1159 89
* 991 127
* 710 17
+ 1161 1162
* 991 5
+ 1164 713
+ 1165 142
= 1163 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 670 1179
imp 1160 1180
all 1181
all 1182
all 1183
all 1184
all 1180
all 1186
all 1187
+ 1162 744
= 1189 756
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 443 1199
imp 670 1200
all 1201
all 1202
all 1203
+ 1010 711
+ 1015 713
= 1205 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
imp 721 1213
all 1214
all 1215
all 1216
all 1217
+ 161 711
+ 813 713
= 1219 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 721 1227
all 1228
all 1229
all 1230
all 1231
* 991 17
+ 1233 711
= 1234 714
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 812 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 622 1247
imp 291 1248
imp 1117 1249
all 1250
all 1251
all 1252
all 1253
= 8 365
imp 1255 89
all 1256
imp 1257 89
all 1258
= 0 1088
imp 292 207
imp 1261 89
imp 1260 1262
all 1263
all 1264
imp 102 259
imp 102 1266
all 1267
imp 1268 89
imp 554 622
imp 1089 1270
all 1271
all 1272
all 1273
+ 148 711
+ 127 17
+ 1276 713
= 1275 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 721 1284
all 1285
all 1286
all 1287
all 1288
+ 710 1164
* 991 1
+ 142 1291
= 1290 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
+ 127 1164
+ 17 1291
= 1300 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
+ 1139 1164
+ 161 1291
= 1309 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1308 1317
imp 1299 1318
all 1319
all 1320
all 1321
all 1322
all 1323
+ 470 51
+ 1325 711
+ 0 713
= 1326 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 554 1337
imp 1089 1338
all 1339
all 1340
all 1341
imp 1038 259
all 1343
= 69 142
imp 1105 554
imp 1345 1346
imp 977 1347
imp 1004 1348
all 1349
all 1350
all 1351
all 1352
all 1353
* 51 5
+ 127 1355
+ 17 55
= 1356 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
all 1364
all 1365
* 365 1
= 142 1367
+ 1325 163
= 1369 699
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1368 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1089 1388
all 1389
all 1390
all 1391
hyp
mp 1342 1393 1393
mp 1392 1394 1393
intro 1395
intro 1396
imp 784 662
all 1398
imp 1399 89
imp 258 1400
imp 1401 89
imp 1402 89
imp 661 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
spec 966 5 1393
spec 1408 1 1409
= 710 1367
imp 1411 1380
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
mp 510 1393 1393
intro 1420
intro 1421
mp 669 1393 1422
intro 1423
dne 1424
= 991 1367
imp 1426 1380
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
mp 1114 1393 1393
intro 1435
intro 1436
mp 1116 1393 1437
intro 1438
dne 1439
mp 1108 1393 1393
intro 1441
intro 1442
mp 1113 1440 1443
intro 1444
dne 1445
= 1127 1367
imp 1447 1380
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
* 127 127
* 1456 1
= 991 1457
imp 1458 1380
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
spec 1453 17 1393
* 470 1088
= 710 1465
* 142 142
+ 1467 1456
* 1468 5
+ 1325 1469
* 1468 1
+ 0 1471
= 1470 1472
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
imp 1466 1483
imp 1484 89
spec 1461 1088 1393
= 991 1
* 710 710
+ 1488 1467
= 1489 1
* 69 69
* 70 70
+ 1491 1492
* 813 813
* 163 163
+ 1494 1495
= 1496 1
* 1 470
* 1 1498
* 5 470
* 5 1500
+ 1499 1501
+ 470 365
* 1456 1503
= 1 1504
= 1504 1
+ 1087 365
* 470 1507
+ 365 470
* 1456 1509
= 1510 1
* 470 1087
* 470 365
+ 1512 1513
* 1456 365
* 1456 470
+ 1515 1516
= 1517 1
+ 1499 1513
* 5 1456
* 5 1520
+ 1521 1516
+ 1521 1
= 1522 1523
= 1516 1
* 5 17
* 5 1526
* 17 1527
* 17 1015
* 127 1529
= 1530 1
* 17 1526
* 5 1532
* 127 1015
* 17 1534
= 1535 70
= 1534 1
* 1526 17
* 1015 1
* 17 330
= 1539 1540
* 163 1
* 127 59
= 1542 1543
all 1544
spec 86 5 1393
spec 1545 17 1546
spec 1541 17 1547
* 69 17
* 813 127
* 1 127
= 1550 1551
= 330 1551
spec 66 17 1393
spec 1553 5 1554
refl 1549
law 1556
subst 1552 69 1526 1555 1557
= 1 1550
* 127 70
= 968 1560
* 744 1
* 142 59
= 1562 1563
all 1564
spec 86 17 1393
spec 1565 5 1566
spec 1561 17 1567
subst 1559 1549 1532 1568 1557
subst 1537 1549 1538 1558 1569
subst 1537 1538 1500 1548 1570
refl 1533
law 1572
subst 1536 1532 1500 1571 1573
* 1526 1526
spec 1541 1526 1547
* 69 1526
* 813 1015
* 1 1015
= 1578 1579
refl 1577
law 1581
subst 1580 69 1526 1555 1582
= 1 1578
spec 1561 1526 1567
subst 1584 1577 1528 1585 1582
subst 1531 1577 1575 1583 1586
subst 1531 1575 1533 1576 1587
subst 1531 1533 1501 1574 1588
* 17 365
* 17 1590
* 127 470
* 127 1592
= 1593 330
= 1592 1
* 5 69
* 17 813
= 1597 70
refl 1596
law 1599
subst 1598 69 1526 1555 1600
* 1526 5
spec 1541 5 1547
* 69 5
* 813 17
* 1 17
= 1605 1606
refl 1604
law 1608
subst 1607 69 1526 1555 1609
= 1 1605
spec 1561 5 1567
subst 1611 1604 1590 1612 1609
subst 1595 1604 1602 1610 1613
subst 1595 1602 1596 1603 1614
subst 1595 1596 1527 1601 1615
refl 1591
law 1617
subst 1594 1590 1527 1616 1618
* 127 330
= 1457 1620
spec 1565 17 1566
spec 1621 365 1622
subst 1525 1591 1528 1619 1623
subst 1525 1528 1501 1589 1624
refl 1519
law 1626
subst 1524 1513 1501 1625 1627
+ 1 1516
= 1517 1629
= 1515 1
* 1 1606
* 17 1632
* 5 127
* 5 1634
* 127 1635
= 1636 1
* 17 1606
* 1 1638
* 127 1634
* 5 1640
= 1641 59
= 1640 1
* 1606 17
* 1634 1
* 5 330
= 1645 1646
spec 86 1 1393
spec 85 17 1648
spec 1647 17 1649
* 70 17
* 163 127
= 1652 1551
spec 1553 1 1554
refl 1651
law 1655
subst 1653 70 1606 1654 1656
= 1 1652
spec 1565 1 1566
spec 1544 17 1659
subst 1658 1651 1638 1660 1656
subst 1643 1651 1644 1657 1661
subst 1643 1644 1498 1650 1662
refl 1639
law 1664
subst 1642 1638 1498 1663 1665
* 1606 1606
spec 1647 1606 1649
* 70 1606
* 163 1634
* 1 1634
= 1670 1671
refl 1669
law 1673
subst 1672 70 1606 1654 1674
= 1 1670
spec 1544 1606 1659
subst 1676 1669 1633 1677 1674
subst 1637 1669 1667 1675 1678
subst 1637 1667 1639 1668 1679
subst 1637 1639 1499 1666 1680
* 17 1087
* 17 1682
* 127 365
* 127 1684
= 1685 330
= 1684 1
* 1 70
* 5 163
= 1689 59
refl 1688
law 1691
subst 1690 70 1606 1654 1692
* 1606 1
spec 1647 1 1649
* 70 1
* 163 5
= 1697 64
refl 1696
law 1699
subst 1698 70 1606 1654 1700
= 1 1697
spec 1544 1 1659
subst 1702 1696 1682 1703 1700
subst 1687 1696 1694 1701 1704
subst 1687 1694 1688 1695 1705
subst 1687 1688 1632 1693 1706
refl 1683
law 1708
subst 1686 1682 1632 1707 1709
spec 1621 1087 1622
subst 1631 1683 1633 1710 1711
subst 1631 1633 1499 1681 1712
refl 1514
law 1714
subst 1630 1512 1499 1713 1715
subst 1518 1519 1502 1628 1716
* 1456 374
+ 1515 1457
= 1718 1719
* 1467 8
* 1467 5
* 1467 1
+ 1722 1723
= 1721 1724
all 1725
spec 74 470 1393
spec 1726 1087 1727
spec 1720 365 1728
subst 1511 1514 1502 1717 1729
= 1504 1457
+ 1 470
= 471 1732
spec 15 365 1393
spec 1733 1087 1734
refl 1465
law 1736
subst 1731 1088 1507 1735 1737
subst 1506 1508 1502 1730 1738
subst 1505 1465 1502 1739 1737
+ 1501 1499
* 17 1456
* 17 1742
+ 1743 1
+ 1 1743
= 1744 1745
spec 15 1501 1393
spec 1746 1499 1747
+ 1501 1492
+ 1743 1495
= 1750 1744
= 1495 1
* 1634 1634
= 1753 1
subst 1754 1639 1499 1666 1668
* 1606 70
* 1634 163
= 1757 1645
refl 1756
law 1759
subst 1758 70 1606 1654 1760
* 1 163
= 1495 1762
refl 1492
law 1764
subst 1763 70 1606 1654 1765
subst 1752 1756 1667 1761 1766
subst 1752 1667 1499 1755 1767
refl 1749
law 1769
subst 1751 1492 1499 1768 1770
+ 1 1495
= 1496 1772
= 1494 1
* 1015 1015
= 1775 1
subst 1776 1533 1501 1574 1576
* 1526 69
* 1015 813
= 1779 1539
refl 1778
law 1781
subst 1780 69 1526 1555 1782
* 1 813
= 1494 1784
refl 1491
law 1786
subst 1785 69 1526 1555 1787
subst 1774 1778 1575 1783 1788
subst 1774 1575 1501 1777 1789
refl 1493
law 1791
subst 1773 1491 1501 1790 1792
subst 1497 1749 1741 1771 1793
subst 1497 1741 1502 1748 1794
subst 1497 1502 1465 1740 1795
+ 1087 1467
= 1797 1496
= 1 710
= 1 813
refl 69
law 1801
subst 1800 69 142 1393 1802
refl 142
law 1804
subst 1799 142 69 1803 1805
+ 1494 1087
= 1807 1496
= 1 142
= 1 163
refl 70
law 1811
subst 1810 70 127 1393 1812
refl 127
law 1814
subst 1809 127 70 1813 1815
subst 1808 70 127 1816 1792
subst 1798 69 142 1806 1817
subst 1490 1493 1465 1796 1818
subst 1487 1468 1465 1819 1393
mp 1466 1393 1820
= 1088 1088
+ 470 1087
= 1503 1823
imp 661 552
all 1825
* 1489 5
+ 1325 1827
* 1489 1
+ 0 1829
= 1828 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1826 1840
imp 1824 1841
+ 1456 470
= 1843 1088
* 991 991
+ 1845 1488
* 1846 5
+ 1325 1847
* 1846 1
+ 0 1849
= 1848 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 554 1860
imp 1844 1861
all 1862
spec 1341 1088 1393
spec 1863 5 1864
spec 1842 1 1865
refl 1088
law 1867
mp 1822 1866 1868
mp 554 1869 1393
mp 1482 1821 1870
intro 1871
mp 1485 1486 1872
intro 1873
mp 1463 1464 1874
intro 1875
intro 1876
= 746 991
imp 1878 89
all 1879
imp 1880 89
= 746 710
imp 1882 89
all 1883
imp 1884 89
= 59 1127
imp 1886 89
all 1887
imp 1888 89
imp 995 784
imp 1889 1890
all 1891
imp 1892 89
imp 1885 1893
imp 1894 89
imp 1895 89
imp 1881 1896
imp 1897 89
imp 918 89
= 813 710
imp 987 1826
imp 1900 1901
imp 1899 1902
imp 1898 1903
= 713 1127
imp 1905 89
all 1906
imp 1907 89
= 713 991
imp 1909 89
all 1910
imp 1911 89
= 59 1124
imp 1913 89
all 1914
imp 1915 89
imp 1889 995
imp 1916 1917
all 1918
imp 1919 89
imp 1912 1920
imp 1921 89
imp 1922 89
imp 1908 1923
imp 1924 89
= 142 0
imp 1926 89
= 744 991
imp 1882 554
imp 1928 1929
imp 1927 1930
imp 1925 1931
all 1932
= 330 1124
imp 1934 89
all 1935
imp 1936 89
= 330 1127
imp 1938 89
all 1939
imp 1940 89
v n9
= 59 1942
imp 1943 89
all 1944
imp 1945 89
imp 1916 661
imp 1946 1947
all 1948
imp 1949 89
imp 1941 1950
imp 1951 89
imp 1952 89
imp 1937 1953
imp 1954 89
= 69 1127
= 70 991
imp 1957 554
imp 1956 1958
imp 977 1959
imp 1955 1960
all 1961
all 1962
= 330 1942
imp 1964 89
all 1965
imp 1966 89
v n10
= 59 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 996
all 1973
imp 1974 89
imp 990 1975
imp 1976 89
imp 1977 89
imp 1967 1978
imp 1979 89
= 69 1124
imp 1981 1346
imp 977 1982
imp 1980 1983
all 1984
all 1985
all 1986
spec 1353 142 1393
spec 1987 127 1988
spec 1963 17 1989
spec 1933 5 1990
spec 1904 1 1991
mp 1004 1992 1393
mp 977 1993 1393
mp 1345 1994 1393
mp 1105 1995 1393
mp 554 1877 1996
mp 1455 1393 1997
intro 1998
gen 1999
mp 1107 1446 2000
intro 2001
dne 2002
mp 1434 1393 2003
intro 2004
gen 2005
mp 509 1425 2006
intro 2007
dne 2008
intro 2009
= 142 1
= 1843 1
+ 344 344
= 2013 1
+ 0 0
add0 0
law 2016
+ 0 344
= 2018 2
mul0 0
law 2020
refl 2018
law 2022
subst 2019 344 0 2021 2023
+ 1 344
= 2013 2025
refl 2013
law 2027
subst 2026 344 0 2021 2028
subst 2014 2018 2015 2024 2029
subst 2014 2015 0 2017 2030
+ 1087 470
= 2032 2013
= 48 127
imp 2034 89
all 2035
imp 2036 89
spec 286 17 1393
subst 661 1 0 1393 1425
mp 2037 2038 2039
refl 17
law 2041
subst 617 17 0 2040 2042
+ 344 1087
= 2044 2013
= 48 17
imp 2046 89
all 2047
imp 2048 89
spec 286 5 1393
mp 667 1393 1393
intro 2051
intro 2052
mp 669 1393 2053
intro 2054
dne 2055
mp 258 1393 1393
intro 2057
intro 2058
mp 666 2056 2059
intro 2060
dne 2061
subst 510 1 0 1393 2062
mp 2049 2050 2063
refl 5
law 2065
subst 515 5 0 2064 2066
subst 2045 0 5 2067 2028
subst 2033 0 17 2043 2068
subst 2012 2013 0 2031 2069
subst 2011 1503 0 2070 1393
mp 918 1393 2071
intro 2072
mp 207 2010 2073
mp 1419 1393 2074
intro 2075
gen 2076
mp 960 1410 2077
intro 2078
dne 2079
mp 1388 1393 2080
intro 2081
* 344 1
= 127 2083
imp 2084 1380
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
spec 1386 0 1393
* 344 51
= 17 2091
+ 1325 1355
+ 0 55
= 2093 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2092 2105
imp 2106 89
spec 2087 51 1393
= 127 1
= 1 2091
= 2091 1
* 0 51
spec 49 51 1393
= 2091 52
refl 2091
law 2115
subst 2114 344 0 2021 2116
subst 2111 2112 0 2113 2117
subst 2110 2091 0 2118 2116
subst 2109 0 2091 2119 1393
mp 2092 1393 2120
+ 344 51
+ 2122 1355
= 2123 2094
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
spec 2102 0 1393
= 2123 1357
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
spec 1365 2122 1393
spec 2138 0 2139
mp 2130 2131 2140
intro 2141
mp 2104 2121 2142
intro 2143
mp 2107 2108 2144
intro 2145
mp 2089 2090 2146
intro 2147
mp 1388 1393 2148
intro 2149
mp 977 2082 2150
intro 2151
dne 2152
intro 2153
gen 2154
gen 2155
gen 2156
mp 1392 1397 2157
intro 2158
+ 17 1355
+ 5 55
= 2160 2161
imp 2162 89
all 2163
imp 2164 89
spec 1362 1 1393
+ 1 1355
= 2161 2167
spec 2163 5 1393
= 2160 1
* 51 17
+ 5 2171
= 1 2172
= 2172 8
spec 56 5 1393
refl 2167
law 2176
subst 2174 1355 5 2175 2177
subst 2173 2167 13 2178 2177
= 25 42
spec 15 5 1393
spec 2180 1 2181
= 2160 25
spec 56 1 1393
refl 2161
law 2185
subst 2183 55 1 2184 2186
subst 2170 8 13 2182 2187
subst 2170 13 2167 2179 2188
mp 2168 2169 2189
intro 2190
mp 2165 2166 2191
intro 2192
gen 2193
gen 2194
mp 1366 2159 2195
intro 2196
= 1562 142
imp 2198 89
all 2199
= 1562 710
imp 2201 89
all 2202
imp 2203 89
= 1562 991
imp 2205 89
all 2206
imp 2207 89
mp 1895 1393 1393
intro 2209
intro 2210
mp 1897 1393 2211
intro 2212
dne 2213
mp 1892 1393 1393
intro 2215
intro 2216
mp 1894 2214 2217
intro 2218
dne 2219
spec 1891 330 2220
* 1162 1
= 2222 5
imp 2223 89
all 2224
imp 2225 89
= 2222 711
imp 2227 89
all 2228
imp 2229 89
imp 291 2230
* 1233 1
= 2232 1164
imp 2233 89
all 2234
imp 2235 89
imp 291 2236
all 2237
spec 975 127 1393
spec 2238 1 2239
spec 2231 17 2240
mp 510 2241 1393
subst 2226 813 710 1393 2242
mp 2208 2221 2243
spec 2231 5 2240
mp 258 2245 1393
subst 2226 163 142 1393 2246
mp 2204 2244 2247
= 70 51
imp 2249 89
all 2250
imp 2251 89
spec 1343 5 1393
spec 2250 1 1393
= 710 208
imp 2255 89
all 2256
spec 213 142 1393
mp 1927 2258 1393
= 69 51
* 69 208
* 51 208
= 2261 2262
* 813 208
= 2264 2262
= 813 51
imp 2265 2266
* 865 208
= 2268 236
= 865 5
imp 2269 2270
all 2271
spec 244 69 1393
spec 2272 51 2273
spec 2267 1 2274
= 968 55
* 813 991
= 2277 1
* 1162 5
* 51 710
* 1161 17
= 2281 1
* 51 991
= 1 2283
spec 56 710 1393
refl 2280
law 2286
subst 2284 2280 710 2285 2287
subst 2282 710 2280 2288 1393
* 5 1005
= 1 2281
* 1005 5
* 127 991
* 2293 17
= 2294 1
* 5 710
* 17 2296
* 17 991
* 127 2298
= 2299 1
* 1526 710
spec 1541 710 1547
* 69 710
* 1 991
= 2277 2304
refl 2303
law 2306
subst 2305 69 1526 1555 2307
= 1 2277
spec 1561 710 1567
subst 2309 2303 2297 2310 2307
subst 2300 2303 2301 2308 2311
subst 2300 2301 2290 2302 2312
* 17 711
* 127 1233
= 2315 330
= 1291 2304
spec 66 710 1393
spec 2317 5 2318
refl 2314
law 2320
subst 2316 711 2296 2319 2321
* 2293 1
* 127 1291
= 2323 2324
spec 1565 710 1566
spec 2325 5 2326
subst 2295 2314 2297 2322 2327
subst 2295 2297 2290 2313 2328
= 2281 1606
spec 2317 17 2318
refl 2279
law 2332
subst 2330 1162 1005 2331 2333
subst 2282 2292 2290 2329 2334
subst 2291 2279 2290 2335 2333
subst 2278 2301 2290 2302 2308
subst 2278 2290 2279 2336 2337
subst 2278 2279 2280 2289 2338
subst 2276 710 208 1393 2339
mp 2263 2275 2340
mp 2260 1393 2341
intro 2342
gen 2343
mp 2257 2259 2344
intro 2345
dne 2346
mp 1035 2254 2347
intro 2348
mp 2252 2253 2349
mp 418 1393 2350
intro 2351
gen 2352
mp 2200 2248 2353
intro 2354
dne 2355
intro 2356
intro 2357
gen 2358
intro 2359
intro 2360
intro 2361
intro 2362
gen 2363
gen 2364
gen 2365
gen 2366
gen 2367
mp 1354 2197 2368
intro 2369
spec 1099 1 1393
spec 1098 51 2371
mp 1038 2372 1393
spec 97 1 1393
mp 97 2373 2374
intro 2375
gen 2376
mp 1344 2370 2377
intro 2378
+ 51 713
= 1219 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
imp 812 2388
imp 2389 89
imp 2390 89
all 2391
= 55 51
imp 2393 89
all 2394
imp 2395 89
= 55 127
imp 2397 89
all 2398
imp 2399 89
imp 661 1038
imp 510 2401
all 2402
imp 2403 89
imp 2400 2404
imp 2405 89
imp 2406 89
imp 1034 2407
imp 2408 89
= 55 142
imp 2410 89
all 2411
imp 2412 89
imp 784 1038
imp 661 2414
all 2415
imp 2416 89
imp 2413 2417
imp 2418 89
imp 2419 89
imp 2400 2420
imp 2421 89
+ 1162 1164
+ 127 1291
= 2423 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
imp 874 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 924 2437
imp 97 2438
imp 2422 2439
= 70 710
imp 2441 89
all 2442
imp 2443 89
imp 995 510
imp 784 2445
all 2446
imp 2447 89
imp 2444 2448
imp 2449 89
imp 2450 89
imp 1104 2451
imp 2452 89
= 298 710
imp 2454 89
all 2455
imp 2456 89
= 7 991
imp 2458 89
all 2459
imp 2460 89
+ 1233 1142
* 1127 1
+ 127 2463
= 2462 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
imp 2461 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2457 2477
imp 291 2478
imp 2453 2479
all 2480
imp 995 1109
all 2482
imp 2483 89
imp 1108 2484
imp 2485 89
imp 2486 89
imp 2444 2487
imp 2488 89
* 1127 17
+ 2490 711
= 2491 714
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 812 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 622 2504
imp 291 2505
imp 2489 2506
all 2507
all 2508
spec 1253 5 1393
spec 2509 17 2510
spec 2481 51 2511
spec 2440 51 2512
imp 661 1039
all 2514
imp 2515 89
imp 97 2516
imp 2517 89
imp 2518 89
imp 2400 2519
imp 2520 89
imp 1826 2521
spec 1049 5 1393
spec 2522 17 2523
mp 1091 2524 1393
mp 2409 2513 2525
spec 97 51 1393
mp 2396 2526 2527
= 127 1823
imp 1826 924
imp 2529 2530
= 142 1088
imp 554 2457
imp 2532 2533
all 2534
spec 1273 17 1393
spec 2535 5 2536
spec 2531 1 2537
mp 1089 2538 1393
mp 554 2539 1393
mp 622 2528 2540
+ 1325 1164
+ 0 1291
= 2542 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
+ 1494 51
+ 2554 711
= 2555 1327
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
spec 2551 59 1393
* 161 161
+ 2564 1494
+ 2565 711
= 2566 1327
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
+ 2565 713
= 2555 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
* 865 865
+ 2582 51
+ 2583 1164
* 1139 1139
+ 2585 2582
+ 2586 1291
= 2584 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
+ 2586 1164
= 2595 1301
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
= 2584 1301
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2602 2609
imp 2594 2610
* 710 142
* 2612 2612
+ 2613 51
+ 2614 1142
= 2615 2464
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
+ 127 1142
+ 17 2463
= 2623 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
= 2615 2624
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2631 2638
imp 2622 2639
all 2640
* 59 59
+ 1492 2642
* 1124 5
+ 142 2644
+ 127 1131
= 2645 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
+ 127 2644
+ 17 1131
= 2654 2655
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
= 2645 2655
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2662 2669
imp 2653 2670
all 2671
all 2672
+ 2642 51
spec 742 127 1393
spec 2673 2674 2675
spec 2641 2643 2676
spec 2611 0 2677
+ 2554 713
= 2566 2679
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
+ 17 1164
= 2687 2587
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2602 2694
+ 17 1142
= 2696 2464
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2631 2703
all 2704
spec 766 127 1393
spec 2705 2643 2706
spec 2695 2674 2707
+ 51 2642
+ 51 1491
= 2710 1
* 1 365
* 1 2712
+ 51 2713
+ 1491 51
= 1 2715
= 2715 1
+ 2713 51
+ 1501 1
+ 1 1501
= 2719 2720
spec 15 2713 1393
spec 2721 51 2722
+ 1 51
= 2715 2724
= 1491 1
* 64 64
= 1575 1
* 5 64
* 1 2729
= 1533 59
= 1532 1
* 64 5
* 1526 1
* 5 70
= 2734 2735
spec 85 5 1648
spec 2736 5 2737
* 59 5
= 1549 1606
= 70 1606
spec 66 5 1393
spec 2741 1 2742
refl 2739
law 2744
subst 2740 59 64 2743 2745
= 1 1549
spec 1545 1 1546
spec 84 5 2748
subst 2747 2739 2729 2749 2745
subst 2732 2739 2733 2746 2750
subst 2732 2733 2712 2738 2751
refl 2730
law 2753
subst 2731 2729 2712 2752 2754
spec 2736 64 2737
subst 2728 2730 2713 2755 2756
* 64 59
= 1778 2734
refl 2758
law 2760
subst 2759 59 64 2743 2761
* 1 69
= 1491 2763
refl 2642
law 2765
subst 2764 59 64 2743 2766
subst 2726 2758 2727 2762 2767
subst 2726 2727 2713 2757 2768
refl 2674
law 2770
subst 2725 2642 2713 2769 2771
subst 2717 2718 2714 2723 2772
subst 2716 2674 2714 2773 2771
= 2710 298
refl 2709
law 2776
subst 2775 2642 2713 2769 2777
subst 2711 2714 2674 2774 2778
+ 51 2582
+ 2780 1291
= 2687 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
refl 2643
law 2789
+ 2564 711
= 2791 2380
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
+ 2585 1164
+ 51 1291
= 2799 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
+ 2585 17
+ 2808 1164
+ 51 17
+ 2810 1291
= 2809 2811
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2807 2818
* 991 142
* 2820 2820
+ 2821 1142
= 2822 2464
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
+ 2821 17
+ 2830 1142
+ 1276 2463
= 2831 2832
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2829 2839
all 2840
+ 148 2644
+ 1276 1131
= 2842 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2653 2850
all 2851
all 2852
spec 1288 127 1393
spec 2853 1492 2854
spec 2841 51 2855
spec 2819 2642 2856
= 2799 1301
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
spec 56 51 1393
+ 350 1291
= 2687 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
= 1309 2800
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
= 1309 1301
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
+ 2171 1291
= 2799 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2887 2895
imp 2880 2896
+ 2820 1142
+ 51 2463
= 2898 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
* 2820 127
+ 2907 1142
+ 2171 2463
= 2908 2909
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2631 2916
imp 2906 2917
all 2918
* 1127 710
+ 2920 2644
+ 142 1131
= 2921 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
* 2920 127
+ 2930 2644
+ 161 1131
= 2931 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2662 2939
imp 2929 2940
all 2941
all 2942
* 1942 5
+ 710 2944
* 1942 1
+ 142 2946
= 2945 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
+ 127 2944
+ 17 2946
= 2955 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
+ 1139 2944
+ 161 2946
= 2964 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2963 2972
imp 2954 2973
all 2974
all 2975
all 2976
spec 1323 127 1393
spec 2977 70 2978
spec 2943 51 2979
spec 2919 70 2980
spec 2897 51 2981
mp 2387 2982 1393
mp 2387 2983 1393
subst 2873 1492 1492 1765 2984
subst 2864 350 51 2865 2985
mp 2798 2857 2986
subst 2788 2643 2643 2790 2987
subst 2602 2709 2674 2779 2988
mp 2686 2708 2989
mp 2581 2678 2990
+ 1495 1491
= 746 2992
imp 2993 89
all 2994
imp 2995 89
= 713 5
imp 2997 89
all 2998
imp 2999 89
= 2687 2543
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3000 3007
spec 779 127 1393
spec 3008 2643 3009
* 127 1087
= 3011 2643
spec 2994 1087 1393
* 142 365
= 3014 1
* 1503 1087
* 1843 365
= 3017 1
+ 2713 1499
= 1 2992
= 2992 1
+ 1499 2713
+ 1 1521
= 1523 3023
spec 15 1499 1393
spec 3024 2713 3025
+ 1499 2642
+ 1521 1491
= 3028 1523
refl 3027
law 3030
subst 3029 2642 2713 2769 3031
+ 1 1491
= 2992 3033
subst 3034 1492 1499 1768 2790
subst 3021 3027 3022 3032 3035
subst 3021 3022 3019 3026 3036
subst 3020 2643 3019 3037 2790
* 1509 1087
+ 470 1456
* 3040 365
= 3041 1
* 365 1087
+ 3043 1512
+ 1513 1515
= 3045 1
+ 2713 1512
+ 1501 1515
= 3048 2719
refl 3047
law 3050
subst 3049 1512 1499 1713 3051
+ 1 1515
= 3045 3053
= 1513 1
* 1 64
* 5 3056
= 1528 1
* 59 64
* 1 1526
= 1577 3060
refl 3059
law 3062
subst 3061 59 64 2743 3063
= 1 1577
spec 84 64 2748
subst 3065 3059 3057 3066 3063
subst 3058 3059 2727 3064 3067
subst 3058 2727 2730 2756 3068
subst 3058 2730 2713 2755 3069
* 5 1087
* 5 3071
= 1591 70
= 1590 1
* 1 59
= 1596 59
refl 3075
law 3077
subst 3076 59 64 2743 3078
* 64 1
spec 2736 1 2737
* 59 1
= 1604 64
refl 3082
law 3084
subst 3083 59 64 2743 3085
= 1 1604
spec 84 1 2748
subst 3087 3082 3071 3088 3085
subst 3074 3082 3080 3086 3089
subst 3074 3080 3075 3081 3090
subst 3074 3075 3056 3079 3091
refl 3072
law 3093
subst 3073 3071 3056 3092 3094
* 470 1
* 17 70
= 3096 3097
spec 1545 5 1546
spec 3098 1087 3099
subst 3055 3072 3057 3095 3100
subst 3055 3057 2713 3070 3101
refl 3044
law 3103
subst 3054 3043 2713 3102 3104
subst 3046 3047 3019 3052 3105
* 3040 1
+ 3096 1457
= 3107 3108
+ 1456 5
* 3110 1
+ 1457 59
= 3111 3112
all 3113
spec 80 365 1393
spec 3114 470 3115
spec 3109 1087 3116
subst 3042 3044 3019 3106 3117
= 3017 2712
+ 1456 1
+ 1 1456
= 3120 3121
spec 15 470 1393
spec 3122 365 3123
refl 3016
law 3125
subst 3119 1503 1509 3124 3126
subst 3018 3039 3019 3118 3127
subst 3018 3019 2643 3038 3128
= 2712 3017
subst 1809 127 1503 1393 1815
subst 3130 1503 127 3131 3126
subst 3015 3016 2643 3129 3132
mp 3012 3013 3133
intro 3134
mp 2996 3010 3135
mp 2573 2991 3136
mp 2562 2563 3137
intro 3138
intro 3139
mp 2387 1393 1393
intro 3141
intro 3142
mp 2389 1393 3143
intro 3144
dne 3145
mp 2387 3140 3146
intro 3147
mp 812 1393 1393
intro 3149
intro 3150
mp 2389 1393 3151
intro 3152
dne 3153
mp 812 3148 3154
intro 3155
mp 2390 3156 1393
mp 2553 1393 3157
intro 3158
gen 3159
mp 2392 2541 3160
intro 3161
dne 3162
intro 3163
imp 784 259
imp 661 3165
all 3166
imp 1826 3167
imp 2529 3168
imp 995 259
imp 510 3170
all 3171
imp 554 3172
imp 2532 3173
all 3174
spec 1095 17 1393
spec 3175 5 3176
spec 3169 1 3177
mp 1089 3178 1393
mp 554 3179 1393
mp 1091 3164 3180
intro 3181
intro 3182
gen 3183
gen 3184
gen 3185
mp 1342 2379 3186
intro 3187
+ 865 1164
= 3189 1310
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
+ 865 1291
= 1309 3197
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
+ 2612 2463
= 2898 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
+ 2612 1142
= 3213 2624
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
= 2898 2624
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3220 3227
imp 3212 3228
= 2921 2646
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
= 2921 2655
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 2662 3243
imp 3236 3244
all 3245
+ 142 2944
+ 127 2946
= 3247 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
= 3247 2956
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 2963 3262
imp 3255 3263
all 3264
all 3265
spec 742 142 1393
spec 3266 163 3267
spec 3246 69 3268
spec 3229 70 3269
+ 991 1142
+ 710 2463
= 3271 3272
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
+ 1162 2463
= 2462 3280
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3279 3287
+ 1127 2644
= 3289 2646
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
+ 2490 2644
+ 813 1131
= 3297 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3296 3305
all 3306
+ 161 2944
+ 813 2946
= 3308 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3255 3316
all 3317
all 3318
spec 1231 142 1393
spec 3319 127 3320
spec 3307 17 3321
spec 3288 5 3322
mp 1299 3323 1393
mp 3204 3270 3324
+ 142 1142
= 3326 2464
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
+ 1010 1142
+ 1015 2463
= 3334 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3333 3342
+ 710 2644
= 3344 2646
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
+ 1005 2644
+ 1015 1131
= 3352 3353
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3351 3360
all 3361
+ 1010 2944
+ 1015 2946
= 3363 3364
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3255 3371
all 3372
all 3373
spec 1217 142 1393
spec 3374 5 3375
spec 3362 1 3376
spec 3343 17 3377
mp 1308 3378 1393
mp 3196 3325 3379
intro 3380
intro 3381
gen 3382
gen 3383
gen 3384
gen 3385
gen 3386
mp 1324 3188 3387
intro 3388
+ 710 127
+ 3390 1164
+ 142 127
+ 3392 1291
= 3391 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
+ 991 142
+ 3401 1142
+ 710 142
+ 3403 2463
= 3402 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
+ 3390 1233
= 3412 3393
imp 3413 89
all 3414
imp 3415 89
spec 3409 5 1393
spec 3414 1 1393
= 3412 1
+ 712 17
+ 710 1233
+ 3421 127
= 3422 1
+ 714 17
+ 142 1164
+ 3425 127
= 3426 1
* 1 710
+ 17 127
+ 3428 3429
+ 3392 1164
= 1 3431
= 3431 1
+ 3429 3428
+ 127 142
* 5 991
+ 3435 3436
= 3437 1
+ 3428 127
+ 17 3439
+ 3436 1
+ 127 3441
+ 3436 128
= 3442 3443
+ 142 8
+ 5 143
= 3445 3446
all 3447
spec 34 17 1393
spec 3448 3428 3449
spec 3444 127 3450
+ 127 3428
+ 17 3452
+ 142 3436
+ 127 3454
= 3455 128
+ 1 142
= 143 3457
spec 15 127 1393
spec 3458 3428 3459
refl 3453
law 3461
subst 3456 3452 3439 3460 3462
+ 3435 1
+ 127 143
= 3464 3465
+ 142 5
+ 3467 1
= 3468 3445
all 3469
spec 23 17 1393
spec 3470 127 3471
spec 3466 3428 3472
subst 3438 3453 3440 3463 3473
subst 3438 3440 3430 3451 3474
+ 3429 713
+ 3435 1164
= 3477 3464
spec 2317 1 2318
refl 3476
law 3480
subst 3478 713 3428 3479 3481
+ 1 1164
= 3431 3483
spec 3458 17 3459
refl 1277
law 3486
subst 3484 1276 3429 3485 3487
subst 3433 3476 3434 3482 3488
subst 3433 3434 3430 3475 3489
subst 3432 1277 3430 3490 3487
+ 3439 17
+ 3436 142
+ 3493 127
= 3494 1
+ 3428 1276
+ 3436 3392
= 3497 3441
refl 3496
law 3499
subst 3498 1276 3429 3485 3500
+ 3493 1
+ 3436 143
= 3502 3503
* 17 1127
+ 3505 5
+ 3506 1
+ 3505 8
= 3507 3508
all 3509
spec 23 3428 1393
spec 3510 127 3511
spec 3504 17 3512
subst 3495 3496 3430 3501 3513
+ 1 127
= 3426 3515
= 3425 1
= 3425 143
refl 714
law 3519
subst 3518 713 3428 3479 3520
subst 3517 3452 3439 3460 3521
refl 3424
law 3523
subst 3516 714 3439 3522 3524
subst 3427 3492 3430 3514 3525
subst 3427 3430 1277 3491 3526
= 3422 3515
refl 3420
law 3529
subst 3528 712 714 1393 3530
subst 3423 3424 1277 3527 3531
+ 17 142
+ 2296 3533
= 1 3422
+ 2296 142
+ 3536 17
+ 2298 710
+ 3538 127
= 3539 1
+ 2296 148
+ 2298 3390
+ 2298 1
= 3542 3543
+ 710 1
+ 1 710
= 3545 3546
spec 15 142 1393
spec 3547 17 3548
refl 3541
law 3550
subst 3544 148 3533 3549 3551
+ 3538 1
+ 2298 3545
= 3553 3554
* 127 1127
+ 3556 5
+ 3557 1
+ 3556 8
= 3558 3559
all 3560
spec 23 2296 1393
spec 3561 142 3562
spec 3555 17 3563
subst 3540 3541 3534 3552 3564
= 3421 1
+ 142 2296
spec 3547 2296 3548
= 3421 3545
refl 712
law 3570
subst 3569 711 2296 2319 3571
subst 3566 3567 3536 3568 3572
subst 3528 712 3536 3573 3530
subst 3423 3537 3534 3565 3574
subst 3535 3420 3534 3575 3530
+ 3533 2296
+ 127 710
+ 3578 2298
= 3579 1
+ 17 3536
+ 127 3543
+ 2298 128
= 3582 3583
spec 3448 2296 3449
spec 3584 142 3585
+ 17 3567
+ 710 2298
+ 127 3588
= 3589 128
refl 3587
law 3591
subst 3590 3567 3536 3568 3592
+ 3578 1
+ 127 3545
= 3594 3595
spec 3470 142 3471
spec 3596 2296 3597
subst 3580 3587 3581 3593 3598
subst 3580 3581 3534 3586 3599
+ 3533 711
+ 3578 1233
= 3602 3594
refl 3601
law 3604
subst 3603 711 2296 2319 3605
+ 1 1233
= 3412 3607
refl 1275
law 3609
subst 3608 148 3533 3549 3610
subst 3419 3601 3577 3606 3611
subst 3419 3577 3534 3600 3612
subst 3419 3534 3420 3576 3613
subst 3419 3420 1277 3532 3614
mp 1278 3418 3615
intro 3616
mp 3416 3417 3617
intro 3618
mp 3411 1393 3619
intro 3620
gen 3621
mp 717 1393 3622
intro 3623
dne 3624
mp 3400 1393 3625
intro 3626
gen 3627
mp 720 1393 3628
intro 3629
dne 3630
intro 3631
gen 3632
gen 3633
gen 3634
gen 3635
mp 1289 3389 3636
intro 3637
= 0 17
imp 3639 89
= 2 127
imp 3641 89
all 3642
imp 3643 89
= 0 1
imp 3645 89
imp 3646 302
imp 112 3647
spec 225 0 1393
spec 3648 17 3649
spec 112 17 1393
mp 3644 3650 3651
imp 258 1266
all 3653
subst 1826 1 0 1393 1393
subst 3654 5 0 1393 3655
mp 1268 1393 3656
intro 3657
mp 206 1393 1393
intro 3659
intro 3660
mp 1261 1393 3661
intro 3662
dne 3663
mp 206 3658 3664
intro 3665
mp 292 1393 1393
intro 3667
intro 3668
mp 1261 1393 3669
intro 3670
dne 3671
mp 292 3666 3672
intro 3673
= 0 1823
imp 616 207
imp 3676 89
imp 3675 3677
spec 1264 5 1393
spec 3678 1 3679
subst 617 17 0 1393 2042
subst 3645 17 1088 1393 3681
mp 1260 3680 3682
mp 1262 3674 3683
intro 3684
refl 0
law 3686
subst 206 0 17 1393 3687
mp 616 3685 3688
intro 3689
mp 3640 3652 3690
intro 3691
intro 3692
gen 3693
gen 3694
gen 3695
mp 1274 3638 3696
intro 3697
= 0 51
= 298 51
imp 3700 89
all 3701
imp 3702 89
imp 302 3646
spec 204 0 1393
spec 3704 51 3705
spec 578 0 1393
mp 3703 3706 3707
imp 49 89
all 3709
imp 3710 89
spec 1267 0 1393
spec 92 0 1393
mp 3711 3712 3713
mp 3711 3714 3713
mp 3699 3708 3715
intro 3716
mp 1269 3698 3717
intro 3718
= 2 17
imp 3720 89
all 3721
imp 3722 89
= 25 0
imp 3724 89
all 3725
imp 3726 89
= 8 127
imp 3728 89
all 3729
imp 3730 89
imp 3731 881
imp 136 3732
spec 229 5 1393
spec 3733 0 3734
= 471 0
imp 3736 89
all 3737
imp 3738 89
= 25 470
imp 3740 89
all 3741
imp 3742 89
= 128 1456
imp 3744 89
all 3745
imp 3746 89
= 3120 5
imp 3748 89
all 3749
imp 3750 89
imp 3751 136
imp 3747 3752
= 143 17
imp 3754 89
all 3755
imp 3756 89
= 143 5
imp 3758 89
all 3759
imp 3760 89
imp 123 3761
imp 3757 3762
all 3763
spec 140 5 1393
spec 3764 365 3765
spec 3753 0 3766
spec 1258 5 1393
mp 3743 3767 3768
+ 1503 1
= 3770 0
imp 3771 89
all 3772
imp 3773 89
= 471 1503
imp 3775 89
all 3776
imp 3777 89
= 3120 1843
imp 3779 89
all 3780
imp 3781 89
+ 1843 1
= 3783 5
imp 3784 89
all 3785
imp 3786 89
imp 3787 3751
imp 3782 3788
+ 1467 1
= 3790 17
imp 3791 89
all 3792
imp 3793 89
= 3790 5
imp 3795 89
all 3796
imp 3797 89
imp 123 3798
imp 3794 3799
all 3800
spec 140 365 1393
spec 3801 1088 3802
spec 3789 0 3803
spec 3776 1087 1393
mp 1822 3805 1868
intro 3806
mp 3778 3804 3807
= 1088 0
= 1503 1
imp 3810 3787
spec 125 1088 1393
spec 3811 0 3812
subst 206 0 1088 1393 3687
subst 3810 1088 0 3814 1868
mp 3809 3813 3815
mp 3774 3808 3816
mp 3739 3769 3817
mp 3727 3735 3818
spec 112 5 1393
mp 3723 3819 3820
mp 292 1393 3821
spec 229 1 1393
spec 228 0 3823
= 374 0
imp 3825 89
all 3826
imp 3827 89
= 471 5
imp 3829 89
all 3830
imp 3831 89
imp 3832 123
imp 3743 3833
spec 140 1 1393
spec 139 1087 3835
spec 3834 0 3836
spec 1258 1 1393
mp 1258 3837 3838
+ 1509 1
= 3840 0
imp 3841 89
all 3842
imp 3843 89
= 374 1509
imp 3845 89
all 3846
imp 3847 89
= 471 3040
imp 3849 89
all 3850
imp 3851 89
+ 3040 1
= 3853 5
imp 3854 89
all 3855
imp 3856 89
imp 3857 3832
imp 3852 3858
= 3120 17
imp 3860 89
all 3861
imp 3862 89
imp 123 3751
imp 3863 3864
all 3865
spec 140 1087 1393
spec 3866 1507 3867
spec 3859 0 3868
= 1507 1507
spec 3846 365 1393
refl 1507
law 3872
mp 3870 3871 3873
intro 3874
mp 3848 3869 3875
= 1507 0
= 1509 1
imp 3878 3857
spec 125 1507 1393
spec 3879 0 3880
= 1 1503
subst 3882 1088 1507 1735 1868
subst 3878 1088 0 3814 3883
mp 3877 3881 3884
mp 3844 3876 3885
mp 3828 3839 3886
mp 560 3824 3887
spec 112 1 1393
mp 112 3888 3889
mp 206 3822 3890
intro 3891
intro 3892
gen 3893
gen 3894
mp 1265 3719 3895
intro 3896
* 5 51
+ 3898 1
= 3899 365
imp 3900 89
all 3901
imp 3902 89
= 8 3898
imp 3904 89
all 3905
imp 3906 89
* 17 51
= 25 3908
imp 3909 89
all 3910
imp 3911 89
+ 3908 1
= 3913 5
imp 3914 89
all 3915
imp 3916 89
imp 3917 123
imp 3912 3918
spec 139 52 3835
spec 3919 1087 3920
= 1 52
spec 125 1 1393
spec 124 52 3923
= 1 3898
spec 53 1 1393
refl 52
law 3927
subst 3925 52 1 3926 3928
mp 3922 3924 3929
mp 3907 3921 3930
= 3913 470
imp 3932 89
all 3933
imp 3934 89
imp 3832 3917
imp 3935 3936
* 127 51
+ 3938 1
= 3939 17
imp 3940 89
all 3941
imp 3942 89
= 3939 5
imp 3944 89
all 3945
imp 3946 89
imp 123 3947
imp 3943 3948
all 3949
spec 140 52 1393
spec 3950 1087 3951
spec 3937 1087 3952
= 25 17
imp 3954 89
all 3955
imp 3956 89
= 3913 69
imp 3958 89
all 3959
imp 3960 89
imp 302 3961
imp 3957 3962
= 128 127
imp 3964 89
all 3965
imp 3966 89
= 814 163
imp 3968 89
all 3969
imp 3970 89
imp 123 3971
imp 3967 3972
all 3973
spec 172 1 1393
spec 171 1 3975
spec 3974 51 3976
spec 3963 1 3977
spec 107 1 1393
mp 107 3978 3979
spec 3648 1 3649
mp 112 3981 3889
subst 206 0 1 1393 3687
mp 206 1393 3983
intro 3984
mp 3646 3982 3985
mp 302 3980 3986
mp 3903 3953 3987
= 1087 1087
= 365 1
imp 3990 3832
spec 125 1087 1393
spec 3991 1087 3992
refl 1087
law 3994
mp 3989 3993 3995
mp 378 3988 3996
mp 3903 3931 3997
mp 1258 1393 3998
intro 3999
= 1 1087
spec 124 1087 3923
refl 1
law 4003
subst 261 1 0 1393 4004
= 1 344
refl 344
law 4007
subst 4006 344 0 2021 4008
subst 4001 0 1 4005 4009
mp 4001 4002 4010
mp 1258 1393 4011
intro 4012
mp 207 4000 4013
intro 4014
dne 4015
gen 4016
mp 1259 3897 4017
intro 4018
+ 2490 1164
= 4020 1292
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
imp 874 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
+ 710 1291
= 4020 4034
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 995 258
imp 1889 4044
all 4045
imp 4046 89
imp 784 4047
imp 4048 89
imp 4049 89
imp 995 4050
imp 4051 89
+ 1129 1142
= 4053 2464
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 2457 4063
imp 4052 4064
imp 1916 662
all 4066
imp 4067 89
imp 258 4068
imp 4069 89
imp 4070 89
imp 1889 4071
imp 4072 89
* 1942 17
+ 4074 744
= 4075 756
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 443 4085
imp 4073 4086
all 4087
spec 1203 142 1393
spec 4088 127 4089
spec 4065 17 4090
mp 1004 4091 1393
mp 924 4092 1393
= 4053 3272
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
imp 2461 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
= 710 0
= 1 1526
imp 4107 4108
= 298 991
imp 4110 89
all 4111
imp 4112 89
+ 1291 5
= 4114 1015
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 2461 4119
imp 4120 89
imp 4113 4121
imp 4122 89
imp 4109 4123
imp 4124 89
imp 4125 89
all 4126
= 1 1015
imp 292 4128
* 127 142
= 641 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 317 4135
imp 4136 89
imp 443 4137
imp 4138 89
imp 4129 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
spec 656 64 1393
spec 4144 142 4145
= 7 1127
imp 4147 89
all 4148
imp 4149 89
+ 4074 2644
+ 991 1131
= 4151 4152
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 4150 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
spec 4163 1 1393
mp 4122 1393 1393
intro 4167
intro 4168
mp 4124 1393 4169
intro 4170
dne 4171
mp 4113 4172 1393
mp 2461 1393 1393
intro 4174
intro 4175
mp 4120 4173 4176
intro 4177
dne 4178
mp 2461 1393 4179
* 1124 4130
+ 4181 1142
= 4182 3272
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
+ 4181 2463
= 4053 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
* 1942 127
+ 4198 2644
* 142 710
* 1942 4200
+ 4201 1131
= 4199 4202
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
+ 4201 2644
= 4210 2655
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
= 4199 2655
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4217 4224
imp 4209 4225
* 1968 142
+ 4227 2944
= 4228 3248
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
= 4228 2956
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 2963 4242
imp 4235 4243
all 4244
* 991 1526
* 1968 5
+ 142 4247
* 1968 1
+ 127 4249
= 4248 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
+ 127 4247
+ 17 4249
= 4258 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
= 4248 4259
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 4266 4273
imp 4257 4274
all 4275
all 4276
spec 742 710 1393
spec 4277 1291 4278
spec 4245 4246 4279
spec 4226 127 4280
+ 4130 2463
= 2696 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
+ 4200 1131
= 2654 4290
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
+ 1015 2644
* 17 4200
+ 4299 1131
= 4298 4300
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4297 4307
+ 1010 4247
+ 1015 4249
= 4309 4310
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4257 4317
all 4318
all 4319
spec 1217 710 1393
spec 4320 1 4321
spec 3373 1526 4322
spec 4308 991 4323
= 991 0
imp 4325 4128
= 298 1127
imp 4327 89
all 4328
imp 4329 89
+ 2463 5
= 4331 4130
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 4150 4336
imp 4337 89
imp 4330 4338
imp 4339 89
imp 4326 4340
imp 4341 89
+ 17 2644
= 4343 4290
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4342 4350
= 1 4130
imp 292 4352
= 641 4200
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 317 4358
imp 4359 89
imp 443 4360
imp 4361 89
imp 4353 4362
imp 4363 89
* 710 991
+ 4365 330
= 698 4366
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4364 4373
all 4374
spec 916 1526 1393
spec 4375 710 4376
spec 4351 1 4377
mp 4125 4378 1393
mp 4289 4324 4379
mp 4197 4281 4380
+ 2920 1131
= 4343 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
* 1164 17
* 2490 127
= 4391 1
* 5 2298
* 1127 1015
= 1 4394
= 4394 1
* 5 1233
* 17 1137
= 4398 70
* 1 1127
= 2463 4400
spec 66 991 1393
spec 4401 17 4402
refl 4397
law 4404
subst 4399 1233 2298 4403 4405
* 3436 17
* 3505 1
* 17 2463
= 4408 4409
spec 1545 991 1546
spec 4410 17 4411
= 4391 1551
spec 4401 5 4402
refl 4390
law 4415
subst 4413 1164 3436 4414 4416
= 1 4391
* 2490 1
* 1127 70
= 4419 4420
* 2644 1
* 1124 59
= 4422 4423
all 4424
spec 86 991 1393
spec 4425 5 4426
spec 4421 17 4427
subst 4418 4390 4246 4428 4416
subst 4396 4390 4407 4417 4429
subst 4396 4407 4397 4412 4430
subst 4396 4397 4393 4406 4431
refl 4246
law 4433
subst 4395 4246 4393 4432 4434
* 3505 127
= 4436 1
subst 4437 4397 4393 4406 4412
subst 4392 4407 4393 4438 4417
subst 4392 4393 4246 4435 4439
* 1124 127
+ 4441 1142
+ 991 2463
= 4442 4443
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
* 1942 142
+ 4451 2644
+ 1127 1131
= 4452 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
* 4451 17
+ 4461 2644
+ 2490 1131
= 4462 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4460 4470
* 1968 710
+ 4472 2944
= 4473 3248
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
* 4472 17
+ 4481 2944
= 4482 3309
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4480 4489
all 4490
+ 161 4247
+ 813 4249
= 4492 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4257 4500
all 4501
all 4502
spec 1231 710 1393
spec 4503 1164 4504
spec 4491 142 4505
spec 4471 17 4506
mp 4450 4507 1393
subst 4389 4390 4246 4440 4508
subst 4217 161 127 1393 4509
mp 4189 4381 4510
mp 4100 4180 4511
intro 4512
mp 4103 4166 4513
intro 4514
mp 4165 1393 4515
intro 4516
gen 4517
mp 4127 4146 4518
intro 4519
dne 4520
mp 4106 1393 4521
intro 4522
gen 4523
mp 4043 4093 4524
intro 4525
dne 4526
mp 4033 1393 4527
intro 4528
gen 4529
mp 290 1393 4530
intro 4531
dne 4532
intro 4533
intro 4534
intro 4535
gen 4536
gen 4537
gen 4538
gen 4539
mp 1254 4019 4540
intro 4541
* 991 813
+ 1139 4543
= 4544 3197
imp 4545 89
all 4546
imp 4547 89
spec 3210 69 1393
* 710 69
+ 161 4550
* 710 70
+ 813 4552
= 4551 4553
spec 4546 70 1393
= 4544 1
* 712 17
* 3421 127
= 4558 1
* 714 17
* 3425 127
= 4561 1
* 1 1005
+ 4563 1015
* 991 163
+ 865 4565
= 1 4566
= 4566 1
+ 1015 4563
+ 4130 1
+ 1 4130
= 4570 4571
spec 15 1015 1393
spec 4572 4563 4573
+ 1015 4552
+ 4130 4565
= 4576 4570
= 4565 1
* 710 1606
* 991 1634
= 4580 1
* 1 1162
* 5 1161
= 4583 59
refl 4582
law 4585
subst 4584 1162 1005 2331 4586
* 3428 17
* 3436 1
* 5 1291
= 4589 4590
spec 85 710 1648
spec 4591 17 4592
* 713 17
* 1164 127
= 4595 1551
refl 4594
law 4597
subst 4596 713 3428 3479 4598
= 1 4595
* 1164 1
* 991 59
= 4601 4602
* 1142 1
* 1127 59
= 4604 4605
all 4606
spec 86 710 1393
spec 4607 1 4608
spec 4603 17 4609
subst 4600 4594 4579 4610 4598
subst 4581 4594 4588 4599 4611
subst 4581 4588 4582 4593 4612
subst 4581 4582 4563 4587 4613
= 4565 1291
refl 4552
law 4616
subst 4615 70 1606 1654 4617
subst 4578 4579 4563 4614 4618
refl 4575
law 4620
subst 4577 4552 4563 4619 4621
+ 1 4565
= 4566 4623
* 1 142
= 746 4625
spec 66 127 1393
spec 4626 17 4627
refl 4553
law 4629
subst 4624 813 1015 4628 4630
subst 4568 4575 4569 4622 4631
subst 4568 4569 4564 4574 4632
subst 4567 4553 4564 4633 4630
* 3439 17
* 3493 127
= 4636 1
+ 4588 813
* 3436 127
+ 4639 865
= 4640 1
+ 4563 813
* 5 2293
+ 4643 865
+ 4643 1
= 4644 4645
refl 4642
law 4647
subst 4646 813 1015 4628 4648
+ 1 865
= 4640 4650
= 4639 1
subst 4652 4582 4563 4587 4593
refl 4638
law 4654
subst 4651 4588 4563 4653 4655
subst 4641 4642 4564 4649 4656
* 3493 1
+ 4589 746
= 4658 4659
* 3506 1
+ 4408 59
= 4661 4662
all 4663
spec 80 3428 1393
spec 4664 127 4665
spec 4660 17 4666
subst 4637 4638 4564 4657 4667
= 4561 1551
refl 4560
law 4670
subst 4669 714 3439 3522 4671
subst 4562 4635 4564 4668 4672
subst 4562 4564 4553 4634 4673
= 4558 1551
refl 4557
law 4676
subst 4675 712 714 1393 4677
subst 4559 4560 4553 4674 4678
+ 2290 1010
= 1 4558
* 3536 17
* 3538 127
= 4683 1
* 2296 17
+ 4685 161
* 2298 127
+ 4687 1139
= 4688 1
+ 2290 161
* 17 2293
+ 4691 1139
+ 4691 1
= 4692 4693
= 713 3428
spec 66 142 1393
spec 4695 17 4696
refl 4690
law 4698
subst 4694 161 1010 4697 4699
= 4688 1140
= 4687 1
* 5 1162
* 17 1161
= 4704 70
refl 4703
law 4706
subst 4705 1162 1005 2331 4707
* 2298 1
* 17 1291
= 4709 4710
spec 1545 710 1546
spec 4711 17 4712
subst 4702 4703 2290 4708 4713
refl 4686
law 4715
subst 4701 4685 2290 4714 4716
subst 4689 4690 4680 4700 4717
* 3538 1
+ 4709 713
= 4719 4720
* 3557 1
* 3556 1
+ 4723 59
= 4722 4724
all 4725
spec 80 2296 1393
spec 4726 142 4727
spec 4721 17 4728
subst 4684 4686 4680 4718 4729
subst 4675 712 3536 3573 4677
subst 4559 4682 4680 4730 4731
subst 4681 4557 4680 4732 4677
+ 1010 2290
* 127 710
+ 4735 1
+ 1 4735
= 4736 4737
spec 15 1010 1393
spec 4738 2290 4739
+ 1010 4550
+ 4735 4543
= 4742 4736
= 4543 1
* 710 1526
* 991 1015
= 4746 1
* 711 17
* 1233 127
= 4749 1551
refl 4748
law 4751
subst 4750 711 2296 2319 4752
= 1 4749
* 991 70
= 2232 4755
spec 4607 5 4608
spec 4756 17 4757
subst 4754 4748 4745 4758 4752
subst 4747 4748 4685 4753 4759
subst 4747 4685 4703 4713 4760
subst 4747 4703 2290 4708 4761
= 4543 1291
refl 4550
law 4764
subst 4763 69 1526 1555 4765
subst 4744 4745 2290 4762 4766
refl 4741
law 4768
subst 4743 4550 2290 4767 4769
+ 1 4543
= 4544 4771
refl 4551
law 4773
subst 4772 161 1010 4697 4774
subst 4556 4741 4734 4770 4775
subst 4556 4734 4680 4740 4776
subst 4556 4680 4557 4733 4777
subst 4556 4557 4553 4679 4778
mp 4554 4555 4779
intro 4780
mp 4548 4549 4781
intro 4782
mp 3212 1393 4783
intro 4784
gen 4785
mp 717 1393 4786
intro 4787
dne 4788
mp 3204 1393 4789
intro 4790
gen 4791
mp 720 1393 4792
intro 4793
dne 4794
intro 4795
gen 4796
gen 4797
gen 4798
gen 4799
mp 1232 4542 4800
intro 4801
+ 4735 1164
+ 4130 1291
= 4803 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
* 142 991
+ 4812 1142
+ 4200 2463
= 4813 4814
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
= 4742 4804
imp 4822 89
all 4823
imp 4824 89
spec 4819 69 1393
= 4741 4575
spec 4823 70 1393
= 4742 1
* 17 712
* 127 3421
= 4831 1
* 17 714
* 127 3425
= 4834 1
= 1 4576
= 4576 1
subst 4837 4569 4564 4574 4622
subst 4836 4575 4564 4838 4621
* 17 3439
* 127 3493
= 4841 1
* 17 3428
+ 4843 1015
* 127 3436
+ 4845 4130
= 4846 4571
= 4845 1
* 1606 710
spec 1647 710 1649
* 70 710
* 163 991
= 4852 2304
refl 4851
law 4854
subst 4853 70 1606 1654 4855
= 1 4852
spec 1544 710 1659
subst 4857 4851 4843 4858 4855
subst 4848 4851 4849 4856 4859
subst 4848 4849 4563 4850 4860
refl 4844
law 4862
subst 4847 4843 4563 4861 4863
* 127 3441
+ 4845 330
= 4865 4866
* 142 8
+ 744 746
= 4868 4869
all 4870
spec 74 17 1393
spec 4871 3428 4872
spec 4867 127 4873
subst 4842 4844 4564 4864 4874
= 4834 330
refl 4833
law 4877
subst 4876 714 3439 3522 4878
subst 4835 4840 4564 4875 4879
subst 4835 4564 4575 4839 4880
= 4831 330
refl 4830
law 4883
subst 4882 712 714 1393 4884
subst 4832 4833 4575 4881 4885
= 1 4831
* 17 3536
* 127 3538
= 4889 1
+ 2297 1010
+ 2299 4735
= 4892 4737
refl 4891
law 4894
subst 4893 2297 2290 2313 4895
* 127 3543
+ 2299 330
= 4897 4898
spec 4871 2296 4872
spec 4899 142 4900
subst 4890 4891 4680 4896 4901
subst 4882 712 3536 3573 4884
subst 4832 4888 4680 4902 4903
subst 4887 4830 4680 4904 4884
subst 4829 4734 4680 4740 4770
subst 4829 4680 4830 4905 4906
subst 4829 4830 4575 4886 4907
mp 4827 4828 4908
intro 4909
mp 4825 4826 4910
intro 4911
mp 4821 1393 4912
intro 4913
gen 4914
mp 717 1393 4915
intro 4916
dne 4917
mp 4811 1393 4918
intro 4919
gen 4920
mp 720 1393 4921
intro 4922
dne 4923
intro 4924
gen 4925
gen 4926
gen 4927
gen 4928
mp 1218 4802 4929
intro 4930
+ 1137 1233
+ 1142 1291
+ 4933 142
= 4932 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 948 4947
imp 995 662
all 4949
imp 4950 89
imp 258 4951
imp 4952 89
imp 4953 89
imp 784 4954
imp 4955 89
+ 4441 1162
+ 2644 713
+ 4958 142
= 4957 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4956 4972
all 4973
spec 1187 17 1393
spec 4974 5 4975
spec 4948 1 4976
mp 670 4977 1393
+ 142 713
= 1234 4979
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4043 89
= 4053 4443
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
= 4151 4453
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
= 991 208
imp 5011 89
all 5012
spec 573 710 1393
mp 4113 5014 1393
* 1968 17
+ 5016 2944
+ 1124 2946
= 5017 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
+ 991 1010
* 1942 5029
+ 5030 2644
= 5031 4453
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
+ 142 1606
spec 5026 5039 1393
+ 710 1634
* 1124 5041
* 1127 142
+ 5042 5043
= 5044 4443
imp 5045 89
all 5046
imp 5047 89
spec 5036 127 1393
* 1127 5039
+ 5050 1161
+ 2490 5
* 991 5052
+ 710 5053
= 5051 5054
spec 5046 5052 1393
= 5044 1
+ 5043 1161
* 2463 17
+ 5058 5059
+ 1125 5043
* 2644 127
+ 5061 5062
= 5063 1
+ 4020 710
+ 5065 5059
+ 4441 1606
+ 5067 991
+ 5068 5062
+ 4441 17
* 1 5070
+ 991 5071
= 5069 5072
= 1 1127
refl 991
law 5075
subst 5074 991 208 1393 5076
* 6 17
+ 4441 5078
+ 5079 991
+ 5080 5062
= 5081 1
* 1 3505
+ 3505 710
+ 5 5084
+ 5083 5085
+ 64 5086
* 208 5052
+ 710 5088
* 6 5070
+ 991 5090
= 1 5091
= 5091 1
+ 5 3505
+ 5083 5094
+ 64 5095
+ 710 5096
* 127 1124
* 5 5098
+ 17 5098
+ 5099 5100
+ 1526 5101
+ 991 5102
= 5103 1
+ 710 5095
+ 64 5105
+ 991 5101
+ 1526 5107
+ 1526 1
= 5108 5109
= 5107 1
+ 710 5094
+ 5083 5112
+ 991 5100
+ 5099 5114
+ 5099 1
= 5115 5116
= 5114 1
+ 710 3505
+ 5 5119
+ 991 5098
+ 17 5121
= 5122 25
+ 991 1
+ 1 991
= 5124 5125
spec 15 710 1393
spec 5126 3505 5127
refl 5120
law 5129
subst 5123 5119 5084 5128 5130
+ 991 25
+ 17 5124
= 5132 5133
+ 1127 8
+ 1127 1
+ 5 5136
= 5135 5137
all 5138
spec 34 710 1393
spec 5139 5 5140
spec 5134 3505 5141
subst 5118 5120 5085 5131 5142
refl 5113
law 5144
subst 5117 5112 5085 5143 5145
+ 991 5116
+ 5099 5124
= 5147 5148
spec 5139 5083 5140
spec 5149 5094 5150
subst 5111 5113 5086 5146 5151
refl 5106
law 5153
subst 5110 5105 5086 5152 5154
+ 991 5109
+ 1526 5124
= 5156 5157
spec 5139 64 5140
spec 5158 5095 5159
subst 5104 5106 5087 5155 5160
= 5091 5124
= 5090 1
* 298 5094
+ 51 5
* 5165 5100
= 5166 1
+ 64 5083
+ 5094 5168
+ 1526 5099
+ 5100 5170
= 5171 1
+ 5083 3505
+ 64 5173
+ 5 5174
+ 5099 5098
+ 1526 5176
+ 17 5177
= 5178 1
+ 5 5173
+ 64 5180
+ 17 5176
+ 1526 5182
= 5183 5109
+ 17 5116
+ 5099 25
= 5185 5186
+ 127 8
+ 5 128
= 5188 5189
all 5190
spec 34 5 1393
spec 5191 5083 5192
spec 5187 3505 5193
refl 5181
law 5195
subst 5184 5180 5095 5194 5196
+ 17 5109
+ 1526 25
= 5198 5199
spec 5191 64 5192
spec 5200 5173 5201
subst 5179 5181 5096 5197 5202
+ 3505 5168
+ 5 5204
+ 5098 5170
+ 17 5206
= 5207 25
= 5206 1
+ 3505 5083
+ 64 5210
+ 5098 5099
+ 1526 5212
= 5213 5109
+ 5098 1
+ 1 5098
= 5215 5216
spec 15 3505 1393
spec 5217 5083 5218
refl 5211
law 5220
subst 5214 5210 5173 5219 5221
+ 5098 5109
+ 1526 5215
= 5223 5224
* 142 1942
+ 5226 8
+ 5226 1
+ 5 5228
= 5227 5229
all 5230
spec 34 3505 1393
spec 5231 64 5232
spec 5225 5083 5233
subst 5209 5211 5174 5222 5234
refl 5205
law 5236
subst 5208 5204 5174 5235 5237
+ 5100 1
+ 17 5215
= 5239 5240
= 174 5188
all 5242
spec 23 5 1393
spec 5243 3505 5244
spec 5241 5168 5245
subst 5172 5205 5175 5238 5246
subst 5172 5175 5096 5203 5247
* 51 5094
* 1 5094
+ 5249 5250
* 51 5100
* 5 5100
+ 5252 5253
= 5254 1
+ 5094 5250
+ 5100 5253
= 5257 5239
* 5 25
+ 1526 59
= 5259 5260
spec 74 1 1393
spec 73 5 5262
spec 5261 3505 5263
refl 5256
law 5265
subst 5258 5250 5168 5264 5266
+ 1 5253
= 5254 5268
= 5252 1
* 51 3505
+ 1355 5271
* 51 5098
+ 2171 5273
= 5274 1
+ 5 5271
+ 17 5273
= 5277 25
spec 56 3505 1393
refl 5276
law 5280
subst 5278 5271 3505 5279 5281
+ 1 5273
= 5274 5283
refl 5272
law 5285
subst 5284 1355 5 2175 5286
subst 5275 5276 5094 5282 5287
* 51 25
+ 2171 55
= 5289 5290
* 51 8
+ 1355 55
= 5292 5293
all 5294
spec 74 51 1393
spec 5295 5 5296
spec 5291 3505 5297
subst 5270 5272 5094 5288 5298
refl 5251
law 5300
subst 5269 5249 5094 5299 5301
subst 5255 5256 5169 5267 5302
* 5165 1
+ 55 59
= 5304 5305
all 5306
spec 80 51 1393
spec 5307 1 5308
spec 5306 5094 5309
subst 5167 5251 5169 5303 5310
subst 5167 5169 5096 5248 5311
* 298 5052
* 5165 5070
= 5314 5304
= 5070 1
spec 5217 5 5218
= 5070 42
* 1 1124
= 1131 5319
spec 66 1127 1393
spec 5320 17 5321
refl 5052
law 5323
subst 5318 2490 3505 5322 5324
subst 5316 3506 5094 5317 5325
refl 5313
law 5327
subst 5315 5052 5094 5326 5328
= 5090 5071
= 6 1
spec 15 1 1393
spec 14 51 5332
+ 5 51
= 1 5334
= 5334 1
+ 1 0
s 5337
+ 5 0
s 5339
= 5340 208
add0 1
law 5342
refl 5338
law 5344
subst 5341 5337 1 5343 5345
addS 1 0
law 5347
subst 5336 5338 208 5346 5348
refl 2724
law 5350
subst 5335 2724 208 5349 5351
subst 5331 2724 298 5333 5352
refl 5088
law 5354
subst 5330 208 298 5353 5355
subst 5163 5313 5164 5329 5356
subst 5163 5164 5096 5312 5357
refl 5089
law 5359
subst 5162 5088 5096 5358 5360
subst 5093 5097 5087 5161 5361
subst 5092 5089 5087 5362 5360
+ 64 5085
+ 5364 5083
+ 5098 991
+ 17 5366
+ 1526 5367
+ 5368 5099
= 5369 1
+ 5085 5083
+ 64 5371
+ 5367 5099
+ 1526 5373
= 5374 5109
= 5373 1
+ 5083 5084
+ 5 5377
spec 5187 5084 5193
+ 5084 5083
+ 5 5380
+ 5366 5099
+ 17 5382
= 5383 25
= 5382 1
+ 5083 710
+ 3505 5386
+ 5098 5116
+ 5099 5215
= 5388 5389
spec 5231 5083 5232
spec 5390 710 5391
+ 710 5083
+ 3505 5393
+ 991 5099
+ 5098 5395
= 5396 5215
spec 5126 5083 5127
refl 5394
law 5399
subst 5397 5393 5386 5398 5400
+ 5366 1
+ 5098 5124
= 5402 5403
+ 5226 5
+ 5405 1
= 5406 5227
all 5407
spec 23 3505 1393
spec 5408 710 5409
spec 5404 5083 5410
subst 5385 5394 5387 5401 5411
subst 5385 5387 5377 5392 5412
refl 5381
law 5414
subst 5384 5380 5377 5413 5415
+ 5367 1
+ 17 5402
= 5417 5418
spec 5243 5084 5244
spec 5419 5083 5420
subst 5376 5381 5378 5416 5421
subst 5376 5378 5086 5379 5422
refl 5372
law 5424
subst 5375 5371 5086 5423 5425
+ 5368 1
+ 1526 5417
= 5427 5428
+ 1015 5
+ 5430 1
+ 1015 8
= 5431 5432
all 5433
spec 23 64 1393
spec 5434 5085 5435
spec 5429 5083 5436
subst 5370 5372 5087 5426 5437
+ 5364 5059
+ 5368 5062
= 5440 5427
= 5062 1
* 4400 17
* 5 1124
* 5444 127
= 5445 1
* 1 2490
* 5 4441
= 5448 59
refl 5447
law 5450
subst 5449 2490 3505 5322 5451
* 5444 1
* 5 1131
= 5453 5454
spec 85 1127 1648
spec 5455 17 5456
subst 5446 5447 5083 5452 5457
= 5062 1551
spec 5320 1 5321
refl 5059
law 5461
subst 5459 2463 4400 5460 5462
subst 5442 5443 5083 5458 5463
refl 5439
law 5465
subst 5441 5059 5083 5464 5466
+ 1 5062
= 5081 5468
* 208 5
+ 2490 5470
+ 5471 710
= 5080 1
+ 64 5094
+ 5474 710
+ 1526 5100
+ 5476 991
= 5477 1
+ 5094 710
+ 64 5479
+ 5100 991
+ 1526 5481
= 5482 5109
spec 5241 710 5245
refl 5480
law 5485
subst 5483 5479 5085 5484 5486
+ 5476 1
+ 1526 5239
= 5488 5489
spec 5434 5094 5435
spec 5490 710 5491
subst 5478 5480 5364 5487 5492
= 5080 5125
= 5079 1
+ 64 5
+ 3505 5496
+ 1526 17
+ 5098 5498
= 5499 1
+ 64 3506
+ 5098 17
+ 1526 5502
= 5503 5109
refl 5501
law 5505
subst 5504 3506 5094 5317 5506
spec 5225 5 5233
subst 5500 5501 5474 5507 5508
+ 3505 5470
+ 5098 5078
= 5511 5215
= 5078 1
* 298 5
* 5165 17
= 5515 1
+ 5 64
spec 2180 64 2181
+ 1355 64
+ 2171 1526
+ 1 1526
= 5520 5521
refl 5519
law 5523
subst 5522 1355 5 2175 5524
spec 5306 5 5309
subst 5516 5519 5517 5525 5526
subst 5516 5517 5496 5518 5527
= 5078 1606
refl 5470
law 5530
subst 5529 208 298 5353 5531
subst 5513 5514 5496 5528 5532
refl 5510
law 5534
subst 5512 5470 5496 5533 5535
+ 1 5078
= 5079 5537
refl 5471
law 5539
subst 5538 2490 3505 5322 5540
subst 5495 5510 5497 5536 5541
subst 5495 5497 5474 5509 5542
refl 5472
law 5544
subst 5494 5471 5474 5543 5545
subst 5473 5475 5364 5493 5546
+ 5472 5059
refl 5548
law 5549
subst 5469 5472 5364 5547 5550
subst 5082 5439 5365 5467 5551
subst 5082 5365 5087 5438 5552
subst 5082 5087 5089 5363 5553
subst 5073 208 991 5077 5554
= 5063 5468
refl 5060
law 5557
subst 5556 5058 5065 1393 5558
subst 5064 5066 5054 5555 5559
* 142 1127
+ 2293 5561
+ 5083 5562
= 1 5063
+ 5562 5083
* 710 1124
+ 5561 5566
+ 5567 5099
= 5568 1
+ 5083 5561
+ 2293 5570
+ 5561 5116
+ 5561 1
+ 5099 5573
= 5572 5574
+ 5566 8
+ 5566 1
+ 5 5577
= 5576 5578
all 5579
spec 34 2293 1393
spec 5580 5083 5581
spec 5575 5561 5582
+ 5561 5083
+ 2293 5584
+ 5566 5099
+ 5561 5586
= 5587 5573
+ 1 5566
= 5577 5589
spec 15 5561 1393
spec 5590 5083 5591
refl 5585
law 5593
subst 5588 5584 5570 5592 5594
+ 5567 1
+ 5561 5577
= 5596 5597
+ 5566 5
+ 5599 1
= 5600 5576
all 5601
spec 23 2293 1393
spec 5602 5561 5603
spec 5598 5083 5604
subst 5569 5585 5571 5595 5605
subst 5569 5571 5563 5583 5606
+ 5562 5059
+ 5567 5062
= 5609 5596
refl 5608
law 5611
subst 5610 5059 5083 5464 5612
= 5061 1
+ 5561 2293
spec 5590 2293 5591
+ 5561 1161
+ 5566 5043
= 5618 5577
spec 4401 127 4402
refl 5617
law 5621
subst 5619 1161 2293 5620 5622
+ 1 5043
= 5061 5624
spec 5320 142 5321
refl 5058
law 5627
subst 5625 5043 5561 5626 5628
subst 5614 5617 5615 5623 5629
subst 5614 5615 5562 5616 5630
subst 5556 5058 5562 5631 5558
subst 5064 5608 5565 5613 5632
subst 5064 5565 5563 5607 5633
subst 5564 5060 5563 5634 5558
+ 5570 2293
+ 5099 5566
+ 5637 5561
= 5638 1
+ 5083 5615
+ 5566 5561
+ 5099 5641
= 5642 5116
refl 5640
law 5644
subst 5643 5615 5562 5616 5645
+ 5637 1
+ 5099 5577
= 5647 5648
* 17 5226
+ 5650 5
+ 5651 1
+ 5650 8
= 5652 5653
all 5654
spec 23 5083 1393
spec 5655 5561 5656
spec 5649 2293 5657
subst 5639 5640 5563 5646 5658
+ 5570 1161
+ 5637 5043
= 5661 5647
refl 5660
law 5663
subst 5662 1161 2293 5620 5664
= 5044 5624
= 5042 1
+ 1606 142
* 1127 5668
+ 1634 710
* 1124 5670
= 5671 1
* 1127 1606
+ 5673 5043
* 1124 1634
+ 5675 1125
= 5676 1
+ 5083 5043
+ 5099 1125
= 5679 5116
refl 5678
law 5681
subst 5680 5043 5561 5626 5682
+ 1 1125
= 5676 5684
= 5675 1
= 1 5062
* 2944 1
* 1942 59
= 5688 5689
all 5690
spec 86 1127 1393
spec 5691 1 5692
spec 4424 17 5693
subst 5687 5059 5673 5694 5462
subst 5686 5059 5443 5463 5695
subst 5686 5443 5447 5457 5696
subst 5686 5447 5083 5452 5697
refl 5674
law 5699
subst 5685 5673 5083 5698 5700
subst 5677 5678 5570 5683 5701
+ 1634 1
* 1124 5703
+ 5675 1131
= 5704 5705
* 1942 8
+ 2944 2946
= 5707 5708
all 5709
spec 74 1127 1393
spec 5710 1606 5711
spec 5706 142 5712
subst 5672 5674 5570 5702 5713
= 5042 1131
spec 3547 1606 3548
refl 5050
law 5717
subst 5715 5039 5668 5716 5718
subst 5667 5669 5570 5714 5719
refl 5051
law 5721
subst 5666 5050 5570 5720 5722
subst 5057 5660 5636 5665 5723
subst 5057 5636 5563 5659 5724
subst 5057 5563 5060 5635 5725
subst 5057 5060 5054 5560 5726
mp 5055 5056 5727
intro 5728
mp 5048 5049 5729
intro 5730
mp 5038 5040 5731
intro 5732
mp 5028 1393 5733
intro 5734
gen 5735
mp 5013 5015 5736
intro 5737
dne 5738
mp 5010 1393 5739
intro 5740
gen 5741
mp 1169 1393 5742
intro 5743
dne 5744
mp 5000 1393 5745
intro 5746
gen 5747
mp 1172 1393 5748
intro 5749
dne 5750
mp 4990 1393 5751
intro 5752
gen 5753
mp 1175 1393 5754
intro 5755
dne 5756
mp 4989 1393 5757
intro 5758
gen 5759
mp 1178 4978 5760
intro 5761
dne 5762
intro 5763
intro 5764
gen 5765
gen 5766
gen 5767
mp 1204 4931 5768
intro 5769
= 143 142
imp 5771 89
all 5772
imp 5773 89
imp 5774 4948
= 3545 710
imp 5776 89
all 5777
imp 5778 89
imp 5779 4973
all 5780
= 128 991
imp 5782 89
all 5783
imp 5784 89
imp 5785 1180
all 5786
all 5787
spec 1184 17 1393
spec 5788 17 5789
spec 5781 5 5790
spec 5775 1 5791
spec 107 17 1393
mp 3967 5792 5793
mp 670 5794 1393
intro 5795
gen 5796
gen 5797
gen 5798
mp 1188 5770 5799
intro 5800
= 128 434
imp 5802 89
all 5803
imp 5804 89
imp 5805 1180
all 5806
all 5807
all 5808
imp 1184 5809
all 5810
= 128 0
imp 5812 89
all 5813
imp 5814 89
imp 5815 1180
all 5816
all 5817
all 5818
ind 1184
* 710 0
+ 5821 161
+ 711 746
+ 5823 127
= 5822 5824
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
spec 1177 0 1393
* 142 0
+ 5836 3938
+ 744 330
+ 5838 17
= 5837 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
spec 5832 51 1393
* 127 0
+ 5848 3908
+ 5848 70
+ 5850 5
= 5849 5851
imp 5852 89
all 5853
imp 5854 89
spec 5844 0 1393
* 17 0
+ 5857 3898
* 5 0
+ 5857 5859
+ 5860 1
= 5858 5861
spec 5853 0 1393
+ 5848 5857
+ 5864 1
= 5849 5865
= 70 17
imp 5867 89
all 5868
imp 5869 89
imp 510 510
imp 661 5871
all 5872
imp 5873 89
imp 5870 5874
imp 5875 89
imp 5876 89
imp 1108 5877
imp 5878 89
imp 784 510
imp 995 5880
all 5881
imp 5882 89
imp 1104 5883
imp 5884 89
imp 5885 89
imp 2444 5886
imp 5887 89
imp 995 785
all 5889
imp 5890 89
imp 661 5891
imp 5892 89
imp 5893 89
imp 784 5894
imp 5895 89
imp 5896 119
imp 5888 5897
all 5898
imp 1957 89
all 5900
imp 5901 89
imp 1889 1109
all 5903
imp 5904 89
imp 1108 5905
imp 5906 89
imp 5907 89
imp 5902 5908
imp 5909 89
imp 1889 671
all 5911
imp 5912 89
imp 510 5913
imp 5914 89
imp 5915 89
imp 995 5916
imp 5917 89
imp 5918 119
imp 5910 5919
all 5920
all 5921
spec 1122 17 1393
spec 5922 5 5923
spec 5899 1 5924
spec 1119 5 5925
mp 670 5926 1393
= 330 127
imp 5928 89
all 5929
imp 5930 89
imp 661 661
imp 258 5932
all 5933
imp 5934 89
imp 5931 5935
imp 5936 89
imp 5937 89
imp 338 5938
imp 5939 89
spec 561 17 1393
mp 5815 5941 1393
subst 617 17 0 5942 2042
spec 571 5 1393
subst 5940 0 17 5943 5944
mp 5879 5927 5945
subst 261 1 5 5946 4004
= 5849 1
+ 5860 5
+ 5864 17
= 1 5950
= 5950 1
+ 0 5
spec 3 5 1393
= 5950 42
= 5864 1
+ 0 5859
+ 0 5857
= 5958 2
mul0 5
law 5960
refl 5957
law 5962
subst 5959 5859 0 5961 5963
+ 1 5857
= 5864 5965
mul0 17
law 5967
refl 5860
law 5969
subst 5966 5857 0 5968 5970
subst 5956 5957 2015 5964 5971
subst 5956 2015 0 2017 5972
refl 5949
law 5974
subst 5955 5860 0 5973 5975
subst 5952 5953 5 5954 5976
subst 5951 5949 5 5977 5975
+ 0 3898
+ 0 3908
= 5980 2
spec 53 5 1393
refl 5979
law 5983
subst 5981 3898 5 5982 5984
+ 1 3908
= 5849 5986
refl 5858
law 5988
subst 5987 5857 0 5968 5989
subst 5948 5979 5953 5985 5990
subst 5948 5953 5 5954 5991
subst 5948 5 5949 5978 5992
subst 5866 5 1 5947 5993
mp 5862 5863 5994
intro 5995
mp 5855 5856 5996
intro 5997
mp 5846 5847 5998
intro 5999
mp 5834 5835 6000
intro 6001
intro 6002
intro 6003
gen 6004
gen 6005
gen 6006
mp 5819 5820 6007
imp 918 515
+ 746 5
= 6010 127
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
imp 812 6015
imp 6016 89
imp 924 6017
imp 6018 89
imp 6009 6019
imp 6020 89
imp 6021 89
all 6022
imp 292 617
= 641 142
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 317 6029
imp 6030 89
imp 443 6031
imp 6032 89
imp 6024 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
spec 656 5 1393
spec 6038 17 6039
+ 4933 710
= 4932 6041
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
+ 4441 2490
+ 2644 2463
+ 6056 991
= 6055 6057
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
= 184 710
imp 6071 89
all 6072
imp 6073 89
imp 6074 6012
imp 6075 89
+ 1139 1129
+ 711 1131
+ 6078 991
= 6077 6079
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
all 6090
imp 995 661
imp 510 6092
all 6093
imp 6094 89
imp 986 6095
imp 6096 89
imp 6097 89
imp 334 6098
imp 6099 89
= 25 991
imp 6101 89
all 6102
imp 6103 89
= 128 1127
imp 6105 89
all 6106
imp 6107 89
imp 1889 258
imp 661 6109
all 6110
imp 6111 89
imp 995 6112
imp 6113 89
imp 6114 89
imp 510 6115
imp 6116 89
+ 1161 4074
+ 1164 2946
+ 6119 142
= 6118 6120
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
imp 6117 6133
imp 6108 6134
= 143 1124
imp 6136 89
all 6137
imp 6138 89
+ 1137 1162
+ 1142 713
+ 6141 142
= 6140 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 1405 6155
imp 6139 6156
all 6157
= 128 1942
imp 6159 89
all 6160
imp 6161 89
imp 6162 1180
all 6163
all 6164
spec 6165 5 1393
spec 6158 142 6166
spec 6135 17 6167
s 991
= 184 6169
imp 6170 89
all 6171
imp 6172 89
= 480 6
imp 6174 89
all 6175
imp 6176 89
imp 6177 136
spec 247 5 1393
spec 6178 710 6179
= 3545 6169
imp 6181 89
all 6182
imp 6183 89
= 480 991
imp 6185 89
all 6186
imp 6187 89
= 5124 5
imp 6189 89
all 6190
imp 6191 89
= 480 5
imp 6193 89
all 6194
imp 6195 89
imp 6192 6196
imp 6188 6197
= 435 17
imp 6199 89
all 6200
imp 6201 89
= 435 5
imp 6203 89
all 6204
imp 6205 89
imp 123 6206
imp 6202 6207
all 6208
spec 140 6 1393
spec 6209 142 6210
spec 6198 841 6211
mp 6074 6212 1393
mp 6184 6213 1393
mp 6173 6180 6214
mp 6104 6168 6215
imp 784 6092
all 6217
imp 6218 89
imp 986 6219
imp 6220 89
imp 6221 89
imp 990 6222
imp 6223 89
= 1290 2424
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
+ 142 2463
= 3271 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 995 6109
all 6240
imp 6241 89
imp 995 6242
imp 6243 89
imp 6244 89
imp 784 6245
imp 6246 89
imp 6247 6117
imp 6239 6248
imp 1916 258
imp 1889 6250
all 6251
imp 6252 89
imp 1889 6253
imp 6254 89
imp 6255 89
imp 995 6256
imp 6257 89
imp 510 6250
all 6259
imp 6260 89
imp 1889 6261
imp 6262 89
imp 6263 89
imp 258 6264
imp 6265 89
imp 6258 6266
imp 3296 6267
all 6268
imp 1946 258
imp 661 6270
all 6271
imp 6272 89
imp 1916 6273
imp 6274 89
imp 6275 89
imp 510 6276
imp 6277 89
imp 510 6270
all 6279
imp 6280 89
imp 1916 6281
imp 6282 89
imp 6283 89
imp 258 6284
imp 6285 89
imp 6278 6286
imp 3255 6287
all 6288
all 6289
spec 806 142 1393
spec 6290 127 6291
spec 6269 5 6292
spec 6249 17 6293
= 1300 4034
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
= 3326 2624
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
= 2696 6232
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6308 6315
= 4343 2646
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 2662 6323
all 6324
spec 766 142 1393
spec 6325 5 6326
spec 6316 127 6327
= 5 127
imp 1926 6329
+ 713 17
= 6331 142
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
imp 6074 6336
imp 6337 89
imp 2457 6338
imp 6339 89
imp 6330 6340
imp 6341 89
imp 4107 1809
= 4114 710
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 2461 6348
imp 6349 89
imp 4113 6350
imp 6351 89
imp 6343 6352
imp 6353 89
= 2696 4443
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6354 6361
imp 292 1799
= 641 991
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 317 6368
imp 6369 89
imp 443 6370
imp 6371 89
imp 6363 6372
imp 6373 89
+ 1127 330
= 698 6375
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6374 6382
all 6383
spec 916 127 1393
spec 6384 142 6385
spec 6362 5 6386
mp 6342 6387 1393
mp 6301 6328 6388
mp 6231 6294 6389
imp 4052 6247
imp 4073 6266
all 6392
spec 682 142 1393
spec 6393 127 6394
spec 6391 17 6395
mp 1004 6396 1393
mp 6224 6390 6397
mp 6100 6216 6398
+ 4198 1129
+ 2944 1131
+ 6401 1127
= 6400 6402
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
* 1968 127
+ 6416 4074
+ 4247 2946
+ 6418 1124
= 6417 6419
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
v n11
* 6433 127
+ 6434 5016
* 6433 5
+ 6436 4249
+ 6437 1942
= 6435 6438
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
v n12
* 6452 127
* 6433 17
+ 6453 6454
* 6452 5
* 6433 1
+ 6456 6457
+ 6458 1968
= 6455 6459
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
+ 710 5043
* 6433 6473
+ 6474 5016
= 6475 6438
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
spec 6470 755 1393
+ 142 1161
* 1968 6487
* 1942 710
+ 6488 6489
= 6490 6419
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
spec 6483 127 1393
+ 127 1162
* 1942 6499
* 1124 142
+ 6500 6501
+ 5 2612
* 1942 6503
+ 6504 1131
+ 6505 1127
= 6502 6506
imp 6507 89
all 6508
imp 6509 89
spec 6495 4650 1393
* 1124 755
+ 6512 1137
* 1124 4650
+ 6514 1142
+ 6515 991
= 6513 6516
spec 6508 5 1393
+ 6501 710
= 6519 1127
+ 6489 991
= 6521 1124
+ 2820 4198
+ 1233 2946
+ 6524 1127
= 6523 6525
+ 1 2612
* 1942 6527
+ 6528 1129
+ 6529 1127
= 6502 6530
imp 6526 6531
imp 6522 6532
* 1968 991
+ 6534 1127
= 6535 1942
+ 2920 4227
+ 1142 4249
+ 6538 1124
= 6537 6539
* 1968 3425
+ 6541 6489
* 991 710
+ 1 6543
* 1968 6544
+ 6545 2944
+ 6546 1124
= 6542 6547
imp 6540 6548
imp 6536 6549
all 6550
* 6433 1127
+ 6552 1124
= 6553 1968
* 1124 991
+ 6555 6454
+ 2644 6457
+ 6557 1942
= 6556 6558
* 6433 2696
+ 6560 6534
* 1127 991
+ 1 6562
* 6433 6563
+ 6564 4247
+ 6565 1942
= 6561 6566
imp 6559 6567
imp 6554 6568
all 6569
all 6570
* 6452 1124
+ 6572 1942
= 6573 6433
* 6452 17
+ 4198 6575
* 6452 1
+ 2944 6577
+ 6578 1968
= 6576 6579
* 6452 4343
+ 6581 6434
+ 1 4441
* 6452 6583
+ 6584 6436
+ 6585 1968
= 6582 6586
imp 6580 6587
imp 6574 6588
all 6589
all 6590
all 6591
v n13
* 6593 1942
+ 6594 142
= 6595 6452
* 6593 17
+ 865 6597
* 6593 1
+ 744 6599
+ 6600 6433
= 6598 6601
+ 17 2944
* 6593 6603
+ 6604 6453
+ 1 4198
* 6593 6606
+ 6607 6456
+ 6608 6433
= 6605 6609
imp 6602 6610
imp 6596 6611
all 6612
all 6613
all 6614
all 6615
v n14
* 6617 710
+ 6618 142
= 6619 6593
* 6617 17
+ 865 6621
* 6617 1
+ 744 6623
+ 6624 6452
= 6622 6625
* 6617 1135
* 6593 127
+ 6627 6628
* 6617 1140
* 6593 5
+ 6630 6631
+ 6632 6452
= 6629 6633
imp 6626 6634
imp 6620 6635
all 6636
all 6637
all 6638
all 6639
all 6640
v n15
* 6642 710
+ 6643 142
= 6644 6617
* 6642 17
+ 865 6646
* 6642 1
+ 744 6648
+ 6649 991
= 6647 6650
* 6642 1135
* 6617 127
+ 6652 6653
* 6642 1140
* 6617 5
+ 6655 6656
+ 6657 991
= 6654 6658
imp 6651 6659
imp 6645 6660
all 6661
all 6662
all 6663
all 6664
all 6665
all 6666
v n16
* 6668 710
+ 6669 142
= 6670 1127
* 6668 17
+ 865 6672
* 6668 1
+ 744 6674
+ 6675 991
= 6673 6676
* 6668 1135
+ 6678 1137
* 6668 1140
+ 6680 1142
+ 6681 991
= 6679 6682
imp 6677 6683
imp 6671 6684
all 6685
all 6686
all 6687
all 6688
all 6689
all 6690
all 6691
spec 1155 1124 1393
spec 6692 1127 6693
spec 6667 991 6694
spec 6641 142 6695
spec 6616 710 6696
spec 6592 127 6697
spec 6571 17 6698
spec 6551 5 6699
spec 6533 1 6700
mp 6520 6701 1393
mp 6080 6702 1393
mp 6517 6518 6703
intro 6704
mp 6510 6511 6705
intro 6706
mp 6497 6498 6707
intro 6708
mp 6485 6486 6709
intro 6710
mp 6472 1393 6711
intro 6712
gen 6713
mp 6082 1393 6714
intro 6715
dne 6716
mp 6451 1393 6717
intro 6718
gen 6719
mp 6085 1393 6720
intro 6721
dne 6722
mp 6432 1393 6723
intro 6724
gen 6725
mp 6088 1393 6726
intro 6727
dne 6728
mp 6415 1393 6729
intro 6730
gen 6731
mp 6091 6399 6732
intro 6733
dne 6734
intro 6735
mp 6074 1393 1393
mp 6011 6737 1393
intro 6738
mp 6076 6736 6739
mp 6070 1393 6740
intro 6741
gen 6742
mp 6013 1393 6743
intro 6744
dne 6745
intro 6746
mp 6014 1393 1393
intro 6748
intro 6749
mp 6016 1393 6750
intro 6751
dne 6752
mp 6014 6747 6753
intro 6754
mp 6016 1393 3151
intro 6756
dne 6757
mp 812 6755 6758
intro 6759
mp 6018 1393 1393
intro 6761
intro 6762
mp 6020 1393 6763
intro 6764
dne 6765
= 0 127
imp 6767 89
= 2 142
imp 6769 89
all 6770
imp 6771 89
spec 3648 127 3649
spec 112 127 1393
mp 6772 6773 6774
subst 206 0 127 1393 3687
mp 918 1393 6776
intro 6777
mp 6768 6775 6778
mp 924 6766 6779
mp 6017 6760 6780
mp 6054 1393 6781
intro 6782
gen 6783
mp 6023 6040 6784
intro 6785
dne 6786
mp 1179 1393 6787
intro 6788
subst 5940 0 17 3681 5944
mp 5879 5927 6790
subst 261 1 5 6791 4004
subst 5866 5 1 6792 5993
mp 5862 5863 6793
intro 6794
mp 5855 5856 6795
intro 6796
mp 5846 5847 6797
intro 6798
mp 5834 5835 6799
intro 6800
mp 1179 1393 6801
intro 6802
mp 977 6789 6803
intro 6804
dne 6805
intro 6806
intro 6807
gen 6808
gen 6809
gen 6810
intro 6811
gen 6812
mp 5811 6008 6813
mp 1185 5801 6814
intro 6815
+ 127 1233
* 1942 6817
+ 6818 4625
+ 5 2820
* 1942 6820
+ 6821 1606
+ 6822 1127
= 6819 6823
= 1 1124
* 1942 991
+ 6826 710
= 1 6827
refl 1126
law 6829
subst 6828 1126 1127 1393 6830
refl 1127
law 6832
subst 6825 1127 1126 6831 6833
* 6827 142
+ 6818 6835
= 6836 1
* 1125 150
+ 1130 6838
* 1126 5
+ 1141 6840
+ 6841 991
+ 2612 4198
* 6826 148
+ 6843 6844
= 6845 1
+ 1133 6838
+ 1162 2944
+ 6848 1127
+ 6849 6844
= 6850 1
* 5 142
* 5 5566
* 127 5566
+ 6854 991
+ 6853 6855
+ 6852 6856
+ 5319 6857
* 6827 17
+ 6821 6859
+ 6860 1127
= 1 6861
= 6861 1
+ 6853 6854
+ 6852 6864
+ 5319 6865
+ 6866 991
* 5 1942
* 991 1942
* 17 6869
* 142 6869
+ 6870 6871
+ 1005 6872
+ 6868 6873
+ 6874 1127
= 6875 1
+ 6865 991
+ 5319 6877
+ 6873 1127
+ 6868 6879
+ 6868 1
= 6880 6881
= 6879 1
+ 6864 991
+ 6852 6884
+ 6872 1127
+ 1005 6886
+ 1005 1
= 6887 6888
+ 6872 1
+ 6871 1
+ 6870 6891
= 6890 6892
* 1127 1968
* 127 6894
+ 6895 5
+ 6896 1
+ 6895 8
= 6897 6898
all 6899
spec 23 6853 1393
spec 6900 6854 6901
spec 6893 991 6902
refl 6885
law 6904
subst 6889 6884 6856 6903 6905
+ 6873 1
+ 1005 6890
= 6907 6908
+ 2293 5
+ 6910 1
+ 2293 8
= 6911 6912
all 6913
spec 23 6852 1393
spec 6914 6864 6915
spec 6909 991 6916
subst 6883 6885 6857 6906 6917
refl 6878
law 6919
subst 6882 6877 6857 6918 6920
+ 6874 1
+ 6868 6907
= 6922 6923
* 17 1968
+ 6925 5
+ 6926 1
+ 6925 8
= 6927 6928
all 6929
spec 23 5319 1393
spec 6930 6865 6931
spec 6924 991 6932
subst 6876 6878 6858 6921 6933
+ 1 1127
= 6861 6935
= 6860 1
+ 5319 6854
+ 6852 6853
+ 6938 6939
+ 6868 6871
+ 1005 6870
+ 6941 6942
= 6943 1
+ 6854 6939
+ 5319 6945
+ 6871 6942
+ 6868 6947
= 6948 6881
= 6947 1
+ 6854 6853
+ 6852 6951
+ 6871 6870
+ 1005 6953
= 6954 6888
+ 1 6871
= 6891 6956
spec 15 6854 1393
spec 6957 6853 6958
refl 6952
law 6960
subst 6955 6951 6864 6959 6961
+ 6871 6888
+ 1005 6891
= 6963 6964
* 710 6894
+ 6966 8
+ 6966 1
+ 5 6968
= 6967 6969
all 6970
spec 34 6854 1393
spec 6971 6852 6972
spec 6965 6853 6973
subst 6950 6952 6865 6962 6974
refl 6946
law 6976
subst 6949 6945 6865 6975 6977
+ 6941 1
+ 6868 6891
= 6979 6980
spec 6930 6854 6931
spec 6981 6939 6982
subst 6944 6946 6866 6978 6983
+ 6938 6840
+ 6941 6859
= 6986 6979
= 6859 1
+ 142 5566
* 6989 5
+ 710 6869
* 6991 17
= 6992 1
* 5566 5
+ 744 6994
* 6869 17
+ 1162 6996
= 6997 1
+ 6852 6994
+ 1005 6996
= 7000 6888
= 6996 1
* 710 5444
* 17 1942
* 991 7004
= 7005 1
* 2296 1124
spec 4711 1124 4712
* 711 1124
* 1233 1942
* 1 1942
= 7010 7011
refl 7009
law 7013
subst 7012 711 2296 2319 7014
= 1 7010
spec 4756 1124 4757
subst 7016 7009 7003 7017 7014
subst 7006 7009 7007 7015 7018
subst 7006 7007 6853 7008 7019
* 710 2644
* 991 4074
= 7022 1291
= 2946 7011
spec 66 1124 1393
spec 7024 5 7025
refl 7021
law 7027
subst 7023 2644 5444 7026 7028
* 6869 1
* 991 2946
= 7030 7031
spec 4607 1124 4608
spec 7032 5 7033
subst 7002 7021 7003 7029 7034
subst 7002 7003 6853 7020 7035
refl 6999
law 7037
subst 7001 6994 6853 7036 7038
+ 1 6996
= 6997 7040
spec 4695 5 4696
refl 6995
law 7043
subst 7041 744 6852 7042 7044
subst 6998 6999 6939 7039 7045
* 6991 1
+ 713 7030
= 7047 7048
+ 991 5
* 7050 1
+ 1291 59
= 7051 7052
all 7053
spec 80 142 1393
spec 7054 5566 7055
spec 7049 5 7056
subst 6993 6995 6939 7046 7057
= 6859 1606
= 6827 1
+ 5566 142
+ 6869 1
+ 1 6869
= 7062 7063
spec 15 5566 1393
spec 7064 142 7065
= 6827 3546
spec 7024 710 7025
subst 7067 1125 5566 7068 6830
subst 7060 7061 6989 7066 7069
refl 6840
law 7071
subst 7059 1126 6989 7070 7072
subst 6988 6990 6939 7058 7073
refl 6985
law 7075
subst 6987 6840 6939 7074 7076
+ 1 6859
= 6860 7078
= 6821 1
* 1124 4737
+ 5 4812
* 1942 7082
= 7083 1
* 1124 4735
+ 1131 7085
* 1942 4812
+ 2944 7087
= 7088 1
+ 5319 7085
+ 6868 7087
= 7091 6881
= 7087 1
* 127 1125
* 142 6826
= 7095 746
refl 7094
law 7097
subst 7096 1125 5566 7068 7098
* 5098 710
* 5226 1
* 142 2946
= 7101 7102
* 711 1
* 710 59
= 7104 7105
all 7106
spec 86 127 1393
spec 7107 1124 7108
spec 7103 710 7109
* 4441 710
* 4451 991
= 7112 2304
spec 7024 127 7025
refl 7111
law 7115
subst 7113 4441 5098 7114 7116
= 1 7112
* 4451 1
* 1942 746
= 7119 7120
* 4247 1
* 1968 59
= 7122 7123
all 7124
spec 86 1124 1393
spec 7125 127 7126
spec 7121 710 7127
subst 7118 7111 7085 7128 7116
subst 7093 7111 7100 7117 7129
subst 7093 7100 7094 7110 7130
subst 7093 7094 6854 7099 7131
refl 7090
law 7133
subst 7092 7085 6854 7132 7134
+ 1 7087
= 7088 7136
spec 7024 1 7025
refl 7086
law 7139
subst 7137 1131 5319 7138 7140
subst 7089 7090 6938 7135 7141
* 1968 8
+ 4247 4249
= 7143 7144
all 7145
spec 74 1124 1393
spec 7146 1 7147
spec 5709 4735 7148
subst 7084 7086 6938 7142 7149
= 6821 2946
= 6820 8
spec 2317 127 2318
refl 1140
law 7154
subst 7152 1139 4735 7153 7155
refl 1141
law 7157
subst 7151 1140 4737 7156 7158
subst 7080 7081 6938 7150 7159
refl 6841
law 7161
subst 7079 1141 6938 7160 7162
subst 6937 6985 6940 7077 7163
subst 6937 6940 6866 6984 7164
refl 6842
law 7166
subst 6936 6841 6866 7165 7167
subst 6863 6867 6858 6934 7168
subst 6862 6842 6858 7169 7167
+ 6852 991
+ 5319 7171
+ 7172 6864
+ 1005 1127
+ 6868 7174
+ 7175 6872
= 7176 1
+ 7171 6864
+ 5319 7178
+ 7174 6872
+ 6868 7180
= 7181 6881
= 7180 1
+ 991 6864
+ 6852 7184
+ 1127 6872
+ 1005 7186
= 7187 6888
= 7186 1
+ 991 6854
+ 6853 7190
+ 1127 6871
+ 6870 7192
+ 6870 1
= 7193 7194
= 5136 6935
spec 15 991 1393
spec 7196 6854 7197
refl 7191
law 7199
subst 7195 7190 6855 7198 7200
+ 1127 7194
+ 6870 5136
= 7202 7203
+ 1124 8
+ 1124 1
+ 5 7206
= 7205 7207
all 7208
spec 34 991 1393
spec 7209 6853 7210
spec 7204 6854 7211
subst 7189 7191 6856 7201 7212
refl 7185
law 7214
subst 7188 7184 6856 7213 7215
+ 7174 1
+ 1005 5136
= 7217 7218
spec 6914 991 6915
spec 7219 6864 7220
subst 7183 7185 6857 7216 7221
refl 7179
law 7223
subst 7182 7178 6857 7222 7224
+ 7175 1
+ 6868 7217
= 7226 7227
spec 6930 7171 6931
spec 7228 6864 7229
subst 7177 7179 6858 7225 7230
+ 7172 6838
+ 7175 6844
= 7233 7226
= 6844 1
+ 5 127
* 5566 7236
* 6869 3533
= 7238 1
* 5566 127
+ 6994 7240
* 6869 142
+ 6996 7242
= 7243 1
+ 6853 7240
+ 6870 7242
= 7246 7194
= 7242 1
* 710 5098
* 991 5226
= 7250 1
* 4735 1124
* 4812 1
* 142 1291
= 7253 7254
spec 7107 710 7108
spec 7255 1124 7256
* 1139 1124
* 2820 1942
= 7259 7011
refl 7258
law 7261
subst 7260 1139 4735 7153 7262
= 1 7259
* 2820 1
* 991 746
= 7265 7266
spec 4607 127 4608
spec 7267 1124 7268
subst 7264 7258 7249 7269 7262
subst 7251 7258 7252 7263 7270
subst 7251 7252 6854 7257 7271
* 710 4441
* 991 4451
= 7274 1291
refl 7273
law 7276
subst 7275 4441 5098 7114 7277
spec 7032 127 7033
subst 7248 7273 7249 7278 7279
subst 7248 7249 6854 7272 7280
refl 7245
law 7282
subst 7247 7240 6854 7281 7283
+ 1 7242
= 7243 7285
refl 7241
law 7287
subst 7286 6994 6853 7036 7288
subst 7244 7245 6864 7284 7289
* 6869 25
+ 6996 7030
= 7291 7292
* 6894 8
* 6894 5
* 6894 1
+ 7295 7296
= 7294 7297
all 7298
spec 74 5566 1393
spec 7299 5 7300
spec 7293 127 7301
subst 7239 7241 6864 7290 7302
* 5566 150
* 6869 148
= 7305 7030
spec 3458 5 3459
refl 7304
law 7308
subst 7306 150 7236 7307 7309
* 1 148
= 6844 7311
refl 6838
law 7313
subst 7312 1125 5566 7068 7314
subst 7235 7304 7237 7310 7315
subst 7235 7237 6864 7303 7316
refl 7232
law 7318
subst 7234 6838 6864 7317 7319
+ 1 6844
= 6850 7321
= 6849 1
+ 5319 6852
+ 7324 991
+ 6868 1005
+ 7326 1
+ 6868 6888
= 7327 7328
spec 6930 6852 6931
spec 7329 991 7330
= 6849 6935
= 6848 1
+ 6852 5319
+ 1 1005
= 6888 7335
spec 15 6852 1393
spec 7336 5319 7337
+ 6852 1131
+ 1005 2944
= 7340 6888
refl 7339
law 7342
subst 7341 1131 5319 7138 7343
+ 1 2944
= 6848 7345
refl 1132
law 7347
subst 7346 744 6852 7042 7348
subst 7333 7339 7334 7344 7349
subst 7333 7334 7324 7338 7350
refl 1133
law 7352
subst 7332 1132 7324 7351 7353
subst 7323 7325 7172 7331 7354
refl 6847
law 7356
subst 7322 1133 7172 7355 7357
subst 6851 7232 7173 7320 7358
subst 6851 7173 6858 7231 7359
subst 6851 6858 6842 7170 7360
= 6845 7321
refl 6839
law 7363
subst 7362 1130 1133 1393 7364
subst 6846 6847 6842 7361 7365
* 17 1124
+ 4130 6854
+ 7367 7368
+ 6853 7369
= 1 6845
+ 7367 4130
+ 7372 6864
* 127 1942
+ 7374 4200
+ 7375 6872
= 7376 1
+ 6853 7368
+ 7367 7378
+ 7374 7194
+ 7374 1
+ 6870 7381
= 7380 7382
* 142 1968
+ 7384 8
+ 7384 1
+ 5 7386
= 7385 7387
all 7388
spec 34 7367 1393
spec 7389 6853 7390
spec 7383 7368 7391
+ 4130 6864
+ 7367 7393
+ 4200 6872
+ 7374 7395
= 7396 7381
+ 4200 7194
+ 4200 1
+ 6870 7399
= 7398 7400
+ 4365 8
+ 4365 1
+ 5 7403
= 7402 7404
all 7405
spec 34 4130 1393
spec 7406 6853 7407
spec 7401 6854 7408
refl 7394
law 7410
subst 7397 7393 7378 7409 7411
+ 7375 1
+ 7374 7399
= 7413 7414
+ 7384 5
+ 7416 1
= 7417 7385
all 7418
spec 23 7367 1393
spec 7419 4130 7420
spec 7415 6864 7421
subst 7377 7394 7379 7412 7422
subst 7377 7379 7370 7392 7423
+ 7372 6838
+ 7375 6844
= 7426 7413
refl 7425
law 7428
subst 7427 6838 6864 7317 7429
= 6843 1
+ 4130 7367
+ 1 4200
= 7399 7433
spec 15 4130 1393
spec 7434 7367 7435
+ 4130 1129
+ 4200 4198
= 7438 7399
spec 7024 17 7025
refl 7437
law 7441
subst 7439 1129 7367 7440 7442
= 6843 6606
spec 4695 127 4696
refl 1130
law 7446
subst 7444 865 4130 7445 7447
subst 7431 7437 7432 7443 7448
subst 7431 7432 7372 7436 7449
subst 7362 1130 7372 7450 7364
subst 6846 7425 7373 7430 7451
subst 6846 7373 7370 7424 7452
subst 7371 6839 7370 7453 7364
+ 6853 7367
+ 7455 7368
+ 6870 7374
+ 7457 1
= 7458 7382
spec 6900 7367 6901
spec 7459 7368 7460
* 1126 127
+ 7455 7462
+ 7457 6835
= 7464 7458
= 6835 1
* 6989 127
* 6991 142
= 7468 1
+ 865 7240
+ 2612 7242
= 7471 1
+ 4130 7240
+ 4200 7242
= 7474 7399
refl 7473
law 7476
subst 7475 7240 6854 7281 7477
= 7471 7285
refl 7470
law 7480
subst 7479 865 4130 7445 7481
subst 7472 7473 7368 7478 7482
spec 7049 127 7056
subst 7469 7470 7368 7483 7484
= 6835 4625
refl 7462
law 7487
subst 7486 1126 6989 7070 7488
subst 7466 7467 7368 7485 7489
refl 7463
law 7491
subst 7465 7462 7368 7490 7492
+ 1 6835
= 6836 7494
= 6818 1
+ 2296 17
* 1124 7497
+ 2298 127
* 1942 7499
= 7500 1
* 1124 2296
+ 7502 1129
* 1942 2298
+ 7504 4198
= 7505 1
+ 6853 1129
+ 6870 4198
= 7508 7194
refl 7507
law 7510
subst 7509 1129 7367 7440 7511
= 7505 6606
= 7504 1
* 5 1125
* 17 6826
= 7516 70
refl 7515
law 7518
subst 7517 1125 5566 7068 7519
* 5444 710
* 7004 1
* 17 2946
= 7522 7523
spec 1545 1124 1546
spec 7524 710 7525
* 2644 710
* 4074 991
= 7528 2304
refl 7527
law 7530
subst 7529 2644 5444 7026 7531
= 1 7528
* 4074 1
* 1942 70
= 7534 7535
spec 7125 5 7126
spec 7536 710 7537
subst 7533 7527 7502 7538 7531
subst 7514 7527 7521 7532 7539
subst 7514 7521 7515 7526 7540
subst 7514 7515 6853 7520 7541
refl 7503
law 7543
subst 7513 7502 6853 7542 7544
subst 7506 7507 7455 7512 7545
* 1942 3543
+ 7504 2946
= 7547 7548
spec 7146 2296 7147
spec 7549 17 7550
subst 7501 7503 7455 7546 7551
= 6818 2946
= 6817 1
+ 17 2296
= 128 3515
spec 15 17 1393
spec 7556 2296 7557
= 6817 128
refl 1135
law 7560
subst 7559 711 2296 2319 7561
subst 7554 7555 7497 7558 7562
refl 1136
law 7564
subst 7553 1135 7497 7563 7565
subst 7496 7498 7455 7552 7566
+ 1136 7462
refl 7568
law 7569
subst 7495 1136 7455 7567 7570
subst 6837 7463 7456 7493 7571
subst 6837 7456 7370 7461 7572
subst 6837 7370 6839 7454 7573
subst 6837 6839 6842 7366 7574
subst 6824 1126 1127 6834 7575
intro 7576
intro 7577
gen 7578
gen 7579
gen 7580
gen 7581
gen 7582
gen 7583
gen 7584
gen 7585
gen 7586
mp 1156 6816 7587
intro 7588
imp 510 881
imp 338 7590
spec 1099 5 1393
spec 7591 1 7592
mp 945 1393 1393
intro 7594
intro 7595
mp 947 1393 7596
intro 7597
dne 7598
mp 942 1393 1393
intro 7600
intro 7601
mp 944 7599 7602
intro 7603
dne 7604
spec 941 5 7605
mp 1104 1393 1393
intro 7607
intro 7608
mp 1116 1393 7609
intro 7610
dne 7611
mp 1104 7606 7612
mp 1108 7613 1446
mp 291 7593 7614
mp 1111 1393 1393
intro 7616
intro 7617
mp 1113 1440 7618
intro 7619
dne 7620
spec 1110 1 7621
mp 661 1393 1393
intro 7623
intro 7624
mp 947 1393 7625
intro 7626
dne 7627
mp 661 7622 7628
mp 944 7599 1422
intro 7630
dne 7631
mp 510 7629 7632
mp 258 7615 7633
intro 7634
intro 7635
gen 7636
gen 7637
gen 7638
gen 7639
mp 1123 7589 7640
intro 7641
spec 3733 1 3734
imp 207 136
imp 338 7644
spec 312 5 1393
spec 7645 1 7646
mp 291 7647 1393
mp 207 7648 1393
mp 123 7643 7649
spec 312 1 1393
spec 311 5 7651
mp 258 7652 1393
mp 293 7653 1393
mp 219 7650 7654
mp 119 1393 7655
intro 7656
subst 515 5 0 1393 2066
subst 119 0 5 7658 1393
intro 7659
subst 510 1 0 1393 1393
mp 2049 2050 7661
mp 292 7660 7662
subst 261 1 5 7663 4004
mp 119 1393 7664
intro 7665
mp 207 7657 7666
intro 7667
dne 7668
mp 119 1393 7669
intro 7670
subst 881 0 1 4005 1393
intro 7672
spec 286 1 1393
subst 258 5 0 1393 1393
mp 285 7674 7675
mp 206 7673 7676
mp 119 1393 7677
intro 7678
mp 293 7671 7679
intro 7680
dne 7681
intro 7682
intro 7683
gen 7684
gen 7685
mp 1100 7642 7686
intro 7687
imp 661 89
imp 510 7689
imp 267 7690
all 7691
imp 661 494
imp 267 7693
all 7694
imp 7695 1826
spec 556 5 1393
spec 7696 17 7697
= 51 1
imp 7699 89
imp 254 7700
spec 204 51 1393
spec 7701 1 7702
mp 254 1393 1393
intro 7704
intro 7705
mp 266 1393 7706
intro 7707
dne 7708
mp 254 7703 7709
subst 261 1 51 1393 4004
mp 7699 7710 7711
intro 7712
imp 661 1059
spec 7714 1 1393
mp 510 7715 1393
= 59 470
imp 7717 89
all 7718
imp 7719 89
imp 7720 258
imp 258 7720
imp 7722 89
imp 7721 7723
= 59 1456
imp 7725 89
all 7726
imp 7727 89
imp 7728 510
imp 510 7728
imp 7730 89
imp 7729 7731
imp 7732 89
imp 1077 7733
imp 258 3165
all 7735
= 59 161
imp 7737 89
all 7738
imp 7739 89
imp 7740 258
imp 258 7740
imp 7742 89
imp 7741 7743
imp 7744 89
imp 7736 7745
all 7746
spec 1085 5 1393
spec 7747 5 7748
spec 7734 1 7749
mp 518 1393 1393
intro 7751
intro 7752
mp 520 1393 7753
intro 7754
dne 7755
spec 517 1 7756
mp 258 7757 1393
mp 260 7758 1393
subst 661 1 5 7759 1393
mp 1108 1393 7760
intro 7761
dne 7762
intro 7763
intro 7764
gen 7765
mp 1061 7750 7766
mp 7721 1393 1393
intro 7768
intro 7769
mp 7724 7767 7770
intro 7771
dne 7772
= 59 1843
imp 7774 89
all 7775
imp 7776 89
= 70 1467
imp 7778 89
all 7779
imp 7780 89
+ 1467 5
= 70 7782
imp 7783 89
all 7784
imp 7785 89
imp 7786 291
imp 7781 7787
spec 691 1 1393
spec 690 470 7789
spec 7788 365 7790
= 70 744
imp 7792 89
all 7793
imp 7794 89
imp 1104 7795
spec 1057 1 1393
spec 1056 17 7797
spec 7796 17 7798
mp 510 7799 1393
mp 7728 7791 7800
subst 291 127 1503 1393 1393
mp 7777 7801 7802
mp 7720 7773 7803
mp 258 1393 7804
intro 7805
mp 494 7806 2058
intro 7807
dne 7808
mp 258 7716 7809
mp 259 7713 7810
intro 7811
intro 7812
intro 7813
gen 7814
mp 7692 7698 7815
intro 7816
intro 7817
gen 7818
gen 7819
gen 7820
mp 1096 7688 7821
intro 7822
imp 1019 258
imp 258 1019
imp 7825 89
imp 7824 7826
= 59 4130
imp 7828 89
all 7829
imp 7830 89
imp 7831 510
imp 510 7831
imp 7833 89
imp 7832 7834
imp 7835 89
imp 7736 7836
imp 7740 661
imp 661 7740
imp 7839 89
imp 7838 7840
imp 7841 89
imp 1061 7842
all 7843
spec 1073 5 1393
spec 7844 17 7845
spec 7837 1 7846
mp 1077 7847 1393
mp 7824 1393 1393
intro 7849
intro 7850
mp 7827 7848 7851
intro 7852
dne 7853
subst 291 69 1526 1555 1393
mp 1019 7854 7855
intro 7856
mp 1078 1393 7857
subst 1800 69 1526 1555 1802
= 70 163
imp 7860 89
all 7861
imp 7862 89
imp 1108 7863
spec 1056 5 7797
spec 7864 17 7865
mp 258 7866 1393
subst 291 1526 69 7859 7867
intro 7868
mp 1079 7858 7869
intro 7870
intro 7871
gen 7872
gen 7873
gen 7874
mp 1086 7823 7875
intro 7876
spec 53 17 1393
= 59 163
imp 7879 89
all 7880
imp 7881 89
imp 510 1038
imp 258 7883
all 7884
imp 7885 89
imp 1034 7886
imp 7887 89
imp 7888 89
imp 97 7889
imp 7890 89
= 59 865
imp 7892 89
all 7893
imp 7894 89
* 142 51
= 59 7896
imp 7897 89
all 7898
imp 7899 89
imp 7895 7900
imp 7740 7901
imp 2409 7902
= 59 3908
imp 7904 89
all 7905
imp 7906 89
imp 1014 7907
imp 1019 7908
imp 2422 7909
all 7910
imp 1009 1019
imp 1014 7912
imp 6224 7913
all 7914
all 7915
spec 1026 1 1393
spec 1025 5 7917
spec 7916 51 7918
spec 7911 17 7919
spec 7903 1 7920
spec 1049 1 1393
spec 1048 5 7922
mp 1061 7923 1393
mp 7891 7921 7924
= 1606 70
spec 7880 17 1393
subst 1810 70 1606 1654 1812
mp 7926 7927 7928
intro 7929
mp 7882 7925 7930
mp 1065 7931 1393
subst 291 3908 17 7878 7932
intro 7933
mp 1066 1393 7934
spec 7796 5 7798
mp 510 7936 1393
intro 7937
mp 1067 7935 7938
intro 7939
intro 7940
gen 7941
gen 7942
gen 7943
mp 1074 7877 7944
intro 7945
= 746 813
imp 7947 89
all 7948
imp 7949 89
* 127 64
= 7951 69
spec 7948 64 1393
* 142 1526
= 7954 1
* 330 5
* 744 17
= 7957 1606
refl 7956
law 7959
subst 7958 330 17 1393 7960
= 1 7957
spec 7107 1 7108
spec 1564 5 7963
subst 7962 7956 7951 7964 7960
subst 7955 7956 69 7961 7965
mp 7952 7953 7966
intro 7967
mp 7950 1393 7968
intro 7969
gen 7970
mp 333 1393 7971
intro 7972
dne 7973
intro 7974
gen 7975
gen 7976
gen 7977
mp 1058 7946 7978
intro 7979
spec 97 5 1393
mp 1034 1393 7981
mp 97 1393 2374
spec 1029 1 1393
spec 1028 51 7984
mp 258 7716 1393
mp 259 7985 7986
intro 7987
intro 7988
gen 7989
mp 1041 7983 7990
intro 7991
mp 1044 7982 7992
intro 7993
intro 7994
gen 7995
gen 7996
mp 1050 7980 7997
intro 7998
spec 92 5 1393
subst 338 5 1 1393 8000
intro 8001
gen 8002
gen 8003
mp 1030 7999 8004
intro 8005
= 59 2293
imp 8007 89
all 8008
imp 8009 89
= 59 4735
imp 8011 89
all 8012
imp 8013 89
= 59 5561
imp 8015 89
all 8016
imp 8017 89
= 59 4812
imp 8019 89
all 8020
imp 8021 89
imp 8022 258
imp 8018 8023
all 8024
imp 8025 89
imp 8014 8026
imp 8027 89
imp 8028 89
imp 8010 8029
imp 8030 89
imp 8031 89
all 8032
= 59 5566
imp 8034 89
all 8035
imp 8036 89
imp 8037 662
all 8038
imp 8039 89
imp 258 8040
imp 8041 89
imp 8042 89
imp 8018 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
spec 966 6852 1393
spec 8048 1634 8049
= 70 4130
imp 8051 89
all 8052
imp 8053 89
= 330 4735
imp 8055 89
all 8056
imp 8057 89
= 330 2293
imp 8059 89
all 8060
imp 8061 89
mp 8028 1393 1393
intro 8063
intro 8064
mp 8030 1393 8065
intro 8066
dne 8067
mp 8025 1393 1393
intro 8069
intro 8070
mp 8027 8068 8071
intro 8072
dne 8073
spec 8024 17 8074
= 1005 1005
spec 8060 710 1393
refl 1005
law 8078
mp 8076 8077 8079
intro 8080
mp 8062 8075 8081
= 1010 1010
spec 8056 142 1393
refl 1010
law 8085
mp 8083 8084 8086
intro 8087
mp 8058 8082 8088
= 330 4200
imp 8090 89
all 8091
imp 8092 89
= 70 4200
imp 8094 89
all 8095
imp 8096 89
= 746 5
imp 8098 89
all 8099
imp 8100 89
imp 338 8101
imp 771 8102
= 713 17
imp 8104 89
all 8105
imp 8106 89
imp 291 3000
imp 8107 8108
all 8109
spec 342 17 1393
spec 8110 5 8111
spec 8103 4130 8112
= 330 4812
imp 8114 89
all 8115
imp 8116 89
= 330 5561
imp 8118 89
all 8119
imp 8120 89
* 710 1127
= 59 8122
imp 8123 89
all 8124
imp 8125 89
imp 8126 510
imp 8037 8127
= 70 4812
imp 8129 89
all 8130
imp 8131 89
all 8128
imp 8133 89
imp 8132 8134
= 70 5561
imp 8136 89
all 8137
imp 8138 89
imp 8135 89
imp 8140 89
imp 8139 8141
mp 8140 1393 1393
intro 8143
intro 8144
mp 8142 1393 8145
intro 8146
dne 8147
mp 8133 1393 1393
intro 8149
intro 8150
mp 8135 8148 8151
intro 8152
dne 8153
spec 8128 17 8154
mp 8121 8155 1393
mp 8117 8156 1393
mp 334 8113 8157
= 59 4365
imp 8159 89
all 8160
imp 8161 89
spec 2231 142 2240
mp 1922 1393 1393
intro 8164
intro 8165
mp 1924 1393 8166
intro 8167
dne 8168
mp 1919 1393 1393
intro 8170
intro 8171
mp 1921 8169 8172
intro 8173
dne 8174
spec 1918 1 8175
= 1562 5561
imp 8177 89
all 8178
imp 8179 89
imp 2230 291
imp 1927 8181
imp 4107 89
imp 2236 291
imp 8183 8184
all 8185
spec 981 127 1393
spec 8186 1 8187
spec 8182 991 8188
mp 1899 8189 1393
= 1 744
refl 330
law 8192
subst 8191 330 5 1393 8193
mp 8139 1393 1393
intro 8195
intro 8196
mp 8142 1393 8197
intro 8198
dne 8199
subst 8037 5 330 8194 8200
mp 8180 8190 8201
mp 1889 8176 8202
= 1562 4812
imp 8204 89
all 8205
imp 8206 89
spec 8182 710 8188
mp 1899 8208 1393
mp 8132 1393 1393
intro 8210
intro 8211
mp 8135 8148 8212
intro 8213
dne 8214
subst 8126 5 330 8194 8215
mp 8207 8209 8216
mp 995 8203 8217
mp 784 8163 8218
subst 8162 330 5 1393 8219
mp 8097 8158 8220
mp 8093 1393 8221
intro 8222
gen 8223
mp 337 8089 8224
intro 8225
dne 8226
mp 8054 1393 8227
intro 8228
gen 8229
mp 8033 8050 8230
intro 8231
dne 8232
mp 1019 1393 8233
intro 8234
= 1551 0
spec 49 17 1393
subst 8236 0 5 7658 8237
refl 1526
law 8239
subst 4128 1526 0 8238 8240
spec 102 1 1393
subst 291 0 1526 8241 8242
mp 1019 1393 8243
intro 8244
mp 293 8235 8245
intro 8246
dne 8247
intro 8248
intro 8249
intro 8250
gen 8251
gen 8252
gen 8253
gen 8254
gen 8255
mp 1027 8006 8256
intro 8257
spec 332 1 1393
= 142 208
imp 8260 89
all 8261
spec 213 127 1393
mp 1899 8263 1393
= 163 17
* 163 208
= 8266 235
* 161 208
* 127 208
= 8268 8269
= 161 127
imp 8270 8271
* 1139 208
= 8273 236
= 1139 5
imp 8274 8275
all 8276
spec 244 163 1393
spec 8277 17 8278
spec 8272 1 8279
* 161 1
= 8281 330
* 161 710
= 8283 1
* 865 5
* 2612 17
= 8286 1
subst 8287 161 1010 4697 1393
* 5 4130
= 1 8286
* 4130 5
* 4200 17
= 8292 1
* 127 6852
* 142 1005
= 8295 1
* 1634 142
* 1010 1
* 17 746
= 8298 8299
spec 1545 127 1546
spec 8300 142 8301
* 163 142
= 8283 3428
spec 4626 5 4627
refl 8303
law 8306
subst 8304 163 1634 8305 8307
= 1 8283
* 142 70
= 8281 8310
spec 7107 5 7108
spec 8311 142 8312
subst 8309 8303 8294 8313 8307
subst 8296 8303 8297 8308 8314
subst 8296 8297 8289 8302 8315
* 127 744
* 142 1162
= 8318 746
refl 8317
law 8320
subst 8319 744 6852 7042 8321
* 4200 1
* 142 713
= 8323 8324
spec 7107 142 7108
spec 8325 5 8326
subst 8293 8317 8294 8322 8327
subst 8293 8294 8289 8316 8328
= 8286 1606
refl 8285
law 8331
subst 8330 865 4130 7445 8332
subst 8287 8291 8289 8329 8333
subst 8290 8285 8289 8334 8332
subst 8284 8297 8289 8302 8308
subst 8284 8289 8285 8335 8336
subst 8284 8285 1010 8288 8337
subst 8282 142 208 1393 8338
mp 8267 8280 8339
mp 8265 1393 8340
intro 8341
gen 8342
mp 8262 8264 8343
intro 8344
dne 8345
mp 288 8259 8346
intro 8347
mp 334 1393 8348
intro 8349
gen 8350
mp 971 1393 8351
intro 8352
dne 8353
intro 8354
intro 8355
gen 8356
gen 8357
gen 8358
mp 982 8258 8359
intro 8360
* 865 1
= 8362 161
imp 8363 89
all 8364
imp 8365 89
spec 8364 1 1393
= 8285 1
* 142 163
= 8369 746
refl 1560
law 8371
subst 8370 70 5 1393 8372
= 1 8369
= 8369 1
* 127 1606
* 142 1634
= 8377 1
* 5 865
= 8379 59
refl 1784
law 8381
subst 8380 813 1015 4628 8382
* 1551 17
* 6852 1
* 5 746
= 8385 8386
spec 85 127 1648
spec 8387 17 8388
* 330 17
* 744 127
= 8391 1551
spec 4626 1 4627
refl 8390
law 8394
subst 8392 330 1551 8393 8395
= 1 8391
spec 1564 17 7963
subst 8397 8390 8376 8398 8395
subst 8378 8390 8384 8396 8399
subst 8378 8384 1784 8389 8400
subst 8378 1784 1579 8383 8401
subst 8370 70 1606 1654 8372
subst 8375 8376 1579 8402 8403
subst 8374 1560 1579 8404 8372
= 8291 1
* 17 1551
= 8294 1
* 1606 127
spec 1647 127 1649
* 70 127
= 8303 4625
refl 8411
law 8413
subst 8412 70 1606 1654 8414
= 1 8303
spec 1544 127 1659
subst 8416 8411 8407 8417 8414
subst 8408 8411 8409 8415 8418
subst 8408 8409 1579 8410 8419
= 8317 330
refl 1540
law 8422
subst 8421 330 1551 8393 8423
* 4130 1
* 127 746
= 8425 8426
spec 1565 127 1566
spec 8427 1 8428
subst 8406 1540 8407 8424 8429
subst 8406 8407 1579 8420 8430
= 8285 64
refl 968
law 8433
subst 8432 813 1015 4628 8434
subst 8368 1539 1579 8431 8435
subst 8368 1579 1560 8405 8436
subst 8368 1560 163 8373 8437
mp 969 8367 8438
intro 8439
mp 8366 1393 8440
intro 8441
gen 8442
mp 290 1393 8443
intro 8444
dne 8445
intro 8446
gen 8447
gen 8448
gen 8449
mp 976 8361 8450
intro 8451
imp 3967 1408
= 25 142
imp 8454 89
all 8455
imp 8456 89
imp 8457 961
all 8458
spec 964 5 1393
spec 8459 5 8460
spec 8453 1 8461
spec 107 5 1393
mp 3957 8462 8463
gen 8464
gen 8465
mp 967 8452 8466
intro 8467
= 25 394
imp 8469 89
all 8470
imp 8471 89
imp 8472 961
all 8473
all 8474
imp 964 8475
all 8476
imp 3727 961
all 8478
all 8479
ind 964
imp 510 563
all 8482
imp 8483 89
imp 92 8484
imp 8485 89
imp 8486 89
imp 258 8487
imp 8488 89
spec 959 1 1393
imp 258 5871
all 8491
imp 8492 89
imp 5870 8493
imp 8494 89
imp 8495 89
imp 291 8496
imp 8497 89
spec 561 5 1393
mp 3727 8499 1393
subst 515 5 0 8500 2066
spec 571 1 1393
subst 8498 0 5 8501 8502
mp 8489 8490 8503
intro 8504
intro 8505
gen 8506
gen 8507
mp 8480 8481 8508
imp 616 261
= 623 17
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
imp 601 8515
imp 8516 89
imp 622 8517
imp 8518 89
imp 8510 8519
imp 8520 89
imp 8521 89
all 8522
spec 656 1 1393
spec 655 5 8524
imp 948 89
all 8526
imp 8527 89
imp 801 89
all 8529
= 8 142
imp 8531 89
all 8532
imp 8533 89
= 25 710
imp 8535 89
all 8536
imp 8537 89
imp 8538 961
imp 6104 961
all 8540
spec 8541 1 1393
spec 8539 17 8542
= 7 434
imp 8544 89
all 8545
imp 8546 89
spec 247 1 1393
spec 246 127 8548
imp 3761 201
imp 928 8550
= 480 17
imp 8552 89
all 8553
imp 8554 89
imp 123 6196
imp 8555 8556
all 8557
spec 140 208 1393
spec 8558 17 8559
spec 8551 394 8560
mp 8518 1393 1393
intro 8562
intro 8563
mp 8520 1393 8564
intro 8565
dne 8566
mp 616 1393 3688
intro 8568
mp 3640 3652 8569
mp 622 8567 8570
mp 601 1393 1393
intro 8572
intro 8573
mp 8516 8571 8574
intro 8575
dne 8576
mp 601 8561 8577
mp 5805 8578 1393
mp 8547 8549 8579
mp 8534 8543 8580
imp 5896 89
all 8582
imp 8583 89
spec 8582 1 1393
= 17 127
imp 1926 8586
+ 713 127
= 8588 142
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
imp 864 8593
imp 8594 89
imp 2457 8595
imp 8596 89
imp 8587 8597
imp 8598 89
imp 661 4044
all 8600
imp 8601 89
imp 784 8602
imp 8603 89
imp 8604 89
imp 510 8605
imp 8606 89
imp 8607 5896
imp 8599 8608
= 5 142
imp 4107 8610
= 184 991
imp 8612 89
all 8613
imp 8614 89
+ 1291 17
= 8616 710
imp 8617 89
all 8618
imp 8619 89
imp 8620 89
imp 8615 8621
imp 8622 89
imp 4113 8623
imp 8624 89
imp 8611 8625
imp 8626 89
imp 510 6109
all 8628
imp 8629 89
imp 995 8630
imp 8631 89
imp 8632 89
imp 258 8633
imp 8634 89
imp 8635 4052
imp 8627 8636
all 8637
imp 4325 919
= 184 1127
imp 8640 89
all 8641
imp 8642 89
+ 2463 17
= 8644 127
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
imp 8643 8649
imp 8650 89
imp 4330 8651
imp 8652 89
imp 8639 8653
imp 8654 89
imp 1916 671
all 8656
imp 8657 89
imp 510 8658
imp 8659 89
imp 8660 89
imp 1889 8661
imp 8662 89
imp 6266 8663
imp 8655 8664
all 8665
all 8666
spec 953 127 1393
spec 8667 17 8668
spec 8638 5 8669
spec 8609 1 8670
mp 940 8671 1393
mp 801 8672 1393
mp 948 8585 8673
intro 8674
mp 8584 1393 8675
intro 8676
gen 8677
mp 8530 8581 8678
intro 8679
dne 8680
mp 8528 1393 8681
intro 8682
gen 8683
mp 8523 8525 8684
intro 8685
dne 8686
mp 961 1393 8687
intro 8688
subst 8498 0 5 7658 8502
mp 8489 8490 8690
intro 8691
mp 961 1393 8692
intro 8693
mp 293 8689 8694
intro 8695
dne 8696
intro 8697
gen 8698
gen 8699
intro 8700
gen 8701
mp 8477 8509 8702
mp 965 8468 8703
intro 8704
imp 784 4044
all 8706
imp 8707 89
imp 784 8708
imp 8709 89
imp 8710 89
imp 661 8711
imp 8712 89
imp 8713 5896
imp 510 4044
all 8715
imp 8716 89
imp 784 8717
imp 8718 89
imp 8719 89
imp 258 8720
imp 8721 89
imp 4956 8722
all 8723
spec 682 17 1393
spec 8724 127 8725
spec 8714 1 8726
= 722 4979
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
= 3425 4034
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 8607 8713
imp 8741 8742
+ 710 1142
= 8744 2464
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 784 6109
all 8752
imp 8753 89
imp 995 8754
imp 8755 89
imp 8756 89
imp 661 8757
imp 8758 89
imp 8759 8635
imp 8751 8760
all 8761
imp 661 6250
all 8763
imp 8764 89
imp 1889 8765
imp 8766 89
imp 8767 89
imp 510 8768
imp 8769 89
imp 8770 6266
imp 2653 8771
all 8772
all 8773
spec 806 127 1393
spec 8774 5 8775
spec 8762 17 8776
spec 8743 1 8777
imp 1926 617
+ 713 5
= 8780 142
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
imp 874 8785
imp 8786 89
imp 2457 8787
imp 8788 89
imp 8779 8789
imp 8790 89
= 2687 4034
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 8791 8798
imp 292 1809
= 641 710
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
imp 317 8805
imp 8806 89
imp 443 8807
imp 8808 89
imp 8800 8809
imp 8810 89
+ 991 330
= 698 8812
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 8811 8819
all 8820
spec 916 17 1393
spec 8821 127 8822
spec 8799 5 8823
mp 940 8824 1393
mp 8734 8778 8825
mp 801 8826 1393
mp 793 8727 8827
intro 8828
intro 8829
gen 8830
gen 8831
gen 8832
gen 8833
mp 954 8705 8834
intro 8835
imp 616 206
+ 163 1
= 8838 142
imp 8839 89
imp 812 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
imp 622 8845
imp 8846 89
imp 8837 8847
imp 8848 89
imp 8849 89
all 8850
= 602 710
imp 8852 89
imp 601 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
imp 443 8858
imp 8859 89
imp 831 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
spec 839 17 1393
spec 8865 5 8866
+ 710 746
= 745 8868
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
spec 8873 1 1393
+ 5 70
+ 127 5857
= 8877 8878
spec 908 0 1393
= 698 1
+ 163 17
= 8882 1
+ 142 5848
= 1 8884
= 8884 1
+ 127 0
add0 127
law 8888
= 8884 143
refl 8878
law 8891
subst 8890 5857 0 5968 8892
subst 8886 8887 127 8889 8893
subst 8885 8878 127 8894 8892
imp 616 6329
= 184 127
imp 8897 89
all 8898
imp 8899 89
+ 330 17
= 8901 142
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
imp 8900 8906
imp 8907 89
imp 622 8908
imp 8909 89
imp 8896 8910
imp 8911 89
imp 918 292
= 162 710
imp 8914 89
imp 874 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 924 8920
imp 8921 89
imp 8913 8922
imp 8923 89
imp 918 1809
= 6010 710
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
imp 812 8930
imp 8931 89
imp 924 8932
imp 8933 89
imp 8925 8934
imp 8935 89
imp 8936 8839
imp 8924 8937
imp 1926 292
+ 1162 1
= 8940 991
imp 8941 89
imp 2461 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
imp 2457 8947
imp 8948 89
imp 8939 8949
imp 8950 89
imp 1926 1799
= 8780 991
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 874 8957
imp 8958 89
imp 2457 8959
imp 8960 89
imp 8952 8961
imp 8962 89
imp 8963 876
imp 8951 8964
all 8965
= 814 1127
imp 8967 89
imp 812 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 622 8973
imp 8974 89
imp 808 8975
imp 8976 89
= 1 991
imp 616 8978
= 623 1127
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
imp 601 8984
imp 8985 89
imp 622 8986
imp 8987 89
imp 8979 8988
imp 8989 89
= 602 991
imp 8990 8991
imp 8977 8992
all 8993
all 8994
spec 904 127 1393
spec 8995 17 8996
spec 8966 1 8997
spec 8938 5 8998
mp 8849 8999 1393
mp 8912 9000 1393
subst 8883 127 8878 8895 9001
+ 1606 5
= 1 8882
= 8882 42
refl 641
law 9006
subst 9005 70 1606 1654 9007
subst 9004 641 9003 9008 9007
+ 5 1606
spec 2180 1606 2181
= 698 25
refl 8877
law 9013
subst 9012 70 1606 1654 9014
subst 8881 9010 9003 9011 9015
subst 8881 9003 641 9009 9016
subst 8881 641 8878 9002 9017
mp 8879 8880 9018
intro 9019
mp 910 8876 9020
intro 9021
mp 8875 1393 9022
intro 9023
gen 9024
mp 8851 8867 9025
intro 9026
dne 9027
intro 9028
gen 9029
gen 9030
gen 9031
mp 917 8836 9032
intro 9033
imp 918 616
+ 865 1
= 9036 710
imp 9037 89
imp 874 9038
imp 9039 89
imp 9040 89
all 9041
imp 9042 89
imp 924 9043
imp 9044 89
imp 9035 9045
imp 9046 89
imp 8936 818
imp 9047 9048
imp 924 9049
imp 8963 879
imp 8951 9051
imp 2457 9052
all 9053
imp 8991 89
imp 601 9055
imp 9056 89
imp 8990 9057
imp 8977 9058
imp 622 9059
all 9060
all 9061
spec 898 127 1393
spec 9062 17 9063
spec 9054 5 9064
spec 9050 1 9065
mp 622 9066 8570
mp 825 9067 1393
mp 634 9068 1393
mp 603 1393 1393
intro 9070
intro 9071
mp 605 9069 9072
intro 9073
dne 9074
mp 603 1393 9075
intro 9076
+ 813 5
= 9078 1
mp 618 1393 1393
intro 9080
intro 9081
mp 633 1393 9082
intro 9083
dne 9084
mp 616 9085 1393
spec 3 1 1393
= 9078 13
= 813 1
* 0 5
spec 49 5 1393
= 813 1606
subst 9092 17 0 1393 1802
subst 9089 9090 0 9091 9093
refl 602
law 9095
subst 9088 69 0 9094 9096
subst 9079 2 1 9087 9097
subst 9079 1 127 9086 9098
mp 603 1393 9099
intro 9100
mp 977 9077 9101
intro 9102
dne 9103
intro 9104
intro 9105
gen 9106
gen 9107
gen 9108
gen 9109
mp 905 9034 9110
intro 9111
mp 822 1393 1393
intro 9113
intro 9114
mp 824 1393 9115
intro 9116
dne 9117
mp 622 9118 1393
= 9078 142
imp 9120 89
imp 928 9121
imp 9122 89
= 929 710
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
imp 928 9128
imp 9129 89
imp 864 9125
imp 9131 89
+ 2612 1
= 9133 991
imp 9134 89
imp 2461 9135
imp 9136 89
imp 919 89
imp 2109 9138
+ 865 5
= 9140 710
imp 9141 89
imp 6074 9142
imp 9143 89
+ 2612 17
= 9145 991
imp 9146 89
imp 6188 9147
imp 9148 89
+ 711 1
= 9150 991
imp 9151 89
imp 2461 9152
imp 9153 89
= 142 5
imp 9155 882
imp 9156 89
imp 9154 9157
imp 9149 9158
= 435 1127
imp 9160 89
all 9161
imp 9162 89
+ 6543 127
= 9164 1127
imp 9165 89
imp 9163 9166
imp 9167 89
+ 1164 1
= 9169 1127
imp 9170 89
imp 4150 9171
imp 9172 89
= 710 5
imp 2109 89
imp 9174 9175
imp 9176 89
imp 9173 9177
imp 9168 9178
all 9179
= 480 1124
imp 9181 89
all 9182
imp 9183 89
+ 6562 17
= 9185 1124
imp 9186 89
imp 9184 9187
imp 9188 89
= 7 1124
imp 9190 89
all 9191
imp 9192 89
+ 1142 1
= 9194 1124
imp 9195 89
imp 9193 9196
imp 9197 89
= 991 5
imp 9199 882
imp 9200 89
imp 9198 9201
imp 9189 9202
all 9203
all 9204
= 480 1942
imp 9206 89
all 9207
imp 9208 89
= 5070 1942
imp 9210 89
imp 9209 9211
imp 9212 89
= 7 1942
imp 9214 89
all 9215
imp 9216 89
+ 2644 1
= 9218 1942
imp 9219 89
imp 9217 9220
imp 9221 89
imp 9222 884
imp 9213 9223
all 9224
all 9225
all 9226
= 866 1968
imp 9228 89
imp 864 9229
imp 9230 89
= 875 1968
imp 9232 89
imp 874 9233
imp 9234 89
imp 9235 884
imp 9231 9236
all 9237
all 9238
all 9239
all 9240
spec 891 710 1393
spec 9241 142 9242
spec 9227 127 9243
spec 9205 5 9244
spec 9180 1 9245
spec 9159 17 9246
mp 9144 9247 1393
mp 9132 9248 1393
mp 919 1393 1393
intro 9250
intro 9251
mp 9139 9249 9252
intro 9253
dne 9254
subst 9137 5 17 9255 1393
intro 9256
mp 864 1393 1393
mp 9124 9258 1393
intro 9259
mp 9132 9257 9260
mp 870 1393 9261
intro 9262
gen 9263
mp 9126 1393 9264
intro 9265
dne 9266
intro 9267
mp 9127 1393 1393
intro 9269
intro 9270
mp 9129 1393 9271
intro 9272
dne 9273
mp 9127 9268 9274
intro 9275
mp 928 1393 1393
intro 9277
intro 9278
mp 9129 1393 9279
intro 9280
dne 9281
mp 928 9276 9282
intro 9283
imp 918 8610
imp 924 9130
imp 9286 89
imp 9285 9287
mp 9286 1393 1393
intro 9289
intro 9290
mp 9288 1393 9291
intro 9292
dne 9293
mp 924 9294 1393
mp 9130 9284 9295
intro 9296
mp 815 1393 1393
intro 9298
intro 9299
mp 817 1393 9300
intro 9301
dne 9302
mp 815 9297 9303
intro 9304
mp 817 1393 3151
intro 9306
dne 9307
mp 812 9305 9308
intro 9309
mp 818 9310 1393
mp 9123 1393 9311
intro 9312
gen 9313
mp 820 9119 9314
intro 9315
dne 9316
intro 9317
intro 9318
intro 9319
gen 9320
gen 9321
gen 9322
gen 9323
mp 899 9112 9324
intro 9325
spec 573 142 1393
= 298 394
imp 9328 89
all 9329
imp 9330 89
= 298 434
imp 9332 89
all 9333
imp 9334 89
imp 6206 302
imp 9335 9336
imp 123 302
imp 443 9338
all 9339
spec 140 51 1393
spec 9340 183 9341
spec 9337 142 9342
imp 112 578
spec 190 0 1393
spec 9344 17 9345
mp 3644 9346 3651
mp 9331 9343 9347
intro 9258
intro 9349
mp 869 1393 9350
intro 9351
dne 9352
mp 864 9348 9353
mp 2457 9327 9354
= 142 17
imp 880 89
imp 9356 9357
imp 9358 89
= 435 6
imp 9360 89
all 9361
imp 9362 89
* 208 142
+ 9364 127
= 9365 991
imp 9366 89
imp 9363 9367
imp 9368 89
* 208 17
+ 9370 5
= 9371 991
imp 9372 89
imp 188 9373
imp 9374 89
= 128 710
imp 9376 89
all 9377
imp 9378 89
= 3545 127
imp 9380 89
all 9381
imp 9382 89
= 8 991
imp 9384 89
all 9385
imp 9386 89
= 710 1
imp 9387 9388
imp 6192 9389
spec 229 142 1393
spec 9390 17 9391
= 480 183
imp 9393 89
all 9394
imp 9395 89
* 6 127
+ 9397 17
= 9398 1127
+ 58 142
= 9400 1127
imp 9401 8534
imp 9399 9402
imp 9396 9403
= 435 394
imp 9405 89
all 9406
imp 9407 89
* 183 5
+ 9409 127
= 9410 1124
* 183 1
+ 9412 710
= 9413 1124
imp 9414 219
imp 9411 9415
imp 9408 9416
all 9417
+ 841 1
= 9419 434
imp 9420 89
all 9421
imp 9422 89
* 394 5
+ 9424 142
= 9425 1942
+ 584 17
= 9427 1942
imp 9428 219
imp 9426 9429
imp 9423 9430
all 9431
all 9432
= 847 1968
= 850 1968
imp 9435 219
imp 9434 9436
imp 845 9437
all 9438
all 9439
all 9440
= 847 6433
= 850 6433
imp 9443 219
imp 9442 9444
imp 845 9445
all 9446
all 9447
all 9448
all 9449
spec 859 991 1393
spec 9450 1 9451
spec 9441 5 9452
spec 9433 127 9453
spec 9418 17 9454
spec 9404 142 9455
mp 188 9456 1393
mp 9372 9457 1393
mp 9366 9458 1393
mp 9383 9392 9459
= 9419 183
imp 9461 89
all 9462
imp 9463 89
* 6 710
+ 9465 142
= 9466 1127
+ 58 17
= 9468 1127
imp 9469 9387
imp 9467 9470
imp 9464 9471
+ 6169 1
= 9473 394
imp 9474 89
all 9475
imp 9476 89
+ 9409 710
= 9478 1124
+ 9412 127
= 9480 1124
imp 9481 219
imp 9479 9482
imp 9477 9483
all 9484
s 1127
+ 9486 1
= 9487 434
imp 9488 89
all 9489
imp 9490 89
+ 9424 991
= 9492 1942
imp 9493 9429
imp 9491 9494
all 9495
all 9496
spec 9441 127 9452
spec 9497 5 9498
spec 9485 142 9499
spec 9472 17 9500
mp 9363 9501 1393
mp 9366 9502 1393
mp 9372 9503 1393
mp 9379 9460 9504
mp 9356 1393 9505
+ 9364 5
= 9365 9507
= 3457 42
imp 9509 9356
= 3546 13
imp 9511 9174
all 9512
spec 46 127 1393
spec 9513 5 9514
spec 9510 9364 9515
= 9466 1
= 1127 1
= 9398 9468
subst 1799 142 17 9505 1805
refl 9371
law 9521
subst 9519 17 142 9520 9522
= 1 9398
subst 9524 9371 991 1393 9522
subst 9518 9371 9507 9523 9525
subst 9517 991 9507 9526 1393
mp 9508 9516 9527
mp 880 9506 9528
intro 9529
intro 9530
mp 9372 1393 1393
intro 9532
intro 9533
mp 9374 1393 9534
intro 9535
dne 9536
mp 9372 9531 9537
intro 9538
mp 188 1393 1393
intro 9540
intro 9541
mp 9374 1393 9542
intro 9543
dne 9544
mp 188 9539 9545
intro 9546
+ 1551 17
= 9548 1127
imp 9549 89
imp 6196 9550
imp 9551 89
subst 9552 710 208 1393 1393
mp 9375 9547 9553
intro 9554
mp 9366 1393 1393
intro 9556
intro 9557
mp 9368 1393 9558
intro 9559
dne 9560
mp 9366 9555 9561
intro 9562
mp 9363 1393 1393
intro 9564
intro 9565
mp 9368 1393 9566
intro 9567
dne 9568
mp 9363 9563 9569
intro 9570
= 9419 5
imp 9572 89
all 9573
imp 9574 89
+ 3428 142
= 9576 1127
imp 9577 89
imp 9575 9578
imp 9579 89
subst 9580 710 208 1393 1393
mp 9369 9571 9581
mp 9359 1393 9582
intro 9583
gen 9584
mp 2257 9355 9585
intro 9586
dne 9587
intro 9588
intro 9589
gen 9590
gen 9591
gen 9592
gen 9593
gen 9594
gen 9595
mp 892 9326 9596
intro 9597
* 841 17
+ 9599 142
s 9600
+ 9601 1
= 9602 9600
imp 9603 89
all 9604
imp 9605 89
spec 196 847 1393
* 841 5
+ 9608 127
+ 9609 1
= 9610 9600
imp 9611 89
all 9612
imp 9613 89
= 9602 9609
imp 9615 89
all 9616
imp 9617 89
* 6169 127
+ 9619 710
s 9620
+ 9621 1
* 6169 17
+ 9623 142
= 9622 9624
imp 9625 89
all 9626
imp 9627 89
+ 9624 1
= 9629 5
imp 9630 89
all 9631
imp 9632 89
= 9622 5
imp 9634 89
all 9635
imp 9636 89
imp 9633 9637
imp 9628 9638
* 9486 142
+ 9640 991
s 9641
+ 9642 1
= 9643 17
imp 9644 89
all 9645
imp 9646 89
= 9643 5
imp 9648 89
all 9649
imp 9650 89
imp 123 9651
imp 9647 9652
all 9653
s 847
spec 140 9655 1393
spec 9654 850 9656
spec 9639 847 9657
+ 9599 841
+ 9659 1
= 9660 9609
imp 9661 89
all 9662
imp 9663 89
= 9602 9659
imp 9665 89
all 9666
imp 9667 89
+ 9619 6169
= 9622 9669
imp 9670 89
all 9671
imp 9672 89
+ 9669 1
= 9674 5
imp 9675 89
all 9676
imp 9677 89
imp 9678 9637
imp 9673 9679
+ 846 434
spec 9654 9681 9656
spec 9680 850 9682
+ 9599 434
+ 9684 1
= 9685 9659
imp 9686 89
all 9687
imp 9688 89
= 9602 9684
imp 9690 89
all 9691
imp 9692 89
+ 9619 841
= 9622 9694
imp 9695 89
all 9696
imp 9697 89
+ 9694 1
= 9699 5
imp 9700 89
all 9701
imp 9702 89
imp 9703 9637
imp 9698 9704
+ 846 394
spec 9654 9706 9656
spec 9705 9681 9707
= 9655 9706
= 9601 1
imp 9710 9637
spec 125 9655 1393
spec 9711 9706 9712
= 1 9684
addS 846 127
law 9715
refl 9706
law 9717
subst 9714 9706 9655 9716 9718
mp 9709 9713 9719
mp 9693 9708 9720
+ 9599 1
= 9722 9599
imp 9723 89
all 9724
imp 9725 89
+ 9619 1
= 9727 9619
imp 9728 89
all 9729
imp 9730 89
+ 9619 5
= 9699 9732
imp 9733 89
all 9734
imp 9735 89
imp 9575 9736
imp 9731 9737
+ 9640 1
= 9739 9640
imp 9740 89
all 9741
imp 9742 89
+ 9640 17
+ 9744 1
+ 9640 5
= 9745 9746
imp 9747 89
all 9748
imp 9749 89
imp 123 9750
imp 9743 9751
all 9752
s 1124
* 9754 710
+ 9755 1
= 9756 127
imp 9757 89
all 9758
imp 9759 89
+ 9755 17
+ 9761 1
= 9762 150
imp 9763 89
all 9764
imp 9765 89
imp 123 9766
imp 9760 9767
all 9768
all 9769
spec 159 846 1393
spec 9770 846 9771
spec 9753 394 9772
spec 9738 434 9773
spec 107 846 1393
mp 9726 9774 9775
mp 845 9776 1393
mp 9689 9721 9777
mp 9668 9683 9778
+ 9608 1
= 9780 9609
imp 9781 89
all 9782
imp 9783 89
= 9660 9608
imp 9785 89
all 9786
imp 9787 89
= 9674 9623
imp 9789 89
all 9790
imp 9791 89
+ 9623 1
= 9793 5
imp 9794 89
all 9795
imp 9796 89
imp 9797 9678
imp 9792 9798
+ 9640 9486
+ 9800 1
= 9801 17
imp 9802 89
all 9803
imp 9804 89
= 9801 5
imp 9806 89
all 9807
imp 9808 89
imp 123 9809
imp 9805 9810
all 9811
spec 140 9681 1393
spec 9812 849 9813
spec 9799 850 9814
* 841 183
+ 9816 1
= 9817 9608
imp 9818 89
all 9819
imp 9820 89
= 9660 9816
imp 9822 89
all 9823
imp 9824 89
* 6169 394
= 9674 9826
imp 9827 89
all 9828
imp 9829 89
+ 9826 1
= 9831 5
imp 9832 89
all 9833
imp 9834 89
imp 9835 9678
imp 9830 9836
* 434 6
spec 9812 9838 9813
spec 9837 849 9839
= 9681 9838
= 9659 1
imp 9842 9678
spec 125 9681 1393
spec 9843 9838 9844
= 1 9816
mulS 434 5
law 9847
refl 9838
law 9849
subst 9846 9838 9681 9848 9850
mp 9841 9845 9851
mp 9825 9840 9852
= 9419 841
imp 9854 89
all 9855
imp 9856 89
= 9473 6169
imp 9858 89
all 9859
imp 9860 89
* 6169 5
= 9831 9862
imp 9863 89
all 9864
imp 9865 89
imp 6196 9866
imp 9861 9867
= 9487 9486
imp 9869 89
all 9870
imp 9871 89
* 9486 17
+ 9873 1
* 9486 5
= 9874 9875
imp 9876 89
all 9877
imp 9878 89
imp 123 9879
imp 9872 9880
all 9881
+ 9754 1
= 9883 127
imp 9884 89
all 9885
imp 9886 89
* 9754 17
+ 9888 1
= 9889 163
imp 9890 89
all 9891
imp 9892 89
imp 123 9893
imp 9887 9894
all 9895
all 9896
spec 172 434 1393
spec 9897 434 9898
spec 9882 6 9899
spec 9868 1 9900
spec 107 434 1393
mp 9857 9901 9902
mp 201 9903 1393
mp 9821 9853 9904
mp 9788 9815 9905
= 850 850
spec 9782 17 1393
refl 850
law 9909
mp 9907 9908 9910
intro 9911
mp 9784 9906 9912
mp 9664 9779 9913
mp 9618 9658 9914
= 850 847
= 9609 1
imp 9917 9633
spec 125 850 1393
spec 9918 847 9919
= 1 9600
refl 847
law 9922
subst 9921 847 710 1393 9923
subst 9917 710 847 9924 1393
mp 9916 9920 9925
mp 9614 9915 9926
mp 9606 9607 9927
intro 9928
imp 219 89
spec 359 1 1393
spec 358 5 9931
mp 9930 9932 1393
mp 201 9929 9933
intro 9934
dne 9935
intro 9936
intro 9937
intro 9938
gen 9939
gen 9940
gen 9941
gen 9942
gen 9943
gen 9944
mp 860 9598 9945
intro 9946
= 602 142
imp 9948 89
imp 601 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 302 9957
spec 614 5 1393
spec 9958 1 9959
mp 302 9960 3986
imp 8851 89
imp 918 206
imp 879 89
all 9964
imp 9965 89
imp 924 9966
imp 9967 89
imp 9963 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
spec 9971 5 1393
imp 818 9047
imp 879 8951
all 9976
imp 9057 8977
all 9978
all 9979
spec 829 127 1393
spec 9980 17 9981
spec 9977 5 9982
spec 9975 1 9983
mp 606 9984 1393
mp 825 9974 9985
intro 9986
mp 9973 1393 9987
intro 9988
gen 9989
mp 608 1393 9990
intro 9991
dne 9992
mp 9962 1393 9993
intro 9994
gen 9995
mp 611 9961 9996
intro 9997
dne 9998
mp 838 1393 9999
intro 10000
= 0 0
imp 206 10002
+ 5859 1
= 10004 17
imp 10005 89
imp 317 10006
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
imp 302 10011
imp 10012 89
imp 10003 10013
imp 10014 89
spec 836 0 1393
intro 3687
mp 10003 1393 10017
spec 3704 1 3705
mp 302 10019 1393
mp 3645 10020 4005
intro 10021
dne 10022
intro 10023
mp 10012 10018 10024
intro 10025
mp 10015 10016 10026
intro 10027
mp 838 1393 10028
intro 10029
mp 207 10001 10030
intro 10031
dne 10032
gen 10033
gen 10034
mp 840 9947 10035
intro 10036
spec 3704 17 3705
= 298 183
imp 10039 89
all 10040
imp 10041 89
imp 201 302
imp 10042 10043
spec 9340 208 9341
spec 10044 17 10045
spec 9344 1 9345
mp 112 10047 3889
mp 578 10046 10048
mp 605 1393 8574
intro 10050
dne 10051
mp 601 10049 10052
mp 622 10038 10053
mp 3639 10054 3681
intro 10055
dne 10056
intro 10057
mp 808 1393 10058
spec 819 1 1393
mp 606 10060 1393
intro 10061
intro 10062
mp 822 10059 10063
intro 10064
intro 10065
gen 10066
gen 10067
gen 10068
gen 10069
mp 830 10037 10070
intro 10071
+ 127 69
+ 0 70
= 10073 10074
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
spec 708 1 1393
spec 707 5 10082
+ 142 69
= 10084 10074
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
+ 142 70
= 10073 10092
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
all 10097
imp 10098 89
+ 142 163
+ 710 330
= 10100 10101
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
+ 710 163
+ 17 330
= 10109 10110
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
= 10100 10110
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
imp 10117 10124
imp 10108 10125
+ 710 744
= 10127 756
imp 10128 89
all 10129
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
= 10127 747
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
imp 754 10141
imp 10134 10142
all 10143
spec 742 1 1393
spec 741 5 10145
spec 10144 17 10146
spec 10126 0 10147
+ 127 70
= 10084 10149
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
= 698 10101
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10117 10163
spec 766 1 1393
spec 765 17 10165
spec 10164 5 10166
= 1290 1301
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 10174 10117
imp 2444 10175
= 330 991
imp 10177 89
all 10178
imp 10179 89
imp 2631 754
imp 10180 10181
all 10182
spec 776 1 1393
spec 775 127 10184
spec 10183 17 10185
spec 10176 5 10186
mp 790 1393 1393
intro 10188
intro 10189
mp 792 1393 10190
intro 10191
dne 10192
mp 789 10193 7625
intro 10194
dne 10195
mp 661 10187 10196
mp 721 10197 1393
mp 10156 10167 10198
mp 10099 10148 10199
spec 779 1 1393
spec 778 17 10201
mp 792 1393 1422
intro 10203
dne 10204
mp 510 10202 10205
mp 10091 10200 10206
mp 10081 10083 10207
mp 258 1393 10208
mp 661 1393 10196
mp 2450 1393 1393
intro 10211
intro 10212
mp 2452 1393 10213
intro 10214
dne 10215
mp 2447 1393 1393
intro 10217
intro 10218
mp 2449 10216 10219
intro 10220
dne 10221
spec 2446 1 10222
+ 710 69
= 10224 10074
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
spec 707 127 10082
= 10224 10092
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
+ 991 163
= 10240 10101
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
= 10240 10110
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
imp 10117 10254
imp 10247 10255
+ 1127 744
= 10257 756
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
= 10257 747
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
imp 754 10271
imp 10264 10272
all 10273
spec 741 127 10145
spec 10274 17 10275
spec 10256 0 10276
+ 710 70
= 10084 10278
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
spec 10164 127 10166
= 8744 2624
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 10293 10117
imp 5902 10294
imp 2662 754
imp 1941 10296
all 10297
spec 775 142 10184
spec 10298 17 10299
spec 10295 127 10300
mp 784 10301 1393
= 3271 2624
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 10309 6361
spec 6325 127 6326
spec 10310 17 10311
mp 1299 10312 1393
mp 8741 10302 10313
mp 10285 10286 10314
mp 10239 10277 10315
mp 510 10202 1393
mp 10091 10316 10317
mp 10231 10232 10318
mp 661 10223 10319
mp 784 10320 1393
intro 10321
intro 10322
gen 10323
mp 795 10210 10324
intro 10325
mp 798 10209 10326
intro 10327
intro 10328
intro 10329
gen 10330
gen 10331
gen 10332
gen 10333
mp 807 10072 10334
intro 10335
+ 0 746
= 745 10337
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
+ 17 5848
= 10345 699
imp 10346 89
all 10347
imp 10348 89
spec 10342 0 1393
+ 5 5857
= 10351 10074
spec 10347 1 1393
= 10345 1
= 163 1
+ 0 163
= 1 10356
= 10356 1
+ 0 1606
spec 3 1606 1393
= 10356 2
refl 10074
law 10362
subst 10361 70 1606 1654 10363
subst 10358 10359 1606 10360 10364
subst 10357 10074 1606 10365 10363
subst 10355 1606 10074 10366 1654
subst 1810 70 5 1393 1812
subst 881 70 10074 10367 10368
add0 5
law 10370
= 10345 25
refl 10351
law 10373
subst 10372 5857 0 5968 10374
subst 10354 5339 5 10371 10375
subst 10354 5 10074 10369 10376
mp 10352 10353 10377
intro 10378
mp 10349 10350 10379
intro 10380
mp 10344 1393 10381
intro 10382
gen 10383
mp 290 1393 10384
intro 10385
dne 10386
intro 10387
gen 10388
gen 10389
mp 780 10336 10390
intro 10391
= 3425 2424
imp 10393 89
all 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
= 8744 6232
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
+ 991 2644
+ 710 1131
= 10407 10408
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
* 1127 813
+ 710 10416
= 10417 6232
imp 10418 89
all 10419
imp 10420 89
spec 10413 69 1393
* 991 69
+ 142 10423
+ 127 4755
= 10424 10425
spec 10419 70 1393
= 10417 1
* 1233 5
+ 142 10429
* 1137 17
+ 710 10431
= 10432 1
+ 127 2232
* 1137 5
+ 142 10435
= 10436 1
* 1 2298
+ 10438 127
* 1127 163
+ 142 10440
= 1 10441
= 10441 1
+ 127 10438
spec 3458 10438 3459
= 10441 143
= 10440 1
* 991 1606
* 1127 1634
= 10449 1
* 1 1233
* 5 1137
= 10452 59
refl 10451
law 10454
subst 10453 1233 2298 4403 10455
* 2304 17
* 5 1127
* 10458 1
* 5 2463
= 10459 10460
spec 85 991 1648
spec 10461 17 10462
* 1291 17
* 1142 127
= 10465 1551
spec 4401 1 4402
refl 10464
law 10468
subst 10466 1291 2304 10467 10469
= 1 10465
spec 4425 1 4426
spec 4606 17 10472
subst 10471 10464 10448 10473 10469
subst 10450 10464 10457 10470 10474
subst 10450 10457 10451 10463 10475
subst 10450 10451 10438 10456 10476
= 10440 2463
refl 4755
law 10479
subst 10478 70 1606 1654 10480
subst 10447 10448 10438 10477 10481
refl 10425
law 10483
subst 10446 4755 10438 10482 10484
subst 10443 10444 10439 10445 10485
subst 10442 10425 10439 10486 10484
= 10436 143
= 10435 1
* 3556 5
= 10490 1
* 17 2304
* 127 10458
= 10493 1
* 1606 991
spec 1647 991 1649
* 70 991
* 163 1127
= 10498 4400
refl 10497
law 10500
subst 10499 70 1606 1654 10501
= 1 10498
spec 1544 991 1659
subst 10503 10497 10492 10504 10501
subst 10494 10497 10495 10502 10505
subst 10494 10495 10438 10496 10506
* 127 1142
= 10508 330
refl 4710
law 10510
subst 10509 1291 2304 10467 10511
* 127 2463
= 4723 10513
spec 1565 991 1566
spec 10514 1 10515
subst 10491 4710 10492 10512 10516
subst 10491 10492 10438 10507 10517
= 10435 64
refl 2232
law 10520
subst 10519 1233 2298 4403 10521
subst 10489 4709 10438 10518 10522
refl 10434
law 10524
subst 10488 2232 10438 10523 10525
subst 10437 10444 10439 10445 10526
subst 10437 10439 10425 10487 10527
+ 142 64
= 3425 10529
= 1 1137
refl 1233
law 10532
subst 10531 1233 710 1393 10533
subst 10530 710 1233 10534 3520
subst 3517 10434 10425 10528 10535
subst 3566 714 10425 10536 1393
+ 710 1606
= 10432 10538
refl 10430
law 10540
subst 10539 1233 710 1393 10541
subst 10433 712 10425 10537 10542
+ 4393 142
= 1 10432
+ 142 4393
spec 3547 4393 3548
= 10432 3545
= 10431 1
* 2298 5
* 3556 17
= 10551 1
* 17 3436
* 127 3505
= 10554 1
* 1526 991
spec 1541 991 1547
* 69 991
* 813 1127
= 10559 4400
refl 10558
law 10561
subst 10560 69 1526 1555 10562
= 1 10559
spec 1561 991 1567
subst 10564 10558 10553 10565 10562
subst 10555 10558 10556 10563 10566
subst 10555 10556 4393 10557 10567
* 17 1164
* 127 2490
= 10570 330
refl 10569
law 10572
subst 10571 1164 3436 4414 10573
spec 10514 5 10515
subst 10552 10569 10553 10574 10575
subst 10552 10553 4393 10568 10576
= 10431 1606
refl 10429
law 10579
subst 10578 1233 2298 4403 10580
subst 10549 10550 4393 10577 10581
subst 10548 10429 4393 10582 10541
subst 10433 10546 10544 10547 10583
subst 10545 10430 10544 10584 10541
= 10417 3545
= 10416 1
= 10416 2463
refl 10423
law 10589
subst 10588 69 1526 1555 10590
subst 10587 4246 4393 4432 10591
refl 10424
law 10593
subst 10586 10423 4393 10592 10594
subst 10428 10546 10544 10547 10595
subst 10428 10544 10430 10585 10596
subst 10428 10430 10425 10543 10597
mp 10426 10427 10598
intro 10599
mp 10421 10422 10600
intro 10601
mp 10415 1393 10602
intro 10603
gen 10604
mp 717 1393 10605
intro 10606
dne 10607
mp 10406 1393 10608
intro 10609
gen 10610
mp 720 1393 10611
intro 10612
dne 10613
mp 10399 1393 10614
intro 10615
gen 10616
mp 770 1393 10617
intro 10618
dne 10619
intro 10620
intro 10621
gen 10622
gen 10623
gen 10624
gen 10625
mp 777 10392 10626
intro 10627
spec 8739 1 1393
= 747 745
spec 8729 5 1393
+ 142 1162
= 1 10632
refl 745
law 10634
subst 10633 745 747 1393 10635
mp 10630 10631 10636
intro 10637
mp 8731 10629 10638
intro 10639
mp 8741 1393 10640
intro 10641
gen 10642
mp 750 1393 10643
intro 10644
dne 10645
mp 8734 1393 10646
intro 10647
gen 10648
mp 753 1393 10649
intro 10650
dne 10651
intro 10652
gen 10653
gen 10654
gen 10655
mp 767 10628 10656
intro 10657
= 3289 10408
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
+ 1124 2944
+ 991 2946
= 10666 10667
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
all 10672
imp 10673 89
* 1124 148
+ 1127 10675
= 10676 10408
imp 10677 89
all 10678
imp 10679 89
spec 10672 150 1393
* 1127 150
+ 991 10682
* 1127 25
+ 142 10684
= 10683 10685
spec 10678 25 1393
= 10676 1
+ 991 1137
+ 10689 1142
+ 1127 6501
+ 10691 1129
= 10692 1
+ 710 2490
+ 10694 1142
+ 991 4441
+ 10696 1129
= 10697 1
+ 8744 2490
+ 991 1129
+ 10700 4441
= 10701 1
+ 6232 2490
+ 3344 4441
= 10704 1
+ 3505 142
+ 4400 10706
* 1124 150
+ 710 10708
= 1 10709
= 10709 1
+ 4400 3505
+ 142 10712
+ 5444 5098
+ 710 10714
= 10715 1
+ 142 3505
+ 4400 10717
+ 710 5098
+ 5444 10719
+ 5444 1
= 10720 10721
spec 3547 3505 3548
refl 10718
law 10724
subst 10722 10717 10706 10723 10725
+ 710 10721
+ 5444 3545
= 10727 10728
+ 991 8
+ 5 5124
= 10730 10731
all 10732
spec 34 142 1393
spec 10733 4400 10734
spec 10729 3505 10735
subst 10716 10718 10707 10726 10736
= 10709 3545
= 10708 1
* 1127 42
* 1124 7236
= 10741 1
+ 2463 2490
+ 2644 4441
= 10744 1
+ 4400 2490
+ 5444 4441
= 10747 10721
refl 10746
law 10749
subst 10748 2490 3505 5322 10750
= 10744 6583
refl 10743
law 10753
subst 10752 2463 4400 5460 10754
subst 10745 10746 10712 10751 10755
* 1124 8
+ 2644 1131
= 10757 10758
spec 5710 1 5711
spec 10759 17 10760
subst 10742 10743 10712 10756 10761
= 10708 1131
spec 7556 1 7557
refl 10684
law 10765
subst 10763 25 42 10764 10766
subst 10739 10740 10712 10762 10767
refl 10685
law 10769
subst 10738 10684 10712 10768 10770
subst 10711 10713 10707 10737 10771
subst 10710 10685 10707 10772 10770
+ 4400 142
+ 10774 3505
+ 5444 710
+ 10776 5098
= 10777 1
+ 10776 1
= 10779 10728
+ 7004 5
+ 10781 1
+ 7004 8
= 10782 10783
all 10784
spec 23 4400 1393
spec 10785 142 10786
spec 10780 3505 10787
subst 10778 10718 10707 10726 10788
+ 10774 2490
+ 10776 4441
= 10791 10779
refl 10790
law 10793
subst 10792 2490 3505 5322 10794
= 10704 6583
= 3344 1
+ 142 4400
spec 3547 4400 3548
= 3344 3545
refl 6232
law 10801
subst 10800 2463 4400 5460 10802
subst 10797 10798 10774 10799 10803
refl 10703
law 10805
subst 10796 6232 10774 10804 10806
subst 10705 10790 10775 10795 10807
subst 10705 10775 10707 10789 10808
subst 10705 10707 10685 10773 10809
= 10701 6583
refl 10699
law 10812
subst 10811 8744 6232 1393 10813
subst 10702 10703 10685 10810 10814
+ 10458 5084
= 1 10701
+ 10458 710
+ 10818 3505
+ 7367 991
+ 10820 5098
= 10821 1
+ 10458 5119
+ 7367 5121
+ 7367 1
= 10824 10825
refl 10823
law 10827
subst 10826 5119 5084 5128 10828
+ 10820 1
+ 7367 5124
= 10830 10831
+ 7374 5
+ 10833 1
+ 7374 8
= 10834 10835
all 10836
spec 23 10458 1393
spec 10837 710 10838
spec 10832 3505 10839
subst 10822 10823 10816 10829 10840
+ 10818 2490
+ 10820 4441
= 10843 10830
refl 10842
law 10845
subst 10844 2490 3505 5322 10846
= 10700 1
+ 710 10458
spec 5126 10458 5127
= 10700 5124
spec 5320 5 5321
refl 8744
law 10853
subst 10851 1142 10458 10852 10854
subst 10848 10849 10818 10850 10855
subst 10811 8744 10818 10856 10813
subst 10702 10842 10819 10847 10857
subst 10702 10819 10816 10841 10858
subst 10817 10699 10816 10859 10813
+ 5084 10458
+ 5366 7367
= 10862 1
+ 3505 10818
+ 5098 10825
+ 7367 5215
= 10865 10866
spec 5231 10458 5232
spec 10867 710 10868
+ 3505 10849
+ 991 7367
+ 5098 10871
= 10872 5215
refl 10870
law 10874
subst 10873 10849 10818 10850 10875
spec 5404 10458 5410
subst 10863 10870 10864 10876 10877
subst 10863 10864 10816 10869 10878
+ 5084 1142
+ 5366 1129
= 10881 5402
refl 10880
law 10883
subst 10882 1142 10458 10852 10884
+ 1 1129
= 10697 10886
= 10696 1
= 10696 5124
refl 10694
law 10890
subst 10889 2490 3505 5322 10891
subst 10888 5119 5084 5128 10892
refl 10695
law 10894
subst 10887 10694 5084 10893 10895
subst 10698 10880 10861 10885 10896
subst 10698 10861 10816 10879 10897
subst 10698 10816 10699 10860 10898
subst 10698 10699 10685 10815 10899
= 10692 10886
refl 10690
law 10902
subst 10901 10689 10694 1393 10903
subst 10693 10695 10685 10900 10904
+ 3556 991
+ 10458 10906
= 1 10692
+ 10906 10458
* 142 1124
+ 10910 1127
+ 10911 7367
= 10912 1
+ 10458 991
+ 3556 10914
+ 10910 10825
+ 10910 1
+ 7367 10917
= 10916 10918
* 710 1942
+ 10920 8
+ 10920 1
+ 5 10922
= 10921 10923
all 10924
spec 34 3556 1393
spec 10925 10458 10926
spec 10919 991 10927
+ 991 10458
+ 3556 10929
+ 1127 7367
+ 10910 10931
= 10932 10917
spec 7196 10458 7197
refl 10930
law 10935
subst 10933 10929 10914 10934 10936
+ 10911 1
+ 10910 5136
= 10938 10939
+ 10920 5
+ 10941 1
= 10942 10921
all 10943
spec 23 3556 1393
spec 10944 991 10945
spec 10940 10458 10946
subst 10913 10930 10915 10937 10947
subst 10913 10915 10907 10928 10948
+ 10906 1142
+ 10911 1129
= 10951 10938
refl 10950
law 10953
subst 10952 1142 10458 10852 10954
= 10691 1
+ 991 3556
spec 7196 3556 7197
= 10691 5136
spec 5320 127 5321
refl 10689
law 10961
subst 10959 1137 3556 10960 10962
subst 10956 10957 10906 10958 10963
subst 10901 10689 10906 10964 10903
subst 10693 10950 10909 10955 10965
subst 10693 10909 10907 10949 10966
subst 10908 10690 10907 10967 10903
+ 10458 3556
+ 991 10969
+ 7367 10910
+ 1127 10971
= 10972 1
+ 10458 10957
+ 1127 10910
+ 7367 10975
= 10976 10825
refl 10974
law 10978
subst 10977 10957 10906 10958 10979
+ 1127 10825
+ 7367 5136
= 10981 10982
spec 7209 10458 7210
spec 10983 3556 10984
subst 10973 10974 10907 10980 10985
= 10676 5136
= 10675 1
* 1127 7236
* 1124 3533
= 10990 1
+ 1142 1137
+ 1129 6501
= 10993 1
+ 10458 1137
+ 7367 6501
= 10996 10825
refl 10995
law 10998
subst 10997 1137 3556 10960 10999
+ 1 6501
= 10993 11001
refl 10992
law 11003
subst 11002 1142 10458 10852 11004
subst 10994 10995 10969 11000 11005
* 1124 25
+ 1129 1131
= 11007 11008
spec 5710 5 5711
spec 11009 127 11010
subst 10991 10992 10969 11006 11011
= 10675 1131
refl 10682
law 11014
subst 11013 150 7236 7307 11015
subst 10988 10989 10969 11012 11016
refl 10683
law 11018
subst 10987 10682 10969 11017 11019
subst 10688 10970 10907 10986 11020
subst 10688 10907 10690 10968 11021
subst 10688 10690 10685 10905 11022
mp 10686 10687 11023
intro 11024
mp 10680 10681 11025
intro 11026
mp 10674 1393 11027
intro 11028
gen 11029
mp 10402 1393 11030
intro 11031
dne 11032
mp 10665 1393 11033
intro 11034
gen 11035
mp 10405 1393 11036
intro 11037
dne 11038
mp 6239 1393 11039
intro 11040
gen 11041
mp 717 1393 11042
intro 11043
dne 11044
mp 6231 1393 11045
intro 11046
gen 11047
mp 720 1393 11048
intro 11049
dne 11050
intro 11051
intro 11052
gen 11053
gen 11054
gen 11055
gen 11056
mp 743 10658 11057
intro 11058
+ 127 161
= 746 11060
imp 11061 89
all 11062
imp 11063 89
= 746 161
imp 11065 89
all 11066
imp 11067 89
= 713 3467
imp 11069 89
all 11070
imp 11071 89
= 713 142
imp 11073 89
all 11074
imp 11075 89
imp 11072 11076
imp 3000 11077
= 1291 5
imp 11079 89
all 11080
imp 11081 89
= 1291 18
imp 11083 89
all 11084
imp 11085 89
= 1291 17
imp 11087 89
all 11088
imp 11089 89
imp 11086 11090
imp 11082 11091
all 11092
spec 696 127 1393
spec 11093 17 11094
spec 11078 163 11095
= 163 163
spec 11066 5 1393
refl 163
law 11099
mp 11097 11098 11100
intro 11101
mp 11068 11096 11102
= 330 698
spec 11062 1 1393
= 744 1
= 1 11060
refl 698
law 11108
subst 11107 698 699 1393 11109
+ 0 744
= 1 11111
= 11111 1
+ 0 1551
spec 3 1551 1393
= 11111 2
refl 699
law 11117
subst 11116 330 1551 8393 11118
subst 11113 11114 1551 11115 11119
subst 11112 699 1551 11120 11118
subst 11106 1551 699 11121 8393
subst 11106 699 698 11110 11122
mp 11104 11105 11123
intro 11124
mp 11064 11103 11125
mp 771 1393 11126
intro 11127
gen 11128
mp 702 1393 11129
intro 11130
dne 11131
mp 334 1393 11132
intro 11133
gen 11134
mp 705 1393 11135
intro 11136
dne 11137
intro 11138
gen 11139
gen 11140
mp 709 11059 11141
intro 11142
+ 5 17
= 330 11144
imp 11145 89
all 11146
imp 11147 89
= 746 17
imp 11149 89
all 11150
imp 11151 89
= 746 18
imp 11153 89
all 11154
imp 11155 89
imp 11156 8101
imp 11152 11157
= 713 18
imp 11159 89
all 11160
imp 11161 89
imp 11162 3000
imp 8107 11163
all 11164
spec 691 17 1393
spec 11165 1 11166
spec 11158 5 11167
mp 338 11168 1393
subst 8101 8 13 2182 1393
mp 11148 11169 11170
intro 11171
intro 11172
gen 11173
gen 11174
gen 11175
mp 697 11143 11176
intro 11177
= 746 1276
imp 11179 89
all 11180
= 713 127
imp 11182 89
all 11183
imp 11184 89
+ 3392 1
= 11186 142
imp 11187 89
all 11188
imp 11189 89
spec 102 142 1393
subst 11082 0 17 3681 11191
intro 11192
+ 0 142
= 3464 11194
imp 11195 89
all 11196
imp 11197 89
= 3468 5953
imp 11199 89
all 11200
imp 11201 89
= 143 0
imp 11203 89
all 11204
imp 11205 89
imp 11202 11206
+ 710 5
+ 11208 1
= 11209 18
imp 11210 89
all 11211
imp 11212 89
= 3545 17
imp 11214 89
all 11215
imp 11216 89
imp 11213 11217
all 11218
spec 181 17 1393
spec 11219 0 11220
spec 11207 127 11221
= 11186 11194
imp 11223 89
all 11224
imp 11225 89
= 3464 3392
imp 11227 89
all 11228
imp 11229 89
+ 142 710
+ 11231 1
= 11232 3403
imp 11233 89
all 11234
imp 11235 89
+ 3403 1
= 11237 5
imp 11238 89
all 11239
imp 11240 89
= 11232 5
imp 11242 89
all 11243
imp 11244 89
imp 11241 11245
imp 11236 11246
+ 0 127
+ 710 991
+ 11249 1
= 11250 17
imp 11251 89
all 11252
imp 11253 89
= 11250 5
imp 11255 89
all 11256
imp 11257 89
imp 123 11258
imp 11254 11259
all 11260
spec 140 3429 1393
spec 11261 1276 11262
spec 11247 11248 11263
= 3429 1276
= 3435 1
imp 11266 11245
spec 125 3429 1393
spec 11267 1276 11268
= 1 3392
refl 1276
law 11271
subst 11270 1276 3429 3485 11272
mp 11265 11269 11273
mp 11230 11264 11274
= 143 11194
imp 11276 89
all 11277
imp 11278 89
= 11237 710
imp 11280 89
all 11281
imp 11282 89
= 3545 5
imp 11284 89
all 11285
imp 11286 89
imp 11287 11241
imp 11283 11288
+ 991 710
+ 11290 1
= 11291 17
imp 11292 89
all 11293
imp 11294 89
= 11291 5
imp 11296 89
all 11297
imp 11298 89
imp 123 11299
imp 11295 11300
all 11301
spec 140 1276 1393
spec 11302 127 11303
spec 11289 11248 11304
mp 11190 11305 1393
= 127 11248
imp 2011 11287
spec 125 127 1393
spec 11308 11248 11309
= 1 11194
spec 3 127 1393
refl 11248
law 11313
subst 11311 11248 127 11312 11314
mp 11307 11310 11315
mp 11279 11306 11316
mp 11226 11275 11317
mp 11198 11222 11318
mp 5815 5941 11319
mp 616 11193 11320
intro 11321
= 9150 142
imp 11323 89
all 11324
imp 11325 89
= 11186 711
imp 11327 89
all 11328
imp 11329 89
= 11237 1233
imp 11331 89
all 11332
imp 11333 89
+ 1233 1
= 11335 5
imp 11336 89
all 11337
imp 11338 89
imp 11339 11241
imp 11334 11340
spec 11302 746 11303
spec 11341 127 11342
= 1276 746
= 3392 1
imp 11345 11241
spec 125 1276 1393
spec 11346 746 11347
= 1 711
refl 746
law 11350
subst 11349 746 1276 1393 11351
mp 11344 11348 11352
mp 11330 11343 11353
= 8940 142
imp 11355 89
all 11356
imp 11357 89
= 9150 1162
imp 11359 89
all 11360
imp 11361 89
= 11335 1161
imp 11363 89
all 11364
imp 11365 89
+ 1161 1
= 11367 5
imp 11368 89
all 11369
imp 11370 89
imp 11371 11339
imp 11366 11372
+ 1137 1
= 11374 17
imp 11375 89
all 11376
imp 11377 89
= 11374 5
imp 11379 89
all 11380
imp 11381 89
imp 123 11382
imp 11378 11383
all 11384
spec 140 746 1393
spec 11385 744 11386
spec 11373 127 11387
= 5124 991
imp 11389 89
all 11390
imp 11391 89
= 11335 1164
imp 11393 89
all 11394
imp 11395 89
imp 123 11396
imp 11392 11397
= 5136 1127
imp 11399 89
all 11400
imp 11401 89
+ 2490 1
= 11403 1142
imp 11404 89
all 11405
imp 11406 89
imp 123 11407
imp 11402 11408
all 11409
= 7206 127
imp 11411 89
all 11412
imp 11413 89
+ 1129 1
= 11415 163
imp 11416 89
all 11417
imp 11418 89
imp 123 11419
imp 11414 11420
all 11421
all 11422
spec 172 142 1393
spec 11423 142 11424
spec 11410 1 11425
spec 11398 5 11426
spec 107 142 1393
mp 5779 11427 11428
imp 136 89
imp 11430 3731
spec 221 5 1393
spec 11431 1 11432
mp 215 11433 1393
mp 219 11429 11434
mp 11362 11388 11435
= 744 127
= 1162 1
imp 11438 11371
spec 125 744 1393
spec 11439 127 11440
mp 11437 11441 1393
mp 11358 11436 11442
mp 11326 11354 11443
mp 11190 11322 11444
mp 11185 1393 11445
intro 11446
= 1291 142
imp 11448 89
all 11449
imp 11450 89
spec 11449 1 1393
= 4979 3392
= 3483 3457
= 1164 142
imp 11454 11455
+ 1 2490
= 11457 13
= 2490 5
imp 11458 11459
all 11460
spec 46 713 1393
spec 11461 127 11462
spec 11456 142 11463
= 1290 1
+ 1162 713
+ 1161 1164
= 11467 1
* 710 25
* 991 150
= 11470 1
= 11470 1291
refl 11469
law 11473
subst 11472 25 5 1393 11474
subst 11471 711 3392 1393 11475
= 1 11470
* 991 128
+ 1161 1291
= 11478 11479
* 1127 8
+ 1142 2463
= 11481 11482
all 11483
spec 74 710 1393
spec 11484 17 11485
spec 11480 1 11486
subst 11477 11469 11466 11487 11474
subst 11468 11469 3392 11476 11488
= 1290 3483
= 1 1161
refl 1162
law 11492
subst 11491 1162 142 1393 11493
refl 4979
law 11495
subst 11490 142 1162 11494 11496
subst 11465 11466 3392 11489 11497
mp 11453 11464 11498
mp 11182 11452 11499
intro 11500
mp 11451 1393 11501
intro 11502
gen 11503
mp 122 1393 11504
intro 11505
dne 11506
mp 11185 1393 11507
intro 11508
mp 215 11447 11509
intro 11510
dne 11511
mp 11185 1393 11512
intro 11513
gen 11514
mp 11181 1393 11515
intro 11516
dne 11517
mp 11152 1393 11518
intro 11519
gen 11520
mp 333 1393 11521
intro 11522
dne 11523
intro 11524
intro 11525
gen 11526
gen 11527
gen 11528
mp 692 11178 11529
intro 11530
mp 258 1393 2062
mp 510 1393 1425
mp 661 7622 1393
mp 510 11534 1393
intro 11535
intro 11536
gen 11537
mp 673 11533 11538
intro 11539
mp 676 11532 11540
intro 11541
intro 11542
gen 11543
gen 11544
gen 11545
mp 683 11531 11546
intro 11547
imp 634 89
all 11549
imp 11550 89
imp 8936 89
all 11552
imp 11553 89
spec 11552 1 1393
imp 818 8936
imp 879 8963
all 11557
imp 9057 8990
all 11559
all 11560
spec 638 127 1393
spec 11561 17 11562
spec 11558 5 11563
spec 11556 1 11564
mp 606 11565 1393
mp 634 11555 11566
intro 11567
mp 11554 1393 11568
intro 11569
gen 11570
mp 608 1393 11571
intro 11572
dne 11573
mp 11551 1393 11574
intro 11575
gen 11576
mp 611 9961 11577
intro 11578
dne 11579
mp 655 1393 11580
intro 11581
= 5 5
imp 206 11583
+ 59 17
= 11585 17
imp 11586 89
all 11587
imp 11588 89
imp 11589 89
imp 201 11590
imp 11591 89
imp 302 11592
imp 11593 89
imp 11584 11594
imp 11595 89
spec 653 5 1393
intro 2066
mp 11584 1393 11598
mp 11593 11599 10024
intro 11600
mp 11596 11597 11601
intro 11602
mp 655 1393 11603
intro 11604
mp 207 11582 11605
intro 11606
dne 11607
gen 11608
gen 11609
mp 657 11548 11610
intro 11611
mp 618 1393 10058
mp 601 1393 10052
spec 625 5 1393
mp 605 1393 9072
intro 11616
dne 11617
mp 603 11615 11618
intro 11619
mp 627 11614 11620
intro 11621
intro 11622
mp 631 11613 11623
intro 11624
intro 11625
gen 11626
gen 11627
gen 11628
gen 11629
mp 639 11612 11630
intro 11631
spec 573 1 1393
mp 302 11633 1393
imp 8845 89
all 11635
imp 11636 89
imp 8858 89
all 11638
imp 11639 89
subst 515 5 208 1393 2066
= 7 183
imp 11642 89
all 11643
imp 11644 89
+ 9412 5
= 11646 142
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
imp 11645 11651
imp 11652 89
imp 11653 89
all 11654
spec 596 1 1393
spec 595 17 11656
+ 9424 1
= 11658 710
imp 11659 89
imp 8547 11660
imp 11661 89
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
= 7 841
imp 11669 89
all 11670
imp 11671 89
+ 846 1
= 11673 991
imp 11674 89
imp 11672 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
spec 11681 1 1393
= 184 394
imp 11685 89
all 11686
imp 11687 89
imp 11688 11648
imp 11689 89
spec 11663 5 1393
mp 11688 1393 1393
mp 11647 11692 1393
intro 11693
mp 11690 11691 11694
intro 11695
mp 11665 11684 11696
intro 11697
mp 11683 1393 11698
intro 11699
gen 11700
mp 11649 1393 11701
intro 11702
dne 11703
intro 11704
mp 11650 1393 1393
intro 11706
intro 11707
mp 11652 1393 11708
intro 11709
dne 11710
mp 11650 11705 11711
intro 11712
mp 11645 1393 1393
intro 11714
intro 11715
mp 11652 1393 11716
intro 11717
dne 11718
mp 11645 11713 11719
intro 11720
mp 11653 11721 1393
mp 11668 1393 11722
intro 11723
gen 11724
mp 11655 11657 11725
intro 11726
dne 11727
subst 11640 208 5 11641 11728
mp 11637 1393 11729
intro 11730
gen 11731
mp 211 11634 11732
intro 11733
dne 11734
intro 11735
gen 11736
gen 11737
mp 615 11632 11738
intro 11739
= 585 183
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
imp 583 11745
imp 11746 89
imp 11747 89
all 11748
imp 11749 89
imp 595 11750
all 11751
= 11646 0
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
imp 11645 11757
imp 11758 89
imp 11759 89
all 11760
imp 11761 89
ind 595
+ 58 0
= 11764 0
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
imp 578 11769
imp 11770 89
spec 11760 0 1393
spec 578 1 1393
mp 578 1393 11773
* 208 0
+ 11775 0
= 11776 0
spec 11766 0 1393
* 6 0
+ 11779 0
= 11780 1
mul0 208
law 11782
add0 11775
law 11784
subst 11781 11775 0 11783 11785
mp 11777 11778 11786
intro 11787
mp 11768 11774 11788
intro 11789
mp 11771 11772 11790
intro 11791
mp 11762 11763 11792
+ 849 5
= 11794 394
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
imp 8547 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
mp 589 1393 1393
intro 11805
intro 11806
mp 591 1393 11807
intro 11808
dne 11809
* 841 1
+ 11811 5
= 11812 434
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
imp 11672 11817
imp 11818 89
imp 11819 89
all 11820
imp 11821 89
= 6 394
imp 11823 89
s 183
+ 11825 1
= 11826 434
imp 11827 89
all 11828
imp 11829 89
+ 849 183
= 11831 394
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
imp 11830 11836
imp 11837 89
spec 11820 6 1393
= 184 434
imp 11840 89
all 11841
imp 11842 89
= 183 1
imp 11844 89
= 400 5
imp 11846 89
all 11847
imp 11848 89
imp 11845 11849
imp 6196 11850
spec 225 6 1393
spec 11851 394 11852
mp 11843 11853 1393
mp 11824 11854 1393
mp 11830 1393 11855
+ 584 6
= 11857 183
spec 11833 1 1393
+ 846 183
= 11860 1
s 585
+ 846 17
s 11863
= 11864 208
refl 11862
law 11866
subst 11865 585 17 1393 11867
addS 584 5
law 11869
subst 11861 11862 183 11868 11870
mp 11858 11859 11871
intro 11872
mp 11835 11856 11873
intro 11874
mp 11838 11839 11875
intro 11876
mp 11822 1393 11877
intro 11878
+ 849 0
= 11880 394
imp 11881 89
all 11882
imp 11883 89
imp 11884 89
imp 9335 11885
imp 11886 89
spec 11820 0 1393
spec 578 127 1393
mp 9335 1393 11889
* 394 208
+ 11891 0
= 11892 183
spec 11882 208 1393
+ 9838 0
= 11895 1
+ 584 394
= 9681 1
+ 64 1
+ 64 183
= 11899 11900
= 1 434
= 1 183
refl 6
law 11904
subst 11903 6 394 1393 11905
refl 394
law 11907
subst 11902 394 6 11906 11908
+ 58 6
refl 11910
law 11911
subst 11901 6 394 11909 11912
subst 11898 11857 183 11871 11913
mulS 394 1
law 11915
add0 11891
law 11917
subst 11896 11891 11897 11916 11918
subst 11896 11897 183 11914 11919
mp 11893 11894 11920
intro 11921
mp 11884 11890 11922
intro 11923
mp 11887 11888 11924
intro 11925
mp 11822 1393 11926
intro 11927
mp 11824 11879 11928
intro 11929
dne 11930
mp 11822 1393 11931
intro 11932
gen 11933
mp 588 11810 11934
intro 11935
dne 11936
intro 11937
mp 583 1393 1393
intro 11939
intro 11940
mp 591 1393 11941
intro 11942
dne 11943
mp 583 11938 11944
mp 11804 1393 11945
intro 11946
gen 11947
mp 594 1393 11948
intro 11949
dne 11950
intro 11951
gen 11952
mp 11752 11793 11953
gen 11954
mp 597 11740 11955
intro 11956
gen 10048
mp 579 11957 11958
intro 11959
spec 213 1 1393
mp 207 11961 10022
intro 11962
gen 11963
mp 574 11960 11964
intro 11965
mp 102 1393 8242
spec 92 1 1393
mp 92 1393 11968
intro 1393
intro 11970
gen 11971
mp 565 11969 11972
intro 11973
mp 568 11967 11974
intro 11975
gen 11976
mp 572 11966 11977
intro 11978
mp 560 3824 1393
mp 112 11980 3889
intro 11981
gen 11982
mp 562 11979 11983
intro 11984
spec 547 1 1393
mp 260 11986 1393
imp 784 7689
imp 267 11988
spec 11989 1 1393
mp 267 11990 1393
imp 338 291
imp 1108 11992
spec 342 1 1393
spec 341 5 11994
spec 11993 127 11995
mp 258 11996 1393
mp 1104 11997 1393
mp 661 11991 11998
spec 11993 17 11995
mp 258 12000 1393
mp 1108 12001 1393
mp 510 11999 12002
intro 12003
mp 542 1393 2059
intro 12005
dne 12006
mp 258 12004 12007
intro 12008
mp 267 1393 1393
intro 12010
intro 12011
mp 542 1393 12012
intro 12013
dne 12014
mp 267 12009 12015
intro 12016
mp 543 12017 1393
mp 89 1393 12018
intro 12019
gen 12020
mp 545 11987 12021
intro 12022
dne 12023
intro 12024
dne 12025
intro 12026
intro 12027
gen 12028
intro 12029
gen 12030
gen 12031
mp 557 11985 12032
intro 12033
imp 317 547
all 12035
all 12036
= 7 6
imp 12038 89
all 12039
imp 12040 89
imp 11645 547
spec 12036 208 1393
spec 12042 1 12043
spec 107 208 1393
mp 12041 12044 12045
gen 12046
intro 12047
all 12042
imp 12036 12049
all 12050
= 7 0
imp 12052 89
all 12053
imp 12054 89
imp 12055 547
all 12056
ind 12036
spec 196 1 1393
= 184 0
imp 12060 89
all 12061
imp 12062 89
imp 112 201
imp 12063 12064
spec 8558 0 8559
spec 12065 1 12066
mp 12055 12067 1393
mp 112 12068 3889
mp 195 12059 12069
intro 12070
dne 12071
intro 12072
gen 12073
mp 12057 12058 12074
spec 328 1 1393
imp 7700 254
imp 302 12077
spec 225 51 1393
spec 12078 1 12079
mp 302 12080 3986
refl 51
law 12082
subst 259 51 1 1393 12083
mp 259 1393 12084
intro 12085
mp 7700 12081 12086
mp 254 12076 12087
mp 268 12088 1393
imp 267 511
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 601 547
spec 12095 1 1393
mp 317 12096 1393
mp 254 7703 1393
mp 7699 12098 7711
intro 12099
mp 260 12097 12100
imp 267 7689
imp 12102 89
imp 12103 89
all 12104
imp 12105 89
spec 12104 1 1393
mp 510 12010 12002
intro 12108
mp 12091 12107 12109
intro 12110
intro 12111
mp 258 12112 12007
intro 12113
mp 267 12114 12015
intro 12115
mp 543 12116 1393
mp 12106 1393 12117
intro 12118
gen 12119
mp 545 12101 12120
intro 12121
dne 12122
intro 12123
mp 317 1393 1393
intro 12125
intro 12126
mp 319 1393 12127
intro 12128
dne 12129
mp 317 12124 12130
intro 12131
mp 319 1393 7706
intro 12133
dne 12134
mp 254 12132 12135
intro 12136
mp 320 1393 1393
intro 12138
intro 12139
mp 322 1393 12140
intro 12141
dne 12142
mp 320 12137 12143
intro 12144
mp 322 1393 2059
intro 12146
dne 12147
mp 258 12145 12148
intro 12149
mp 323 12150 1393
mp 12094 1393 12151
intro 12152
gen 12153
mp 325 12089 12154
intro 12155
dne 12156
mp 546 1393 12157
intro 12158
imp 92 89
imp 267 12160
imp 12161 89
spec 544 1 1393
mp 92 12010 11968
intro 12164
mp 12162 12163 12165
intro 12166
mp 546 1393 12167
intro 12168
mp 268 12159 12169
intro 12170
dne 12171
mp 546 1393 12172
intro 12173
* 249 1
= 12175 5
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
imp 541 12180
imp 12181 89
spec 544 249 1393
mp 541 1393 1393
spec 102 249 1393
subst 12179 0 1 4005 12185
mp 12179 12184 12186
intro 12187
mp 12182 12183 12188
intro 12189
mp 546 1393 12190
intro 12191
mp 207 12174 12192
intro 12193
dne 12194
intro 12195
intro 12196
imp 812 547
spec 12198 1 1393
imp 136 201
imp 8900 12200
spec 8558 5 8559
spec 12201 17 12202
mp 317 12203 1393
spec 6178 17 6179
mp 11688 12205 1393
mp 958 12204 12206
mp 601 12199 12207
intro 12208
gen 12209
mp 12036 12197 12210
intro 12211
gen 12212
intro 12213
gen 12214
mp 12051 12075 12215
mp 12037 12048 12216
mp 548 12034 12217
intro 12218
= 8 51
imp 12220 89
all 12221
imp 12222 89
imp 534 89
imp 12223 12224
imp 254 12225
all 12226
s 249
+ 12228 1
* 249 249
= 12229 12230
imp 12231 89
all 12232
imp 12233 89
= 12229 368
imp 12235 89
all 12236
imp 12237 89
imp 219 12224
imp 254 12239
all 12240
imp 12241 541
imp 12238 12242
imp 530 12243
spec 525 249 1393
spec 12244 51 12245
+ 249 0
= 12247 249
spec 528 0 1393
= 12247 1
+ 51 51
= 1 12251
= 12251 1
+ 51 0
s 12254
= 12255 208
add0 51
law 12257
refl 12255
law 12259
subst 12256 12254 51 12258 12260
addS 51 0
law 12262
subst 12253 12255 249 12261 12263
refl 12251
law 12265
subst 12252 12251 249 12264 12266
refl 249
law 12268
subst 535 249 12251 12267 12269
+ 12251 0
add0 12251
law 12272
= 12247 5337
refl 12247
law 12275
subst 12274 249 12251 12267 12276
subst 12250 12271 12251 12273 12277
subst 12250 12251 249 12270 12278
mp 12248 12249 12279
intro 12280
mp 530 12246 12281
+ 12228 51
= 12283 12230
spec 12232 51 1393
= 12283 1
+ 51 12251
+ 51 12287
= 1 12230
= 12230 1
* 12251 12251
= 12291 1
+ 12251 12251
+ 12251 1
+ 51 298
= 12294 12295
+ 5165 1
+ 51 8
= 12297 12298
all 12299
spec 23 51 1393
spec 12300 51 12301
spec 12296 12251 12302
* 51 12251
+ 12304 12304
= 12305 1
+ 12251 12304
= 12307 12294
= 12304 1
+ 350 350
= 12310 1
+ 51 350
= 12312 298
refl 12312
law 12314
subst 12313 350 51 2865 12315
+ 1 350
= 12310 12317
refl 12310
law 12319
subst 12318 350 51 2865 12320
subst 12311 12312 12251 12316 12321
* 51 298
+ 350 55
= 12323 12324
spec 5295 51 5296
spec 12325 51 12326
subst 12309 12310 12251 12322 12327
refl 12307
law 12329
subst 12308 12304 12251 12328 12330
+ 1 12304
= 12305 12332
refl 12305
law 12334
subst 12333 12304 12251 12328 12335
subst 12306 12307 12293 12331 12336
* 12251 1
+ 55 55
= 12338 12339
spec 5307 51 5308
spec 12340 12251 12341
subst 12292 12305 12293 12337 12342
subst 12292 12293 12288 12303 12343
* 12251 249
= 12345 12338
refl 12345
law 12347
subst 12346 249 12251 12267 12348
* 1 249
= 12230 12350
refl 12230
law 12352
subst 12351 249 12251 12267 12353
subst 12290 12345 12291 12349 12354
subst 12290 12291 12288 12344 12355
subst 12289 12230 12288 12356 12353
+ 12287 51
= 12358 1
+ 12251 51
+ 51 12360
= 12361 298
spec 12296 51 12302
refl 12361
law 12364
subst 12362 12360 12287 12363 12365
+ 12287 1
+ 51 12294
= 12367 12368
spec 12300 12251 12301
spec 12369 51 12370
subst 12359 12361 12288 12366 12371
= 12283 2724
= 12228 1
s 12251
= 1 12360
= 12360 1
s 12271
= 12378 208
refl 12378
law 12380
subst 12379 12271 12251 12273 12381
addS 12251 0
law 12383
subst 12377 12378 12375 12382 12384
refl 12360
law 12386
subst 12376 12360 12375 12385 12387
= 12228 208
refl 12228
law 12390
subst 12389 249 12251 12267 12391
subst 12374 12375 12360 12388 12392
subst 12374 12360 12287 12363 12393
refl 12283
law 12395
subst 12373 12228 12287 12394 12396
subst 12286 12358 12288 12372 12397
subst 12286 12288 12230 12357 12398
mp 12284 12285 12399
intro 12400
mp 12234 12282 12401
= 250 51
imp 12403 89
all 12404
imp 12405 89
spec 196 51 1393
imp 123 254
imp 428 12408
all 12409
spec 140 249 1393
spec 12410 1 12411
spec 12409 51 12412
mp 254 12413 1393
mp 12223 12414 1393
mp 12406 12407 12415
intro 12416
intro 12417
intro 12418
gen 12419
mp 12227 12402 12420
mp 541 12219 12421
intro 12422
= 374 142
imp 12424 89
all 12425
imp 12426 89
= 435 368
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
imp 12427 12432
imp 12433 89
imp 12434 123
all 12435
imp 12436 511
imp 254 12437
all 12438
imp 12439 89
imp 428 12440
imp 12441 89
imp 521 12442
imp 12442 521
imp 12444 89
imp 12443 12445
spec 505 5 1393
mp 12444 1393 1393
intro 12448
intro 12449
mp 12446 12447 12450
intro 12451
dne 12452
mp 428 1393 1393
imp 3731 7689
imp 254 12455
spec 12456 1 1393
mp 254 12457 1393
imp 6196 89
imp 12459 3731
spec 363 5 1393
spec 12460 1 12461
imp 12434 89
all 12463
spec 416 17 1393
= 435 142
imp 12466 89
all 12467
imp 12468 89
spec 196 127 1393
* 394 394
+ 12471 1
= 12472 142
imp 12473 89
all 12474
imp 12475 89
= 435 12471
imp 12477 89
all 12478
imp 12479 89
* 434 434
= 9419 12481
imp 12482 89
all 12483
imp 12484 89
+ 12481 1
= 12486 5
imp 12487 89
all 12488
imp 12489 89
imp 12490 9575
imp 12485 12491
= 9473 17
imp 12493 89
all 12494
imp 12495 89
= 9473 5
imp 12497 89
all 12498
imp 12499 89
imp 123 12500
imp 12496 12501
all 12502
* 183 183
spec 140 394 1393
spec 12503 12504 12505
spec 12492 127 12506
mp 12480 12507 1393
= 12472 365
imp 12509 89
all 12510
imp 12511 89
= 12486 470
imp 12513 89
all 12514
imp 12515 89
imp 3832 12490
imp 12516 12517
* 841 841
+ 12519 1
= 12520 17
imp 12521 89
all 12522
imp 12523 89
= 12520 5
imp 12525 89
all 12526
imp 12527 89
imp 123 12528
imp 12524 12529
all 12530
spec 140 12504 1393
spec 12531 1087 12532
spec 12518 127 12533
= 12486 69
imp 12535 89
all 12536
imp 12537 89
imp 6206 12538
imp 6202 12539
= 9419 127
imp 12541 89
all 12542
imp 12543 89
= 9722 163
imp 12545 89
all 12546
imp 12547 89
imp 123 12548
imp 12544 12549
all 12550
= 9473 127
imp 12552 89
all 12553
imp 12554 89
= 9793 163
imp 12556 89
all 12557
imp 12558 89
imp 123 12559
imp 12555 12560
all 12561
all 12562
spec 172 183 1393
spec 12563 1 12564
spec 12551 183 12565
spec 12540 1 12566
imp 136 6206
imp 439 12568
= 9419 17
imp 12570 89
all 12571
imp 12572 89
imp 123 9575
imp 12573 12574
all 12575
spec 140 183 1393
spec 12576 5 12577
spec 12569 1 12578
mp 8555 12579 1393
= 374 710
imp 12581 89
all 12582
imp 12583 89
= 9419 368
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
imp 12584 12589
imp 12590 89
imp 12591 136
spec 12592 1 1393
mp 12434 12593 1393
mp 123 12580 12594
mp 6196 12567 12595
mp 6196 12596 12595
mp 12512 12534 12597
mp 12427 1393 1393
intro 12599
intro 12600
mp 12433 1393 12601
intro 12602
dne 12603
mp 12427 12598 12604
mp 12476 12508 12605
mp 12469 12470 12606
mp 89 1393 12607
intro 12608
gen 12609
mp 12464 12465 12610
intro 12611
dne 12612
intro 12613
mp 361 12462 12614
mp 219 12458 12615
mp 510 12616 1393
intro 12617
intro 12618
intro 12619
gen 12620
mp 12439 12454 12621
intro 12622
mp 12442 12453 12623
intro 12624
intro 12625
intro 12626
gen 12627
gen 12628
mp 526 12423 12629
intro 12630
mp 254 1393 7709
imp 487 89
all 12633
spec 416 5 1393
= 250 127
imp 12636 89
all 12637
imp 12638 89
imp 260 617
imp 661 12640
all 12641
imp 12642 89
imp 12639 12643
imp 12644 89
imp 6196 268
imp 12639 12646
imp 338 12647
spec 432 5 1393
spec 12648 17 12649
mp 1108 12650 1393
mp 428 12651 1393
imp 201 6196
imp 9396 12653
spec 6209 208 6210
spec 12654 17 12655
imp 136 6177
spec 190 5 1393
spec 12657 1 12658
imp 12434 136
spec 12660 1 1393
mp 487 12661 1393
mp 123 12659 12662
mp 188 12656 12663
imp 12434 812
spec 468 17 1393
mp 12639 1393 1393
intro 12667
intro 12668
mp 12644 1393 12669
intro 12670
dne 12671
mp 12639 12666 12672
spec 12665 1 12673
mp 487 12674 1393
mp 601 12664 12675
mp 8900 12652 12676
mp 12645 12677 1393
mp 89 1393 12678
intro 12679
gen 12680
mp 12634 12635 12681
intro 12682
dne 12683
intro 12684
intro 12685
intro 12686
gen 12687
mp 497 12632 12688
intro 12689
intro 12690
mp 501 1393 12691
mp 254 12076 1393
mp 268 12693 1393
imp 12591 123
all 12695
imp 12696 7689
imp 254 12697
spec 12698 1 1393
spec 296 1 1393
spec 295 17 12700
= 64 17
spec 508 5 1393
= 1526 1
= 1 69
refl 59
law 12706
subst 12705 59 64 2743 12707
subst 12704 59 17 1393 12708
mp 12702 12703 12709
intro 12710
mp 510 12701 12711
= 298 249
imp 12713 89
all 12714
imp 12715 89
imp 254 302
imp 12716 12717
spec 9340 249 9341
spec 12718 17 12719
spec 117 51 1393
mp 12716 12720 12721
mp 12639 12722 1393
mp 622 10038 12723
mp 3639 12724 3681
intro 12725
mp 977 12712 12726
mp 206 12727 3983
intro 12728
mp 3646 3982 12729
mp 302 12080 12730
imp 6196 882
spec 204 5 1393
spec 12732 17 12733
mp 8900 12734 1393
subst 5867 51 1 7711 5982
subst 12705 59 5 12736 12707
subst 881 59 17 1393 12737
mp 919 12735 12738
intro 12739
mp 259 12740 12084
intro 12741
mp 7700 12731 12742
mp 254 12699 12743
= 471 142
imp 12745 89
all 12746
imp 12747 89
= 3120 710
imp 12749 89
all 12750
imp 12751 89
imp 12752 12592
= 471 991
imp 12754 89
all 12755
imp 12756 89
= 374 991
imp 12758 89
all 12759
imp 12760 89
= 9473 368
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
imp 12761 12766
imp 12767 89
imp 12768 123
imp 12757 12769
all 12770
spec 491 127 1393
spec 12771 5 12772
spec 12753 1 12773
all 816
imp 12775 89
= 471 813
imp 12777 89
all 12778
imp 12779 89
= 3120 865
imp 12781 89
all 12782
imp 12783 89
= 9036 5
imp 12785 89
all 12786
imp 12787 89
imp 12788 3751
imp 12784 12789
spec 3801 69 3802
spec 12790 127 12791
= 3120 744
imp 12793 89
all 12794
imp 12795 89
imp 136 12796
imp 1160 12797
= 143 710
imp 12799 89
all 12800
imp 12801 89
= 162 711
imp 12803 89
all 12804
imp 12805 89
imp 123 12806
imp 12802 12807
all 12808
= 8940 163
imp 12810 89
all 12811
imp 12812 89
imp 123 12813
imp 9383 12814
all 12815
all 12816
spec 172 5 1393
spec 12817 17 12818
spec 12809 5 12819
spec 12798 5 12820
imp 132 89
imp 3761 89
imp 12823 8534
spec 221 17 1393
spec 12824 5 12825
mp 12822 12826 1393
mp 958 12821 12827
mp 3957 12828 8463
mp 12780 12792 12829
= 69 127
imp 9089 12788
spec 125 69 1393
spec 12832 127 12833
mp 12831 12834 1393
mp 12776 12830 12835
mp 12748 12774 12836
mp 12434 12837 1393
intro 12838
gen 12839
mp 12436 12744 12840
mp 510 12841 12711
mp 89 1393 12842
intro 12843
all 12660
spec 12698 5 1393
mp 428 12846 1393
= 3120 142
imp 12848 89
all 12849
imp 12850 89
= 3790 710
imp 12852 89
all 12853
imp 12854 89
imp 12591 3761
imp 12855 12856
spec 12771 17 12772
spec 12857 1 12858
= 3120 813
imp 12860 89
all 12861
imp 12862 89
= 3790 865
imp 12864 89
all 12865
imp 12866 89
imp 12788 3798
imp 12867 12868
+ 1488 1
= 12870 17
imp 12871 89
all 12872
imp 12873 89
= 12870 5
imp 12875 89
all 12876
imp 12877 89
imp 123 12878
imp 12874 12879
all 12880
spec 140 470 1393
spec 12881 69 12882
spec 12869 127 12883
= 3790 744
imp 12885 89
all 12886
imp 12887 89
imp 3761 12888
imp 5774 12889
= 8940 711
imp 12891 89
all 12892
imp 12893 89
imp 123 12894
imp 5779 12895
all 12896
= 5124 127
imp 12898 89
all 12899
imp 12900 89
= 11335 163
imp 12902 89
all 12903
imp 12904 89
imp 123 12905
imp 12901 12906
all 12907
all 12908
spec 172 17 1393
spec 12909 17 12910
spec 12897 17 12911
spec 12890 5 12912
mp 3967 12913 5793
mp 132 12914 1393
mp 12863 12884 12915
mp 12776 12916 12835
mp 12851 12859 12917
mp 12434 12918 1393
intro 12919
gen 12920
mp 12845 12847 12921
mp 1108 12922 1393
mp 89 1393 12923
intro 12924
mp 215 12844 12925
intro 12926
dne 12927
mp 89 1393 12928
intro 12929
gen 12930
mp 257 1393 12931
intro 12932
dne 12933
intro 12934
mp 317 12935 12130
intro 12936
mp 254 12937 12135
intro 12938
mp 320 12939 12143
intro 12940
mp 258 12941 12148
intro 12942
mp 323 12943 1393
mp 89 1393 12944
intro 12945
gen 12946
mp 325 12694 12947
intro 12948
dne 12949
intro 12950
dne 12951
intro 12952
mp 497 1393 1393
intro 12954
intro 12955
mp 499 1393 12956
intro 12957
dne 12958
mp 497 12953 12959
intro 12960
mp 499 1393 7706
intro 12962
dne 12963
mp 254 12961 12964
intro 12965
mp 500 12966 1393
intro 12967
mp 502 12692 12968
intro 12969
gen 12970
mp 506 12631 12971
intro 12972
spec 363 1 1393
spec 362 5 12974
= 480 127
imp 12976 89
all 12977
imp 12978 89
spec 196 17 1393
+ 368 1
= 12981 127
imp 12982 89
all 12983
imp 12984 89
= 435 12504
imp 12986 89
all 12987
imp 12988 89
+ 12504 1
= 12990 5
imp 12991 89
all 12992
imp 12993 89
imp 12994 6206
imp 12989 12995
* 208 208
spec 12576 12997 12577
spec 12996 17 12998
mp 484 1393 1393
intro 13000
intro 13001
mp 486 1393 13002
intro 13003
dne 13004
mp 484 12999 13005
= 12981 470
imp 13007 89
all 13008
imp 13009 89
= 12990 1456
imp 13011 89
all 13012
imp 13013 89
imp 3751 12994
imp 13014 13015
= 12472 17
imp 13017 89
all 13018
imp 13019 89
= 12472 5
imp 13021 89
all 13022
imp 13023 89
imp 123 13024
imp 13020 13025
all 13026
spec 140 12997 1393
spec 13027 365 13028
spec 13016 17 13029
= 12990 163
imp 13031 89
all 13032
imp 13033 89
imp 201 13034
imp 8900 13035
= 480 142
imp 13037 89
all 13038
imp 13039 89
* 394 17
+ 13041 1
= 13042 744
imp 13043 89
all 13044
imp 13045 89
imp 123 13046
imp 13040 13047
all 13048
* 434 17
+ 13050 1
= 13051 163
imp 13052 89
all 13053
imp 13054 89
imp 123 13055
imp 439 13056
all 13057
all 13058
spec 172 208 1393
spec 13059 5 13060
spec 13049 208 13061
spec 13036 5 13062
mp 317 13063 1393
mp 317 13064 1393
mp 13010 13030 13065
mp 475 13066 1393
mp 12985 13006 13067
mp 12979 12980 13068
intro 13069
mp 318 12975 13070
intro 13071
intro 13072
gen 13073
gen 13074
gen 13075
mp 492 12973 13076
intro 13077
imp 487 601
imp 12639 13079
spec 465 5 1393
spec 13080 1 13081
mp 428 13082 1393
mp 393 13083 1393
intro 13084
gen 13085
intro 13086
gen 13087
mp 469 13078 13088
intro 13089
imp 11430 601
spec 359 5 1393
spec 13091 1 13092
= 184 17
imp 13094 89
all 13095
imp 13096 89
spec 196 5 1393
= 471 17
imp 13099 89
all 13100
imp 13101 89
= 184 470
imp 13103 89
all 13104
imp 13105 89
= 480 1456
imp 13107 89
all 13108
imp 13109 89
imp 3751 6196
imp 13110 13111
spec 6209 365 6210
spec 13112 5 13113
spec 461 5 1393
mp 428 13115 1393
mp 13106 13114 13116
= 471 365
imp 13118 89
all 13119
imp 13120 89
= 3120 470
imp 13122 89
all 13123
imp 13124 89
imp 3832 3751
imp 13125 13126
spec 3801 1087 3802
spec 13127 5 13128
= 3120 69
imp 13130 89
all 13131
imp 13132 89
imp 136 13133
imp 132 13134
spec 12817 1 12818
spec 170 5 13136
spec 13135 1 13137
mp 123 13138 1393
mp 123 13139 1393
mp 13121 13129 13140
mp 386 1393 1393
intro 13142
intro 13143
mp 392 1393 13144
intro 13145
dne 13146
mp 386 13141 13147
mp 13102 13117 13148
mp 13097 13098 13149
intro 13150
mp 215 13093 13151
intro 13152
intro 13153
gen 13154
gen 13155
mp 466 13090 13156
intro 13157
s 1355
+ 13159 1
= 13160 365
imp 13161 89
all 13162
imp 13163 89
= 7 13159
imp 13165 89
all 13166
imp 13167 89
s 2171
= 184 13169
imp 13170 89
all 13171
imp 13172 89
+ 13169 1
= 13174 5
imp 13175 89
all 13176
imp 13177 89
imp 13178 201
imp 13173 13179
s 55
spec 8558 13181 8559
spec 13180 1087 13182
= 208 13181
imp 5331 201
spec 125 208 1393
spec 13185 13181 13186
= 1 13159
= 13159 1
= 13159 208
refl 13181
law 13191
subst 13190 55 1 2184 13192
subst 13189 208 2724 5352 13193
subst 13189 2724 298 5333 13194
subst 13188 13181 298 13195 13192
subst 5331 298 13181 13196 5353
mp 13184 13187 13197
mp 13168 13183 13198
= 13174 470
imp 13200 89
all 13201
imp 13202 89
imp 3832 13178
imp 13203 13204
* 51 127
s 13206
+ 13207 1
= 13208 17
imp 13209 89
all 13210
imp 13211 89
= 13208 5
imp 13213 89
all 13214
imp 13215 89
imp 123 13216
imp 13212 13217
all 13218
spec 140 13181 1393
spec 13219 1087 13220
spec 13205 1087 13221
= 13174 69
imp 13223 89
all 13224
imp 13225 89
imp 123 13226
imp 443 13227
imp 428 13228
= 13174 163
imp 13230 89
all 13231
imp 13232 89
imp 123 13233
imp 443 13234
imp 12639 13235
all 13236
all 13237
spec 455 51 1393
spec 13238 1 13239
spec 13237 1 13240
spec 13229 1 13241
mp 254 13242 1393
spec 12718 1 12719
mp 12716 13244 12721
mp 254 13245 1393
mp 302 13243 13246
mp 107 13247 3979
mp 13164 13222 13248
mp 378 13249 3996
mp 13164 13199 13250
intro 13251
gen 13252
mp 462 13158 13253
intro 13254
= 445 13050
imp 13256 89
all 13257
imp 13258 89
s 1139
+ 13260 1
* 841 127
= 13261 13262
imp 13263 89
all 13264
imp 13265 89
+ 13262 1
= 13267 5
imp 13268 89
all 13269
imp 13270 89
= 13261 5
imp 13272 89
all 13273
imp 13274 89
imp 13271 13275
imp 13266 13276
s 2820
+ 13278 1
= 13279 17
imp 13280 89
all 13281
imp 13282 89
= 13279 5
imp 13284 89
all 13285
imp 13286 89
imp 123 13287
imp 13283 13288
all 13289
s 163
spec 140 13291 1393
spec 13290 9424 13292
spec 13277 70 13293
+ 161 51
+ 13295 1
= 13296 13050
imp 13297 89
all 13298
imp 13299 89
= 445 13295
imp 13301 89
all 13302
imp 13303 89
+ 1139 51
= 13261 13305
imp 13306 89
all 13307
imp 13308 89
+ 13305 1
= 13310 5
imp 13311 89
all 13312
imp 13313 89
imp 13314 13275
imp 13309 13315
+ 163 51
spec 13290 13317 13292
spec 13316 9424 13318
= 13291 13317
= 444 1
imp 13321 13275
spec 125 13291 1393
spec 13322 13317 13323
+ 51 1634
= 1 13295
= 13295 1
+ 1634 51
+ 1010 1
+ 1 1010
= 13329 13330
spec 15 1634 1393
spec 13331 51 13332
= 13295 2724
refl 13317
law 13335
subst 13334 163 1634 8305 13336
subst 13327 13328 13325 13333 13337
subst 13326 13317 13325 13338 13336
s 1634
+ 1010 51
= 1 13341
= 13341 1
+ 1634 0
s 13344
+ 1010 0
s 13346
= 13347 208
add0 1634
law 13349
refl 13345
law 13351
subst 13348 13344 1634 13350 13352
addS 1634 0
law 13354
subst 13343 13345 13340 13353 13355
refl 13328
law 13357
subst 13342 13328 13340 13356 13358
= 444 208
refl 13291
law 13361
subst 13360 163 1634 8305 13362
subst 13321 13340 13328 13359 13363
subst 13321 13328 13325 13333 13364
subst 13321 13325 13317 13339 13365
mp 13320 13324 13366
mp 13304 13319 13367
+ 161 17
+ 13369 1
= 13370 13050
imp 13371 89
all 13372
imp 13373 89
= 13296 13369
imp 13375 89
all 13376
imp 13377 89
+ 1139 127
= 13310 13379
imp 13380 89
all 13381
imp 13382 89
+ 13379 1
= 13384 5
imp 13385 89
all 13386
imp 13387 89
imp 13388 13314
imp 13383 13389
+ 2820 51
+ 13391 1
= 13392 17
imp 13393 89
all 13394
imp 13395 89
= 13392 5
imp 13397 89
all 13398
imp 13399 89
imp 123 13400
imp 13396 13401
all 13402
+ 163 5
spec 140 13317 1393
spec 13403 13404 13405
spec 13390 9424 13406
= 162 161
imp 13408 89
all 13409
imp 13410 89
+ 1139 1
= 13412 1139
imp 13413 89
all 13414
imp 13415 89
+ 1139 5
= 13310 13417
imp 13418 89
all 13419
imp 13420 89
imp 302 13421
imp 13416 13422
+ 2820 1
= 13424 2820
imp 13425 89
all 13426
imp 13427 89
+ 2820 17
+ 13429 1
+ 2820 5
= 13430 13431
imp 13432 89
all 13433
imp 13434 89
imp 123 13435
imp 13428 13436
all 13437
+ 2920 1
= 13439 127
imp 13440 89
all 13441
imp 13442 89
+ 2920 17
+ 13444 1
= 13445 150
imp 13446 89
all 13447
imp 13448 89
imp 123 13449
imp 13443 13450
all 13451
all 13452
spec 159 163 1393
spec 13453 163 13454
spec 13438 51 13455
spec 13423 5 13456
spec 107 163 1393
mp 13411 13457 13458
mp 443 13459 1393
mp 13378 13407 13460
= 13404 9424
= 13369 1
imp 13463 13388
spec 125 13404 1393
spec 13464 9424 13465
+ 5 1634
= 1 13050
= 13050 1
+ 51 127
* 13470 5
+ 51 142
* 13472 17
= 13473 1
+ 1355 163
+ 2171 161
= 13476 1
+ 5 163
+ 17 161
= 13479 25
refl 13478
law 13481
subst 13480 163 1634 8305 13482
+ 1 161
= 13476 13484
refl 13475
law 13486
subst 13485 1355 5 2175 13487
subst 13477 13478 13467 13483 13488
* 13472 1
+ 55 746
= 13490 13491
spec 5307 127 5308
spec 13492 5 13493
subst 13474 13475 13467 13489 13494
= 13050 1606
= 434 1
+ 127 51
spec 3458 51 3459
+ 142 51
= 1 13500
= 13500 1
s 8887
+ 142 0
s 13504
= 13505 208
refl 13503
law 13507
subst 13506 8887 127 8889 13508
addS 127 0
law 13510
subst 13502 13503 394 13509 13511
refl 13498
law 13513
subst 13501 13498 394 13512 13514
subst 13497 13498 13470 13499 13515
refl 9424
law 13517
subst 13496 394 13470 13516 13518
subst 13469 13471 13467 13495 13519
subst 13468 9424 13467 13520 13518
+ 1634 5
spec 13331 5 13332
= 13369 42
refl 13404
law 13525
subst 13524 163 1634 8305 13526
subst 13463 13522 13467 13523 13527
subst 13463 13467 9424 13521 13528
mp 13462 13466 13529
mp 13374 13461 13530
mp 13300 13368 13531
mp 13259 13294 13532
= 9419 142
imp 13534 89
all 13535
imp 13536 89
= 13267 744
imp 13538 89
all 13539
imp 13540 89
imp 136 13541
imp 13537 13542
= 9473 710
imp 13544 89
all 13545
imp 13546 89
= 9793 711
imp 13548 89
all 13549
imp 13550 89
imp 123 13551
imp 13547 13552
all 13553
= 9487 127
imp 13555 89
all 13556
imp 13557 89
= 9874 163
imp 13559 89
all 13560
imp 13561 89
imp 123 13562
imp 13558 13563
all 13564
all 13565
spec 172 394 1393
spec 13566 17 13567
spec 13554 5 13568
spec 13543 1 13569
mp 439 13570 1393
mp 123 13571 1393
mp 13055 13533 13572
intro 13573
intro 13574
intro 13575
gen 13576
gen 13577
gen 13578
gen 13579
mp 456 13255 13580
intro 13581
= 17 51
imp 13583 89
imp 882 268
imp 13584 13585
imp 338 13586
spec 423 5 1393
spec 13587 1 13588
mp 291 13589 1393
= 51 5
spec 7701 5 7702
mp 428 13592 1393
subst 515 5 51 1393 2066
mp 13591 13593 13594
intro 13595
mp 419 13590 13596
spec 12732 1 12733
mp 201 13598 1393
mp 202 13597 13599
intro 13600
intro 13601
intro 13602
gen 13603
gen 13604
mp 433 13582 13605
intro 13606
mp 264 1393 1393
intro 13608
intro 13609
mp 266 1393 13610
intro 13611
dne 13612
spec 263 5 13613
mp 291 13614 1393
mp 419 13615 1393
mp 119 1393 13616
intro 13617
intro 13618
intro 13619
intro 13620
gen 13621
gen 13622
mp 424 13607 13623
intro 13624
= 374 183
imp 13626 89
all 13627
imp 13628 89
= 11826 368
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
imp 13629 13634
imp 13635 89
imp 13636 89
all 13637
imp 13638 89
imp 416 13639
all 13640
= 298 368
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
imp 3828 13646
imp 13647 89
imp 13648 89
all 13649
imp 13650 89
ind 416
spec 13649 0 1393
mp 357 13653 1393
intro 13654
mp 13651 13652 13655
= 374 434
imp 13657 89
all 13658
imp 13659 89
s 434
+ 13661 1
= 13662 368
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
imp 13660 13667
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
imp 487 13672
spec 412 5 1393
spec 13673 1 13674
mp 393 13675 1393
mp 410 1393 13676
intro 13677
gen 13678
mp 415 1393 13679
intro 13680
dne 13681
intro 13682
gen 13683
mp 13641 13656 13684
mp 417 13625 13685
intro 13686
= 12981 183
imp 13688 89
all 13689
imp 13690 89
s 6
* 13692 13692
= 11826 13693
imp 13694 89
all 13695
imp 13696 89
imp 13697 89
imp 13691 13698
imp 13699 89
spec 408 208 1393
* 11825 11825
= 7 13702
imp 13703 89
all 13704
imp 13705 89
imp 13706 89
imp 12994 13707
imp 13708 89
= 8 12504
imp 13710 89
all 13711
imp 13712 89
= 368 1
imp 13713 13714
imp 12994 13715
spec 229 12997 1393
spec 13716 6 13717
imp 11849 89
= 8 394
imp 13720 89
all 13721
imp 13722 89
imp 13719 13723
spec 363 6 1393
spec 13724 12997 13725
mp 13634 13726 1393
mp 13691 13718 13727
mp 390 1393 1393
intro 13729
intro 13730
mp 392 1393 13731
intro 13732
dne 13733
mp 390 13728 13734
spec 381 208 1393
subst 13709 12997 6 13735 13736
mp 13700 13701 13737
intro 13738
mp 410 1393 13739
intro 13740
spec 408 1 1393
= 25 183
imp 13743 89
all 13744
imp 13745 89
imp 136 3832
imp 475 13747
spec 3866 5 3867
spec 13748 6 13749
mp 386 13750 13147
spec 117 5 1393
mp 13746 13751 13752
mp 13629 1393 13753
mp 13633 13754 1393
intro 13755
mp 13636 13742 13756
intro 13757
mp 410 1393 13758
intro 13759
mp 13634 13741 13760
intro 13761
dne 13762
intro 13763
gen 13764
gen 13765
mp 413 13687 13766
intro 13767
spec 107 1087 1393
mp 378 1393 13769
spec 372 1 1393
mp 372 13770 13771
intro 13772
gen 13773
mp 382 13768 13774
intro 13775
s 1087
+ 1 1
+ 13777 13778
= 13779 12997
spec 370 13778 1393
+ 5 5
+ 366 13782
= 13783 1
+ 1 1087
+ 1 13785
+ 51 13786
= 1 368
* 298 298
* 5165 5165
= 13790 1
+ 298 13785
spec 12300 1 12301
spec 12299 13785 13793
* 1 298
+ 12323 13795
* 51 5165
* 5 5165
+ 13797 13798
= 13799 1
+ 298 13795
+ 5165 13798
= 13802 12297
= 13798 1
+ 52 1087
+ 3898 365
+ 1 365
= 13806 13807
refl 13805
law 13809
subst 13808 52 1 3926 13810
* 5 298
+ 3898 59
= 13812 13813
spec 73 51 5262
spec 13814 1 13815
subst 13804 13805 13785 13811 13816
refl 13801
law 13818
subst 13803 13795 13785 13817 13819
+ 1 13798
= 13799 13821
= 13797 1
+ 350 1355
= 13824 1
+ 51 55
+ 51 1355
= 13827 298
refl 13826
law 13829
subst 13828 55 1 2184 13830
= 13824 2167
refl 12324
law 13833
subst 13832 350 51 2865 13834
subst 13825 13826 298 13831 13835
spec 12325 1 12326
subst 13823 12324 298 13836 13837
refl 13796
law 13839
subst 13822 12323 298 13838 13840
subst 13800 13801 13792 13820 13841
spec 5306 298 5309
subst 13791 13796 13792 13842 13843
subst 13791 13792 13787 13794 13844
* 298 208
* 5165 6
= 13847 5304
refl 13846
law 13849
subst 13848 208 298 5353 13850
* 1 6
= 368 13852
refl 12997
law 13854
subst 13853 208 298 5353 13855
subst 13714 13846 13789 13851 13856
subst 13714 13789 13787 13845 13857
subst 13788 12997 13787 13858 13855
+ 51 1087
+ 13860 13778
+ 51 365
+ 13862 13782
= 13863 1
+ 1087 13778
+ 51 13865
+ 365 13782
+ 51 13867
= 13868 298
= 13867 1
+ 1087 1
+ 1 13871
+ 365 5
+ 5 13873
= 13874 8
= 374 13807
spec 15 1087 1393
spec 13876 1 13877
refl 13872
law 13879
subst 13875 13871 13785 13878 13880
+ 365 8
+ 5 374
= 13882 13883
+ 470 8
+ 5 471
= 13885 13886
all 13887
spec 34 1087 1393
spec 13888 1 13889
spec 13884 1 13890
subst 13870 13872 13786 13881 13891
refl 13866
law 13893
subst 13869 13865 13786 13892 13894
+ 13862 1
+ 51 374
= 13896 13897
spec 12300 1087 12301
spec 13898 13778 13899
subst 13864 13866 13787 13895 13900
+ 1 13782
= 13783 13902
= 366 1
+ 1087 51
spec 13876 51 13877
+ 365 51
= 1 13907
= 13907 1
+ 1087 0
s 13910
+ 365 0
s 13912
= 13913 208
add0 1087
law 13915
refl 13911
law 13917
subst 13914 13910 1087 13916 13918
addS 1087 0
law 13920
subst 13909 13911 13777 13919 13921
refl 13905
law 13923
subst 13908 13905 13777 13922 13924
subst 13904 13905 13860 13906 13925
refl 13779
law 13927
subst 13903 13777 13860 13926 13928
subst 13784 13861 13787 13901 13929
subst 13784 13787 12997 13859 13930
mp 13780 13781 13931
intro 13932
gen 13933
mp 373 13776 13934
intro 13935
mp 201 1393 9933
intro 13937
dne 13938
intro 13939
gen 13940
gen 13941
mp 364 13936 13942
intro 13943
spec 225 1 1393
spec 224 5 13945
mp 219 13946 11434
imp 881 136
spec 125 5 1393
spec 13948 1 13949
subst 261 1 5 1393 4004
mp 119 13950 13951
mp 123 1393 13952
intro 13953
mp 269 13947 13954
intro 13955
gen 13956
gen 13957
mp 360 13944 13958
intro 13959
+ 344 0
= 13961 0
spec 347 0 1393
= 13961 1
= 13961 5337
refl 13961
law 13966
subst 13965 344 0 2021 13967
subst 13964 2015 0 2017 13968
mp 13962 13963 13969
intro 13970
mp 349 1393 13971
= 12254 350
spec 352 0 1393
= 12254 1
= 1 350
refl 350
law 13977
subst 13976 350 51 2865 13978
subst 13975 51 350 13979 12258
mp 13973 13974 13980
intro 13981
mp 354 13972 13982
intro 13983
mp 357 13960 13984
intro 13985
= 1563 17
spec 11183 59 1393
= 4550 1
= 2279 1
= 2279 64
refl 1562
law 13992
subst 13991 744 127 1393 13993
subst 13990 330 17 1393 13994
= 1 2279
= 2222 4552
all 4603
spec 86 142 1393
spec 13998 5 13999
spec 13997 1 14000
subst 13996 1562 1563 14001 13993
subst 13989 1562 17 13995 14002
mp 13987 13988 14003
intro 14004
mp 11185 1393 14005
intro 14006
gen 14007
mp 333 1393 14008
intro 14009
dne 14010
mp 11152 1393 14011
intro 14012
gen 14013
mp 333 1393 14014
intro 14015
dne 14016
intro 14017
intro 14018
gen 14019
gen 14020
gen 14021
mp 343 13986 14022
intro 14023
spec 280 1 1393
mp 254 14025 1393
mp 268 14026 1393
imp 601 89
imp 254 14028
imp 14029 89
imp 14030 89
imp 510 14031
imp 14032 89
imp 14033 89
all 14034
imp 14035 89
spec 14034 1 1393
spec 295 5 12700
mp 258 14038 1393
= 0 5
spec 3704 5 3705
spec 12718 5 12719
mp 12716 14042 12721
mp 428 14043 1393
mp 443 14041 14044
mp 14040 14045 7658
intro 14046
mp 293 14039 14047
mp 206 14048 3983
intro 14049
mp 3646 3982 14050
mp 302 12080 14051
mp 7700 14052 12086
mp 254 1393 14053
mp 293 7653 14047
mp 219 13946 14055
mp 269 14056 1393
mp 317 14054 14057
intro 14058
mp 320 2057 14059
intro 14060
mp 323 14037 14061
intro 14062
intro 14063
mp 269 1393 1393
intro 14065
intro 14066
mp 271 1393 14067
intro 14068
dne 14069
mp 269 14064 14070
intro 14071
mp 260 1393 1393
intro 14073
intro 14074
mp 271 1393 14075
intro 14076
dne 14077
mp 260 14072 14078
intro 14079
mp 272 1393 1393
intro 14081
intro 14082
mp 274 1393 14083
intro 14084
dne 14085
mp 272 14080 14086
intro 14087
mp 274 1393 2059
intro 14089
dne 14090
mp 258 14088 14091
intro 14092
mp 275 14093 1393
mp 14036 1393 14094
intro 14095
gen 14096
mp 277 14027 14097
intro 14098
dne 14099
intro 14100
intro 14101
gen 14102
mp 329 14024 14103
intro 14104
= 8838 17
imp 14106 89
all 14107
imp 14108 89
= 128 163
imp 14110 89
all 14111
imp 14112 89
= 143 161
imp 14114 89
all 14115
imp 14116 89
= 162 5
imp 14118 89
all 14119
imp 14120 89
imp 14121 3761
imp 14117 14122
imp 123 11287
imp 11217 14124
all 14125
spec 140 17 1393
spec 14126 70 14127
spec 14123 5 14128
= 143 744
imp 14130 89
all 14131
imp 14132 89
imp 302 14133
spec 308 17 1393
spec 14134 1 14135
mp 302 14136 3986
mp 14113 14129 14137
imp 10355 14121
spec 125 70 1393
spec 14139 5 14140
mp 288 14141 1393
mp 14109 14138 14142
intro 14143
= 163 330
subst 14145 1 0 1393 1812
subst 10355 5857 0 5968 14146
subst 881 70 0 14147 10368
mp 292 1393 14148
intro 14149
mp 207 14144 14150
mp 132 1393 14151
intro 14152
gen 14153
mp 290 1393 14154
intro 14155
dne 14156
intro 14157
intro 14158
gen 14159
gen 14160
mp 313 14105 14161
intro 14162
= 128 3938
imp 14164 89
all 14165
imp 14166 89
imp 3947 136
imp 14167 14168
spec 3764 3898 3765
spec 14169 59 14170
= 5 3898
spec 13948 3898 13949
= 1 3908
refl 3898
law 14175
subst 14174 3898 5 5982 14176
mp 14172 14173 14177
mp 3912 14171 14178
= 3939 163
imp 14180 89
all 14181
imp 14182 89
imp 302 14183
imp 3967 14184
= 162 744
imp 14186 89
all 14187
imp 14188 89
imp 123 14189
imp 5774 14190
all 14191
spec 12817 5 12818
spec 14192 51 14193
spec 14185 1 14194
mp 3957 14195 8463
mp 302 14196 1393
mp 3961 14179 14197
intro 14198
gen 14199
gen 14200
mp 309 14163 14201
intro 14202
mp 206 1393 7676
intro 14204
intro 14205
intro 14206
gen 14207
gen 14208
mp 297 14203 14209
intro 14210
spec 49 1 1393
= 1 9090
refl 48
law 14214
subst 14213 48 5 1393 14215
subst 881 48 0 14212 14216
mp 292 1393 14217
intro 14218
gen 14219
mp 284 1393 14220
intro 14221
dne 14222
intro 14223
gen 14224
mp 287 14211 14225
intro 14226
imp 515 89
imp 14228 89
imp 260 14229
imp 14230 89
imp 14231 89
imp 510 14232
imp 14233 89
imp 14234 89
all 14235
imp 14236 89
spec 14235 1 1393
mp 269 14073 1393
intro 14239
mp 272 2057 14240
intro 14241
mp 275 14238 14242
intro 14243
mp 14237 1393 14244
intro 14245
dne 14246
intro 14247
intro 14248
gen 14249
mp 264 7704 14250
intro 14251
mp 267 1393 14252
intro 14253
dne 14254
intro 14255
intro 14256
gen 14257
mp 281 14227 14258
intro 14259
+ 17 51
+ 14261 1
= 14262 5334
imp 14263 89
all 14264
imp 14265 89
= 3468 18
imp 14267 89
all 14268
imp 14269 89
imp 14270 3757
all 14271
spec 181 5 1393
spec 14272 1 14273
spec 179 51 14274
= 184 5334
imp 14276 89
all 14277
imp 14278 89
= 14262 183
imp 14280 89
all 14281
imp 14282 89
+ 13498 1
= 14284 394
imp 14285 89
all 14286
imp 14287 89
= 14284 5
imp 14289 89
all 14290
imp 14291 89
imp 6196 14292
imp 14288 14293
+ 13500 1
= 14295 17
imp 14296 89
all 14297
imp 14298 89
= 14295 5
imp 14300 89
all 14301
imp 14302 89
imp 123 14303
imp 14299 14304
all 14305
spec 140 5334 1393
spec 14306 6 14307
spec 14294 2724 14308
= 5334 6
= 14261 1
imp 14311 14292
spec 125 5334 1393
spec 14312 6 14313
spec 2180 51 2181
= 1 14261
+ 17 0
s 14317
= 14318 208
refl 5340
law 14320
subst 14319 5339 5 10371 14321
addS 5 0
law 14323
subst 14311 5340 6 14322 14324
refl 5334
law 14326
subst 14316 5334 6 14325 14327
subst 11844 5334 5165 14315 14328
subst 11903 6 5165 14329 11905
subst 14311 5165 6 14330 14315
mp 14310 14314 14331
mp 14283 14309 14332
= 7 5334
imp 14334 89
all 14335
imp 14336 89
spec 12654 2724 12655
mp 188 14338 1393
= 208 2724
spec 13185 2724 13186
subst 5335 2724 298 5333 5351
subst 5331 298 2724 14342 5353
mp 14340 14341 14343
mp 14337 14339 14344
mp 14279 14333 14345
mp 14266 14275 14346
intro 14347
gen 14348
gen 14349
mp 248 14260 14350
intro 14351
= 236 235
= 235 8269
imp 14354 8586
imp 1160 14355
= 8269 236
imp 14357 880
imp 3757 14358
all 14359
spec 241 5 1393
spec 14360 17 14361
spec 14356 1 14362
mp 958 14363 12827
* 127 6
= 1 14365
refl 235
law 14367
subst 14366 235 236 1393 14368
mp 14353 14364 14369
subst 515 5 17 14370 2066
mp 37 1393 14371
intro 14372
= 8269 235
= 127 17
imp 14374 14375
imp 147 14376
* 142 208
= 14378 236
imp 14379 9155
imp 11217 14380
all 14381
spec 241 17 1393
spec 14382 5 14383
spec 14377 1 14384
mp 132 14385 1393
mp 237 14386 1393
mp 37 1393 14387
intro 14388
mp 12822 14373 14389
intro 14390
dne 14391
intro 14392
gen 14393
gen 14394
gen 14395
mp 245 14352 14396
intro 14397
= 13852 0
= 142 143
= 1 13504
refl 8887
law 14402
subst 14401 8887 127 8889 14403
subst 14400 0 1 4005 14404
subst 2011 128 17 1393 14405
intro 14406
= 11899 0
= 5109 0
imp 14409 206
spec 233 64 1393
spec 14410 1 14411
+ 1526 5
= 14413 1
* 5 183
= 1 14415
mulS 1 5
law 14417
refl 13852
law 14419
subst 14416 13852 11899 14418 14420
subst 14414 13852 0 1393 14421
mp 14408 14412 14422
mp 206 14407 14423
intro 14424
+ 14365 13852
+ 14365 0
= 14426 14427
+ 1 14415
= 14429 5337
= 14415 0
imp 14430 14431
* 17 394
+ 1 14433
= 14434 13
= 14433 5
imp 14435 14436
all 14437
spec 46 13852 1393
spec 14438 0 14439
spec 14432 14365 14440
* 142 183
+ 14442 14415
= 14443 1
* 128 6
* 3467 183
= 14446 1
* 17 6
* 127 183
= 14449 1
+ 14442 0
= 1 14451
add0 14365
law 14453
refl 14427
law 14455
subst 14452 14427 14365 14454 14456
= 1 14442
refl 14365
law 14459
subst 14458 14365 14448 1393 14460
subst 14450 14365 14427 14457 14461
* 1 183
= 14446 14463
refl 14445
law 14465
subst 14464 128 17 1393 14466
subst 14447 14448 14427 14462 14467
+ 1634 127
+ 64 14469
+ 1 14470
= 1 14446
* 3515 5165
+ 5 142
* 14474 2810
= 14475 1
+ 1 64
+ 14477 14469
+ 5 1526
+ 14479 1
+ 5 5109
= 14480 14481
spec 23 1 1393
spec 22 64 14483
spec 14482 14469 14484
* 1 5165
* 127 5165
+ 14486 14487
* 5 2810
* 142 2810
+ 14489 14490
= 14491 1
+ 14477 14487
+ 14479 14490
= 14494 14480
= 14490 1
+ 127 1634
spec 3458 1634 3459
+ 3938 163
+ 7896 161
= 14500 1
+ 127 163
+ 142 161
= 14503 143
refl 14502
law 14505
subst 14504 163 1634 8305 14506
= 14500 13484
spec 53 127 1393
refl 14499
law 14510
subst 14508 3938 127 14509 14511
subst 14501 14502 14497 14507 14512
* 142 298
+ 7896 746
= 14514 14515
* 710 8
+ 711 713
= 14517 14518
all 14519
spec 74 127 1393
spec 14520 51 14521
spec 14516 5 14522
subst 14496 14499 14497 14513 14523
subst 14496 14497 14469 14498 14524
refl 14493
law 14526
subst 14495 14487 14469 14525 14527
+ 1 14490
= 14491 14529
= 14489 1
+ 52 64
+ 3898 1526
= 14533 5521
refl 14532
law 14535
subst 14534 52 1 3926 14536
spec 13814 5 13815
subst 14531 14532 14477 14537 14538
refl 14488
law 14540
subst 14530 14486 14477 14539 14541
subst 14492 14493 14478 14528 14542
* 14474 1
+ 59 746
= 14544 14545
spec 80 1 1393
spec 79 127 14547
spec 14546 5165 14548
subst 14476 14488 14478 14543 14549
subst 14476 14478 14471 14485 14550
* 3515 6
* 14474 183
= 14553 14544
refl 14552
law 14555
subst 14554 6 5165 14329 14556
spec 3458 1 3459
subst 14464 128 3515 14558 14466
subst 14447 14552 14473 14557 14559
subst 14447 14473 14471 14551 14560
subst 14472 14445 14471 14561 14466
+ 14469 14477
+ 1010 142
+ 14564 14479
= 14565 1
+ 64 127
+ 1 14567
+ 1634 14568
+ 1526 142
+ 5 14570
+ 1010 14571
= 14572 1
+ 1634 14567
+ 1 14574
+ 1010 14570
+ 5 14576
= 14577 8
+ 1010 5109
+ 1526 13329
= 14579 14580
+ 4735 8
+ 5 4736
= 14582 14583
all 14584
spec 34 1634 1393
spec 14585 64 14586
spec 14581 127 14587
refl 14575
law 14589
subst 14578 14574 14470 14588 14590
+ 1010 8
+ 5 13329
= 14592 14593
spec 14585 1 14586
spec 14594 14567 14595
subst 14573 14575 14471 14591 14596
+ 127 14477
+ 1634 14598
+ 142 14479
+ 1010 14600
= 14601 13329
= 14600 1
+ 127 64
+ 1 14604
+ 142 1526
+ 5 14606
= 14607 8
spec 3458 64 3459
refl 14605
law 14610
subst 14608 14604 14567 14609 14611
+ 710 8
+ 5 3545
= 14613 14614
all 14615
spec 34 127 1393
spec 14616 1 14617
spec 3447 64 14618
subst 14603 14605 14568 14612 14619
refl 14599
law 14621
subst 14602 14598 14568 14620 14622
+ 14564 1
+ 1010 143
= 14624 14625
+ 4735 5
+ 14627 1
= 14628 14582
all 14629
spec 23 1634 1393
spec 14630 127 14631
spec 14626 14477 14632
subst 14566 14599 14569 14623 14633
subst 14566 14569 14471 14597 14634
+ 14469 13852
+ 14564 14415
= 14637 14624
= 14415 1
= 14415 59
subst 14640 6 5165 14329 14420
subst 14639 14486 14477 14539 14641
refl 14636
law 14643
subst 14638 13852 14477 14642 14644
= 14443 14429
= 14442 1
= 14442 746
subst 14648 6 5165 14329 14460
subst 14647 14487 14469 14525 14649
refl 14426
law 14651
subst 14646 14365 14469 14650 14652
subst 14444 14636 14563 14645 14653
subst 14444 14563 14471 14635 14654
subst 14444 14471 14445 14562 14655
subst 14444 14445 14427 14468 14656
mp 14428 14441 14657
mp 14399 14425 14658
mp 14375 1393 14659
intro 14660
gen 14661
mp 131 1393 14662
intro 14663
dne 14664
intro 14665
intro 14666
gen 14667
gen 14668
gen 14669
mp 242 14398 14670
intro 14671
+ 5 208
= 14673 0
= 208 0
imp 14674 14675
imp 232 14676
all 14677
= 5337 0
imp 14679 10002
ind 232
mp 14680 14681 10017
= 9 0
nz 8
law 14684
s 18
= 14686 1
+ 17 6
= 1 14688
addS 5 1
law 14690
refl 14673
law 14692
subst 14689 14673 9 14691 14693
subst 14687 14673 0 1393 14694
mp 14683 14685 14695
intro 14696
dne 14697
intro 14698
intro 14699
gen 14700
mp 14678 14682 14701
gen 14702
mp 234 14672 14703
intro 14704
spec 6209 1 6210
spec 8557 5 14706
imp 882 6196
imp 136 14708
spec 225 5 1393
spec 14709 1 14710
mp 123 14711 1393
mp 202 14712 1393
mp 201 14707 14713
mp 219 14714 1393
mp 13097 13098 14715
intro 14716
dne 14717
intro 14718
intro 14719
gen 14720
gen 14721
mp 230 14705 14722
intro 14723
mp 207 11961 1393
spec 437 1 1393
+ 434 5
= 14727 1
= 1 148
refl 150
law 14730
subst 14729 150 17 1393 14731
subst 617 17 150 14732 2042
= 14727 143
+ 51 3515
+ 127 208
+ 142 6
= 1 14737
= 14737 1
+ 127 298
+ 142 5165
= 14741 1
+ 51 128
+ 51 3467
= 14744 298
refl 14743
law 14746
subst 14745 128 3515 14558 14747
+ 142 298
+ 51 143
= 14749 14750
spec 14616 51 14617
spec 14751 1 14752
subst 14742 14743 14735 14748 14753
= 14737 143
refl 14736
law 14756
subst 14755 208 298 5353 14757
subst 14739 14740 14735 14754 14758
subst 14738 14736 14735 14759 14757
+ 13470 1
+ 13472 5
= 14762 1
+ 13472 1
= 14764 14750
spec 12300 127 12301
spec 14765 1 14766
subst 14763 14743 14735 14748 14767
= 14727 13
refl 480
law 14770
subst 14769 394 13470 13516 14771
subst 14728 14761 14735 14768 14772
subst 14728 14735 14736 14760 14773
subst 14734 208 5 11641 14774
subst 14728 150 17 14733 14775
mp 8552 14726 14776
intro 14777
mp 439 1393 14778
intro 14779
gen 14780
mp 211 14725 14781
intro 14782
dne 14783
mp 8555 1393 14784
intro 14785
= 127 128
= 1 8887
add0 17
law 14789
refl 14317
law 14791
subst 14788 14317 17 14790 14792
subst 14787 0 1 4005 14793
subst 2109 25 5 1393 14794
mp 37 1393 14795
intro 14796
dne 14797
mp 8555 1393 14798
intro 14799
mp 207 14786 14800
intro 14801
dne 14802
mp 8555 1393 14803
intro 14804
gen 14805
mp 122 1393 14806
intro 14807
dne 14808
intro 14809
intro 14810
gen 14811
gen 14812
mp 226 14724 14813
intro 14814
= 8 183
imp 14816 89
all 14817
imp 14818 89
imp 361 14819
all 14820
imp 221 14821
all 14822
imp 112 89
imp 14824 560
all 14825
ind 221
mp 112 1393 3889
intro 14828
dne 14829
intro 14830
gen 14831
mp 14826 14827 14832
= 8 434
imp 14834 89
all 14835
imp 14836 89
spec 190 1 1393
spec 189 17 14838
spec 12824 1 1393
imp 3761 9363
spec 190 17 1393
spec 14841 1 14842
mp 136 14843 1393
subst 6206 208 5 11641 14844
mp 8555 1393 14845
intro 14846
mp 11430 14840 14847
mp 3731 14839 14848
subst 14837 208 5 11641 14849
mp 8472 1393 14850
intro 14851
gen 14852
mp 211 14725 14853
intro 14854
dne 14855
mp 14819 1393 14856
intro 14857
spec 112 6 1393
subst 13723 0 1 4005 14859
mp 14819 1393 14860
intro 14861
mp 207 14858 14862
intro 14863
dne 14864
intro 14865
gen 14866
intro 14867
gen 14868
mp 14823 14833 14869
mp 222 14815 14870
intro 14871
imp 14675 89
= 6 208
imp 14874 89
all 14875
imp 14876 89
imp 14873 14877
imp 213 14878
all 14879
imp 10002 89
= 0 208
imp 14882 89
all 14883
imp 14884 89
imp 14881 14885
ind 213
mp 10002 1393 3687
intro 14888
dne 14889
intro 14890
mp 14886 14887 14891
= 208 208
spec 14875 1 1393
refl 208
law 14895
mp 14893 14894 14896
intro 14897
intro 14898
intro 14899
gen 14900
mp 14880 14892 14901
mp 214 14872 14902
intro 14903
mp 201 14707 1393
spec 124 5 3923
subst 515 5 1 1393 2066
mp 261 14906 14907
mp 219 14905 14908
mp 13097 13098 14909
intro 14910
intro 14911
gen 14912
gen 14913
mp 205 14904 14914
intro 14915
nz 1
law 14917
= 14673 5339
+ 1 6
= 14920 5337
= 6 0
imp 14921 14922
+ 1 183
= 14924 13
= 183 5
imp 14925 14926
all 14927
spec 46 208 1393
spec 14928 0 14929
spec 14923 5 14930
= 14688 1
+ 183 5
= 14933 1
= 1 14317
refl 5339
law 14936
subst 14935 5339 5 10371 14937
subst 14934 5 5339 14938 1393
+ 51 13
= 1 14933
+ 2810 5
= 14942 1
+ 51 18
= 14944 298
refl 12298
law 14946
subst 14945 8 13 2182 14947
+ 2810 1
+ 51 25
= 14949 14950
spec 12300 5 12301
spec 14951 1 14952
subst 14943 12298 14940 14948 14953
= 14933 13
refl 7
law 14956
subst 14955 6 5165 14329 14957
subst 14934 12297 14940 14954 14958
subst 14941 7 14940 14959 14957
+ 5 298
+ 17 5165
= 14962 1
+ 17 298
= 14964 14950
spec 5191 51 5192
spec 14965 1 14966
subst 14963 12298 14940 14948 14967
= 14688 25
subst 14969 208 298 5353 14693
subst 14932 14961 14940 14968 14970
subst 14932 14940 7 14960 14971
subst 14932 7 5339 14939 14972
mp 14919 14931 14973
mp 14675 14918 14974
mp 89 1393 14975
intro 14976
gen 14977
mp 194 1393 14978
intro 14979
dne 14980
intro 14981
gen 14982
mp 197 14916 14983
intro 14984
spec 9394 1 1393
+ 394 5
= 14987 208
= 1 150
refl 25
law 14990
subst 14989 25 5 1393 14991
subst 515 5 25 14992 2066
= 14987 1
+ 51 42
s 25
s 150
= 1 14997
= 14997 1
+ 42 51
+ 7236 51
= 15001 1
+ 1 2810
= 14961 12298
spec 34 1 1393
spec 33 51 15005
spec 15004 17 15006
+ 1 14261
+ 5 13498
= 15009 8
spec 7556 51 7557
refl 15008
law 15012
subst 15010 14261 2810 15011 15013
+ 7236 1
= 15015 5189
spec 22 17 14483
spec 15016 51 15017
subst 15002 15008 15003 15014 15018
subst 15002 15003 14995 15007 15019
s 42
= 1 15001
+ 42 0
s 15023
+ 7236 0
s 15025
= 15026 208
add0 42
law 15028
refl 15024
law 15030
subst 15027 15023 42 15029 15031
addS 42 0
law 15033
subst 15002 15024 15021 15032 15034
refl 15000
law 15036
subst 15022 15000 15021 15035 15037
= 14997 208
refl 14996
law 15040
subst 15039 25 42 10764 15041
subst 14999 15021 15000 15038 15042
subst 14999 15000 14995 15020 15043
subst 14998 14996 14995 15044 15041
+ 13470 5
= 15046 1
+ 51 150
= 15048 298
refl 14950
law 15050
subst 15049 25 42 10764 15051
= 14761 14743
spec 12300 17 12301
spec 15053 1 15054
subst 15047 14950 14995 15052 15055
= 14987 13
= 394 1
= 1 13498
= 13498 1
= 13503 208
refl 14318
law 15062
subst 15061 14317 17 14790 15063
addS 17 0
law 15065
subst 15060 14318 183 15064 15066
refl 14261
law 15068
subst 15059 14261 183 15067 15069
subst 15058 14261 2810 15011 15070
refl 184
law 15072
subst 15057 183 2810 15071 15073
subst 14994 14949 14995 15056 15074
subst 14994 14995 14996 15045 15075
subst 14988 25 5 14993 15076
mp 185 14986 15077
intro 15078
mp 9396 1393 15079
intro 15080
gen 15081
mp 122 1393 15082
intro 15083
dne 15084
intro 15085
gen 15086
gen 15087
mp 191 14985 15088
intro 15089
spec 145 1 1393
+ 128 5
= 15092 18
= 3468 128
= 3467 127
imp 15094 15095
+ 710 17
+ 15097 1
= 15098 8
= 15097 5
imp 15099 15100
all 15101
spec 40 128 1393
spec 15102 17 15103
spec 15096 5 15104
+ 3467 17
= 15106 1
+ 1 7236
+ 148 5
= 1 15109
= 15109 1
+ 3533 5
= 15112 1
+ 5 3515
spec 5191 1 5192
spec 32 127 15115
+ 17 3467
= 15117 25
refl 5189
law 15119
subst 15118 128 3515 14558 15120
+ 3533 1
+ 17 143
= 15122 15123
spec 5243 127 5244
spec 15124 1 15125
subst 15113 5189 15114 15121 15126
subst 15113 15114 15108 15116 15127
= 15109 13
refl 174
law 15130
subst 15129 150 7236 7307 15131
subst 15111 15015 15108 15128 15132
subst 15110 174 15108 15133 15131
+ 3515 5
+ 14474 17
= 15136 1
+ 1 150
+ 5 148
= 15139 8
refl 15138
law 15141
subst 15140 150 7236 7307 15142
+ 14474 1
= 15144 3446
spec 22 127 14483
spec 15145 5 15146
subst 15137 15138 15108 15143 15147
= 15106 42
refl 15092
law 15150
subst 15149 128 3515 14558 15151
subst 15107 15135 15108 15148 15152
subst 15107 15108 174 15134 15153
subst 15107 174 18 1393 15154
mp 15093 15105 15155
mp 129 15091 15156
intro 15157
mp 147 1393 15158
intro 15159
gen 15160
mp 177 1393 15161
intro 15162
dne 15163
intro 15164
gen 15165
gen 15166
gen 15167
mp 182 15090 15168
intro 15169
= 13412 161
imp 15171 89
all 15172
imp 15173 89
= 13424 1139
imp 15175 89
all 15176
imp 15177 89
+ 1634 746
+ 1139 15179
= 15180 161
spec 15176 15179 1393
+ 1010 64
+ 2820 15183
= 15184 1551
+ 991 17
= 1 15186
refl 11208
law 15188
subst 15187 11208 142 1393 15189
subst 1799 142 11208 15190 1805
* 15186 5
+ 1010 15192
+ 2820 15193
* 15186 1
= 15194 15195
= 1 3467
refl 128
law 15198
subst 15197 128 17 1393 15199
subst 617 17 128 15200 2042
= 15194 1
+ 1634 4735
+ 3428 15203
+ 64 15204
* 11208 128
* 15186 3467
= 1 15207
= 15207 1
+ 5 710
* 15210 3515
+ 17 991
* 15212 14474
= 15213 1
+ 64 1634
+ 3428 4735
+ 15215 15216
+ 1526 1010
+ 3436 4812
+ 15218 15219
= 15220 1
+ 1634 15216
+ 64 15222
+ 1010 15219
+ 1526 15224
= 15225 5109
+ 1010 3441
+ 3436 13329
= 15227 15228
spec 14585 3428 14586
spec 15229 4735 15230
refl 15223
law 15232
subst 15226 15222 15204 15231 15233
+ 15218 1
= 15235 14580
spec 5434 1634 5435
spec 15236 15216 15237
subst 15221 15223 15205 15234 15238
* 5 3515
* 710 3515
+ 15240 15241
* 17 14474
* 991 14474
+ 15243 15244
= 15245 1
+ 15215 15241
+ 15218 15244
= 15248 15235
= 15244 1
+ 713 1139
+ 1164 2820
= 15252 1
+ 3428 1139
+ 3436 2820
= 15255 3441
refl 15254
law 15257
subst 15256 1139 4735 7153 15258
+ 1 2820
= 15252 15260
refl 15251
law 15262
subst 15261 713 3428 3479 15263
subst 15253 15254 15216 15259 15264
* 991 8
+ 1164 1291
= 15266 15267
spec 11484 1 11485
spec 15268 127 15269
subst 15250 15251 15216 15265 15270
refl 15247
law 15272
subst 15249 15241 15216 15271 15273
+ 1 15244
= 15245 15275
= 15243 1
+ 59 1634
+ 69 1010
= 15279 13330
refl 15278
law 15281
subst 15280 59 64 2743 15282
* 127 8
+ 163 330
= 15284 15285
all 15286
spec 74 5 1393
spec 15287 1 15288
spec 72 127 15289
subst 15277 15278 15215 15283 15290
refl 15242
law 15292
subst 15276 15240 15215 15291 15293
subst 15246 15247 15217 15274 15294
* 15212 1
+ 70 1291
= 15296 15297
* 150 1
+ 330 59
= 15299 15300
all 15301
spec 80 5 1393
spec 15302 710 15303
spec 15298 3515 15304
subst 15214 15242 15217 15295 15305
subst 15214 15217 15205 15239 15306
* 15210 128
* 15212 3467
= 15309 15296
refl 15308
law 15311
subst 15310 128 3515 14558 15312
* 1 3467
= 15207 15314
spec 5126 5 5127
refl 15206
law 15317
subst 15315 11208 15210 15316 15318
subst 15209 15308 15211 15313 15319
subst 15209 15211 15205 15307 15320
subst 15208 15206 15205 15321 15318
+ 3428 1634
+ 64 15323
+ 4735 15324
+ 3436 1010
+ 1526 15326
+ 4812 15327
= 15328 1
+ 4735 15323
+ 64 15330
+ 4812 15326
+ 1526 15332
= 15333 5109
= 15332 1
+ 4735 1634
+ 3428 15336
+ 4812 1010
+ 3436 15338
= 15339 3441
+ 4812 1
+ 1 4812
= 15341 15342
spec 15 4735 1393
spec 15343 1634 15344
refl 15337
law 15346
subst 15340 15336 15203 15345 15347
+ 4812 3441
+ 3436 15341
= 15349 15350
+ 8122 8
+ 8122 1
+ 5 15353
= 15352 15354
all 15355
spec 34 4735 1393
spec 15356 3428 15357
spec 15351 1634 15358
subst 15335 15337 15204 15348 15359
refl 15331
law 15361
subst 15334 15330 15204 15360 15362
+ 4812 5109
+ 1526 15341
= 15364 15365
spec 15356 64 15357
spec 15366 15323 15367
subst 15329 15331 15205 15363 15368
* 11208 1
+ 1634 15370
+ 4735 15371
+ 4812 15193
= 15373 15341
= 15193 1
+ 64 3428
+ 1634 15376
+ 1526 3436
+ 1010 15378
= 15379 1
+ 1634 3428
+ 64 15381
+ 1010 3436
+ 1526 15383
= 15384 5109
spec 13331 3428 13332
refl 15382
law 15387
subst 15385 15381 15323 15386 15388
spec 14581 3428 14587
subst 15380 15382 15324 15389 15390
= 15193 13329
= 15192 1
* 15210 1
* 15212 5
= 15395 1
+ 59 713
+ 69 1164
= 15398 1
+ 64 713
+ 1526 1164
= 15401 5109
refl 15400
law 15403
subst 15402 713 3428 3479 15404
= 15398 3483
refl 15397
law 15407
subst 15406 59 64 2743 15408
subst 15399 15400 15376 15405 15409
spec 15298 1 15304
subst 15396 15397 15376 15410 15411
= 15192 64
refl 15370
law 15414
subst 15413 11208 15210 15316 15415
subst 15393 15394 15376 15412 15416
refl 15371
law 15418
subst 15392 15370 15376 15417 15419
subst 15375 15377 15324 15391 15420
refl 15372
law 15422
subst 15374 15371 15324 15421 15423
+ 1 15193
= 15194 15425
+ 1139 15371
refl 15427
law 15428
subst 15426 1139 4735 7153 15429
subst 15202 15372 15325 15424 15430
subst 15202 15325 15205 15369 15431
subst 15202 15205 15206 15322 15432
subst 15196 128 17 15201 15433
subst 15185 11208 142 15191 15434
mp 15181 15182 15435
intro 15436
mp 15178 1393 15437
intro 15438
gen 15439
mp 131 1393 15440
intro 15441
dne 15442
mp 15174 1393 15443
intro 15444
gen 15445
mp 146 1393 15446
intro 15447
dne 15448
intro 15449
intro 15450
gen 15451
gen 15452
gen 15453
gen 15454
mp 173 15170 15455
intro 15456
+ 3390 1
= 15458 148
imp 15459 89
all 15460
imp 15461 89
+ 3401 1
= 15463 3390
imp 15464 89
all 15465
imp 15466 89
+ 3390 8
= 15468 148
spec 15465 8 1393
+ 3401 18
= 15471 3515
+ 15186 1
= 15471 15473
= 15471 1
+ 5 3578
+ 1 15476
+ 11208 128
+ 15186 3467
= 1 15479
= 15479 1
+ 15210 3515
+ 15212 14474
= 15483 1
+ 1 3578
+ 5 15485
spec 32 3578 15115
+ 710 3515
+ 5 15488
+ 991 14474
+ 17 15490
= 15491 25
= 15490 1
+ 1 3390
+ 5 3401
= 15495 8
spec 5126 127 5127
refl 15494
law 15498
subst 15496 3390 3578 15497 15499
spec 5139 1 5140
spec 10732 127 15501
subst 15493 15494 15485 15500 15502
refl 15489
law 15504
subst 15492 15488 15485 15503 15505
+ 15212 1
= 15507 5133
spec 5243 710 5244
spec 15508 3515 15509
subst 15484 15489 15486 15506 15510
subst 15484 15486 15477 15487 15511
+ 15210 128
+ 15212 3467
= 15514 15507
refl 15513
law 15516
subst 15515 128 3515 14558 15517
+ 1 3467
= 15479 15519
refl 15478
law 15521
subst 15520 11208 15210 15316 15522
subst 15481 15513 15482 15518 15523
subst 15481 15482 15477 15512 15524
subst 15480 15478 15477 15525 15522
+ 3578 13
+ 142 991
+ 15528 11144
= 15529 1
+ 1 15210
+ 127 15531
+ 5 15212
+ 142 15533
= 15534 1
+ 127 15210
+ 1 15536
+ 142 15212
+ 5 15538
= 15539 8
+ 142 25
= 15541 15123
spec 14616 5 14617
spec 15542 710 15543
refl 15537
law 15545
subst 15540 15536 15476 15544 15546
spec 3447 15210 14618
subst 15535 15537 15477 15547 15548
+ 710 13
+ 127 15550
+ 991 11144
+ 142 15552
= 15553 143
= 15552 1
+ 1 11208
+ 5 15186
= 15557 8
refl 15556
law 15559
subst 15558 11208 15210 15316 15560
spec 10732 5 15501
subst 15555 15556 15531 15561 15562
refl 15551
law 15564
subst 15554 15550 15531 15563 15565
+ 15528 1
+ 142 5124
= 15567 15568
= 11209 14613
all 15570
spec 23 127 1393
spec 15571 710 15572
spec 15569 13 15573
subst 15530 15551 15532 15566 15574
subst 15530 15532 15477 15549 15575
+ 3578 8
+ 15528 18
= 15578 15567
refl 15577
law 15580
subst 15579 8 13 2182 15581
+ 1 18
= 15471 15583
refl 15468
law 15585
subst 15584 3390 3578 15497 15586
subst 15475 15577 15527 15582 15587
subst 15475 15527 15477 15576 15588
subst 15475 15477 15478 15526 15589
subst 15474 128 17 15201 15590
subst 15472 11208 142 15191 15591
mp 15469 15470 15592
intro 15593
mp 15467 1393 15594
intro 15595
gen 15596
mp 131 1393 15597
intro 15598
dne 15599
mp 15462 1393 15600
intro 15601
gen 15602
mp 146 1393 15603
intro 15604
dne 15605
intro 15606
intro 15607
gen 15608
gen 15609
gen 15610
gen 15611
mp 160 15457 15612
intro 15613
= 3445 17
spec 9381 8 1393
+ 710 18
= 15617 1
= 15617 13
= 1 15097
refl 3467
law 15621
subst 15620 3467 127 1393 15622
subst 1809 127 3467 15623 1815
+ 1 14474
+ 15097 5
= 1 15626
= 15626 1
+ 17 710
+ 15629 5
= 15630 1
+ 5 3457
spec 32 142 15115
+ 17 11208
= 15634 25
spec 3547 1 3548
refl 3446
law 15637
subst 15635 143 3457 15636 15638
+ 15629 1
+ 17 3545
= 15640 15641
spec 5243 142 5244
spec 15642 1 15643
subst 15631 3446 15632 15639 15644
subst 15631 15632 15625 15633 15645
= 15626 13
spec 3547 5 3548
refl 3468
law 15649
subst 15647 3467 14474 15648 15650
subst 15628 15144 15625 15646 15651
subst 15627 3468 15625 15652 15650
+ 142 13
+ 710 11144
= 15655 1
+ 5 15097
= 15657 8
refl 15519
law 15659
subst 15658 3467 14474 15648 15660
spec 10733 1 10734
spec 14615 5 15662
subst 15656 15519 15625 15661 15663
= 15617 3545
refl 3445
law 15666
subst 15665 8 13 2182 15667
subst 15618 15654 15625 15664 15668
subst 15618 15625 3468 15653 15669
subst 15619 3467 127 15624 15670
subst 15618 128 17 15201 15671
mp 15615 15616 15672
intro 15673
mp 9383 1393 15674
intro 15675
gen 15676
mp 131 1393 15677
intro 15678
dne 15679
mp 3757 1393 15680
intro 15681
gen 15682
mp 131 1393 15683
intro 15684
dne 15685
intro 15686
intro 15687
gen 15688
gen 15689
gen 15690
mp 141 15614 15691
intro 15692
= 5339 1
spec 121 0 1393
= 14317 1
subst 15696 5 1 1393 10371
mp 15694 15695 15697
intro 15698
intro 15699
gen 15700
gen 15701
mp 126 15693 15702
intro 15703
= 2724 208
spec 115 51 1393
= 1 6
subst 15707 208 298 5353 14896
subst 5336 298 208 15708 5333
mp 15705 15706 15709
intro 15710
gen 15711
mp 118 15704 15712
intro 15713
spec 110 1 1393
mp 3 15715 9087
intro 15716
gen 15717
mp 113 15714 15718
intro 15719
= 5337 1
spec 105 0 1393
mp 15721 15722 5343
intro 15723
gen 15724
mp 108 15720 15725
intro 15726
* 1 0
= 15728 0
spec 100 0 1393
mul0 1
law 15731
mp 15729 15730 15732
intro 15733
gen 15734
mp 103 15727 15735
intro 15736
spec 95 1 1393
mp 56 15738 2184
intro 15739
gen 15740
mp 98 15737 15741
intro 15742
spec 90 51 1393
mp 53 15744 3926
intro 15745
gen 15746
mp 93 15743 15747
intro 15748
* 17 236
= 2261 15750
imp 84 15751
all 15752
* 59 0
* 5 15728
= 15754 15755
ind 84
* 69 0
= 15758 1
= 5857 70
= 1 5859
refl 15728
law 15762
subst 15761 15728 0 15732 15763
refl 5859
law 15765
subst 15760 0 15728 15764 15766
= 1 5857
subst 15768 5859 0 5961 15766
subst 3645 5859 15755 15767 15769
mul0 59
law 15771
subst 15759 0 15755 15770 15772
mp 15756 15757 15773
* 813 6
= 15775 1
+ 82 69
* 813 5
+ 15778 813
= 15779 1
+ 83 69
* 127 69
+ 15782 813
= 15783 1
+ 59 5
* 17 15785
+ 69 17
* 127 15787
= 15788 330
= 1 14448
mulS 5 1
law 15791
refl 236
law 15793
subst 15790 236 15785 15792 15794
refl 15786
law 15796
subst 15789 15785 236 15795 15797
= 1 15788
* 127 602
+ 15782 330
= 15800 15801
spec 4871 59 4872
spec 15802 5 15803
subst 15799 15786 15781 15804 15797
subst 15784 15786 15750 15798 15805
+ 1 813
= 15779 15807
refl 15777
law 15809
subst 15808 82 83 1393 15810
subst 15780 15781 15750 15806 15811
mulS 69 1
law 15813
subst 15776 15777 15750 15812 15814
intro 15815
gen 15816
mp 15753 15774 15817
gen 15818
gen 15819
mp 87 15749 15820
intro 15821
* 1276 5
= 15823 1
* 1 18
* 5 1276
= 15826 1
+ 1606 64
+ 1634 1526
= 15829 1
+ 70 64
+ 163 1526
= 15832 8838
spec 66 1 1393
spec 65 5 15834
refl 15831
law 15836
subst 15833 64 59 15835 15837
= 15829 5521
spec 65 17 15834
refl 15828
law 15841
subst 15839 1606 70 15840 15842
subst 15830 15831 77 15838 15843
* 5 128
+ 1634 59
= 15845 15846
spec 73 17 5262
spec 15847 5 15848
subst 15827 15828 77 15844 15849
* 1276 1
* 1 1276
= 15851 15852
spec 66 18 1393
spec 15853 1 15854
subst 15824 15825 77 15850 15855
gen 15856
gen 15857
gen 15858
mp 81 15822 15859
intro 15860
* 17 14673
+ 69 235
= 15862 15863
imp 72 15864
all 15865
* 5 5337
+ 59 5859
= 15867 15868
ind 72
* 17 5339
= 15871 1
= 69 1
+ 59 0
+ 69 0
= 15875 602
refl 15874
law 15877
subst 15876 0 5859 15769 15878
= 1 15875
add0 59
law 15881
subst 15880 15874 59 15882 15878
subst 15873 15874 15868 15879 15883
= 15871 70
refl 15867
law 15886
subst 15885 5337 1 5343 15887
subst 15872 59 15868 15884 15888
mp 15869 15870 15889
* 127 14688
= 15891 1
* 17 9
* 127 14686
= 15894 1
+ 68 17
* 127 18
+ 15897 127
= 15898 1
+ 71 17
+ 813 163
+ 15901 127
= 15902 1
+ 70 17
+ 69 15904
+ 163 127
+ 813 15906
= 15907 814
mulS 17 1
law 15909
subst 14366 235 15904 15910 14368
refl 15905
law 15912
subst 15908 15904 235 15911 15913
+ 15901 1
+ 813 8838
= 15915 15916
+ 9140 1
+ 865 8
= 15918 15919
all 15920
spec 23 69 1393
spec 15921 70 15922
spec 15917 17 15923
subst 15903 15905 15863 15914 15924
= 15898 3515
refl 15896
law 15927
subst 15926 68 71 1393 15928
subst 15899 15900 15863 15925 15929
mulS 17 8
law 15931
subst 15895 15896 15863 15930 15932
= 15891 330
refl 15862
law 15935
subst 15934 14673 9 14691 15936
subst 15892 15893 15863 15933 15937
intro 15938
gen 15939
mp 15866 15890 15940
gen 15941
gen 15942
mp 75 15861 15943
intro 15944
= 236 5470
imp 65 15946
all 15947
= 15728 48
ind 65
= 5859 1
subst 14213 48 0 14212 14215
subst 15951 0 48 15952 15732
mp 15949 15950 15953
= 14448 1
= 15787 1
= 1 5078
spec 62 1 1393
spec 61 5 15958
subst 15957 5470 5496 15959 5531
= 15787 42
refl 15785
law 15962
subst 15961 59 64 1393 15963
subst 15956 5496 5470 15960 15964
subst 15955 15785 5470 15965 15792
intro 15966
gen 15967
mp 15948 15954 15968
gen 15969
mp 67 15945 15970
intro 15971
* 6 208
+ 236 208
= 15973 15974
imp 61 15975
all 15976
+ 15728 0
= 11775 15978
ind 61
= 11779 1
+ 5859 0
= 1 15982
add0 15728
law 15984
refl 15978
law 15986
subst 15983 15978 15728 15985 15987
subst 3645 15728 15978 15988 15764
subst 15981 0 15978 15989 11783
mp 15979 15980 15990
* 183 6
= 15992 1
+ 9409 183
= 15994 1
+ 60 6
+ 69 5
+ 15997 183
= 15998 1
+ 60 5
s 16000
+ 15997 17
s 16002
= 16003 1
+ 15785 1
s 16005
+ 15787 5
s 16007
= 16008 1
+ 15785 208
+ 15787 6
= 16011 14920
refl 16010
law 16013
subst 16012 15785 236 15795 16014
= 1 16011
addS 15785 1
law 16017
subst 16016 16010 16006 16018 16014
subst 16009 16010 15974 16015 16019
= 16003 208
+ 15997 1
+ 602 5
= 16022 16023
+ 9078 1
+ 814 5
= 16025 16026
all 16027
spec 29 59 1393
spec 16028 1 16029
spec 16024 5 16030
refl 16001
law 16032
subst 16021 16000 16005 16031 16033
subst 16004 16006 15974 16020 16034
addS 60 5
law 16036
subst 15999 16001 15974 16035 16037
= 15994 14924
subst 16039 58 60 1393 11912
subst 15995 15996 15974 16038 16040
mulS 6 1
law 16042
subst 15993 11910 15974 16041 16043
intro 16044
gen 16045
mp 15977 15991 16046
gen 16047
mp 63 15972 16048
intro 16049
= 2262 208
imp 56 16051
all 16052
* 51 0
= 16054 0
ind 56
mul0 51
law 16057
mp 16055 16056 16058
* 51 6
= 16060 1
+ 55 51
+ 1355 51
= 16063 1
+ 55 0
s 16065
+ 1355 0
s 16067
= 16068 1
subst 13190 55 1 1393 13192
= 16068 208
add0 55
law 16072
refl 16066
law 16074
subst 16071 16065 55 16073 16075
subst 16069 13181 208 16070 16076
addS 55 0
law 16078
subst 16064 16066 208 16077 16079
mulS 51 1
law 16081
subst 16061 16062 208 16080 16082
intro 16083
gen 16084
mp 16053 16059 16085
mp 57 16050 16086
intro 16087
= 3898 1
+ 15728 1
+ 5859 5
= 16091 1
= 16091 13
refl 16090
law 16094
subst 16093 15728 0 15732 16095
subst 16092 2 1 9087 16096
mulS 1 0
law 16098
subst 16089 16090 1 16097 16099
gen 16100
mp 54 16088 16101
intro 16102
* 0 208
= 16104 0
imp 49 16105
all 16106
= 344 0
ind 49
mp 16108 16109 2021
* 0 6
= 16111 1
+ 48 0
+ 9090 0
= 16114 1
add0 48
law 16116
subst 16115 48 0 1393 16117
mulS 0 1
law 16119
subst 16112 16113 0 16118 16120
intro 16121
gen 16122
mp 16107 16110 16123
mp 50 16103 16124
intro 16125
= 128 25
imp 16127 14375
= 143 8
imp 16129 9155
all 16130
spec 40 17 1393
spec 16131 5 16132
spec 16128 1 16133
= 150 1
= 7236 1
spec 14 5 5332
subst 16136 13 8 16137 1393
subst 16135 42 8 16138 10764
mp 36 16134 16139
intro 16140
gen 16141
gen 16142
gen 16143
mp 47 16126 16144
intro 16145
+ 17 208
= 16147 14673
imp 16148 37
imp 38 16149
all 16150
= 5339 5337
imp 16152 119
ind 38
subst 15696 5337 1 5343 1393
subst 881 5339 1 16155 14938
intro 16156
mp 16153 16154 16157
= 14996 9
inj 25 8
law 16160
+ 127 6
= 16162 1
subst 16163 14673 9 14691 1393
= 1 16162
addS 17 1
law 16166
refl 16147
law 16168
subst 16165 16147 14996 16167 16169
subst 14999 16147 9 16164 16170
mp 16159 16161 16171
mp 36 1393 16172
intro 16173
intro 16174
gen 16175
mp 16151 16158 16176
gen 16177
gen 16178
mp 41 16146 16179
intro 16180
+ 127 18
= 16182 1
+ 1276 5
= 16184 1
+ 11144 1
+ 3429 1
+ 17 128
= 16187 16188
spec 5243 17 5244
spec 16189 1 16190
= 16184 13
spec 7556 5 7557
refl 19
law 16194
subst 16192 18 11144 16193 16195
subst 16185 16186 31 16191 16196
= 1 16184
+ 1276 1
+ 127 25
= 16199 16200
spec 3470 5 3471
spec 16201 1 16202
subst 16198 19 20 16203 16195
subst 16183 19 31 16197 16204
gen 16205
gen 16206
gen 16207
mp 35 16181 16208
intro 16209
+ 17 13
+ 150 17
= 1 16212
spec 3470 1 3471
spec 5242 5 16214
refl 26
law 16216
subst 16213 26 16211 16215 16217
= 16182 128
refl 20
law 16220
subst 16219 8 13 2182 16221
subst 16183 16211 26 16218 16222
subst 16185 20 26 16223 16203
gen 16224
gen 16225
gen 16226
mp 30 16210 16227
intro 16228
+ 18 208
+ 17 14673
= 16230 16231
imp 21 16232
all 16233
+ 8 0
+ 5 5337
= 16235 16236
ind 21
+ 18 0
= 16239 1
= 18 25
= 1 5339
refl 5337
law 16243
subst 16242 5337 1 5343 16244
refl 8
law 16246
subst 16241 1 5337 16245 16247
add0 8
law 16249
subst 16240 8 16236 16248 16250
mp 16237 16238 16251
+ 1276 6
= 16253 1
s 19
s 16184
= 16256 1
s 20
s 16182
= 16259 1
+ 17 9
+ 127 14686
= 16262 128
refl 16261
law 16264
subst 16263 9 14673 14694 16265
= 1 16262
addS 17 8
law 16268
subst 16267 16261 16258 16269 16265
subst 16260 16261 16231 16266 16270
= 16256 208
refl 16255
law 16273
subst 16272 19 20 1393 16274
subst 16257 16258 16231 16271 16275
addS 18 1
law 16277
subst 16254 16255 16231 16276 16278
intro 16279
gen 16280
mp 16234 16252 16281
gen 16282
gen 16283
mp 24 16229 16284
intro 16285
+ 208 5
= 14673 16287
imp 14 16288
all 16289
= 5337 2
ind 14
= 1 5953
refl 2
law 16294
subst 16293 2 1 9087 16295
subst 15694 1 2 16296 5343
mp 16291 16292 16297
s 13
+ 6 17
= 1 16300
spec 11 1 1393
spec 10 5 16302
refl 16287
law 16304
subst 16301 16287 16299 16303 16305
= 14686 208
refl 9
law 16308
subst 16307 8 13 1393 16309
subst 14687 16299 16287 16306 16310
subst 14932 9 16287 16311 14691
intro 16312
gen 16313
mp 16290 16298 16314
gen 16315
mp 16 16286 16316
intro 16317
+ 6 208
s 14673
= 16319 16320
imp 10 16321
all 16322
+ 208 0
= 16324 5338
ind 10
+ 6 0
= 16327 1
subst 14874 1 5337 16245 14896
add0 208
law 16330
subst 16328 208 5338 16329 16331
mp 16325 16326 16332
+ 183 6
= 16334 1
s 7
s 14933
= 16337 1
s 9
s 14686
= 16340 208
refl 16339
law 16342
subst 16341 9 14673 14694 16343
= 16337 208
refl 16336
law 16346
subst 16345 7 9 1393 16347
subst 16338 16339 16320 16344 16348
addS 6 1
law 16350
subst 16335 16336 16320 16349 16351
intro 16352
gen 16353
mp 16323 16333 16354
gen 16355
mp 12 16318 16356
intro 16357
+ 0 208
= 16359 208
imp 3 16360
all 16361
= 2015 0
ind 3
mp 16363 16364 2017
+ 0 6
= 16366 1
s 2
s 5953
= 16369 208
refl 16368
law 16371
subst 16370 2 1 1393 16372
addS 0 1
law 16374
subst 16367 16368 208 16373 16375
intro 16376
gen 16377
mp 16362 16365 16378
mp 4 16358 16379"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = ((n1 * n1) + (n2 * n2))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((n3 * n3) + (Nat.succ 0)) + (n0 * n4)) = (0 + (n0 * n5))) → False)) → False) → False)) → False) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = ((n1 * n1) + (n2 * n2))) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((n0 = ((n3 * n3) * n4)) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n5 * n5) + (Nat.succ 0)) + (n4 * n6)) = (0 + (n4 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = ((n1 * n1) + (n2 * n2))) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((((n3 * n3) + (Nat.succ 0)) + (n0 * n4)) = (0 + (n0 * n5))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = ((n1 * n1) + (n2 * n2))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n0 = ((n3 * n3) * n4)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((n5 * n5) + (Nat.succ 0)) + (n4 * n6)) = (0 + (n4 * n7)))))))))))))) :=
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
