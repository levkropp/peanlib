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
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
* 4 4
+ 10 1
v n3
v n1
* 12 13
+ 11 14
* 12 2
+ 0 16
= 15 17
imp 18 6
all 19
imp 20 6
imp 21 6
all 22
imp 23 6
* 13 13
* 2 2
+ 25 26
= 12 27
imp 28 6
all 29
imp 30 6
imp 31 6
all 32
imp 33 6
imp 24 34
imp 9 35
all 36
all 37"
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
* 0 0
+ 221 1
= 222 0
imp 223 89
all 224
imp 225 89
+ 51 1
* 51 51
= 227 228
imp 229 89
all 230
imp 231 89
imp 232 89
imp 226 233
imp 234 89
= 7 17
imp 236 89
all 237
imp 238 89
imp 205 239
all 240
all 241
imp 191 89
imp 243 209
all 244
all 245
* 5 5
s 247
+ 248 1
* 6 6
= 249 250
imp 251 89
all 252
imp 253 89
all 254
+ 247 1
= 256 247
imp 257 89
all 258
imp 259 89
imp 254 89
imp 260 261
imp 262 89
all 263
= 256 17
imp 265 89
all 266
imp 267 89
= 174 250
imp 269 89
all 270
imp 271 89
imp 272 89
imp 268 273
imp 274 89
s 117
= 256 276
imp 277 89
all 278
imp 279 89
s 276
+ 281 1
= 282 250
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
imp 289 89
all 290
imp 291 89
imp 275 292
all 293
all 294
imp 275 89
all 296
imp 297 89
all 298
= 227 6
imp 300 89
all 301
imp 302 89
all 303
= 227 17
imp 305 89
all 306
imp 307 89
= 227 5
imp 309 89
all 310
imp 311 89
= 227 69
imp 313 89
all 314
imp 315 89
imp 312 316
imp 308 317
all 318
all 319
* 117 1
= 321 17
imp 322 89
all 323
imp 324 89
= 321 69
imp 326 89
all 327
imp 328 89
imp 325 329
all 330
all 331
all 332
imp 178 113
all 334
all 335
= 25 69
imp 337 89
all 338
imp 339 89
imp 312 340
all 341
all 342
= 8 117
imp 344 89
all 345
imp 346 89
= 59 17
imp 348 89
all 349
imp 350 89
imp 347 351
imp 312 352
all 353
imp 126 89
imp 354 355
imp 356 89
imp 357 89
imp 312 358
imp 359 89
imp 360 89
all 361
imp 362 89
all 363
all 364
= 7 276
imp 366 89
all 367
imp 368 89
* 276 1
+ 370 5
= 371 17
imp 372 89
all 373
imp 374 89
imp 375 89
imp 369 376
imp 377 89
imp 378 89
all 379
imp 380 89
all 381
all 382
* 173 117
s 384
= 7 385
imp 386 89
all 387
imp 388 89
* 385 1
+ 390 5
= 391 132
imp 392 89
all 393
imp 394 89
imp 395 89
imp 389 396
imp 397 89
* 1 385
+ 399 5
= 132 400
imp 401 89
all 402
imp 403 89
imp 404 89
imp 389 405
imp 406 89
imp 398 407
all 408
all 409
all 410
all 411
imp 407 89
all 413
imp 414 89
all 415
all 416
all 417
imp 312 202
all 419
* 5 247
s 421
= 58 422
imp 423 89
all 424
imp 425 89
imp 312 426
all 427
* 117 17
* 429 59
* 153 70
= 430 431
all 432
all 433
all 434
all 435
= 227 132
imp 437 89
all 438
imp 439 89
= 8 132
imp 441 89
all 442
imp 443 89
v n5
= 59 445
imp 446 89
all 447
imp 448 89
imp 444 449
imp 312 450
all 451
= 25 117
imp 453 89
all 454
imp 455 89
* 173 445
s 457
* 458 5
* 276 445
s 460
* 461 1
s 462
= 459 463
imp 464 89
all 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 239 470
imp 456 471
imp 452 472
imp 440 473
all 474
all 475
all 476
all 477
s 70
* 5 479
+ 480 1
* 17 481
s 482
s 69
* 484 479
= 483 485
all 486
all 487
all 488
= 59 117
imp 490 89
all 491
imp 492 89
imp 209 493
imp 312 494
all 495
= 7 117
imp 497 89
all 498
imp 499 89
* 6 132
s 501
* 502 1
* 276 132
s 504
* 505 17
s 506
= 503 507
imp 508 89
all 509
imp 510 89
imp 500 511
all 512
imp 513 89
all 514
imp 515 89
imp 496 516
imp 308 517
all 518
all 519
s 370
+ 429 5
* 521 522
+ 17 523
* 1 522
+ 525 17
* 526 276
+ 527 5
= 524 528
all 529
all 530
all 531
all 532
= 174 505
imp 534 89
all 535
imp 536 89
* 1 505
+ 538 17
= 445 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
* 505 1
= 547 5
imp 548 89
all 549
imp 550 89
+ 445 5
= 552 539
imp 553 89
all 554
imp 555 89
imp 556 89
imp 537 557
imp 558 89
imp 551 559
imp 546 560
all 561
all 562
all 563
all 564
all 565
= 227 117
imp 567 89
all 568
imp 569 89
= 59 132
imp 571 89
all 572
imp 573 89
imp 347 574
imp 312 575
all 576
= 5 539
imp 578 89
all 579
imp 580 89
imp 581 89
imp 537 582
imp 583 89
= 174 445
imp 585 89
all 586
imp 587 89
v n6
* 173 589
s 590
= 7 591
imp 592 89
all 593
imp 594 89
v n7
* 1 591
+ 597 5
= 596 598
imp 599 89
all 600
imp 601 89
imp 602 89
imp 595 603
imp 604 89
= 117 598
imp 606 89
all 607
imp 608 89
imp 609 89
imp 595 610
imp 611 89
imp 605 612
imp 588 613
all 614
all 615
imp 616 89
imp 584 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 347 622
imp 577 623
imp 570 624
all 625
all 626
all 627
all 628
imp 407 444
all 630
all 631
all 632
all 633
s 132
+ 635 1
s 445
= 636 637
imp 638 89
all 639
imp 640 89
* 635 5
+ 642 117
= 643 445
* 635 1
+ 645 17
= 646 445
imp 647 209
imp 644 648
imp 641 649
all 650
all 651
all 652
all 653
all 654
all 655
= 174 276
imp 657 89
all 658
imp 659 89
+ 370 17
= 661 132
imp 662 89
all 663
imp 664 89
imp 665 89
imp 660 666
imp 667 89
= 371 132
imp 669 89
all 670
imp 671 89
imp 672 89
imp 369 673
imp 674 89
imp 675 109
imp 668 676
all 677
all 678
all 679
all 680
imp 407 398
all 682
all 683
all 684
all 685
= 7 505
imp 687 89
all 688
imp 689 89
+ 538 5
= 445 691
imp 692 89
all 693
imp 694 89
imp 695 89
imp 690 696
imp 697 89
imp 698 109
imp 546 699
all 700
all 701
all 702
all 703
all 704
= 133 5
imp 706 89
all 707
imp 708 89
* 173 132
s 710
= 7 711
imp 712 89
all 713
imp 714 89
* 1 711
+ 716 5
= 117 717
imp 718 89
all 719
imp 720 89
imp 721 89
imp 715 722
imp 723 89
imp 605 724
imp 588 725
all 726
all 727
imp 728 89
all 729
imp 730 89
imp 709 731
imp 354 732
imp 312 733
all 734
all 735
all 736
all 737
+ 276 1
s 642
= 739 740
imp 741 89
all 742
imp 743 89
* 1 740
+ 745 117
= 17 746
imp 747 89
all 748
imp 749 89
imp 750 89
imp 744 751
imp 752 89
= 174 589
imp 754 89
all 755
imp 756 89
* 173 596
s 758
= 7 759
imp 760 89
all 761
imp 762 89
v n8
* 1 759
+ 765 5
= 764 766
imp 767 89
all 768
imp 769 89
imp 770 89
imp 763 771
imp 772 89
imp 773 407
imp 757 774
all 775
all 776
imp 777 89
imp 753 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 783 89
all 784
imp 785 89
all 786
all 787
all 788
all 789
* 173 764
s 791
= 7 792
imp 793 89
all 794
imp 795 89
v n9
* 1 792
+ 798 5
= 797 799
imp 800 89
all 801
imp 802 89
imp 803 89
imp 796 804
imp 805 89
imp 806 605
imp 588 807
all 808
all 809
= 174 117
imp 811 89
all 812
imp 813 89
= 445 717
imp 815 89
all 816
imp 817 89
imp 818 89
imp 715 819
imp 820 89
imp 821 605
imp 814 822
imp 810 823
all 824
all 825
all 826
all 827
all 828
all 829
all 830
s 589
= 7 832
imp 833 89
all 834
imp 835 89
* 637 5
+ 837 1
= 838 117
imp 839 89
imp 836 840
imp 841 89
= 739 764
imp 843 89
all 844
imp 845 89
* 764 17
+ 117 847
* 797 5
+ 848 849
* 797 1
+ 132 851
= 850 852
imp 853 89
all 854
imp 855 89
imp 856 89
all 857
imp 858 89
imp 859 89
imp 846 860
imp 861 89
imp 862 89
imp 842 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 868 89
all 869
imp 870 89
imp 871 89
all 872
imp 873 89
imp 239 874
all 875
s 764
= 7 877
imp 878 89
all 879
imp 880 89
s 596
* 882 5
+ 883 1
= 884 117
imp 885 89
imp 881 886
imp 887 89
v n10
= 739 889
imp 890 89
all 891
imp 892 89
* 889 17
+ 117 894
v n11
* 896 5
+ 895 897
* 896 1
+ 132 899
= 898 900
imp 901 89
all 902
imp 903 89
imp 904 89
all 905
imp 906 89
imp 907 89
imp 893 908
imp 909 89
imp 910 89
imp 888 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 407 919
imp 588 920
all 921
all 922
imp 923 89
all 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 876 929
all 930
all 931
all 932
all 933
+ 69 1
= 935 117
imp 936 89
imp 500 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 312 945
all 946
all 947
* 132 117
+ 949 17
* 132 5
+ 950 951
* 132 1
+ 17 953
= 952 954
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
all 961
all 962
all 963
* 276 596
s 965
= 7 966
imp 967 89
all 968
imp 969 89
* 1 966
+ 971 5
= 764 972
imp 973 89
all 974
imp 975 89
imp 976 89
imp 970 977
imp 978 89
= 1 445
= 5 132
imp 980 981
imp 980 89
imp 983 109
imp 984 89
imp 982 985
imp 986 89
imp 987 89
imp 979 988
imp 989 89
imp 990 89
all 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 239 996
all 997
* 276 797
s 999
= 7 1000
imp 1001 89
all 1002
imp 1003 89
* 1 1000
+ 1005 5
= 889 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1004 1011
imp 1012 89
= 1 596
= 5 589
imp 1014 1015
imp 1014 89
imp 1017 109
imp 1018 89
imp 1016 1019
imp 1020 89
imp 1021 89
imp 1013 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 407 1027
imp 588 1028
all 1029
all 1030
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 998 1037
all 1038
all 1039
all 1040
all 1041
all 1042
= 132 117
= 1 17
imp 1044 1045
imp 1044 89
= 1 5
imp 1047 1048
imp 1049 89
imp 1046 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
all 1055
all 1056
all 1057
all 1058
all 1037
all 1060
all 1061
all 1062
all 1063
= 118 132
imp 1065 89
all 1066
imp 1067 89
= 25 132
imp 1069 89
all 1070
imp 1071 89
= 5 17
imp 1073 89
= 5 117
imp 1075 1045
imp 1075 89
imp 1077 1048
imp 1078 89
imp 1076 1079
imp 1080 89
= 7 132
imp 1082 89
all 1083
imp 1084 89
imp 1081 1085
imp 1074 1086
imp 1072 1087
imp 1068 1088
all 1089
all 1090
all 1091
all 1092
= 17 117
imp 1094 89
= 17 132
= 1 117
imp 1096 1097
imp 1096 89
imp 1099 1045
imp 1100 89
imp 1098 1101
imp 1102 89
imp 981 1097
imp 981 89
imp 1105 1048
imp 1106 89
imp 1104 1107
imp 1108 89
imp 1109 37
imp 1103 1110
imp 1077 1111
imp 1095 1112
all 1113
all 1114
all 1115
all 1116
all 1117
= 174 637
imp 1119 89
all 1120
imp 1121 89
= 7 635
imp 1123 89
all 1124
imp 1125 89
imp 806 1126
imp 1122 1127
all 1128
all 1129
= 739 832
imp 1131 89
all 1132
imp 1133 89
= 174 832
imp 1135 89
all 1136
imp 1137 89
* 173 797
s 1139
= 7 1140
imp 1141 89
all 1142
imp 1143 89
* 1 1140
+ 1145 5
= 889 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1144 1151
imp 1152 89
imp 1153 37
imp 1013 1154
imp 1138 1155
imp 1134 1156
all 1157
all 1158
all 1159
* 276 589
s 1161
= 7 1162
imp 1163 89
all 1164
imp 1165 89
* 1 1162
+ 1167 5
= 596 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1166 1173
imp 1174 89
= 1 132
imp 1176 1075
imp 1176 89
imp 1178 109
imp 1179 89
imp 1177 1180
imp 1181 89
imp 1182 89
imp 1013 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 605 1188
imp 588 1189
all 1190
all 1191
imp 605 1085
imp 588 1193
all 1194
all 1195
= 739 589
imp 1197 89
all 1198
imp 1199 89
imp 773 37
imp 979 1201
imp 757 1202
imp 1200 1203
all 1204
all 1205
all 1206
imp 1207 89
imp 1196 1208
imp 1209 89
imp 1192 1210
imp 1175 1211
imp 1160 1212
imp 1130 1213
all 1214
all 1215
all 1216
all 1217
all 1218
all 1219
all 1220
= 7 797
imp 1222 89
all 1223
imp 1224 89
imp 407 1225
imp 588 1226
all 1227
all 1228
imp 821 37
imp 698 1230
imp 757 1231
imp 1200 1232
all 1233
all 1234
all 1235
= 118 596
imp 1237 89
all 1238
imp 1239 89
imp 1236 1240
imp 1229 1241
all 1242
all 1243
all 1244
imp 407 836
imp 1122 1246
all 1247
all 1248
imp 1138 1231
imp 1134 1250
all 1251
all 1252
all 1253
= 739 635
imp 1255 89
all 1256
imp 1257 89
imp 1254 1258
imp 1249 1259
imp 1245 1260
all 1261
all 1262
all 1263
all 1264
= 7 589
imp 1266 89
all 1267
imp 1268 89
imp 407 1269
imp 588 1270
all 1271
all 1272
imp 1236 1068
imp 1273 1274
all 1275
all 1276
all 1277
all 1278
= 636 117
imp 1280 89
all 1281
imp 1282 89
s 138
+ 1284 1
= 1285 140
imp 1286 89
all 1287
imp 1288 89
imp 113 1289
imp 1283 1290
all 1291
all 1292
all 1293
all 1294
= 70 5
imp 1296 89
all 1297
imp 1298 89
imp 197 113
imp 1299 1300
all 1301
all 1302
= 8 0
imp 1304 89
all 1305
imp 1306 89
imp 1307 196
all 1308
= 321 18
imp 1310 89
all 1311
imp 1312 89
= 321 5
imp 1314 89
all 1315
imp 1316 89
imp 1313 1317
imp 325 1318
all 1319
all 1320
all 1321
imp 1313 325
imp 1317 1323
all 1324
all 1325
all 1326
+ 17 153
+ 0 321
= 1328 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1336 1299
all 1337
all 1338
+ 17 132
* 445 5
+ 1340 1341
+ 17 117
* 445 1
+ 1343 1344
= 1342 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
+ 132 1341
+ 117 1344
= 1353 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1352 1361
all 1362
all 1363
all 1364
all 1365
+ 117 951
= 1367 954
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
+ 17 951
+ 117 953
= 1375 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1374 1383
all 1384
all 1385
all 1386
imp 1361 1352
all 1388
all 1389
all 1390
all 1391
imp 1299 1336
all 1393
all 1394
+ 117 17
+ 1396 953
= 1367 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1404 1317
imp 1317 1404
imp 1406 89
imp 1405 1407
imp 1408 89
all 1409
all 1410
all 1411
+ 1343 1
= 1413 5
imp 1414 89
all 1415
imp 1416 89
imp 191 1417
imp 1374 1418
all 1419
all 1420
all 1421
+ 117 1341
+ 17 1344
= 1423 1424
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
= 1353 1424
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1431 1438
imp 1361 1439
all 1440
all 1441
all 1442
all 1443
+ 17 69
+ 0 70
= 1445 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
all 1453
* 1 1
+ 247 1455
= 132 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
* 117 117
* 17 17
+ 1465 1466
+ 1467 951
+ 0 953
= 1468 1469
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
s 1466
+ 1477 1
= 1478 117
imp 1479 89
all 1480
imp 1481 89
= 249 117
imp 1483 89
all 1484
imp 1485 89
= 1456 0
imp 1486 1487
imp 1482 1488
imp 1476 1489
imp 1464 1490
all 1491
all 1492
all 1493
+ 138 1341
+ 1396 1344
= 1495 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1361 1503
all 1504
all 1505
all 1506
all 1507
* 589 5
+ 445 1509
* 589 1
+ 132 1511
= 1510 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
+ 117 1509
+ 17 1511
= 1520 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
+ 445 117
+ 1529 1509
+ 138 1511
= 1530 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1528 1538
imp 1519 1539
all 1540
all 1541
all 1542
all 1543
all 1544
+ 17 321
= 1328 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
all 1553
all 1554
+ 151 1341
+ 429 1344
= 1556 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1361 1564
all 1565
all 1566
all 1567
all 1568
* 132 132
+ 1570 51
+ 1571 1341
+ 0 1344
= 1572 1573
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
+ 1465 1341
* 151 151
+ 1582 1344
= 1581 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
+ 1467 1341
= 1591 1573
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1590 1598
imp 1580 1599
all 1600
all 1601
all 1602
all 1603
+ 117 151
+ 1605 1341
= 1606 1573
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 1598
imp 1580 1614
all 1615
all 1616
all 1617
all 1618
* 764 764
+ 1620 51
+ 1621 849
+ 0 851
= 1622 1623
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
* 764 589
+ 596 1631
+ 1632 849
* 764 132
+ 445 1634
+ 1635 851
= 1633 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
= 552 117
= 133 17
+ 1467 849
= 1646 1623
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1645 1653
imp 1644 1654
imp 1643 1655
imp 1630 1656
all 1657
all 1658
all 1659
all 1660
all 1661
all 1662
all 1663
all 1664
= 140 445
imp 1069 1653
imp 1666 1667
imp 1643 1668
imp 1630 1669
all 1670
all 1671
all 1672
all 1673
all 1674
all 1675
all 1676
all 1677
= 8 247
imp 1679 89
all 1680
imp 1681 89
all 1682
= 5 0
imp 1684 197
imp 1685 89
imp 1487 1686
all 1687
all 1688
* 17 132
+ 1690 1341
* 17 117
+ 1692 1344
= 1691 1693
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1361 1700
all 1701
all 1702
all 1703
all 1704
* 445 117
+ 1706 1509
+ 151 1511
= 1707 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1528 1715
imp 1519 1716
all 1717
all 1718
all 1719
all 1720
all 1721
+ 151 1344
= 1423 1723
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 1598
imp 1580 1731
all 1732
all 1733
all 1734
all 1735
imp 1644 1667
imp 1643 1737
imp 1630 1738
all 1739
all 1740
all 1741
all 1742
all 1743
all 1744
all 1745
all 1746
imp 1666 1654
imp 1643 1748
imp 1630 1749
all 1750
all 1751
all 1752
all 1753
all 1754
all 1755
all 1756
all 1757
* 596 596
+ 1759 51
* 764 5
+ 1760 1761
* 764 1
+ 0 1763
= 1762 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
= 764 1456
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
* 445 445
s 1780
+ 1781 1
= 1782 596
imp 1783 89
all 1784
imp 1785 89
= 739 637
imp 1787 89
all 1788
imp 1789 89
= 7 637
imp 1791 89
all 1792
imp 1793 89
* 596 132
+ 445 1795
+ 1796 1761
* 596 17
+ 117 1798
+ 1799 1763
= 1797 1800
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
= 117 5
= 17 1
imp 1809 89
imp 1808 1810
imp 1811 89
imp 1807 1812
imp 1794 1813
imp 1122 1814
imp 1790 1815
imp 641 1816
imp 1786 1817
imp 1779 1818
imp 1771 1819
all 1820
all 1821
all 1822
all 1823
all 1824
all 1825
all 1826
+ 1465 51
+ 1828 951
= 1829 1469
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
= 256 117
imp 1837 89
all 1838
imp 1839 89
= 739 250
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
imp 1840 1845
imp 1846 89
imp 1464 89
imp 1847 1848
imp 1836 1849
imp 570 1850
all 1851
all 1852
all 1853
imp 1847 89
all 1855
hyp
spec 298 5 1857
= 256 132
imp 1859 89
all 1860
imp 1861 89
= 636 250
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1862 1867
imp 1868 89
= 445 1456
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
imp 1877 89
imp 1869 1878
imp 1580 1879
imp 440 1880
= 227 445
imp 1882 89
all 1883
imp 1884 89
+ 1828 1509
+ 0 1511
= 1886 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
= 256 445
imp 1895 89
all 1896
imp 1897 89
+ 637 1
= 1899 250
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1898 1904
imp 1905 89
= 589 1456
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
imp 1914 89
imp 1906 1915
imp 1894 1916
imp 1885 1917
all 1918
spec 1853 17 1857
spec 1919 5 1920
spec 1881 1 1921
mp 570 1922 1857
mp 1836 1923 1857
mp 1847 1924 1857
mp 1464 1925 1857
mp 89 1857 1926
intro 1927
gen 1928
mp 1856 1858 1929
intro 1930
dne 1931
intro 1932
dne 1933
intro 1934
intro 1935
gen 1936
gen 1937
intro 1938
* 637 637
= 174 1940
imp 1941 89
all 1942
imp 1943 89
= 7 882
imp 1945 89
all 1946
imp 1947 89
* 832 5
+ 1949 1
= 1950 117
imp 1951 89
imp 1948 1952
imp 1953 89
= 739 797
imp 1955 89
all 1956
imp 1957 89
* 797 17
+ 117 1959
* 889 5
+ 1960 1961
* 889 1
+ 132 1963
= 1962 1964
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1958 1972
imp 1973 89
imp 1974 89
imp 1954 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 407 1983
imp 1944 1984
all 1985
all 1986
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
* 173 173
= 7 1993
imp 1994 89
all 1995
imp 1996 89
+ 642 1
= 1998 117
imp 1999 89
imp 1794 2000
imp 2001 89
= 739 596
imp 2003 89
all 2004
imp 2005 89
+ 1799 1761
+ 132 1763
= 2007 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 2006 2016
imp 2017 89
imp 2018 89
imp 2002 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 1997 2030
all 2031
* 198 198
imp 842 1975
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 239 2044
all 2045
= 739 896
imp 2047 89
all 2048
imp 2049 89
* 896 17
+ 117 2051
v n12
* 2053 5
+ 2052 2054
* 2053 1
+ 132 2056
= 2055 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 2050 2065
imp 2066 89
imp 2067 89
imp 888 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 407 2076
imp 588 2077
all 2078
all 2079
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2046 2086
all 2087
+ 848 897
= 2089 900
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 893 2097
imp 2098 89
imp 2099 89
imp 842 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 239 2111
all 2112
= 739 2053
imp 2114 89
all 2115
imp 2116 89
v n13
* 2118 5
+ 895 2119
* 2118 1
+ 132 2121
= 2120 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
imp 2117 2130
imp 2131 89
imp 2132 89
imp 888 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 407 2141
imp 588 2142
all 2143
all 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2113 2151
all 2152
all 2153
spec 933 17 1857
spec 2154 5 2155
spec 2088 1 2156
spec 930 2033 2157
* 276 5
+ 2159 1
= 2160 17
imp 2161 89
imp 1126 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
= 227 173
imp 2170 89
all 2171
imp 2172 89
spec 947 1 1857
spec 946 6 2174
spec 303 5 1857
mp 2173 2175 2176
= 838 132
imp 2178 89
imp 836 2179
imp 2180 89
imp 2181 863
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
= 1950 445
imp 2193 89
imp 1948 2194
imp 2195 89
imp 2196 1975
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
= 7 764
imp 2208 89
all 2209
imp 2210 89
* 596 5
+ 2212 1
* 589 17
+ 117 2214
= 2213 2215
imp 2216 89
imp 2211 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
= 227 589
imp 2225 89
all 2226
imp 2227 89
* 596 117
+ 132 2229
= 935 2230
imp 2231 89
imp 500 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 312 2240
+ 5 953
spec 947 2242 1857
spec 2241 445 2243
mp 2228 2244 1857
= 884 589
imp 2246 89
imp 881 2247
imp 2248 89
imp 2249 911
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
s 797
= 7 2261
imp 2262 89
all 2263
imp 2264 89
* 877 5
+ 2266 1
= 2267 596
imp 2268 89
imp 2265 2269
imp 2270 89
imp 2271 2068
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
spec 2280 1 1857
* 832 132
+ 2284 1
= 2285 445
imp 2286 89
imp 1948 2287
imp 2288 89
= 174 797
imp 2290 89
all 2291
imp 2292 89
+ 589 1959
+ 2294 1961
+ 117 1963
= 2295 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 2293 2304
imp 2305 89
imp 2306 89
imp 2289 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
spec 2255 117 1857
* 637 117
+ 2314 17
= 2315 132
imp 2316 89
imp 1134 2317
imp 2318 89
+ 1635 849
+ 17 851
= 2320 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2211 2329
imp 2330 89
imp 2331 89
imp 2319 2332
imp 2333 89
spec 2310 17 1857
mp 2319 1857 1857
mp 2211 1857 1857
intro 2337
intro 2338
mp 2218 1857 2339
intro 2340
dne 2341
mp 2211 1857 2342
+ 17 1961
= 2344 2296
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
mp 2216 1857 1857
intro 2352
intro 2353
mp 2218 1857 2354
intro 2355
dne 2356
* 889 132
+ 2358 17
+ 2359 1961
+ 17 1963
= 2360 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
* 896 117
+ 2369 17
+ 2370 897
+ 17 899
= 2371 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
all 2379
spec 963 596 1857
spec 2380 5 2381
spec 2368 1 2382
subst 2351 2213 2215 2357 2383
mp 2328 2343 2384
intro 2385
mp 2331 2336 2386
intro 2387
mp 2334 2335 2388
intro 2389
mp 2312 2313 2390
intro 2391
mp 2257 2283 2392
intro 2393
mp 2282 1857 2394
intro 2395
gen 2396
mp 2221 1857 2397
intro 2398
dne 2399
mp 2260 1857 2400
intro 2401
gen 2402
mp 2224 2245 2403
intro 2404
dne 2405
mp 2207 1857 2406
intro 2407
gen 2408
mp 2166 1857 2409
intro 2410
dne 2411
mp 2192 1857 2412
intro 2413
gen 2414
mp 2169 2177 2415
intro 2416
dne 2417
intro 2418
gen 2419
mp 2032 2158 2420
= 1899 445
imp 2422 89
all 2423
imp 2424 89
spec 186 132 1857
* 276 276
+ 2427 1
= 2428 445
imp 2429 89
all 2430
imp 2431 89
= 1899 2427
imp 2433 89
all 2434
imp 2435 89
+ 832 1
* 635 635
= 2437 2438
imp 2439 89
all 2440
imp 2441 89
+ 2438 1
= 2443 5
imp 2444 89
all 2445
imp 2446 89
= 2437 5
imp 2448 89
all 2449
imp 2450 89
imp 2447 2451
imp 2442 2452
+ 882 1
= 2454 17
imp 2455 89
all 2456
imp 2457 89
= 2454 5
imp 2459 89
all 2460
imp 2461 89
imp 113 2462
imp 2458 2463
all 2464
spec 130 635 1857
spec 2465 1993 2466
spec 2453 132 2467
+ 1465 1
= 2469 445
imp 2470 89
all 2471
imp 2472 89
imp 2436 89
imp 2473 2474
mp 2436 1857 1857
intro 2476
intro 2477
mp 2475 1857 2478
intro 2479
dne 2480
mp 2436 2468 2481
* 832 832
= 739 2483
imp 2484 89
all 2485
imp 2486 89
= 174 2483
imp 2488 89
all 2489
imp 2490 89
imp 2491 1231
imp 2487 2492
all 2493
all 2494
all 2495
= 7 596
imp 2497 89
all 2498
imp 2499 89
imp 407 2500
imp 1944 2501
all 2502
all 2503
= 445 400
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 389 2509
imp 2510 89
imp 2511 2211
imp 2491 2512
all 2513
all 2514
* 882 882
= 739 2516
imp 2517 89
all 2518
imp 2519 89
= 174 2516
imp 2521 89
all 2522
imp 2523 89
= 589 691
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 690 2529
imp 2530 89
= 589 717
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 715 2536
imp 2537 89
imp 2538 37
imp 2531 2539
imp 2524 2540
imp 2520 2541
all 2542
all 2543
all 2544
= 2443 589
imp 2546 89
all 2547
imp 2548 89
imp 2545 2549
imp 2515 2550
imp 2524 1226
all 2552
all 2553
* 877 877
= 739 2555
imp 2556 89
all 2557
imp 2558 89
= 174 2555
imp 2560 89
all 2561
imp 2562 89
imp 2563 1231
imp 2559 2564
all 2565
all 2566
all 2567
+ 1940 1
= 2569 596
imp 2570 89
all 2571
imp 2572 89
imp 2568 2573
imp 2554 2574
all 2575
= 7 889
imp 2577 89
all 2578
imp 2579 89
imp 407 2580
imp 588 2581
all 2582
all 2583
= 118 764
imp 2585 89
all 2586
imp 2587 89
imp 1236 2588
imp 2584 2589
all 2590
all 2591
spec 1278 132 1857
spec 2592 1993 2593
spec 2576 5 2594
spec 2551 1 2595
= 884 132
imp 2597 89
imp 881 2598
imp 2599 89
imp 2600 911
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 698 2608
imp 2487 2609
= 7 458
imp 2611 89
all 2612
imp 2613 89
* 1 458
+ 2615 5
= 589 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2614 2621
imp 2622 89
= 2267 117
imp 2624 89
imp 2265 2625
imp 2626 89
imp 2627 2068
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2623 2635
imp 2524 2636
all 2637
spec 2638 5 1857
spec 2610 1 2639
mp 1944 2640 1857
mp 407 2641 1857
= 174 764
imp 2643 89
all 2644
imp 2645 89
intro 1857
mp 1971 1857 1857
intro 2648
intro 2649
mp 1973 1857 2650
intro 2651
dne 2652
mp 1971 2647 2653
intro 2654
mp 1958 1857 1857
intro 2656
intro 2657
mp 1973 1857 2658
intro 2659
dne 2660
mp 1958 2655 2661
intro 2662
mp 1974 1857 1857
intro 2664
intro 2665
mp 1976 1857 2666
intro 2667
dne 2668
mp 1974 2663 2669
intro 2670
mp 1954 1857 1857
intro 2672
intro 2673
mp 1976 1857 2674
intro 2675
dne 2676
mp 1954 2671 2677
intro 2678
mp 1977 2679 1857
mp 1958 1857 2680
intro 2681
gen 2682
mp 1979 1857 2683
intro 2684
dne 2685
mp 2646 1857 2686
intro 2687
gen 2688
mp 1982 2642 2689
intro 2690
dne 2691
intro 2692
intro 2693
gen 2694
gen 2695
mp 2504 2596 2696
= 636 2516
imp 2698 89
all 2699
imp 2700 89
* 635 445
s 2702
= 7 2703
imp 2704 89
all 2705
imp 2706 89
* 1 2703
+ 2708 5
= 589 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2707 2714
imp 2715 89
= 2267 445
imp 2717 89
imp 2265 2718
imp 2719 89
imp 2720 2068
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2716 2728
imp 2701 2729
s 889
= 7 2731
imp 2732 89
all 2733
imp 2734 89
* 2261 5
+ 2736 1
= 2737 117
imp 2738 89
imp 2735 2739
imp 2740 89
* 2053 17
+ 117 2742
+ 2743 2119
= 2744 2122
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
imp 2117 2752
imp 2753 89
imp 2754 89
imp 2741 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 605 2763
imp 2563 2764
all 2765
spec 2766 17 1857
spec 2730 1 2767
mp 2487 2768 1857
mp 698 2769 1857
= 117 17
= 2737 445
imp 2772 89
imp 2735 2773
imp 2774 89
= 1899 2053
imp 2776 89
all 2777
imp 2778 89
+ 589 2121
= 2744 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2779 2788
imp 2789 89
imp 2790 89
imp 2775 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
* 635 589
s 2799
= 739 2800
imp 2801 89
all 2802
imp 2803 89
* 1 2800
+ 2805 117
= 596 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 2804 2811
imp 2812 89
= 636 2555
imp 2814 89
all 2815
imp 2816 89
* 2261 2261
= 1899 2818
imp 2819 89
all 2820
imp 2821 89
* 637 596
s 2823
= 7 2824
imp 2825 89
all 2826
imp 2827 89
* 1 2824
+ 2829 5
= 764 2830
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
imp 2828 2835
imp 2836 89
s 896
= 7 2838
imp 2839 89
all 2840
imp 2841 89
* 2731 5
+ 2843 1
= 2844 589
imp 2845 89
imp 2842 2846
imp 2847 89
= 739 2118
imp 2849 89
all 2850
imp 2851 89
* 2118 17
+ 117 2853
v n14
* 2855 5
+ 2854 2856
* 2855 1
+ 132 2858
= 2857 2859
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 2852 2867
imp 2868 89
imp 2869 89
imp 2848 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2837 2878
imp 2822 2879
* 2731 2731
= 174 2881
imp 2882 89
all 2883
imp 2884 89
s 2053
= 7 2886
imp 2887 89
all 2888
imp 2889 89
* 2838 5
+ 2891 1
= 2892 117
imp 2893 89
imp 2890 2894
imp 2895 89
= 739 2855
imp 2897 89
all 2898
imp 2899 89
* 2855 17
+ 117 2901
v n15
* 2903 5
+ 2902 2904
* 2903 1
+ 132 2906
= 2905 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2900 2915
imp 2916 89
imp 2917 89
imp 2896 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 806 2926
imp 2885 2927
all 2928
spec 2929 117 1857
spec 2880 17 2930
mp 2817 2931 1857
mp 2813 2932 1857
= 445 132
= 589 445
= 596 1
* 2261 117
+ 2937 17
* 2731 132
+ 2939 117
= 2940 1
mp 2772 1857 1857
intro 2942
intro 2943
mp 2774 1857 2944
intro 2945
dne 2946
* 2731 1
+ 2948 117
* 2731 17
+ 2950 5
= 2949 2951
refl 117
law 2953
subst 1176 117 5 1857 2954
+ 2950 1
= 2956 2951
refl 17
law 2958
subst 1097 17 1 1857 2959
refl 2737
law 2961
subst 2957 1 17 2960 2962
subst 2952 5 117 2955 2963
subst 2941 2737 445 2947 2964
= 1 2940
= 739 2731
imp 2967 89
all 2968
imp 2969 89
= 2938 589
imp 2971 89
imp 2970 2972
mp 2971 1857 1857
intro 2974
intro 2975
mp 2973 1857 2976
intro 2977
dne 2978
refl 2938
law 2980
subst 2966 2938 589 2979 2981
subst 2936 2938 445 2965 2982
intro 2983
mp 1809 1857 1857
intro 2985
intro 2986
mp 1811 1857 2987
intro 2988
dne 2989
mp 1809 2984 2990
intro 2991
mp 1808 1857 1857
intro 2993
intro 2994
mp 1811 1857 2995
intro 2996
dne 2997
mp 1808 2992 2998
intro 2999
* 2053 132
+ 445 3001
+ 3002 2119
+ 2743 2121
= 3003 3004
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
= 174 2731
imp 3012 89
all 3013
imp 3014 89
= 636 2731
imp 3016 89
all 3017
imp 3018 89
* 889 889
s 3020
+ 3021 1
= 3022 2053
imp 3023 89
all 3024
imp 3025 89
= 2118 1456
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
* 2053 2053
+ 3035 51
+ 3036 2119
+ 0 2121
= 3037 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
* 2118 2118
+ 3046 51
+ 3047 2856
+ 0 2858
= 3048 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
= 2855 1456
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
* 896 896
s 3065
+ 3066 1
= 3067 2118
imp 3068 89
all 3069
imp 3070 89
= 1899 2838
imp 3072 89
all 3073
imp 3074 89
= 636 2838
imp 3076 89
all 3077
imp 3078 89
= 739 2838
imp 3080 89
all 3081
imp 3082 89
* 2118 445
+ 589 3084
+ 3085 2856
+ 132 2853
+ 3087 2858
= 3086 3088
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
= 132 17
= 117 1
imp 3097 89
imp 3096 3098
imp 3099 89
imp 3095 3100
imp 2842 3101
imp 3083 3102
imp 3079 3103
imp 3075 3104
imp 3071 3105
imp 3064 3106
imp 3056 3107
* 2855 2855
+ 3109 51
+ 3110 2904
+ 0 2906
= 3111 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
= 2903 1456
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
s 3035
+ 3128 1
= 3129 2855
imp 3130 89
all 3131
imp 3132 89
= 2437 2886
imp 3134 89
all 3135
imp 3136 89
= 1899 2886
imp 3138 89
all 3139
imp 3140 89
= 174 2886
imp 3142 89
all 3143
imp 3144 89
* 2855 589
+ 596 3146
+ 3147 2904
+ 2902 2906
= 3148 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
= 445 5
= 132 1
imp 3158 89
imp 3157 3159
imp 3160 89
imp 3156 3161
imp 2890 3162
imp 3145 3163
imp 3141 3164
imp 3137 3165
imp 3133 3166
imp 3127 3167
imp 3119 3168
all 3169
* 2903 2903
+ 3171 51
v n16
* 3173 5
+ 3172 3174
* 3173 1
+ 0 3176
= 3175 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
= 3173 1456
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
s 3046
+ 3193 1
= 3194 2903
imp 3195 89
all 3196
imp 3197 89
s 2118
= 2454 3199
imp 3200 89
all 3201
imp 3202 89
= 739 3199
imp 3204 89
all 3205
imp 3206 89
= 174 3199
imp 3208 89
all 3209
imp 3210 89
= 7 3199
imp 3212 89
all 3213
imp 3214 89
* 2903 132
+ 764 3216
+ 3217 3174
* 2903 17
+ 117 3219
+ 3220 3176
= 3218 3221
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
= 589 5
imp 3229 1810
imp 3230 89
imp 3228 3231
imp 3215 3232
imp 3211 3233
imp 3207 3234
imp 3203 3235
imp 3198 3236
imp 3192 3237
imp 3184 3238
all 3239
all 3240
* 3173 3173
+ 3242 51
v n17
* 3244 5
+ 3243 3245
* 3244 1
+ 0 3247
= 3246 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
= 3244 1456
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
s 3109
+ 3264 1
= 3265 3173
imp 3266 89
all 3267
imp 3268 89
s 2855
= 636 3270
imp 3271 89
all 3272
imp 3273 89
= 739 3270
imp 3275 89
all 3276
imp 3277 89
= 174 3270
imp 3279 89
all 3280
imp 3281 89
= 7 3270
imp 3283 89
all 3284
imp 3285 89
* 3173 132
+ 445 3287
+ 3288 3245
* 3173 17
+ 117 3290
+ 3291 3247
= 3289 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 1812
imp 3286 3300
imp 3282 3301
imp 3278 3302
imp 3274 3303
imp 3269 3304
imp 3263 3305
imp 3255 3306
all 3307
all 3308
all 3309
* 3244 3244
+ 3311 51
v n18
* 3313 5
+ 3312 3314
* 3313 1
+ 0 3316
= 3315 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
= 3313 1456
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
= 1782 3244
imp 3333 89
all 3334
imp 3335 89
* 3244 132
+ 445 3337
+ 3338 3314
* 3244 17
+ 117 3340
+ 3341 3316
= 3339 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3349 1812
imp 1794 3350
imp 1122 3351
imp 1790 3352
imp 641 3353
imp 3336 3354
imp 3332 3355
imp 3324 3356
all 3357
all 3358
all 3359
all 3360
v n19
* 3362 5
+ 1760 3363
* 3362 1
+ 0 3365
= 3364 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
= 3362 1456
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
= 1782 3313
imp 3382 89
all 3383
imp 3384 89
+ 1796 3363
+ 1799 3365
= 3386 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 1812
imp 1794 3395
imp 1122 3396
imp 1790 3397
imp 641 3398
imp 3385 3399
imp 3381 3400
imp 3373 3401
all 3402
all 3403
all 3404
all 3405
all 3406
spec 1826 896 1857
spec 3407 889 3408
spec 3361 797 3409
spec 3310 117 3410
spec 3241 17 3411
spec 3170 5 3412
spec 3108 1 3413
mp 3045 3414 1857
mp 3034 3415 1857
mp 3026 3416 1857
+ 2731 1
= 3418 132
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
+ 2838 1
= 3424 5
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3429 2842
spec 241 2261 1857
spec 3430 117 3431
= 2454 596
imp 3433 89
all 3434
imp 3435 89
spec 186 589 1857
+ 2881 1
= 3438 596
imp 3439 89
all 3440
imp 3441 89
= 2454 2881
imp 3443 89
all 3444
imp 3445 89
+ 877 1
* 2838 2838
= 3447 3448
imp 3449 89
all 3450
imp 3451 89
+ 3448 1
= 3453 5
imp 3454 89
all 3455
imp 3456 89
= 3447 5
imp 3458 89
all 3459
imp 3460 89
imp 3457 3461
imp 3452 3462
+ 2261 1
= 3464 17
imp 3465 89
all 3466
imp 3467 89
= 3464 5
imp 3469 89
all 3470
imp 3471 89
imp 113 3472
imp 3468 3473
all 3474
spec 130 832 1857
spec 3475 2818 3476
spec 3463 589 3477
mp 3446 3478 1857
+ 2939 1
= 3480 596
imp 3481 89
all 3482
imp 3483 89
= 3438 2939
imp 3485 89
all 3486
imp 3487 89
* 2838 445
= 3453 3489
imp 3490 89
all 3491
imp 3492 89
+ 3489 1
= 3494 5
imp 3495 89
all 3496
imp 3497 89
imp 3498 3457
imp 3493 3499
* 2886 2886
+ 3501 1
= 3502 17
imp 3503 89
all 3504
imp 3505 89
= 3502 5
imp 3507 89
all 3508
imp 3509 89
imp 113 3510
imp 3506 3511
all 3512
spec 130 2818 1857
spec 3513 2937 3514
spec 3500 589 3515
= 3418 2731
imp 3517 89
all 3518
imp 3519 89
= 3424 2838
imp 3521 89
all 3522
imp 3523 89
= 3453 2891
imp 3525 89
all 3526
imp 3527 89
imp 3428 3528
imp 3524 3529
+ 2886 1
= 3531 2886
imp 3532 89
all 3533
imp 3534 89
* 2886 17
+ 3536 1
* 2886 5
= 3537 3538
imp 3539 89
all 3540
imp 3541 89
imp 113 3542
imp 3535 3543
all 3544
+ 3199 1
= 3546 117
imp 3547 89
all 3548
imp 3549 89
* 3199 17
+ 3551 1
= 3552 153
imp 3553 89
all 3554
imp 3555 89
imp 113 3556
imp 3550 3557
all 3558
all 3559
spec 162 2261 1857
spec 3560 2261 3561
spec 3545 2261 3562
spec 3530 117 3563
spec 97 2261 1857
mp 3520 3564 3565
mp 3422 3566 1857
mp 3488 3516 3567
spec 3482 17 1857
mp 2971 3569 2979
intro 3570
mp 3484 3568 3571
mp 3442 3479 3572
mp 3436 3437 3573
intro 3574
mp 3423 3432 3575
mp 3019 3417 3576
mp 2970 1857 1857
intro 3578
intro 3579
mp 2973 1857 3580
intro 3581
dne 3582
mp 2970 3577 3583
= 3418 17
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
spec 3430 5 3431
= 2437 589
imp 3591 89
all 3592
imp 3593 89
spec 186 445 1857
= 3438 589
imp 3596 89
all 3597
imp 3598 89
= 2437 2881
imp 3600 89
all 3601
imp 3602 89
= 2454 3448
imp 3604 89
all 3605
imp 3606 89
imp 3457 2462
imp 3607 3608
= 3447 17
imp 3610 89
all 3611
imp 3612 89
imp 113 3461
imp 3613 3614
all 3615
spec 130 637 1857
spec 3616 2818 3617
spec 3609 445 3618
mp 3603 3619 1857
= 2956 589
imp 3621 89
all 3622
imp 3623 89
= 3438 2950
imp 3625 89
all 3626
imp 3627 89
* 2838 117
= 3453 3629
imp 3630 89
all 3631
imp 3632 89
+ 3629 1
= 3634 5
imp 3635 89
all 3636
imp 3637 89
imp 3638 3457
imp 3633 3639
spec 3513 2736 3514
spec 3640 445 3641
spec 3530 5 3563
mp 3520 3643 3565
mp 3588 3644 1857
mp 3628 3642 3645
spec 3622 1 1857
mp 2772 3647 2947
intro 3648
mp 3624 3646 3649
mp 3599 3620 3650
mp 3594 3595 3651
intro 3652
mp 3589 3590 3653
mp 3015 3584 3654
mp 2735 1857 1857
intro 3656
intro 3657
mp 2774 1857 3658
intro 3659
dne 3660
mp 2735 3655 3661
+ 589 2119
= 3663 3004
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
= 3003 2780
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
+ 596 2858
= 3086 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
+ 596 2856
+ 17 2858
= 3686 3687
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
= 3086 3687
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3694 3701
imp 3685 3702
+ 5 1963
+ 117 2906
= 3148 3705
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
+ 117 2904
+ 17 2906
= 3713 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
= 3148 3714
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3721 3728
imp 3712 3729
all 3730
+ 132 3174
+ 117 3176
= 3732 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
+ 117 3174
+ 17 3176
= 3741 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
= 3732 3742
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3749 3756
imp 3740 3757
all 3758
all 3759
spec 1443 896 1857
spec 3760 895 3761
spec 3731 132 3762
spec 3703 3704 3763
mp 3677 3764 1857
* 2118 117
+ 132 3766
+ 3767 2856
= 3768 3687
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
+ 17 2856
+ 3767 2858
= 3776 3777
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3775 3784
+ 17 2904
= 3786 3705
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3721 3793
all 3794
spec 1386 896 1857
spec 3795 3704 3796
spec 3785 132 3797
mp 2787 3798 1857
mp 3670 3765 3799
mp 3011 3662 3800
mp 1812 3000 3801
intro 3802
mp 2787 1857 1857
intro 3804
intro 3805
mp 2789 1857 3806
intro 3807
dne 3808
mp 2787 3803 3809
intro 3810
mp 2779 1857 1857
intro 3812
intro 3813
mp 2789 1857 3814
intro 3815
dne 3816
mp 2779 3811 3817
intro 3818
mp 2790 1857 1857
intro 3820
intro 3821
mp 2792 1857 3822
intro 3823
dne 3824
mp 2790 3819 3825
intro 3826
mp 2775 1857 1857
intro 3828
intro 3829
mp 2792 1857 3830
intro 3831
dne 3832
mp 2775 3827 3833
intro 3834
mp 2793 3835 1857
mp 2935 1857 3836
intro 3837
gen 3838
mp 2795 1857 3839
intro 3840
dne 3841
mp 2934 1857 3842
intro 3843
gen 3844
mp 2798 2933 3845
intro 3846
dne 3847
intro 3848
mp 907 1857 1857
intro 3850
intro 3851
mp 909 1857 3852
intro 3853
dne 3854
mp 907 3849 3855
intro 3856
mp 893 1857 1857
intro 3858
intro 3859
mp 909 1857 3860
intro 3861
dne 3862
mp 893 3857 3863
intro 3864
mp 910 1857 1857
intro 3866
intro 3867
mp 2601 1857 3868
intro 3869
dne 3870
mp 910 3865 3871
intro 3872
mp 2600 1857 1857
intro 3874
intro 3875
mp 2601 1857 3876
intro 3877
dne 3878
mp 2600 3873 3879
intro 3880
mp 2602 3881 1857
mp 1044 1857 3882
intro 3883
gen 3884
mp 2604 1857 3885
intro 3886
dne 3887
mp 2771 1857 3888
intro 3889
gen 3890
mp 2607 2770 3891
intro 3892
dne 3893
intro 3894
intro 3895
intro 3896
intro 3897
gen 3898
gen 3899
gen 3900
mp 2496 2697 3901
mp 2432 2482 3902
mp 2425 2426 3903
mp 89 1857 3904
intro 3905
gen 3906
mp 1989 1857 3907
intro 3908
dne 3909
mp 89 1857 3910
intro 3911
gen 3912
mp 1992 2421 3913
intro 3914
dne 3915
intro 3916
= 1455 17
imp 3918 89
+ 1466 1
= 3920 5
imp 3921 89
all 3922
imp 3923 89
= 247 1
imp 3925 89
= 1478 5
imp 3927 89
all 3928
imp 3929 89
imp 3926 3930
imp 3924 3931
spec 215 1455 1857
spec 3932 17 3933
mp 1840 1857 1857
intro 3935
intro 3936
mp 1846 1857 3937
intro 3938
dne 3939
mp 1840 3934 3940
= 117 1456
imp 3942 89
all 3943
imp 3944 89
spec 1461 1 1857
+ 1455 221
= 17 3947
spec 3943 0 1857
+ 247 221
= 1 3950
= 3950 1
+ 1455 0
add0 1455
law 3954
= 3950 256
mul0 0
law 3957
refl 3947
law 3959
subst 3956 221 0 3958 3960
subst 3952 3953 1455 3955 3961
subst 3951 3947 1455 3962 3960
= 1 247
refl 1455
law 3965
subst 3964 1455 17 1857 3966
subst 3097 1455 3947 3963 3967
mp 3948 3949 3968
intro 3969
mp 3945 3946 3970
intro 3971
mp 1463 1857 3972
intro 3973
mp 3919 3941 3974
mp 1486 3917 3975
intro 3976
intro 3977
intro 3978
intro 3979
gen 3980
gen 3981
gen 3982
mp 1854 1939 3983
intro 3984
imp 1645 89
all 3986
imp 3987 89
imp 3988 89
+ 445 1
= 3990 5
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
= 8 445
imp 3996 89
all 3997
imp 3998 89
imp 3995 3999
spec 211 117 1857
spec 4000 5 4001
mp 3989 4002 1857
imp 1808 89
imp 3096 4004
imp 4005 89
= 445 117
imp 3096 89
imp 4007 4008
imp 4009 89
= 25 596
imp 4011 89
all 4012
imp 4013 89
= 8 596
imp 4015 89
all 4016
imp 4017 89
= 132 133
refl 5
law 4020
subst 1045 5 0 1857 4021
+ 132 0
= 1 4023
+ 117 0
add0 117
law 4026
refl 4025
law 4028
subst 4024 4025 117 4027 4029
subst 4019 0 5 4022 4030
subst 3158 140 445 1857 4031
subst 1176 117 445 4032 2954
mp 4007 1857 4033
= 117 118
refl 1
law 4036
subst 1048 1 0 1857 4037
= 1 4025
+ 17 0
add0 17
law 4041
refl 4040
law 4043
subst 4039 4040 17 4042 4044
subst 4035 0 1 4038 4045
subst 3097 25 132 1857 4046
subst 1097 17 132 4047 2959
mp 3096 4034 4048
intro 4049
intro 4050
mp 196 1857 1857
intro 4052
intro 4053
mp 1685 1857 4054
intro 4055
dne 4056
mp 196 4051 4057
intro 4058
mp 1684 1857 1857
intro 4060
intro 4061
mp 1685 1857 4062
intro 4063
dne 4064
mp 1684 4059 4065
intro 4066
+ 1466 1455
= 4068 0
= 17 0
imp 4070 197
imp 4071 89
imp 4069 4072
spec 1688 5 1857
spec 4073 1 4074
mp 1487 4075 1857
mp 1686 4067 4076
intro 4077
= 249 797
imp 4079 89
all 4080
imp 4081 89
= 1478 797
imp 4083 89
all 4084
imp 4085 89
+ 1467 1961
+ 0 1963
= 4087 4088
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
= 889 1456
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
= 896 1456
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
+ 1570 1466
+ 4112 897
+ 0 899
= 4113 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
s 1465
+ 4122 1
= 4123 889
imp 4124 89
all 4125
imp 4126 89
= 249 889
imp 4128 89
all 4129
imp 4130 89
imp 4131 4069
imp 4127 4132
imp 4121 4133
imp 4111 4134
= 2053 1456
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
+ 1467 2054
+ 0 2056
= 4144 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
= 1478 896
imp 4153 89
all 4154
imp 4155 89
= 249 896
imp 4157 89
all 4158
imp 4159 89
imp 4160 1487
imp 4156 4161
imp 4152 4162
imp 4143 4163
all 4164
spec 1493 764 1857
spec 4165 5 4166
spec 4135 1 4167
mp 4103 4168 1857
* 797 589
+ 596 4170
+ 4171 1961
* 797 132
+ 445 4173
+ 4174 1963
= 4172 4175
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
* 797 797
+ 4183 51
+ 4184 1961
= 4185 4088
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
+ 3020 51
+ 4193 897
= 4194 4114
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
* 889 596
+ 764 4202
+ 4203 897
* 889 445
+ 589 4205
+ 4206 899
= 4204 4207
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
= 138 589
= 118 445
imp 4216 4121
imp 4215 4217
imp 4214 4218
imp 4201 4219
+ 3065 51
+ 4221 2054
= 4222 4145
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
* 896 764
+ 797 4230
+ 4231 2054
* 896 589
+ 596 4233
+ 4234 2056
= 4232 4235
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
= 552 596
= 133 589
imp 4244 4152
imp 4243 4245
imp 4242 4246
imp 4229 4247
all 4248
* 2053 797
+ 889 4250
+ 4251 2119
+ 764 3001
+ 4253 2121
= 4252 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
+ 589 5
= 4262 764
+ 1467 2119
= 4264 3038
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4011 4271
imp 4263 4272
imp 4261 4273
imp 3045 4274
all 4275
all 4276
* 2118 889
+ 896 4278
+ 4279 2856
* 2118 132
+ 445 4281
+ 4282 2858
= 4280 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
= 140 797
= 25 764
+ 1467 2856
= 4293 3049
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4292 4300
imp 4291 4301
imp 4290 4302
imp 3056 4303
all 4304
all 4305
all 4306
+ 2053 3146
+ 4308 2904
* 2855 132
+ 445 4310
+ 4311 2906
= 4309 4312
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
= 140 889
+ 1467 2904
= 4321 3112
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 1069 4328
imp 4320 4329
imp 4319 4330
imp 3119 4331
all 4332
all 4333
all 4334
all 4335
* 2903 589
+ 596 4337
+ 4338 3174
+ 445 3216
+ 4340 3176
= 4339 4341
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
+ 1467 3174
= 4349 3177
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 1069 4356
imp 1666 4357
imp 4348 4358
imp 3184 4359
all 4360
all 4361
all 4362
all 4363
all 4364
+ 1621 3245
= 4366 3248
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
+ 1632 3245
+ 1635 3247
= 4374 4375
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
+ 1467 3245
= 4383 3248
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 1069 4390
imp 1666 4391
imp 4382 4392
imp 4373 4393
all 4394
all 4395
all 4396
all 4397
all 4398
all 4399
spec 1677 764 1857
spec 4400 596 4401
spec 4365 445 4402
spec 4336 132 4403
spec 4307 117 4404
spec 4277 17 4405
spec 4249 5 4406
spec 4220 1 4407
mp 4192 4408 1857
mp 4182 4409 1857
mp 1666 4410 1857
mp 1069 4411 1857
mp 4095 4169 4412
s 1759
+ 4414 1
= 4415 797
imp 4416 89
all 4417
imp 4418 89
= 1478 4414
imp 4420 89
all 4421
imp 4422 89
s 1620
= 4123 4424
imp 4425 89
all 4426
imp 4427 89
+ 4424 1
= 4429 5
imp 4430 89
all 4431
imp 4432 89
= 4123 5
imp 4434 89
all 4435
imp 4436 89
imp 4433 4437
imp 4428 4438
s 1570
+ 4440 1
= 4441 17
imp 4442 89
all 4443
imp 4444 89
= 4441 5
imp 4446 89
all 4447
imp 4448 89
imp 113 4449
imp 4445 4450
all 4451
* 589 589
s 4453
spec 130 248 1857
spec 4452 4454 4455
spec 4439 764 4456
= 3920 1759
imp 4458 89
all 4459
imp 4460 89
= 2469 5
imp 4462 89
all 4463
imp 4464 89
= 4123 6
imp 4466 89
all 4467
imp 4468 89
imp 4465 4469
spec 180 247 1857
spec 4470 4453 4471
= 2469 1761
imp 4473 89
all 4474
imp 4475 89
imp 126 4476
imp 2588 4477
= 133 797
imp 4479 89
all 4480
imp 4481 89
= 152 849
imp 4483 89
all 4484
imp 4485 89
imp 113 4486
imp 4482 4487
all 4488
= 3990 117
imp 4490 89
all 4491
imp 4492 89
* 445 17
+ 4494 1
= 4495 153
imp 4496 89
all 4497
imp 4498 89
imp 113 4499
imp 4493 4500
all 4501
all 4502
spec 162 5 1857
spec 4503 589 4504
spec 4489 5 4505
spec 4478 589 4506
mp 4014 4507 1857
mp 4014 4508 1857
mp 4461 4472 4509
mp 4423 4457 4510
mp 4419 4511 1857
mp 4086 4413 4512
= 249 4414
imp 4514 89
all 4515
imp 4516 89
= 1478 4424
imp 4518 89
all 4519
imp 4520 89
imp 4433 3930
imp 4521 4522
= 4123 17
imp 4524 89
all 4525
imp 4526 89
imp 113 4437
imp 4527 4528
all 4529
s 1455
spec 130 4531 1857
spec 4530 4454 4532
spec 4523 764 4533
= 256 1759
imp 4535 89
all 4536
imp 4537 89
= 1478 6
imp 4539 89
all 4540
imp 4541 89
imp 3924 4542
spec 180 1455 1857
spec 4543 4453 4544
imp 4292 89
all 4546
imp 4547 89
= 3920 1761
imp 4549 89
all 4550
imp 4551 89
imp 113 4552
imp 4548 4553
= 118 797
imp 4555 89
all 4556
imp 4557 89
+ 429 1
= 4559 849
imp 4560 89
all 4561
imp 4562 89
imp 113 4563
imp 4558 4564
all 4565
spec 162 1 1857
spec 161 589 4567
spec 4566 1 4568
spec 4554 589 4569
mp 4018 4570 1857
mp 4018 4571 1857
mp 4538 4545 4572
mp 4517 4534 4573
mp 4419 4574 1857
mp 4082 4513 4575
mp 1487 4078 4576
intro 4577
= 164 596
imp 4579 89
all 4580
imp 4581 89
= 8 140
imp 4583 89
all 4584
imp 4585 89
= 25 138
imp 4587 89
all 4588
imp 4589 89
= 139 5
imp 4591 89
all 4592
imp 4593 89
imp 4594 113
imp 4590 4595
spec 130 1 1857
spec 129 25 4597
spec 4596 589 4598
= 42 25
spec 4584 17 1857
= 1 140
+ 1 117
= 118 4603
spec 15 17 1857
spec 4604 1 4605
refl 25
law 4607
subst 4602 25 42 4606 4608
mp 4600 4601 4609
intro 4610
mp 4586 4599 4611
= 8 764
imp 4613 89
all 4614
imp 4615 89
subst 4602 25 132 1857 4608
= 1899 882
imp 4618 89
all 4619
imp 4620 89
= 2437 6
imp 4622 89
all 4623
imp 4624 89
+ 589 1
= 4626 5
imp 4627 89
all 4628
imp 4629 89
imp 4625 4630
spec 335 132 1857
spec 4631 589 4632
mp 4621 4633 1857
subst 4616 132 25 4617 4634
mp 4582 4612 4635
mp 4018 4578 4636
intro 4637
= 139 596
imp 4639 89
all 4640
imp 4641 89
= 118 1529
imp 4643 89
all 4644
imp 4645 89
+ 1529 1
= 4647 5
imp 4648 89
all 4649
imp 4650 89
imp 4651 126
imp 4646 4652
imp 113 709
imp 3988 4654
all 4655
spec 130 5 1857
spec 4656 140 4657
spec 4653 589 4658
+ 5 117
= 4660 140
spec 4588 117 1857
= 1 138
+ 1 132
= 133 4664
spec 15 117 1857
spec 4665 5 4666
refl 140
law 4668
subst 4663 140 4660 4667 4669
mp 4661 4662 4670
intro 4671
mp 4590 4659 4672
subst 4663 140 445 1857 4669
= 2437 882
imp 4675 89
all 4676
imp 4677 89
= 2454 6
imp 4679 89
all 4680
imp 4681 89
+ 596 1
= 4683 5
imp 4684 89
all 4685
imp 4686 89
imp 4682 4687
spec 335 445 1857
spec 4688 589 4689
mp 4678 4690 1857
subst 4616 445 140 4674 4691
mp 4642 4673 4692
mp 4014 4638 4693
mp 4010 1857 4694
intro 4695
gen 4696
mp 1071 4003 4697
intro 4698
dne 4699
mp 4006 1857 4700
intro 4701
gen 4702
mp 1071 4003 4703
intro 4704
dne 4705
mp 1812 1857 4706
intro 4707
= 445 1
= 445 3990
+ 445 0
= 1 4711
add0 132
law 4713
refl 4023
law 4715
subst 4712 4023 132 4714 4716
subst 4710 0 1 4038 4717
subst 4709 133 17 1857 4718
mp 3096 4034 4719
intro 4720
intro 4721
mp 196 4722 4057
intro 4723
mp 1684 4724 4065
intro 4725
mp 1686 4726 4076
intro 4727
imp 4490 4121
imp 4215 4729
imp 4214 4730
imp 4201 4731
= 4626 132
imp 4733 4152
imp 4243 4734
imp 4242 4735
imp 4229 4736
all 4737
= 4683 17
imp 4739 4271
imp 4263 4740
imp 4261 4741
imp 3045 4742
all 4743
all 4744
+ 764 1
= 4746 17
imp 4747 4300
imp 4291 4748
imp 4290 4749
imp 3056 4750
all 4751
all 4752
all 4753
imp 1645 4328
imp 4320 4755
imp 4319 4756
imp 3119 4757
all 4758
all 4759
all 4760
all 4761
imp 1645 4356
imp 1666 4763
imp 4348 4764
imp 3184 4765
all 4766
all 4767
all 4768
all 4769
all 4770
imp 1645 4390
imp 1666 4772
imp 4382 4773
imp 4373 4774
all 4775
all 4776
all 4777
all 4778
all 4779
all 4780
spec 1757 764 1857
spec 4781 596 4782
spec 4771 445 4783
spec 4762 132 4784
spec 4754 117 4785
spec 4745 17 4786
spec 4738 5 4787
spec 4732 1 4788
mp 4192 4789 1857
mp 4182 4790 1857
mp 1666 4791 1857
mp 1645 4792 1857
mp 4095 4169 4793
mp 4086 4794 4512
mp 4082 4795 4575
mp 1487 4728 4796
intro 4797
+ 552 1
= 4799 596
imp 4800 89
all 4801
imp 4802 89
= 8 552
imp 4804 89
all 4805
imp 4806 89
+ 589 17
= 25 4808
imp 4809 89
all 4810
imp 4811 89
+ 4808 1
= 4813 5
imp 4814 89
all 4815
imp 4816 89
imp 4817 113
imp 4812 4818
spec 129 133 4597
spec 4819 589 4820
= 4664 133
spec 4805 132 1857
= 1 552
+ 1 445
= 3990 4825
spec 15 132 1857
spec 4826 1 4827
refl 133
law 4829
subst 4824 133 4664 4828 4830
mp 4822 4823 4831
intro 4832
mp 4807 4821 4833
subst 4824 133 17 1857 4830
= 739 882
imp 4836 89
all 4837
imp 4838 89
= 636 6
imp 4840 89
all 4841
imp 4842 89
imp 4843 709
spec 335 17 1857
spec 4844 589 4845
mp 4839 4846 1857
subst 4616 17 133 4835 4847
mp 4803 4834 4848
mp 4018 4798 4849
intro 4850
mp 4014 4851 4693
mp 4010 1857 4852
intro 4853
gen 4854
mp 3987 1857 4855
intro 4856
dne 4857
mp 4006 1857 4858
intro 4859
gen 4860
mp 1071 4003 4861
intro 4862
dne 4863
mp 1812 1857 4864
intro 4865
mp 355 4708 4866
intro 4867
dne 4868
mp 1812 1857 4869
intro 4870
= 589 1
= 589 4626
+ 589 0
= 1 4874
add0 445
law 4876
refl 4711
law 4878
subst 4875 4711 445 4877 4879
subst 4873 0 5 4022 4880
subst 4872 552 117 1857 4881
mp 4007 1857 4882
mp 3096 4883 4048
intro 4884
intro 4885
mp 196 4886 4057
intro 4887
mp 1684 4888 4065
intro 4889
mp 1686 4890 4076
intro 4891
= 4808 132
imp 4893 4217
imp 4214 4894
imp 4201 4895
+ 596 5
= 4897 445
imp 4898 4245
imp 4242 4899
imp 4229 4900
all 4901
+ 764 5
= 4903 589
imp 4904 4272
imp 4261 4905
imp 3045 4906
all 4907
all 4908
+ 797 5
= 4910 117
imp 4911 4301
imp 4290 4912
imp 3056 4913
all 4914
all 4915
all 4916
+ 889 5
= 4918 117
imp 4919 4329
imp 4319 4920
imp 3119 4921
all 4922
all 4923
all 4924
all 4925
imp 1644 4357
imp 4348 4927
imp 3184 4928
all 4929
all 4930
all 4931
all 4932
all 4933
imp 1644 4391
imp 4382 4935
imp 4373 4936
all 4937
all 4938
all 4939
all 4940
all 4941
all 4942
spec 1746 764 1857
spec 4943 596 4944
spec 4934 445 4945
spec 4926 132 4946
spec 4917 117 4947
spec 4909 17 4948
spec 4902 5 4949
spec 4896 1 4950
mp 4192 4951 1857
mp 4182 4952 1857
mp 1644 4953 1857
mp 1069 4954 1857
mp 4095 4169 4955
mp 4086 4956 4512
mp 4082 4957 4575
mp 1487 4892 4958
intro 4959
mp 4018 4960 4636
intro 4961
= 4813 596
imp 4963 89
all 4964
imp 4965 89
+ 596 117
= 118 4967
imp 4968 89
all 4969
imp 4970 89
+ 4967 1
= 4972 5
imp 4973 89
all 4974
imp 4975 89
imp 4976 126
imp 4971 4977
spec 4656 552 4657
spec 4978 589 4979
+ 5 445
= 4981 552
spec 4810 445 1857
= 1 4808
+ 1 589
= 4626 4985
spec 15 445 1857
spec 4986 5 4987
refl 552
law 4989
subst 4984 552 4981 4988 4990
mp 4982 4983 4991
intro 4992
mp 4812 4980 4993
subst 4984 552 117 1857 4990
= 636 882
imp 4996 89
all 4997
imp 4998 89
= 1899 6
imp 5000 89
all 5001
imp 5002 89
imp 5003 3994
spec 335 117 1857
spec 5004 589 5005
mp 4999 5006 1857
subst 4616 117 552 4995 5007
mp 4966 4994 5008
mp 4014 4962 5009
mp 4010 1857 5010
intro 5011
gen 5012
mp 1071 4003 5013
intro 5014
dne 5015
mp 4006 1857 5016
intro 5017
gen 5018
mp 3987 1857 5019
intro 5020
dne 5021
mp 1812 1857 5022
intro 5023
mp 3096 4883 4719
intro 5025
intro 5026
mp 196 5027 4057
intro 5028
mp 1684 5029 4065
intro 5030
mp 1686 5031 4076
intro 5032
imp 4893 4729
imp 4214 5034
imp 4201 5035
imp 4898 4734
imp 4242 5037
imp 4229 5038
all 5039
imp 4904 4740
imp 4261 5041
imp 3045 5042
all 5043
all 5044
imp 4911 4748
imp 4290 5046
imp 3056 5047
all 5048
all 5049
all 5050
imp 4919 4755
imp 4319 5052
imp 3119 5053
all 5054
all 5055
all 5056
all 5057
imp 1644 4763
imp 4348 5059
imp 3184 5060
all 5061
all 5062
all 5063
all 5064
all 5065
imp 1644 4772
imp 4382 5067
imp 4373 5068
all 5069
all 5070
all 5071
all 5072
all 5073
all 5074
spec 1664 764 1857
spec 5075 596 5076
spec 5066 445 5077
spec 5058 132 5078
spec 5051 117 5079
spec 5045 17 5080
spec 5040 5 5081
spec 5036 1 5082
mp 4192 5083 1857
mp 4182 5084 1857
mp 1644 5085 1857
mp 1645 5086 1857
mp 4095 4169 5087
mp 4086 5088 4512
mp 4082 5089 4575
mp 1487 5033 5090
intro 5091
mp 4018 5092 4849
intro 5093
mp 4014 5094 5009
mp 4010 1857 5095
intro 5096
gen 5097
mp 3987 1857 5098
intro 5099
dne 5100
mp 4006 1857 5101
intro 5102
gen 5103
mp 3987 1857 5104
intro 5105
dne 5106
mp 1812 1857 5107
intro 5108
mp 355 5024 5109
intro 5110
dne 5111
mp 1812 1857 5112
intro 5113
mp 3989 4871 5114
intro 5115
dne 5116
intro 5117
intro 5118
intro 5119
intro 5120
intro 5121
intro 5122
intro 5123
intro 5124
gen 5125
gen 5126
gen 5127
gen 5128
gen 5129
gen 5130
gen 5131
mp 1827 3985 5132
intro 5133
+ 1632 851
= 2320 5135
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
* 797 445
+ 589 5143
+ 5144 1961
* 797 596
+ 764 5146
+ 5147 1963
= 5145 5148
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
+ 4112 1961
= 5156 4088
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 4490 5163
imp 4215 5164
imp 5155 5165
imp 4192 5166
* 889 589
+ 596 5168
+ 5169 897
* 889 764
+ 797 5171
+ 5172 899
= 5170 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
+ 1467 897
= 5181 4114
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 4733 5188
imp 4243 5189
imp 5180 5190
imp 4201 5191
all 5192
* 896 596
+ 764 5194
+ 5195 2054
* 896 132
+ 889 5197
+ 5198 2056
= 5196 5199
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
= 25 445
imp 5207 4152
imp 4263 5208
imp 5206 5209
imp 4229 5210
all 5211
all 5212
* 2053 764
+ 797 5214
+ 5215 2119
+ 3002 2121
= 5216 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
= 4897 117
= 25 589
imp 5226 4271
imp 5225 5227
imp 5224 5228
imp 3045 5229
all 5230
all 5231
all 5232
* 2118 589
+ 889 5234
+ 5235 2856
= 5236 4283
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
= 4903 117
imp 1069 4300
imp 5244 5245
imp 5243 5246
imp 3056 5247
all 5248
all 5249
all 5250
all 5251
= 3148 4312
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 1644 4329
imp 5259 5260
imp 3119 5261
all 5262
all 5263
all 5264
all 5265
all 5266
+ 1621 3174
= 5268 3177
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
+ 1632 3174
+ 1635 3176
= 5276 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 4927
imp 5275 5285
all 5286
all 5287
all 5288
all 5289
all 5290
all 5291
spec 1746 596 1857
spec 5292 589 5293
spec 5267 117 5294
spec 5252 17 5295
spec 5233 445 5296
spec 5213 132 5297
spec 5193 5 5298
spec 5167 1 5299
mp 1630 5300 1857
+ 5147 1961
= 5302 2361
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
= 2344 5148
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5309 5316
+ 117 897
= 5318 2372
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
+ 17 897
+ 117 899
= 5326 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5325 5334
all 5335
* 589 132
+ 445 5337
spec 1386 596 1857
spec 5336 5338 5339
spec 5317 2215 5340
mp 1643 5341 1857
mp 5142 5301 5342
mp 1666 5343 1857
mp 1645 5344 1857
intro 5345
intro 5346
intro 5347
intro 5348
gen 5349
gen 5350
gen 5351
gen 5352
gen 5353
gen 5354
gen 5355
gen 5356
mp 1758 5134 5357
intro 5358
+ 117 849
+ 847 851
= 5360 5361
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
+ 132 1961
+ 1959 1963
= 5369 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 5163
imp 4192 5378
+ 894 899
= 5318 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 5188
imp 4201 5388
all 5389
+ 1571 2054
= 5391 4145
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
+ 117 2054
+ 151 2056
= 5399 5400
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 4152
imp 5398 5408
all 5409
all 5410
spec 1735 596 1857
spec 5411 589 5412
spec 5390 5 5413
spec 5379 1 5414
mp 1630 5415 1857
+ 847 849
+ 117 851
= 5417 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
* 797 117
+ 5426 1961
= 5427 2361
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
+ 5426 1963
= 2344 5435
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5434 5442
spec 5336 1511 5339
spec 5443 5 5444
+ 596 1634
+ 5446 847
+ 5447 849
+ 5446 117
+ 5449 851
= 5448 5450
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
+ 17 5426
+ 5458 1961
+ 1340 1963
= 5459 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
= 5427 1964
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5467 5474
+ 445 2214
+ 17 2358
+ 5477 897
+ 1343 899
= 5478 5479
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
+ 2358 897
= 5487 5327
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5486 5494
all 5495
+ 1340 2054
+ 1343 2056
= 5497 5498
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
+ 132 2054
+ 117 2056
= 5506 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5505 5514
all 5515
all 5516
spec 1365 596 1857
spec 5517 1511 5518
spec 5496 5 5519
spec 5475 5476 5520
+ 764 5143
+ 5522 5426
+ 5523 1961
= 5524 2361
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
+ 5476 5
+ 589 2229
+ 5533 17
= 1 5534
= 5534 1
+ 552 2214
+ 1 2229
= 5538 2230
refl 2215
law 5540
subst 5539 117 552 4995 5541
* 17 589
+ 5543 445
+ 5 5544
+ 4808 2229
= 1 5546
= 5546 1
+ 4981 5543
+ 17 589
* 117 596
+ 5550 5551
= 5552 1
+ 445 5543
+ 5 5554
+ 589 5551
+ 17 5556
= 5557 25
spec 4986 5543 4987
refl 5555
law 5560
subst 5558 5554 5544 5559 5561
+ 5550 1
+ 17 4626
= 5563 5564
+ 117 8
= 164 5566
all 5567
spec 23 5 1857
spec 5568 445 5569
spec 5565 5543 5570
subst 5553 5555 5545 5562 5571
+ 4981 2214
+ 5550 2229
= 5574 5563
* 596 1
* 1 596
= 5576 5577
spec 66 589 1857
spec 5578 17 5579
refl 5573
law 5581
subst 5575 2214 5543 5580 5582
= 5546 5538
refl 5537
law 5585
subst 5584 552 4981 4988 5586
subst 5548 5573 5549 5583 5587
subst 5548 5549 5545 5572 5588
subst 5547 5537 5545 5589 5586
+ 5544 5
+ 5551 589
+ 5592 17
= 5593 1
+ 5543 4981
+ 5551 25
+ 5551 1
+ 17 5597
= 5596 5598
* 132 764
+ 5600 8
+ 5600 1
+ 5 5602
= 5601 5603
all 5604
spec 34 5543 1857
spec 5605 5 5606
spec 5599 445 5607
+ 5543 552
+ 5551 4808
= 5610 5597
refl 5609
law 5612
subst 5611 552 4981 4988 5613
+ 5592 1
+ 5551 4626
= 5615 5616
+ 5600 5
+ 5618 1
= 5619 5601
all 5620
spec 23 5543 1857
spec 5621 445 5622
spec 5617 5 5623
subst 5594 5609 5595 5614 5624
subst 5594 5595 5545 5608 5625
= 5534 42
= 5533 1
= 5533 4626
refl 5476
law 5630
subst 5629 2214 5543 5580 5631
subst 5628 5554 5544 5559 5632
refl 5532
law 5634
subst 5627 5476 5544 5633 5635
subst 5536 5591 5545 5626 5636
subst 5536 5545 5537 5590 5637
subst 5536 5537 2215 5542 5638
subst 5535 5532 2215 5639 5635
+ 5144 1963
= 2344 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
+ 5476 1511
+ 5533 2212
= 1 5650
= 5650 1
* 589 25
+ 445 5653
+ 589 5576
* 596 445
+ 589 5656
= 5655 5657
refl 5338
law 5659
subst 5658 132 25 4617 5660
* 1 589
+ 5662 5544
* 596 140
+ 589 5664
= 1 5665
= 5665 1
+ 5662 5543
+ 445 5668
* 5 596
+ 5670 5551
+ 589 5671
= 5672 1
+ 5662 5554
+ 5670 5556
+ 5670 1
= 5675 5676
refl 5674
law 5678
subst 5677 5554 5544 5559 5679
+ 589 5676
+ 5670 4626
= 5681 5682
+ 596 8
+ 5 4683
= 5684 5685
all 5686
spec 34 445 1857
spec 5687 5662 5688
spec 5683 5543 5689
subst 5673 5674 5663 5680 5690
= 5665 4626
= 5664 1
* 589 42
* 596 4660
= 5695 1
+ 1511 2214
+ 2212 2229
= 5698 1
+ 5662 2214
+ 5670 2229
= 5701 5676
refl 5700
law 5703
subst 5702 2214 5543 5580 5704
= 5698 5538
spec 5578 1 5579
refl 5697
law 5708
subst 5706 1511 5662 5707 5709
subst 5699 5700 5668 5705 5710
* 596 8
+ 2212 5576
= 5712 5713
* 764 8
+ 1761 1763
= 5715 5716
all 5717
spec 74 589 1857
spec 5718 1 5719
spec 5714 17 5720
subst 5696 5697 5668 5711 5721
= 5664 5576
refl 5653
law 5724
subst 5723 25 42 4606 5725
subst 5693 5694 5668 5722 5726
refl 5654
law 5728
subst 5692 5653 5668 5727 5729
subst 5667 5669 5663 5691 5730
subst 5666 5654 5663 5731 5729
+ 5544 5662
+ 5592 5670
= 5734 1
+ 5662 445
+ 5543 5736
+ 5551 5676
+ 5670 5597
= 5738 5739
spec 5605 5662 5606
spec 5740 445 5741
+ 445 5662
+ 5543 5743
+ 589 5670
+ 5551 5745
= 5746 5597
spec 4986 5662 4987
refl 5744
law 5749
subst 5747 5743 5736 5748 5750
spec 5617 5662 5623
subst 5735 5744 5737 5751 5752
subst 5735 5737 5663 5742 5753
+ 5544 1511
+ 5592 2212
= 5756 5615
refl 5755
law 5758
subst 5757 1511 5662 5707 5759
+ 1 2212
= 5650 5761
refl 5649
law 5763
subst 5762 5476 5544 5633 5764
subst 5652 5755 5733 5760 5765
subst 5652 5733 5663 5754 5766
subst 5652 5663 5654 5732 5767
subst 5652 5654 5338 5661 5768
subst 5651 5649 5338 5769 5764
subst 5648 5338 5649 5770 1857
subst 5531 2215 5532 5640 5771
mp 5457 5521 5772
mp 5425 5445 5773
mp 5368 5416 5774
intro 5775
intro 5776
intro 5777
intro 5778
gen 5779
gen 5780
gen 5781
gen 5782
gen 5783
gen 5784
gen 5785
gen 5786
mp 1747 5359 5787
intro 5788
+ 1780 51
+ 5790 1509
= 5791 1887
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
+ 1570 1509
* 4494 4494
+ 5800 1511
= 5799 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
+ 4112 1509
= 5809 1887
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5808 5816
imp 5798 5817
+ 4453 51
+ 5819 2212
+ 0 5576
= 5820 5821
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
+ 1465 2212
* 2214 2214
+ 5830 5576
= 5829 5831
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
+ 1467 2212
= 5839 5821
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5838 5846
imp 5828 5847
all 5848
+ 1571 1761
= 5850 1764
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
+ 1465 1761
+ 1582 1763
= 5858 5859
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
+ 1467 1761
= 5867 1764
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5866 5874
imp 5857 5875
all 5876
all 5877
spec 1603 117 1857
spec 5878 17 5879
spec 5849 5 5880
spec 5818 1 5881
mp 1580 5882 1857
+ 132 1509
+ 1706 1511
= 5884 5885
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
= 5884 1521
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
* 1706 17
+ 5900 1511
= 5799 5901
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5899 5908
imp 5892 5909
+ 445 2212
+ 5337 5576
= 5911 5912
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
+ 117 2212
+ 17 5576
= 5920 5921
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
+ 1706 2212
* 5337 17
+ 5930 5576
= 5929 5931
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5928 5938
imp 5919 5939
all 5940
+ 589 1761
= 5942 2008
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
+ 117 1761
+ 17 1763
= 5950 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
* 589 117
+ 5959 1761
+ 151 1763
= 5960 5961
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5958 5968
imp 5949 5969
all 5970
all 5971
+ 445 849
= 5973 852
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
= 5360 2321
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
+ 1706 849
+ 151 851
= 5988 5989
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5987 5996
imp 5980 5997
all 5998
all 5999
all 6000
spec 1721 117 1857
spec 6001 5 6002
spec 5972 70 6003
spec 5941 5 6004
spec 5910 70 6005
mp 1730 6006 1857
mp 1730 6007 1857
mp 1590 5883 6008
intro 6009
intro 6010
gen 6011
gen 6012
gen 6013
gen 6014
mp 1736 5789 6015
intro 6016
+ 949 1509
= 6018 1708
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
+ 949 1511
= 1707 6026
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
+ 5337 2212
* 445 132
+ 6035 5576
= 6034 6036
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
+ 6035 2212
= 6044 5921
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
= 6034 5921
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 6051 6058
imp 6043 6059
+ 5656 1761
+ 117 1763
= 6061 6062
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
= 6061 5951
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 5958 6076
imp 6069 6077
all 6078
+ 132 849
= 6080 5418
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
= 6080 2321
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 5987 6094
imp 6087 6095
all 6096
all 6097
spec 1443 132 1857
spec 6098 153 6099
spec 6079 69 6100
spec 6060 70 6101
+ 589 2212
+ 445 5576
= 6103 6104
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
+ 2214 2212
+ 4494 5576
= 6112 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6111 6120
+ 596 1761
= 6122 6062
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
+ 1798 1761
+ 429 1763
= 6130 6131
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6129 6138
all 6139
+ 151 849
+ 429 851
= 6141 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6087 6149
all 6150
all 6151
spec 1568 132 1857
spec 6152 117 6153
spec 6140 17 6154
spec 6121 5 6155
mp 1519 6156 1857
mp 6033 6102 6157
+ 132 2212
+ 117 5576
= 6159 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
+ 1690 2212
+ 1692 5576
= 6168 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6167 6176
+ 445 1761
= 6178 6062
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
* 17 445
+ 6186 1761
+ 1692 1763
= 6187 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6185 6195
all 6196
+ 1690 849
+ 1692 851
= 6198 6199
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6087 6206
all 6207
all 6208
spec 1704 132 1857
spec 6209 5 6210
spec 6197 1 6211
spec 6177 17 6212
mp 1528 6213 1857
mp 6025 6158 6214
intro 6215
intro 6216
gen 6217
gen 6218
gen 6219
gen 6220
gen 6221
mp 1722 6017 6222
intro 6223
* 117 445
+ 6225 1509
* 117 132
+ 6227 1511
= 6226 6228
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
* 132 589
+ 6236 2212
* 132 445
+ 6238 5576
= 6237 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
* 589 429
+ 6225 6247
= 6248 6228
imp 6249 89
all 6250
imp 6251 89
spec 6244 69 1857
* 445 69
+ 1690 6254
* 445 70
+ 1692 6256
= 6255 6257
spec 6250 70 1857
= 6248 1
* 17 1353
* 117 5476
= 6262 1
* 17 1354
* 117 5884
= 6265 1
* 1 6186
+ 6267 1692
* 589 153
+ 6227 6269
= 1 6270
= 6270 1
+ 1692 6267
+ 6227 1
+ 1 6227
= 6274 6275
spec 15 1692 1857
spec 6276 6267 6277
= 6270 6274
= 6269 1
* 1 17
* 445 6281
* 5 117
* 589 6283
= 6284 1
* 1 4494
* 5 5959
= 6287 59
= 1511 5662
spec 66 445 1857
spec 6289 17 6290
refl 6286
law 6292
subst 6288 4494 6186 6291 6293
* 1 445
* 6295 17
* 5 589
* 6297 1
* 5 1511
= 6298 6299
spec 86 1 1857
spec 85 445 6301
spec 6300 17 6302
* 1344 17
* 1509 117
* 1 117
= 6305 6306
spec 6289 1 6290
refl 6304
law 6309
subst 6307 1344 6295 6308 6310
= 1 6305
* 1509 1
* 589 59
= 6313 6314
* 2212 1
* 596 59
= 6316 6317
all 6318
spec 86 445 1857
spec 6319 1 6320
spec 6315 17 6321
subst 6312 6304 6282 6322 6310
subst 6285 6304 6296 6311 6323
subst 6285 6296 6286 6303 6324
subst 6285 6286 6267 6294 6325
= 6269 1511
= 321 6306
spec 66 17 1857
spec 6328 1 6329
refl 6256
law 6331
subst 6327 70 6281 6330 6332
subst 6280 6282 6267 6326 6333
refl 6257
law 6335
subst 6279 6256 6267 6334 6336
subst 6272 6273 6268 6278 6337
subst 6271 6257 6268 6338 6336
+ 6295 117
* 17 6340
+ 6297 132
* 117 6342
= 6343 1
* 17 6295
+ 6345 1692
* 117 6297
+ 6347 6227
= 6348 6275
= 6347 1
* 6281 445
* 6283 1
* 5 321
= 6352 6353
spec 85 17 6301
spec 6354 445 6355
* 70 445
* 153 589
= 6358 5662
refl 6357
law 6360
subst 6359 70 6281 6330 6361
= 1 6358
* 153 1
* 117 59
= 6364 6365
* 951 1
* 132 59
= 6367 6368
all 6369
spec 86 17 1857
spec 6370 1 6371
spec 6366 445 6372
subst 6363 6357 6345 6373 6361
subst 6350 6357 6351 6362 6374
subst 6350 6351 6267 6356 6375
refl 6346
law 6377
subst 6349 6345 6267 6376 6378
+ 6297 1
* 117 6380
+ 6347 321
= 6381 6382
* 132 8
+ 951 953
= 6384 6385
all 6386
spec 74 17 1857
spec 6387 6295 6388
spec 6383 117 6389
subst 6344 6346 6268 6379 6390
= 6265 321
= 5884 1
+ 117 6295
spec 4665 6295 4666
= 5884 133
refl 1354
law 6397
subst 6396 1344 6295 6308 6398
subst 6393 6394 6340 6395 6399
refl 6264
law 6401
subst 6392 1354 6340 6400 6402
subst 6266 6341 6268 6391 6403
subst 6266 6268 6257 6339 6404
= 6262 321
refl 6261
law 6407
subst 6406 1353 1354 1857 6408
subst 6263 6264 6257 6405 6409
* 5 6186
+ 6411 1690
= 1 6262
* 5 445
+ 6414 132
* 17 6415
* 117 5544
= 6417 1
* 17 6414
+ 6419 1690
* 117 5543
+ 6421 6225
+ 1 6225
= 6422 6423
= 6421 1
* 5 17
* 6426 445
* 1692 1
* 17 321
= 6428 6429
all 6366
spec 86 5 1857
spec 6431 17 6432
spec 6430 445 6433
* 69 445
* 429 589
= 6436 5662
spec 6328 5 6329
refl 6435
law 6439
subst 6437 69 6426 6438 6440
= 1 6436
* 429 1
* 117 70
= 6443 6444
spec 6370 5 6371
spec 6445 445 6446
subst 6442 6435 6419 6447 6440
subst 6425 6435 6427 6441 6448
subst 6425 6427 6411 6434 6449
refl 6420
law 6451
subst 6424 6419 6411 6450 6452
+ 5543 1
* 117 6454
+ 6421 321
= 6455 6456
spec 6387 6414 6388
spec 6457 132 6458
subst 6418 6420 6412 6453 6459
= 5476 1
+ 132 6414
spec 4826 6414 4827
= 5476 3990
spec 6289 5 6290
refl 1353
law 6466
subst 6464 1341 6414 6465 6467
subst 6461 6462 6415 6463 6468
subst 6406 1353 6415 6469 6408
subst 6263 6416 6412 6460 6470
subst 6413 6261 6412 6471 6408
+ 1690 6411
+ 6225 1
= 6474 6423
spec 15 1690 1857
spec 6475 6411 6476
= 6248 6474
= 6247 1
* 445 6426
* 589 1692
= 6481 1
* 5 4494
* 17 5959
= 6484 70
refl 6483
law 6486
subst 6485 4494 6186 6291 6487
* 6414 17
* 5543 1
* 17 1511
= 6490 6491
spec 6431 445 6432
spec 6492 17 6493
* 1341 17
* 2214 117
= 6496 6306
refl 6495
law 6498
subst 6497 1341 6414 6465 6499
= 1 6496
* 2214 1
* 589 70
= 6502 6503
spec 6319 5 6320
spec 6504 17 6505
subst 6501 6495 6480 6506 6499
subst 6482 6495 6489 6500 6507
subst 6482 6489 6483 6494 6508
subst 6482 6483 6411 6488 6509
= 6247 1511
refl 6254
law 6512
subst 6511 69 6426 6438 6513
subst 6479 6480 6411 6510 6514
refl 6255
law 6516
subst 6478 6254 6411 6515 6517
subst 6260 6473 6412 6477 6518
subst 6260 6412 6261 6472 6519
subst 6260 6261 6257 6410 6520
mp 6258 6259 6521
intro 6522
mp 6252 6253 6523
intro 6524
mp 6246 1857 6525
intro 6526
gen 6527
mp 1357 1857 6528
intro 6529
dne 6530
mp 6235 1857 6531
intro 6532
gen 6533
mp 1360 1857 6534
intro 6535
dne 6536
intro 6537
gen 6538
gen 6539
gen 6540
gen 6541
mp 1705 6224 6542
intro 6543
= 2 17
imp 6545 89
all 6546
imp 6547 89
= 25 0
imp 6549 89
all 6550
imp 6551 89
imp 347 1809
imp 126 6553
spec 219 5 1857
spec 6554 0 6555
= 3920 0
imp 6557 89
all 6558
imp 6559 89
= 25 1466
imp 6561 89
all 6562
imp 6563 89
= 118 1465
imp 6565 89
all 6566
imp 6567 89
imp 4465 126
imp 6568 6569
spec 4656 247 4657
spec 6570 0 6571
spec 1682 5 1857
mp 6564 6572 6573
+ 1466 247
+ 6575 1
= 6576 0
imp 6577 89
all 6578
imp 6579 89
= 3920 6575
imp 6581 89
all 6582
imp 6583 89
= 2469 1467
imp 6585 89
all 6586
imp 6587 89
+ 1467 1
= 6589 5
imp 6590 89
all 6591
imp 6592 89
imp 6593 4465
imp 6588 6594
+ 1570 1
= 6596 17
imp 6597 89
all 6598
imp 6599 89
= 6596 5
imp 6601 89
all 6602
imp 6603 89
imp 113 6604
imp 6600 6605
all 6606
spec 130 247 1857
spec 6607 1456 6608
spec 6595 0 6609
= 1456 1456
spec 6582 1455 1857
refl 1456
law 6613
mp 6611 6612 6614
intro 6615
mp 6584 6610 6616
= 6575 1
imp 6618 6593
spec 115 1456 1857
spec 6619 0 6620
mp 1487 6621 1857
mp 6580 6617 6622
mp 6560 6574 6623
mp 6552 6556 6624
spec 102 5 1857
mp 6548 6625 6626
mp 1684 1857 6627
spec 219 1 1857
spec 218 0 6629
= 256 0
imp 6631 89
all 6632
imp 6633 89
imp 3924 113
imp 6564 6635
spec 129 1455 4597
spec 6636 0 6637
spec 1682 1 1857
mp 1682 6638 6639
= 256 6575
imp 6641 89
all 6642
imp 6643 89
= 3920 1467
imp 6645 89
all 6646
imp 6647 89
imp 6593 3924
imp 6648 6649
= 2469 17
imp 6651 89
all 6652
imp 6653 89
imp 113 4465
imp 6654 6655
all 6656
spec 130 1455 1857
spec 6657 1456 6658
spec 6650 0 6659
+ 1455 247
= 6661 1456
spec 6642 247 1857
= 1 6575
+ 1 1466
= 3920 6665
spec 15 247 1857
spec 6666 1455 6667
subst 6664 1456 6661 6668 6614
mp 6662 6663 6669
intro 6670
mp 6644 6660 6671
mp 6580 6672 6622
mp 6634 6640 6673
mp 1307 6630 6674
spec 102 1 1857
mp 102 6675 6676
mp 196 6628 6677
intro 6678
intro 6679
gen 6680
gen 6681
mp 1689 6544 6682
intro 6683
* 5 51
+ 6685 1
= 6686 247
imp 6687 89
all 6688
imp 6689 89
= 8 6685
imp 6691 89
all 6692
imp 6693 89
* 17 51
= 25 6695
imp 6696 89
all 6697
imp 6698 89
+ 6695 1
= 6700 5
imp 6701 89
all 6702
imp 6703 89
imp 6704 113
imp 6699 6705
spec 129 52 4597
spec 6706 1455 6707
= 1 52
spec 115 1 1857
spec 114 52 6710
= 1 6685
spec 53 1 1857
refl 52
law 6714
subst 6712 52 1 6713 6715
mp 6709 6711 6716
mp 6694 6708 6717
= 6700 1466
imp 6719 89
all 6720
imp 6721 89
imp 3924 6704
imp 6722 6723
* 117 51
+ 6725 1
= 6726 17
imp 6727 89
all 6728
imp 6729 89
= 6726 5
imp 6731 89
all 6732
imp 6733 89
imp 113 6734
imp 6730 6735
all 6736
spec 130 52 1857
spec 6737 1455 6738
spec 6724 1455 6739
= 25 17
imp 6741 89
all 6742
imp 6743 89
= 6700 69
imp 6745 89
all 6746
imp 6747 89
imp 312 6748
imp 6744 6749
= 118 117
imp 6751 89
all 6752
imp 6753 89
= 4559 153
imp 6755 89
all 6756
imp 6757 89
imp 113 6758
imp 6754 6759
all 6760
spec 161 1 4567
spec 6761 51 6762
spec 6750 1 6763
spec 97 1 1857
mp 97 6764 6765
= 0 1
imp 6767 89
imp 6768 312
imp 102 6769
spec 215 0 1857
spec 6770 1 6771
mp 102 6772 6676
refl 0
law 6774
subst 196 0 1 1857 6775
mp 196 1857 6776
intro 6777
mp 6768 6773 6778
mp 312 6766 6779
mp 6690 6740 6780
= 1455 1455
imp 3925 3924
spec 115 1455 1857
spec 6783 1455 6784
mp 6782 6785 3966
mp 260 6781 6786
mp 6690 6718 6787
mp 1682 1857 6788
intro 6789
= 1 1455
spec 114 1455 6710
= 1 221
refl 221
law 6794
subst 6793 221 0 3958 6795
subst 6791 0 1 4038 6796
mp 6791 6792 6797
mp 1682 1857 6798
intro 6799
mp 197 6790 6800
intro 6801
dne 6802
gen 6803
mp 1683 6684 6804
intro 6805
imp 4216 5163
imp 4215 6807
imp 5155 6808
imp 4192 6809
imp 4244 5188
imp 4243 6811
imp 5180 6812
imp 4201 6813
all 6814
= 3990 17
imp 6816 4152
imp 4263 6817
imp 5206 6818
imp 4229 6819
all 6820
all 6821
= 4626 17
imp 6823 4271
imp 5225 6824
imp 5224 6825
imp 3045 6826
all 6827
all 6828
all 6829
imp 1645 4300
imp 5244 6831
imp 5243 6832
imp 3056 6833
all 6834
all 6835
all 6836
all 6837
imp 1644 4755
imp 5259 6839
imp 3119 6840
all 6841
all 6842
all 6843
all 6844
all 6845
imp 5284 5059
imp 5275 6847
all 6848
all 6849
all 6850
all 6851
all 6852
all 6853
spec 1664 596 1857
spec 6854 589 6855
spec 6846 117 6856
spec 6838 17 6857
spec 6830 445 6858
spec 6822 132 6859
spec 6815 5 6860
spec 6810 1 6861
mp 1630 6862 1857
mp 5142 6863 5342
mp 1666 6864 1857
mp 1069 6865 1857
intro 6866
intro 6867
intro 6868
intro 6869
gen 6870
gen 6871
gen 6872
gen 6873
gen 6874
gen 6875
gen 6876
gen 6877
mp 1678 6806 6878
intro 6879
= 850 1623
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
+ 132 1959
+ 6888 1961
= 6889 4088
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 5163
imp 4192 6897
= 898 4114
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6905 5188
imp 4201 6906
all 6907
+ 1605 2054
= 6909 4145
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6916 4152
imp 5398 6917
all 6918
all 6919
spec 1618 596 1857
spec 6920 589 6921
spec 6908 5 6922
spec 6898 1 6923
mp 1630 6924 1857
+ 0 849
+ 848 851
= 6926 6927
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
+ 0 1961
= 6935 2361
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
= 2344 4088
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6942 6949
+ 5 1511
spec 5336 0 5339
spec 6950 6951 6952
+ 1632 0
+ 6954 849
+ 1632 848
+ 6956 851
= 6955 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
+ 4040 1961
+ 132 5426
+ 17 6966
+ 6967 1963
= 6965 6968
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
+ 6966 1963
= 6935 6976
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6975 6983
+ 4040 897
= 6985 5479
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
+ 0 897
= 6993 5327
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 6992 7000
all 7001
spec 5517 0 5518
spec 7002 6951 7003
spec 6984 5338 7004
+ 5147 0
+ 7006 1961
= 7007 2361
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
+ 5338 6951
+ 17 2212
+ 5657 7016
= 1 7017
= 7017 1
* 589 133
+ 552 7020
* 596 552
+ 1 7022
= 7023 2230
+ 132 5576
= 7025 2230
subst 7026 17 133 4835 5541
subst 7024 117 552 4995 7027
+ 6236 445
+ 5 7029
+ 5662 7030
+ 4808 7022
= 1 7032
= 7032 1
+ 5662 6236
+ 4981 7035
* 445 596
+ 5670 7037
+ 5550 7038
= 7039 1
+ 5662 7029
+ 5 7041
+ 17 5676
+ 5670 25
= 7043 7044
+ 5 118
= 5566 7046
all 7047
spec 34 5 1857
spec 7048 5662 7049
spec 7045 7029 7050
+ 445 7035
+ 5 7052
+ 589 7038
+ 17 7054
= 7055 25
= 7054 1
+ 445 6236
+ 5662 7058
+ 589 7037
+ 5670 7060
= 7061 5676
spec 4986 6236 4987
refl 7059
law 7064
subst 7062 7058 7029 7063 7065
spec 5683 6236 5689
subst 7057 7059 7041 7066 7067
refl 7053
law 7069
subst 7056 7052 7041 7068 7070
spec 5565 7035 5570
subst 7040 7053 7042 7071 7072
subst 7040 7042 7031 7051 7073
+ 4981 7020
+ 5550 7022
= 7076 5563
= 7022 1
* 589 4664
* 596 4981
= 7080 1
+ 1511 5337
+ 2212 5656
= 7083 1
+ 5662 5337
+ 5670 5656
= 7086 5676
spec 5578 132 5579
refl 7085
law 7089
subst 7087 5337 6236 7088 7090
+ 1 5656
= 7083 7092
refl 7082
law 7094
subst 7093 1511 5662 5707 7095
subst 7084 7085 7035 7091 7096
spec 5714 132 5720
subst 7081 7082 7035 7097 7098
= 7022 5576
refl 7020
law 7101
subst 7100 133 4664 4828 7102
subst 7078 7079 7035 7099 7103
refl 7075
law 7105
subst 7077 7020 7035 7104 7106
= 7032 7023
refl 7021
law 7109
subst 7108 552 4981 4988 7110
subst 7034 7075 7036 7107 7111
subst 7034 7036 7031 7074 7112
subst 7033 7021 7031 7113 7110
+ 5662 5
+ 7029 7115
+ 7037 589
+ 5670 17
+ 7117 7118
= 7119 1
+ 5662 4981
+ 6236 7121
+ 5670 5550
+ 7037 7123
= 7124 1
+ 6236 4981
+ 5662 7126
+ 7037 5550
+ 5670 7128
= 7129 5676
+ 7037 25
+ 7037 1
+ 17 7132
= 7131 7133
* 589 764
+ 7135 8
+ 7135 1
+ 5 7137
= 7136 7138
all 7139
spec 34 6236 1857
spec 7140 5 7141
spec 7134 445 7142
refl 7127
law 7144
subst 7130 7126 7030 7143 7145
+ 7037 5676
+ 5670 7132
= 7147 7148
spec 7140 5662 7141
spec 7149 4981 7150
subst 7125 7127 7031 7146 7151
+ 445 7115
+ 6236 7153
+ 589 7118
+ 7037 7155
= 7156 7132
= 7155 1
+ 5662 552
+ 5670 4808
= 7160 5676
refl 7159
law 7162
subst 7161 552 4981 4988 7163
spec 5683 5 5689
subst 7158 7159 7121 7164 7165
refl 7154
law 7167
subst 7157 7153 7121 7166 7168
+ 7117 1
+ 7037 4626
= 7170 7171
+ 7135 5
+ 7173 1
= 7174 7136
all 7175
spec 23 6236 1857
spec 7176 445 7177
spec 7172 7115 7178
subst 7120 7154 7122 7169 7179
subst 7120 7122 7031 7152 7180
+ 7029 6951
+ 7117 7016
= 7183 7170
= 7016 1
+ 5 5662
= 25 42
spec 15 5 1857
spec 7187 5662 7188
= 7016 25
refl 6951
law 7191
subst 7190 1511 5662 5707 7192
subst 7185 7186 7115 7189 7193
refl 7182
law 7195
subst 7184 6951 7115 7194 7196
+ 1 7016
= 7017 7198
= 5657 1
= 5657 4626
subst 7201 5337 6236 7088 5660
subst 7200 7058 7029 7063 7202
refl 7015
law 7204
subst 7199 5338 7029 7203 7205
subst 7019 7182 7116 7197 7206
subst 7019 7116 7031 7181 7207
subst 7019 7031 7021 7114 7208
subst 7019 7021 2215 7028 7209
subst 7018 7015 2215 7210 7205
+ 5338 0
+ 5657 0
= 1 7213
= 7213 1
+ 7029 0
add0 7029
law 7217
+ 1 0
= 7213 7219
refl 7212
law 7221
subst 7220 5338 7029 7203 7222
subst 7215 7216 7029 7218 7223
subst 7214 7212 7029 7224 7222
subst 7200 7029 7212 7225 7203
subst 5648 5338 7212 7226 1857
subst 7014 2215 7015 7211 7227
mp 6964 7005 7228
mp 6934 6953 7229
mp 6887 6925 7230
intro 7231
intro 7232
intro 7233
intro 7234
gen 7235
gen 7236
gen 7237
gen 7238
gen 7239
gen 7240
gen 7241
gen 7242
mp 1665 6880 7243
intro 7244
* 117 151
+ 7246 1465
+ 7247 1341
+ 7246 1582
+ 7249 1344
= 7248 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
+ 17 1570
+ 7258 1509
* 1706 1706
+ 17 7260
+ 7261 1511
= 7259 7262
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
+ 7260 1511
= 5799 7270
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7269 7277
* 5 70
+ 17 1780
+ 7280 2212
+ 1343 5576
= 7281 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
+ 1780 2212
= 7290 6160
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 7289 7297
all 7298
* 70 70
+ 1340 1761
+ 1343 1763
= 7301 7302
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
+ 132 1761
= 7310 6062
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7309 7317
all 7318
all 7319
spec 1365 117 1857
spec 7320 247 7321
spec 7299 7300 7322
spec 7278 7279 7323
+ 0 1341
= 7325 7250
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
= 7248 1573
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
* 132 1706
+ 7340 1570
+ 7341 1509
= 7342 1887
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
+ 0 1509
= 7350 1521
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
= 7342 1521
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7357 7364
imp 7349 7365
+ 7279 7300
* 445 5337
+ 7368 1780
+ 7369 2212
= 7370 6160
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
= 7370 5921
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 5928 7384
imp 7377 7385
all 7386
= 7310 5951
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 5958 7394
imp 7317 7395
all 7396
all 7397
+ 7279 247
spec 1443 117 1857
spec 7398 7399 7400
spec 7387 0 7401
spec 7366 7367 7402
* 0 5
spec 49 5 1857
+ 17 1509
* 0 132
+ 7407 1511
= 7406 7408
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
+ 5 70
* 7416 5
* 1328 17
= 7418 1
* 1 6426
+ 7420 247
* 17 153
+ 7422 1466
= 1 7423
= 7423 6665
= 7422 1
* 5 6281
* 17 6283
= 7428 1
* 64 17
* 6426 1
= 7431 7279
spec 85 5 6301
spec 7432 17 7433
* 59 17
* 69 117
= 7436 6306
= 70 6281
spec 66 5 1857
spec 7438 1 7439
refl 7435
law 7441
subst 7437 59 64 7440 7442
= 1 7436
spec 6431 1 6432
spec 84 17 7445
subst 7444 7435 7427 7446 7442
subst 7429 7435 7430 7443 7447
subst 7429 7430 7420 7434 7448
= 7422 70
refl 7279
law 7451
subst 7450 70 6281 6330 7452
subst 7426 7427 7420 7449 7453
refl 7399
law 7455
subst 7425 7279 7420 7454 7456
subst 7424 7399 7421 7457 7456
+ 6281 5
* 7459 5
+ 6283 17
* 7461 17
= 7462 1
* 6281 5
+ 7464 247
* 6283 17
+ 7466 1466
= 7467 6665
= 7466 1
* 1 69
* 5 429
= 7471 59
refl 7470
law 7473
subst 7472 69 6426 6438 7474
spec 6354 5 6355
subst 7469 7470 7420 7475 7476
refl 7465
law 7478
subst 7468 7464 7420 7477 7479
* 7461 1
+ 6352 70
= 7481 7482
+ 1690 5
* 7484 1
* 1690 1
+ 7486 59
= 7485 7487
all 7488
spec 80 6281 1857
spec 7489 5 7490
spec 7483 5 7491
subst 7463 7465 7421 7480 7492
= 7418 6281
= 1328 1
+ 5 6281
spec 7187 6281 7188
= 1328 25
refl 7416
law 7499
subst 7498 70 6281 6330 7500
subst 7495 7496 7459 7497 7501
refl 7417
law 7503
subst 7494 7416 7459 7502 7504
subst 7419 7460 7421 7493 7505
subst 7419 7421 7399 7458 7506
+ 132 1706
+ 7508 1509
= 7509 1887
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
* 7508 17
+ 7517 1509
* 0 17
+ 7519 1511
= 7518 7520
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 7516 7527
+ 5338 2212
= 7529 6160
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
* 5338 17
+ 7537 2212
+ 429 5576
= 7538 7539
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
imp 7536 7546
all 7547
+ 151 1761
= 7549 6131
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 7317 7556
all 7557
all 7558
spec 1568 117 1857
spec 7559 7416 7560
spec 7548 0 7561
spec 7528 5 7562
mp 1613 7563 1857
subst 7415 7417 7399 7507 7564
subst 7364 7404 0 7405 7565
mp 7339 7403 7566
+ 7249 1341
= 7568 1573
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
+ 7340 7260
+ 7576 1509
= 7577 1521
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
+ 7576 1511
= 7406 7585
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 7584 7592
= 7016 6160
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 5928 7600
all 7601
spec 1386 117 1857
spec 7602 7367 7603
spec 7593 0 7604
* 0 70
* 0 153
= 7607 1
* 0 6281
spec 49 6281 1857
= 7607 48
refl 7606
law 7612
subst 7611 70 6281 6330 7613
subst 7608 7609 0 7610 7614
* 0 1706
+ 7616 1511
= 7406 7617
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
* 7416 70
* 1328 153
= 7626 1
* 1 1466
* 1 7628
+ 7629 7420
* 153 153
+ 7422 7631
= 1 7632
= 7632 1
+ 7420 7629
* 5 1692
+ 7636 1
+ 1 7636
= 7637 7638
spec 15 7420 1857
spec 7639 7629 7640
+ 7420 7300
+ 7636 7631
= 7643 7637
= 7631 1
* 6281 6281
* 6283 6283
= 7647 1
* 17 6281
* 1 7649
* 117 6283
* 5 7651
= 7652 59
= 7651 1
* 6281 17
spec 6354 17 6355
* 70 17
* 153 117
= 7658 6306
refl 7657
law 7660
subst 7659 70 6281 6330 7661
= 1 7658
spec 6366 17 6372
subst 7663 7657 7649 7664 7661
subst 7654 7657 7655 7662 7665
subst 7654 7655 7628 7656 7666
refl 7650
law 7668
subst 7653 7649 7628 7667 7669
spec 6354 6281 6355
subst 7648 7650 7629 7670 7671
* 6281 70
* 6283 153
= 7674 6352
refl 7673
law 7676
subst 7675 70 6281 6330 7677
* 1 153
= 7631 7679
refl 7300
law 7681
subst 7680 70 6281 6330 7682
subst 7645 7673 7646 7678 7683
subst 7645 7646 7629 7672 7684
refl 7642
law 7686
subst 7644 7300 7629 7685 7687
+ 1 7631
= 7632 7689
refl 7367
law 7691
subst 7690 7279 7420 7454 7692
subst 7634 7642 7635 7688 7693
subst 7634 7635 7630 7641 7694
subst 7633 7367 7630 7695 7692
* 7459 6281
* 7461 6283
= 7698 1
+ 7646 7427
+ 7647 7428
= 7701 1
+ 7629 7427
* 5 1465
* 5 7704
+ 7705 7428
+ 7705 1
= 7706 7707
refl 7703
law 7709
subst 7708 7427 7420 7449 7710
+ 1 7428
= 7701 7712
refl 7700
law 7714
subst 7713 7646 7629 7672 7715
subst 7702 7703 7630 7711 7716
spec 7483 6281 7491
subst 7699 7700 7630 7717 7718
* 7459 70
* 7461 153
= 7721 7481
refl 7720
law 7723
subst 7722 70 6281 6330 7724
= 7626 7679
refl 7625
law 7727
subst 7726 7416 7459 7502 7728
subst 7627 7720 7697 7725 7729
subst 7627 7697 7630 7719 7730
subst 7627 7630 7367 7696 7731
spec 7528 70 7562
mp 1613 7733 1857
subst 7624 7625 7367 7732 7734
subst 7584 7606 0 7615 7735
mp 7575 7605 7736
mp 7332 7567 7737
mp 7257 7324 7738
mp 1590 5883 7739
intro 7740
intro 7741
gen 7742
gen 7743
gen 7744
gen 7745
mp 1619 7245 7746
intro 7747
+ 1582 1466
+ 7749 1341
= 7750 1573
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
+ 7749 1344
= 1591 7758
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
+ 1570 1465
+ 7766 1509
+ 7260 1465
+ 7768 1511
= 7767 7769
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
+ 7768 1509
= 7777 1521
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
= 7767 1521
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 7784 7791
imp 7776 7792
+ 1780 1570
+ 7794 2212
= 7795 6160
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
= 7795 5921
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 5928 7809
imp 7802 7810
all 7811
+ 7300 1455
spec 7398 1456 7400
spec 7812 7813 7814
spec 7793 0 7815
+ 1466 1341
+ 1466 1344
= 7817 7818
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
+ 1465 1509
= 7826 1521
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
+ 7260 17
+ 7834 1511
= 7767 7835
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
imp 7833 7842
imp 7277 7843
* 5337 5337
+ 7845 5576
= 7290 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
+ 1780 117
+ 7854 2212
+ 7845 17
+ 7856 5576
= 7855 7857
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 5928 7864
imp 7853 7865
all 7866
+ 4453 1761
= 7868 2008
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
+ 4453 117
+ 7876 1761
+ 138 1763
= 7877 7878
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 5958 7885
imp 7875 7886
all 7887
all 7888
+ 1529 849
+ 138 851
= 7890 7891
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 5987 7898
imp 5980 7899
all 7900
all 7901
all 7902
spec 1544 117 1857
spec 7903 247 7904
spec 7889 7300 7905
spec 7867 1455 7906
spec 7844 1455 7907
mp 1590 7908 1857
= 7406 1521
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
spec 1554 117 1857
spec 7916 1455 7917
mp 7825 7909 7918
mp 7765 7816 7919
* 0 1455
spec 49 1455 1857
* 0 1465
+ 7923 1511
= 7406 7924
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
+ 1466 51
* 7932 1455
* 1828 247
= 7934 1
+ 1455 7629
+ 7631 247
= 1 7937
= 7937 1
+ 7629 1455
+ 1 7705
= 7707 7941
spec 15 7629 1857
spec 7942 1455 7943
+ 1 247
= 7937 7945
refl 7813
law 7947
subst 7946 7300 7629 7685 7948
subst 7939 7940 7936 7944 7949
subst 7938 7813 7936 7950 7948
+ 51 1466
* 7952 1455
+ 51 1465
* 7954 247
= 7955 1
* 51 1455
* 1466 1455
+ 7957 7958
* 51 247
* 1465 247
+ 7960 7961
= 7962 1
+ 1455 7958
+ 247 7961
= 7965 256
= 7961 1
* 1 6281
* 17 7968
* 5 6283
* 117 7970
= 7971 1
* 70 6281
* 153 6283
* 1 6283
= 7974 7975
refl 7973
law 7977
subst 7976 70 6281 6330 7978
= 1 7974
spec 6366 6281 6372
subst 7980 7973 7969 7981 7978
subst 7972 7973 7646 7979 7982
subst 7972 7646 7650 7671 7983
subst 7972 7650 7629 7670 7984
* 17 1455
* 17 7986
* 117 247
* 117 7988
= 7989 321
= 7988 1
* 1 70
* 5 153
= 7993 59
refl 7992
law 7995
subst 7994 70 6281 6330 7996
* 6281 1
spec 6354 1 6355
* 70 1
* 153 5
= 8001 64
refl 8000
law 8003
subst 8002 70 6281 6330 8004
= 1 8001
spec 6366 1 6372
subst 8006 8000 7986 8007 8004
subst 7991 8000 7998 8005 8008
subst 7991 7998 7992 7999 8009
subst 7991 7992 7968 7997 8010
refl 7987
law 8012
subst 7990 7986 7968 8011 8013
* 1465 1
* 117 321
= 8015 8016
spec 6370 17 6371
spec 8017 1455 8018
subst 7967 7987 7969 8014 8019
subst 7967 7969 7629 7985 8020
refl 7964
law 8022
subst 7966 7958 7629 8021 8023
+ 1 7961
= 7962 8025
spec 56 1455 1857
refl 7959
law 8028
subst 8026 7957 1455 8027 8029
subst 7963 7964 7936 8024 8030
* 7954 1
+ 55 8015
= 8032 8033
+ 51 5
* 8035 1
+ 55 59
= 8036 8037
all 8038
spec 80 51 1857
spec 8039 1466 8040
spec 8034 1455 8041
subst 7956 7959 7936 8031 8042
* 1 247
= 7934 8044
+ 1 1465
= 2469 8046
spec 15 1466 1857
spec 8047 51 8048
refl 7933
law 8050
subst 8045 7932 7952 8049 8051
subst 7935 7953 7936 8043 8052
subst 7935 7936 7813 7951 8053
* 5790 17
+ 8055 1509
= 8056 7520
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 5798 8063
= 5820 6160
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
* 5819 17
+ 8072 2212
= 8073 7539
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 8071 8080
all 8081
spec 7559 7932 7560
spec 8082 0 8083
spec 8064 1455 8084
mp 1580 8085 1857
subst 7931 7933 7813 8054 8086
subst 7784 7921 0 7922 8087
mp 7757 7920 8088
intro 8089
intro 8090
gen 8091
gen 8092
gen 8093
gen 8094
mp 1604 7748 8095
intro 8096
+ 1706 6247
= 8098 6026
imp 8099 89
all 8100
imp 8101 89
spec 6041 69 1857
+ 151 6254
+ 429 6256
= 8104 8105
spec 8100 70 1857
= 8098 1
* 1353 17
* 5476 117
= 8110 1
* 1354 17
* 5884 117
= 8113 1
+ 949 6269
= 1 8115
= 8115 1
+ 1 6269
= 8115 8118
* 1 132
= 953 8120
spec 66 117 1857
spec 8121 17 8122
refl 8105
law 8124
subst 8119 429 1692 8123 8125
subst 8117 6257 6273 6337 8126
subst 8117 6273 6268 6278 8127
subst 8116 8105 6268 8128 8125
* 6340 17
* 6342 117
= 8131 1
+ 6296 429
* 6297 117
+ 8134 949
= 8135 1
+ 6267 429
* 117 589
* 5 8138
+ 8139 949
+ 8139 1
= 8140 8141
refl 8137
law 8143
subst 8142 429 1692 8123 8144
+ 1 949
= 8135 8146
= 8134 1
subst 8148 6286 6267 6294 6303
refl 8133
law 8150
subst 8147 6296 6267 8149 8151
subst 8136 8137 6268 8145 8152
* 6342 1
+ 6298 953
= 8154 8155
* 17 596
+ 8157 5
* 8158 1
* 8157 1
+ 8160 59
= 8159 8161
all 8162
spec 80 6295 1857
spec 8163 117 8164
spec 8156 17 8165
subst 8132 8133 6268 8153 8166
= 8113 6306
refl 8112
law 8169
subst 8168 1354 6340 6400 8170
subst 8114 8130 6268 8167 8171
subst 8114 6268 8105 8129 8172
= 8110 6306
refl 8109
law 8175
subst 8174 1353 1354 1857 8176
subst 8111 8112 8105 8173 8177
= 1 8110
* 6415 17
* 5544 117
= 8181 1
+ 6489 151
* 5543 117
+ 8184 1706
= 8185 1
+ 6411 151
* 17 8138
+ 8188 1706
+ 8188 1
= 8189 8190
= 1344 6295
spec 66 132 1857
spec 8192 17 8193
refl 8187
law 8195
subst 8191 151 1690 8194 8196
+ 1 1706
= 8185 8198
= 8184 1
subst 8200 6483 6411 6488 6494
refl 8183
law 8202
subst 8199 6489 6411 8201 8203
subst 8186 8187 6412 8197 8204
* 5544 1
+ 6490 1344
= 8206 8207
+ 5551 5
* 8209 1
* 5551 1
+ 8211 59
= 8210 8212
all 8213
spec 80 6414 1857
spec 8214 132 8215
spec 8208 17 8216
subst 8182 8183 6412 8205 8217
subst 8174 1353 6415 6469 8176
subst 8111 8180 6412 8218 8219
subst 8179 8109 6412 8220 8176
+ 1 6247
= 8098 8222
refl 8104
law 8224
subst 8223 151 1690 8194 8225
subst 8108 6255 6473 6518 8226
subst 8108 6473 6412 6477 8227
subst 8108 6412 8109 8221 8228
subst 8108 8109 8105 8178 8229
mp 8106 8107 8230
intro 8231
mp 8102 8103 8232
intro 8233
mp 6043 1857 8234
intro 8235
gen 8236
mp 1357 1857 8237
intro 8238
dne 8239
mp 6033 1857 8240
intro 8241
gen 8242
mp 1360 1857 8243
intro 8244
dne 8245
intro 8246
gen 8247
gen 8248
gen 8249
gen 8250
mp 1569 8097 8251
intro 8252
* 17 0
+ 5 8254
= 8255 7416
imp 8256 89
all 8257
imp 8258 89
spec 1551 0 1857
* 5 0
+ 1 8261
= 8262 8262
spec 8257 0 1857
refl 8262
law 8265
mp 8263 8264 8266
intro 8267
mp 8259 8260 8268
intro 8269
gen 8270
gen 8271
mp 1555 8253 8272
intro 8273
+ 132 117
+ 8275 1509
= 8276 1531
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
+ 8275 1511
= 1530 8284
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
+ 589 132
+ 8292 2212
+ 445 132
+ 8294 5576
= 8293 8295
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
+ 8294 2212
= 8303 5921
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
= 8293 5921
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 8310 8317
imp 8302 8318
+ 596 445
+ 8320 1761
= 8321 6062
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
= 8321 5951
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 5958 8335
imp 8328 8336
all 8337
spec 6098 140 6099
spec 8338 18 8339
spec 8319 25 8340
+ 4808 2212
+ 445 17
+ 8343 5576
= 8342 8344
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
imp 6111 8351
+ 596 17
+ 8353 1761
+ 1396 1763
= 8354 8355
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
all 8360
imp 8361 89
imp 6129 8362
all 8363
+ 138 849
+ 1396 851
= 8365 8366
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 6087 8373
all 8374
all 8375
spec 1507 132 1857
spec 8376 117 8377
spec 8364 17 8378
spec 8352 5 8379
mp 1519 8380 1857
mp 8291 8341 8381
+ 1340 2212
= 8383 7282
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
imp 6167 8390
+ 17 445
+ 8392 1761
= 8393 7302
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 6185 8400
all 8401
+ 1340 849
+ 1343 851
= 8403 8404
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
imp 6087 8411
all 8412
all 8413
spec 1391 132 1857
spec 8414 5 8415
spec 8402 1 8416
spec 8391 17 8417
mp 1528 8418 1857
mp 8283 8382 8419
intro 8420
intro 8421
gen 8422
gen 8423
gen 8424
gen 8425
gen 8426
mp 1545 8274 8427
intro 8428
+ 1529 2214
= 8430 8284
imp 8431 89
all 8432
imp 8433 89
spec 8300 5 1857
spec 8432 1 1857
= 8430 1
+ 1353 17
+ 5476 117
= 8439 1
+ 1354 17
+ 5884 117
= 8442 1
+ 6295 1343
= 1 8276
= 8276 1
+ 1343 6295
+ 117 132
+ 8448 6297
= 8449 1
+ 17 6340
+ 117 6380
+ 6297 118
= 8452 8453
+ 132 8
+ 5 133
= 8455 8456
all 8457
spec 34 17 1857
spec 8458 6295 8459
spec 8454 117 8460
+ 17 6394
+ 132 6297
+ 117 8463
= 8464 118
refl 8462
law 8466
subst 8465 6394 6340 6395 8467
+ 8448 1
+ 117 133
= 8469 8470
+ 132 5
+ 8472 1
= 8473 8455
all 8474
spec 23 17 1857
spec 8475 117 8476
spec 8471 6295 8477
subst 8450 8462 8451 8468 8478
subst 8450 8451 8444 8461 8479
+ 8448 1509
= 8481 8469
refl 1345
law 8483
subst 8482 1344 6295 6308 8484
+ 1 1509
= 8276 8486
spec 4665 17 4666
refl 1496
law 8489
subst 8487 1396 1343 8488 8490
subst 8446 1345 8447 8485 8491
subst 8446 8447 8444 8480 8492
subst 8445 1496 8444 8493 8490
+ 6340 17
+ 6342 117
= 8496 1
+ 6295 1396
+ 6297 8275
= 8499 6380
refl 8498
law 8501
subst 8500 1396 1343 8488 8502
+ 6342 1
+ 6297 133
= 8504 8505
+ 8158 1
+ 8157 8
= 8507 8508
all 8509
spec 23 6295 1857
spec 8510 117 8511
spec 8506 17 8512
subst 8497 8498 8444 8503 8513
= 8442 4603
refl 8441
law 8516
subst 8515 1354 6340 6400 8517
subst 8443 8495 8444 8514 8518
subst 8443 8444 1496 8494 8519
= 8439 4603
refl 8438
law 8522
subst 8521 1353 1354 1857 8523
subst 8440 8441 1496 8520 8524
+ 6414 1340
= 1 8439
+ 6415 17
+ 5544 117
= 8529 1
+ 6414 138
+ 5543 1529
= 8532 6454
spec 4826 17 4827
refl 8531
law 8535
subst 8533 138 1340 8534 8536
+ 5544 1
+ 5543 3990
= 8538 8539
+ 8209 1
+ 5551 8
= 8541 8542
all 8543
spec 23 6414 1857
spec 8544 132 8545
spec 8540 17 8546
subst 8530 8531 8526 8537 8547
subst 8521 1353 6415 6469 8523
subst 8440 8528 8526 8548 8549
subst 8527 8438 8526 8550 8523
+ 1340 6414
+ 117 445
+ 8553 5543
= 8554 1
+ 17 6415
+ 117 6454
+ 5543 118
= 8557 8558
spec 8458 6414 8459
spec 8559 132 8560
+ 17 6462
+ 117 5554
= 8563 118
refl 8562
law 8565
subst 8564 6462 6415 6463 8566
+ 8553 1
+ 117 3990
= 8568 8569
spec 8475 132 8476
spec 8570 6414 8571
subst 8555 8562 8556 8567 8572
subst 8555 8556 8526 8561 8573
+ 8553 2214
= 8575 8568
refl 1342
law 8577
subst 8576 1341 6414 6465 8578
+ 1 2214
= 8430 8580
refl 1495
law 8582
subst 8581 138 1340 8534 8583
subst 8437 1342 8552 8579 8584
subst 8437 8552 8526 8574 8585
subst 8437 8526 8438 8551 8586
subst 8437 8438 1496 8525 8587
mp 1497 8436 8588
intro 8589
mp 8434 8435 8590
intro 8591
mp 8302 1857 8592
intro 8593
gen 8594
mp 1357 1857 8595
intro 8596
dne 8597
mp 8291 1857 8598
intro 8599
gen 8600
mp 1360 1857 8601
intro 8602
dne 8603
intro 8604
gen 8605
gen 8606
gen 8607
gen 8608
mp 1508 8429 8609
intro 8610
imp 1487 89
s 6575
+ 8613 1
+ 117 117
= 8614 8615
imp 8616 89
all 8617
imp 8618 89
= 118 6575
imp 8620 89
all 8621
imp 8622 89
= 739 6575
imp 8624 89
all 8625
imp 8626 89
= 8614 6575
imp 8628 89
all 8629
imp 8630 89
spec 186 1456 1857
+ 8615 1
= 8633 6575
imp 8634 89
all 8635
imp 8636 89
s 1467
+ 8638 1
+ 132 132
= 8639 8640
imp 8641 89
all 8642
imp 8643 89
+ 8640 1
= 8645 5
imp 8646 89
all 8647
imp 8648 89
= 8639 5
imp 8650 89
all 8651
imp 8652 89
imp 8649 8653
imp 8644 8654
s 7766
+ 8656 1
= 8657 17
imp 8658 89
all 8659
imp 8660 89
= 8657 5
imp 8662 89
all 8663
imp 8664 89
imp 113 8665
imp 8661 8666
all 8667
+ 17 17
s 1456
spec 130 8670 1857
spec 8668 8669 8671
spec 8655 1456 8672
mp 8619 8673 1857
+ 132 951
+ 1467 953
= 8675 8676
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
+ 445 1341
= 8684 1424
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
= 636 5
imp 8692 89
all 8693
imp 8694 89
imp 8695 8649
imp 8691 8696
+ 8392 1
= 8698 5
imp 8699 89
all 8700
imp 8701 89
imp 191 8702
imp 1528 8703
all 8704
spec 1421 17 1857
spec 8705 17 8706
spec 8697 1456 8707
+ 0 951
= 8709 8676
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
= 8675 1469
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
all 8721
imp 8722 89
= 8684 1573
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
= 7325 1424
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
imp 8737 8691
imp 8730 8738
+ 589 1509
+ 117 1511
= 8740 8741
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
= 8740 1521
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 1528 8755
imp 8748 8756
all 8757
= 6159 5921
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 5928 8765
imp 6167 8766
all 8767
all 8768
spec 1443 17 1857
spec 8769 17 8770
spec 8758 0 8771
spec 8739 1456 8772
spec 1453 17 1857
mp 8723 8773 8774
+ 7766 1341
= 8776 1424
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
+ 17 1341
+ 7766 1344
= 8784 8785
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 8783 8792
= 7406 8741
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 1528 8800
all 8801
spec 1386 17 1857
spec 8802 1456 8803
spec 8793 0 8804
mp 1476 8805 1857
mp 8716 8775 8806
mp 8683 8708 8807
mp 8627 8808 1857
mp 8637 8674 8809
mp 8631 8632 8810
intro 8811
dne 8812
intro 8813
= 17 1456
imp 8815 89
imp 3098 8695
imp 709 8817
spec 215 17 1857
spec 8818 1456 8819
mp 8623 8820 1857
= 117 4068
imp 8822 89
all 8823
imp 8824 89
spec 1461 5 1857
spec 8823 1 1857
mp 8815 8827 1857
intro 8828
mp 8825 8826 8829
intro 8830
mp 1463 1857 8831
intro 8832
mp 8816 8821 8833
mp 8627 8814 8834
intro 8835
= 321 6575
imp 8837 89
all 8838
imp 8839 89
= 953 5
imp 8841 89
all 8842
imp 8843 89
imp 197 709
imp 8844 8845
spec 1302 17 1857
spec 8846 1456 8847
= 8784 1573
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 8855 8844
spec 1338 17 1857
spec 8856 1456 8857
mp 1476 8858 1857
mp 8840 8848 8859
mp 8612 8860 1857
mp 8623 8836 8861
intro 8862
= 4123 132
imp 8864 89
all 8865
imp 8866 89
= 8639 8472
imp 8868 89
all 8869
imp 8870 89
imp 3924 8871
imp 8867 8872
= 4441 445
imp 8874 89
all 8875
imp 8876 89
+ 1570 17
s 8878
+ 8879 1
= 8880 552
imp 8881 89
all 8882
imp 8883 89
imp 113 8884
imp 8877 8885
all 8886
= 1782 117
imp 8888 89
all 8889
imp 8890 89
+ 1780 17
s 8892
+ 8893 1
= 8894 140
imp 8895 89
all 8896
imp 8897 89
imp 113 8898
imp 8891 8899
all 8900
all 8901
spec 1294 247 1857
spec 8902 17 8903
spec 8887 1455 8904
spec 8873 17 8905
mp 1482 8906 1857
= 256 248
imp 8908 89
all 8909
imp 8910 89
= 3920 1477
imp 8912 89
all 8913
imp 8914 89
imp 3930 3924
imp 8915 8916
spec 6657 4531 6658
spec 8917 17 8918
spec 107 1455 1857
mp 8911 8919 8920
mp 1486 8921 1857
mp 1840 8907 8922
mp 8619 8863 8923
mp 1487 1857 8924
intro 8925
mp 1487 1857 1857
intro 8927
mp 8612 8926 8928
intro 8929
dne 8930
intro 8931
intro 8932
intro 8933
intro 8934
gen 8935
gen 8936
gen 8937
mp 1494 8611 8938
intro 8939
+ 5 8261
+ 0 59
= 8941 8942
imp 8943 89
all 8944
imp 8945 89
spec 1451 0 1857
* 1 0
+ 1 8948
+ 0 52
= 8949 8950
spec 8944 51 1857
= 8941 1
+ 0 6685
= 1 8954
= 8954 1
spec 3 1 1857
= 8954 2
refl 8950
law 8959
subst 8958 52 1 6713 8960
subst 8956 2 1 8957 8961
subst 8955 8950 1 8962 8960
add0 1
law 8964
= 8941 8
mul0 1
law 8967
refl 8949
law 8969
subst 8966 8948 0 8968 8970
subst 8953 7219 1 8965 8971
subst 8953 1 8950 8963 8972
mp 8951 8952 8973
intro 8974
mp 8946 8947 8975
intro 8976
gen 8977
mp 1454 8940 8978
intro 8979
= 1510 8741
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
= 6103 7025
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
= 5911 7025
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
all 8999
+ 445 1763
= 6122 9001
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
+ 764 849
+ 589 851
= 9009 9010
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
* 764 138
+ 596 9018
= 9019 9001
imp 9020 89
all 9021
imp 9022 89
spec 9015 140 1857
* 596 25
+ 132 9025
= 5665 9026
spec 9021 25 1857
= 9019 1
= 5447 1
+ 445 1798
+ 9031 2212
* 764 117
+ 589 9033
+ 9034 847
= 9035 1
+ 5911 1798
+ 589 847
+ 9038 9033
= 9039 1
+ 7025 1798
+ 6178 9033
= 9042 1
+ 8157 132
+ 5577 9044
* 764 140
+ 445 9046
= 1 9047
= 9047 1
+ 5577 8157
+ 132 9050
* 5 764
* 117 764
+ 9052 9053
+ 445 9054
= 9055 1
+ 132 8157
+ 5577 9057
+ 445 9053
+ 9052 9059
+ 9052 1
= 9060 9061
spec 4826 8157 4827
refl 9058
law 9064
subst 9062 9057 9044 9063 9065
+ 445 9061
+ 9052 3990
= 9067 9068
+ 589 8
+ 5 4626
= 9070 9071
all 9072
spec 34 132 1857
spec 9073 5577 9074
spec 9069 8157 9075
subst 9056 9058 9045 9066 9076
= 9047 3990
= 9046 1
* 596 42
* 764 4660
= 9081 1
+ 5576 1798
+ 1761 9033
= 9084 1
+ 5577 1798
+ 9052 9033
= 9087 9061
* 1 764
= 1763 9089
spec 66 596 1857
spec 9090 17 9091
refl 9086
law 9093
subst 9088 1798 8157 9092 9094
+ 1 9033
= 9084 9096
spec 9090 1 9091
refl 9083
law 9099
subst 9097 5576 5577 9098 9100
subst 9085 9086 9050 9095 9101
* 797 8
+ 849 851
= 9103 9104
all 9105
spec 74 596 1857
spec 9106 1 9107
spec 5717 17 9108
subst 9082 9083 9050 9102 9109
= 9046 1763
refl 9025
law 9112
subst 9111 25 42 4606 9113
subst 9079 9080 9050 9110 9114
refl 9026
law 9116
subst 9078 9025 9050 9115 9117
subst 9049 9051 9045 9077 9118
subst 9048 9026 9045 9119 9117
+ 5577 132
+ 9121 8157
+ 9052 445
+ 9123 9053
= 9124 1
+ 9123 1
= 9126 9068
* 17 797
+ 9128 5
+ 9129 1
+ 9128 8
= 9130 9131
all 9132
spec 23 5577 1857
spec 9133 132 9134
spec 9127 8157 9135
subst 9125 9058 9045 9066 9136
+ 9121 1798
+ 9123 9033
= 9139 9126
refl 9138
law 9141
subst 9140 1798 8157 9092 9142
= 9042 9096
= 6178 1
+ 132 5577
spec 4826 5577 4827
= 6178 3990
refl 7025
law 9149
subst 9148 5576 5577 9098 9150
subst 9145 9146 9121 9147 9151
refl 9041
law 9153
subst 9144 7025 9121 9152 9154
subst 9043 9138 9122 9143 9155
subst 9043 9122 9045 9137 9156
subst 9043 9045 9026 9120 9157
= 9039 9096
refl 9037
law 9160
subst 9159 5911 7025 1857 9161
subst 9040 9041 9026 9158 9162
+ 8157 445
+ 5670 9164
= 1 9039
+ 5670 445
+ 9167 8157
* 17 764
+ 9169 589
+ 9170 9053
= 9171 1
+ 445 8157
+ 5670 9173
+ 589 9053
+ 9169 9175
+ 9169 1
= 9176 9177
spec 4986 8157 4987
refl 9174
law 9180
subst 9178 9173 9164 9179 9181
+ 9170 1
+ 9169 4626
= 9183 9184
* 117 797
+ 9186 5
+ 9187 1
+ 9186 8
= 9188 9189
all 9190
spec 23 5670 1857
spec 9191 445 9192
spec 9185 8157 9193
subst 9172 9174 9165 9182 9194
+ 9167 1798
+ 9170 9033
= 9197 9183
refl 9196
law 9199
subst 9198 1798 8157 9092 9200
= 9038 1
+ 445 5670
spec 4986 5670 4987
= 9038 4626
spec 9090 5 9091
refl 5911
law 9207
subst 9205 2212 5670 9206 9208
subst 9202 9203 9167 9204 9209
subst 9159 5911 9167 9210 9161
subst 9040 9196 9168 9201 9211
subst 9040 9168 9165 9195 9212
subst 9166 9037 9165 9213 9161
+ 9164 5670
+ 9053 589
+ 9216 9169
= 9217 1
+ 8157 9167
+ 9053 9177
+ 9053 1
+ 9169 9221
= 9220 9222
* 132 797
+ 9224 8
+ 9224 1
+ 5 9226
= 9225 9227
all 9228
spec 34 8157 1857
spec 9229 5670 9230
spec 9223 445 9231
+ 8157 9203
+ 589 9169
+ 9053 9234
= 9235 9221
refl 9233
law 9237
subst 9236 9203 9167 9204 9238
+ 9216 1
+ 9053 4626
= 9240 9241
+ 9224 5
+ 9243 1
= 9244 9225
all 9245
spec 23 8157 1857
spec 9246 445 9247
spec 9242 5670 9248
subst 9218 9233 9219 9239 9249
subst 9218 9219 9165 9232 9250
+ 9164 2212
+ 9216 847
= 9253 9240
refl 9252
law 9255
subst 9254 2212 5670 9206 9256
+ 1 847
= 9035 9258
= 9034 1
= 9034 4626
refl 9031
law 9262
subst 9261 1798 8157 9092 9263
subst 9260 9173 9164 9179 9264
refl 9032
law 9266
subst 9259 9031 9164 9265 9267
subst 9036 9252 9215 9257 9268
subst 9036 9215 9165 9251 9269
subst 9036 9165 9037 9214 9270
subst 9036 9037 9026 9163 9271
= 5447 9258
refl 5650
law 9274
subst 9273 5533 9031 1857 9275
subst 9030 9032 9026 9272 9276
+ 5670 5592
= 1 5447
+ 5600 596
+ 9280 9169
= 9281 1
+ 5670 589
+ 5551 9283
+ 5600 9177
+ 9169 5602
= 9285 9286
* 445 797
+ 9288 8
+ 9288 1
+ 5 9290
= 9289 9291
all 9292
spec 34 5551 1857
spec 9293 5670 9294
spec 9287 589 9295
+ 596 9169
+ 5600 9297
= 9298 5602
+ 1 596
= 4683 9300
spec 15 589 1857
spec 9301 5670 9302
refl 5746
law 9304
subst 9299 5745 9283 9303 9305
+ 9280 1
+ 5600 4683
= 9307 9308
+ 9288 5
+ 9310 1
= 9311 9289
all 9312
spec 23 5551 1857
spec 9313 589 9314
spec 9309 5670 9315
subst 9282 5746 9284 9306 9316
subst 9282 9284 9278 9296 9317
+ 9280 847
= 9319 9307
refl 5756
law 9321
subst 9320 2212 5670 9206 9322
= 5446 1
spec 9301 5551 9302
= 5446 4683
spec 9090 117 9091
refl 5533
law 9328
subst 9326 2229 5551 9327 9329
subst 9324 5556 5592 9325 9330
subst 9273 5533 5592 9331 9275
subst 9030 5756 5734 9323 9332
subst 9030 5734 9278 9318 9333
subst 9279 5650 9278 9334 9275
+ 9169 5600
+ 596 9336
= 9337 1
+ 596 5600
+ 9169 9339
= 9340 9177
refl 5675
law 9342
subst 9341 5556 5592 9325 9343
+ 596 9177
+ 9169 4683
= 9345 9346
+ 764 8
+ 5 4746
= 9348 9349
all 9350
spec 34 589 1857
spec 9351 5670 9352
spec 9347 5551 9353
subst 9338 5675 9278 9344 9354
= 9019 4683
= 9018 1
* 764 1340
= 9358 1
+ 847 1634
= 9360 1
+ 9169 1634
= 9362 9177
refl 5701
law 9364
subst 9363 2229 5551 9327 9365
+ 1 1634
= 9360 9367
refl 5698
law 9369
subst 9368 2212 5670 9206 9370
subst 9361 5701 5671 9366 9371
* 764 25
+ 847 1763
= 9373 9374
spec 9106 5 9107
spec 9375 117 9376
subst 9359 5698 5671 9372 9377
= 9018 1763
refl 5664
law 9380
subst 9379 140 4660 4667 9381
subst 9357 5695 5671 9378 9382
refl 5665
law 9384
subst 9356 5664 5671 9383 9385
subst 9029 5672 9278 9355 9386
subst 9029 9278 5650 9335 9387
subst 9029 5650 9026 9277 9388
mp 9027 9028 9389
intro 9390
mp 9023 9024 9391
intro 9392
mp 9017 1857 9393
intro 9394
gen 9395
mp 8997 1857 9396
intro 9397
dne 9398
mp 9008 1857 9399
intro 9400
gen 9401
mp 9000 1857 9402
intro 9403
dne 9404
mp 8994 1857 9405
intro 9406
gen 9407
mp 1357 1857 9408
intro 9409
dne 9410
mp 8987 1857 9411
intro 9412
gen 9413
mp 1360 1857 9414
intro 9415
dne 9416
intro 9417
intro 9418
gen 9419
gen 9420
gen 9421
gen 9422
mp 1444 8980 9423
intro 9424
= 25 173
imp 9426 89
all 9427
imp 9428 89
= 118 276
imp 9430 89
all 9431
imp 9432 89
= 739 5
imp 9434 89
all 9435
imp 9436 89
imp 9437 126
imp 9433 9438
spec 4656 6 4657
spec 9439 1 9440
spec 107 5 1857
mp 9429 9441 9442
mp 191 9443 1857
= 8469 17
imp 9445 89
all 9446
imp 9447 89
= 164 17
imp 9449 89
all 9450
imp 9451 89
= 8469 140
imp 9453 89
all 9454
imp 9455 89
+ 132 445
+ 9457 1
= 9458 138
imp 9459 89
all 9460
imp 9461 89
= 9458 5
imp 9463 89
all 9464
imp 9465 89
imp 4594 9466
imp 9462 9467
+ 445 589
+ 9469 1
= 9470 17
imp 9471 89
all 9472
imp 9473 89
= 9470 5
imp 9475 89
all 9476
imp 9477 89
imp 113 9478
imp 9474 9479
all 9480
spec 130 1343 1857
spec 9481 25 9482
spec 9468 5 9483
= 133 132
imp 9485 89
all 9486
imp 9487 89
= 9458 8472
imp 9489 89
all 9490
imp 9491 89
imp 3994 9492
imp 9488 9493
= 3990 445
imp 9495 89
all 9496
imp 9497 89
+ 8343 1
= 9499 552
imp 9500 89
all 9501
imp 9502 89
imp 113 9503
imp 9498 9504
all 9505
= 4626 117
imp 9507 89
all 9508
imp 9509 89
= 4813 140
imp 9511 89
all 9512
imp 9513 89
imp 113 9514
imp 9510 9515
all 9516
all 9517
spec 149 17 1857
spec 9518 17 9519
spec 9506 117 9520
spec 9494 1 9521
spec 97 17 1857
mp 6754 9522 9523
= 1344 5
imp 9525 89
all 9526
imp 9527 89
imp 197 3994
imp 9528 9529
spec 1302 117 1857
spec 9530 1 9531
+ 138 1344
= 1353 9533
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 9540 8844
imp 8844 9540
imp 9542 89
imp 9541 9543
+ 8343 1511
= 1510 9545
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
imp 9552 9528
imp 9528 9552
imp 9554 89
imp 9553 9555
imp 9556 89
+ 1396 5576
= 5920 9558
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
= 1511 5
imp 9566 89
all 9567
imp 9568 89
imp 9565 9569
imp 9569 9565
imp 9571 89
imp 9570 9572
imp 9573 89
all 9574
spec 1411 117 1857
spec 9575 17 9576
spec 9557 1 9577
mp 9541 1857 1857
intro 9579
intro 9580
mp 9544 9578 9581
intro 9582
dne 9583
= 1510 1521
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
subst 4602 25 5 1857 4608
subst 9591 5 25 9592 1857
mp 9540 9584 9593
mp 8844 9532 9594
mp 197 9595 1857
mp 709 9524 9596
mp 9456 9484 9597
= 140 1
imp 9599 4594
spec 115 25 1857
spec 9600 5 9601
mp 110 9602 1857
mp 9452 9598 9603
intro 9604
= 739 17
imp 9606 89
all 9607
imp 9608 89
imp 8695 3098
spec 194 17 1857
spec 9610 5 9611
mp 9609 9612 1857
= 4025 1
= 4025 118
subst 9615 0 1 4038 4044
subst 9614 25 5 1857 9616
subst 3097 4040 5 9617 4045
mp 37 9613 9618
intro 9619
mp 197 9605 9620
mp 9448 1857 9621
intro 9622
gen 9623
mp 112 9444 9624
intro 9625
dne 9626
intro 9627
intro 9628
gen 9629
gen 9630
gen 9631
mp 1422 9425 9632
intro 9633
= 1375 1469
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
spec 8856 1 8857
+ 1396 951
+ 4025 953
= 9643 9644
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
+ 1343 1341
+ 4040 1344
= 9652 9653
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
= 1423 1573
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
imp 9660 9667
+ 1340 1509
+ 1343 1511
= 9669 9670
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
= 5884 8741
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
imp 9677 9684
all 9685
imp 8390 6167
all 9687
all 9688
spec 1365 17 1857
spec 9689 1 9690
spec 9686 0 9691
spec 9668 5 9692
+ 8275 1341
= 9694 1424
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
+ 5 0
= 1 4040
add0 5
law 9704
refl 9702
law 9706
subst 9703 9702 5 9705 9707
+ 132 1344
= 8784 9709
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
refl 8
law 9717
imp 1438 9716
spec 8802 5 8803
spec 9719 8 9720
mp 1404 9721 1857
subst 9716 8 8 9718 9722
subst 9701 5 9702 9708 9723
mp 9651 9693 9724
mp 9641 9642 9725
intro 9726
mp 1405 1857 9727
= 9643 1376
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
+ 8275 1344
= 8784 9736
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 9701 9743
spec 8802 8 8803
spec 9744 5 9745
+ 4023 1344
= 8784 9747
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9667 9660
imp 9684 9677
all 9756
all 8391
all 9758
spec 1391 17 1857
spec 9759 1 9760
spec 9757 0 9761
spec 9755 5 9762
imp 8844 8855
spec 1394 17 1857
spec 9764 1 9765
mp 1317 9766 1857
mp 9641 9763 9767
subst 9754 8 8 9718 9768
subst 9701 9702 5 9705 9769
mp 9735 9746 9770
intro 9771
mp 1406 9728 9772
intro 9773
gen 9774
gen 9775
gen 9776
mp 1412 9634 9777
intro 9778
= 1367 1469
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
* 117 0
+ 17 9787
= 9788 1329
imp 9789 89
all 9790
imp 9791 89
spec 9784 0 1857
= 8255 1446
spec 9790 1 1857
= 9788 1
= 153 1
+ 0 153
= 1 9798
= 9798 1
+ 0 6281
spec 3 6281 1857
= 9798 2
refl 1446
law 9804
subst 9803 70 6281 6330 9805
subst 9800 9801 6281 9802 9806
subst 9799 1446 6281 9807 9805
subst 9797 6281 1446 9808 6330
= 1 153
refl 70
law 9811
subst 9810 70 5 1857 9812
subst 1809 70 1446 9809 9813
= 9788 25
mul0 17
law 9816
refl 8255
law 9818
subst 9815 8254 0 9817 9819
subst 9796 9702 5 9705 9820
subst 9796 5 1446 9814 9821
mp 9794 9795 9822
intro 9823
mp 9792 9793 9824
intro 9825
mp 9786 1857 9826
intro 9827
gen 9828
mp 1298 1857 9829
intro 9830
dne 9831
intro 9832
gen 9833
gen 9834
mp 1395 9779 9835
intro 9836
+ 8553 1509
+ 8448 1511
= 9838 9839
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
+ 132 589
+ 9847 2212
+ 9457 5576
= 9848 9849
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
= 8575 9839
imp 9857 89
all 9858
imp 9859 89
spec 9854 5 1857
spec 9858 1 1857
= 8575 1
+ 17 1353
+ 117 5476
= 9865 1
+ 17 1354
+ 117 5884
= 9868 1
= 1 8481
= 8481 1
subst 9871 8447 8444 8480 8485
subst 9870 1345 8444 9872 8484
= 9868 118
refl 9867
law 9875
subst 9874 1354 6340 6400 9876
subst 9869 8451 8444 8461 9877
subst 9869 8444 1345 9873 9878
= 9865 118
refl 9864
law 9881
subst 9880 1353 1354 1857 9882
subst 9866 9867 1345 9879 9883
= 1 9865
subst 9880 1353 6415 6469 9882
subst 9866 8556 8526 8561 9886
subst 9885 9864 8526 9887 9882
subst 9863 8552 8526 8574 8579
subst 9863 8526 9864 9888 9889
subst 9863 9864 1345 9884 9890
mp 1346 9862 9891
intro 9892
mp 9860 9861 9893
intro 9894
mp 9856 1857 9895
intro 9896
gen 9897
mp 1357 1857 9898
intro 9899
dne 9900
mp 9846 1857 9901
intro 9902
gen 9903
mp 1360 1857 9904
intro 9905
dne 9906
intro 9907
gen 9908
gen 9909
gen 9910
gen 9911
mp 1392 9837 9912
intro 9913
= 1423 9709
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
+ 445 1511
= 5884 9922
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
spec 9927 1 1857
= 954 1367
spec 9916 5 1857
+ 132 4494
= 1 9933
refl 1367
law 9935
subst 9934 1367 954 1857 9936
mp 9931 9932 9937
intro 9938
mp 9918 9930 9939
intro 9940
mp 9929 1857 9941
intro 9942
gen 9943
mp 1370 1857 9944
intro 9945
dne 9946
mp 9921 1857 9947
intro 9948
gen 9949
mp 1373 1857 9950
intro 9951
dne 9952
intro 9953
gen 9954
gen 9955
gen 9956
mp 1387 9914 9957
intro 9958
= 5476 1512
imp 9960 89
all 9961
imp 9962 89
spec 6109 5 1857
spec 9961 1 1857
= 9864 9867
+ 1 5476
+ 1 5884
= 9967 9968
= 5476 5884
imp 9969 9970
+ 1 5533
= 9972 13
= 5533 5
imp 9973 9974
all 9975
spec 46 1353 1857
spec 9976 1354 9977
spec 9971 17 9978
= 1 9868
subst 9980 9867 8444 9878 9876
subst 9871 8444 9867 9981 9872
subst 9863 1345 9867 9982 1857
= 1 8575
subst 9984 1342 8526 9889 8578
subst 9866 8526 1342 9985 9887
subst 9866 1342 9867 9983 9986
mp 9966 9979 9987
mp 1355 9965 9988
intro 9989
mp 9963 9964 9990
intro 9991
mp 6111 1857 9992
intro 9993
gen 9994
mp 1348 1857 9995
intro 9996
dne 9997
mp 1519 1857 9998
intro 9999
gen 10000
mp 1351 1857 10001
intro 10002
dne 10003
intro 10004
gen 10005
gen 10006
gen 10007
gen 10008
mp 1366 9959 10009
intro 10010
= 953 117
imp 10012 89
all 10013
imp 10014 89
= 953 1605
imp 10016 89
all 10017
imp 10018 89
= 953 151
imp 10020 89
all 10021
imp 10022 89
= 1344 8472
imp 10024 89
all 10025
imp 10026 89
= 1344 132
imp 10028 89
all 10029
imp 10030 89
imp 10027 10031
imp 9528 10032
= 1511 18
imp 10034 89
all 10035
imp 10036 89
= 1511 17
imp 10038 89
all 10039
imp 10040 89
imp 10037 10041
imp 9569 10042
all 10043
spec 1326 117 1857
spec 10044 17 10045
spec 10033 153 10046
= 153 153
spec 10021 5 1857
refl 153
law 10050
mp 10048 10049 10051
intro 10052
mp 10023 10047 10053
= 321 1328
spec 10017 1 1857
= 951 1
= 1 1605
refl 1328
law 10059
subst 10058 1328 1329 1857 10060
= 1 8709
= 8709 1
+ 0 6306
spec 3 6306 1857
= 8709 2
spec 8121 1 8122
refl 1329
law 10068
subst 10066 321 6306 10067 10069
subst 10063 10064 6306 10065 10070
subst 10062 1329 6306 10071 10069
subst 10057 6306 1329 10072 10067
subst 10057 1329 1328 10061 10073
mp 10055 10056 10074
intro 10075
mp 10019 10054 10076
mp 10015 1857 10077
intro 10078
gen 10079
mp 1332 1857 10080
intro 10081
dne 10082
mp 325 1857 10083
intro 10084
gen 10085
mp 1335 1857 10086
intro 10087
dne 10088
intro 10089
gen 10090
gen 10091
mp 1339 10011 10092
intro 10093
+ 5 17
= 321 10095
imp 10096 89
all 10097
imp 10098 89
= 953 17
imp 10100 89
all 10101
imp 10102 89
= 953 18
imp 10104 89
all 10105
imp 10106 89
imp 10107 8844
imp 10103 10108
= 1344 17
imp 10110 89
all 10111
imp 10112 89
= 1344 18
imp 10114 89
all 10115
imp 10116 89
imp 10117 9528
imp 10113 10118
all 10119
spec 1321 17 1857
spec 10120 1 10121
spec 10109 5 10122
mp 1317 10123 1857
spec 7187 1 7188
subst 8844 8 13 10125 1857
mp 10099 10124 10126
intro 10127
intro 10128
gen 10129
gen 10130
gen 10131
mp 1327 10094 10132
intro 10133
= 953 1396
imp 10135 89
all 10136
= 1344 117
imp 10138 89
all 10139
imp 10140 89
+ 8275 1
= 10142 132
imp 10143 89
all 10144
imp 10145 89
subst 1097 17 0 1857 2959
spec 92 132 1857
subst 9569 0 17 10147 10148
intro 10149
= 118 0
imp 10151 89
all 10152
imp 10153 89
spec 1308 17 1857
+ 0 132
= 8469 10156
imp 10157 89
all 10158
imp 10159 89
+ 0 5
= 8473 10161
imp 10162 89
all 10163
imp 10164 89
= 133 0
imp 10166 89
all 10167
imp 10168 89
imp 10165 10169
= 4799 18
imp 10171 89
all 10172
imp 10173 89
imp 6816 89
all 10175
imp 10176 89
imp 10174 10177
all 10178
spec 171 17 1857
spec 10179 0 10180
spec 10170 117 10181
= 10142 10156
imp 10183 89
all 10184
imp 10185 89
= 8469 8275
imp 10187 89
all 10188
imp 10189 89
= 9458 8294
imp 10191 89
all 10192
imp 10193 89
+ 8294 1
= 10195 5
imp 10196 89
all 10197
imp 10198 89
imp 10199 9466
imp 10194 10200
+ 0 117
spec 9481 1396 9482
spec 10201 10202 10203
= 1343 1396
= 8448 1
imp 10206 9466
spec 115 1343 1857
spec 10207 1396 10208
= 1 8275
refl 1396
law 10211
subst 10210 1396 1343 8488 10212
mp 10205 10209 10213
mp 10190 10204 10214
= 133 10156
imp 10216 89
all 10217
imp 10218 89
= 10195 445
imp 10220 89
all 10221
imp 10222 89
imp 3994 10199
imp 10223 10224
+ 589 445
+ 10226 1
= 10227 17
imp 10228 89
all 10229
imp 10230 89
= 10227 5
imp 10232 89
all 10233
imp 10234 89
imp 113 10235
imp 10231 10236
all 10237
spec 130 1396 1857
spec 10238 117 10239
spec 10225 10202 10240
mp 10146 10241 1857
= 117 10202
imp 3158 3994
spec 115 117 1857
spec 10244 10202 10245
= 1 10156
spec 3 117 1857
refl 10202
law 10249
subst 10247 10202 117 10248 10250
mp 10243 10246 10251
mp 10219 10242 10252
mp 10186 10215 10253
mp 10160 10182 10254
mp 10154 10155 10255
mp 4070 10150 10256
intro 10257
+ 1341 1
= 10259 132
imp 10260 89
all 10261
imp 10262 89
= 10142 1341
imp 10264 89
all 10265
imp 10266 89
= 10195 2214
imp 10268 89
all 10269
imp 10270 89
+ 2214 1
= 10272 5
imp 10273 89
all 10274
imp 10275 89
imp 10276 10199
imp 10271 10277
spec 10238 953 10239
spec 10278 117 10279
= 1396 953
= 8275 1
imp 10282 10199
spec 115 1396 1857
spec 10283 953 10284
= 1 1341
refl 953
law 10287
subst 10286 953 1396 1857 10288
mp 10281 10285 10289
mp 10267 10280 10290
= 4495 132
imp 10292 89
all 10293
imp 10294 89
= 10259 4494
imp 10296 89
all 10297
imp 10298 89
= 10272 5959
imp 10300 89
all 10301
imp 10302 89
+ 5959 1
= 10304 5
imp 10305 89
all 10306
imp 10307 89
imp 10308 10276
imp 10303 10309
+ 2229 1
= 10311 17
imp 10312 89
all 10313
imp 10314 89
= 10311 5
imp 10316 89
all 10317
imp 10318 89
imp 113 10319
imp 10315 10320
all 10321
spec 130 953 1857
spec 10322 951 10323
spec 10310 117 10324
= 4626 589
imp 10326 89
all 10327
imp 10328 89
= 10272 1509
imp 10330 89
all 10331
imp 10332 89
imp 113 10333
imp 10329 10334
= 4683 596
imp 10336 89
all 10337
imp 10338 89
+ 1798 1
= 10340 2212
imp 10341 89
all 10342
imp 10343 89
imp 113 10344
imp 10339 10345
all 10346
= 4746 117
imp 10348 89
all 10349
imp 10350 89
+ 847 1
= 10352 153
imp 10353 89
all 10354
imp 10355 89
imp 113 10356
imp 10351 10357
all 10358
all 10359
spec 162 132 1857
spec 10360 132 10361
spec 10347 1 10362
spec 10335 5 10363
spec 97 132 1857
mp 9498 10364 10365
imp 355 347
spec 211 5 1857
spec 10367 1 10368
mp 205 10369 1857
mp 209 10366 10370
mp 10299 10325 10371
= 951 117
= 4494 1
imp 10374 10308
spec 115 951 1857
spec 10375 117 10376
mp 10373 10377 1857
mp 10295 10372 10378
mp 10263 10291 10379
mp 10146 10258 10380
mp 10141 1857 10381
intro 10382
= 1511 132
imp 10384 89
all 10385
imp 10386 89
spec 10385 1 1857
= 9709 8275
= 8486 4664
= 1509 132
imp 10390 10391
+ 1 1798
= 10393 13
= 1798 5
imp 10394 10395
all 10396
spec 46 1344 1857
spec 10397 117 10398
spec 10392 132 10399
= 1510 1
+ 4494 1344
+ 5959 1509
= 10403 1
* 445 25
* 589 140
= 10406 1
= 10406 1511
refl 10405
law 10409
subst 10408 25 5 1857 10410
subst 10407 1341 8275 1857 10411
= 1 10406
* 589 118
+ 5959 1511
= 10414 10415
all 5714
spec 74 445 1857
spec 10417 17 10418
spec 10416 1 10419
subst 10413 10405 10402 10420 10410
subst 10404 10405 8275 10412 10421
= 1510 8486
= 1 5959
refl 4494
law 10425
subst 10424 4494 132 1857 10426
refl 9709
law 10428
subst 10423 132 4494 10427 10429
subst 10401 10402 8275 10422 10430
mp 10389 10400 10431
mp 10138 10388 10432
intro 10433
mp 10387 1857 10434
intro 10435
gen 10436
mp 112 1857 10437
intro 10438
dne 10439
mp 10141 1857 10440
intro 10441
mp 205 10383 10442
intro 10443
dne 10444
mp 10141 1857 10445
intro 10446
gen 10447
mp 10137 1857 10448
intro 10449
dne 10450
mp 10103 1857 10451
intro 10452
gen 10453
mp 324 1857 10454
intro 10455
dne 10456
intro 10457
intro 10458
gen 10459
gen 10460
gen 10461
mp 1322 10134 10462
intro 10463
mp 1307 6630 1857
mp 102 10465 6676
intro 10466
gen 10467
mp 1309 10464 10468
intro 10469
+ 153 1
= 10471 17
imp 10472 89
all 10473
imp 10474 89
= 118 153
imp 10476 89
all 10477
imp 10478 89
= 133 151
imp 10480 89
all 10481
imp 10482 89
= 152 5
imp 10484 89
all 10485
imp 10486 89
imp 10487 709
imp 10483 10488
imp 113 3994
imp 10177 10490
all 10491
spec 130 17 1857
spec 10492 70 10493
spec 10489 5 10494
= 133 951
imp 10496 89
all 10497
imp 10498 89
imp 312 10499
spec 342 17 1857
spec 10500 1 10501
mp 312 10502 6779
mp 10479 10495 10503
imp 9797 10487
spec 115 70 1857
spec 10505 5 10506
mp 1296 10507 1857
mp 10475 10504 10508
intro 10509
= 153 321
subst 10511 1 0 1857 9812
subst 9797 8254 0 9817 10512
subst 1809 70 0 10513 9813
mp 1684 1857 10514
intro 10515
mp 197 10510 10516
mp 122 1857 10517
intro 10518
gen 10519
mp 1298 1857 10520
intro 10521
dne 10522
intro 10523
intro 10524
gen 10525
gen 10526
mp 1303 10470 10527
intro 10528
+ 635 17
+ 10530 1
= 10531 140
imp 10532 89
all 10533
imp 10534 89
= 1285 10530
imp 10536 89
all 10537
imp 10538 89
s 1529
+ 10540 1
+ 637 117
= 10541 10542
imp 10543 89
all 10544
imp 10545 89
+ 10542 1
= 10547 5
imp 10548 89
all 10549
imp 10550 89
= 10541 5
imp 10552 89
all 10553
imp 10554 89
imp 10551 10555
imp 10546 10556
s 8292
+ 10558 1
= 10559 17
imp 10560 89
all 10561
imp 10562 89
= 10559 5
imp 10564 89
all 10565
imp 10566 89
imp 113 10567
imp 10563 10568
all 10569
+ 276 5
s 140
spec 130 10572 1857
spec 10570 10571 10573
spec 10557 25 10574
= 10572 10571
= 1284 1
imp 10577 10555
spec 115 10572 1857
spec 10578 10571 10579
= 1 10530
s 133
= 636 10582
spec 11 117 1857
spec 10583 5 10584
refl 10571
law 10586
subst 10581 10571 10572 10585 10587
mp 10576 10580 10588
mp 10539 10575 10589
= 1899 132
imp 10591 89
all 10592
imp 10593 89
= 10547 8472
imp 10595 89
all 10596
imp 10597 89
imp 126 10598
imp 10594 10599
= 2437 445
imp 10601 89
all 10602
imp 10603 89
+ 832 17
+ 10605 1
= 10606 552
imp 10607 89
all 10608
imp 10609 89
imp 113 10610
imp 10604 10611
all 10612
= 2454 117
imp 10614 89
all 10615
imp 10616 89
+ 882 17
+ 10618 1
= 10619 140
imp 10620 89
all 10621
imp 10622 89
imp 113 10623
imp 10617 10624
all 10625
all 10626
spec 149 276 1857
spec 10627 17 10628
spec 10613 5 10629
spec 10600 1 10630
mp 1283 10631 1857
mp 113 10632 1857
mp 10535 10590 10633
intro 10634
intro 10635
gen 10636
gen 10637
gen 10638
gen 10639
mp 1295 10529 10640
intro 10641
imp 588 1246
all 10643
all 10644
= 118 635
imp 10646 89
all 10647
imp 10648 89
imp 1236 10649
imp 10645 10650
all 10651
all 10652
all 10653
imp 1278 10654
all 10655
= 7 0
imp 10657 89
all 10658
imp 10659 89
imp 407 10660
imp 588 10661
all 10662
all 10663
imp 1236 10154
imp 10664 10665
all 10666
all 10667
all 10668
ind 1278
imp 4070 89
* 51 17
s 10672
= 7 10673
imp 10674 89
all 10675
imp 10676 89
* 1 10673
+ 10678 5
= 117 10679
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
imp 10677 10684
imp 10685 89
imp 10686 89
all 10687
imp 2511 89
all 10689
imp 10690 89
all 10691
spec 417 5 1857
spec 10692 1 10693
spec 415 0 10694
spec 186 1 1857
= 174 0
imp 10697 89
all 10698
imp 10699 89
imp 102 191
imp 10700 10701
imp 113 9437
imp 9609 10703
all 10704
spec 130 198 1857
spec 10705 0 10706
spec 10702 1 10707
* 51 117
s 10709
= 7 10710
imp 10711 89
all 10712
imp 10713 89
* 1 10710
+ 10715 5
= 132 10716
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
imp 10714 10721
imp 10722 89
imp 10723 10660
imp 1885 10724
imp 821 10660
imp 757 10726
all 10727
spec 10728 0 1857
spec 10725 1 10729
= 0 117
imp 10731 89
= 2 132
imp 10733 89
all 10734
imp 10735 89
spec 6770 117 6771
spec 102 117 1857
mp 10736 10737 10738
= 117 0
subst 196 0 117 1857 6775
mp 10740 1857 10741
intro 10742
mp 10732 10739 10743
mp 440 10730 10744
mp 10686 10745 1857
mp 10660 10708 10746
mp 102 10747 6676
mp 185 10696 10748
intro 10749
dne 10750
mp 10169 1857 10751
intro 10752
gen 10753
mp 10688 10695 10754
intro 10755
dne 10756
mp 10154 1857 10757
intro 10758
spec 102 0 1857
subst 1307 0 17 10147 10760
mp 10154 1857 10761
intro 10762
mp 10671 10759 10763
intro 10764
dne 10765
intro 10766
intro 10767
gen 10768
gen 10769
gen 10770
mp 10669 10670 10771
= 117 198
imp 10773 89
all 10774
spec 203 17 1857
mp 10671 10776 1857
= 133 637
imp 10778 89
all 10779
imp 10780 89
= 8 832
imp 10782 89
all 10783
imp 10784 89
subst 1176 117 198 1857 2954
= 174 635
imp 10787 89
all 10788
imp 10789 89
= 7 461
imp 10791 89
all 10792
imp 10793 89
* 1 461
+ 10795 5
= 589 10796
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
imp 10794 10801
imp 10802 89
imp 2623 37
imp 10803 10804
imp 10790 10805
imp 1258 10806
all 10807
all 10808
all 10809
imp 821 1948
imp 660 10811
all 10812
all 10813
all 2592
= 7 896
imp 10816 89
all 10817
imp 10818 89
imp 407 10819
imp 588 10820
all 10821
all 10822
imp 1236 4558
imp 10823 10824
all 10825
all 10826
all 10827
= 589 400
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
imp 389 10833
imp 10834 89
imp 10835 881
imp 10790 10836
all 10837
all 10838
= 596 691
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
imp 690 10844
imp 10845 89
= 596 717
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
imp 715 10851
imp 10852 89
imp 10853 37
imp 10846 10854
imp 1122 10855
imp 1790 10856
all 10857
all 10858
all 10859
imp 10860 1138
imp 10839 10861
imp 10828 10862
= 7 2053
imp 10864 89
all 10865
imp 10866 89
imp 407 10867
imp 588 10868
all 10869
all 10870
= 118 889
imp 10872 89
all 10873
imp 10874 89
imp 1236 10875
imp 10871 10876
all 10877
all 10878
all 10879
imp 407 2265
imp 1122 10881
all 10882
all 10883
imp 1254 4839
imp 10884 10885
imp 10880 10886
all 10887
= 7 2118
imp 10889 89
all 10890
imp 10891 89
imp 407 10892
imp 588 10893
all 10894
all 10895
= 118 896
imp 10897 89
all 10898
imp 10899 89
imp 1236 10900
imp 10896 10901
all 10902
all 10903
all 10904
imp 407 2735
imp 1122 10906
all 10907
all 10908
= 739 877
imp 10910 89
all 10911
imp 10912 89
imp 1254 10913
imp 10909 10914
imp 10905 10915
all 10916
all 10917
spec 1264 132 1857
spec 10918 1 10919
spec 10888 17 10920
spec 10863 5 10921
mp 10815 10922 1857
imp 2623 881
imp 814 10924
all 10925
all 10926
subst 10927 117 198 1857 1857
mp 10814 10923 10928
= 739 132
imp 10930 89
all 10931
imp 10932 89
= 174 132
imp 10934 89
all 10935
imp 10936 89
imp 605 37
imp 1175 10938
imp 10937 10939
imp 10933 10940
all 10941
all 10942
all 10943
subst 10944 117 198 1857 1857
mp 10810 10929 10945
subst 10785 198 117 10786 10946
mp 10781 1857 10947
intro 10948
gen 10949
mp 10775 10777 10950
intro 10951
dne 10952
mp 10649 1857 10953
intro 10954
= 8 637
imp 10956 89
all 10957
imp 10958 89
spec 102 276 1857
subst 10959 0 17 10147 10960
mp 10649 1857 10961
intro 10962
mp 10671 10955 10963
intro 10964
dne 10965
intro 10966
intro 10967
gen 10968
gen 10969
gen 10970
intro 10971
gen 10972
mp 10656 10772 10973
mp 1279 10642 10974
intro 10975
* 635 17
s 10977
= 7 10978
imp 10979 89
all 10980
imp 10981 89
* 1 10978
+ 10983 5
= 117 10984
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
imp 10982 10989
imp 10990 89
imp 10991 89
all 10992
spec 415 17 10694
= 1 797
= 5 445
imp 10995 10996
imp 10995 89
imp 10998 109
imp 10999 89
imp 10997 11000
imp 11001 89
imp 11002 89
imp 979 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
imp 407 11008
imp 2646 11009
all 11010
all 11011
imp 11012 89
all 11013
imp 11014 89
imp 11015 89
all 11016
* 276 764
s 11018
= 7 11019
imp 11020 89
all 11021
imp 11022 89
* 1 11019
+ 11024 5
= 797 11025
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
imp 11023 11030
imp 11031 89
= 1 889
imp 11033 1015
imp 11033 89
imp 11035 109
imp 11036 89
imp 11034 11037
imp 11038 89
imp 11039 89
imp 11032 11040
imp 11041 89
imp 11042 89
all 11043
imp 11044 89
imp 407 11045
imp 588 11046
all 11047
all 11048
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
= 1 896
imp 11056 1015
imp 11056 89
imp 11058 109
imp 11059 89
imp 11057 11060
imp 11061 89
imp 11062 89
imp 1013 11063
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
imp 407 11068
imp 588 11069
all 11070
all 11071
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
all 11078
* 276 889
s 11080
= 7 11081
imp 11082 89
all 11083
imp 11084 89
* 1 11081
+ 11086 5
= 896 11087
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
imp 11085 11092
imp 11093 89
imp 11094 1022
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
imp 407 11099
imp 588 11100
all 11101
all 11102
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
all 11109
all 11110
= 2053 1006
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
imp 1004 11116
imp 11117 89
imp 11118 1022
imp 11119 89
imp 11120 89
all 11121
imp 11122 89
imp 407 11123
imp 588 11124
all 11125
all 11126
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
all 11133
all 11134
all 11135
spec 1063 17 1857
spec 11136 5 11137
spec 11111 132 11138
spec 11079 1 11139
spec 11055 117 11140
= 1899 832
imp 11142 89
all 11143
imp 11144 89
imp 2646 1226
all 11146
all 11147
imp 2293 1231
imp 1958 11149
all 11150
all 11151
all 11152
imp 11153 89
imp 11148 11154
imp 11155 89
= 4626 596
imp 11157 89
all 11158
imp 11159 89
imp 4687 4682
spec 180 445 1857
spec 11161 589 11162
imp 2511 2580
imp 2293 11164
all 11165
all 11166
= 174 889
imp 11168 89
all 11169
imp 11170 89
imp 11171 2540
imp 893 11172
all 11173
all 11174
all 11175
= 4683 764
imp 11177 89
all 11178
imp 11179 89
imp 11176 11180
imp 11167 11181
imp 11171 10820
all 11183
all 11184
= 174 896
imp 11186 89
all 11187
imp 11188 89
imp 11189 1231
imp 2050 11190
all 11191
all 11192
all 11193
= 4746 797
imp 11195 89
all 11196
imp 11197 89
imp 11194 11198
imp 11185 11199
all 11200
spec 10879 445 1857
spec 11201 5 11202
spec 11182 1 11203
mp 11148 11204 1857
mp 11153 11205 1857
mp 11160 11163 11206
intro 11207
mp 11153 1857 1857
intro 11209
intro 11210
mp 11155 1857 11211
intro 11212
dne 11213
mp 11153 11208 11214
intro 11215
mp 11148 1857 1857
intro 11217
intro 11218
mp 11155 1857 11219
intro 11220
dne 11221
mp 11148 11216 11222
intro 11223
s 2284
= 739 11225
imp 11226 89
all 11227
imp 11228 89
* 1 11225
+ 11230 117
= 445 11231
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
imp 11229 11236
imp 11237 89
= 739 2261
imp 11239 89
all 11240
imp 11241 89
= 174 2261
imp 11243 89
all 11244
imp 11245 89
imp 11246 1202
imp 11242 11247
all 11248
all 11249
all 11250
= 174 877
imp 11252 89
all 11253
imp 11254 89
imp 605 2265
imp 11255 11256
all 11257
all 11258
imp 773 2735
imp 11246 11260
all 11261
all 11262
imp 806 37
imp 11032 11264
imp 3015 11265
imp 2970 11266
all 11267
all 11268
all 11269
* 882 445
s 11271
= 7 11272
imp 11273 89
all 11274
imp 11275 89
* 1 11272
+ 11277 5
= 589 11278
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
imp 11276 11283
imp 11284 89
imp 11033 1075
imp 11286 11037
imp 11287 89
imp 11288 89
imp 11032 11289
imp 11290 89
imp 11291 89
all 11292
imp 11293 89
imp 821 11294
imp 2293 11295
all 11296
all 11297
imp 821 2580
imp 2293 11299
all 11300
all 11301
imp 11171 10805
imp 893 11303
all 11304
all 11305
all 11306
imp 11307 89
imp 11302 11308
imp 11309 89
imp 11298 11310
imp 11285 11311
imp 11270 11312
imp 11263 11313
imp 3015 1127
all 11315
all 11316
= 174 2838
imp 11318 89
all 11319
imp 11320 89
imp 11321 1155
imp 3083 11322
all 11323
all 11324
all 11325
* 877 589
s 11327
= 7 11328
imp 11329 89
all 11330
imp 11331 89
* 1 11328
+ 11333 5
= 596 11334
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
imp 11332 11339
imp 11340 89
imp 2623 1188
imp 11171 11342
all 11343
all 11344
imp 2623 1085
imp 11171 11346
all 11347
all 11348
imp 11189 10939
imp 2050 11350
all 11351
all 11352
all 11353
imp 11354 89
imp 11349 11355
imp 11356 89
imp 11345 11357
imp 11341 11358
imp 11326 11359
imp 11317 11360
all 11361
imp 1153 1126
imp 1122 11363
all 11364
all 11365
* 173 889
s 11367
= 7 11368
imp 11369 89
all 11370
imp 11371 89
* 1 11368
+ 11373 5
= 896 11374
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
imp 11372 11379
imp 11380 89
imp 11381 37
imp 11094 11382
imp 1138 11383
imp 1134 11384
all 11385
all 11386
all 11387
imp 11094 1183
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 605 11393
imp 588 11394
all 11395
all 11396
imp 11397 1210
imp 979 11398
imp 11388 11399
imp 11366 11400
all 11401
all 11402
imp 11381 1126
imp 1122 11404
all 11405
all 11406
* 276 896
s 11408
= 7 11409
imp 11410 89
all 11411
imp 11412 89
* 1 11409
+ 11414 5
= 2053 11415
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
imp 11413 11420
imp 11421 89
* 173 896
s 11423
= 7 11424
imp 11425 89
all 11426
imp 11427 89
* 1 11424
+ 11429 5
= 2053 11430
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
imp 11428 11435
imp 11436 89
imp 11437 37
imp 11422 11438
imp 1138 11439
imp 1134 11440
all 11441
all 11442
all 11443
= 764 598
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
imp 595 11449
imp 11450 89
imp 11422 1183
imp 11452 89
imp 11453 89
all 11454
imp 11455 89
imp 11451 11456
imp 588 11457
all 11458
all 11459
imp 11451 1085
imp 588 11461
all 11462
all 11463
= 797 972
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
imp 970 11469
imp 11470 89
= 797 766
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
imp 763 11476
imp 11477 89
imp 11478 37
imp 11471 11479
imp 757 11480
imp 1200 11481
all 11482
all 11483
all 11484
imp 11485 89
imp 11464 11486
imp 11487 89
imp 11460 11488
imp 11032 11489
imp 11444 11490
imp 11407 11491
all 11492
all 11493
all 11494
imp 11437 1126
imp 1122 11496
all 11497
all 11498
* 276 2053
s 11500
= 7 11501
imp 11502 89
all 11503
imp 11504 89
* 1 11501
+ 11506 5
= 2118 11507
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
imp 11505 11512
imp 11513 89
* 173 2053
s 11515
= 7 11516
imp 11517 89
all 11518
imp 11519 89
* 1 11516
+ 11521 5
= 2118 11522
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
imp 11520 11527
imp 11528 89
imp 11529 37
imp 11514 11530
imp 1138 11531
imp 1134 11532
all 11533
all 11534
all 11535
imp 11514 1183
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
imp 605 11541
imp 588 11542
all 11543
all 11544
imp 11545 1210
imp 1013 11546
imp 11536 11547
imp 11499 11548
all 11549
all 11550
all 11551
all 11552
= 2118 799
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
imp 796 11558
imp 11559 89
imp 11560 1126
imp 1122 11561
all 11562
all 11563
= 2855 1006
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
imp 1004 11569
imp 11570 89
= 2855 1146
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
imp 1144 11576
imp 11577 89
imp 11578 37
imp 11571 11579
imp 1138 11580
imp 1134 11581
all 11582
all 11583
all 11584
= 896 1168
imp 11586 89
all 11587
imp 11588 89
imp 11589 89
imp 1166 11590
imp 11591 89
imp 11571 1183
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
imp 605 11597
imp 588 11598
all 11599
all 11600
imp 11601 1210
imp 11592 11602
imp 11585 11603
imp 11564 11604
all 11605
all 11606
all 11607
all 11608
all 11609
spec 1220 132 1857
spec 11610 117 11611
spec 11553 5 11612
spec 11495 1 11613
spec 11403 445 11614
spec 11362 589 11615
spec 11314 17 11616
mp 11259 11617 1857
mp 11251 11618 1857
mp 11238 11619 1857
mp 11012 11620 1857
mp 11156 11224 11621
mp 4678 1857 11622
intro 11623
gen 11624
mp 11014 1857 11625
intro 11626
dne 11627
mp 11145 1857 11628
intro 11629
gen 11630
mp 11017 11141 11631
intro 11632
dne 11633
mp 641 1857 11634
intro 11635
gen 11636
mp 10993 10994 11637
intro 11638
dne 11639
intro 11640
intro 11641
intro 11642
gen 11643
gen 11644
gen 11645
gen 11646
mp 1265 10976 11647
intro 11648
* 635 889
s 11650
= 7 11651
imp 11652 89
all 11653
imp 11654 89
* 1 11651
+ 11656 5
= 896 11657
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
imp 11655 11662
imp 11663 89
imp 11664 988
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 979 11669
imp 1200 11670
= 174 596
imp 11672 89
all 11673
imp 11674 89
= 1 589
imp 11676 10996
imp 11676 89
imp 11678 109
imp 11679 89
imp 11677 11680
imp 11681 89
imp 11682 89
imp 11422 11683
imp 11684 89
imp 11685 89
all 11686
imp 11687 89
imp 806 11688
imp 11675 11689
all 11690
spec 11691 5 1857
spec 11671 1 11692
mp 588 11693 1857
mp 605 11694 1857
imp 1097 89
= 133 445
imp 11697 89
all 11698
imp 11699 89
= 3990 589
imp 11701 89
all 11702
imp 11703 89
imp 5226 89
all 11705
imp 11706 89
imp 10996 1176
imp 10996 89
imp 11709 1048
imp 11710 89
imp 11708 11711
imp 11712 89
imp 11713 1269
imp 1105 11714
imp 11707 11715
imp 11704 11716
imp 1015 980
imp 1015 89
imp 11719 1048
imp 11720 89
imp 11718 11721
imp 11722 89
imp 11723 2500
imp 11709 11724
imp 4014 11725
imp 11160 11726
all 11727
= 5 596
imp 11729 1045
imp 11729 89
imp 11731 1048
imp 11732 89
imp 11730 11733
imp 11734 89
imp 11735 2211
imp 1074 11736
imp 4548 11737
imp 2588 11738
all 11739
all 11740
spec 1092 132 1857
spec 11741 117 11742
spec 11728 1 11743
spec 11717 5 11744
spec 5004 132 5005
* 832 797
s 11747
= 636 11748
imp 11749 89
all 11750
imp 11751 89
* 1 11748
+ 11753 132
= 889 11754
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
imp 11752 11759
imp 11760 89
= 2437 832
imp 11762 89
all 11763
imp 11764 89
= 2454 882
imp 11766 89
all 11767
imp 11768 89
* 882 889
s 11770
= 7 11771
imp 11772 89
all 11773
imp 11774 89
* 1 11771
+ 11776 5
= 896 11777
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
imp 11775 11782
imp 11783 89
imp 11784 836
imp 11769 11785
imp 11437 1948
imp 11255 11787
all 11788
spec 11789 445 1857
spec 11786 117 11790
spec 97 637 1857
mp 11765 11791 11792
mp 11761 11793 1857
mp 641 11746 11794
mp 11700 11745 11795
spec 335 1 1857
spec 334 132 11797
imp 11664 836
imp 4999 11799
spec 11789 17 1857
spec 11800 1 11801
= 4626 832
imp 11803 89
all 11804
imp 11805 89
= 636 596
imp 11807 89
all 11808
imp 11809 89
imp 4687 8695
imp 11810 11811
= 1899 17
imp 11813 89
all 11814
imp 11815 89
= 1899 5
imp 11817 89
all 11818
imp 11819 89
imp 113 11820
imp 11816 11821
all 11822
spec 130 173 1857
spec 11823 445 11824
spec 11812 637 11825
mp 1200 11826 1857
spec 107 445 1857
mp 11806 11827 11828
mp 1134 11802 11829
mp 1013 11830 1857
mp 1794 11798 11831
mp 3999 11796 11832
= 17 445
spec 9610 445 9611
mp 1200 11835 1857
= 636 1000
imp 11837 89
all 11838
imp 11839 89
+ 1005 132
= 889 11841
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
imp 11840 11846
imp 11847 89
= 117 589
imp 11784 11849
imp 11664 11850
imp 11769 11851
imp 4999 11852
= 1899 877
imp 11854 89
all 11855
imp 11856 89
* 637 896
s 11858
= 7 11859
imp 11860 89
all 11861
imp 11862 89
* 1 11859
+ 11864 5
= 2053 11865
imp 11866 89
all 11867
imp 11868 89
imp 11869 89
imp 11863 11870
imp 11871 89
= 132 5
imp 11437 11873
imp 11872 11874
imp 11255 11875
imp 11857 11876
all 11877
imp 11246 11531
imp 11242 11879
all 11880
all 11881
spec 11882 17 1857
spec 11878 445 11883
spec 11853 117 11884
mp 1134 11885 11829
mp 11765 11886 11792
subst 11664 1 117 1857 1857
mp 11848 11887 11888
mp 11761 11889 1857
mp 11834 11836 11890
intro 11891
mp 11696 11833 11892
mp 1182 11893 1857
intro 11894
mp 1182 1857 1857
intro 11896
intro 11897
mp 1184 1857 11898
intro 11899
dne 11900
mp 1182 11895 11901
intro 11902
mp 1013 1857 1857
intro 11904
intro 11905
mp 1184 1857 11906
intro 11907
dne 11908
mp 1013 11903 11909
intro 11910
mp 1185 11911 1857
mp 588 1857 11912
intro 11913
gen 11914
mp 1187 11695 11915
intro 11916
dne 11917
intro 11918
intro 11919
gen 11920
gen 11921
mp 1196 1857 11922
* 635 764
s 11924
= 7 11925
imp 11926 89
all 11927
imp 11928 89
* 1 11925
+ 11930 5
= 797 11931
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
imp 11929 11936
imp 11937 89
imp 11872 11683
imp 11939 89
imp 11940 89
all 11941
imp 11942 89
imp 11938 11943
imp 11810 11944
imp 11514 1022
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 1153 11950
imp 2646 11951
all 11952
spec 11953 17 1857
spec 11945 1 11954
mp 1200 11955 1857
mp 979 11956 1857
* 635 896
s 11958
= 7 11959
imp 11960 89
all 11961
imp 11962 89
* 1 11959
+ 11964 5
= 2053 11965
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
imp 11963 11970
imp 11971 89
imp 11676 11834
imp 11678 1809
imp 11974 89
imp 11973 11975
imp 11976 89
imp 11977 89
imp 11972 11978
imp 11979 89
imp 11980 89
all 11981
= 174 11019
imp 11983 89
all 11984
imp 11985 89
+ 11024 17
= 797 11987
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
imp 11986 11992
imp 11993 89
= 636 764
imp 11995 89
all 11996
imp 11997 89
* 635 797
s 11999
= 7 12000
imp 12001 89
all 12002
imp 12003 89
* 1 12000
+ 12005 5
= 889 12006
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
imp 12004 12011
imp 12012 89
* 637 2053
s 12014
= 7 12015
imp 12016 89
all 12017
imp 12018 89
* 1 12015
+ 12020 5
= 2118 12021
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
imp 12019 12026
imp 12027 89
imp 12028 1022
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
imp 12013 12033
imp 11998 12034
* 276 2118
s 12036
= 7 12037
imp 12038 89
all 12039
imp 12040 89
* 1 12037
+ 12042 5
= 2855 12043
imp 12044 89
all 12045
imp 12046 89
imp 12047 89
imp 12041 12048
imp 12049 89
= 1 764
imp 12051 11729
imp 12051 89
imp 12053 109
imp 12054 89
imp 12052 12055
imp 12056 89
imp 12057 89
imp 12050 12058
imp 12059 89
imp 12060 89
all 12061
imp 12062 89
imp 11381 12063
imp 2293 12064
all 12065
spec 12066 17 1857
spec 12035 5 12067
mp 2006 12068 1857
mp 11994 12069 1857
= 636 877
imp 12071 89
all 12072
imp 12073 89
= 2437 2261
imp 12075 89
all 12076
imp 12077 89
= 1899 2261
imp 12079 89
all 12080
imp 12081 89
* 832 2053
s 12083
= 7 12084
imp 12085 89
all 12086
imp 12087 89
* 1 12084
+ 12089 5
= 2118 12090
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
imp 12088 12095
imp 12096 89
imp 12028 2934
imp 12097 12098
imp 12082 12099
imp 12078 12100
= 2454 2731
imp 12102 89
all 12103
imp 12104 89
* 882 2118
s 12106
= 7 12107
imp 12108 89
all 12109
imp 12110 89
* 1 12107
+ 12112 5
= 2855 12113
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
imp 12111 12118
imp 12119 89
* 173 2118
s 12121
= 7 12122
imp 12123 89
all 12124
imp 12125 89
* 1 12122
+ 12127 5
= 2855 12128
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
imp 12126 12133
imp 12134 89
imp 12135 3229
imp 12120 12136
imp 3015 12137
imp 12105 12138
all 12139
* 276 2855
s 12141
= 7 12142
imp 12143 89
all 12144
imp 12145 89
* 1 12142
+ 12147 5
= 2903 12148
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
imp 12146 12153
imp 12154 89
* 173 2855
s 12156
= 7 12157
imp 12158 89
all 12159
imp 12160 89
* 1 12157
+ 12162 5
= 2903 12163
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
imp 12161 12168
imp 12169 89
imp 12170 37
imp 12155 12171
imp 11321 12172
imp 3083 12173
all 12174
all 12175
spec 12176 132 1857
spec 12140 117 12177
spec 12101 1 12178
= 4746 877
imp 12180 89
all 12181
imp 12182 89
= 1899 764
imp 12184 89
all 12185
imp 12186 89
= 2437 797
imp 12188 89
all 12189
imp 12190 89
+ 797 1
= 12192 5
imp 12193 89
all 12194
imp 12195 89
imp 12196 2451
imp 12191 12197
spec 2465 596 2466
spec 12198 882 12199
mp 12187 12200 1857
spec 107 596 1857
mp 12183 12201 12202
mp 11857 12179 12203
= 1899 797
imp 12205 89
all 12206
imp 12207 89
imp 12196 11820
imp 12208 12209
= 2437 17
imp 12211 89
all 12212
imp 12213 89
imp 113 2451
imp 12214 12215
all 12216
spec 130 276 1857
spec 12217 596 12218
spec 12210 882 12219
mp 11998 12220 1857
mp 12183 12221 12202
mp 12074 12204 12222
imp 1015 11834
imp 11719 37
imp 12225 89
imp 12224 12226
imp 12227 89
= 17 589
imp 12229 89
= 17 596
imp 12231 11676
imp 12231 89
imp 12233 1045
imp 12234 89
imp 12232 12235
imp 12236 89
imp 11729 11676
imp 12238 11733
imp 12239 89
imp 12240 37
imp 12237 12241
imp 11719 12242
imp 12230 12243
= 117 596
imp 12245 89
= 117 764
imp 12247 1014
imp 12247 89
imp 12249 1097
imp 12250 89
imp 12248 12251
imp 12252 89
= 5 764
imp 12254 1014
imp 12254 89
imp 12256 1048
imp 12257 89
imp 12255 12258
imp 12259 89
imp 12260 1808
imp 12253 12261
imp 11731 12262
imp 12246 12263
all 12264
= 17 764
imp 12266 89
= 17 797
imp 12268 12051
imp 12268 89
imp 12270 1045
imp 12271 89
imp 12269 12272
imp 12273 89
= 5 797
imp 12275 12051
imp 12275 89
imp 12277 1048
imp 12278 89
imp 12276 12279
imp 12280 89
imp 12281 37
imp 12274 12282
imp 12256 12283
imp 12267 12284
all 12285
all 12286
= 17 889
imp 12288 1097
imp 12288 89
imp 12290 1045
imp 12291 89
imp 12289 12292
imp 12293 89
= 5 889
imp 12295 1097
imp 12295 89
imp 12297 1048
imp 12298 89
imp 12296 12299
imp 12300 89
imp 12301 37
imp 12294 12302
imp 1077 12303
imp 1095 12304
all 12305
all 12306
all 12307
spec 1117 589 1857
spec 12308 445 12309
spec 12287 5 12310
spec 12265 1 12311
spec 12244 17 12312
= 132 596
imp 4709 89
imp 2451 12315
spec 194 132 1857
spec 12316 596 12317
mp 12187 12318 1857
* 877 896
s 12320
= 2437 12321
imp 12322 89
all 12323
imp 12324 89
* 1 12321
+ 12326 589
= 2053 12327
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
imp 12325 12332
imp 12333 89
= 2437 11859
imp 12335 89
all 12336
imp 12337 89
+ 11864 589
= 2053 12339
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
imp 12338 12344
imp 12345 89
= 3447 877
imp 12347 89
all 12348
imp 12349 89
= 3464 2261
imp 12351 89
all 12352
imp 12353 89
* 2261 2053
s 12355
= 7 12356
imp 12357 89
all 12358
imp 12359 89
* 1 12356
+ 12361 5
= 2118 12362
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 12360 12367
imp 12368 89
= 445 764
imp 12369 12370
imp 12097 12371
imp 12354 12372
imp 12078 12373
spec 12140 596 12177
spec 12374 445 12375
mp 11857 12376 12203
spec 97 882 1857
mp 12350 12377 12378
subst 12097 5 445 1857 1857
mp 12346 12379 12380
mp 12334 12381 1857
mp 12314 12319 12382
intro 12383
mp 11709 12313 12384
imp 11820 3159
spec 194 117 1857
spec 12386 596 12387
mp 11998 12388 1857
= 2437 11959
imp 12390 89
all 12391
imp 12392 89
+ 11964 589
= 2053 12394
imp 12395 89
all 12396
imp 12397 89
imp 12398 89
imp 12393 12399
imp 12400 89
= 132 764
imp 12369 12402
imp 12028 12403
imp 12354 12404
imp 12082 12405
= 2437 2731
imp 12407 89
all 12408
imp 12409 89
* 832 2118
s 12411
= 7 12412
imp 12413 89
all 12414
imp 12415 89
* 1 12412
+ 12417 5
= 2855 12418
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
imp 12416 12423
imp 12424 89
imp 12135 3157
imp 12425 12426
imp 3015 12427
imp 12410 12428
all 12429
spec 12176 117 1857
spec 12430 596 12431
spec 12406 445 12432
mp 12074 12433 12222
mp 12350 12434 12378
subst 12028 1 445 1857 1857
mp 12401 12435 12436
mp 12334 12437 1857
mp 12245 12389 12438
intro 12439
mp 983 12385 12440
mp 12228 12441 1857
mp 11977 12442 1857
subst 12097 5 1 12443 1857
mp 11872 12223 12444
mp 11972 12445 1857
intro 12446
mp 11977 1857 1857
intro 12448
intro 12449
mp 11979 1857 12450
intro 12451
dne 12452
mp 11977 12447 12453
intro 12454
mp 11972 1857 1857
intro 12456
intro 12457
mp 11979 1857 12458
intro 12459
dne 12460
mp 11972 12455 12461
intro 12462
mp 11980 12463 1857
mp 1044 1857 12464
intro 12465
gen 12466
mp 11982 12070 12467
intro 12468
dne 12469
intro 12470
mp 987 1857 1857
intro 12472
intro 12473
mp 11665 1857 12474
intro 12475
dne 12476
mp 987 12471 12477
intro 12478
mp 11664 1857 1857
intro 12480
intro 12481
mp 11665 1857 12482
intro 12483
dne 12484
mp 11664 12479 12485
intro 12486
mp 11666 12487 1857
mp 2771 1857 12488
intro 12489
gen 12490
mp 11668 11957 12491
intro 12492
dne 12493
intro 12494
intro 12495
intro 12496
intro 12497
gen 12498
gen 12499
gen 12500
mp 1207 11923 12501
intro 12502
intro 12503
intro 12504
intro 12505
intro 12506
gen 12507
gen 12508
gen 12509
gen 12510
gen 12511
gen 12512
gen 12513
mp 1221 11649 12514
intro 12515
mp 1106 1857 1857
intro 12517
intro 12518
mp 1108 1857 12519
intro 12520
dne 12521
mp 1105 12522 1857
mp 1100 1857 1857
intro 12524
intro 12525
mp 1102 1857 12526
intro 12527
dne 12528
mp 1099 12529 1857
subst 1048 1 17 12530 4037
subst 3097 1 5 12523 12531
mp 37 1857 12532
intro 12533
mp 1104 1857 1857
intro 12535
intro 12536
mp 1108 1857 12537
intro 12538
dne 12539
mp 981 12540 1857
subst 3097 1 117 12541 12531
mp 1094 1857 12542
intro 12543
dne 12544
mp 37 1857 12545
intro 12546
mp 1105 12534 12547
intro 12548
dne 12549
mp 37 1857 12550
intro 12551
mp 1098 1857 1857
intro 12553
intro 12554
mp 1102 1857 12555
intro 12556
dne 12557
mp 1096 12558 1857
subst 1048 1 5 12523 4037
subst 1809 1 117 12559 12560
mp 1075 1857 12561
intro 12562
dne 12563
mp 37 1857 12564
intro 12565
subst 1045 5 132 1857 4021
subst 3097 132 5 12567 1857
mp 37 1857 12568
intro 12569
mp 1105 12566 12570
intro 12571
dne 12572
mp 37 1857 12573
intro 12574
mp 1099 12552 12575
intro 12576
dne 12577
intro 12578
intro 12579
intro 12580
intro 12581
gen 12582
gen 12583
gen 12584
gen 12585
gen 12586
mp 1118 12516 12587
intro 12588
= 7 445
imp 12590 89
all 12591
imp 12592 89
mp 1078 1857 1857
intro 12594
intro 12595
mp 1080 1857 12596
intro 12597
dne 12598
mp 1077 12599 1857
subst 1048 1 5 12600 4037
imp 1810 9437
imp 126 12602
spec 215 5 1857
spec 12603 117 12604
mp 1072 12605 1857
mp 1077 12606 1857
subst 12593 5 1 12601 12607
mp 1085 1857 12608
intro 12609
mp 1076 1857 1857
intro 12611
intro 12612
mp 1080 1857 12613
intro 12614
dne 12615
mp 1075 12616 1857
subst 1048 1 17 12617 4037
spec 8818 117 8819
mp 1068 12619 1857
subst 1097 17 117 1857 2959
subst 1809 117 17 12621 1857
mp 1073 1857 12622
intro 12623
mp 1095 12620 12624
subst 12593 17 1 12618 12625
mp 1085 1857 12626
intro 12627
mp 1077 12610 12628
intro 12629
dne 12630
intro 12631
intro 12632
intro 12633
intro 12634
gen 12635
gen 12636
gen 12637
gen 12638
mp 1093 12589 12639
intro 12640
imp 11032 11683
imp 12642 89
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
all 12647
imp 12648 89
imp 239 12649
all 12650
imp 11094 12058
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
imp 407 12656
imp 588 12657
all 12658
all 12659
imp 12660 89
all 12661
imp 12662 89
imp 12663 89
all 12664
imp 12665 89
imp 12651 12666
imp 1014 981
imp 12668 1019
imp 12669 89
imp 12670 89
imp 1013 12671
imp 12672 89
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
all 12677
imp 12678 89
imp 239 12679
all 12680
imp 10995 1015
imp 12682 11000
imp 12683 89
imp 12684 89
imp 11422 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
imp 407 12690
imp 588 12691
all 12692
all 12693
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
imp 12681 12700
all 12701
imp 11094 988
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
imp 239 12710
all 12711
imp 407 11950
imp 588 12713
all 12714
all 12715
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 12712 12722
all 12723
all 12724
= 2053 972
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
imp 970 12730
imp 12731 89
imp 12732 988
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
imp 239 12740
all 12741
imp 11571 1022
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
imp 407 12747
imp 588 12748
all 12749
all 12750
imp 12751 89
all 12752
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
imp 12742 12757
all 12758
all 12759
all 12760
spec 1042 132 1857
spec 12761 117 12762
spec 12725 17 12763
spec 12702 5 12764
spec 12667 1 12765
imp 605 89
all 12767
imp 773 89
all 12769
imp 12770 89
= 797 400
imp 12772 89
all 12773
imp 12774 89
imp 12775 89
imp 389 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
all 12781
spec 417 445 1857
spec 12782 132 12783
spec 12771 1 12784
imp 11938 11683
imp 12786 89
imp 12787 89
all 12788
imp 12789 89
imp 12790 89
all 12791
imp 12792 89
imp 11713 89
all 12794
imp 12229 980
imp 12230 1048
imp 12797 89
imp 12796 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
imp 12245 1045
imp 12246 1048
imp 12805 89
imp 12804 12806
imp 12807 89
imp 12808 89
all 12809
imp 12810 89
all 12811
spec 1058 1 1857
spec 1057 132 12813
spec 12812 117 12814
spec 12803 1 12815
* 637 797
s 12817
= 7 12818
imp 12819 89
all 12820
imp 12821 89
* 1 12818
+ 12823 5
= 889 12824
imp 12825 89
all 12826
imp 12827 89
imp 12828 89
imp 12822 12829
imp 12830 89
imp 12831 1022
imp 12832 89
imp 12833 89
all 12834
imp 12835 89
imp 12836 89
all 12837
imp 12838 89
spec 12837 1 1857
= 174 966
imp 12841 89
all 12842
imp 12843 89
+ 971 17
= 764 12845
imp 12846 89
all 12847
imp 12848 89
imp 12849 89
imp 12844 12850
imp 12851 89
imp 12852 12794
imp 12853 89
spec 12788 5 1857
mp 12852 1857 1857
mp 11713 12856 1857
intro 12857
mp 12854 12855 12858
intro 12859
mp 12790 12840 12860
intro 12861
mp 12839 1857 12862
intro 12863
gen 12864
mp 12795 12816 12865
intro 12866
dne 12867
mp 12793 1857 12868
intro 12869
gen 12870
mp 12768 12785 12871
intro 12872
dne 12873
intro 12874
gen 12875
mp 998 12766 12876
gen 12877
gen 12878
gen 12879
gen 12880
gen 12881
mp 1064 12641 12882
intro 12883
imp 2771 89
imp 2771 1048
= 1 1
imp 12885 12887
imp 12888 89
imp 12886 12889
imp 12890 89
spec 1053 1 1857
mp 2771 1857 1857
intro 12893
dne 12894
intro 12895
mp 12886 1857 12896
intro 4037
mp 12888 12897 12898
intro 12899
mp 12891 12892 12900
intro 12901
mp 1055 1857 12902
intro 12903
= 5 5
imp 2771 12905
imp 12885 109
imp 12907 89
imp 12906 12908
imp 12909 89
spec 1053 5 1857
intro 4021
mp 12906 1857 12912
mp 12907 12913 12896
intro 12914
mp 12910 12911 12915
intro 12916
mp 1055 1857 12917
intro 12918
mp 12885 12904 12919
intro 12920
dne 12921
gen 12922
gen 12923
gen 12924
gen 12925
mp 1059 12884 12926
intro 12927
= 7 173
imp 12929 89
all 12930
imp 12931 89
imp 12932 996
all 12933
imp 1122 1028
all 12935
all 12936
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
imp 12934 12943
imp 1038 12944
all 12945
imp 1175 1183
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
all 12952
imp 12953 89
imp 10660 12954
all 12955
imp 407 12646
imp 10700 12957
all 12958
all 12959
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12956 12966
ind 1038
= 0 400
imp 12969 89
all 12970
imp 12971 89
imp 12972 89
imp 389 12973
imp 12974 89
imp 12975 993
imp 10700 12976
all 12977
all 12978
imp 12979 89
all 12980
imp 12981 89
spec 12964 0 1857
* 173 0
s 12984
= 7 12985
imp 12986 89
all 12987
imp 12988 89
* 1 12985
+ 12990 5
= 0 12991
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
imp 12989 12996
imp 12997 89
imp 12998 12951
imp 10700 12999
all 13000
all 13001
spec 12980 0 1857
= 174 17
imp 13004 89
all 13005
imp 13006 89
spec 186 5 1857
= 739 0
imp 13009 89
all 13010
imp 13011 89
imp 102 9437
imp 13012 13013
= 636 17
imp 13015 89
all 13016
imp 13017 89
imp 113 8695
imp 13018 13019
all 13020
spec 130 6 1857
spec 13021 0 13022
spec 13014 5 13023
mp 10700 13024 1857
mp 6548 13025 6626
mp 13007 13008 13026
intro 13027
dne 13028
intro 13029
intro 13030
gen 13031
gen 13032
mp 13002 13003 13033
intro 13034
mp 12982 12983 13035
intro 13036
intro 13037
mp 12967 12968 13038
imp 369 12649
spec 13040 1 1857
imp 126 191
imp 814 13042
spec 10705 5 10706
spec 13043 6 13044
mp 239 13045 1857
mp 9429 13046 9442
mp 12932 13041 13047
intro 13048
gen 13049
mp 998 1857 13050
imp 1138 12657
all 13052
all 13053
imp 13054 89
all 13055
imp 13056 89
imp 13057 89
all 13058
imp 13059 89
= 174 882
imp 13061 89
all 13062
imp 13063 89
imp 10995 12254
imp 13065 11000
imp 13066 89
imp 13067 89
imp 11422 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
imp 407 13073
imp 13064 13074
all 13075
all 13076
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
all 13081
imp 13082 89
* 637 764
s 13084
= 7 13085
imp 13086 89
all 13087
imp 13088 89
* 1 13085
+ 13090 5
= 797 13091
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
imp 13089 13096
imp 13097 89
imp 13098 11683
imp 13099 89
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
all 13104
= 739 276
imp 13106 89
all 13107
imp 13108 89
imp 1027 89
all 13110
imp 13111 89
imp 1126 13112
spec 13113 17 1857
spec 97 173 1857
mp 13109 13114 13115
imp 11033 12275
imp 13117 11037
imp 13118 89
imp 13119 89
imp 11514 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
imp 407 13125
imp 11255 13126
all 13127
all 13128
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
all 13133
imp 13134 89
s 1949
= 739 13136
imp 13137 89
all 13138
imp 13139 89
* 1 13136
+ 13141 117
= 17 13142
imp 13143 89
all 13144
imp 13145 89
imp 13146 89
imp 13140 13147
imp 13148 89
imp 605 407
imp 2646 13150
all 13151
all 13152
imp 13153 89
imp 13149 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
all 13160
s 883
= 739 13162
imp 13163 89
all 13164
imp 13165 89
* 1 13162
+ 13167 117
= 17 13168
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
imp 13166 13173
imp 13174 89
imp 2293 774
all 13176
all 13177
imp 13178 89
imp 13175 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
imp 806 407
imp 757 13188
all 13189
all 13190
imp 13191 89
imp 753 13192
imp 13193 89
imp 13194 89
all 13195
imp 13196 89
imp 13197 89
all 13198
imp 13199 89
all 13200
= 889 766
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
imp 763 13206
imp 13207 89
imp 13208 407
imp 757 13209
all 13210
all 13211
imp 13212 89
imp 753 13213
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
all 13221
all 13222
spec 789 17 1857
spec 13223 5 13224
spec 13201 117 13225
spec 13187 1 13226
imp 11056 12295
imp 13228 11060
imp 13229 89
imp 13230 89
imp 12050 13231
imp 13232 89
imp 13233 89
all 13234
imp 13235 89
imp 407 13236
imp 11246 13237
all 13238
all 13239
imp 13240 89
all 13241
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
= 1 2053
= 5 896
imp 13247 13248
imp 13247 89
imp 13250 109
imp 13251 89
imp 13249 13252
imp 13253 89
imp 13254 89
imp 12155 13255
imp 13256 89
imp 13257 89
all 13258
imp 13259 89
imp 407 13260
imp 3015 13261
all 13262
all 13263
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
all 13268
imp 13269 89
imp 2511 13236
imp 11246 13271
all 13272
all 13273
imp 13274 89
all 13275
imp 13276 89
spec 13268 5 1857
spec 13275 1 1857
* 635 2118
s 13280
= 7 13281
imp 13282 89
all 13283
imp 13284 89
* 1 13281
+ 13286 5
= 2855 13287
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
imp 13285 13292
imp 13293 89
imp 13294 13231
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
imp 979 13299
imp 1958 13300
imp 806 13260
imp 11171 13302
all 13303
spec 13304 5 1857
spec 13301 1 13305
mp 2646 13306 1857
imp 806 2623
imp 11171 13308
all 13309
all 13310
imp 1153 605
imp 11189 13312
all 13313
all 13314
imp 698 979
imp 1958 13316
imp 13315 13317
= 174 2053
imp 13319 89
all 13320
imp 13321 89
imp 11381 773
imp 13322 13323
all 13324
all 13325
imp 2623 806
imp 11171 13327
imp 13326 13328
all 13329
imp 11437 806
imp 588 13331
all 13332
all 13333
imp 605 1153
imp 814 13335
imp 13334 13336
all 13337
all 13338
= 889 598
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
imp 595 13344
imp 13345 89
imp 11529 13346
imp 588 13347
all 13348
all 13349
= 764 717
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
imp 715 13355
imp 13356 89
imp 13357 11381
imp 814 13358
imp 13350 13359
all 13360
all 13361
all 13362
imp 12135 605
imp 588 13364
all 13365
all 13366
imp 821 11437
imp 814 13368
imp 13367 13369
all 13370
all 13371
all 13372
all 13373
= 2903 799
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
imp 796 13379
imp 13380 89
imp 13381 605
imp 588 13382
all 13383
all 13384
= 2118 598
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
imp 595 13390
imp 13391 89
imp 821 13392
imp 814 13393
imp 13385 13394
all 13395
all 13396
all 13397
all 13398
all 13399
spec 830 589 1857
spec 13400 445 13401
spec 13374 117 13402
spec 13363 17 13403
spec 13339 596 13404
spec 13330 5 13405
spec 13318 1 13406
mp 13311 13407 1857
mp 2646 13408 1857
mp 407 13409 1857
mp 605 13307 13410
intro 13411
spec 12603 596 12604
= 739 6
imp 13414 89
all 13415
imp 13416 89
imp 13417 126
spec 335 5 1857
spec 13418 596 13419
mp 11255 13420 1857
mp 4548 13413 13421
mp 11731 13422 1857
mp 2646 13412 13423
mp 13125 1857 13424
intro 13425
imp 11056 12288
imp 11058 1809
imp 13428 89
imp 13427 13429
imp 13430 89
imp 13431 89
imp 12135 13432
imp 13433 89
imp 13434 89
all 13435
imp 13436 89
subst 1045 5 596 1857 4021
* 2731 2118
s 13439
= 7 13440
imp 13441 89
all 13442
imp 13443 89
* 1 13440
+ 13445 5
= 2855 13446
imp 13447 89
all 13448
imp 13449 89
imp 13450 89
imp 13444 13451
imp 13452 89
imp 13453 13231
imp 13454 89
imp 13455 89
all 13456
imp 13457 89
* 877 117
s 13459
= 7 13460
imp 13461 89
all 13462
imp 13463 89
* 1 13460
+ 13465 5
= 132 13466
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
imp 13464 13471
imp 13472 89
= 1899 13460
imp 13474 89
all 13475
imp 13476 89
+ 13465 445
= 132 13478
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
imp 13477 13483
imp 13484 89
* 2261 132
s 13486
= 2437 13487
imp 13488 89
all 13489
imp 13490 89
* 1 13487
+ 13492 589
= 445 13493
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
imp 13491 13498
imp 13499 89
= 7 13487
imp 13501 89
all 13502
imp 13503 89
+ 13492 5
= 445 13505
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
imp 13504 13510
imp 13511 89
imp 13512 4709
imp 13500 13513
* 2731 445
s 13515
= 174 13516
imp 13517 89
all 13518
imp 13519 89
* 1 13516
+ 13521 17
= 589 13522
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
imp 13520 13527
imp 13528 89
= 7 13516
imp 13530 89
all 13531
imp 13532 89
+ 13521 5
= 589 13534
imp 13535 89
all 13536
imp 13537 89
imp 13538 89
imp 13533 13539
imp 13540 89
imp 13541 109
imp 13529 13542
all 13543
= 174 1162
imp 13545 89
all 13546
imp 13547 89
+ 1167 17
= 596 13549
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
imp 13548 13554
imp 13555 89
imp 1175 109
imp 13556 13557
all 13558
all 13559
= 764 539
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
imp 537 13565
imp 13566 89
= 764 691
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
imp 690 13572
imp 13573 89
imp 13574 109
imp 13567 13575
all 13576
all 13577
all 13578
spec 704 117 1857
spec 13579 17 13580
spec 13560 596 13581
spec 13544 132 13582
spec 13514 1 13583
mp 13485 13584 1857
= 174 502
imp 13586 89
all 13587
imp 13588 89
* 1 502
+ 13590 17
= 445 13591
imp 13592 89
all 13593
imp 13594 89
imp 13595 89
imp 13589 13596
imp 13597 89
subst 13598 5 596 1857 1857
mp 13473 13585 13599
subst 13458 132 1 13600 1857
subst 13437 596 5 13438 13601
mp 13125 1857 13602
intro 13603
mp 11731 13426 13604
intro 13605
dne 13606
intro 13607
intro 13608
gen 13609
gen 13610
mp 13129 13279 13611
intro 13612
mp 13277 13278 13613
intro 13614
intro 13615
mp 13153 1857 1857
intro 13617
intro 13618
mp 13155 1857 13619
intro 13620
dne 13621
mp 13153 13616 13622
intro 13623
mp 13149 1857 1857
intro 13625
intro 13626
mp 13155 1857 13627
intro 13628
dne 13629
mp 13149 13624 13630
intro 13631
mp 13156 13632 1857
mp 13270 1857 13633
intro 13634
gen 13635
mp 13158 1857 13636
intro 13637
dne 13638
mp 13246 1857 13639
intro 13640
gen 13641
mp 13161 13227 13642
intro 13643
dne 13644
mp 13135 1857 13645
intro 13646
gen 13647
mp 13105 13116 13648
intro 13649
dne 13650
mp 13083 1857 13651
intro 13652
gen 13653
mp 1033 1857 13654
intro 13655
dne 13656
mp 13060 1857 13657
intro 13658
gen 13659
mp 1036 13051 13660
intro 13661
dne 13662
intro 13663
intro 13664
gen 13665
mp 12946 13039 13666
gen 13667
gen 13668
gen 13669
gen 13670
mp 1043 12928 13671
intro 13672
+ 522 9787
+ 5 321
= 13674 13675
imp 13676 89
all 13677
imp 13678 89
spec 959 0 1857
+ 935 8254
+ 1 69
= 13681 13682
spec 13677 5 1857
= 13674 1
+ 1 6426
+ 5 429
= 1 13687
= 13687 8
refl 13682
law 13690
subst 13689 69 6426 6438 13691
subst 13688 13682 13686 13692 13691
+ 13686 0
add0 13686
law 13695
+ 13686 8254
+ 5 1692
+ 13698 9787
+ 13698 1
= 13699 13700
refl 13697
law 13702
subst 13701 8254 0 9817 13703
+ 1 9787
= 13674 13705
= 522 1
+ 6426 1
+ 1692 1
+ 1 1692
= 13709 13710
spec 15 6426 1857
spec 13711 1 13712
= 522 13
refl 935
law 13715
subst 13714 69 6426 6438 13716
subst 13707 13708 13686 13713 13717
refl 13681
law 13719
subst 13706 935 13686 13718 13720
subst 13685 13697 13694 13704 13721
subst 13685 13694 13686 13696 13722
subst 13685 13686 13682 13693 13723
mp 13683 13684 13724
intro 13725
mp 13679 13680 13726
intro 13727
gen 13728
gen 13729
gen 13730
mp 964 13673 13731
intro 13732
spec 419 1 1857
mp 312 13734 1857
= 10471 132
imp 13736 89
imp 1085 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
= 935 445
imp 13746 89
imp 500 13747
imp 13748 89
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
all 13753
imp 13754 89
subst 1045 5 198 1857 4021
* 173 1
+ 13757 5
= 13758 132
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
imp 12932 13763
imp 13764 89
imp 13765 89
all 13766
spec 382 1 1857
spec 381 17 13768
= 2160 445
imp 13770 89
imp 1126 13771
imp 13772 89
imp 13773 89
all 13774
imp 13775 89
imp 13776 89
all 13777
imp 13778 89
= 1998 589
imp 13780 89
imp 1794 13781
imp 13782 89
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
all 13787
imp 13788 89
spec 13787 1 1857
imp 660 13760
imp 13791 89
spec 13774 5 1857
mp 660 1857 1857
mp 13759 13794 1857
intro 13795
mp 13792 13793 13796
intro 13797
mp 13776 13790 13798
intro 13799
mp 13789 1857 13800
intro 13801
gen 13802
mp 13761 1857 13803
intro 13804
dne 13805
intro 13806
mp 13762 1857 1857
intro 13808
intro 13809
mp 13764 1857 13810
intro 13811
dne 13812
mp 13762 13807 13813
intro 13814
mp 12932 1857 1857
intro 13816
intro 13817
mp 13764 1857 13818
intro 13819
dne 13820
mp 12932 13815 13821
intro 13822
mp 13765 13823 1857
mp 13779 1857 13824
intro 13825
gen 13826
mp 13767 13769 13827
intro 13828
dne 13829
subst 13755 198 5 13756 13830
mp 13745 1857 13831
intro 13832
gen 13833
mp 201 13735 13834
intro 13835
dne 13836
intro 13837
gen 13838
gen 13839
mp 948 13733 13840
intro 13841
imp 12932 874
all 13843
imp 1122 920
all 13845
all 13846
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
imp 13844 13853
imp 930 13854
all 13855
imp 10660 2030
all 13857
imp 10700 1984
all 13859
all 13860
imp 13861 89
all 13862
imp 13863 89
imp 13864 89
all 13865
imp 13866 89
imp 13858 13867
ind 930
imp 12975 871
imp 10700 13870
all 13871
all 13872
imp 13873 89
all 13874
imp 13875 89
spec 13865 0 1857
imp 12998 2027
imp 10700 13878
all 13879
all 13880
spec 13874 0 1857
mp 13881 13882 13033
intro 13883
mp 13876 13877 13884
intro 13885
intro 13886
mp 13868 13869 13887
imp 1983 89
all 13889
imp 13890 89
imp 369 13891
spec 13892 1 1857
mp 12932 13893 13047
intro 13894
gen 13895
mp 876 1857 13896
imp 407 2635
imp 1138 13898
all 13899
all 13900
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
imp 407 2763
imp 13064 13908
all 13909
all 13910
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
all 13915
imp 13916 89
imp 919 89
all 13918
imp 13919 89
imp 1126 13920
spec 13921 17 1857
mp 13109 13922 13115
= 2844 117
imp 13924 89
imp 2842 13925
imp 13926 89
imp 13927 2870
imp 13928 89
imp 13929 89
all 13930
imp 13931 89
imp 13932 89
all 13933
imp 13934 89
imp 407 13935
imp 11255 13936
all 13937
all 13938
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
all 13943
imp 13944 89
imp 407 2926
imp 11246 13946
all 13947
all 13948
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
+ 3538 1
= 13956 117
imp 13957 89
imp 3215 13958
imp 13959 89
= 739 2903
imp 13961 89
all 13962
imp 13963 89
+ 3220 3174
+ 132 3176
= 13965 13966
imp 13967 89
all 13968
imp 13969 89
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
imp 13964 13974
imp 13975 89
imp 13976 89
imp 13960 13977
imp 13978 89
imp 13979 89
all 13980
imp 13981 89
imp 13982 89
all 13983
imp 13984 89
imp 407 13985
imp 3015 13986
all 13987
all 13988
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
imp 2511 2926
imp 11246 13996
all 13997
all 13998
imp 13999 89
all 14000
imp 14001 89
spec 13993 5 1857
spec 14000 1 1857
= 2892 132
imp 14005 89
imp 2890 14006
imp 14007 89
imp 14008 2918
imp 14009 89
imp 14010 89
all 14011
imp 14012 89
imp 14013 89
all 14014
imp 14015 89
imp 979 14016
imp 1958 14017
imp 806 13985
imp 11171 14019
all 14020
spec 14021 5 1857
spec 14018 1 14022
mp 2646 14023 1857
mp 605 14024 13410
intro 14025
mp 2646 14026 13423
mp 13935 1857 14027
intro 14028
= 2892 17
imp 14030 89
imp 2890 14031
imp 14032 89
= 636 2855
imp 14034 89
all 14035
imp 14036 89
+ 445 2906
= 2905 14038
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
imp 14037 14046
imp 14047 89
imp 14048 89
imp 14033 14049
imp 14050 89
imp 14051 89
all 14052
imp 14053 89
imp 14054 89
all 14055
imp 14056 89
= 2892 889
imp 14058 89
imp 2890 14059
imp 14060 89
imp 14061 2918
imp 14062 89
imp 14063 89
all 14064
imp 14065 89
imp 14066 89
all 14067
imp 14068 89
subst 14069 132 1 13600 1857
subst 14057 596 5 13438 14070
mp 13935 1857 14071
intro 14072
mp 11731 14029 14073
intro 14074
dne 14075
intro 14076
intro 14077
gen 14078
gen 14079
mp 13939 14004 14080
intro 14081
mp 14002 14003 14082
intro 14083
intro 14084
mp 13153 14085 13622
intro 14086
mp 13149 14087 13630
intro 14088
mp 13156 14089 1857
mp 13995 1857 14090
intro 14091
gen 14092
mp 13158 1857 14093
intro 14094
dne 14095
mp 13955 1857 14096
intro 14097
gen 14098
mp 13161 13227 14099
intro 14100
dne 14101
mp 13945 1857 14102
intro 14103
gen 14104
mp 2206 13923 14105
intro 14106
dne 14107
mp 13917 1857 14108
intro 14109
gen 14110
mp 925 1857 14111
intro 14112
dne 14113
mp 13907 1857 14114
intro 14115
gen 14116
mp 928 13897 14117
intro 14118
dne 14119
intro 14120
intro 14121
gen 14122
mp 13856 13888 14123
gen 14124
gen 14125
gen 14126
mp 934 13842 14127
intro 14128
imp 979 89
all 14130
imp 806 89
all 14132
imp 14133 89
= 889 400
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
imp 389 14139
imp 14140 89
imp 14141 89
all 14142
imp 14143 89
all 14144
spec 417 589 1857
spec 14145 445 14146
spec 14134 5 14147
= 174 461
imp 14149 89
all 14150
imp 14151 89
+ 10795 17
= 589 14153
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
imp 14152 14158
imp 14159 89
= 174 2800
imp 14161 89
all 14162
imp 14163 89
+ 2805 17
= 596 14165
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
imp 14164 14170
imp 14171 89
= 7 2800
imp 14173 89
all 14174
imp 14175 89
+ 2805 5
= 596 14177
imp 14178 89
all 14179
imp 14180 89
imp 14181 89
imp 14176 14182
imp 14183 89
imp 14184 109
imp 14172 14185
= 174 2824
imp 14187 89
all 14188
imp 14189 89
+ 2829 17
= 764 14191
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
imp 14190 14196
imp 14197 89
imp 2837 109
imp 14198 14199
all 14200
imp 11032 109
imp 11994 14202
all 14203
all 14204
= 889 539
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
imp 537 14210
imp 14211 89
= 889 691
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
imp 690 14217
imp 14218 89
imp 14219 109
imp 14212 14220
all 14221
all 14222
all 14223
spec 704 445 1857
spec 14224 132 14225
spec 14205 17 14226
spec 14201 1 14227
spec 14186 5 14228
= 636 445
imp 14230 89
all 14231
imp 14232 89
imp 11938 14184
imp 14233 14234
imp 1153 773
imp 757 14236
all 14237
spec 14238 17 1857
spec 14235 1 14239
mp 10933 14240 1857
mp 979 14241 1857
mp 10803 14229 14242
mp 14160 14243 1857
subst 11938 1 5 14244 1857
mp 12852 1857 14245
intro 14246
gen 14247
mp 14131 14148 14248
intro 14249
dne 14250
intro 14251
intro 14252
intro 14253
gen 14254
gen 14255
gen 14256
gen 14257
gen 14258
gen 14259
gen 14260
mp 831 14129 14261
intro 14262
imp 444 351
imp 312 14264
all 14265
= 9499 5
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
imp 14266 14271
imp 14272 89
imp 14273 89
imp 312 14274
imp 14275 89
imp 14276 89
all 14277
+ 589 117
+ 14279 1
= 14280 5
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
imp 354 14285
imp 14286 89
imp 14287 89
imp 312 14288
imp 14289 89
imp 14290 89
all 14291
imp 14292 89
spec 364 118 1857
spec 14293 5 14294
s 837
= 636 14296
imp 14297 89
all 14298
imp 14299 89
* 1 14296
+ 14301 132
= 17 14302
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
imp 14300 14307
imp 14308 89
imp 11675 13188
all 14310
all 14311
imp 14312 89
imp 14309 14313
imp 14314 89
imp 14315 89
all 14316
imp 14317 89
imp 14318 89
all 14319
imp 14320 89
imp 773 724
imp 757 14322
all 14323
all 14324
imp 14325 89
all 14326
imp 3999 351
imp 312 14328
all 14329
imp 806 724
imp 11675 14331
all 14332
all 14333
imp 14334 89
all 14335
imp 14336 89
imp 4630 14337
imp 14330 14338
imp 312 14339
imp 1153 724
imp 588 14341
all 14342
all 14343
imp 14344 89
all 14345
imp 14346 89
imp 4687 14347
imp 354 14348
imp 312 14349
all 14350
= 4746 5
imp 14352 89
all 14353
imp 14354 89
= 896 598
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
imp 595 14360
imp 14361 89
imp 14362 724
imp 588 14363
all 14364
all 14365
imp 14366 89
all 14367
imp 14368 89
imp 14355 14369
imp 354 14370
imp 312 14371
all 14372
all 14373
spec 737 132 1857
spec 14374 117 14375
spec 14351 17 14376
spec 14340 1 14377
mp 312 14378 1857
mp 14266 14379 1857
= 3990 8343
imp 14381 89
all 14382
imp 14383 89
= 4626 14279
imp 14385 89
all 14386
imp 14387 89
imp 14284 4630
imp 14388 14389
imp 4739 89
all 14391
imp 14392 89
imp 113 4687
imp 14393 14394
all 14395
spec 130 132 1857
spec 14396 8472 14397
spec 14390 1 14398
= 8472 8472
spec 14382 5 1857
refl 8472
law 14402
mp 14400 14401 14403
intro 14404
mp 14384 14399 14405
mp 14270 14406 1857
mp 3994 14380 14407
= 1899 13136
imp 14409 89
all 14410
imp 14411 89
+ 13141 445
= 17 14413
imp 14414 89
all 14415
imp 14416 89
imp 14417 89
imp 14412 14418
imp 14419 89
imp 1153 407
imp 2646 14421
all 14422
all 14423
imp 14424 89
imp 14420 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
all 14431
imp 14432 89
s 2314
= 636 14434
imp 14435 89
all 14436
imp 14437 89
* 1 14434
+ 14439 132
= 5 14440
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
imp 14438 14445
imp 14446 89
= 132 2616
imp 14448 89
all 14449
imp 14450 89
imp 14451 89
imp 2614 14452
imp 14453 89
= 117 2616
imp 14455 89
all 14456
imp 14457 89
imp 14458 89
imp 2614 14459
imp 14460 89
imp 14454 14461
imp 11675 14462
all 14463
all 14464
imp 14465 89
imp 14447 14466
imp 14467 89
imp 14468 89
all 14469
imp 3999 493
imp 312 14471
all 14472
= 8 589
imp 14474 89
all 14475
imp 14476 89
imp 14477 574
imp 312 14478
all 14479
= 174 11225
imp 14481 89
all 14482
imp 14483 89
+ 11230 17
= 5 14485
imp 14486 89
all 14487
imp 14488 89
imp 14489 89
imp 14484 14490
imp 14491 89
= 445 598
imp 14493 89
all 14494
imp 14495 89
imp 14496 89
imp 595 14497
imp 14498 89
imp 14499 612
imp 2646 14500
all 14501
all 14502
imp 14503 89
imp 14492 14504
imp 14505 89
imp 14506 89
all 14507
imp 14508 89
imp 347 14509
imp 14480 14510
imp 570 14511
imp 347 449
imp 312 14513
all 14514
= 5 14153
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
imp 14152 14520
imp 14521 89
= 589 766
imp 14523 89
all 14524
imp 14525 89
imp 14526 89
imp 763 14527
imp 14528 89
= 117 766
imp 14530 89
all 14531
imp 14532 89
imp 14533 89
imp 763 14534
imp 14535 89
imp 14529 14536
imp 588 14537
all 14538
all 14539
imp 14540 89
imp 14522 14541
imp 14542 89
imp 14543 89
all 14544
imp 14545 89
imp 444 14546
imp 14515 14547
imp 440 14548
all 14549
spec 628 1 1857
spec 627 5 14551
spec 14550 117 14552
spec 14512 17 14553
mp 308 14554 1857
mp 14473 14555 1857
= 14280 17
imp 14557 89
all 14558
imp 14559 89
= 118 14279
imp 14561 89
all 14562
imp 14563 89
+ 596 132
= 133 14565
imp 14566 89
all 14567
imp 14568 89
+ 14565 1
= 14570 5
imp 14571 89
all 14572
imp 14573 89
imp 14574 709
imp 14569 14575
spec 10492 8343 10493
spec 14576 5 14577
= 8392 8343
spec 14562 445 1857
spec 4604 445 4605
mp 14579 14580 14581
intro 14582
mp 14564 14578 14583
mp 14560 14584 1857
mp 122 14556 14585
= 2437 13162
imp 14587 89
all 14588
imp 14589 89
+ 13167 589
= 17 14591
imp 14592 89
all 14593
imp 14594 89
imp 14595 89
imp 14590 14596
imp 14597 89
imp 11381 407
imp 2293 14599
all 14600
all 14601
imp 14602 89
imp 14598 14603
imp 14604 89
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
spec 14609 1 1857
imp 806 14461
imp 11675 14613
all 14614
all 14615
imp 14616 89
imp 14447 14617
imp 14618 89
spec 14428 17 1857
mp 14447 1857 1857
= 445 1168
imp 14622 89
all 14623
imp 14624 89
imp 14625 89
imp 1166 14626
imp 14627 89
= 132 1168
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
imp 1166 14633
imp 14634 89
imp 14628 14635
imp 846 14636
= 445 766
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
imp 763 14642
imp 14643 89
imp 14529 14644
imp 2293 14645
all 14646
spec 14647 5 1857
spec 14637 1 14648
mp 11675 14649 1857
imp 1013 14628
imp 846 14651
imp 11381 14529
imp 2293 14653
all 14654
spec 14655 5 1857
spec 14652 1 14656
mp 11675 14657 1857
mp 806 14658 1857
mp 14454 14650 14659
intro 14660
intro 14661
gen 14662
gen 14663
mp 14616 14621 14664
intro 14665
mp 14619 14620 14666
intro 14667
mp 14430 14612 14668
intro 14669
intro 14670
mp 14465 1857 1857
intro 14672
intro 14673
mp 14467 1857 14674
intro 14675
dne 14676
mp 14465 14671 14677
intro 14678
intro 14621
intro 14680
mp 14467 1857 14681
intro 14682
dne 14683
mp 14447 14679 14684
intro 14685
mp 14468 14686 1857
mp 14611 1857 14687
intro 14688
gen 14689
mp 14470 14586 14690
intro 14691
dne 14692
mp 14433 1857 14693
intro 14694
gen 14695
mp 14327 14408 14696
intro 14697
dne 14698
intro 14699
mp 14270 1857 1857
intro 14701
intro 14702
mp 14272 1857 14703
intro 14704
dne 14705
mp 14270 14700 14706
intro 14707
mp 14266 1857 1857
intro 14709
intro 14710
mp 14272 1857 14711
intro 14712
dne 14713
mp 14266 14708 14714
intro 14715
mp 14273 1857 1857
intro 14717
intro 14718
mp 14275 1857 14719
intro 14720
dne 14721
mp 14273 14716 14722
intro 14723
mp 312 1857 1857
intro 14725
intro 14726
mp 14275 1857 14727
intro 14728
dne 14729
mp 312 14724 14730
intro 14731
mp 14276 14732 1857
mp 14321 1857 14733
intro 14734
gen 14735
mp 14278 14295 14736
intro 14737
dne 14738
gen 14739
gen 14740
gen 14741
gen 14742
mp 790 14263 14743
intro 14744
imp 773 14461
imp 10937 14746
all 14747
all 14748
imp 14749 89
all 14750
imp 14751 89
imp 347 14752
all 14753
spec 14753 5 1857
spec 97 5 1857
mp 6744 14755 14756
intro 14757
imp 10790 14746
all 14759
all 14760
imp 14761 89
all 14762
imp 14763 89
imp 500 14764
imp 14753 14765
all 14766
imp 10700 725
all 14768
all 14769
imp 14770 89
all 14771
imp 14772 89
imp 6548 14773
ind 14753
imp 2623 12975
imp 10700 14776
all 14777
all 14778
spec 14771 0 1857
mp 14779 14780 13033
intro 14781
intro 14782
mp 14774 14775 14783
mp 347 1857 1857
imp 806 612
imp 1122 14786
all 14787
all 14788
imp 14789 89
all 14790
imp 14791 89
imp 1175 89
all 14793
spec 12771 5 12784
imp 1153 14536
imp 1138 14796
all 14797
all 14798
imp 14799 89
all 14800
imp 14801 89
= 174 2703
imp 14803 89
all 14804
imp 14805 89
+ 2708 17
= 5 14807
imp 14808 89
all 14809
imp 14810 89
imp 14811 89
imp 14806 14812
imp 14813 89
imp 14644 14536
imp 757 14815
all 14816
all 14817
imp 14818 89
imp 14814 14819
imp 14820 89
imp 14821 89
all 14822
= 59 589
imp 14824 89
all 14825
imp 14826 89
imp 3999 14827
imp 312 14828
all 14829
* 637 589
s 14831
= 174 14832
imp 14833 89
all 14834
imp 14835 89
* 1 14832
+ 14837 17
= 5 14838
imp 14839 89
all 14840
imp 14841 89
imp 14842 89
imp 14836 14843
imp 14844 89
= 589 799
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
imp 796 14850
imp 14851 89
= 117 799
imp 14853 89
all 14854
imp 14855 89
imp 14856 89
imp 796 14857
imp 14858 89
imp 14852 14859
imp 11675 14860
all 14861
all 14862
imp 14863 89
imp 14845 14864
imp 14865 89
imp 14866 89
all 14867
imp 14868 89
imp 3999 14869
imp 14830 14870
imp 1885 14871
= 59 596
imp 14873 89
all 14874
imp 14875 89
imp 347 14876
imp 312 14877
all 14878
= 5 12845
imp 14880 89
all 14881
imp 14882 89
imp 14883 89
imp 12844 14884
imp 14885 89
= 596 1146
imp 14887 89
all 14888
imp 14889 89
imp 14890 89
imp 1144 14891
imp 14892 89
= 117 1146
imp 14894 89
all 14895
imp 14896 89
imp 14897 89
imp 1144 14898
imp 14899 89
imp 14893 14900
imp 588 14901
all 14902
all 14903
imp 14904 89
imp 14886 14905
imp 14906 89
imp 14907 89
all 14908
imp 14909 89
imp 14477 14910
imp 14879 14911
imp 2228 14912
all 14913
imp 11451 612
imp 588 14915
all 14916
all 14917
imp 14918 89
imp 584 14919
imp 14920 89
imp 14921 89
all 14922
imp 14923 89
imp 347 14924
imp 577 14925
imp 570 14926
all 14927
all 14928
spec 628 5 1857
spec 14929 117 14930
spec 14914 17 14931
spec 14872 1 14932
mp 440 14933 1857
imp 4018 14827
imp 312 14935
spec 14936 1 1857
mp 312 14937 1857
imp 4244 89
all 14939
imp 14940 89
imp 5207 89
all 14942
imp 14943 89
imp 3994 113
imp 14944 14945
spec 129 117 4597
spec 14946 445 14947
mp 444 14948 1857
mp 14941 14949 1857
mp 14477 14938 14950
intro 14951
intro 14952
gen 14953
mp 452 14934 14954
= 4683 132
imp 14956 89
all 14957
imp 14958 89
imp 14355 113
imp 4548 14960
spec 129 589 4597
spec 14961 117 14962
* 635 596
s 14964
= 7 14965
imp 14966 89
all 14967
imp 14968 89
* 1 14965
+ 14970 5
= 764 14971
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
imp 14969 14976
imp 14977 89
imp 14978 4616
= 8 797
imp 14980 89
all 14981
imp 14982 89
imp 806 14983
all 14984
= 8 889
imp 14986 89
all 14987
imp 14988 89
imp 14141 14989
all 14990
all 14991
spec 633 589 1857
spec 14992 445 14993
spec 14985 17 14994
spec 14979 1 14995
mp 1175 14996 1857
mp 4018 14963 14997
mp 14959 14998 1857
mp 444 14955 14999
imp 11381 14859
imp 13064 15001
all 15002
all 15003
imp 15004 89
all 15005
imp 15006 89
spec 15005 1 1857
= 589 11025
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
imp 11023 15013
imp 15014 89
= 132 11025
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
imp 11023 15020
imp 15021 89
imp 15015 15022
imp 2006 15023
= 445 1146
imp 15025 89
all 15026
imp 15027 89
imp 15028 89
imp 1144 15029
imp 15030 89
imp 14893 15031
imp 2646 15032
all 15033
spec 15034 5 1857
spec 15024 1 15035
mp 757 15036 1857
imp 11094 15015
imp 2006 15038
imp 11437 14893
imp 2646 15040
all 15041
spec 15042 5 1857
spec 15039 1 15043
mp 757 15044 1857
mp 1153 15045 1857
mp 14644 15037 15046
intro 15047
spec 12603 445 12604
spec 13418 445 13419
mp 1138 15050 1857
mp 11707 15049 15051
mp 11709 15052 1857
mp 757 15048 15053
mp 14536 1857 15054
intro 15055
* 6 764
s 15057
= 174 15058
imp 15059 89
all 15060
imp 15061 89
* 1 15058
+ 15063 17
= 132 15064
imp 15065 89
all 15066
imp 15067 89
imp 15068 89
imp 15062 15069
imp 15070 89
subst 1045 5 445 1857 4021
= 7 11748
imp 15073 89
all 15074
imp 15075 89
+ 11753 5
= 889 15077
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
imp 15076 15082
imp 15083 89
* 882 764
s 15085
= 7 15086
imp 15087 89
all 15088
imp 15089 89
* 1 15086
+ 15091 5
= 132 15092
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
imp 15090 15097
imp 15098 89
= 1899 11771
imp 15100 89
all 15101
imp 15102 89
+ 11776 445
= 896 15104
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
imp 15103 15109
imp 15110 89
imp 11784 3158
imp 15111 15112
= 174 12321
imp 15114 89
all 15115
imp 15116 89
+ 12326 17
= 2053 15118
imp 15119 89
all 15120
imp 15121 89
imp 15122 89
imp 15117 15123
imp 15124 89
= 7 12321
imp 15126 89
all 15127
imp 15128 89
+ 12326 5
= 2053 15130
imp 15131 89
all 15132
imp 15133 89
imp 15134 89
imp 15129 15135
imp 15136 89
imp 15137 109
imp 15125 15138
all 15139
= 174 11501
imp 15141 89
all 15142
imp 15143 89
+ 11506 17
= 2118 15145
imp 15146 89
all 15147
imp 15148 89
imp 15149 89
imp 15144 15150
imp 15151 89
imp 11514 109
imp 15152 15153
all 15154
all 15155
= 2855 539
imp 15157 89
all 15158
imp 15159 89
imp 15160 89
imp 537 15161
imp 15162 89
= 2855 691
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
imp 690 15168
imp 15169 89
imp 15170 109
imp 15163 15171
all 15172
all 15173
all 15174
spec 704 797 1857
spec 15175 764 15176
spec 15156 445 15177
spec 15140 117 15178
spec 15113 1 15179
mp 11761 15180 1857
mp 15084 15181 1857
subst 15099 117 1 15182 1857
intro 15183
* 6 889
s 15185
= 174 15186
imp 15187 89
all 15188
imp 15189 89
* 1 15186
+ 15191 17
= 896 15192
imp 15193 89
all 15194
imp 15195 89
imp 15196 89
imp 15190 15197
imp 15198 89
refl 445
law 15200
subst 11676 445 5 15072 15201
subst 15199 5 445 15202 1857
mp 15084 15184 15203
subst 15071 445 5 15072 15204
mp 14536 1857 15205
intro 15206
mp 11709 15056 15207
intro 15208
dne 15209
intro 15210
intro 15211
gen 15212
gen 15213
mp 14799 15008 15214
intro 15215
intro 15216
mp 14818 1857 1857
intro 15218
intro 15219
mp 14820 1857 15220
intro 15221
dne 15222
mp 14818 15217 15223
intro 15224
mp 14814 1857 1857
intro 15226
intro 15227
mp 14820 1857 15228
intro 15229
dne 15230
mp 14814 15225 15231
intro 15232
mp 14821 15233 1857
mp 15007 1857 15234
intro 15235
gen 15236
mp 14823 15000 15237
intro 15238
dne 15239
mp 14802 1857 15240
intro 15241
gen 15242
mp 14794 14795 15243
intro 15244
dne 15245
mp 14792 1857 15246
intro 15247
gen 15248
mp 14751 14785 15249
intro 15250
dne 15251
intro 15252
imp 191 113
imp 9429 15254
spec 129 198 4597
spec 15255 17 15256
spec 107 1 1857
mp 107 15257 15258
mp 500 15259 1857
mp 347 15253 15260
intro 15261
intro 15262
gen 15263
mp 14767 14784 15264
mp 14754 14758 15265
intro 15266
intro 15267
intro 15268
gen 15269
gen 15270
gen 15271
gen 15272
mp 738 14745 15273
intro 15274
+ 547 5
= 15276 445
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
imp 690 15281
imp 15282 89
+ 547 17
= 15284 445
imp 15285 89
all 15286
imp 15287 89
imp 15288 89
imp 537 15289
imp 15290 89
= 739 2703
imp 15292 89
all 15293
imp 15294 89
* 2703 1
+ 15296 117
= 15297 589
imp 15298 89
all 15299
imp 15300 89
imp 15301 89
imp 15295 15302
imp 15303 89
+ 15296 5
= 15305 589
imp 15306 89
all 15307
imp 15308 89
imp 15309 89
imp 2707 15310
imp 15311 89
imp 15312 1809
imp 15304 15313
* 14832 1
+ 15315 17
= 15316 596
imp 15317 89
all 15318
imp 15319 89
imp 15320 89
imp 14836 15321
imp 15322 89
= 7 14832
imp 15324 89
all 15325
imp 15326 89
+ 15315 5
= 15328 596
imp 15329 89
all 15330
imp 15331 89
imp 15332 89
imp 15327 15333
imp 15334 89
imp 15335 109
imp 15323 15336
all 15337
= 661 764
imp 15339 89
all 15340
imp 15341 89
imp 15342 89
imp 660 15343
imp 15344 89
= 371 764
imp 15346 89
all 15347
imp 15348 89
imp 15349 89
imp 369 15350
imp 15351 89
imp 15352 109
imp 15345 15353
all 15354
all 15355
spec 680 132 1857
spec 15356 384 15357
spec 15338 5 15358
spec 15314 1 15359
imp 2716 15312
* 591 1
+ 15362 5
= 15363 596
imp 15364 89
all 15365
imp 15366 89
imp 15367 89
imp 595 15368
imp 15369 89
imp 605 15370
all 15371
= 764 400
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
imp 389 15377
imp 15378 89
= 391 764
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
imp 389 15384
imp 15385 89
imp 15379 15386
all 15387
all 15388
spec 685 132 1857
spec 15389 117 15390
spec 15372 17 15391
spec 15361 5 15392
mp 546 15393 1857
mp 15291 15360 15394
spec 15361 1 15392
mp 698 15396 1857
mp 15283 15395 15397
intro 15398
intro 15399
gen 15400
gen 15401
gen 15402
gen 15403
gen 15404
mp 705 15275 15405
intro 15406
mp 389 1857 1857
intro 15408
intro 15409
mp 406 1857 15410
intro 15411
dne 15412
mp 389 1857 15413
mp 404 1857 1857
intro 15415
intro 15416
mp 406 1857 15417
intro 15418
dne 15419
spec 15286 1 1857
* 505 5
+ 15422 17
= 15423 1
refl 132
law 15425
subst 980 132 400 1857 15426
= 15423 42
= 547 538
spec 66 385 1857
spec 15429 1 15430
refl 391
law 15432
subst 15428 390 399 15431 15433
subst 15424 400 132 15427 15434
mp 392 15421 15435
intro 15436
mp 15288 1857 15437
intro 15438
gen 15439
mp 403 15420 15440
intro 15441
dne 15442
mp 395 15414 15443
intro 15444
intro 15445
gen 15446
gen 15447
gen 15448
gen 15449
mp 686 15407 15450
intro 15451
imp 647 89
all 15453
+ 642 17
= 643 15455
= 4664 4603
imp 15457 1044
= 4825 13
imp 15459 3157
all 15460
spec 46 117 1857
spec 15461 17 15462
spec 15458 642 15463
* 637 17
+ 15465 132
= 15466 1
* 637 1
+ 15468 117
+ 15465 117
= 15469 15470
spec 6554 1 6555
= 636 832
imp 15473 89
all 15474
imp 15475 89
+ 837 117
= 15477 589
+ 15468 132
= 15479 589
imp 15480 209
imp 15478 15481
imp 15476 15482
+ 1949 132
= 15484 596
* 832 1
+ 15486 445
= 15487 596
imp 15488 209
imp 15485 15489
imp 4621 15490
all 15491
= 2437 877
imp 15493 89
all 15494
imp 15495 89
+ 883 445
= 15497 764
* 882 1
+ 15499 17
= 15500 764
imp 15501 209
imp 15498 15502
imp 15496 15503
all 15504
all 15505
= 636 2261
imp 15507 89
all 15508
imp 15509 89
+ 2266 117
= 15511 797
* 877 1
+ 15513 17
= 15514 797
imp 15515 209
imp 15512 15516
imp 15510 15517
all 15518
all 15519
all 15520
= 643 889
= 646 889
imp 15523 209
imp 15522 15524
imp 641 15525
all 15526
all 15527
all 15528
all 15529
spec 655 445 1857
spec 15530 132 15531
spec 15521 17 15532
spec 15506 117 15533
spec 15492 1 15534
spec 15483 5 15535
mp 1790 15536 1857
mp 647 15537 1857
mp 644 15538 1857
mp 113 15472 15539
= 15466 589
= 15469 589
imp 15542 347
imp 15541 15543
imp 11145 15544
+ 1949 445
= 15546 596
+ 15486 132
= 15548 596
imp 15549 209
imp 15547 15550
imp 4678 15551
all 15552
= 2454 877
imp 15554 89
all 15555
imp 15556 89
+ 883 589
= 15558 764
imp 15559 15502
imp 15557 15560
all 15561
all 15562
spec 15521 117 15532
spec 15563 17 15564
spec 15553 5 15565
spec 15545 1 15566
mp 641 15567 1857
mp 644 15568 1857
mp 647 15569 1857
mp 209 15540 15570
subst 1045 5 1 15571 4021
subst 1048 1 5 15572 4037
refl 15455
law 15574
subst 15471 5 1 15573 15575
= 1 15477
refl 646
law 15578
subst 15577 646 445 1857 15579
subst 4872 646 15455 15576 15580
subst 15467 445 15455 15581 1857
mp 15456 15464 15582
mp 2771 1857 15583
intro 15584
gen 15585
mp 15454 1857 15586
intro 15587
dne 15588
mp 37 1857 15589
intro 15590
gen 15591
mp 664 1857 15592
intro 15593
dne 15594
intro 15595
mp 672 1857 1857
intro 15597
intro 15598
mp 674 1857 15599
intro 15600
dne 15601
mp 672 15596 15602
intro 15603
mp 369 1857 1857
intro 15605
intro 15606
mp 674 1857 15607
intro 15608
dne 15609
mp 369 15604 15610
intro 15611
mp 675 15612 1857
intro 15613
mp 665 1857 1857
intro 15615
intro 15616
mp 667 1857 15617
intro 15618
dne 15619
mp 665 15614 15620
intro 15621
intro 13794
intro 15623
mp 667 1857 15624
intro 15625
dne 15626
mp 660 15622 15627
intro 15628
mp 668 15629 1857
intro 15630
intro 15631
gen 15632
gen 15633
gen 15634
gen 15635
mp 681 15452 15636
intro 15637
s 15466
+ 15639 1
= 15640 15466
imp 15641 89
all 15642
imp 15643 89
spec 186 643 1857
+ 15477 1
= 15646 15466
imp 15647 89
all 15648
imp 15649 89
= 15640 15477
imp 15651 89
all 15652
imp 15653 89
* 832 117
+ 15655 445
s 15656
+ 15657 1
* 832 17
+ 15659 132
= 15658 15660
imp 15661 89
all 15662
imp 15663 89
+ 15660 1
= 15665 5
imp 15666 89
all 15667
imp 15668 89
= 15658 5
imp 15670 89
all 15671
imp 15672 89
imp 15669 15673
imp 15664 15674
* 882 132
+ 15676 589
s 15677
+ 15678 1
= 15679 17
imp 15680 89
all 15681
imp 15682 89
= 15679 5
imp 15684 89
all 15685
imp 15686 89
imp 113 15687
imp 15683 15688
all 15689
s 643
spec 130 15691 1857
spec 15690 646 15692
spec 15675 643 15693
+ 15465 637
+ 15695 1
= 15696 15477
imp 15697 89
all 15698
imp 15699 89
= 15640 15695
imp 15701 89
all 15702
imp 15703 89
+ 15655 832
= 15658 15705
imp 15706 89
all 15707
imp 15708 89
+ 15705 1
= 15710 5
imp 15711 89
all 15712
imp 15713 89
imp 15714 15673
imp 15709 15715
+ 642 635
spec 15690 15717 15692
spec 15716 646 15718
+ 15465 635
+ 15720 1
= 15721 15695
imp 15722 89
all 15723
imp 15724 89
= 15640 15720
imp 15726 89
all 15727
imp 15728 89
+ 15655 637
= 15658 15730
imp 15731 89
all 15732
imp 15733 89
+ 15730 1
= 15735 5
imp 15736 89
all 15737
imp 15738 89
imp 15739 15673
imp 15734 15740
+ 642 276
spec 15690 15742 15692
spec 15741 15717 15743
= 15691 15742
= 15639 1
imp 15746 15673
spec 115 15691 1857
spec 15747 15742 15748
= 1 15720
addS 642 117
law 15751
refl 15742
law 15753
subst 15750 15742 15691 15752 15754
mp 15745 15749 15755
mp 15729 15744 15756
+ 15465 1
= 15758 15465
imp 15759 89
all 15760
imp 15761 89
+ 15655 1
= 15763 15655
imp 15764 89
all 15765
imp 15766 89
+ 15655 5
= 15735 15768
imp 15769 89
all 15770
imp 15771 89
imp 11820 15772
imp 15767 15773
+ 15676 1
= 15775 15676
imp 15776 89
all 15777
imp 15778 89
+ 15676 17
+ 15780 1
+ 15676 5
= 15781 15782
imp 15783 89
all 15784
imp 15785 89
imp 113 15786
imp 15779 15787
all 15788
* 877 445
+ 15790 1
= 15791 117
imp 15792 89
all 15793
imp 15794 89
+ 15790 17
+ 15796 1
= 15797 140
imp 15798 89
all 15799
imp 15800 89
imp 113 15801
imp 15795 15802
all 15803
all 15804
spec 149 642 1857
spec 15805 642 15806
spec 15789 276 15807
spec 15774 635 15808
spec 97 642 1857
mp 15762 15809 15810
mp 641 15811 1857
mp 15725 15757 15812
mp 15704 15719 15813
= 838 15477
imp 15815 89
all 15816
imp 15817 89
= 15696 837
imp 15819 89
all 15820
imp 15821 89
= 15710 15659
imp 15823 89
all 15824
imp 15825 89
+ 15659 1
= 15827 5
imp 15828 89
all 15829
imp 15830 89
imp 15831 15714
imp 15826 15832
+ 15676 882
+ 15834 1
= 15835 17
imp 15836 89
all 15837
imp 15838 89
= 15835 5
imp 15840 89
all 15841
imp 15842 89
imp 113 15843
imp 15839 15844
all 15845
spec 130 15717 1857
spec 15846 645 15847
spec 15833 646 15848
* 637 173
+ 15850 1
= 15851 837
imp 15852 89
all 15853
imp 15854 89
= 15696 15850
imp 15856 89
all 15857
imp 15858 89
* 832 276
= 15710 15860
imp 15861 89
all 15862
imp 15863 89
+ 15860 1
= 15865 5
imp 15866 89
all 15867
imp 15868 89
imp 15869 15714
imp 15864 15870
* 635 6
spec 15846 15872 15847
spec 15871 645 15873
= 15717 15872
= 15695 1
imp 15876 15714
spec 115 15717 1857
spec 15877 15872 15878
= 1 15850
mulS 635 5
law 15881
refl 15872
law 15883
subst 15880 15872 15717 15882 15884
mp 15875 15879 15885
mp 15859 15874 15886
= 1899 637
imp 15888 89
all 15889
imp 15890 89
= 15865 1949
imp 15892 89
all 15893
imp 15894 89
imp 9437 15895
imp 11765 15896
* 882 17
+ 15898 1
= 15899 883
imp 15900 89
all 15901
imp 15902 89
imp 113 15903
imp 11769 15904
all 15905
= 3447 117
imp 15907 89
all 15908
imp 15909 89
* 877 17
+ 15911 1
= 15912 153
imp 15913 89
all 15914
imp 15915 89
imp 113 15916
imp 15910 15917
all 15918
all 15919
spec 162 635 1857
spec 15920 635 15921
spec 15906 6 15922
spec 15897 1 15923
spec 97 635 1857
mp 15891 15924 15925
mp 191 15926 1857
mp 15855 15887 15927
mp 15822 15849 15928
= 646 646
spec 15816 17 1857
mp 15930 15931 15579
intro 15932
mp 15818 15929 15933
mp 15700 15814 15934
mp 15654 15694 15935
= 646 643
= 15477 1
imp 15938 15669
spec 115 646 1857
spec 15939 643 15940
= 1 15466
refl 643
law 15943
subst 15942 643 445 1857 15944
subst 15938 445 643 15945 1857
mp 15937 15941 15946
mp 15650 15936 15947
mp 15644 15645 15948
intro 15949
imp 209 89
spec 241 1 1857
spec 240 5 15952
mp 15951 15953 1857
mp 191 15950 15954
intro 15955
dne 15956
intro 15957
intro 15958
intro 15959
gen 15960
gen 15961
gen 15962
gen 15963
gen 15964
gen 15965
mp 656 15638 15966
intro 15967
+ 5 399
= 15969 132
spec 14942 399 1857
* 5 505
+ 17 15972
= 15973 1
spec 7187 399 7188
subst 15974 400 132 15427 15975
mp 15970 15971 15976
intro 15977
mp 14944 1857 15978
intro 15979
gen 15980
mp 403 15420 15981
intro 15982
dne 15983
intro 15984
gen 15985
gen 15986
gen 15987
gen 15988
mp 634 15968 15989
intro 15990
* 6 445
s 15992
* 15993 1
* 2703 17
s 15995
= 15994 15996
imp 15997 89
all 15998
imp 15999 89
imp 1085 16000
all 16001
imp 16002 89
all 16003
imp 209 449
imp 312 16005
all 16006
* 6 589
s 16008
* 16009 1
* 1162 17
s 16011
= 16010 16012
imp 16013 89
all 16014
imp 16015 89
imp 500 16016
all 16017
imp 16018 89
all 16019
imp 16020 89
imp 16007 16021
imp 440 16022
spec 519 17 1857
spec 16023 5 16024
mp 570 16025 1857
mp 577 16026 1857
+ 2708 117
= 5 16028
imp 16029 89
all 16030
imp 16031 89
imp 16032 89
imp 15295 16033
imp 16034 89
imp 773 14536
imp 757 16036
all 16037
all 16038
imp 16039 89
imp 16035 16040
imp 16041 89
imp 16042 89
all 16043
imp 16044 89
s 15422
* 504 445
+ 16047 17
* 16046 16048
+ 445 16049
= 16050 539
imp 16051 89
all 16052
imp 16053 89
imp 16054 89
imp 537 16055
imp 16056 89
* 14832 117
s 16058
* 14831 596
+ 16060 132
* 16059 16061
+ 596 16062
= 16063 598
imp 16064 89
all 16065
imp 16066 89
imp 16067 89
imp 595 16068
imp 16069 89
imp 605 16070
imp 588 16071
all 16072
all 16073
imp 16074 89
imp 16057 16075
imp 16076 89
s 390
* 384 132
+ 16079 5
* 16078 16080
+ 132 16081
spec 16043 16082 1857
= 25 504
imp 16084 89
all 16085
imp 16086 89
imp 126 13417
spec 180 5 1857
spec 16088 384 16089
= 133 504
imp 16091 89
all 16092
imp 16093 89
imp 4216 89
all 16095
imp 16096 89
imp 3994 126
imp 16097 16098
spec 4656 117 4657
spec 16099 384 16100
mp 1072 16101 1857
* 51 132
+ 16103 1
= 16104 504
imp 16105 89
all 16106
imp 16107 89
= 133 16103
imp 16109 89
all 16110
imp 16111 89
* 51 445
= 3990 16113
imp 16114 89
all 16115
imp 16116 89
+ 16113 1
= 16118 5
imp 16119 89
all 16120
imp 16121 89
imp 16122 3994
imp 16117 16123
imp 6823 89
all 16125
imp 16126 89
imp 113 4630
imp 16127 16128
all 16129
spec 130 117 1857
spec 16130 10709 16131
spec 16124 384 16132
= 117 10709
spec 10244 10709 10245
= 1 16103
spec 56 117 1857
refl 10709
law 16138
subst 16136 10709 117 16137 16139
mp 16134 16135 16140
mp 16112 16133 16141
= 227 276
imp 16143 89
all 16144
imp 16145 89
= 227 635
imp 16147 89
all 16148
imp 16149 89
= 16118 642
imp 16151 89
all 16152
imp 16153 89
imp 3994 16154
imp 16150 16155
= 227 637
imp 16157 89
all 16158
imp 16159 89
+ 10672 1
= 16161 837
imp 16162 89
all 16163
imp 16164 89
imp 113 16165
imp 16160 16166
all 16167
= 16161 153
imp 16169 89
all 16170
imp 16171 89
imp 113 16172
imp 570 16173
all 16174
all 16175
spec 162 51 1857
spec 16176 173 16177
spec 16168 117 16178
spec 16156 117 16179
spec 303 17 1857
mp 16146 16180 16181
spec 97 117 1857
mp 9488 16182 16183
mp 16108 16142 16184
mp 16094 16102 16185
mp 16087 16090 16186
mp 537 1857 16187
* 1 16080
+ 16189 132
* 16190 385
+ 16191 5
= 16082 16192
spec 16052 16190 1857
s 547
* 16195 16048
+ 445 16196
* 1 16048
+ 16198 445
* 16199 505
+ 16200 17
= 16197 16201
s 15296
* 2702 589
+ 16204 5
* 16203 16205
+ 589 16206
* 1 16205
+ 16208 589
* 16209 2703
+ 16210 5
= 16207 16211
all 16212
s 15315
* 14831 17
+ 16215 5
* 16214 16216
+ 17 16217
* 1 16216
+ 16219 17
* 16220 14832
+ 16221 5
= 16218 16222
all 16223
all 16224
spec 532 384 1857
spec 16225 132 16226
spec 16213 5 16227
spec 16202 1 16228
mp 16193 16194 16229
intro 16230
mp 16054 16188 16231
intro 16232
mp 16057 1857 16233
= 15362 16062
imp 16235 89
all 16236
imp 16237 89
* 966 1
= 16239 5
imp 16240 89
all 16241
imp 16242 89
= 4903 12845
imp 16244 89
all 16245
imp 16246 89
imp 16247 89
imp 12844 16248
imp 16249 89
imp 16243 16250
imp 12852 16251
+ 16204 117
* 15996 16253
= 174 11925
imp 16255 89
all 16256
imp 16257 89
+ 11930 17
= 797 16259
imp 16260 89
all 16261
imp 16262 89
imp 16263 89
imp 16258 16264
imp 16265 89
* 11925 1
= 16267 5
imp 16268 89
all 16269
imp 16270 89
= 4910 16259
imp 16272 89
all 16273
imp 16274 89
imp 16275 89
imp 16258 16276
imp 16277 89
imp 16271 16278
imp 16266 16279
all 16280
= 174 1000
imp 16282 89
all 16283
imp 16284 89
+ 1005 17
= 889 16286
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
imp 16285 16291
imp 16292 89
* 1000 1
= 16294 5
imp 16295 89
all 16296
imp 16297 89
= 4918 16286
imp 16299 89
all 16300
imp 16301 89
imp 16302 89
imp 16285 16303
imp 16304 89
imp 16298 16305
imp 16293 16306
all 16307
all 16308
= 896 539
imp 16310 89
all 16311
imp 16312 89
imp 16313 89
imp 537 16314
imp 16315 89
+ 896 5
= 16317 539
imp 16318 89
all 16319
imp 16320 89
imp 16321 89
imp 537 16322
imp 16323 89
imp 551 16324
imp 16316 16325
all 16326
all 16327
all 16328
spec 565 589 1857
spec 16329 445 16330
spec 16309 5 16331
spec 16281 1 16332
spec 16252 16254 16333
mp 605 16334 1857
= 15362 16059
imp 16336 89
all 16337
imp 16338 89
* 832 596
s 16340
* 16341 132
s 16342
= 16239 16343
imp 16344 89
all 16345
imp 16346 89
* 16343 5
= 16239 16348
imp 16349 89
all 16350
imp 16351 89
imp 16347 16352
= 16267 17
imp 16354 89
all 16355
imp 16356 89
= 16267 69
imp 16358 89
all 16359
imp 16360 89
imp 16357 16361
all 16362
spec 332 15993 1857
spec 16363 15996 16364
spec 16353 16253 16365
* 6 596
s 16367
* 16368 1
= 16369 16343
imp 16370 89
all 16371
imp 16372 89
imp 1269 16373
spec 16374 5 1857
mp 588 16375 1857
mp 16339 16366 16376
mp 16238 16335 16377
intro 16378
intro 16379
gen 16380
gen 16381
mp 16074 16234 16382
intro 16383
mp 16077 16083 16384
intro 16385
mp 16045 1857 16386
intro 16387
gen 16388
mp 16004 16027 16389
intro 16390
dne 16391
intro 16392
intro 16393
intro 16394
gen 16395
gen 16396
gen 16397
gen 16398
mp 629 15991 16399
intro 16400
mp 537 1857 1857
intro 16402
intro 16403
mp 545 1857 16404
intro 16405
dne 16406
mp 537 1857 16407
mp 543 1857 1857
intro 16409
intro 16410
mp 545 1857 16411
intro 16412
dne 16413
= 4808 16028
imp 16415 89
all 16416
imp 16417 89
= 15296 17
imp 16419 89
all 16420
+ 14837 132
= 4967 16422
imp 16423 89
all 16424
imp 16425 89
* 8 2703
+ 16427 117
= 4808 16428
spec 16424 8 1857
* 18 14832
+ 16431 132
= 4603 16432
* 5 2703
+ 16434 117
refl 589
law 16436
subst 1014 589 16435 1857 16437
* 17 14832
+ 16439 132
+ 16440 1
= 16441 16432
* 14832 5
= 1 16443
refl 15296
law 16445
subst 16444 15296 17 1857 16446
subst 1097 17 15296 16447 2959
+ 16440 16443
= 16449 1
* 1 6238
* 5 6238
+ 6414 117
+ 16452 16453
+ 5 16454
+ 6295 16455
+ 16451 16456
+ 1 16457
= 1 16432
= 16432 1
+ 16452 6414
+ 5 16461
+ 6295 16462
+ 16451 16463
+ 1 16464
+ 16465 117
* 445 589
* 5 16467
* 17 16467
+ 16469 5543
+ 17 16470
+ 6297 16471
+ 16468 16472
+ 5 16473
+ 16474 132
= 16475 1
+ 16464 117
+ 1 16477
+ 16473 132
+ 5 16479
= 16480 8
= 16479 1
+ 16463 117
+ 16451 16483
+ 16472 132
+ 16468 16485
+ 16468 1
= 16486 16487
= 16485 1
+ 16462 117
+ 6295 16490
+ 16471 132
+ 6297 16492
= 16493 6380
= 16492 1
+ 16461 117
+ 5 16496
+ 16470 132
+ 17 16498
= 16499 25
+ 16470 1
+ 16469 6454
= 16501 16502
* 589 596
* 117 16504
+ 16505 5
+ 16506 1
+ 16505 8
= 16507 16508
all 16509
spec 23 16452 1857
spec 16510 6414 16511
spec 16503 117 16512
refl 16497
law 16514
subst 16500 16496 16454 16513 16515
+ 16471 1
+ 17 16501
= 16517 16518
spec 5568 16461 5569
spec 16519 117 16520
subst 16495 16497 16455 16516 16521
refl 16491
law 16523
subst 16494 16490 16455 16522 16524
+ 16472 1
+ 6297 16517
= 16526 16527
spec 8510 16462 8511
spec 16528 117 16529
subst 16489 16491 16456 16525 16530
refl 16484
law 16532
subst 16488 16483 16456 16531 16533
+ 16473 1
+ 16468 16526
= 16535 16536
* 17 16504
+ 16538 5
+ 16539 1
+ 16538 8
= 16540 16541
all 16542
spec 23 16451 1857
spec 16543 16463 16544
spec 16537 117 16545
subst 16482 16484 16457 16534 16546
refl 16478
law 16548
subst 16481 16477 16457 16547 16549
+ 16474 1
+ 5 16535
= 16551 16552
spec 23 1 1857
spec 22 16464 16554
spec 16553 117 16555
subst 16476 16478 16458 16550 16556
= 16432 4664
= 16431 1
+ 6238 445
+ 51 16560
* 13 16561
+ 16467 589
+ 51 16563
* 10095 16564
= 16565 1
+ 16451 6295
+ 1 16567
+ 16568 16462
+ 16468 6297
+ 5 16570
+ 16571 16471
= 16572 1
+ 16567 16462
+ 1 16574
+ 16570 16471
+ 5 16576
= 16577 8
+ 16570 1
+ 16468 6380
= 16579 16580
spec 16543 6295 16544
spec 16581 16462 16582
refl 16575
law 16584
subst 16578 16574 16464 16583 16585
+ 16571 1
+ 5 16579
= 16587 16588
spec 22 16567 16554
spec 16589 16462 16590
subst 16573 16575 16465 16586 16591
* 1 16561
* 5 16561
+ 16593 16594
* 5 16564
* 17 16564
+ 16596 16597
= 16598 1
+ 16568 16594
+ 16571 16597
= 16601 16587
= 16597 1
* 5 16560
+ 6685 16604
* 17 16563
+ 6695 16606
= 16607 1
+ 5 16604
+ 17 16606
= 16610 25
+ 16467 1
* 17 16612
+ 16469 70
= 16613 16614
* 117 8
+ 153 321
= 16616 16617
all 16618
spec 74 5 1857
spec 16619 6238 16620
spec 16615 445 16621
refl 16609
law 16623
subst 16611 16604 16461 16622 16624
+ 1 16606
= 16607 16626
spec 53 5 1857
refl 16605
law 16629
subst 16627 6685 5 16628 16630
subst 16608 16609 16462 16625 16631
* 17 227
+ 6695 70
= 16633 16634
spec 16619 51 16620
spec 16635 16560 16636
subst 16603 16605 16462 16632 16637
refl 16600
law 16639
subst 16602 16594 16462 16638 16640
+ 1 16597
= 16598 16642
= 16596 1
* 1 16560
+ 52 16645
* 5 16563
+ 6685 16647
= 16648 1
+ 1 16645
+ 5 16647
= 16651 8
* 5 16612
+ 16468 59
= 16653 16654
spec 74 1 1857
spec 73 6238 16656
spec 16655 445 16657
refl 16650
law 16659
subst 16652 16645 16567 16658 16660
+ 1 16647
= 16648 16662
refl 16646
law 16664
subst 16663 52 1 6713 16665
subst 16649 16650 16568 16661 16666
* 5 227
+ 6685 59
= 16668 16669
spec 73 51 16656
spec 16670 16560 16671
subst 16644 16646 16568 16667 16672
refl 16595
law 16674
subst 16643 16593 16568 16673 16675
subst 16599 16600 16569 16641 16676
* 10095 1
+ 59 70
= 16678 16679
spec 80 1 1857
spec 79 5 16681
spec 16680 16561 16682
subst 16566 16595 16569 16677 16683
subst 16566 16569 16465 16592 16684
* 13 2703
* 10095 14832
= 16687 16678
= 14832 1
+ 16560 51
+ 16563 51
= 16691 1
+ 51 445
+ 6238 16693
+ 16467 227
+ 51 16612
= 16695 16696
+ 16504 8
+ 16504 1
+ 5 16699
= 16698 16700
all 16701
spec 34 6238 1857
spec 16702 51 16703
spec 16697 445 16704
+ 445 51
+ 6238 16706
+ 589 51
+ 16467 16708
= 16709 16612
spec 4986 51 4987
refl 16707
law 16712
subst 16710 16706 16693 16711 16713
+ 16563 1
+ 16467 4626
= 16715 16716
+ 16504 5
+ 16718 1
= 16719 16698
all 16720
spec 23 6238 1857
spec 16721 445 16722
spec 16717 51 16723
subst 16692 16707 16694 16714 16724
subst 16692 16694 16561 16705 16725
s 16560
= 1 16691
+ 16560 0
s 16729
+ 16563 0
s 16731
= 16732 198
add0 16560
law 16734
refl 16730
law 16736
subst 16733 16729 16560 16735 16737
addS 16560 0
law 16739
subst 16692 16730 16727 16738 16740
refl 16690
law 16742
subst 16728 16690 16727 16741 16743
= 14832 198
= 14831 1
+ 51 132
* 16747 445
* 16693 589
= 16749 1
+ 445 6238
spec 4986 6238 4987
+ 16113 6238
* 51 589
+ 16754 16467
+ 1 16467
= 16755 16756
spec 56 445 1857
refl 16753
law 16759
subst 16757 16113 445 16758 16760
* 16693 1
+ 55 1344
= 16762 16763
spec 8039 132 8040
spec 16764 445 16765
subst 16750 16753 16751 16761 16766
subst 16750 16751 16560 16752 16767
= 14831 5662
= 637 1
+ 132 51
spec 4826 51 4827
= 1 16706
= 16706 1
s 4023
s 4711
= 16776 198
refl 16775
law 16778
subst 16777 4023 132 4714 16779
addS 132 0
law 16781
subst 16774 16775 635 16780 16782
refl 16771
law 16784
subst 16773 16771 635 16783 16785
subst 16770 16771 16747 16772 16786
refl 2702
law 16788
subst 16769 635 16747 16787 16789
subst 16746 16748 16560 16768 16790
refl 2703
law 16792
subst 16745 2702 16560 16791 16793
subst 16689 16727 16690 16744 16794
subst 16689 16690 16561 16726 16795
refl 16686
law 16797
subst 16688 2703 16561 16796 16798
= 16431 14837
refl 16427
law 16801
subst 16800 8 13 10125 16802
subst 16559 16686 16562 16799 16803
subst 16559 16562 16465 16685 16804
refl 16428
law 16806
subst 16558 16427 16465 16805 16807
subst 16460 16466 16458 16557 16808
subst 16459 16428 16458 16809 16807
+ 16455 16568
+ 5543 132
+ 16469 16812
+ 17 16813
+ 16814 16571
= 16815 1
+ 6295 16454
+ 16451 16817
+ 1 16818
+ 5 16819
+ 6297 16813
+ 16468 16821
+ 5 16822
+ 17 16823
= 16824 1
+ 5 16818
+ 1 16826
+ 17 16822
+ 5 16828
= 16829 8
= 16828 1
+ 5 16817
+ 16451 16832
+ 17 16821
+ 16468 16834
= 16835 16487
+ 17 6380
+ 6297 25
= 16837 16838
spec 7048 6295 7049
spec 16839 16454 16840
refl 16833
law 16842
subst 16836 16832 16456 16841 16843
+ 17 16487
+ 16468 25
= 16845 16846
spec 7048 16451 7049
spec 16847 16817 16848
subst 16831 16833 16457 16844 16849
refl 16827
law 16851
subst 16830 16826 16457 16850 16852
spec 7048 1 7049
spec 32 16818 16854
subst 16825 16827 16458 16853 16855
+ 16454 16568
+ 5 16857
+ 16813 16571
+ 17 16859
= 16860 25
= 16859 1
+ 6295 16453
+ 16451 16863
+ 1 16864
+ 16452 16865
+ 6297 16812
+ 16468 16867
+ 5 16868
+ 16469 16869
= 16870 1
+ 16452 16864
+ 1 16872
+ 16469 16868
+ 5 16874
= 16875 8
= 16874 1
+ 16452 16863
+ 16451 16878
+ 16469 16867
+ 16468 16880
= 16881 16487
+ 16469 6380
+ 16469 1
+ 6297 16884
= 16883 16885
+ 16505 1
+ 5 16887
= 16508 16888
all 16889
spec 34 16452 1857
spec 16890 6295 16891
spec 16886 16453 16892
refl 16879
law 16894
subst 16882 16878 16817 16893 16895
+ 16469 16487
+ 16468 16884
= 16897 16898
spec 16890 16451 16891
spec 16899 16863 16900
subst 16877 16879 16818 16896 16901
refl 16873
law 16903
subst 16876 16872 16818 16902 16904
+ 16469 8
+ 5 16884
= 16906 16907
spec 16890 1 16891
spec 16908 16864 16909
subst 16871 16873 16819 16905 16910
+ 16453 16568
+ 16452 16912
+ 16812 16571
+ 16469 16914
= 16915 16884
= 16914 1
+ 16451 6340
+ 1 16918
+ 6414 16919
+ 16468 6342
+ 5 16921
+ 5543 16922
= 16923 1
+ 6414 16918
+ 1 16925
+ 5543 16921
+ 5 16927
= 16928 8
= 16927 1
+ 6414 6340
+ 16451 16931
+ 5543 6342
+ 16468 16933
= 16934 16487
+ 5543 6380
+ 6297 6454
= 16936 16937
+ 5 5597
= 8542 16939
all 16940
spec 34 6414 1857
spec 16941 6295 16942
spec 16938 117 16943
refl 16932
law 16945
subst 16935 16931 16863 16944 16946
+ 5543 16487
+ 16468 6454
= 16948 16949
spec 16941 16451 16942
spec 16950 6340 16951
subst 16930 16932 16864 16947 16952
refl 16926
law 16954
subst 16929 16925 16864 16953 16955
+ 5543 8
+ 5 6454
= 16957 16958
spec 16941 1 16942
spec 16959 16918 16960
subst 16924 16926 16865 16956 16961
+ 117 16568
+ 6414 16963
+ 132 16571
+ 5543 16965
= 16966 6454
= 16965 1
+ 117 16567
+ 1 16969
+ 132 16570
+ 5 16971
= 16972 8
= 16971 1
+ 16451 6394
+ 16468 8463
= 16976 16487
refl 16975
law 16978
subst 16977 6394 6340 6395 16979
+ 132 16487
+ 16468 133
= 16981 16982
+ 445 8
+ 5 3990
= 16984 16985
all 16986
spec 34 117 1857
spec 16987 16451 16988
spec 16983 6295 16989
subst 16974 16975 16918 16980 16990
refl 16970
law 16992
subst 16973 16969 16918 16991 16993
spec 16987 1 16988
spec 8457 16567 16995
subst 16968 16970 16919 16994 16996
refl 16964
law 16998
subst 16967 16963 16919 16997 16999
+ 16812 1
+ 5543 133
= 17001 17002
spec 8544 117 8545
spec 17003 16568 17004
subst 16917 16964 16920 17000 17005
subst 16917 16920 16865 16962 17006
refl 16913
law 17008
subst 16916 16912 16865 17007 17009
+ 16813 1
+ 16469 17001
= 17011 17012
spec 16510 16453 16511
spec 17013 16568 17014
subst 16862 16913 16866 17010 17015
subst 16862 16866 16819 16911 17016
refl 16858
law 17018
subst 16861 16857 16819 17017 17019
+ 16814 1
+ 17 17011
= 17021 17022
spec 5568 16454 5569
spec 17023 16568 17024
subst 16816 16858 16820 17020 17025
subst 16816 16820 16458 16856 17026
+ 16455 15296
+ 16814 16443
= 17029 17021
= 16443 1
* 16561 1
* 16564 5
= 17033 1
* 16560 1
+ 55 17035
* 51 5
* 16563 5
+ 17037 17038
= 17039 1
+ 1 17035
+ 5 17038
= 17042 8
= 17038 1
* 6238 1
+ 17045 1344
* 16467 5
+ 17047 1509
= 17048 1
+ 16451 1344
+ 16468 1509
= 17051 16487
refl 17050
law 17053
subst 17052 1344 6295 6308 17054
= 17048 8486
= 17047 1
* 132 6295
* 445 6297
= 17059 1
* 8120 445
* 6414 1
* 5 1344
= 17062 17063
spec 85 132 6301
spec 17064 445 17065
* 953 445
* 1341 589
= 17068 5662
spec 8192 1 8193
refl 17067
law 17071
subst 17069 953 8120 17070 17072
= 1 17068
* 1341 1
* 445 59
= 17075 17076
all 6315
spec 86 132 1857
spec 17078 1 17079
spec 17077 445 17080
subst 17074 17067 17058 17081 17072
subst 17060 17067 17061 17073 17082
subst 17060 17061 16451 17066 17083
* 132 1344
* 445 1509
= 17086 1344
refl 17085
law 17088
subst 17087 1344 6295 6308 17089
* 16467 1
* 445 1511
= 17091 17092
spec 17078 445 17079
spec 17093 1 17094
subst 17057 17085 17058 17090 17095
subst 17057 17058 16451 17084 17096
refl 17046
law 17098
subst 17056 17045 16451 17097 17099
subst 17049 17050 16567 17055 17100
* 16563 1
+ 17091 1511
= 17102 17103
* 16718 1
* 16504 1
+ 17106 59
= 17105 17107
all 17108
spec 80 6238 1857
spec 17109 445 17110
spec 17104 1 17111
subst 17044 17046 16567 17101 17112
refl 17041
law 17114
subst 17043 17035 16567 17113 17115
+ 1 17038
= 17039 17117
spec 56 1 1857
refl 17036
law 17120
subst 17118 55 1 17119 17121
subst 17040 17041 16568 17116 17122
* 16564 1
+ 55 17102
= 17124 17125
spec 8039 16560 8040
spec 17126 1 17127
subst 17034 17036 16568 17123 17128
= 16443 64
subst 17130 2703 16561 16796 16446
subst 17031 17032 16568 17129 17131
refl 17028
law 17133
subst 17030 15296 16568 17132 17134
+ 1 16443
= 16449 17136
= 16440 1
= 16440 4664
= 16439 1
= 16439 70
refl 16434
law 17142
subst 17141 2703 16561 16796 17143
subst 17140 16594 16462 16638 17144
refl 16435
law 17146
subst 17139 16434 16462 17145 17147
subst 17138 16490 16455 16522 17148
+ 16435 15296
refl 17150
law 17151
subst 17137 16435 16455 17149 17152
subst 16450 17028 16811 17135 17153
subst 16450 16811 16458 17027 17154
subst 16450 16458 16428 16810 17155
subst 16442 15296 17 16448 17156
subst 16433 16435 589 16438 17157
mp 16429 16430 17158
intro 17159
mp 16426 1857 17160
intro 17161
gen 17162
mp 16421 1857 17163
intro 17164
dne 17165
mp 16418 1857 17166
intro 17167
gen 17168
mp 542 16414 17169
intro 17170
dne 17171
mp 556 16408 17172
intro 17173
intro 17174
intro 17175
gen 17176
gen 17177
gen 17178
gen 17179
gen 17180
mp 566 16401 17181
intro 17182
* 740 950
+ 117 17184
= 17185 1
* 1 1692
* 17 1465
* 1 17188
+ 17 1692
+ 5 17190
+ 17189 17191
+ 17187 17192
+ 7975 17193
+ 64 17194
* 5 950
+ 17196 117
* 17197 635
+ 17198 17
= 1 17199
= 17199 1
+ 17189 17190
+ 17187 17202
+ 7975 17203
+ 64 17204
+ 17205 5
* 5 1690
* 5 6227
* 117 1570
* 5 17209
+ 117 6227
+ 17210 17211
+ 17208 17212
+ 17207 17213
+ 6426 17214
+ 17215 17
= 17216 1
+ 17204 5
+ 64 17218
+ 17214 17
+ 6426 17220
= 17221 13708
= 17220 1
+ 17203 5
+ 7975 17224
+ 17213 17
+ 17207 17226
+ 17207 1
= 17227 17228
= 17226 1
+ 17202 5
+ 17187 17231
+ 17212 17
+ 17208 17233
+ 17208 1
= 17234 17235
= 17233 1
+ 17190 5
+ 17189 17238
+ 17211 17
+ 17210 17240
+ 17210 1
= 17241 17242
= 17240 1
+ 17 13698
+ 117 25
+ 17 118
= 17246 17247
spec 8458 5 8459
spec 17248 1692 17249
+ 1692 5
+ 17 17251
+ 6227 17
+ 117 17253
= 17254 118
spec 6276 5 6277
refl 17252
law 17257
subst 17255 17251 13698 17256 17258
+ 17211 1
+ 117 6274
= 17260 17261
spec 8475 1692 8476
spec 17262 5 17263
subst 17244 17252 17245 17259 17264
subst 17244 17245 17191 17250 17265
refl 17239
law 17267
subst 17243 17238 17191 17266 17268
+ 17212 1
+ 17210 17260
= 17270 17271
* 132 1780
* 17 17273
+ 17274 5
+ 17275 1
+ 17274 8
= 17276 17277
all 17278
spec 23 17189 1857
spec 17279 17190 17280
spec 17272 5 17281
subst 17237 17239 17192 17269 17282
refl 17232
law 17284
subst 17236 17231 17192 17283 17285
+ 17213 1
+ 17208 17270
= 17287 17288
* 17 6238
+ 17290 5
+ 17291 1
+ 17290 8
= 17292 17293
all 17294
spec 23 17187 1857
spec 17295 17202 17296
spec 17289 5 17297
subst 17230 17232 17193 17286 17298
refl 17225
law 17300
subst 17229 17224 17193 17299 17301
+ 17214 1
+ 17207 17287
= 17303 17304
* 17 6225
+ 17306 5
+ 17307 1
+ 17306 8
= 17308 17309
all 17310
spec 23 7975 1857
spec 17311 17203 17312
spec 17305 5 17313
subst 17223 17225 17194 17302 17314
refl 17219
law 17316
subst 17222 17218 17194 17315 17317
+ 17215 1
+ 6426 17303
= 17319 17320
+ 17251 1
+ 1692 8
= 17322 17323
all 17324
spec 23 64 1857
spec 17325 17204 17326
spec 17321 5 17327
subst 17217 17219 17195 17318 17328
= 17199 42
= 17198 1
+ 17187 17
+ 64 17332
+ 51 117
* 17333 17334
+ 17208 117
+ 6426 17336
* 17337 16747
= 17338 1
+ 64 7975
+ 17340 17203
+ 6426 17207
+ 17342 1
+ 6426 17228
= 17343 17344
spec 17325 7975 17326
spec 17345 17203 17346
* 64 17334
* 17332 17334
+ 17348 17349
* 6426 16747
* 17336 16747
+ 17351 17352
= 17353 1
+ 17340 17349
+ 17342 17352
= 17356 17343
= 17352 1
+ 17187 17189
+ 17359 17190
+ 17208 17210
+ 17361 1
+ 17208 17242
= 17362 17363
spec 17295 17189 17296
spec 17364 17190 17365
* 17187 17334
* 17 17334
+ 17367 17368
* 17208 16747
* 117 16747
+ 17370 17371
= 17372 1
+ 17359 17368
+ 17361 17371
= 17375 17362
= 17371 1
+ 6695 1692
+ 6725 6227
= 17379 6275
spec 53 17 1857
refl 17378
law 17382
subst 17380 6695 17 17381 17383
* 117 227
+ 6725 321
= 17385 17386
spec 6387 51 6388
spec 17387 117 17388
subst 17377 17378 17190 17384 17389
refl 17374
law 17391
subst 17376 17368 17190 17390 17392
+ 1 17371
= 17372 17394
= 17370 1
* 17187 51
* 17187 117
+ 17397 17398
* 17208 51
* 17208 132
+ 17400 17401
= 17402 1
+ 17187 17398
+ 17208 17401
= 17405 17235
= 17401 1
* 1692 117
* 1 17408
* 6227 132
* 5 17410
= 17411 59
* 6227 1
* 117 953
= 17413 17414
spec 6370 117 6371
spec 17415 117 17416
refl 17409
law 17418
subst 17412 17408 17188 17417 17419
* 17208 1
* 5 17413
= 17421 17422
spec 85 1692 6301
spec 17423 117 17424
subst 17407 17409 17189 17420 17425
refl 17404
law 17427
subst 17406 17398 17189 17426 17428
+ 1 17401
= 17402 17430
spec 53 17187 1857
refl 17399
law 17433
subst 17431 17397 17187 17432 17434
subst 17403 17404 17359 17429 17435
* 17208 227
+ 17400 17421
= 17437 17438
* 17290 8
* 17290 5
* 17290 1
+ 17441 17442
= 17440 17443
all 17444
spec 74 17187 1857
spec 17445 51 17446
spec 17439 117 17447
subst 17396 17399 17359 17436 17448
refl 17369
law 17450
subst 17395 17367 17359 17449 17451
subst 17373 17374 17360 17393 17452
* 17336 1
+ 17421 321
= 17454 17455
* 17291 1
+ 17442 59
= 17457 17458
all 17459
spec 80 17187 1857
spec 17460 17 17461
spec 17456 17334 17462
subst 17358 17369 17360 17453 17463
subst 17358 17360 17203 17366 17464
refl 17355
law 17466
subst 17357 17349 17203 17465 17467
+ 1 17352
= 17353 17469
= 17351 1
* 64 51
* 64 117
+ 17472 17473
* 6426 51
* 6426 132
+ 17475 17476
= 17477 1
+ 64 17473
+ 6426 17476
= 17480 13708
spec 7432 117 7433
refl 17479
law 17483
subst 17481 17473 7975 17482 17484
+ 1 17476
= 17477 17486
spec 53 64 1857
refl 17474
law 17489
subst 17487 17472 64 17488 17490
subst 17478 17479 17340 17485 17491
* 6426 227
+ 17475 7431
= 17493 17494
* 1692 8
* 1692 5
+ 17497 6428
= 17496 17498
all 17499
spec 74 64 1857
spec 17500 51 17501
spec 17495 117 17502
subst 17471 17474 17340 17492 17503
refl 17350
law 17505
subst 17470 17348 17340 17504 17506
subst 17354 17355 17341 17468 17507
* 17337 1
+ 7431 17454
= 17509 17510
* 17251 1
+ 6428 59
= 17512 17513
all 17514
spec 80 64 1857
spec 17515 17332 17516
spec 17511 17334 17517
subst 17339 17350 17341 17508 17518
subst 17339 17341 17205 17347 17519
* 17333 276
* 17337 635
= 17522 17509
= 635 1
+ 117 51
spec 4665 51 4666
= 1 16771
= 16771 1
s 4025
= 16775 198
refl 17529
law 17531
subst 17530 4025 117 4027 17532
addS 117 0
law 17534
subst 17528 17529 276 17533 17535
refl 17525
law 17537
subst 17527 17525 276 17536 17538
subst 17524 17525 17334 17526 17539
refl 17521
law 17541
subst 17523 276 17334 17540 17542
* 1 635
= 17198 17544
= 17197 1
+ 64 17187
+ 17547 17
+ 6426 17208
+ 17549 1
+ 6426 17235
= 17550 17551
spec 17325 17187 17326
spec 17552 17 17553
= 17197 4603
= 17196 1
* 1 13698
* 5 25
+ 6426 59
= 17558 17559
spec 73 5 16656
spec 17560 1692 17561
= 17196 59
= 950 1
= 950 42
refl 522
law 17566
subst 17565 429 1692 8123 17567
subst 17564 17251 13698 17256 17568
refl 525
law 17570
subst 17563 522 13698 17569 17571
subst 17556 17557 17547 17562 17572
refl 526
law 17574
subst 17555 525 17547 17573 17575
subst 17546 17548 17333 17554 17576
refl 527
law 17578
subst 17545 526 17333 17577 17579
subst 17331 17521 17335 17543 17580
subst 17331 17335 17205 17520 17581
refl 528
law 17583
subst 17330 527 17205 17582 17584
subst 17201 17206 17195 17329 17585
subst 17200 528 17195 17586 17584
+ 17189 13698
+ 17187 17588
+ 7975 17589
+ 64 17590
+ 17 17591
+ 17 6227
+ 17210 17593
+ 17208 17594
+ 17207 17595
+ 6426 17596
+ 117 17597
= 17598 1
+ 17 17590
+ 64 17600
+ 117 17596
+ 6426 17602
= 17603 13708
= 17602 1
+ 17 17589
+ 7975 17606
+ 117 17595
+ 17207 17608
= 17609 17228
= 17608 1
+ 17 17588
+ 17187 17612
+ 117 17594
+ 17208 17614
= 17615 17235
= 17614 1
+ 17189 17245
+ 117 17593
+ 17210 17619
= 17620 17242
refl 17618
law 17622
subst 17621 17245 17191 17250 17623
+ 117 17242
+ 17210 118
= 17625 17626
spec 8458 17189 8459
spec 17627 13698 17628
subst 17617 17618 17192 17624 17629
refl 17613
law 17631
subst 17616 17612 17192 17630 17632
+ 117 17235
+ 17208 118
= 17634 17635
spec 8458 17187 8459
spec 17636 17588 17637
subst 17611 17613 17193 17633 17638
refl 17607
law 17640
subst 17610 17606 17193 17639 17641
+ 117 17228
+ 17207 118
= 17643 17644
spec 8458 7975 8459
spec 17645 17589 17646
subst 17605 17607 17194 17642 17647
refl 17601
law 17649
subst 17604 17600 17194 17648 17650
+ 117 13708
+ 6426 118
= 17652 17653
spec 8458 64 8459
spec 17654 17590 17655
subst 17599 17601 17195 17651 17656
= 17185 118
= 17184 1
+ 1 6306
+ 51 17660
* 17661 13698
* 5 132
+ 5 17663
+ 51 17664
* 17665 17593
= 17666 1
+ 7975 17359
+ 64 17668
+ 13698 17669
+ 17207 17361
+ 6426 17671
+ 17593 17672
= 17673 1
+ 17189 1692
+ 17187 17675
+ 7975 17676
+ 64 17677
+ 5 17678
+ 17210 6227
+ 17208 17680
+ 17207 17681
+ 6426 17682
+ 17 17683
= 17684 1
+ 5 17677
+ 64 17686
+ 17 17682
+ 6426 17688
= 17689 13708
= 17688 1
+ 5 17676
+ 7975 17692
+ 17 17681
+ 17207 17694
= 17695 17228
= 17694 1
+ 5 17675
+ 17187 17698
+ 17 17680
+ 17208 17700
= 17701 17235
+ 17 17242
+ 17210 25
= 17703 17704
spec 7048 17189 7049
spec 17705 1692 17706
refl 17699
law 17708
subst 17702 17698 17588 17707 17709
+ 17 17235
+ 17208 25
= 17711 17712
spec 7048 17187 7049
spec 17713 17675 17714
subst 17697 17699 17589 17710 17715
refl 17693
law 17717
subst 17696 17692 17589 17716 17718
+ 17 17228
+ 17207 25
= 17720 17721
spec 7048 7975 7049
spec 17722 17676 17723
subst 17691 17693 17590 17719 17724
refl 17687
law 17726
subst 17690 17686 17590 17725 17727
+ 17 13708
+ 6426 25
= 17729 17730
spec 7048 64 7049
spec 17731 17677 17732
subst 17685 17687 17591 17728 17733
+ 1692 17669
+ 5 17735
+ 6227 17672
+ 17 17737
= 17738 25
= 17737 1
+ 1692 17668
+ 64 17741
+ 6227 17671
+ 6426 17743
= 17744 13708
= 17743 1
+ 1692 17359
+ 7975 17747
+ 6227 17361
+ 17207 17749
= 17750 17228
= 17749 1
+ 1692 17189
+ 17187 17753
+ 6227 17210
+ 17208 17755
= 17756 17235
spec 6276 17189 6277
refl 17754
law 17759
subst 17757 17753 17675 17758 17760
+ 6227 17235
+ 17208 6274
= 17762 17763
+ 6238 8
+ 6238 1
+ 5 17766
= 17765 17767
all 17768
spec 34 1692 1857
spec 17769 17187 17770
spec 17764 17189 17771
subst 17752 17754 17676 17761 17772
refl 17748
law 17774
subst 17751 17747 17676 17773 17775
+ 6227 17228
+ 17207 6274
= 17777 17778
spec 17769 7975 17770
spec 17779 17359 17780
subst 17746 17748 17677 17776 17781
refl 17742
law 17783
subst 17745 17741 17677 17782 17784
+ 6227 13708
+ 6426 6274
= 17786 17787
spec 17769 64 17770
spec 17788 17668 17789
subst 17740 17742 17678 17785 17790
refl 17736
law 17792
subst 17739 17735 17678 17791 17793
+ 17593 1
+ 17 6274
= 17795 17796
spec 5568 1692 5569
spec 17797 17669 17798
subst 17674 17736 17679 17794 17799
subst 17674 17679 17591 17734 17800
* 51 13698
* 17660 13698
+ 17802 17803
* 51 17593
* 17664 17593
+ 17805 17806
= 17807 1
+ 13698 17803
+ 17593 17806
= 17810 17795
= 17806 1
+ 7975 17189
+ 17547 17813
+ 17207 17210
+ 17549 17815
= 17816 1
+ 17187 17813
+ 64 17818
+ 17208 17815
+ 6426 17820
= 17821 13708
+ 17208 17228
+ 17207 17235
= 17823 17824
+ 17290 1
+ 5 17826
= 17293 17827
all 17828
spec 34 17187 1857
spec 17829 7975 17830
spec 17825 17189 17831
refl 17819
law 17833
subst 17822 17818 17668 17832 17834
spec 17552 17813 17553
subst 17817 17819 17669 17835 17836
* 6306 13698
+ 17557 17838
* 5 17593
* 17663 17593
+ 17840 17841
= 17842 1
+ 17547 17838
+ 17549 17841
= 17845 17550
= 17841 1
* 6306 5
* 6306 1692
+ 17848 17849
* 17663 17
* 17663 6227
+ 17851 17852
= 17853 1
+ 7975 17849
+ 17207 17852
= 17856 17228
= 17852 1
* 117 1692
* 1 17859
* 132 6227
* 5 17861
= 17862 59
= 17861 1
* 429 117
* 949 132
= 17866 8120
refl 17865
law 17868
subst 17867 429 1692 8123 17869
= 1 17866
* 949 1
* 132 321
= 17872 17873
all 17077
spec 86 117 1857
spec 17875 17 17876
spec 17874 117 17877
subst 17871 17865 17859 17878 17869
subst 17864 17865 17408 17870 17879
subst 17864 17408 17188 17417 17880
refl 17860
law 17882
subst 17863 17859 17188 17881 17883
* 17663 1
* 5 953
= 17885 17886
spec 85 117 6301
spec 17887 1692 17888
subst 17858 17860 17189 17884 17889
refl 17855
law 17891
subst 17857 17849 17189 17890 17892
+ 1 17852
= 17853 17894
= 17851 1
* 5 151
= 17897 59
spec 8121 5 8122
refl 7679
law 17900
subst 17898 153 6283 17899 17901
spec 17887 5 17888
subst 17896 7679 7975 17902 17903
refl 17850
law 17905
subst 17895 17848 7975 17904 17906
subst 17854 17855 17813 17893 17907
* 17663 25
+ 17851 17885
= 17909 17910
* 6186 8
* 6186 5
* 6186 1
+ 17913 17914
= 17912 17915
all 17916
spec 74 6306 1857
spec 17917 5 17918
spec 17911 1692 17919
subst 17847 17850 17813 17908 17920
refl 17844
law 17922
subst 17846 17838 17813 17921 17923
+ 1 17841
= 17842 17925
refl 17839
law 17927
subst 17926 17557 17547 17562 17928
subst 17843 17844 17814 17924 17929
* 17664 1
+ 59 17885
= 17931 17932
spec 79 6306 16681
spec 17933 13698 17934
subst 17812 17839 17814 17930 17935
subst 17812 17814 17669 17837 17936
refl 17809
law 17938
subst 17811 17803 17669 17937 17939
+ 1 17806
= 17807 17941
= 17805 1
* 51 1692
+ 17037 17944
* 51 6227
+ 10672 17946
= 17947 1
+ 5 17944
+ 17 17946
= 17950 25
spec 56 1692 1857
refl 17949
law 17953
subst 17951 17944 1692 17952 17954
+ 1 17946
= 17947 17956
spec 56 5 1857
refl 17945
law 17959
subst 17957 17037 5 17958 17960
subst 17948 17949 13698 17955 17961
* 51 25
+ 10672 55
= 17963 17964
* 51 8
+ 17037 55
= 17966 17967
all 17968
spec 74 51 1857
spec 17969 5 17970
spec 17965 1692 17971
subst 17943 17945 13698 17962 17972
refl 17804
law 17974
subst 17942 17802 13698 17973 17975
subst 17808 17809 17670 17940 17976
* 17665 1
+ 55 17931
= 17978 17979
spec 8039 17660 8040
spec 17980 13698 17981
subst 17667 17804 17670 17977 17982
subst 17667 17670 17591 17801 17983
* 17661 522
* 17665 950
= 17986 17978
refl 17985
law 17988
subst 17987 522 13698 17569 17989
* 1 950
= 17184 17991
= 740 1
+ 17660 51
+ 17664 51
= 17995 1
+ 51 6306
+ 1 17997
+ 5 227
+ 51 8
= 17999 18000
spec 34 1 1857
spec 33 51 18002
spec 18001 6306 18003
+ 6306 51
+ 1 18005
+ 17663 51
+ 5 18007
= 18008 8
+ 17663 1
+ 1 17663
= 18010 18011
spec 15 6306 1857
spec 18012 51 18013
refl 18006
law 18015
subst 18009 18005 17997 18014 18016
+ 17664 1
+ 5 18010
= 18018 18019
spec 22 6306 16554
spec 18020 51 18021
subst 17996 18006 17998 18017 18022
subst 17996 17998 17661 18004 18023
s 17660
= 1 17995
+ 17660 0
s 18027
+ 17664 0
s 18029
= 18030 198
add0 17660
law 18032
refl 18028
law 18034
subst 18031 18027 17660 18033 18035
addS 17660 0
law 18037
subst 17996 18028 18025 18036 18038
refl 17994
law 18040
subst 18026 17994 18025 18039 18041
= 740 198
= 642 1
* 17334 1
* 16747 5
= 18046 1
+ 55 321
+ 17037 951
= 18049 1
+ 1 321
+ 5 951
= 18052 8
refl 18051
law 18054
subst 18053 321 6306 10067 18055
+ 1 951
= 18049 18057
refl 18048
law 18059
subst 18058 55 1 17119 18060
subst 18050 18051 17660 18056 18061
* 16747 1
+ 55 953
= 18063 18064
spec 8039 117 8040
spec 18065 1 18066
subst 18047 18048 17660 18062 18067
= 642 64
refl 370
law 18070
subst 18069 276 17334 17540 18071
subst 18044 18045 17660 18068 18072
refl 521
law 18074
subst 18043 370 17660 18073 18075
subst 17993 18025 17994 18042 18076
subst 17993 17994 17661 18024 18077
refl 523
law 18079
subst 17992 521 17661 18078 18080
subst 17659 17985 17662 17990 18081
subst 17659 17662 17591 17984 18082
refl 524
law 18084
subst 17658 523 17591 18083 18085
subst 17186 17592 17195 17657 18086
subst 17186 17195 528 17587 18087
gen 18088
gen 18089
gen 18090
gen 18091
mp 533 17183 18092
intro 18093
imp 500 16000
all 18095
imp 18096 89
all 18097
imp 18098 89
imp 209 18099
all 18100
spec 18100 1 1857
mp 97 18102 6765
intro 18103
imp 369 16000
all 18105
imp 18106 89
all 18107
imp 18108 89
imp 239 18109
imp 18100 18110
all 18111
imp 10660 511
all 18113
imp 18114 89
all 18115
imp 18116 89
imp 102 18117
ind 18100
* 6 117
s 18120
* 18121 1
* 385 0
s 18123
= 18122 18124
imp 18125 89
all 18126
imp 18127 89
imp 10660 18128
all 18129
spec 18115 0 1857
mp 10660 10708 1857
mp 102 18132 6676
mp 185 10696 18133
intro 18134
dne 18135
intro 18136
gen 18137
mp 18130 18131 18138
intro 18139
intro 18140
mp 18118 18119 18141
spec 15255 5 15256
mp 107 18143 15258
mp 239 18144 1857
mp 209 1857 18145
* 14832 17
s 18147
= 16010 18148
imp 18149 89
all 18150
imp 18151 89
imp 1126 18152
all 18153
imp 18154 89
all 18155
imp 18156 89
* 461 5
= 18158 16203
imp 18159 89
all 18160
imp 18161 89
imp 18162 89
all 18163
* 591 5
= 18165 16214
imp 18166 89
all 18167
imp 18168 89
imp 18169 89
all 18170
imp 18171 89
imp 1085 18172
imp 9488 18173
imp 14830 18174
imp 1885 18175
imp 14477 14876
imp 312 18177
all 18178
* 759 5
s 16239
= 18180 18181
imp 18182 89
all 18183
imp 18184 89
imp 18185 89
all 18186
imp 18187 89
imp 239 18188
imp 14944 18189
imp 18179 18190
imp 2228 18191
all 18192
= 227 596
imp 18194 89
all 18195
imp 18196 89
= 59 764
imp 18198 89
all 18199
imp 18200 89
imp 444 18201
imp 312 18202
all 18203
* 792 5
* 11019 1
s 18206
= 18205 18207
imp 18208 89
all 18209
imp 18210 89
imp 18211 89
all 18212
imp 18213 89
imp 239 18214
imp 456 18215
imp 18204 18216
imp 18197 18217
all 18218
all 18219
spec 477 117 1857
spec 18220 17 18221
spec 18193 17 18222
spec 18176 5 18223
mp 440 18224 1857
mp 452 18225 1857
mp 6754 18226 9523
mp 814 18227 1857
* 16341 17
s 18229
= 16369 18230
imp 18231 89
all 18232
imp 18233 89
imp 1794 18234
all 18235
imp 18236 89
all 18237
imp 18238 89
* 15058 1
* 15086 17
s 18241
= 18240 18242
imp 18243 89
all 18244
imp 18245 89
imp 836 18246
all 18247
imp 18248 89
all 18249
imp 18250 89
* 132 18230
+ 18252 17
* 16341 18253
s 18254
= 16369 18255
imp 18256 89
all 18257
imp 18258 89
imp 1794 18259
all 18260
* 17 16203
+ 18262 1
spec 18249 18263 1857
* 792 1
= 18265 5
imp 18266 89
all 18267
imp 18268 89
s 16443
* 16059 18270
* 117 18270
+ 18272 5
* 14832 18273
s 18274
= 1 18255
* 16341 1
s 18277
* 132 18278
+ 18279 1
* 16341 18280
s 18281
* 16343 18278
= 18282 18283
* 15086 1
s 18285
* 5 18286
+ 18287 1
* 15086 18288
s 18289
* 15086 5
s 18291
* 18292 18286
= 18290 18293
all 18294
spec 488 14832 1857
spec 18295 117 18296
spec 18284 5 18297
refl 18275
law 18299
subst 18276 18275 18271 18298 18300
* 16343 18230
= 16369 18302
imp 18303 89
all 18304
imp 18305 89
* 15086 445
s 18307
= 18265 18308
imp 18309 89
all 18310
imp 18311 89
* 18308 5
= 18265 18313
imp 18314 89
all 18315
imp 18316 89
imp 18312 18317
= 16294 17
imp 18319 89
all 18320
imp 18321 89
= 16294 69
imp 18323 89
all 18324
imp 18325 89
imp 18322 18326
all 18327
* 198 589
s 18329
spec 332 18330 1857
spec 18328 16059 18331
spec 18318 18270 18332
= 18240 18308
imp 18334 89
all 18335
imp 18336 89
imp 1269 18337
spec 18338 1 1857
spec 215 1 1857
spec 214 132 18340
mp 1794 11798 1857
mp 3999 18341 18342
mp 1178 18343 1857
mp 12593 18339 18344
mp 16373 18333 18345
mp 18306 1857 18346
intro 18347
* 15086 117
s 18349
* 18308 18350
= 18240 18351
imp 18352 89
all 18353
imp 18354 89
subst 1048 1 132 1857 4037
* 832 764
s 18357
* 18358 1
= 18359 5
imp 18360 89
all 18361
imp 18362 89
* 18270 16059
= 1 18302
* 16343 1
* 1 16343
= 18366 18367
spec 66 16059 1857
spec 18368 18270 18369
refl 18271
law 18371
subst 18365 18271 18364 18370 18372
* 2824 1
= 18374 18230
imp 18375 89
all 18376
imp 18377 89
= 18359 18350
imp 18379 89
all 18380
imp 18381 89
* 18350 5
= 18359 18383
imp 18384 89
all 18385
imp 18386 89
imp 18382 18387
* 882 797
s 18389
* 18390 1
= 18391 17
imp 18392 89
all 18393
imp 18394 89
= 18391 69
imp 18396 89
all 18397
imp 18398 89
imp 18395 18399
all 18400
spec 332 2800 1857
spec 18401 18270 18402
spec 18388 16059 18403
* 2800 17
= 18405 18270
spec 18376 17 1857
mp 18406 18407 1857
intro 18408
mp 18378 18404 18409
subst 18363 18364 18271 18373 18410
subst 18355 132 1 18356 18411
mp 18306 1857 18412
intro 18413
mp 1178 18348 18414
intro 18415
dne 18416
subst 18269 18271 18275 18301 18417
intro 18418
gen 18419
mp 18261 18264 18420
intro 18421
mp 18251 1857 18422
intro 18423
gen 18424
mp 18161 1857 18425
intro 18426
dne 18427
mp 18239 1857 18428
intro 18429
gen 18430
mp 18164 18228 18431
intro 18432
dne 18433
mp 18157 1857 18434
intro 18435
gen 18436
mp 18098 18146 18437
intro 18438
dne 18439
intro 18440
intro 18441
gen 18442
mp 18112 18142 18443
mp 18101 18104 18444
intro 18445
intro 18446
gen 18447
gen 18448
mp 520 18094 18449
intro 18450
s 153
* 17 18452
+ 18453 5
* 117 18454
s 18455
= 18456 1
* 5 1466
* 1 18458
+ 6281 6426
+ 18459 18460
+ 51 18461
s 429
* 18463 18452
= 1 18464
= 18464 1
+ 51 6426
+ 51 6281
* 18467 18468
+ 51 1692
+ 51 6283
* 18470 18471
= 18472 1
+ 18459 6426
+ 18468 18474
* 5 17188
+ 18476 1692
+ 18471 18477
= 18478 1
+ 6281 18474
+ 51 18480
+ 6283 18477
+ 51 18482
= 18483 227
+ 18476 1
+ 6283 18485
+ 6283 1
+ 18476 18487
= 18486 18488
+ 1690 8
+ 1690 1
+ 5 18491
= 18490 18492
all 18493
spec 34 6281 1857
spec 18494 18459 18495
spec 18489 6426 18496
refl 18481
law 18498
subst 18484 18480 18461 18497 18499
+ 18471 1
+ 51 18487
= 18501 18502
+ 8035 1
= 18504 18000
all 18505
spec 23 51 1857
spec 18506 6281 18507
spec 18503 18474 18508
subst 18479 18481 18462 18500 18509
* 51 18468
* 6426 18468
+ 18511 18512
* 51 18471
* 1692 18471
+ 18514 18515
= 18516 1
+ 18468 18512
+ 18471 18515
= 18519 18501
= 18515 1
+ 6426 18459
spec 13711 18459 13712
* 6426 6281
+ 17475 18524
* 1692 51
* 1692 6283
+ 18526 18527
= 18528 1
+ 6426 18524
+ 1692 18527
= 18531 13709
= 18527 1
* 5 7628
* 17 7704
= 18535 1
* 64 1466
spec 7432 1466 7433
* 59 1466
* 69 1465
* 1 1465
= 18540 18541
refl 18539
law 18543
subst 18542 59 64 7440 18544
= 1 18540
spec 84 1466 7445
subst 18546 18539 18534 18547 18544
subst 18536 18539 18537 18545 18548
subst 18536 18537 18459 18538 18549
* 5 7649
* 17 7651
= 18552 70
refl 18551
law 18554
subst 18553 7649 7628 7667 18555
spec 6430 6281 6433
subst 18533 18551 18534 18556 18557
subst 18533 18534 18459 18550 18558
refl 18530
law 18560
subst 18532 18524 18459 18559 18561
+ 1 18527
= 18528 18563
spec 53 6426 1857
refl 18525
law 18566
subst 18564 17475 6426 18565 18567
subst 18529 18530 18522 18562 18568
* 1692 227
+ 18526 6428
= 18570 18571
* 6227 8
* 6227 5
+ 18574 17413
= 18573 18575
all 18576
spec 74 6426 1857
spec 18577 51 18578
spec 18572 6281 18579
subst 18521 18525 18522 18569 18580
subst 18521 18522 18474 18523 18581
refl 18518
law 18583
subst 18520 18512 18474 18582 18584
+ 1 18515
= 18516 18586
= 18514 1
* 51 6281
+ 228 18589
* 51 6283
+ 228 18591
= 18592 1
+ 51 18589
+ 51 18591
= 18595 227
spec 56 6281 1857
refl 18594
law 18598
subst 18596 18589 6281 18597 18599
+ 1 18591
= 18592 18601
spec 56 51 1857
refl 18590
law 18604
subst 18602 228 51 18603 18605
subst 18593 18594 18468 18600 18606
* 51 227
+ 228 55
= 18608 18609
spec 17969 51 17970
spec 18610 6281 18611
subst 18588 18590 18468 18607 18612
refl 18513
law 18614
subst 18587 18511 18468 18613 18615
subst 18517 18518 18475 18585 18616
* 18470 1
+ 55 6428
= 18618 18619
spec 8039 6426 8040
spec 18620 18468 18621
subst 18473 18513 18475 18617 18622
subst 18473 18475 18462 18510 18623
* 18467 479
* 18470 18452
= 18626 18618
= 18452 1
+ 6281 51
+ 1 6283
= 18487 18630
spec 15 6281 1857
spec 18631 51 18632
s 6281
+ 6283 51
= 1 18635
= 18635 1
+ 6281 0
s 18638
+ 6283 0
s 18640
= 18641 198
add0 6281
law 18643
refl 18639
law 18645
subst 18642 18638 6281 18644 18646
addS 6281 0
law 18648
subst 18637 18639 18634 18647 18649
refl 18629
law 18651
subst 18636 18629 18634 18650 18652
= 18452 198
refl 479
law 18655
subst 18654 70 6281 6330 18656
subst 18628 18634 18629 18653 18657
subst 18628 18629 18468 18633 18658
refl 18625
law 18660
subst 18627 479 18468 18659 18661
* 1 18452
= 18464 18663
= 18463 1
+ 6426 51
spec 13711 51 13712
s 6426
+ 1692 51
= 1 18669
= 18669 1
+ 6426 0
s 18672
+ 1692 0
s 18674
= 18675 198
add0 6426
law 18677
refl 18673
law 18679
subst 18676 18672 6426 18678 18680
addS 6426 0
law 18682
subst 18671 18673 18668 18681 18683
refl 18666
law 18685
subst 18670 18666 18668 18684 18686
= 18463 198
refl 484
law 18689
subst 18688 69 6426 6438 18690
subst 18665 18668 18666 18687 18691
subst 18665 18666 18467 18667 18692
refl 485
law 18694
subst 18664 484 18467 18693 18695
subst 18466 18625 18469 18662 18696
subst 18466 18469 18462 18624 18697
subst 18465 485 18462 18698 18695
+ 18461 51
+ 6283 1692
+ 18476 18701
+ 18702 51
= 18703 1
+ 51 18460
+ 18459 18705
+ 18476 227
+ 51 18485
= 18707 18708
* 17 17209
+ 18710 8
+ 18710 1
+ 5 18712
= 18711 18713
all 18714
spec 34 18459 1857
spec 18715 51 18716
spec 18709 18460 18717
+ 18460 51
+ 18459 18719
+ 18701 51
+ 18476 18721
= 18722 18485
= 18721 1
+ 6281 18467
+ 6283 227
= 18726 18502
spec 18494 51 18495
spec 18727 6426 18728
+ 6281 18666
+ 6283 18669
= 18731 18487
refl 18730
law 18733
subst 18732 18666 18467 18667 18734
+ 18701 1
+ 6283 13709
= 18736 18737
+ 7484 1
= 18739 18490
all 18740
spec 23 6281 1857
spec 18741 6426 18742
spec 18738 51 18743
subst 18724 18730 18725 18735 18744
subst 18724 18725 18705 18729 18745
refl 18720
law 18747
subst 18723 18719 18705 18746 18748
+ 18702 1
+ 18476 18736
= 18750 18751
+ 18710 5
+ 18753 1
= 18754 18711
all 18755
spec 23 18459 1857
spec 18756 18460 18757
spec 18752 51 18758
subst 18704 18720 18706 18749 18759
subst 18704 18706 18462 18718 18760
s 18461
= 1 18703
+ 18461 0
s 18764
+ 18702 0
s 18766
= 18767 198
add0 18461
law 18769
refl 18765
law 18771
subst 18768 18764 18461 18770 18772
addS 18461 0
law 18774
subst 18704 18765 18762 18773 18775
refl 18700
law 18777
subst 18763 18700 18762 18776 18778
= 18456 198
= 18455 1
+ 7420 5
+ 1 18782
* 17 18783
+ 7636 17
+ 5 18785
* 117 18786
= 18787 1
* 17 18782
+ 70 18789
* 117 18785
+ 153 18791
= 18792 1
+ 6281 18789
+ 6283 18791
= 18795 18487
= 18791 1
* 17 7420
+ 18798 69
* 117 7636
+ 18800 429
= 18801 1
+ 18459 69
+ 18476 429
= 18804 18485
refl 18803
law 18806
subst 18805 69 6426 6438 18807
+ 1 429
= 18801 18809
= 18800 1
* 17 6426
* 1 18812
* 5 17859
= 18814 59
= 17859 1
* 6426 17
spec 6430 17 6433
* 69 17
= 17865 6306
refl 18819
law 18821
subst 18820 69 6426 6438 18822
= 1 17865
spec 6445 17 6446
subst 18824 18819 18812 18825 18822
subst 18816 18819 18817 18823 18826
subst 18816 18817 18458 18818 18827
refl 18813
law 18829
subst 18815 18812 18458 18828 18830
* 6281 6426
spec 6354 6426 6355
* 70 6426
* 153 1692
= 18835 17187
refl 18834
law 18837
subst 18836 70 6281 6330 18838
= 1 18835
spec 6366 6426 6372
subst 18840 18834 18798 18841 18838
subst 18811 18834 18832 18839 18842
subst 18811 18832 18813 18833 18843
subst 18811 18813 18459 18831 18844
refl 18799
law 18846
subst 18810 18798 18459 18845 18847
subst 18802 18803 18474 18808 18848
* 117 7637
+ 18800 321
= 18850 18851
spec 6387 7420 6388
spec 18852 5 18853
subst 18797 18799 18474 18849 18854
refl 18794
law 18856
subst 18796 18789 18474 18855 18857
+ 1 18791
= 18792 18859
refl 18790
law 18861
subst 18860 70 6281 6330 18862
subst 18793 18794 18480 18858 18863
spec 6387 1 6388
spec 16618 18782 18865
subst 18788 18790 18480 18864 18866
subst 18788 18480 18461 18497 18867
= 18455 321
= 18454 1
+ 18782 1
+ 18785 5
= 18872 1
+ 7420 13
+ 7636 8
+ 5 7637
= 18875 18876
* 17 6227
+ 18878 8
+ 18878 1
+ 5 18880
= 18879 18881
all 18882
spec 34 7420 1857
spec 18883 1 18884
spec 18877 5 18885
+ 7420 8
+ 7636 18
= 18888 7637
refl 18887
law 18890
subst 18889 8 13 10125 18891
+ 18785 1
+ 7636 25
= 18893 18894
+ 18878 5
+ 18896 1
= 18897 18879
all 18898
spec 23 7420 1857
spec 18899 5 18900
spec 18895 1 18901
subst 18873 18887 18874 18892 18902
subst 18873 18874 18783 18886 18903
= 18454 13
= 18453 1
* 5 18468
* 17 18471
= 18908 1
+ 5 7420
spec 7187 7420 7188
+ 6685 7427
+ 6695 7428
= 18913 1
+ 5 7427
+ 17 7428
= 18916 25
refl 18915
law 18918
subst 18917 7427 7420 7449 18919
= 18913 7712
refl 18912
law 18922
subst 18921 6685 5 16628 18923
subst 18914 18915 18910 18920 18924
spec 16635 6281 16636
subst 18909 18912 18910 18925 18926
subst 18909 18910 18782 18911 18927
= 18453 70
refl 480
law 18930
subst 18929 479 18468 18659 18931
subst 18906 18907 18782 18928 18932
refl 481
law 18934
subst 18905 480 18782 18933 18935
subst 18870 18871 18783 18904 18936
refl 482
law 18938
subst 18869 481 18783 18937 18939
subst 18781 18784 18461 18868 18940
refl 483
law 18942
subst 18780 482 18461 18941 18943
subst 18457 18762 18700 18779 18944
subst 18457 18700 18462 18761 18945
subst 18457 18462 485 18699 18946
gen 18947
gen 18948
gen 18949
mp 489 18451 18950
intro 18951
* 1162 5
* 2800 1
s 18954
= 18953 18955
imp 18956 89
all 18957
imp 18958 89
imp 18959 89
all 18960
imp 18961 89
= 58 445
imp 18963 89
all 18964
spec 14829 198 1857
spec 303 1 1857
mp 303 18966 18967
imp 709 191
imp 10937 18969
spec 10705 17 10706
spec 18970 117 18971
+ 198 5
= 18973 17
spec 498 5 1857
+ 6 17
= 18976 1
+ 51 13
+ 173 5
= 1 18979
= 18979 1
+ 51 17
+ 18982 5
= 18983 1
+ 51 18
= 18985 227
refl 18000
law 18987
subst 18986 8 13 10125 18988
+ 18982 1
+ 51 25
= 18990 18991
spec 18506 5 18507
spec 18992 1 18993
subst 18984 18000 18978 18989 18994
= 18979 13
= 173 1
+ 5 51
spec 7187 51 7188
+ 17 51
= 1 19000
= 19000 1
s 9702
s 4040
= 19004 198
refl 19003
law 19006
subst 19005 9702 5 9705 19007
addS 5 0
law 19009
subst 19002 19003 6 19008 19010
refl 18998
law 19012
subst 19001 18998 6 19011 19013
subst 18997 18998 8035 18999 19014
refl 7
law 19016
subst 18996 6 8035 19015 19017
subst 18981 18504 18978 18995 19018
subst 18980 7 18978 19019 19017
+ 227 5
spec 18506 1 18507
spec 18505 5 19022
= 18976 42
= 6 1
+ 1 51
spec 15 1 1857
spec 14 51 19027
= 1 18998
= 18998 1
s 7219
= 19003 198
refl 19031
law 19033
subst 19032 7219 1 8965 19034
addS 1 0
law 19036
subst 19030 19031 198 19035 19037
refl 19026
law 19039
subst 19029 19026 198 19038 19040
subst 19025 19026 227 19028 19041
refl 18973
law 19043
subst 19024 198 227 19042 19044
subst 18977 19021 18978 19023 19045
subst 18977 18978 7 19020 19046
subst 18977 7 17 1857 19047
mp 18974 18975 19048
intro 19049
mp 500 18972 19050
mp 1068 19051 1857
mp 1085 18968 19052
* 14965 5
s 18374
= 19054 19055
imp 19056 89
all 19057
imp 19058 89
imp 19059 89
all 19060
imp 19061 89
* 1162 1
* 1161 1161
* 1161 19064
s 19065
= 19063 19066
imp 19067 89
all 19068
= 227 1161
imp 19070 89
all 19071
imp 19072 89
spec 427 457 1857
= 227 642
imp 19075 89
all 19076
imp 19077 89
imp 312 19078
imp 16150 19079
spec 319 173 1857
spec 19080 445 19081
mp 16146 19082 16181
mp 2228 19083 1857
mp 19073 19074 19084
* 13085 5
s 18359
= 19086 19087
imp 19088 89
all 19089
imp 19090 89
imp 19091 89
all 19092
imp 19093 89
* 635 14964
* 10977 19095
+ 19096 5
* 14965 19097
= 19098 19055
imp 19099 89
all 19100
imp 19101 89
* 276 1161
* 2159 19103
+ 19104 1
spec 19092 19105 1857
* 1162 19105
* 2800 19104
s 19108
= 19107 19109
spec 19100 19104 1857
= 19098 1
* 1162 19104
+ 19113 19063
* 14965 19096
+ 19115 19054
= 19116 1
+ 19113 19066
* 14964 14964
* 14964 19119
s 19120
+ 19115 19121
= 19122 1
* 590 19104
s 19124
+ 19113 19125
* 965 19096
s 19127
+ 19115 19128
= 19129 1
+ 1162 590
* 19131 19104
s 19132
+ 14965 965
* 19134 19096
s 19135
* 1 19096
s 19137
= 19136 19138
= 1 2824
= 2824 1
+ 276 173
* 19142 589
s 19143
+ 635 276
* 19145 596
s 19146
= 19147 1
+ 1161 590
s 19149
= 1 19134
+ 14965 1
+ 14964 1
s 19153
= 19152 19154
spec 11 1161 1857
spec 19155 590 19156
refl 19131
law 19158
subst 19151 19131 19150 19157 19159
= 19147 198
* 19145 1
+ 645 370
= 19162 19163
+ 637 5
* 19165 1
+ 15468 59
= 19166 19167
all 19168
spec 80 276 1857
spec 19169 173 19170
spec 19164 589 19171
refl 19144
law 19173
subst 19161 19143 19149 19172 19174
subst 19148 19150 19131 19160 19175
s 5577
= 2824 19177
+ 276 17
s 19179
= 1 19145
addS 276 17
law 19182
refl 19142
law 19184
subst 19181 19142 19180 19183 19185
= 637 198
+ 635 117
= 1 19188
refl 19179
law 19190
subst 19189 19179 132 1857 19191
refl 635
law 19193
subst 19187 132 19179 19192 19194
subst 16770 19180 19142 19186 19195
refl 2800
law 19197
subst 19178 635 19142 19196 19198
subst 19141 19144 19131 19176 19199
subst 19140 2800 19131 19200 19198
refl 19133
law 19202
subst 19139 19131 2800 19201 19203
+ 19113 19124
s 19205
+ 19115 19127
s 19207
= 19208 198
= 1 19135
* 19134 1
* 14965 1
* 965 1
+ 19212 19213
= 19211 19214
+ 13085 5
* 19216 1
* 13085 1
+ 19218 59
= 19217 19219
all 19220
spec 80 1162 1857
spec 19221 590 19222
spec 19215 19104 19223
refl 19132
law 19225
subst 19210 19132 19205 19224 19226
refl 19206
law 19228
subst 19209 19205 19132 19227 19229
addS 19113 19124
law 19231
subst 19130 19206 19133 19230 19232
subst 19130 19133 19109 19204 19233
+ 19115 198
= 19122 19235
= 1 19127
= 19127 1
* 173 2159
* 589 19103
* 19239 19240
* 596 19095
* 1 19242
= 19243 19120
* 276 10977
= 1 19245
= 19245 1
* 173 5
* 276 19248
* 276 17
* 635 19250
= 19251 645
refl 19249
law 19253
subst 19252 19248 589 1857 19254
+ 7636 6283
+ 6426 19256
+ 5 19257
= 1 19251
= 19251 1
+ 5 6426
* 17334 19261
* 16747 17190
= 19263 1
+ 19261 19256
+ 17190 1
+ 17 13709
= 19266 19267
spec 5568 6426 5569
spec 19268 19256 19269
* 51 19261
* 117 19261
+ 19271 19272
* 51 17190
* 132 17190
+ 19274 19275
= 19276 1
+ 19261 19272
+ 17190 19275
= 19279 19266
= 19275 1
+ 6283 7636
+ 1 1690
= 18491 19283
spec 15 6283 1857
spec 19284 7636 19285
* 117 6426
+ 153 19287
* 132 1692
+ 151 19289
= 19290 1
+ 6283 19287
+ 1690 19289
= 19293 18491
= 19289 1
* 17 949
= 19296 70
refl 7471
law 19298
subst 19297 429 1692 8123 19299
* 17 953
= 7486 19301
spec 6431 117 6432
spec 19302 17 19303
* 153 17
* 151 117
= 19306 6306
refl 19305
law 19308
subst 19307 153 6283 17899 19309
= 1 19306
* 151 1
* 132 70
= 19312 19313
spec 17875 5 17876
spec 19314 17 19315
subst 19311 19305 19287 19316 19309
subst 19295 19305 7466 19310 19317
subst 19295 7466 7471 19304 19318
subst 19295 7471 7636 19300 19319
refl 19292
law 19321
subst 19294 19287 7636 19320 19322
+ 1 19289
= 19290 19324
refl 19288
law 19326
subst 19325 153 6283 17899 19327
subst 19291 19292 19282 19323 19328
* 132 25
+ 151 953
= 19330 19331
* 445 8
+ 1341 1344
= 19333 19334
all 19335
spec 74 117 1857
spec 19336 5 19337
spec 19332 6426 19338
subst 19281 19288 19282 19329 19339
subst 19281 19282 19256 19286 19340
refl 19278
law 19342
subst 19280 19272 19256 19341 19343
+ 1 19275
= 19276 19345
= 19274 1
* 51 6426
+ 17037 19348
+ 10672 17944
= 19350 1
+ 5 19348
+ 17 17944
= 19353 25
spec 56 6426 1857
refl 19352
law 19356
subst 19354 19348 6426 19355 19357
+ 1 17944
= 19350 19359
refl 19349
law 19361
subst 19360 17037 5 17958 19362
subst 19351 19352 19261 19358 19363
spec 17965 6426 17971
subst 19347 19349 19261 19364 19365
refl 19273
law 19367
subst 19346 19271 19261 19366 19368
subst 19277 19278 19265 19344 19369
spec 18065 19261 18066
subst 19264 19273 19265 19370 19371
subst 19264 19265 19258 19270 19372
* 17334 19248
* 16747 19250
= 19375 18063
= 19250 1
* 18982 5
* 17334 17
= 19379 1
+ 17037 69
+ 10672 429
= 19382 1
+ 5 69
+ 17 429
= 19385 25
refl 19384
law 19387
subst 19386 69 6426 6438 19388
= 19382 18809
refl 19381
law 19391
subst 19390 17037 5 17958 19392
subst 19383 19384 19261 19389 19393
= 18045 18048
spec 8039 17 8040
spec 19395 5 19396
subst 19380 19381 19261 19394 19397
= 19250 6281
= 276 1
spec 4604 51 4605
= 1 17525
= 17525 1
= 17529 198
refl 19004
law 19405
subst 19404 4040 17 4042 19406
addS 17 0
law 19408
subst 19403 19004 173 19407 19409
refl 19000
law 19411
subst 19402 19000 173 19410 19412
subst 19400 19000 18982 19401 19413
refl 19248
law 19415
subst 19399 173 18982 19414 19416
subst 19377 19378 19261 19398 19417
refl 19374
law 19419
subst 19376 19248 19261 19418 19420
* 1 19250
= 19251 19422
subst 19423 276 17334 17540 19254
subst 19260 19374 19262 19421 19424
subst 19260 19262 19258 19373 19425
subst 19259 19249 19258 19426 19254
+ 5 6283
* 18982 19428
+ 17 1690
* 17334 19430
= 19431 1
+ 6426 7636
+ 19428 19433
+ 1692 18878
+ 19430 19435
= 19436 1
+ 6283 19433
+ 5 19438
+ 1690 19435
+ 17 19440
= 19441 25
= 19440 1
+ 6426 19282
+ 1690 18878
+ 1692 19445
= 19446 13709
refl 19444
law 19448
subst 19447 19282 19256 19286 19449
+ 1690 13709
+ 1692 18491
= 19451 19452
+ 6225 8
+ 5 6474
= 19454 19455
all 19456
spec 34 6283 1857
spec 19457 6426 19458
spec 19453 7636 19459
subst 19443 19444 19257 19450 19460
refl 19439
law 19462
subst 19442 19438 19257 19461 19463
+ 19430 1
+ 17 18491
= 19465 19466
spec 5568 6283 5569
spec 19467 19433 19468
subst 19437 19439 19258 19464 19469
* 51 19428
* 17 19428
+ 19471 19472
* 51 19430
* 117 19430
+ 19474 19475
= 19476 1
+ 19428 19472
+ 19430 19475
= 19479 19465
= 19475 1
+ 69 7428
* 117 1690
+ 429 19483
= 19484 1
+ 6426 7428
+ 1692 19483
= 19487 13709
= 19483 1
* 6426 117
spec 6430 117 6433
* 429 132
= 19492 8120
refl 7436
law 19494
subst 19493 69 6426 6438 19495
= 1 19492
spec 6445 117 6446
subst 19497 7436 7428 19498 19495
subst 19489 7436 19490 19496 19499
subst 19489 19490 7636 19491 19500
refl 19486
law 19502
subst 19488 7428 7636 19501 19503
+ 1 19483
= 19484 19505
refl 19482
law 19507
subst 19506 69 6426 6438 19508
subst 19485 19486 19433 19504 19509
* 117 25
+ 429 321
= 19511 19512
spec 6387 5 6388
spec 19513 6283 19514
subst 19481 19482 19433 19510 19515
refl 19478
law 19517
subst 19480 19472 19433 19516 19518
+ 1 19475
= 19476 19520
= 19474 1
+ 17037 18591
* 51 1690
+ 10672 19524
= 19525 1
+ 5 18591
+ 17 19524
= 19528 25
spec 56 6283 1857
refl 19527
law 19531
subst 19529 18591 6283 19530 19532
+ 1 19524
= 19525 19534
refl 19523
law 19536
subst 19535 17037 5 17958 19537
subst 19526 19527 19428 19533 19538
spec 17965 6283 17971
subst 19522 19523 19428 19539 19540
refl 19473
law 19542
subst 19521 19471 19428 19541 19543
subst 19477 19478 19434 19519 19544
spec 19395 19428 19396
subst 19432 19473 19434 19545 19546
subst 19432 19434 19258 19470 19547
* 18982 2159
* 17334 10977
= 19550 18045
= 10977 1
* 17334 5
* 16747 17
= 19554 1
+ 17037 153
+ 10672 151
= 19557 1
+ 5 153
+ 17 151
= 19560 25
refl 19559
law 19562
subst 19561 153 6283 17899 19563
+ 1 151
= 19557 19565
refl 19556
law 19567
subst 19566 17037 5 17958 19568
subst 19558 19559 19428 19564 19569
spec 18065 5 18066
subst 19555 19556 19428 19570 19571
= 10977 6281
refl 2159
law 19574
subst 19573 276 17334 17540 19575
subst 19552 19553 19428 19572 19576
refl 19549
law 19578
subst 19551 2159 19428 19577 19579
* 1 10977
= 19245 19581
refl 19239
law 19583
subst 19582 173 18982 19414 19584
subst 19247 19549 19429 19580 19585
subst 19247 19429 19258 19548 19586
subst 19247 19258 19249 19427 19587
subst 19247 19249 1161 19255 19588
subst 19246 19239 1161 19589 19584
* 14964 1
= 19591 19120
= 1 19242
= 19242 1
* 589 276
* 19595 1161
* 596 635
* 19597 14964
* 1 14964
= 19598 19599
spec 5578 276 5579
refl 19596
law 19602
subst 19600 19595 1161 19601 19603
= 1 19598
* 19597 1
* 596 645
= 19606 19607
* 1761 1
* 764 59
= 19609 19610
all 19611
spec 86 589 1857
spec 19612 276 19613
spec 19608 1161 19614
subst 19605 19596 19240 19615 19603
subst 19594 19596 19064 19604 19616
refl 19240
law 19618
subst 19593 19240 19064 19617 19619
refl 19065
law 19621
subst 19592 19064 19240 19620 19622
subst 19244 1161 19239 19590 19623
* 10977 1
* 965 19625
* 19245 5576
= 19626 19627
* 11924 59
* 642 1763
= 19629 19630
all 19631
* 15465 59
* 837 70
= 19633 19634
all 19635
all 19636
spec 435 173 1857
spec 19637 589 19638
spec 19632 2159 19639
spec 19628 19103 19640
subst 19238 19241 19065 19624 19641
refl 19124
law 19643
subst 19237 19124 19065 19642 19644
refl 19118
law 19646
subst 19236 19065 19124 19645 19647
subst 19123 19126 19109 19234 19648
+ 19115 1
= 19116 19650
refl 19114
law 19652
subst 19651 19063 19066 1857 19653
subst 19117 19118 19109 19649 19654
+ 19096 1
* 14965 19656
+ 19115 19212
= 19657 19658
* 13085 8
+ 19086 19218
= 19660 19661
all 19662
spec 74 1162 1857
spec 19663 19104 19664
spec 19659 1 19665
subst 19112 19114 19109 19655 19666
mp 19110 19111 19667
intro 19668
mp 19102 19106 19669
intro 19670
mp 19094 1857 19671
intro 19672
gen 19673
mp 19069 19085 19674
intro 19675
dne 19676
mp 19062 1857 19677
intro 19678
gen 19679
mp 18965 19053 19680
intro 19681
dne 19682
mp 18962 1857 19683
intro 19684
gen 19685
mp 238 1857 19686
intro 19687
dne 19688
intro 19689
intro 19690
intro 19691
intro 19692
gen 19693
gen 19694
gen 19695
gen 19696
mp 478 18952 19697
intro 19698
* 949 69
= 19700 1
* 117 83
* 117 69
* 132 19703
= 19704 1
* 117 7279
* 151 153
= 1 19707
spec 19314 70 19315
refl 431
law 19710
subst 19708 431 19706 19709 19711
= 19704 953
= 19703 1
= 1 7422
subst 19715 7279 7420 7454 7452
* 17 64
= 19287 1
* 70 5
= 19305 6281
refl 19719
law 19721
subst 19720 70 6281 6330 19722
= 1 19305
spec 6366 5 6372
subst 19724 19719 19717 19725 19722
subst 19718 19719 7464 19723 19726
subst 19718 7464 7470 7476 19727
subst 19718 7470 7420 7475 19728
= 19703 321
refl 83
law 19731
subst 19730 59 64 7440 19732
subst 19714 19717 7420 19729 19733
subst 19714 7420 7279 19716 19734
refl 19702
law 19736
subst 19713 83 7279 19735 19737
subst 19705 19706 431 19712 19738
spec 17874 59 17877
subst 19701 19702 431 19739 19740
gen 19741
gen 19742
gen 19743
gen 19744
mp 436 19699 19745
intro 19746
* 17 1466
s 19748
= 13757 19749
imp 19750 89
all 19751
imp 19752 89
s 59
* 6 19754
= 19755 422
spec 19751 19754 1857
s 64
* 198 19758
* 1 1455
s 19760
= 19759 19761
s 6
* 6 5
s 19764
* 19763 19765
= 19766 1
+ 1455 19760
+ 1455 19768
+ 1455 19769
+ 1 19770
+ 1 19771
+ 1 19772
+ 51 19773
+ 51 19774
* 198 2033
s 19776
* 6 250
s 19778
= 1 19779
= 19779 1
+ 19774 51
+ 247 421
+ 247 19783
+ 247 19784
+ 5 19785
+ 5 19786
+ 5 19787
+ 51 19788
+ 19789 51
= 19790 1
+ 19773 51
+ 51 19792
+ 19788 51
+ 51 19794
= 19795 227
= 19794 1
+ 51 19772
+ 1 19798
spec 18001 19772 18003
+ 19772 51
+ 1 19801
+ 19787 51
+ 5 19803
= 19804 8
= 19803 1
+ 51 19771
+ 1 19807
spec 18001 19771 18003
+ 19771 51
+ 1 19810
+ 19786 51
+ 5 19812
= 19813 8
= 19812 1
+ 51 19770
+ 1 19816
spec 18001 19770 18003
+ 19770 51
+ 1 19819
+ 19785 51
+ 5 19821
= 19822 8
= 19821 1
+ 51 19769
+ 1455 19825
+ 247 227
+ 51 256
= 19827 19828
+ 1466 8
+ 5 3920
= 19830 19831
all 19832
spec 34 1455 1857
spec 19833 51 19834
spec 19829 19769 19835
+ 19769 51
+ 1455 19837
+ 19784 51
+ 247 19839
= 19840 256
= 19839 1
+ 51 19768
+ 1455 19843
spec 19829 19768 19835
+ 19768 51
+ 1455 19846
+ 19783 51
+ 247 19848
= 19849 256
= 19848 1
+ 51 19760
+ 1455 19852
spec 19829 19760 19835
+ 19760 51
+ 1455 19855
+ 421 51
+ 247 19857
= 19858 256
+ 421 1
+ 1 421
= 19860 19861
spec 15 19760 1857
spec 19862 51 19863
refl 19856
law 19865
subst 19859 19855 19852 19864 19866
+ 19783 1
+ 247 19860
= 19868 19869
+ 1466 5
+ 19871 1
= 19872 19830
all 19873
spec 23 1455 1857
spec 19874 19760 19875
spec 19870 51 19876
subst 19851 19856 19853 19867 19877
subst 19851 19853 19843 19854 19878
refl 19847
law 19880
subst 19850 19846 19843 19879 19881
+ 19784 1
+ 247 19868
= 19883 19884
spec 19874 19768 19875
spec 19885 51 19886
subst 19842 19847 19844 19882 19887
subst 19842 19844 19825 19845 19888
refl 19838
law 19890
subst 19841 19837 19825 19889 19891
+ 19785 1
+ 247 19883
= 19893 19894
spec 19874 19769 19875
spec 19895 51 19896
subst 19824 19838 19826 19892 19897
subst 19824 19826 19816 19836 19898
refl 19820
law 19900
subst 19823 19819 19816 19899 19901
+ 19786 1
+ 5 19893
= 19903 19904
spec 22 19770 16554
spec 19905 51 19906
subst 19815 19820 19817 19902 19907
subst 19815 19817 19807 19818 19908
refl 19811
law 19910
subst 19814 19810 19807 19909 19911
+ 19787 1
+ 5 19903
= 19913 19914
spec 22 19771 16554
spec 19915 51 19916
subst 19806 19811 19808 19912 19917
subst 19806 19808 19798 19809 19918
refl 19802
law 19920
subst 19805 19801 19798 19919 19921
+ 19788 1
+ 5 19913
= 19923 19924
spec 22 19772 16554
spec 19925 51 19926
subst 19797 19802 19799 19922 19927
subst 19797 19799 19774 19800 19928
refl 19793
law 19930
subst 19796 19792 19774 19929 19931
+ 19789 1
+ 51 19923
= 19933 19934
spec 18506 19773 18507
spec 19935 51 19936
subst 19791 19793 19775 19932 19937
s 19774
= 1 19790
+ 19774 0
s 19941
+ 19789 0
s 19943
= 19944 198
add0 19774
law 19946
refl 19942
law 19948
subst 19945 19941 19774 19947 19949
addS 19774 0
law 19951
subst 19791 19942 19939 19950 19952
refl 19782
law 19954
subst 19940 19782 19939 19953 19955
= 19779 198
= 19778 1
+ 1 1455
+ 1 19959
+ 51 19960
* 227 19961
+ 5 247
+ 5 19963
+ 51 19964
* 8035 19965
= 19966 1
+ 1 19769
+ 19961 19968
+ 5 19784
+ 19965 19970
= 19971 1
+ 19960 19968
+ 51 19973
+ 19964 19970
+ 51 19975
= 19976 227
= 19975 1
+ 19959 19968
+ 1 19979
+ 19963 19970
+ 5 19981
= 19982 8
= 19981 1
+ 1455 19968
+ 1 19985
+ 247 19970
+ 5 19987
= 19988 8
+ 247 8
+ 5 256
= 19990 19991
spec 19833 1 19834
spec 19992 19769 19993
refl 19986
law 19995
subst 19989 19985 19771 19994 19996
+ 19963 1
= 19998 19991
spec 22 1455 16554
spec 19999 19968 20000
subst 19984 19986 19772 19997 20001
refl 19980
law 20003
subst 19983 19979 19772 20002 20004
+ 19964 1
+ 5 19998
= 20006 20007
spec 22 19959 16554
spec 20008 19968 20009
subst 19978 19980 19773 20005 20010
refl 19974
law 20012
subst 19977 19973 19773 20011 20013
+ 19965 1
+ 51 20006
= 20015 20016
spec 18506 19960 18507
spec 20017 19968 20018
subst 19972 19974 19774 20014 20019
* 51 19961
* 1 19961
+ 20021 20022
* 51 19965
* 5 19965
+ 20024 20025
= 20026 1
+ 19961 20022
+ 19965 20025
= 20029 20015
= 20025 1
* 1 19960
+ 52 20032
* 5 19964
+ 6685 20034
= 20035 1
+ 1 20032
+ 5 20034
= 20038 8
= 20034 1
* 1 19959
+ 1455 20041
* 5 19963
+ 247 20043
= 20044 256
* 5 8
+ 247 59
= 20046 20047
spec 73 1 16656
spec 20048 1455 20049
refl 20042
law 20051
subst 20045 20041 19768 20050 20052
spec 20048 19959 20049
subst 20040 20042 19769 20053 20054
refl 20037
law 20056
subst 20039 20032 19769 20055 20057
+ 1 20034
= 20035 20059
refl 20033
law 20061
subst 20060 52 1 6713 20062
subst 20036 20037 19968 20058 20063
spec 16670 19960 16671
subst 20031 20033 19968 20064 20065
refl 20028
law 20067
subst 20030 20022 19968 20066 20068
+ 1 20025
= 20026 20070
= 20024 1
* 51 19960
+ 228 20073
* 51 19964
+ 228 20075
= 20076 1
+ 51 20073
+ 51 20075
= 20079 227
= 20075 1
* 51 19959
+ 55 20082
* 51 19963
+ 17037 20084
= 20085 1
+ 1 20082
+ 5 20084
= 20088 8
= 20084 1
+ 55 7957
+ 17037 7960
= 20092 1
+ 1 7957
+ 5 7960
= 20095 8
refl 20094
law 20097
subst 20096 7957 1455 8027 20098
+ 1 7960
= 20092 20100
refl 20091
law 20102
subst 20101 55 1 17119 20103
subst 20093 20094 19959 20099 20104
spec 17969 1 17970
spec 17968 1455 20106
subst 20090 20091 19959 20105 20107
refl 20087
law 20109
subst 20089 20082 19959 20108 20110
+ 1 20084
= 20085 20112
refl 20083
law 20114
subst 20113 55 1 17119 20115
subst 20086 20087 19960 20111 20116
spec 17968 19959 20106
subst 20081 20083 19960 20117 20118
refl 20078
law 20120
subst 20080 20073 19960 20119 20121
+ 1 20075
= 20076 20123
refl 20074
law 20125
subst 20124 228 51 18603 20126
subst 20077 20078 19961 20122 20127
spec 18610 19960 18611
subst 20072 20074 19961 20128 20129
refl 20023
law 20131
subst 20071 20021 19961 20130 20132
subst 20027 20028 19969 20069 20133
spec 8039 1 8040
spec 8038 19961 20135
subst 19967 20023 19969 20134 20136
subst 19967 19969 19774 20020 20137
* 227 2033
* 8035 250
= 20140 8036
= 250 1
* 227 227
* 8035 8035
= 20144 1
+ 227 19959
spec 18505 19959 19022
* 1 227
+ 18608 20148
* 51 8035
* 5 8035
+ 20150 20151
= 20152 1
+ 227 20148
+ 8035 20151
= 20155 18504
= 20151 1
+ 52 1455
+ 6685 247
= 20159 7945
refl 20158
law 20161
subst 20160 52 1 6713 20162
spec 16670 1 16671
subst 20157 20158 19959 20163 20164
refl 20154
law 20166
subst 20156 20148 19959 20165 20167
+ 1 20151
= 20152 20169
= 20150 1
+ 228 17037
= 20172 1
+ 51 55
+ 51 17037
= 20175 227
refl 20174
law 20177
subst 20176 55 1 17119 20178
+ 1 17037
= 20172 20180
refl 18609
law 20182
subst 20181 228 51 18603 20183
subst 20173 20174 227 20179 20184
spec 18610 1 18611
subst 20171 18609 227 20185 20186
refl 20149
law 20188
subst 20170 18608 227 20187 20189
subst 20153 20154 20146 20168 20190
spec 8038 227 20135
subst 20145 20149 20146 20191 20192
subst 20145 20146 19961 20147 20193
* 227 198
* 8035 6
= 20196 8036
refl 20195
law 20198
subst 20197 198 227 19042 20199
* 1 6
= 250 20201
refl 2033
law 20203
subst 20202 198 227 19042 20204
subst 20142 20195 20143 20200 20205
subst 20142 20143 19961 20194 20206
refl 20139
law 20208
subst 20141 2033 19961 20207 20209
* 1 250
= 19778 20211
refl 19776
law 20213
subst 20212 198 227 19042 20214
subst 19958 20139 19962 20210 20215
subst 19958 19962 19774 20138 20216
refl 19777
law 20218
subst 19957 19776 19774 20217 20219
subst 19781 19939 19782 19956 20220
subst 19781 19782 19775 19938 20221
subst 19780 19777 19775 20222 20219
+ 51 227
+ 51 19959
* 20224 20225
+ 51 8035
+ 51 19963
* 20227 20228
= 20229 1
+ 1 19968
+ 51 20231
+ 20225 20232
+ 5 19970
+ 51 20234
+ 20228 20235
= 20236 1
+ 19959 20232
+ 51 20238
+ 19963 20235
+ 51 20240
= 20241 227
= 20240 1
+ 1455 20232
+ 1 20244
+ 247 20235
+ 5 20246
= 20247 8
= 20246 1
+ 1455 20231
+ 51 20250
+ 247 20234
+ 51 20252
= 20253 227
= 20252 1
spec 19992 19968 19993
subst 20255 19986 19772 19997 20256
refl 20251
law 20258
subst 20254 20250 19772 20257 20259
spec 19829 20231 19835
subst 20249 20251 19798 20260 20261
refl 20245
law 20263
subst 20248 20244 19798 20262 20264
spec 19999 20232 20000
subst 20243 20245 19799 20265 20266
subst 20243 19799 19774 19800 20267
refl 20239
law 20269
subst 20242 20238 19774 20268 20270
+ 20228 1
+ 51 19998
= 20272 20273
spec 18506 19959 18507
spec 20274 20232 20275
subst 20237 20239 19775 20271 20276
* 51 20225
* 227 20225
+ 20278 20279
* 51 20228
* 8035 20228
+ 20281 20282
= 20283 1
+ 20225 20279
+ 20228 20282
= 20286 20272
= 20282 1
+ 1 19768
+ 20225 20289
+ 5 19783
+ 20228 20291
= 20292 1
+ 19959 20289
+ 51 20294
+ 19963 20291
+ 51 20296
= 20297 227
= 20296 1
+ 1455 20289
+ 1 20300
+ 247 20291
+ 5 20302
= 20303 8
spec 19992 19768 19993
refl 20301
law 20306
subst 20304 20300 19968 20305 20307
spec 19999 20289 20000
subst 20299 20301 20231 20308 20309
refl 20295
law 20311
subst 20298 20294 20231 20310 20312
spec 20274 20289 20275
subst 20293 20295 20232 20313 20314
* 1 20225
+ 20278 20316
* 5 20228
+ 20281 20318
= 20319 1
+ 20225 20316
+ 20228 20318
= 20322 20272
= 20318 1
+ 52 20041
+ 6685 20043
= 20326 1
+ 1 20041
+ 5 20043
= 20329 8
refl 20328
law 20331
subst 20330 20041 19768 20050 20332
+ 1 20043
= 20326 20334
refl 20325
law 20336
subst 20335 52 1 6713 20337
subst 20327 20328 20289 20333 20338
spec 16670 19959 16671
subst 20324 20325 20289 20339 20340
refl 20321
law 20342
subst 20323 20316 20289 20341 20343
+ 1 20318
= 20319 20345
= 20281 1
+ 228 20082
+ 228 20084
= 20349 1
+ 51 20082
+ 51 20084
= 20352 227
refl 20351
law 20354
subst 20353 20082 19959 20108 20355
= 20349 20112
refl 20348
law 20358
subst 20357 228 51 18603 20359
subst 20350 20351 20225 20356 20360
spec 18610 19959 18611
subst 20347 20348 20225 20361 20362
refl 20317
law 20364
subst 20346 20278 20225 20363 20365
subst 20320 20321 20290 20344 20366
spec 8038 20225 20135
subst 20288 20317 20290 20367 20368
subst 20288 20290 20232 20315 20369
refl 20285
law 20371
subst 20287 20279 20232 20370 20372
+ 1 20282
= 20283 20374
refl 20280
law 20376
subst 20375 20278 20225 20363 20377
subst 20284 20285 20233 20373 20378
* 20227 1
+ 55 8036
= 20380 20381
spec 8039 227 8040
spec 20382 20225 20383
subst 20230 20280 20233 20379 20384
subst 20230 20233 19775 20277 20385
* 198 1
s 20387
* 20224 20388
* 20227 19765
= 20390 20380
= 19765 1
+ 19959 51
+ 19963 51
= 20394 1
+ 51 1455
+ 1 20396
spec 18001 1455 18003
+ 1455 51
+ 1 20399
+ 247 51
+ 5 20401
= 20402 8
= 256 7945
spec 15 1455 1857
spec 20404 51 20405
refl 20400
law 20407
subst 20403 20399 20396 20406 20408
spec 19999 51 20000
subst 20395 20400 20397 20409 20410
subst 20395 20397 20225 20398 20411
s 19959
= 1 20394
+ 19959 0
s 20415
+ 19963 0
s 20417
= 20418 198
add0 19959
law 20420
refl 20416
law 20422
subst 20419 20415 19959 20421 20423
addS 19959 0
law 20425
subst 20395 20416 20413 20424 20426
refl 20393
law 20428
subst 20414 20393 20413 20427 20429
= 19765 198
= 19764 1
* 227 1
* 8035 5
= 20434 1
+ 55 1455
+ 17037 247
= 20437 7945
refl 20436
law 20439
subst 20438 55 1 17119 20440
spec 8038 1 20135
subst 20435 20436 19959 20441 20442
= 19764 64
refl 20387
law 20445
subst 20444 198 227 19042 20446
subst 20432 20433 19959 20443 20447
refl 20388
law 20449
subst 20431 20387 19959 20448 20450
subst 20392 20413 20393 20430 20451
subst 20392 20393 20225 20412 20452
refl 20389
law 20454
subst 20391 20388 20225 20453 20455
* 1 19765
= 19766 20457
s 198
= 19763 1
+ 227 51
+ 8035 51
= 20462 1
+ 51 19026
+ 51 18998
= 20465 227
refl 20464
law 20467
subst 20466 19026 227 19028 20468
spec 18505 51 19022
subst 20463 20464 20224 20469 20470
s 227
= 1 20462
+ 227 0
s 20474
+ 8035 0
s 20476
= 20477 198
add0 227
law 20479
refl 20475
law 20481
subst 20478 20474 227 20480 20482
addS 227 0
law 20484
subst 20463 20475 20472 20483 20485
refl 20461
law 20487
subst 20473 20461 20472 20486 20488
= 19763 198
refl 20459
law 20491
subst 20490 198 227 19042 20492
subst 20460 20472 20461 20489 20493
subst 20460 20461 20224 20471 20494
* 20459 20388
refl 20496
law 20497
subst 20458 20459 20224 20495 20498
subst 19767 20389 20226 20456 20499
subst 19767 20226 19775 20386 20500
subst 19767 19775 19777 20223 20501
subst 19762 198 5 13756 20502
mp 19756 19757 20503
intro 20504
mp 19753 1857 20505
intro 20506
gen 20507
mp 201 13735 20508
intro 20509
dne 20510
intro 20511
gen 20512
mp 428 19747 20513
intro 20514
spec 203 1 1857
imp 312 6768
spec 194 0 1857
spec 20517 1 20518
mp 312 20519 1857
mp 6767 20520 4038
intro 20521
mp 197 20516 20522
intro 20523
gen 20524
mp 420 20515 20525
intro 20526
imp 398 89
all 20528
= 15276 17
imp 20530 89
all 20531
imp 20532 89
imp 20533 89
imp 690 20534
imp 20535 89
imp 20536 89
all 20537
imp 20538 89
* 198 5
spec 382 20540 1857
spec 20539 17 20541
imp 698 89
all 20543
imp 20544 89
spec 20543 1 1857
imp 15283 698
* 458 1
+ 20548 5
= 20549 589
imp 20550 89
all 20551
imp 20552 89
imp 20553 89
imp 2614 20554
imp 20555 89
imp 20556 2623
all 20557
= 391 596
imp 20559 89
all 20560
imp 20561 89
imp 20562 89
imp 389 20563
imp 20564 89
= 596 400
imp 20566 89
all 20567
imp 20568 89
imp 20569 89
imp 389 20570
imp 20571 89
imp 20565 20572
all 20573
all 20574
spec 411 117 1857
spec 20575 17 20576
spec 20558 5 20577
spec 20547 1 20578
mp 398 20579 1857
mp 407 20546 20580
intro 20581
mp 20545 1857 20582
intro 20583
gen 20584
mp 20529 20542 20585
intro 20586
dne 20587
gen 20588
gen 20589
gen 20590
mp 418 20527 20591
intro 20592
mp 397 1857 15410
intro 20594
dne 20595
mp 389 1857 20596
mp 395 1857 1857
intro 20598
intro 20599
mp 397 1857 20600
intro 20601
dne 20602
spec 541 1 1857
= 1 15423
subst 20605 391 132 1857 15433
subst 4709 391 400 15434 20606
mp 401 20604 20607
intro 20608
mp 543 1857 20609
intro 20610
gen 20611
mp 394 20603 20612
intro 20613
dne 20614
mp 404 20597 20615
intro 20616
intro 20617
gen 20618
gen 20619
gen 20620
gen 20621
mp 412 20593 20622
intro 20623
= 371 173
imp 20625 89
all 20626
imp 20627 89
imp 20628 89
imp 369 20629
imp 20630 89
imp 20631 89
all 20632
imp 20633 89
imp 381 20634
all 20635
= 13758 0
imp 20637 89
all 20638
imp 20639 89
imp 20640 89
imp 12932 20641
imp 20642 89
imp 20643 89
all 20644
imp 20645 89
ind 381
+ 58 0
= 20648 0
imp 20649 89
all 20650
imp 20651 89
imp 20652 89
imp 303 20653
imp 20654 89
spec 20644 0 1857
mp 303 1857 18967
* 198 0
+ 20658 0
= 20659 0
spec 20650 0 1857
* 6 0
+ 20662 0
= 20663 1
mul0 198
law 20665
add0 20658
law 20667
subst 20664 20658 0 20666 20668
mp 20660 20661 20669
intro 20670
mp 20652 20657 20671
intro 20672
mp 20655 20656 20673
intro 20674
mp 20646 20647 20675
+ 645 5
= 20677 276
imp 20678 89
all 20679
imp 20680 89
imp 20681 89
imp 1126 20682
imp 20683 89
imp 20684 89
all 20685
imp 20686 89
mp 375 1857 1857
intro 20688
intro 20689
mp 377 1857 20690
intro 20691
dne 20692
+ 15468 5
= 20694 635
imp 20695 89
all 20696
imp 20697 89
imp 20698 89
imp 1794 20699
imp 20700 89
imp 20701 89
all 20702
imp 20703 89
= 6 276
imp 20705 89
s 173
+ 20707 1
= 20708 635
imp 20709 89
all 20710
imp 20711 89
+ 645 173
= 20713 276
imp 20714 89
all 20715
imp 20716 89
imp 20717 89
imp 20712 20718
imp 20719 89
spec 20702 6 1857
imp 18997 89
= 282 5
imp 20723 89
all 20724
imp 20725 89
imp 20722 20726
imp 9437 20727
spec 215 6 1857
spec 20728 276 20729
mp 10790 20730 1857
mp 20706 20731 1857
mp 20712 1857 20732
+ 370 6
= 20734 173
spec 20715 1 1857
+ 642 173
= 20737 1
s 371
s 15455
= 20740 198
refl 20739
law 20742
subst 20741 371 17 1857 20743
addS 370 5
law 20745
subst 20738 20739 173 20744 20746
mp 20735 20736 20747
intro 20748
mp 20717 20733 20749
intro 20750
mp 20720 20721 20751
intro 20752
mp 20704 1857 20753
intro 20754
+ 645 0
= 20756 276
imp 20757 89
all 20758
imp 20759 89
imp 20760 89
imp 16150 20761
imp 20762 89
spec 20702 0 1857
spec 303 117 1857
mp 16150 1857 20765
* 276 198
+ 20767 0
= 20768 173
spec 20758 198 1857
+ 15872 0
= 20771 1
+ 370 276
= 15717 1
+ 64 1
+ 64 173
= 20775 20776
= 1 635
= 1 173
refl 6
law 20780
subst 20779 6 276 1857 20781
refl 276
law 20783
subst 20778 276 6 20782 20784
+ 58 6
refl 20786
law 20787
subst 20777 6 276 20785 20788
subst 20774 20734 173 20747 20789
mulS 276 1
law 20791
add0 20767
law 20793
subst 20772 20767 20773 20792 20794
subst 20772 20773 173 20790 20795
mp 20769 20770 20796
intro 20797
mp 20760 20766 20798
intro 20799
mp 20763 20764 20800
intro 20801
mp 20704 1857 20802
intro 20803
mp 20706 20755 20804
intro 20805
dne 20806
mp 20704 1857 20807
intro 20808
gen 20809
mp 374 20693 20810
intro 20811
dne 20812
intro 20813
mp 377 1857 15607
intro 20815
dne 20816
mp 369 20814 20817
mp 20687 1857 20818
intro 20819
gen 20820
mp 380 1857 20821
intro 20822
dne 20823
intro 20824
gen 20825
mp 20636 20676 20826
gen 20827
mp 383 20624 20828
intro 20829
= 8 276
imp 20831 89
all 20832
imp 20833 89
imp 20834 351
imp 312 20835
all 20836
imp 20837 355
imp 20838 89
imp 20839 89
imp 312 20840
imp 20841 89
imp 20842 89
all 20843
imp 20844 89
imp 363 20845
all 20846
imp 1307 351
imp 312 20848
all 20849
imp 20850 205
imp 20851 89
imp 20852 89
imp 312 20853
imp 20854 89
imp 20855 89
all 20856
imp 20857 89
ind 363
= 59 173
imp 20860 89
all 20861
imp 20862 89
imp 1307 20863
imp 312 20864
all 20865
imp 107 89
imp 20866 20867
imp 20868 89
imp 20869 89
imp 303 20870
imp 20871 89
spec 20856 198 1857
= 227 0
imp 20874 89
all 20875
imp 20876 89
spec 186 0 1857
imp 113 312
imp 308 20879
all 20880
spec 130 51 1857
spec 20881 1 20882
spec 20880 0 20883
mp 312 20884 1857
mp 1307 20885 1857
mp 20877 20878 20886
intro 20887
dne 20888
intro 20889
intro 20890
gen 20891
mp 20866 1857 20892
mp 107 20893 15258
intro 20894
mp 20869 20657 20895
intro 20896
mp 20872 20873 20897
intro 20898
mp 20858 20859 20899
= 8 635
imp 20901 89
all 20902
imp 20903 89
imp 20904 351
imp 312 20905
all 20906
imp 709 89
imp 20907 20908
imp 20909 89
imp 20910 89
imp 312 20911
imp 20912 89
imp 20913 89
all 20914
imp 20915 89
* 5 173
= 227 20917
imp 20918 89
all 20919
imp 20920 89
* 17 276
= 59 20922
imp 20923 89
all 20924
imp 20925 89
imp 20834 20926
imp 312 20927
all 20928
= 118 20917
imp 20930 89
all 20931
imp 20932 89
imp 20933 89
imp 20929 20934
imp 20935 89
imp 20936 89
imp 20921 20937
imp 20938 89
spec 20914 20201 1857
spec 319 1 1857
spec 318 6 20941
mp 312 20942 1857
mp 2173 20943 2176
mp 20921 1857 20944
imp 20779 89
= 70 117
imp 20947 89
all 20948
imp 20949 89
= 70 153
imp 20951 89
all 20952
imp 20953 89
imp 20950 20954
spec 332 1 1857
spec 331 5 20956
spec 20955 173 20957
imp 444 493
imp 312 20959
spec 20960 1 1857
mp 312 20961 1857
spec 334 17 11797
spec 214 173 18340
mp 20834 20964 1857
mp 20946 20965 1857
mp 369 20963 20966
mp 347 20962 20967
mp 351 20958 20968
mp 20926 1857 20969
intro 20970
= 64 20917
spec 20924 5 1857
= 6281 20922
subst 1048 1 173 1857 4037
* 1 276
= 370 20976
spec 66 173 1857
spec 20977 5 20978
subst 20974 173 1 20975 20979
mp 20972 20973 20980
intro 20981
mp 20926 1857 20982
intro 20983
mp 20946 20971 20984
intro 20985
dne 20986
intro 20987
intro 20988
gen 20989
mp 20929 1857 20990
= 8 20917
imp 20992 89
all 20993
imp 20994 89
spec 10492 1 10493
spec 4655 20201 20996
mp 126 20997 1857
spec 342 1 1857
spec 341 6 20999
mp 2173 21000 2176
mp 20995 20998 21001
mp 20933 20991 21002
intro 21003
mp 20936 20945 21004
intro 21005
mp 20939 20940 21006
intro 21007
intro 21008
mp 126 1857 1857
intro 21010
intro 21011
mp 356 1857 21012
intro 21013
dne 21014
mp 126 21009 21015
intro 21016
mp 354 1857 1857
intro 21018
intro 21019
mp 356 1857 21020
intro 21021
dne 21022
mp 354 21017 21023
intro 21024
mp 357 1857 1857
intro 21026
intro 21027
mp 359 1857 21028
intro 21029
dne 21030
mp 357 21025 21031
intro 21032
mp 359 1857 14727
intro 21034
dne 21035
mp 312 21033 21036
intro 21037
mp 360 21038 1857
mp 20916 1857 21039
intro 21040
gen 21041
mp 362 1857 21042
intro 21043
dne 21044
intro 21045
gen 21046
mp 20847 20900 21047
gen 21048
mp 365 20830 21049
intro 21050
= 118 6725
imp 21052 89
all 21053
imp 21054 89
imp 6734 126
imp 21055 21056
spec 4656 6685 4657
spec 21057 59 21058
= 5 6685
imp 1809 126
spec 115 5 1857
spec 21061 6685 21062
= 1 6695
refl 6685
law 21065
subst 21064 6685 5 16628 21066
mp 21060 21063 21067
mp 6699 21059 21068
= 6726 153
imp 21070 89
all 21071
imp 21072 89
imp 312 21073
imp 6754 21074
= 152 951
imp 21076 89
all 21077
imp 21078 89
imp 113 21079
imp 9488 21080
all 21081
spec 4503 5 4504
spec 21082 51 21083
spec 21075 1 21084
mp 6744 21085 14756
mp 312 21086 1857
mp 6748 21069 21087
intro 21088
gen 21089
gen 21090
mp 343 21051 21091
intro 21092
+ 19000 1
= 21094 18998
imp 21095 89
all 21096
imp 21097 89
= 8473 18
imp 21099 89
all 21100
imp 21101 89
imp 21102 3988
all 21103
spec 171 5 1857
spec 21104 1 21105
spec 169 51 21106
= 174 18998
imp 21108 89
all 21109
imp 21110 89
= 21094 173
imp 21112 89
all 21113
imp 21114 89
+ 17525 1
= 21116 276
imp 21117 89
all 21118
imp 21119 89
= 21116 5
imp 21121 89
all 21122
imp 21123 89
imp 9437 21124
imp 21120 21125
+ 16771 1
= 21127 17
imp 21128 89
all 21129
imp 21130 89
= 21127 5
imp 21132 89
all 21133
imp 21134 89
imp 113 21135
imp 21131 21136
all 21137
spec 130 18998 1857
spec 21138 6 21139
spec 21126 19026 21140
= 18998 6
imp 19002 21124
spec 115 18998 1857
spec 21143 6 21144
subst 20779 6 8035 19015 20781
subst 19002 8035 6 21146 18999
mp 21142 21145 21147
mp 21115 21141 21148
= 7 18998
imp 21150 89
all 21151
imp 21152 89
= 739 173
imp 21154 89
all 21155
imp 21156 89
imp 191 9437
imp 21157 21158
spec 13021 198 13022
spec 21159 19026 21160
mp 178 21161 1857
= 198 19026
imp 19025 191
spec 115 198 1857
spec 21164 19026 21165
subst 19029 19026 227 19028 19040
subst 19025 227 19026 21167 19042
mp 21163 21166 21168
mp 21153 21162 21169
mp 21111 21149 21170
mp 21098 21107 21171
intro 21172
gen 21173
gen 21174
mp 336 21093 21175
intro 21176
= 953 429
imp 21178 89
all 21179
imp 21180 89
* 117 64
= 21182 69
spec 21179 64 1857
* 132 6426
= 21185 1
* 321 5
* 951 17
= 21188 6281
refl 21187
law 21190
subst 21189 321 17 1857 21191
= 1 21188
spec 17875 1 17876
spec 6369 5 21194
subst 21193 21187 21182 21195 21191
subst 21186 21187 69 21192 21196
mp 21183 21184 21197
intro 21198
mp 21181 1857 21199
intro 21200
gen 21201
mp 324 1857 21202
intro 21203
dne 21204
intro 21205
gen 21206
gen 21207
gen 21208
mp 333 21177 21209
intro 21210
+ 228 1
= 21212 69
imp 21213 89
all 21214
imp 21215 89
= 21212 5
imp 21217 89
all 21218
imp 21219 89
imp 21220 312
imp 232 21221
spec 20881 228 20882
spec 21222 59 21223
= 51 228
= 51 1
imp 21226 312
spec 115 51 1857
spec 21227 228 21228
= 1 228
refl 228
law 21231
subst 21230 228 51 18603 21232
mp 21225 21229 21233
mp 232 21224 21234
= 21212 153
imp 21236 89
all 21237
imp 21238 89
imp 312 21239
imp 570 21240
= 16161 951
imp 21242 89
all 21243
imp 21244 89
imp 113 21245
imp 440 21246
all 21247
spec 16176 5 16177
spec 21248 51 21249
spec 21241 1 21250
mp 308 21251 1857
mp 312 21252 1857
mp 21216 21235 21253
intro 21254
intro 21255
gen 21256
gen 21257
mp 320 21211 21258
intro 21259
imp 102 303
spec 180 0 1857
spec 21261 1 21262
mp 102 21263 6676
gen 21264
mp 304 21260 21265
intro 21266
= 256 173
imp 21268 89
all 21269
imp 21270 89
= 20708 250
imp 21272 89
all 21273
imp 21274 89
imp 21275 89
imp 21271 21276
imp 21277 89
imp 21278 89
all 21279
imp 21280 89
imp 298 21281
all 21282
= 227 250
imp 21284 89
all 21285
imp 21286 89
imp 21287 89
imp 6634 21288
imp 21289 89
imp 21290 89
all 21291
imp 21292 89
ind 298
spec 21291 0 1857
mp 235 21295 1857
intro 21296
mp 21293 21294 21297
= 256 635
imp 21299 89
all 21300
imp 21301 89
s 635
+ 21303 1
= 21304 250
imp 21305 89
all 21306
imp 21307 89
imp 21308 89
imp 21302 21309
imp 21310 89
imp 21311 89
all 21312
imp 21313 89
imp 1847 21314
spec 294 5 1857
spec 21315 1 21316
mp 275 21317 1857
mp 292 1857 21318
intro 21319
gen 21320
mp 297 1857 21321
intro 21322
dne 21323
intro 21324
gen 21325
mp 21283 21298 21326
mp 299 21267 21327
intro 21328
+ 250 1
= 21330 173
imp 21331 89
all 21332
imp 21333 89
* 19763 19763
= 20708 21335
imp 21336 89
all 21337
imp 21338 89
imp 21339 89
imp 21334 21340
imp 21341 89
spec 290 198 1857
+ 1993 1
= 21344 5
imp 21345 89
all 21346
imp 21347 89
* 20707 20707
= 7 21349
imp 21350 89
all 21351
imp 21352 89
imp 21353 89
imp 21348 21354
imp 21355 89
= 8 1993
imp 21357 89
all 21358
imp 21359 89
imp 21360 20142
imp 21348 21361
spec 219 2033 1857
spec 21362 6 21363
imp 20726 89
imp 21365 20834
spec 245 6 1857
spec 21366 2033 21367
mp 21276 21368 1857
mp 21334 21364 21369
mp 272 1857 1857
intro 21371
intro 21372
mp 274 1857 21373
intro 21374
dne 21375
mp 272 21370 21376
spec 263 198 1857
subst 21356 2033 6 21377 21378
mp 21342 21343 21379
intro 21380
mp 292 1857 21381
intro 21382
spec 290 1 1857
= 3920 117
imp 21385 89
all 21386
imp 21387 89
imp 126 3924
imp 21388 21389
spec 6657 5 6658
spec 21390 6 21391
mp 268 1857 1857
intro 21393
intro 21394
mp 274 1857 21395
intro 21396
dne 21397
mp 268 21392 21398
mp 9429 21399 9442
mp 21271 1857 21400
mp 21275 21401 1857
intro 21402
mp 21278 21384 21403
intro 21404
mp 292 1857 21405
intro 21406
mp 21276 21383 21407
intro 21408
dne 21409
intro 21410
gen 21411
gen 21412
mp 295 21329 21413
intro 21414
spec 97 1455 1857
mp 260 1857 21416
spec 254 1 1857
mp 254 21417 21418
intro 21419
gen 21420
mp 264 21415 21421
intro 21422
+ 1 1
+ 4531 21424
= 21425 2033
spec 252 21424 1857
+ 5 5
+ 248 21428
= 21429 1
= 1 250
subst 21431 2033 19961 20207 20204
+ 20396 21424
+ 51 247
+ 21434 21428
= 21435 1
+ 1455 21424
+ 51 21437
+ 247 21428
+ 51 21439
= 21440 227
= 21439 1
+ 1455 1
+ 1 21443
+ 247 5
+ 5 21445
= 21446 8
spec 20404 1 20405
refl 21444
law 21449
subst 21447 21443 19959 21448 21450
spec 19992 1 19993
subst 21442 21444 19960 21451 21452
refl 21438
law 21454
subst 21441 21437 19960 21453 21455
+ 21434 1
= 21457 19828
spec 18506 1455 18507
spec 21458 21424 21459
subst 21436 21438 19961 21456 21460
+ 1 21428
= 21429 21462
= 248 1
= 1 20401
= 20401 1
s 3953
+ 247 0
s 21468
= 21469 198
refl 21467
law 21471
subst 21470 3953 1455 3955 21472
addS 1455 0
law 21474
subst 21466 21467 4531 21473 21475
refl 20399
law 21477
subst 21465 20399 4531 21476 21478
subst 21464 20399 20396 20406 21479
refl 21425
law 21481
subst 21463 4531 20396 21480 21482
subst 21430 21433 19961 21461 21483
subst 21430 19961 2033 21432 21484
mp 21426 21427 21485
intro 21486
gen 21487
mp 255 21423 21488
intro 21489
mp 191 1857 15954
intro 21491
dne 21492
intro 21493
gen 21494
gen 21495
mp 246 21490 21496
intro 21497
imp 1048 89
spec 214 5 18340
mp 209 21500 10370
spec 21061 1 21062
subst 1048 1 5 1857 4037
mp 109 21502 21503
mp 113 1857 21504
intro 21505
mp 21499 21501 21506
intro 21507
gen 21508
gen 21509
mp 242 21498 21510
intro 21511
+ 221 0
= 21513 0
spec 224 0 1857
= 21513 1
+ 0 0
add0 0
law 21518
= 21513 7219
refl 21513
law 21521
subst 21520 221 0 3958 21522
subst 21516 21517 0 21519 21523
mp 21514 21515 21524
intro 21525
mp 226 1857 21526
+ 51 0
= 21528 228
spec 230 0 1857
= 21528 1
add0 51
law 21532
subst 21531 51 228 21233 21533
mp 21529 21530 21534
intro 21535
mp 232 21527 21536
intro 21537
mp 235 21512 21538
intro 21539
spec 13021 1 13022
spec 10704 5 21541
spec 12603 1 12604
mp 113 21543 1857
mp 192 21544 1857
mp 191 21542 21545
mp 209 21546 1857
mp 13007 13008 21547
intro 21548
dne 21549
intro 21550
intro 21551
gen 21552
gen 21553
mp 220 21540 21554
intro 21555
mp 197 20516 1857
spec 1281 1 1857
+ 635 5
= 21559 1
subst 4663 140 17 1857 4669
subst 1097 17 140 21561 2959
= 21559 133
+ 51 4603
+ 117 198
+ 132 6
= 1 21566
= 21566 1
+ 117 227
+ 132 8035
= 21570 1
+ 51 118
+ 51 8472
= 21573 227
spec 4665 1 4666
refl 21572
law 21576
subst 21574 118 4603 21575 21577
+ 132 227
+ 51 133
= 21579 21580
spec 16987 51 16988
spec 21581 1 21582
subst 21571 21572 21564 21578 21583
= 21566 133
refl 21565
law 21586
subst 21585 198 227 19042 21587
subst 21568 21569 21564 21584 21588
subst 21567 21565 21564 21589 21587
+ 17334 1
+ 16747 5
= 21592 1
+ 16747 1
= 21594 21580
spec 18506 117 18507
spec 21595 1 21596
subst 21593 21572 21564 21578 21597
= 21559 13
refl 739
law 21600
subst 21599 276 17334 17540 21601
subst 21560 21591 21564 21598 21602
subst 21560 21564 21565 21590 21603
subst 21563 198 5 13756 21604
subst 21560 140 17 21562 21605
mp 9606 21558 21606
intro 21607
mp 1283 1857 21608
intro 21609
gen 21610
mp 201 21557 21611
intro 21612
dne 21613
mp 9609 1857 21614
intro 21615
subst 3097 25 5 1857 4046
mp 37 1857 21617
intro 21618
dne 21619
mp 9609 1857 21620
intro 21621
mp 197 21616 21622
intro 21623
dne 21624
mp 9609 1857 21625
intro 21626
gen 21627
mp 112 1857 21628
intro 21629
dne 21630
intro 21631
intro 21632
gen 21633
gen 21634
mp 216 21556 21635
intro 21636
= 8 173
imp 21638 89
all 21639
imp 21640 89
imp 243 21641
all 21642
imp 211 21643
all 21644
imp 102 89
imp 21646 1307
all 21647
ind 211
mp 102 1857 6676
intro 21650
dne 21651
intro 21652
gen 21653
mp 21648 21649 21654
= 25 276
imp 21656 89
all 21657
imp 21658 89
spec 180 1 1857
spec 179 17 21660
imp 20908 444
spec 21662 1 1857
imp 709 4843
spec 180 17 1857
spec 21664 1 21665
mp 126 21666 1857
subst 8695 198 5 13756 21667
mp 9609 1857 21668
intro 21669
mp 355 21663 21670
mp 347 21661 21671
subst 20904 198 5 13756 21672
mp 21659 1857 21673
intro 21674
gen 21675
mp 201 21557 21676
intro 21677
dne 21678
mp 21641 1857 21679
intro 21680
spec 102 6 1857
subst 20834 0 1 4038 21682
mp 21641 1857 21683
intro 21684
mp 197 21681 21685
intro 21686
dne 21687
intro 21688
gen 21689
intro 21690
gen 21691
mp 21645 21655 21692
mp 212 21637 21693
intro 21694
= 198 0
imp 21696 89
= 6 198
imp 21698 89
all 21699
imp 21700 89
imp 21697 21701
imp 203 21702
all 21703
= 0 0
imp 21705 89
= 0 198
imp 21707 89
all 21708
imp 21709 89
imp 21706 21710
ind 203
mp 21705 1857 6775
intro 21713
dne 21714
intro 21715
mp 21711 21712 21716
= 198 198
spec 21699 1 1857
refl 198
law 21720
mp 21718 21719 21721
intro 21722
intro 21723
intro 21724
gen 21725
mp 21704 21717 21726
mp 204 21695 21727
intro 21728
mp 191 21542 1857
spec 114 5 6710
subst 1045 5 1 1857 4021
mp 1048 21731 21732
mp 209 21730 21733
mp 13007 13008 21734
intro 21735
intro 21736
gen 21737
gen 21738
mp 195 21729 21739
intro 21740
nz 1
law 21742
+ 5 198
= 21744 9702
+ 1 6
= 21746 7219
= 6 0
imp 21747 21748
+ 1 173
= 21750 13
= 173 5
imp 21751 21752
all 21753
spec 46 198 1857
spec 21754 0 21755
spec 21749 5 21756
+ 17 6
= 21758 1
subst 18981 5 9702 9708 1857
+ 17 8035
= 21761 1
+ 17 227
= 21763 18991
spec 7048 51 7049
spec 21764 1 21765
subst 21762 18000 18978 18989 21766
= 21758 25
refl 21744
law 21769
subst 21768 198 227 19042 21770
subst 21759 17999 18978 21767 21771
subst 21759 18978 7 19020 21772
subst 21759 7 9702 21760 21773
mp 21745 21757 21774
mp 21696 21743 21775
mp 89 1857 21776
intro 21777
gen 21778
mp 184 1857 21779
intro 21780
dne 21781
intro 21782
gen 21783
mp 187 21741 21784
intro 21785
spec 21155 1 1857
= 10571 198
subst 1045 5 25 9592 4021
= 10571 1
+ 51 42
s 25
= 1 10572
= 10572 1
+ 42 51
+ 4660 51
= 21796 1
+ 1 18982
spec 18001 17 18003
+ 1 19000
+ 5 17525
= 21801 8
refl 21800
law 21803
subst 21802 19000 18982 19401 21804
+ 4660 1
= 21806 7046
spec 22 17 16554
spec 21807 51 21808
subst 21797 21800 21798 21805 21809
subst 21797 21798 21791 21799 21810
s 42
= 1 21796
+ 42 0
s 21814
+ 4660 0
s 21816
= 21817 198
add0 42
law 21819
refl 21815
law 21821
subst 21818 21814 42 21820 21822
addS 42 0
law 21824
subst 21797 21815 21812 21823 21825
refl 21795
law 21827
subst 21813 21795 21812 21826 21828
= 10572 198
refl 21792
law 21831
subst 21830 25 42 4606 21832
subst 21794 21812 21795 21829 21833
subst 21794 21795 21791 21811 21834
subst 21793 21792 21791 21835 21832
+ 17334 5
= 21837 1
+ 51 140
= 21839 227
refl 18991
law 21841
subst 21840 25 42 4606 21842
= 21591 21572
spec 18506 17 18507
spec 21844 1 21845
subst 21838 18991 21791 21843 21846
= 10571 13
refl 174
law 21849
subst 21848 173 18982 19414 21850
subst 21790 18990 21791 21847 21851
subst 21790 21791 21792 21836 21852
subst 21788 25 5 21789 21853
mp 175 21787 21854
intro 21855
mp 21157 1857 21856
intro 21857
gen 21858
mp 112 1857 21859
intro 21860
dne 21861
intro 21862
gen 21863
gen 21864
mp 181 21786 21865
intro 21866
spec 135 1 1857
+ 118 5
= 21869 18
= 8473 118
= 8472 117
imp 21871 21872
= 9499 8
= 8343 5
imp 21874 21875
all 21876
spec 40 118 1857
spec 21877 17 21878
spec 21873 5 21879
+ 8472 17
= 21881 1
+ 1 4660
+ 138 5
= 1 21884
= 21884 1
+ 1340 5
= 21887 1
+ 5 4603
spec 32 117 16854
+ 17 8472
= 21891 25
refl 7046
law 21893
subst 21892 118 4603 21575 21894
+ 1340 1
+ 17 133
= 21896 21897
spec 5568 117 5569
spec 21898 1 21899
subst 21888 7046 21889 21895 21900
subst 21888 21889 21883 21890 21901
= 21884 13
refl 164
law 21904
subst 21903 140 4660 4667 21905
subst 21886 21806 21883 21902 21906
subst 21885 164 21883 21907 21905
+ 4603 5
+ 5 132
+ 21910 17
= 21911 1
+ 1 140
+ 5 138
= 21914 8
refl 21913
law 21916
subst 21915 140 4660 4667 21917
+ 21910 1
= 21919 8456
spec 22 117 16554
spec 21920 5 21921
subst 21912 21913 21883 21918 21922
= 21881 42
refl 21869
law 21925
subst 21924 118 4603 21575 21926
subst 21882 21909 21883 21923 21927
subst 21882 21883 164 21908 21928
subst 21882 164 18 1857 21929
mp 21870 21880 21930
mp 119 21868 21931
intro 21932
mp 137 1857 21933
intro 21934
gen 21935
mp 167 1857 21936
intro 21937
dne 21938
intro 21939
gen 21940
gen 21941
gen 21942
mp 172 21867 21943
intro 21944
+ 1706 1
= 21946 151
imp 21947 89
all 21948
imp 21949 89
+ 5337 1
= 21951 1706
imp 21952 89
all 21953
imp 21954 89
+ 6283 953
+ 1706 21956
= 21957 151
spec 21953 21956 1857
+ 1690 64
+ 5337 21960
= 21961 6306
subst 4984 552 132 1857 4990
subst 980 132 552 21963 15426
* 4808 5
+ 1690 21965
+ 5337 21966
* 4808 1
= 21967 21968
= 1 8472
refl 118
law 21971
subst 21970 118 17 1857 21972
subst 1097 17 118 21973 2959
= 21967 1
+ 6283 6225
+ 6295 21976
+ 64 21977
* 552 118
* 4808 8472
= 1 21980
= 21980 1
* 4981 4603
* 5550 21910
= 21984 1
+ 64 6283
+ 6295 6225
+ 21986 21987
+ 6426 1690
+ 6297 6236
+ 21989 21990
= 21991 1
+ 6283 21987
+ 64 21993
+ 1690 21990
+ 6426 21995
= 21996 13708
+ 1690 6380
+ 6297 18491
= 21998 21999
spec 19457 6295 19458
spec 22000 6225 22001
refl 21994
law 22003
subst 21997 21993 21977 22002 22004
+ 21989 1
+ 6426 18491
= 22006 22007
spec 17325 6283 17326
spec 22008 21987 22009
subst 21992 21994 21978 22005 22010
* 5 4603
* 445 4603
+ 22012 22013
* 17 21910
* 589 21910
+ 22015 22016
= 22017 1
+ 21986 22013
+ 21989 22016
= 22020 22006
= 22016 1
+ 1344 1706
+ 1509 5337
= 22024 1
+ 6295 1706
+ 6297 5337
= 22027 6380
spec 6289 117 6290
refl 22026
law 22030
subst 22028 1706 6225 22029 22031
+ 1 5337
= 22024 22033
refl 22023
law 22035
subst 22034 1344 6295 6308 22036
subst 22025 22026 21987 22032 22037
* 589 8
+ 1509 1511
= 22039 22040
spec 10417 1 10418
spec 22041 117 22042
subst 22022 22023 21987 22038 22043
refl 22019
law 22045
subst 22021 22013 21987 22044 22046
+ 1 22016
= 22017 22048
= 22015 1
+ 59 6283
+ 69 1690
= 22052 19283
refl 22051
law 22054
subst 22053 59 64 7440 22055
spec 16619 1 16620
spec 72 117 22057
subst 22050 22051 21986 22056 22058
refl 22014
law 22060
subst 22049 22012 21986 22059 22061
subst 22018 22019 21988 22047 22062
* 5550 1
+ 70 1511
= 22064 22065
* 140 1
+ 321 59
= 22067 22068
all 22069
spec 80 5 1857
spec 22070 445 22071
spec 22066 4603 22072
subst 21985 22014 21988 22063 22073
subst 21985 21988 21978 22011 22074
* 4981 118
* 5550 8472
= 22077 22064
refl 22076
law 22079
subst 22078 118 4603 21575 22080
* 1 8472
= 21980 22082
refl 21979
law 22084
subst 22083 552 4981 4988 22085
subst 21982 22076 21983 22081 22086
subst 21982 21983 21978 22075 22087
subst 21981 21979 21978 22088 22085
+ 6295 6283
+ 64 22090
+ 6225 22091
+ 6297 1690
+ 6426 22093
+ 6236 22094
= 22095 1
+ 6225 22090
+ 64 22097
+ 6236 22093
+ 6426 22099
= 22100 13708
= 22099 1
+ 6225 6283
+ 6295 22103
+ 6236 1690
+ 6297 22105
= 22106 6380
+ 6236 1
+ 1 6236
= 22108 22109
spec 15 6225 1857
spec 22110 6283 22111
refl 22104
law 22113
subst 22107 22103 21976 22112 22114
+ 6236 6380
+ 6297 22108
= 22116 22117
+ 7037 8
+ 5 7132
= 22119 22120
all 22121
spec 34 6225 1857
spec 22122 6295 22123
spec 22118 6283 22124
subst 22102 22104 21977 22115 22125
refl 22098
law 22127
subst 22101 22097 21977 22126 22128
+ 6236 13708
+ 6426 22108
= 22130 22131
spec 22122 64 22123
spec 22132 22090 22133
subst 22096 22098 21978 22129 22134
* 552 1
+ 6283 22136
+ 6225 22137
+ 6236 21966
= 22139 22108
= 21966 1
+ 64 6295
+ 6283 22142
+ 6426 6297
+ 1690 22144
= 22145 1
+ 6283 6295
+ 64 22147
+ 1690 6297
+ 6426 22149
= 22150 13708
spec 19284 6295 19285
refl 22148
law 22153
subst 22151 22147 22090 22152 22154
+ 1690 13708
= 22156 22007
spec 19457 64 19458
spec 22157 6295 22158
subst 22146 22148 22091 22155 22159
= 21966 18491
= 21965 1
* 4981 1
* 5550 5
= 22164 1
+ 59 1344
+ 69 1509
= 22167 1
+ 64 1344
+ 6426 1509
= 22170 13708
refl 22169
law 22172
subst 22171 1344 6295 6308 22173
= 22167 8486
refl 22166
law 22176
subst 22175 59 64 7440 22177
subst 22168 22169 22142 22174 22178
spec 22066 1 22072
subst 22165 22166 22142 22179 22180
= 21965 64
refl 22136
law 22183
subst 22182 552 4981 4988 22184
subst 22162 22163 22142 22181 22185
refl 22137
law 22187
subst 22161 22136 22142 22186 22188
subst 22141 22143 22091 22160 22189
refl 22138
law 22191
subst 22140 22137 22091 22190 22192
+ 1 21966
= 21967 22194
+ 1706 22137
refl 22196
law 22197
subst 22195 1706 6225 22029 22198
subst 21975 22138 22092 22193 22199
subst 21975 22092 21978 22135 22200
subst 21975 21978 21979 22089 22201
subst 21969 118 17 21974 22202
subst 21962 552 132 21964 22203
mp 21958 21959 22204
intro 22205
mp 21955 1857 22206
intro 22207
gen 22208
mp 121 1857 22209
intro 22210
dne 22211
mp 21950 1857 22212
intro 22213
gen 22214
mp 136 1857 22215
intro 22216
dne 22217
intro 22218
intro 22219
gen 22220
gen 22221
gen 22222
gen 22223
mp 163 21945 22224
intro 22225
= 4647 138
imp 22227 89
all 22228
imp 22229 89
+ 8292 1
= 22231 1529
imp 22232 89
all 22233
imp 22234 89
+ 1529 8
= 22236 138
spec 22233 8 1857
+ 8292 18
= 22239 4603
= 22239 4813
= 22239 1
+ 5 8553
+ 1 22243
+ 552 118
+ 4808 8472
= 1 22246
= 22246 1
+ 4981 4603
+ 5550 21910
= 22250 1
+ 1 8553
+ 5 22252
spec 32 8553 16854
+ 445 4603
+ 5 22255
+ 589 21910
+ 17 22257
= 22258 25
= 22257 1
+ 1 1529
+ 5 8292
= 22262 8
spec 4986 117 4987
refl 22261
law 22265
subst 22263 1529 8553 22264 22266
spec 5687 1 5688
spec 9072 117 22268
subst 22260 22261 22252 22267 22269
refl 22256
law 22271
subst 22259 22255 22252 22270 22272
spec 5565 4603 5570
subst 22251 22256 22253 22273 22274
subst 22251 22253 22244 22254 22275
+ 4981 118
+ 5550 8472
= 22278 5563
refl 22277
law 22280
subst 22279 118 4603 21575 22281
+ 1 8472
= 22246 22283
refl 22245
law 22285
subst 22284 552 4981 4988 22286
subst 22248 22277 22249 22282 22287
subst 22248 22249 22244 22276 22288
subst 22247 22245 22244 22289 22286
+ 8553 13
+ 9847 10095
= 22292 1
+ 1 4981
+ 117 22294
+ 5 5550
+ 132 22296
= 22297 1
+ 117 4981
+ 1 22299
+ 132 5550
+ 5 22301
= 22302 8
+ 132 25
= 22304 21897
spec 16987 5 16988
spec 22305 445 22306
refl 22300
law 22308
subst 22303 22299 22243 22307 22309
spec 8457 4981 16995
subst 22298 22300 22244 22310 22311
+ 445 13
+ 117 22313
+ 589 10095
+ 132 22315
= 22316 133
= 22315 1
+ 1 552
+ 5 4808
= 22320 8
refl 22319
law 22322
subst 22321 552 4981 4988 22323
spec 9072 5 22268
subst 22318 22319 22294 22324 22325
refl 22314
law 22327
subst 22317 22313 22294 22326 22328
+ 9847 1
+ 132 4626
= 22330 22331
= 4799 16984
all 22333
spec 23 117 1857
spec 22334 445 22335
spec 22332 13 22336
subst 22293 22314 22295 22329 22337
subst 22293 22295 22244 22312 22338
+ 8553 8
+ 9847 18
= 22341 22330
refl 22340
law 22343
subst 22342 8 13 10125 22344
+ 1 18
= 22239 22346
refl 22236
law 22348
subst 22347 1529 8553 22264 22349
subst 22242 22340 22291 22345 22350
subst 22242 22291 22244 22339 22351
subst 22242 22244 22245 22290 22352
subst 22241 118 17 21974 22353
subst 22240 552 132 21964 22354
mp 22237 22238 22355
intro 22356
mp 22235 1857 22357
intro 22358
gen 22359
mp 121 1857 22360
intro 22361
dne 22362
mp 22230 1857 22363
intro 22364
gen 22365
mp 136 1857 22366
intro 22367
dne 22368
intro 22369
intro 22370
gen 22371
gen 22372
gen 22373
gen 22374
mp 150 22226 22375
intro 22376
= 8455 17
spec 4491 8 1857
+ 445 18
= 22380 1
= 22380 13
= 1 8343
subst 22383 8472 117 1857 14403
subst 1176 117 8472 22384 2954
+ 1 21910
+ 8343 5
= 1 22387
= 22387 1
+ 8392 5
= 22390 1
+ 5 4664
spec 32 132 16854
+ 17 552
= 22394 25
refl 8456
law 22396
subst 22395 133 4664 4828 22397
+ 17 3990
= 8698 22399
spec 5568 132 5569
spec 22400 1 22401
subst 22391 8456 22392 22398 22402
subst 22391 22392 22386 22393 22403
= 22387 13
spec 4826 5 4827
refl 8473
law 22407
subst 22405 8472 21910 22406 22408
subst 22389 21919 22386 22404 22409
subst 22388 8473 22386 22410 22408
+ 132 13
+ 445 10095
= 22413 1
+ 5 8343
= 22415 8
refl 22283
law 22417
subst 22416 8472 21910 22406 22418
spec 9073 1 9074
spec 16986 5 22420
subst 22414 22283 22386 22419 22421
= 22380 3990
refl 8455
law 22424
subst 22423 8 13 10125 22425
subst 22381 22412 22386 22422 22426
subst 22381 22386 8473 22411 22427
subst 22382 8472 117 22385 22428
subst 22381 118 17 21974 22429
mp 22378 22379 22430
intro 22431
mp 4493 1857 22432
intro 22433
gen 22434
mp 121 1857 22435
intro 22436
dne 22437
mp 3988 1857 22438
intro 22439
gen 22440
mp 121 1857 22441
intro 22442
dne 22443
intro 22444
intro 22445
gen 22446
gen 22447
gen 22448
mp 131 22377 22449
intro 22450
= 9702 1
spec 111 0 1857
= 4040 1
subst 22454 5 1 1857 9705
mp 22452 22453 22455
intro 22456
intro 22457
gen 22458
gen 22459
mp 116 22451 22460
intro 22461
= 19026 198
spec 105 51 1857
= 1 6
subst 22465 198 227 19042 21721
subst 19030 227 198 22466 19028
mp 22463 22464 22467
intro 22468
gen 22469
mp 108 22462 22470
intro 22471
spec 100 1 1857
mp 3 22473 8957
intro 22474
gen 22475
mp 103 22472 22476
intro 22477
= 7219 1
spec 95 0 1857
mp 22479 22480 8965
intro 22481
gen 22482
mp 98 22478 22483
intro 22484
= 8948 0
spec 90 0 1857
mp 22486 22487 8968
intro 22488
gen 22489
mp 93 22485 22490
intro 22491
* 69 198
* 5 198
* 17 22494
= 22493 22495
imp 84 22496
all 22497
* 59 0
* 5 8948
= 22499 22500
ind 84
* 69 0
= 22503 1
= 8254 70
= 1 8261
refl 8948
law 22507
subst 22506 8948 0 8968 22508
refl 8261
law 22510
subst 22505 0 8948 22509 22511
= 1 8254
mul0 5
law 22514
subst 22513 8261 0 22515 22511
subst 6767 8261 22500 22512 22516
mul0 59
law 22518
subst 22504 0 22500 22517 22519
mp 22501 22502 22520
* 429 6
= 22522 1
+ 82 69
* 429 5
+ 22525 429
= 22526 1
+ 83 69
+ 19703 429
= 22529 1
+ 59 5
* 17 22531
+ 69 17
* 117 22533
= 22534 321
* 17 6
= 1 22536
mulS 5 1
law 22538
refl 22494
law 22540
subst 22537 22494 22531 22539 22541
refl 22532
law 22543
subst 22535 22531 22494 22542 22544
= 1 22534
* 117 935
+ 19703 321
= 22547 22548
spec 6387 59 6388
spec 22549 5 22550
subst 22546 22532 22528 22551 22544
subst 22530 22532 22495 22545 22552
= 22526 18809
refl 22524
law 22555
subst 22554 82 83 1857 22556
subst 22527 22528 22495 22553 22557
mulS 69 1
law 22559
subst 22523 22524 22495 22558 22560
intro 22561
gen 22562
mp 22498 22521 22563
gen 22564
gen 22565
mp 87 22492 22566
intro 22567
* 1396 5
= 22569 1
* 1 18
* 5 1396
= 22572 1
+ 6281 64
+ 6283 6426
= 22575 1
+ 70 64
+ 153 6426
= 22578 10471
spec 66 1 1857
spec 65 5 22580
refl 22577
law 22582
subst 22579 64 59 22581 22583
= 22575 13686
spec 65 17 22580
refl 22574
law 22587
subst 22585 6281 70 22586 22588
subst 22576 22577 77 22584 22589
* 5 118
+ 6283 59
= 22591 22592
spec 73 17 16656
spec 22593 5 22594
subst 22573 22574 77 22590 22595
* 1396 1
* 1 1396
= 22597 22598
spec 66 18 1857
spec 22599 1 22600
subst 22570 22571 77 22596 22601
gen 22602
gen 22603
gen 22604
mp 81 22568 22605
intro 22606
* 17 21744
* 17 198
+ 69 22609
= 22608 22610
imp 72 22611
all 22612
* 5 7219
+ 59 8261
= 22614 22615
ind 72
* 17 9702
= 22618 1
= 69 1
+ 59 0
+ 69 0
= 22622 935
refl 22621
law 22624
subst 22623 0 8261 22516 22625
= 1 22622
add0 59
law 22628
subst 22627 22621 59 22629 22625
subst 22620 22621 22615 22626 22630
= 22618 70
refl 22614
law 22633
subst 22632 7219 1 8965 22634
subst 22619 59 22615 22631 22635
mp 22616 22617 22636
* 117 21758
= 22638 1
* 17 9
s 18
* 117 22641
= 22642 1
+ 68 17
* 117 18
+ 22645 117
= 22646 1
+ 71 17
+ 429 153
+ 22649 117
= 22650 1
+ 70 17
+ 69 22652
+ 153 117
+ 429 22654
= 22655 4559
* 117 6
= 1 22657
mulS 17 1
law 22659
refl 22609
law 22661
subst 22658 22609 22652 22660 22662
refl 22653
law 22664
subst 22656 22652 22609 22663 22665
+ 22649 1
+ 429 10471
= 22667 22668
+ 949 5
+ 22670 1
+ 949 8
= 22671 22672
all 22673
spec 23 69 1857
spec 22674 70 22675
spec 22669 17 22676
subst 22651 22653 22610 22666 22677
= 22646 4603
refl 22644
law 22680
subst 22679 68 71 1857 22681
subst 22647 22648 22610 22678 22682
mulS 17 8
law 22684
subst 22643 22644 22610 22683 22685
= 22638 321
addS 5 1
law 22688
refl 22608
law 22690
subst 22687 21744 9 22689 22691
subst 22639 22640 22610 22686 22692
intro 22693
gen 22694
mp 22613 22637 22695
gen 22696
gen 22697
mp 75 22607 22698
intro 22699
= 22494 20540
imp 65 22701
all 22702
= 8948 48
ind 65
= 8261 1
= 1 7404
spec 49 1 1857
refl 48
law 22709
subst 22707 48 0 22708 22710
subst 22706 0 48 22711 8968
mp 22704 22705 22712
= 22536 1
= 22533 1
+ 64 5
* 6 17
= 1 22717
spec 62 1 1857
spec 61 5 22719
refl 20540
law 22721
subst 22718 20540 22716 22720 22722
= 22533 42
refl 22531
law 22725
subst 22724 59 64 1857 22726
subst 22715 22716 20540 22723 22727
subst 22714 22531 20540 22728 22539
intro 22729
gen 22730
mp 22703 22713 22731
gen 22732
mp 67 22700 22733
intro 22734
* 6 198
+ 22494 198
= 22736 22737
imp 61 22738
all 22739
+ 8948 0
= 20658 22741
ind 61
= 20662 1
+ 8261 0
= 1 22745
add0 8948
law 22747
refl 22741
law 22749
subst 22746 22741 8948 22748 22750
subst 6767 8948 22741 22751 22509
subst 22744 0 22741 22752 20666
mp 22742 22743 22753
* 173 6
= 22755 1
+ 19248 173
= 22757 1
+ 60 6
+ 69 5
+ 22760 173
= 22761 1
+ 60 5
s 22763
+ 22760 17
s 22765
= 22766 1
+ 22531 1
s 22768
+ 22533 5
s 22770
= 22771 1
+ 22531 198
+ 22533 6
= 22774 21746
refl 22773
law 22776
subst 22775 22531 22494 22542 22777
= 1 22774
addS 22531 1
law 22780
subst 22779 22773 22769 22781 22777
subst 22772 22773 22737 22778 22782
= 22766 198
+ 22760 1
+ 935 5
= 22785 22786
+ 522 1
+ 4559 5
= 22788 22789
all 22790
spec 29 59 1857
spec 22791 1 22792
spec 22787 5 22793
refl 22764
law 22795
subst 22784 22763 22768 22794 22796
subst 22767 22769 22737 22783 22797
addS 60 5
law 22799
subst 22762 22764 22737 22798 22800
= 22757 21750
subst 22802 58 60 1857 20788
subst 22758 22759 22737 22801 22803
mulS 6 1
law 22805
subst 22756 20786 22737 22804 22806
intro 22807
gen 22808
mp 22740 22754 22809
gen 22810
mp 63 22735 22811
intro 22812
* 51 198
= 22814 198
imp 56 22815
all 22816
* 51 0
= 22818 0
ind 56
mul0 51
law 22821
mp 22819 22820 22822
* 51 6
= 22824 1
+ 55 51
+ 17037 51
= 22827 1
+ 55 0
s 22829
+ 17037 0
s 22831
= 22832 1
s 55
s 17037
= 22835 198
refl 22834
law 22837
subst 22836 55 1 1857 22838
= 22832 198
add0 55
law 22841
refl 22830
law 22843
subst 22840 22829 55 22842 22844
subst 22833 22834 198 22839 22845
addS 55 0
law 22847
subst 22828 22830 198 22846 22848
mulS 51 1
law 22850
subst 22825 22826 198 22849 22851
intro 22852
gen 22853
mp 22817 22823 22854
mp 57 22813 22855
intro 22856
= 6685 1
+ 8948 1
+ 8261 5
= 22860 1
= 22860 13
refl 22859
law 22863
subst 22862 8948 0 8968 22864
subst 22861 2 1 8957 22865
mulS 1 0
law 22867
subst 22858 22859 1 22866 22868
gen 22869
mp 54 22857 22870
intro 22871
* 0 198
= 22873 0
imp 49 22874
all 22875
= 221 0
ind 49
mp 22877 22878 3958
* 0 6
= 22880 1
+ 48 0
+ 7404 0
= 22883 1
add0 48
law 22885
subst 22884 48 0 1857 22886
mulS 0 1
law 22888
subst 22881 22882 0 22887 22889
intro 22890
gen 22891
mp 22876 22879 22892
mp 50 22872 22893
intro 22894
= 118 25
imp 22896 2771
= 133 8
imp 22898 11873
all 22899
spec 40 17 1857
spec 22900 5 22901
spec 22897 1 22902
= 4660 1
spec 14 5 19027
subst 22904 13 8 22905 1857
subst 9599 42 8 22906 4606
mp 36 22903 22907
intro 22908
gen 22909
gen 22910
gen 22911
mp 47 22895 22912
intro 22913
+ 17 198
= 22915 21744
imp 22916 37
imp 38 22917
all 22918
= 9702 7219
imp 22920 109
ind 38
subst 22454 7219 1 8965 1857
subst 1809 9702 1 22923 9708
intro 22924
mp 22921 22922 22925
= 21792 9
inj 25 8
law 22928
+ 117 6
= 22930 1
subst 22931 21744 9 22689 1857
= 1 22930
addS 17 1
law 22934
refl 22915
law 22936
subst 22933 22915 21792 22935 22937
subst 21794 22915 9 22932 22938
mp 22927 22929 22939
mp 36 1857 22940
intro 22941
intro 22942
gen 22943
mp 22919 22926 22944
gen 22945
gen 22946
mp 41 22914 22947
intro 22948
+ 117 18
= 22950 1
+ 1396 5
= 22952 1
+ 10095 1
= 1413 17247
spec 5568 17 5569
spec 22955 1 22956
= 22952 13
spec 4604 5 4605
refl 19
law 22960
subst 22958 18 10095 22959 22961
subst 22953 22954 31 22957 22962
= 1 22952
+ 1396 1
= 22965 17246
spec 8475 5 8476
spec 22966 1 22967
subst 22964 19 20 22968 22961
subst 22951 19 31 22963 22969
gen 22970
gen 22971
gen 22972
mp 35 22949 22973
intro 22974
+ 17 13
+ 140 17
= 1 22977
spec 8475 1 8476
spec 5567 5 22979
refl 26
law 22981
subst 22978 26 22976 22980 22982
= 22950 118
refl 20
law 22985
subst 22984 8 13 10125 22986
subst 22951 22976 26 22983 22987
subst 22953 20 26 22988 22968
gen 22989
gen 22990
gen 22991
mp 30 22975 22992
intro 22993
+ 18 198
+ 17 21744
= 22995 22996
imp 21 22997
all 22998
+ 8 0
+ 5 7219
= 23000 23001
ind 21
+ 18 0
= 23004 1
= 18 25
= 1 9702
refl 7219
law 23008
subst 23007 7219 1 8965 23009
subst 23006 1 7219 23010 9718
add0 8
law 23012
subst 23005 8 23001 23011 23013
mp 23002 23003 23014
+ 1396 6
= 23016 1
s 19
s 22952
= 23019 1
s 20
s 22950
= 23022 1
+ 17 9
+ 117 22641
= 23025 118
= 1 21758
subst 23027 21744 9 22689 21770
refl 23024
law 23029
subst 23026 9 21744 23028 23030
= 1 23025
addS 17 8
law 23033
subst 23032 23024 23021 23034 23030
subst 23023 23024 22996 23031 23035
= 23019 198
refl 23018
law 23038
subst 23037 19 20 1857 23039
subst 23020 23021 22996 23036 23040
addS 18 1
law 23042
subst 23017 23018 22996 23041 23043
intro 23044
gen 23045
mp 22999 23015 23046
gen 23047
gen 23048
mp 24 22994 23049
intro 23050
= 21744 18973
imp 14 23052
all 23053
= 7219 2
ind 14
= 1 10161
refl 2
law 23058
subst 23057 2 1 8957 23059
subst 22452 1 2 23060 8965
mp 23055 23056 23061
= 22641 1
s 13
= 1 18976
spec 11 1 1857
spec 10 5 23066
subst 23065 18973 23064 23067 19044
= 22641 198
refl 9
law 23070
subst 23069 8 13 1857 23071
subst 23063 23064 18973 23068 23072
subst 21759 9 18973 23073 22689
intro 23074
gen 23075
mp 23054 23062 23076
gen 23077
mp 16 23051 23078
intro 23079
+ 6 198
s 21744
= 23081 23082
imp 10 23083
all 23084
+ 198 0
= 23086 19031
ind 10
+ 6 0
= 23089 1
subst 21698 1 7219 23010 21721
add0 198
law 23092
subst 23090 198 19031 23091 23093
mp 23087 23088 23094
+ 173 6
= 23096 1
s 7
s 18979
= 23099 1
s 9
s 22641
= 23102 198
refl 23101
law 23104
subst 23103 9 21744 23028 23105
= 23099 198
refl 23098
law 23108
subst 23107 7 9 1857 23109
subst 23100 23101 23082 23106 23110
addS 6 1
law 23112
subst 23097 23098 23082 23111 23113
intro 23114
gen 23115
mp 23085 23095 23116
gen 23117
mp 12 23080 23118
intro 23119
+ 0 198
= 23121 198
imp 3 23122
all 23123
= 21517 0
ind 3
mp 23125 23126 21519
+ 0 6
= 23128 1
s 2
s 10161
= 23131 198
refl 23130
law 23133
subst 23132 2 1 1857 23134
addS 0 1
law 23136
subst 23129 23130 198 23135 23137
intro 23138
gen 23139
mp 23124 23127 23140
mp 4 23120 23141"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((((n1 * n1) + (Nat.succ 0)) + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((n0 = ((n2 * n2) + (n3 * n3))) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (∃ n3 : Nat, ((((n1 * n1) + (Nat.succ 0)) + (n0 * n2)) = (0 + (n0 * n3))))) → (∃ n2 : Nat, (∃ n3 : Nat, (n0 = ((n2 * n2) + (n3 * n3))))))))) :=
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
