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
v n4
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n5
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
v n2
s 27
v n3
= 28 29
= 2 0
= 11 0
imp 31 32
+ 1 3
= 34 2
imp 35 7
all 36
imp 37 7
s 11
+ 39 3
= 40 2
imp 41 7
all 42
imp 43 7
* 2 27
+ 45 3
= 46 5
imp 47 7
imp 44 48
imp 49 7
imp 50 7
all 51
imp 52 7
imp 38 53
imp 54 7
imp 33 55
imp 56 7
* 1 11
s 58
= 4 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 1
= 27 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
+ 28 3
v n6
= 73 74
imp 75 7
all 76
imp 77 7
* 28 29
s 79
= 40 80
imp 81 7
all 82
imp 83 7
* 3 80
+ 85 11
= 5 86
imp 87 7
all 88
imp 89 7
imp 90 7
imp 84 91
imp 92 7
v n7
* 11 94
s 95
+ 96 3
s 28
* 98 29
s 99
= 97 100
imp 101 7
all 102
imp 103 7
* 3 100
+ 105 95
= 5 106
imp 107 7
all 108
imp 109 7
imp 110 7
imp 104 111
imp 112 7
imp 93 113
imp 78 114
all 115
all 116
s 29
+ 118 3
s 5
* 120 11
s 121
= 119 122
imp 123 7
all 124
imp 125 7
* 3 122
+ 127 29
= 27 128
imp 129 7
all 130
imp 131 7
imp 132 7
imp 126 133
imp 134 7
imp 135 7
imp 117 136
imp 137 7
imp 138 7
imp 72 139
imp 140 7
imp 141 7
all 142
imp 143 7
imp 144 7
all 145
imp 146 7
* 27 27
* 74 11
+ 148 149
* 74 3
+ 13 151
= 150 152
imp 153 7
all 154
imp 155 7
imp 156 7
all 157
imp 158 7
imp 159 7
all 160
imp 161 7
s 2
s 163
* 164 11
+ 13 165
* 164 3
+ 163 167
= 166 168
imp 169 7
all 170
imp 171 7
imp 172 7
all 173
imp 174 7
imp 175 7
imp 162 176
imp 176 162
imp 178 7
imp 177 179
imp 180 7
imp 147 181
imp 57 182
imp 30 183
imp 26 184
all 185
all 186
all 187
all 188
= 34 27
imp 190 7
all 191
imp 192 7
+ 148 1
* 29 11
+ 194 195
* 29 3
+ 0 197
= 196 198
imp 199 7
all 200
imp 201 7
imp 202 7
all 203
imp 204 7
* 11 11
* 3 3
+ 206 207
= 29 208
imp 209 7
all 210
imp 211 7
imp 212 7
all 213
imp 214 7
imp 205 215
imp 193 216
all 217
all 218
= 4 11
imp 220 7
all 221
imp 222 7
= 12 27
imp 224 7
all 225
imp 226 7
= 3 11
imp 19 228
imp 227 229
all 230
imp 231 7
imp 223 232
imp 233 7
+ 27 165
= 235 168
imp 236 7
all 237
imp 238 7
imp 239 7
all 240
imp 241 7
imp 242 7
= 27 208
imp 244 7
all 245
imp 246 7
imp 247 7
all 248
imp 249 7
imp 243 250
imp 234 251
all 252
imp 219 253
imp 189 254"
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
+ 51 1
= 216 5
imp 217 89
all 218
imp 219 89
imp 220 197
all 221
= 216 6
imp 223 89
all 224
imp 225 89
all 226
s 112
= 7 228
imp 229 89
all 230
imp 231 89
* 228 1
+ 233 5
= 234 17
imp 235 89
all 236
imp 237 89
imp 238 89
imp 232 239
imp 240 89
imp 241 89
all 242
imp 243 89
all 244
all 245
= 7 112
imp 247 89
all 248
imp 249 89
+ 69 1
= 251 112
imp 252 89
imp 250 253
imp 254 89
imp 255 89
all 256
imp 257 89
imp 258 89
all 259
imp 260 89
imp 220 261
all 262
all 263
= 17 0
= 5 0
imp 265 266
= 216 112
imp 268 89
all 269
imp 270 89
= 7 127
imp 272 89
all 273
imp 274 89
* 112 17
+ 276 1
= 277 127
imp 278 89
imp 275 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 271 284
imp 285 89
imp 267 286
imp 287 89
imp 255 288
all 289
all 290
all 291
all 292
imp 266 191
= 216 17
imp 295 89
all 296
imp 297 89
imp 298 258
imp 299 89
imp 294 300
imp 301 89
imp 302 89
all 303
imp 304 89
all 305
all 306
s 51
+ 308 1
* 51 5
s 310
= 309 311
imp 312 89
all 313
imp 314 89
* 1 311
+ 316 51
= 17 317
imp 318 89
all 319
imp 320 89
imp 321 89
imp 315 322
imp 323 89
= 169 0
imp 325 89
all 326
imp 327 89
* 168 112
s 329
= 7 330
imp 331 89
all 332
imp 333 89
* 1 330
+ 335 5
= 127 336
imp 337 89
all 338
imp 339 89
imp 340 89
imp 334 341
imp 342 89
v n5
* 5 344
s 345
+ 346 1
s 168
* 348 112
s 349
= 347 350
imp 351 89
all 352
imp 353 89
* 1 350
+ 355 345
= 127 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 354 361
imp 362 89
imp 343 363
imp 328 364
all 365
all 366
imp 324 89
imp 367 368
imp 369 89
imp 370 89
imp 324 371
imp 372 89
imp 373 89
all 374
imp 375 89
imp 376 89
all 377
imp 378 89
all 379
= 216 69
imp 381 89
all 382
imp 383 89
imp 220 384
imp 298 385
all 386
all 387
* 112 1
= 389 17
imp 390 89
all 391
imp 392 89
= 389 69
imp 394 89
all 395
imp 396 89
imp 393 397
all 398
all 399
all 400
imp 173 108
all 402
all 403
= 25 69
imp 405 89
all 406
imp 407 89
imp 220 408
all 409
all 410
= 8 112
imp 412 89
all 413
imp 414 89
= 59 17
imp 416 89
all 417
imp 418 89
imp 415 419
imp 220 420
all 421
imp 121 89
imp 422 423
imp 424 89
imp 425 89
imp 220 426
imp 427 89
imp 428 89
all 429
imp 430 89
all 431
all 432
* 330 1
+ 434 5
= 435 127
imp 436 89
all 437
imp 438 89
imp 439 89
imp 334 440
imp 441 89
imp 442 343
all 443
all 444
all 445
all 446
imp 343 89
all 448
imp 449 89
all 450
all 451
all 452
* 5 5
* 5 454
s 455
= 58 456
imp 457 89
all 458
imp 459 89
imp 220 460
all 461
* 276 59
* 148 70
= 463 464
all 465
all 466
all 467
all 468
= 216 127
imp 470 89
all 471
imp 472 89
= 8 127
imp 474 89
all 475
imp 476 89
= 59 344
imp 478 89
all 479
imp 480 89
imp 477 481
imp 220 482
all 483
= 25 112
imp 485 89
all 486
imp 487 89
= 7 17
imp 489 89
all 490
imp 491 89
* 168 344
s 493
* 494 5
* 228 344
s 496
* 497 1
s 498
= 495 499
imp 500 89
all 501
imp 502 89
imp 503 89
all 504
imp 505 89
imp 492 506
imp 488 507
imp 484 508
imp 473 509
all 510
all 511
all 512
all 513
s 70
* 5 515
+ 516 1
* 17 517
s 518
s 69
* 520 515
= 519 521
all 522
all 523
all 524
= 59 112
imp 526 89
all 527
imp 528 89
imp 204 529
imp 220 530
all 531
* 6 127
s 533
* 534 1
* 228 127
s 536
* 537 17
s 538
= 535 539
imp 540 89
all 541
imp 542 89
imp 250 543
all 544
imp 545 89
all 546
imp 547 89
imp 532 548
imp 298 549
all 550
all 551
s 233
+ 276 5
* 553 554
+ 17 555
* 1 554
+ 557 17
* 558 228
+ 559 5
= 556 560
all 561
all 562
all 563
all 564
= 169 537
imp 566 89
all 567
imp 568 89
* 1 537
+ 570 17
= 344 571
imp 572 89
all 573
imp 574 89
imp 575 89
imp 569 576
imp 577 89
* 537 1
= 579 5
imp 580 89
all 581
imp 582 89
+ 344 5
= 584 571
imp 585 89
all 586
imp 587 89
imp 588 89
imp 569 589
imp 590 89
imp 583 591
imp 578 592
all 593
all 594
all 595
all 596
all 597
= 59 127
imp 599 89
all 600
imp 601 89
imp 415 602
imp 220 603
all 604
= 5 571
imp 606 89
all 607
imp 608 89
imp 609 89
imp 569 610
imp 611 89
= 169 344
imp 613 89
all 614
imp 615 89
v n6
* 168 617
s 618
= 7 619
imp 620 89
all 621
imp 622 89
v n7
* 1 619
+ 625 5
= 624 626
imp 627 89
all 628
imp 629 89
imp 630 89
imp 623 631
imp 632 89
= 112 626
imp 634 89
all 635
imp 636 89
imp 637 89
imp 623 638
imp 639 89
imp 633 640
imp 616 641
all 642
all 643
imp 644 89
imp 612 645
imp 646 89
imp 647 89
all 648
imp 649 89
imp 415 650
imp 605 651
imp 271 652
all 653
all 654
all 655
all 656
imp 343 477
all 658
all 659
all 660
all 661
imp 200 492
all 663
all 664
s 127
+ 666 1
s 344
= 667 668
imp 669 89
all 670
imp 671 89
* 666 5
+ 673 112
= 674 344
* 666 1
+ 676 17
= 677 344
imp 678 204
imp 675 679
imp 672 680
all 681
all 682
all 683
all 684
all 685
all 686
= 169 228
imp 688 89
all 689
imp 690 89
+ 233 17
= 692 127
imp 693 89
all 694
imp 695 89
imp 696 89
imp 691 697
imp 698 89
= 234 127
imp 700 89
all 701
imp 702 89
imp 703 89
imp 232 704
imp 705 89
imp 706 104
imp 699 707
all 708
all 709
all 710
all 711
imp 343 442
all 713
all 714
all 715
all 716
= 7 537
imp 718 89
all 719
imp 720 89
+ 570 5
= 344 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 721 727
imp 728 89
imp 729 104
imp 578 730
all 731
all 732
all 733
all 734
all 735
= 128 5
imp 737 89
all 738
imp 739 89
* 168 127
s 741
= 7 742
imp 743 89
all 744
imp 745 89
* 1 742
+ 747 5
= 112 748
imp 749 89
all 750
imp 751 89
imp 752 89
imp 746 753
imp 754 89
imp 633 755
imp 616 756
all 757
all 758
imp 759 89
all 760
imp 761 89
imp 740 762
imp 422 763
imp 220 764
all 765
all 766
all 767
all 768
+ 228 1
s 673
= 770 771
imp 772 89
all 773
imp 774 89
* 1 771
+ 776 112
= 17 777
imp 778 89
all 779
imp 780 89
imp 781 89
imp 775 782
imp 783 89
= 169 617
imp 785 89
all 786
imp 787 89
* 168 624
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n8
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 343
imp 788 805
all 806
all 807
imp 808 89
imp 784 809
imp 810 89
imp 811 89
all 812
imp 813 89
imp 814 89
all 815
imp 816 89
all 817
all 818
all 819
all 820
* 168 795
s 822
= 7 823
imp 824 89
all 825
imp 826 89
v n9
* 1 823
+ 829 5
= 828 830
imp 831 89
all 832
imp 833 89
imp 834 89
imp 827 835
imp 836 89
imp 837 633
imp 616 838
all 839
all 840
= 169 112
imp 842 89
all 843
imp 844 89
= 344 748
imp 846 89
all 847
imp 848 89
imp 849 89
imp 746 850
imp 851 89
imp 852 633
imp 845 853
imp 841 854
all 855
all 856
all 857
all 858
all 859
all 860
all 861
* 5 624
s 863
+ 864 1
= 865 350
imp 866 89
all 867
imp 868 89
+ 355 863
= 127 870
imp 871 89
all 872
imp 873 89
imp 874 89
imp 869 875
imp 876 89
imp 343 877
imp 788 878
all 879
all 880
imp 784 89
imp 881 882
imp 883 89
imp 884 89
imp 324 885
imp 886 89
imp 887 89
all 888
imp 889 89
imp 890 89
all 891
imp 892 89
s 617
= 169 894
imp 895 89
all 896
imp 897 89
imp 898 878
all 899
all 900
* 112 344
s 902
+ 903 1
s 666
* 905 5
s 906
= 904 907
imp 908 89
all 909
imp 910 89
* 1 907
+ 912 902
= 17 913
imp 914 89
all 915
imp 916 89
imp 917 89
imp 911 918
imp 919 89
imp 920 89
imp 901 921
imp 922 89
imp 923 89
imp 324 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 929 89
all 930
imp 931 89
imp 893 932
all 933
all 934
all 935
imp 893 89
all 937
imp 938 89
all 939
all 940
* 344 5
+ 127 942
* 344 1
+ 112 944
= 943 945
imp 946 89
all 947
imp 948 89
imp 949 89
all 950
imp 951 89
+ 112 942
+ 17 944
= 953 954
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
= 943 954
imp 962 89
all 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 961 968
imp 952 969
all 970
all 971
all 972
all 973
+ 133 942
+ 112 17
+ 976 944
= 975 977
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 952 984
all 985
all 986
all 987
all 988
+ 17 69
+ 0 70
= 990 991
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
all 998
hyp
spec 221 1 1000
= 309 5
imp 1002 89
all 1003
imp 1004 89
= 216 308
imp 1006 89
all 1007
imp 1008 89
imp 1005 220
imp 1009 1010
imp 108 220
imp 298 1012
all 1013
spec 125 51 1000
spec 1014 308 1015
spec 1011 1 1016
= 2 51
imp 1018 89
all 1019
imp 1020 89
imp 97 226
spec 175 0 1000
spec 1022 51 1023
spec 97 51 1000
mp 1021 1024 1025
mp 1009 1017 1026
= 1 51
imp 1028 89
= 1 5
imp 1029 1030
imp 419 1031
all 1032
imp 1033 89
imp 1005 1034
mp 1005 1000 1000
intro 1036
intro 1037
mp 1035 1000 1038
intro 1039
dne 1040
mp 1005 1027 1041
mp 220 1001 1042
* 1 1
+ 454 1044
= 112 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
= 193 5
= 308 0
imp 1054 191
= 7 308
imp 1056 89
all 1057
imp 1058 89
* 308 5
+ 1060 1
= 1061 112
imp 1062 89
imp 1059 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
imp 1009 1068
imp 1069 89
imp 1055 1070
imp 1071 89
imp 1072 89
all 1073
= 251 127
imp 1075 89
imp 250 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 298 1081
imp 1082 89
imp 294 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
spec 306 5 1000
spec 1088 308 1089
= 127 1045
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
* 5 795
s 1098
+ 1099 1
= 1100 350
imp 1101 89
all 1102
imp 1103 89
+ 355 1098
= 127 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1104 1110
imp 1111 89
imp 343 1112
imp 788 1113
all 1114
all 1115
imp 1116 882
imp 1117 89
imp 1118 89
imp 324 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
spec 940 5 1000
spec 1130 1 1131
= 344 1045
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
* 17 17
* 617 5
+ 1140 1141
* 617 1
+ 344 1143
= 1142 1144
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
s 308
s 1154
* 1155 5
+ 344 1156
* 1155 1
+ 1154 1158
= 1157 1159
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1153 89
imp 1168 1167
imp 1167 1168
imp 1170 89
imp 1169 1171
imp 1054 266
* 308 17
+ 1174 1
= 1175 127
imp 1176 89
imp 1059 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1009 1182
imp 1183 89
imp 1173 1184
imp 1185 89
= 168 112
= 309 127
imp 1188 89
all 1189
imp 1190 89
= 1 127
imp 1029 1192
imp 481 1193
all 1194
imp 1195 89
imp 1191 1196
imp 1197 89
= 309 344
imp 1199 89
all 1200
imp 1201 89
= 59 617
imp 1203 89
all 1204
imp 1205 89
= 1 344
imp 1029 1207
imp 1206 1208
all 1209
imp 1210 89
imp 1202 1211
imp 1212 89
= 228 127
imp 1054 265
* 308 112
+ 1216 1
= 1217 344
imp 1218 89
imp 1059 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1009 1224
imp 1225 89
imp 1215 1226
imp 1227 89
= 169 624
imp 1229 89
all 1230
imp 1231 89
imp 1232 1113
all 1233
all 1234
* 668 5
s 1236
= 770 1237
imp 1238 89
all 1239
imp 1240 89
* 1 1237
+ 1242 112
= 17 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1241 1248
imp 1249 89
imp 1250 89
imp 1235 1251
imp 1252 89
imp 1253 89
imp 324 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
* 624 5
+ 1140 1263
* 624 1
+ 617 1265
= 1264 1266
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
+ 617 1156
= 1277 1159
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1276 1285
imp 1285 1276
imp 1287 89
imp 1286 1288
imp 1289 89
imp 1262 1290
imp 1228 1291
imp 1214 1292
imp 1213 1293
= 309 617
imp 1295 89
all 1296
imp 1297 89
= 59 624
imp 1299 89
all 1300
imp 1301 89
= 1 617
imp 1029 1303
imp 1302 1304
all 1305
imp 1306 89
imp 1298 1307
imp 1308 89
= 666 344
= 1175 617
imp 1311 89
imp 1059 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1009 1317
imp 1318 89
imp 1173 1319
imp 1320 89
* 5 828
s 1322
+ 1323 1
= 1324 350
imp 1325 89
all 1326
imp 1327 89
+ 355 1322
= 127 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1328 1334
imp 1335 89
imp 343 1336
imp 788 1337
all 1338
all 1339
imp 1340 882
imp 1341 89
imp 1342 89
imp 324 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
* 795 5
+ 1140 1352
* 795 1
+ 624 1354
= 1353 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
+ 624 1156
= 1366 1159
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1365 1374
imp 1374 1365
imp 1376 89
imp 1375 1377
imp 1378 89
imp 1351 1379
imp 1321 1380
imp 1310 1381
imp 1309 1382
all 1383
= 309 624
imp 1385 89
all 1386
imp 1387 89
= 59 795
imp 1389 89
all 1390
imp 1391 89
= 1 624
imp 1029 1393
imp 1392 1394
all 1395
imp 1396 89
imp 1388 1397
imp 1398 89
= 168 617
= 1175 624
imp 1401 89
imp 1059 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1009 1407
imp 1408 89
imp 1173 1409
imp 1410 89
* 828 5
+ 1140 1412
* 828 1
+ 344 1414
= 1413 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
+ 795 1156
= 1426 1159
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
imp 1425 1434
imp 1434 1425
imp 1436 89
imp 1435 1437
imp 1438 89
imp 893 1439
imp 1411 1440
imp 1400 1441
imp 1399 1442
all 1443
all 1444
imp 1172 89
imp 893 1446
imp 1186 1447
imp 1187 1448
imp 1198 1449
all 1450
all 1451
all 1452
spec 1453 112 1000
spec 1445 17 1454
spec 1384 5 1455
spec 1294 1 1456
mp 1198 1457 1000
mp 1187 1458 1000
mp 1186 1459 1000
mp 893 1460 1000
mp 1170 1000 1000
intro 1462
intro 1463
mp 1172 1461 1464
intro 1465
dne 1466
mp 1167 1467 1000
= 617 1045
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
+ 1140 51
+ 1476 1141
+ 0 1143
= 1477 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
= 216 344
imp 1486 89
all 1487
imp 1488 89
= 216 617
imp 1490 89
all 1491
imp 1492 89
+ 1476 1263
+ 0 1265
= 1494 1495
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
= 624 1045
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1502 1509
imp 1493 1510
+ 1476 148
+ 0 389
= 1512 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 1052
imp 298 1521
all 1522
spec 1523 127 1000
spec 1511 1 1524
spec 1011 127 1016
mp 1009 1526 1026
mp 1202 1000 1000
intro 1528
intro 1529
mp 1212 1000 1530
intro 1531
dne 1532
mp 1202 1527 1533
mp 1489 1525 1534
+ 344 51
+ 1536 1141
= 1537 1478
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
+ 1536 1143
= 1477 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
* 112 112
+ 1553 51
+ 1554 1263
+ 617 51
+ 1556 1265
= 1555 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
+ 1556 1263
+ 17 1265
= 1565 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
= 1555 1566
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1573 1580
imp 1564 1581
* 127 127
+ 1583 51
+ 1584 1352
+ 112 1354
= 1585 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
+ 112 1352
+ 17 1354
= 1594 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
= 1585 1595
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1602 1609
imp 1593 1610
all 1611
+ 112 51
+ 127 1412
+ 112 1414
= 1614 1615
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
+ 112 1412
+ 17 1414
= 1623 1624
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
= 1614 1624
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1631 1638
imp 1622 1639
all 1640
all 1641
+ 1044 51
spec 973 127 1000
spec 1642 1643 1644
spec 1612 1613 1645
spec 1582 0 1646
+ 1553 1263
= 1648 1266
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
+ 1553 17
+ 1656 1263
+ 617 17
+ 1658 1265
= 1657 1659
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1655 1666
+ 1583 1352
= 1668 1586
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
+ 1583 17
+ 1676 1352
+ 976 1354
= 1677 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1675 1685
all 1686
+ 133 1412
+ 976 1414
= 1688 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1622 1696
all 1697
all 1698
spec 988 127 1000
spec 1699 1044 1700
spec 1687 112 1701
spec 1667 51 1702
mp 1151 1703 1000
mp 1552 1647 1704
+ 17 1263
= 1706 1495
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
= 344 1
= 666 1
+ 51 112
+ 127 51
= 1 1717
+ 1 127
= 128 1719
spec 15 112 1000
spec 1720 51 1721
refl 1613
law 1723
subst 1718 1613 1716 1722 1724
= 1717 1
+ 112 0
s 1727
+ 127 0
s 1729
= 1730 193
add0 112
law 1732
refl 1728
law 1734
subst 1731 1727 112 1733 1735
addS 112 0
law 1737
subst 1726 1728 228 1736 1738
subst 1718 1613 228 1739 1724
subst 1715 1613 1716 1722 1740
subst 1715 1716 1613 1725 1741
= 1 666
refl 228
law 1744
subst 1743 228 127 1000 1745
subst 1714 228 1613 1742 1746
spec 998 127 1000
subst 1713 127 1613 1747 1748
mp 1544 1705 1749
mp 1485 1535 1750
mp 1475 1000 1751
intro 1752
gen 1753
mp 1153 1468 1754
intro 1755
dne 1756
mp 1139 1000 1757
intro 1758
gen 1759
mp 938 1132 1760
intro 1761
dne 1762
mp 1097 1000 1763
intro 1764
gen 1765
mp 1074 1090 1766
intro 1767
dne 1768
intro 1769
= 1 17
refl 5
law 1772
subst 1771 5 193 1000 1773
mp 1053 1770 1774
mp 1052 1000 1775
intro 1776
gen 1777
mp 196 1043 1778
intro 1779
dne 1780
intro 1781
intro 1782
gen 1783
intro 1784
intro 1785
intro 1786
* 5 0
+ 5 1788
+ 0 59
= 1789 1790
imp 1791 89
all 1792
imp 1793 89
spec 996 0 1000
* 1 0
+ 1 1796
+ 0 52
= 1797 1798
spec 1792 51 1000
= 1789 1
* 5 51
+ 0 1802
= 1 1803
= 1803 1
spec 3 1 1000
= 1803 2
spec 53 1 1000
refl 1798
law 1809
subst 1807 52 1 1808 1810
subst 1805 2 1 1806 1811
subst 1804 1798 1 1812 1810
+ 1 0
add0 1
law 1815
= 1789 8
mul0 1
law 1818
refl 1797
law 1820
subst 1817 1796 0 1819 1821
subst 1801 1814 1 1816 1822
subst 1801 1 1798 1813 1823
mp 1799 1800 1824
intro 1825
mp 1794 1795 1826
intro 1827
gen 1828
mp 999 1787 1829
intro 1830
+ 344 112
+ 1832 1141
+ 127 112
+ 1834 1143
= 1833 1835
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
+ 617 127
+ 1843 1263
+ 344 127
+ 1845 1265
= 1844 1846
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
* 617 17
+ 1832 1854
= 1855 1835
imp 1856 89
all 1857
imp 1858 89
spec 1851 5 1000
spec 1857 1 1000
= 1855 1
+ 943 17
+ 344 1854
+ 1864 112
= 1865 1
+ 945 17
+ 127 1141
+ 1868 112
= 1869 1
* 1 344
+ 17 112
+ 1871 1872
+ 1834 1141
= 1 1874
= 1874 1
+ 1872 1871
+ 112 127
* 5 617
+ 1878 1879
= 1880 1
+ 1871 112
+ 17 1882
+ 1879 1
+ 112 1884
+ 1879 113
= 1885 1886
+ 127 8
+ 5 128
= 1888 1889
all 1890
spec 34 17 1000
spec 1891 1871 1892
spec 1887 112 1893
+ 112 1871
+ 17 1895
+ 127 1879
+ 112 1897
= 1898 113
spec 1720 1871 1721
refl 1896
law 1901
subst 1899 1895 1882 1900 1902
+ 1878 1
+ 112 128
= 1904 1905
+ 127 5
+ 1907 1
= 1908 1888
all 1909
spec 23 17 1000
spec 1910 112 1911
spec 1906 1871 1912
subst 1881 1896 1883 1903 1913
subst 1881 1883 1873 1894 1914
+ 1872 944
+ 1878 1141
= 1917 1904
* 1 617
= 1143 1919
spec 66 344 1000
spec 1920 1 1921
refl 1916
law 1923
subst 1918 944 1871 1922 1924
+ 1 1141
= 1874 1926
spec 1720 17 1721
refl 977
law 1929
subst 1927 976 1872 1928 1930
subst 1876 1916 1877 1925 1931
subst 1876 1877 1873 1915 1932
subst 1875 977 1873 1933 1930
+ 1882 17
+ 1879 127
+ 1936 112
= 1937 1
+ 1871 976
+ 1879 1834
= 1940 1884
refl 1939
law 1942
subst 1941 976 1872 1928 1943
+ 1936 1
+ 1879 128
= 1945 1946
* 17 624
+ 1948 5
+ 1949 1
+ 1948 8
= 1950 1951
all 1952
spec 23 1871 1000
spec 1953 112 1954
spec 1947 17 1955
subst 1938 1939 1873 1944 1956
+ 1 112
= 1869 1958
= 1868 1
= 1868 128
refl 945
law 1962
subst 1961 944 1871 1922 1963
subst 1960 1895 1882 1900 1964
refl 1867
law 1966
subst 1959 945 1882 1965 1967
subst 1870 1935 1873 1957 1968
subst 1870 1873 977 1934 1969
= 1865 1958
refl 1863
law 1972
subst 1971 943 945 1000 1973
subst 1866 1867 977 1970 1974
+ 17 127
+ 345 1976
= 1 1865
+ 345 127
+ 1979 17
* 17 617
+ 1981 344
+ 1982 112
= 1983 1
+ 345 133
+ 1981 1832
+ 1981 1
= 1986 1987
+ 344 1
+ 1 344
= 1989 1990
spec 15 127 1000
spec 1991 17 1992
refl 1985
law 1994
subst 1988 133 1976 1993 1995
+ 1982 1
+ 1981 1989
= 1997 1998
* 112 624
+ 2000 5
+ 2001 1
+ 2000 8
= 2002 2003
all 2004
spec 23 345 1000
spec 2005 127 2006
spec 1999 17 2007
subst 1984 1985 1977 1996 2008
= 1864 1
+ 127 345
spec 1991 345 1992
= 1864 1989
spec 1920 5 1921
refl 943
law 2015
subst 2013 942 345 2014 2016
subst 2010 2011 1979 2012 2017
subst 1971 943 1979 2018 1973
subst 1866 1980 1977 2009 2019
subst 1978 1863 1977 2020 1973
+ 1976 345
+ 112 344
+ 2023 1981
= 2024 1
+ 17 1979
+ 112 1987
+ 1981 113
= 2027 2028
spec 1891 345 1892
spec 2029 127 2030
+ 17 2011
+ 344 1981
+ 112 2033
= 2034 113
refl 2032
law 2036
subst 2035 2011 1979 2012 2037
+ 2023 1
+ 112 1989
= 2039 2040
spec 1910 127 1911
spec 2041 345 2042
subst 2025 2032 2026 2038 2043
subst 2025 2026 1977 2031 2044
+ 1976 942
+ 2023 1854
= 2047 2039
refl 2046
law 2049
subst 2048 942 345 2014 2050
+ 1 1854
= 1855 2052
refl 975
law 2054
subst 2053 133 1976 1993 2055
subst 1862 2046 2022 2051 2056
subst 1862 2022 1977 2045 2057
subst 1862 1977 1863 2021 2058
subst 1862 1863 977 1975 2059
mp 978 1861 2060
intro 2061
mp 1859 1860 2062
intro 2063
mp 1853 1000 2064
intro 2065
gen 2066
mp 948 1000 2067
intro 2068
dne 2069
mp 1842 1000 2070
intro 2071
gen 2072
mp 951 1000 2073
intro 2074
dne 2075
intro 2076
gen 2077
gen 2078
gen 2079
gen 2080
mp 989 1831 2081
intro 2082
+ 344 1141
+ 112 1143
= 2084 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
+ 617 1263
+ 127 1265
= 2093 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
+ 344 1263
= 2102 2094
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
+ 624 1352
+ 344 1354
= 2109 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
+ 795 1412
+ 617 1414
= 2118 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
* 795 133
+ 624 2127
= 2128 2110
imp 2129 89
all 2130
imp 2131 89
spec 2124 135 1000
* 624 135
+ 617 2134
* 624 25
+ 127 2136
= 2135 2137
spec 2130 25 1000
= 2128 1
* 624 112
+ 617 2141
+ 2142 1263
* 795 127
+ 624 2144
* 795 17
+ 2145 2146
= 2147 1
* 624 17
+ 344 2149
+ 2150 1263
* 795 112
+ 617 2152
+ 2153 2146
= 2154 1
+ 2102 2149
+ 617 2146
+ 2157 2152
= 2158 1
+ 2094 2149
+ 344 1352
+ 2161 2152
= 2162 1
* 1 624
+ 1948 127
+ 2164 2165
* 795 135
+ 344 2167
= 1 2168
= 2168 1
+ 2164 1948
+ 127 2171
* 112 795
+ 1098 2173
+ 344 2174
= 2175 1
+ 127 1948
+ 2164 2177
+ 344 2173
+ 1098 2179
+ 1098 1
= 2180 2181
spec 1991 1948 1992
refl 2178
law 2184
subst 2182 2177 2165 2183 2185
+ 344 2181
+ 1098 1989
= 2187 2188
+ 617 8
+ 617 1
+ 5 2191
= 2190 2192
all 2193
spec 34 127 1000
spec 2194 2164 2195
spec 2189 1948 2196
subst 2176 2178 2166 2186 2197
= 2168 1989
= 2167 1
* 624 42
+ 5 112
* 795 2202
= 2203 1
+ 1265 2149
+ 1352 2152
= 2206 1
+ 2164 2149
+ 1098 2152
= 2209 2181
* 1 795
= 1354 2211
spec 66 624 1000
spec 2212 17 2213
refl 2208
law 2215
subst 2210 2149 1948 2214 2216
+ 1 2152
= 2206 2218
spec 2212 1 2213
refl 2205
law 2221
subst 2219 1265 2164 2220 2222
subst 2207 2208 2171 2217 2223
* 795 8
+ 1352 1354
= 2225 2226
* 828 8
+ 1412 1414
= 2228 2229
all 2230
spec 74 624 1000
spec 2231 1 2232
spec 2227 17 2233
subst 2204 2205 2171 2224 2234
= 2167 1354
= 113 1958
spec 15 17 1000
spec 2237 1 2238
refl 2136
law 2240
subst 2236 25 42 2239 2241
subst 2200 2201 2171 2235 2242
refl 2137
law 2244
subst 2199 2136 2171 2243 2245
subst 2170 2172 2166 2198 2246
subst 2169 2137 2166 2247 2245
+ 2164 127
+ 2249 1948
+ 1098 344
+ 2251 2173
= 2252 1
+ 2251 1
= 2254 2188
* 17 828
+ 2256 5
+ 2257 1
+ 2256 8
= 2258 2259
all 2260
spec 23 2164 1000
spec 2261 127 2262
spec 2255 1948 2263
subst 2253 2178 2166 2186 2264
+ 2249 2149
+ 2251 2152
= 2267 2254
refl 2266
law 2269
subst 2268 2149 1948 2214 2270
= 2162 2218
= 2161 1
+ 127 2164
spec 1991 2164 1992
= 2161 1989
refl 2094
law 2277
subst 2276 1265 2164 2220 2278
subst 2273 2274 2249 2275 2279
refl 2160
law 2281
subst 2272 2094 2249 2280 2282
subst 2163 2266 2250 2271 2283
subst 2163 2250 2166 2265 2284
subst 2163 2166 2137 2248 2285
= 2158 2218
refl 2156
law 2288
subst 2287 2102 2094 1000 2289
subst 2159 2160 2137 2286 2290
+ 1948 344
+ 863 2292
= 1 2158
+ 863 344
+ 2295 1948
* 17 795
+ 2297 617
+ 2298 2173
= 2299 1
+ 344 1948
+ 863 2301
+ 617 2173
+ 2297 2303
+ 2297 1
= 2304 2305
+ 1 617
= 2191 2307
spec 15 344 1000
spec 2308 1948 2309
refl 2302
law 2311
subst 2306 2301 2292 2310 2312
+ 2298 1
+ 2297 2191
= 2314 2315
* 112 828
+ 2317 5
+ 2318 1
+ 2317 8
= 2319 2320
all 2321
spec 23 863 1000
spec 2322 344 2323
spec 2316 1948 2324
subst 2300 2302 2293 2313 2325
+ 2295 2149
+ 2298 2152
= 2328 2314
refl 2327
law 2330
subst 2329 2149 1948 2214 2331
= 2157 1
+ 344 863
spec 2308 863 2309
= 2157 2191
spec 2212 5 2213
refl 2102
law 2338
subst 2336 1263 863 2337 2339
subst 2333 2334 2295 2335 2340
subst 2287 2102 2295 2341 2289
subst 2159 2327 2296 2332 2342
subst 2159 2296 2293 2326 2343
subst 2294 2156 2293 2344 2289
+ 2292 863
+ 2173 617
+ 2347 2297
= 2348 1
+ 1948 2295
+ 2173 2305
+ 2173 1
+ 2297 2352
= 2351 2353
* 127 828
+ 2355 8
+ 2355 1
+ 5 2357
= 2356 2358
all 2359
spec 34 1948 1000
spec 2360 863 2361
spec 2354 344 2362
+ 1948 2334
+ 617 2297
+ 2173 2365
= 2366 2352
refl 2364
law 2368
subst 2367 2334 2295 2335 2369
+ 2347 1
+ 2173 2191
= 2371 2372
+ 2355 5
+ 2374 1
= 2375 2356
all 2376
spec 23 1948 1000
spec 2377 344 2378
spec 2373 863 2379
subst 2349 2364 2350 2370 2380
subst 2349 2350 2293 2363 2381
+ 2292 1263
+ 2347 2146
= 2384 2371
refl 2383
law 2386
subst 2385 1263 863 2337 2387
+ 1 2146
= 2154 2389
= 2153 1
= 2153 2191
refl 2150
law 2393
subst 2392 2149 1948 2214 2394
subst 2391 2301 2292 2310 2395
refl 2151
law 2397
subst 2390 2150 2292 2396 2398
subst 2155 2383 2346 2388 2399
subst 2155 2346 2293 2382 2400
subst 2155 2293 2156 2345 2401
subst 2155 2156 2137 2291 2402
= 2147 2389
refl 2143
law 2405
subst 2404 2142 2150 1000 2406
subst 2148 2151 2137 2403 2407
+ 2000 617
+ 863 2409
= 1 2147
+ 2409 863
* 127 795
+ 2413 624
+ 2414 2297
= 2415 1
+ 863 617
+ 2000 2417
+ 2413 2305
+ 2413 1
+ 2297 2420
= 2419 2421
* 344 828
+ 2423 8
+ 2423 1
+ 5 2425
= 2424 2426
all 2427
spec 34 2000 1000
spec 2428 863 2429
spec 2422 617 2430
+ 617 863
+ 2000 2432
+ 624 2297
+ 2413 2434
= 2435 2420
+ 624 1
+ 1 624
= 2437 2438
spec 15 617 1000
spec 2439 863 2440
refl 2433
law 2442
subst 2436 2432 2417 2441 2443
+ 2414 1
+ 2413 2437
= 2445 2446
+ 2423 5
+ 2448 1
= 2449 2424
all 2450
spec 23 2000 1000
spec 2451 617 2452
spec 2447 863 2453
subst 2416 2433 2418 2444 2454
subst 2416 2418 2410 2431 2455
+ 2409 1263
+ 2414 2146
= 2458 2445
refl 2457
law 2460
subst 2459 1263 863 2337 2461
= 2145 1
+ 617 2000
spec 2439 2000 2440
= 2145 2437
spec 2212 112 2213
refl 2142
law 2468
subst 2466 2141 2000 2467 2469
subst 2463 2464 2409 2465 2470
subst 2404 2142 2409 2471 2406
subst 2148 2457 2412 2462 2472
subst 2148 2412 2410 2456 2473
subst 2411 2143 2410 2474 2406
+ 863 2000
+ 617 2476
+ 2297 2413
+ 624 2478
= 2479 1
+ 863 2464
+ 624 2413
+ 2297 2482
= 2483 2305
refl 2481
law 2485
subst 2484 2464 2409 2465 2486
+ 624 2305
+ 2297 2437
= 2488 2489
+ 795 8
+ 795 1
+ 5 2492
= 2491 2493
all 2494
spec 34 617 1000
spec 2495 863 2496
spec 2490 2000 2497
subst 2480 2481 2410 2487 2498
= 2128 2437
= 2127 1
* 624 2202
* 795 1976
= 2503 1
+ 1263 2141
+ 2146 2144
= 2506 1
+ 863 2141
+ 2297 2144
= 2509 2305
refl 2508
law 2511
subst 2510 2141 2000 2467 2512
+ 1 2144
= 2506 2514
refl 2505
law 2516
subst 2515 1263 863 2337 2517
subst 2507 2508 2476 2513 2518
* 795 25
+ 2146 1354
= 2520 2521
spec 2231 5 2232
spec 2522 112 2523
subst 2504 2505 2476 2519 2524
= 2127 1354
spec 1720 5 1721
refl 2134
law 2528
subst 2526 135 2202 2527 2529
subst 2501 2502 2476 2525 2530
refl 2135
law 2532
subst 2500 2134 2476 2531 2533
subst 2140 2477 2410 2499 2534
subst 2140 2410 2143 2475 2535
subst 2140 2143 2137 2408 2536
mp 2138 2139 2537
intro 2538
mp 2132 2133 2539
intro 2540
mp 2126 1000 2541
intro 2542
gen 2543
mp 2105 1000 2544
intro 2545
dne 2546
mp 2117 1000 2547
intro 2548
gen 2549
mp 2108 1000 2550
intro 2551
dne 2552
mp 2101 1000 2553
intro 2554
gen 2555
mp 948 1000 2556
intro 2557
dne 2558
mp 2092 1000 2559
intro 2560
gen 2561
mp 951 1000 2562
intro 2563
dne 2564
intro 2565
intro 2566
gen 2567
gen 2568
gen 2569
gen 2570
mp 974 2083 2571
intro 2572
= 770 907
imp 2574 89
all 2575
imp 2576 89
+ 912 112
= 17 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 2577 2583
imp 2584 89
imp 2585 89
imp 901 2586
imp 2587 89
imp 2588 89
imp 324 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 939 2600
all 2601
s 1879
+ 2603 1
= 2604 350
imp 2605 89
all 2606
imp 2607 89
+ 355 1879
= 127 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
imp 2608 2614
imp 2615 89
imp 343 2616
imp 328 2617
all 2618
all 2619
= 770 311
imp 2621 89
all 2622
imp 2623 89
+ 316 112
= 17 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2624 2630
imp 2631 89
imp 2632 89
imp 2620 2633
imp 2634 89
imp 2635 89
imp 324 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
ind 939
spec 2645 51 1000
spec 379 1 1000
mp 379 2649 2650
intro 2651
mp 2647 2648 2652
s 624
= 169 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 1113
all 2659
all 2660
s 668
* 2662 5
s 2663
= 770 2664
imp 2665 89
all 2666
imp 2667 89
* 1 2664
+ 2669 112
= 17 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2668 2675
imp 2676 89
imp 2677 89
imp 2661 2678
imp 2679 89
imp 2680 89
imp 324 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
* 1 17
spec 2690 2693 1000
* 112 617
s 2695
+ 2696 1
= 2697 2664
imp 2698 89
all 2699
imp 2700 89
+ 2669 2695
= 17 2702
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2701 2707
imp 2708 89
imp 2709 89
imp 2661 2710
imp 2711 89
imp 2712 89
imp 324 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 1262 2721
imp 898 1337
all 2723
all 2724
s 2000
+ 2726 1
= 2727 907
imp 2728 89
all 2729
imp 2730 89
+ 912 2000
= 17 2732
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
imp 2731 2737
imp 2738 89
imp 2739 89
imp 2725 2740
imp 2741 89
imp 2742 89
imp 324 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 1351 2751
all 2752
spec 935 17 1000
spec 2753 5 2754
spec 2722 1 2755
mp 893 2756 1000
mp 932 2694 2757
intro 2758
mp 2692 1000 2759
intro 2760
gen 2761
mp 938 1000 2762
intro 2763
dne 2764
intro 2765
gen 2766
mp 2602 2653 2767
gen 2768
mp 941 2573 2769
intro 2770
* 127 617
s 2772
+ 2773 1
= 2774 2664
imp 2775 89
all 2776
imp 2777 89
+ 2669 2772
= 17 2779
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
imp 2778 2784
imp 2785 89
imp 2786 89
imp 2661 2787
imp 2788 89
imp 2789 89
imp 324 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
s 795
= 169 2799
imp 2800 89
all 2801
imp 2802 89
imp 2803 1337
all 2804
all 2805
* 344 624
s 2807
+ 2808 1
s 894
* 2810 5
s 2811
= 2809 2812
imp 2813 89
all 2814
imp 2815 89
* 1 2812
+ 2817 2807
= 17 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 2816 2823
imp 2824 89
imp 2825 89
imp 2806 2826
imp 2827 89
imp 2828 89
imp 324 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
= 7 494
imp 2838 89
all 2839
imp 2840 89
* 1 494
+ 2842 5
= 617 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2841 2848
imp 2849 89
imp 2850 343
imp 2803 2851
all 2852
all 2853
imp 2854 89
imp 2825 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
s 2654
* 2863 5
s 2864
= 770 2865
imp 2866 89
all 2867
imp 2868 89
* 1 2865
+ 2870 112
= 17 2871
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
imp 2869 2876
imp 2877 89
s 828
= 169 2879
imp 2880 89
all 2881
imp 2882 89
imp 633 343
imp 2883 2884
all 2885
all 2886
imp 2887 89
imp 2878 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
* 17 127
= 828 797
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 794 2902
imp 2903 89
imp 2904 343
imp 788 2905
all 2906
all 2907
imp 2908 89
imp 784 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
all 2917
all 2918
spec 820 5 1000
spec 2919 1 2920
spec 818 228 2921
spec 2896 2897 2922
v n10
* 5 2924
s 2925
+ 2926 1
= 2927 350
imp 2928 89
all 2929
imp 2930 89
+ 355 2925
= 127 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 2931 2937
imp 2938 89
imp 343 2939
imp 2883 2940
all 2941
all 2942
* 617 795
s 2944
+ 2945 1
= 2946 2865
imp 2947 89
all 2948
imp 2949 89
+ 2870 2944
= 17 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
imp 2950 2956
imp 2957 89
imp 2958 89
imp 2943 2959
imp 2960 89
imp 2961 89
imp 324 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
s 2924
= 169 2971
imp 2972 89
all 2973
imp 2974 89
v n11
* 5 2976
s 2977
+ 2978 1
= 2979 350
imp 2980 89
all 2981
imp 2982 89
+ 355 2977
= 127 2984
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 2983 2989
imp 2990 89
imp 343 2991
imp 2975 2992
all 2993
all 2994
* 624 828
s 2996
+ 2997 1
s 2799
* 2999 5
s 3000
= 2998 3001
imp 3002 89
all 3003
imp 3004 89
* 1 3001
+ 3006 2996
= 17 3007
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
imp 3005 3012
imp 3013 89
imp 3014 89
imp 2995 3015
imp 3016 89
imp 3017 89
imp 324 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
= 112 317
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
imp 315 3031
imp 3032 89
= 344 336
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 334 3038
imp 3039 89
= 344 2932
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
imp 2931 3045
imp 3046 89
imp 3040 3047
imp 2883 3048
all 3049
all 3050
= 112 2951
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 2950 3056
imp 3057 89
imp 3058 89
imp 3051 3059
imp 3060 89
imp 3061 89
imp 3033 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
spec 3024 5 1000
spec 3065 1 1000
* 51 112
s 3070
= 309 3071
imp 3072 89
all 3073
imp 3074 89
* 1 3071
+ 3076 51
= 127 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 3075 3082
imp 3083 89
= 216 894
imp 3085 89
all 3086
imp 3087 89
= 216 2654
imp 3089 89
all 3090
imp 3091 89
* 51 127
s 3093
= 7 3094
imp 3095 89
all 3096
imp 3097 89
* 1 3094
+ 3099 5
= 344 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
imp 3098 3105
imp 3106 89
* 51 17
s 3108
= 7 3109
imp 3110 89
all 3111
imp 3112 89
* 1 3109
+ 3114 5
= 112 3115
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 3113 3120
imp 3121 89
imp 3107 3122
imp 3092 3123
spec 2853 0 1000
spec 3124 51 3125
spec 226 344 1000
mp 3088 3126 3127
mp 3084 3128 1000
mp 324 1000 3129
= 5 624
imp 3131 89
= 169 795
imp 3133 89
all 3134
imp 3135 89
* 348 344
s 3137
= 1324 3138
imp 3139 89
all 3140
imp 3141 89
* 1 3138
+ 3143 1322
= 617 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 3142 3149
imp 3150 89
+ 348 1
= 3152 2799
imp 3153 89
all 3154
imp 3155 89
s 228
+ 3157 1
= 3158 2879
imp 3159 89
all 3160
imp 3161 89
* 3157 617
s 3163
= 7 3164
imp 3165 89
all 3166
imp 3167 89
* 1 3164
+ 3169 5
= 624 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
imp 3168 3175
imp 3176 89
* 3157 127
s 3178
= 7 3179
imp 3180 89
all 3181
imp 3182 89
* 1 3179
+ 3184 5
= 344 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 3183 3190
imp 3191 89
imp 3177 3192
imp 3162 3193
imp 804 2850
imp 2975 3195
all 3196
spec 3197 6 1000
spec 3194 2211 3198
= 770 5
imp 3200 89
all 3201
imp 3202 89
= 3158 6
imp 3204 89
all 3205
imp 3206 89
imp 3203 3207
spec 175 6 1000
spec 3208 624 3209
mp 3136 3210 1000
mp 3156 3199 3211
= 770 828
imp 3213 89
all 3214
imp 3215 89
* 228 617
s 3217
= 7 3218
imp 3219 89
all 3220
imp 3221 89
* 1 3218
+ 3223 5
= 624 3224
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 3222 3229
imp 3230 89
= 2927 3164
imp 3232 89
all 3233
imp 3234 89
+ 3169 2925
= 624 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3235 3241
imp 3242 89
imp 3231 3243
imp 3216 3244
= 169 2924
imp 3246 89
all 3247
imp 3248 89
* 348 624
s 3250
= 2979 3251
imp 3252 89
all 3253
imp 3254 89
* 1 3251
+ 3256 2977
= 795 3257
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
imp 3255 3262
imp 3263 89
imp 804 3264
imp 3249 3265
all 3266
spec 3267 5 1000
spec 3245 1 3268
mp 3136 3269 1000
all 3197
s 2976
= 169 3272
imp 3273 89
all 3274
imp 3275 89
imp 3276 838
all 3277
all 3278
= 770 2879
imp 3280 89
all 3281
imp 3282 89
imp 729 3231
imp 3283 3284
imp 3279 3285
v n12
s 3287
= 169 3288
imp 3289 89
all 3290
imp 3291 89
* 168 828
s 3293
= 7 3294
imp 3295 89
all 3296
imp 3297 89
* 1 3294
+ 3299 5
= 2924 3300
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
imp 3298 3305
imp 3306 89
imp 3307 804
imp 3292 3308
all 3309
all 3310
imp 2850 804
imp 2975 3312
imp 3311 3313
all 3314
* 168 2924
s 3316
= 7 3317
imp 3318 89
all 3319
imp 3320 89
* 1 3317
+ 3322 5
= 2976 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 3321 3328
imp 3329 89
imp 3330 837
imp 616 3331
all 3332
all 3333
imp 633 837
imp 845 3335
imp 3334 3336
all 3337
all 3338
* 168 2976
s 3340
= 7 3341
imp 3342 89
all 3343
imp 3344 89
* 1 3341
+ 3346 5
= 3287 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3345 3352
imp 3353 89
= 2924 626
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 623 3359
imp 3360 89
imp 3354 3361
imp 616 3362
all 3363
all 3364
= 795 748
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 746 3370
imp 3371 89
imp 3372 3307
imp 845 3373
imp 3365 3374
all 3375
all 3376
all 3377
* 168 3287
s 3379
= 7 3380
imp 3381 89
all 3382
imp 3383 89
v n13
* 1 3380
+ 3386 5
= 3385 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3384 3392
imp 3393 89
imp 3394 633
imp 616 3395
all 3396
all 3397
imp 852 3330
imp 845 3399
imp 3398 3400
all 3401
all 3402
all 3403
all 3404
v n14
= 3406 830
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 827 3411
imp 3412 89
imp 3413 633
imp 616 3414
all 3415
all 3416
= 3287 626
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 623 3422
imp 3423 89
imp 852 3424
imp 845 3425
imp 3417 3426
all 3427
all 3428
all 3429
all 3430
all 3431
spec 861 344 1000
spec 3432 127 3433
spec 3405 112 3434
spec 3378 17 3435
spec 3339 2654 3436
spec 3315 5 3437
spec 3286 1 3438
mp 3271 3439 1000
mp 2803 3440 1000
mp 343 3441 1000
mp 2850 3270 3442
mp 3151 3212 3443
intro 3444
= 25 795
imp 3446 89
all 3447
imp 3448 89
= 17 1
imp 3450 89
imp 3451 3203
imp 121 3452
spec 210 5 1000
spec 3453 624 3454
= 770 6
imp 3456 89
all 3457
imp 3458 89
imp 3459 121
spec 403 5 1000
spec 3460 624 3461
mp 2803 3462 1000
mp 3449 3455 3463
mp 3132 3464 1000
mp 3136 3445 3465
mp 1336 1000 3466
intro 3467
* 17 2924
s 3469
+ 3470 1
s 6
* 3472 127
s 3473
= 3471 3474
imp 3475 89
all 3476
imp 3477 89
* 1 3474
+ 3479 3469
= 344 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
imp 3478 3485
imp 3486 89
subst 1771 5 624 1000 1773
s 2879
* 3489 127
s 3490
= 2927 3491
imp 3492 89
all 3493
imp 3494 89
* 1 3491
+ 3496 2925
= 344 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3495 3502
imp 3503 89
* 2799 112
s 3505
= 7 3506
imp 3507 89
all 3508
imp 3509 89
* 1 3506
+ 3511 5
= 127 3512
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 3510 3517
imp 3518 89
+ 2654 1
= 3520 3506
imp 3521 89
all 3522
imp 3523 89
+ 3511 624
= 127 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 3524 3530
imp 3531 89
+ 2799 1
* 2879 127
s 3534
= 3533 3535
imp 3536 89
all 3537
imp 3538 89
* 1 3535
+ 3540 795
= 344 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3539 3546
imp 3547 89
= 7 3535
imp 3549 89
all 3550
imp 3551 89
+ 3540 5
= 344 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3552 3558
imp 3559 89
= 624 1
imp 3560 3561
imp 3548 3562
* 2971 344
s 3564
= 169 3565
imp 3566 89
all 3567
imp 3568 89
* 1 3565
+ 3570 17
= 617 3571
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 3569 3576
imp 3577 89
= 7 3565
imp 3579 89
all 3580
imp 3581 89
+ 3570 5
= 617 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3582 3588
imp 3589 89
imp 3590 104
imp 3578 3591
all 3592
= 169 3218
imp 3594 89
all 3595
imp 3596 89
+ 3223 17
= 624 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3597 3603
imp 3604 89
imp 3231 104
imp 3605 3606
all 3607
all 3608
= 795 571
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 569 3614
imp 3615 89
= 795 722
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 721 3621
imp 3622 89
imp 3623 104
imp 3616 3624
all 3625
all 3626
all 3627
spec 735 112 1000
spec 3628 17 3629
spec 3609 624 3630
spec 3593 617 3631
spec 3563 1 3632
* 2799 344
s 3634
= 3520 3635
imp 3636 89
all 3637
imp 3638 89
* 1 3635
+ 3640 624
= 617 3641
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 3639 3646
imp 3647 89
= 3533 2799
imp 3649 89
all 3650
imp 3651 89
+ 2879 1
= 3653 2879
imp 3654 89
all 3655
imp 3656 89
* 2879 617
s 3658
= 7 3659
imp 3660 89
all 3661
imp 3662 89
* 1 3659
+ 3664 5
= 624 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 3663 3670
imp 3671 89
imp 3672 3560
imp 3657 3673
spec 3197 624 1000
spec 3674 617 3675
spec 92 2654 1000
mp 3652 3676 3677
mp 3648 3678 1000
mp 3532 3633 3679
= 169 534
imp 3681 89
all 3682
imp 3683 89
* 1 534
+ 3685 17
= 344 3686
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
imp 3684 3691
imp 3692 89
subst 3693 5 624 1000 1000
mp 3519 3680 3694
subst 3504 617 1 3695 1000
subst 3487 624 5 3488 3696
mp 1336 1000 3697
intro 3698
mp 3132 3468 3699
intro 3700
dne 3701
intro 3702
intro 3703
gen 3704
gen 3705
mp 2806 1000 3706
mp 2825 3707 1000
intro 3708
mp 2828 3130 3709
intro 3710
mp 2831 3069 3711
intro 3712
mp 3067 3068 3713
intro 3714
intro 3715
mp 2854 1000 1000
intro 3717
intro 3718
mp 2856 1000 3719
intro 3720
dne 3721
mp 2854 3716 3722
intro 3723
mp 2825 1000 1000
intro 3725
intro 3726
mp 2856 1000 3727
intro 3728
dne 3729
mp 2825 3724 3730
intro 3731
mp 2857 3732 1000
mp 3026 1000 3733
intro 3734
gen 3735
mp 2859 1000 3736
intro 3737
dne 3738
mp 2970 1000 3739
intro 3740
gen 3741
mp 2862 2923 3742
intro 3743
dne 3744
intro 3745
mp 784 1000 1000
intro 3747
intro 3748
mp 883 1000 3749
intro 3750
dne 3751
mp 784 3746 3752
intro 3753
mp 881 1000 1000
intro 3755
intro 3756
mp 883 1000 3757
intro 3758
dne 3759
mp 881 3754 3760
intro 3761
mp 884 1000 1000
intro 3763
intro 3764
mp 886 1000 3765
intro 3766
dne 3767
mp 884 3762 3768
intro 3769
mp 324 1000 1000
intro 3771
intro 3772
mp 886 1000 3773
intro 3774
dne 3775
mp 324 3770 3776
intro 3777
mp 887 3778 1000
mp 2837 1000 3779
intro 3780
gen 3781
mp 889 1000 3782
intro 3783
dne 3784
mp 2798 1000 3785
intro 3786
gen 3787
mp 892 1000 3788
intro 3789
dne 3790
intro 3791
gen 3792
gen 3793
gen 3794
mp 936 2771 3795
intro 3796
* 228 624
s 3798
= 7 3799
imp 3800 89
all 3801
imp 3802 89
* 1 3799
+ 3804 5
= 795 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3803 3810
imp 3811 89
imp 3812 89
all 3813
imp 837 89
all 3815
imp 3816 89
= 2924 336
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 334 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
all 3827
spec 452 617 1000
spec 3828 344 3829
spec 3817 5 3830
= 169 3799
imp 3832 89
all 3833
imp 3834 89
+ 3804 17
= 795 3836
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
imp 3835 3841
imp 3842 89
* 666 795
s 3844
= 7 3845
imp 3846 89
all 3847
imp 3848 89
* 1 3845
+ 3850 5
= 828 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 3849 3856
imp 3857 89
= 169 497
imp 3859 89
all 3860
imp 3861 89
* 1 497
+ 3863 17
= 617 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3862 3869
imp 3870 89
= 7 497
imp 3872 89
all 3873
imp 3874 89
+ 3863 5
= 617 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3875 3881
imp 3882 89
* 666 617
s 3884
= 169 3885
imp 3886 89
all 3887
imp 3888 89
* 1 3885
+ 3890 17
= 624 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3889 3896
imp 3897 89
= 7 3885
imp 3899 89
all 3900
imp 3901 89
+ 3890 5
= 624 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3902 3908
imp 3909 89
imp 3910 104
imp 3898 3911
* 668 624
s 3913
= 169 3914
imp 3915 89
all 3916
imp 3917 89
* 1 3914
+ 3919 17
= 795 3920
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
imp 3918 3925
imp 3926 89
= 7 3914
imp 3928 89
all 3929
imp 3930 89
+ 3919 5
= 795 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 3931 3937
imp 3938 89
imp 3939 104
imp 3927 3940
all 3941
* 228 795
s 3943
= 169 3944
imp 3945 89
all 3946
imp 3947 89
* 1 3944
+ 3949 17
= 828 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 3948 3955
imp 3956 89
= 7 3944
imp 3958 89
all 3959
imp 3960 89
+ 3949 5
= 828 3962
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 3961 3967
imp 3968 89
imp 3969 104
imp 3957 3970
all 3971
all 3972
= 2924 571
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 569 3978
imp 3979 89
= 2924 722
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 721 3985
imp 3986 89
imp 3987 104
imp 3980 3988
all 3989
all 3990
all 3991
spec 735 344 1000
spec 3992 127 3993
spec 3973 17 3994
spec 3942 1 3995
spec 3912 5 3996
= 770 127
imp 3998 89
all 3999
imp 4000 89
= 667 344
imp 4002 89
all 4003
imp 4004 89
imp 3858 3910
imp 4005 4006
imp 788 3308
all 4008
spec 4009 17 1000
spec 4007 1 4010
mp 4001 4011 1000
mp 3812 4012 1000
mp 3883 3997 4013
mp 3871 4014 1000
subst 3858 1 5 4015 1000
mp 3843 1000 4016
intro 4017
gen 4018
mp 3814 3831 4019
intro 4020
dne 4021
intro 4022
intro 4023
intro 4024
gen 4025
gen 4026
gen 4027
gen 4028
gen 4029
gen 4030
gen 4031
mp 862 3797 4032
intro 4033
imp 477 419
imp 220 4035
all 4036
+ 344 17
+ 4038 1
= 4039 5
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 4037 4044
imp 4045 89
imp 4046 89
imp 220 4047
imp 4048 89
imp 4049 89
all 4050
+ 617 112
+ 4052 1
= 4053 5
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 422 4058
imp 4059 89
imp 4060 89
imp 220 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
spec 432 113 1000
spec 4066 5 4067
= 667 1237
imp 4069 89
all 4070
imp 4071 89
+ 1242 127
= 17 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4072 4078
imp 4079 89
imp 837 343
imp 1232 4081
all 4082
all 4083
imp 4084 89
imp 4080 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 804 755
imp 788 4094
all 4095
all 4096
imp 4097 89
all 4098
= 1989 5
imp 4100 89
all 4101
imp 4102 89
= 8 344
imp 4104 89
all 4105
imp 4106 89
imp 4107 419
imp 220 4108
all 4109
= 2191 5
imp 4111 89
all 4112
imp 4113 89
imp 837 755
imp 1232 4115
all 4116
all 4117
imp 4118 89
all 4119
imp 4120 89
imp 4114 4121
imp 4110 4122
imp 220 4123
= 2437 5
imp 4125 89
all 4126
imp 4127 89
imp 3307 755
imp 616 4129
all 4130
all 4131
imp 4132 89
all 4133
imp 4134 89
imp 4128 4135
imp 422 4136
imp 220 4137
all 4138
= 2492 5
imp 4140 89
all 4141
imp 4142 89
= 2976 626
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 623 4148
imp 4149 89
imp 4150 755
imp 616 4151
all 4152
all 4153
imp 4154 89
all 4155
imp 4156 89
imp 4143 4157
imp 422 4158
imp 220 4159
all 4160
all 4161
spec 768 127 1000
spec 4162 112 4163
spec 4139 17 4164
spec 4124 1 4165
mp 220 4166 1000
mp 4037 4167 1000
= 1989 4038
imp 4169 89
all 4170
imp 4171 89
= 2191 4052
imp 4173 89
all 4174
imp 4175 89
imp 4057 4114
imp 4176 4177
= 2437 17
imp 4179 89
all 4180
imp 4181 89
imp 108 4128
imp 4182 4183
all 4184
spec 125 127 1000
spec 4185 1907 4186
spec 4178 1 4187
= 1907 1907
spec 4170 5 1000
refl 1907
law 4191
mp 4189 4190 4192
intro 4193
mp 4172 4188 4194
mp 4043 4195 1000
mp 4103 4168 4196
+ 668 1
* 894 5
s 4199
= 4198 4200
imp 4201 89
all 4202
imp 4203 89
* 1 4200
+ 4205 344
= 17 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 4204 4211
imp 4212 89
imp 3307 343
imp 3136 4214
all 4215
all 4216
imp 4217 89
imp 4213 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
* 668 112
s 4227
= 667 4228
imp 4229 89
all 4230
imp 4231 89
* 1 4228
+ 4233 127
= 5 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 4232 4239
imp 4240 89
= 127 2843
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 2841 4246
imp 4247 89
= 112 2843
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 2841 4253
imp 4254 89
imp 4248 4255
imp 1232 4256
all 4257
all 4258
imp 4259 89
imp 4241 4260
imp 4261 89
imp 4262 89
all 4263
imp 4107 529
imp 220 4265
all 4266
= 8 617
imp 4268 89
all 4269
imp 4270 89
imp 4271 602
imp 220 4272
all 4273
* 894 127
s 4275
= 169 4276
imp 4277 89
all 4278
imp 4279 89
* 1 4276
+ 4281 17
= 5 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4280 4287
imp 4288 89
= 344 626
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
imp 623 4294
imp 4295 89
imp 4296 640
imp 3136 4297
all 4298
all 4299
imp 4300 89
imp 4289 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 415 4306
imp 4274 4307
imp 271 4308
imp 415 481
imp 220 4310
all 4311
= 5 3864
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
imp 3862 4317
imp 4318 89
= 617 797
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
imp 794 4324
imp 4325 89
= 112 797
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
imp 794 4331
imp 4332 89
imp 4326 4333
imp 616 4334
all 4335
all 4336
imp 4337 89
imp 4319 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 477 4343
imp 4312 4344
imp 473 4345
all 4346
spec 656 1 1000
spec 655 5 4348
spec 4347 112 4349
spec 4309 17 4350
mp 298 4351 1000
mp 4267 4352 1000
= 4053 17
imp 4354 89
all 4355
imp 4356 89
= 113 4052
imp 4358 89
all 4359
imp 4360 89
+ 624 127
= 128 4362
imp 4363 89
all 4364
imp 4365 89
+ 4362 1
= 4367 5
imp 4368 89
all 4369
imp 4370 89
imp 4371 740
imp 4366 4372
= 1989 17
imp 4374 89
all 4375
imp 4376 89
imp 108 4103
imp 4377 4378
all 4379
spec 125 17 1000
spec 4380 4038 4381
spec 4373 5 4382
+ 17 344
= 4384 4038
spec 4359 344 1000
spec 2237 344 2238
mp 4385 4386 4387
intro 4388
mp 4361 4383 4389
mp 4357 4390 1000
mp 117 4353 4391
+ 894 1
* 2654 5
s 4394
= 4393 4395
imp 4396 89
all 4397
imp 4398 89
* 1 4395
+ 4400 617
= 17 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 4399 4406
imp 4407 89
= 169 828
imp 4409 89
all 4410
imp 4411 89
imp 3330 343
imp 4412 4413
all 4414
all 4415
imp 4416 89
imp 4408 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
spec 4423 1 1000
imp 837 4255
imp 1232 4427
all 4428
all 4429
imp 4430 89
imp 4241 4431
imp 4432 89
spec 4221 17 1000
mp 4241 1000 1000
= 770 795
imp 4436 89
all 4437
imp 4438 89
= 344 3224
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
imp 3222 4444
imp 4445 89
= 127 3224
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 3222 4451
imp 4452 89
imp 4446 4453
imp 4439 4454
= 344 797
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 794 4460
imp 4461 89
imp 4326 4462
imp 4412 4463
all 4464
spec 4465 5 1000
spec 4455 1 4466
mp 1232 4467 1000
* 228 828
s 4469
= 7 4470
imp 4471 89
all 4472
imp 4473 89
* 1 4470
+ 4475 5
= 2924 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 4474 4481
imp 4482 89
imp 4483 4446
imp 4439 4484
imp 3330 4326
imp 4412 4486
all 4487
spec 4488 5 1000
spec 4485 1 4489
mp 1232 4490 1000
mp 837 4491 1000
mp 4248 4468 4492
intro 4493
intro 4494
gen 4495
gen 4496
mp 4430 4435 4497
intro 4498
mp 4433 4434 4499
intro 4500
mp 4223 4426 4501
intro 4502
intro 4503
mp 4259 1000 1000
intro 4505
intro 4506
mp 4261 1000 4507
intro 4508
dne 4509
mp 4259 4504 4510
intro 4511
intro 4435
intro 4513
mp 4261 1000 4514
intro 4515
dne 4516
mp 4241 4512 4517
intro 4518
mp 4262 4519 1000
mp 4425 1000 4520
intro 4521
gen 4522
mp 4264 4392 4523
intro 4524
dne 4525
mp 4226 1000 4526
intro 4527
gen 4528
mp 4099 4197 4529
intro 4530
dne 4531
intro 4532
mp 4043 1000 1000
intro 4534
intro 4535
mp 4045 1000 4536
intro 4537
dne 4538
mp 4043 4533 4539
intro 4540
mp 4037 1000 1000
intro 4542
intro 4543
mp 4045 1000 4544
intro 4545
dne 4546
mp 4037 4541 4547
intro 4548
mp 4046 1000 1000
intro 4550
intro 4551
mp 4048 1000 4552
intro 4553
dne 4554
mp 4046 4549 4555
intro 4556
mp 220 1000 1000
intro 4558
intro 4559
mp 4048 1000 4560
intro 4561
dne 4562
mp 220 4557 4563
intro 4564
mp 4049 4565 1000
mp 4093 1000 4566
intro 4567
gen 4568
mp 4051 4068 4569
intro 4570
dne 4571
gen 4572
gen 4573
gen 4574
gen 4575
mp 821 4034 4576
intro 4577
= 169 127
imp 4579 89
all 4580
imp 4581 89
imp 804 4255
imp 4582 4583
all 4584
all 4585
imp 4586 89
all 4587
imp 4588 89
imp 415 4589
all 4590
= 25 17
imp 4592 89
all 4593
imp 4594 89
spec 4590 5 1000
spec 92 5 1000
mp 4595 4596 4597
intro 4598
= 169 666
imp 4600 89
all 4601
imp 4602 89
imp 4603 4583
all 4604
all 4605
imp 4606 89
all 4607
imp 4608 89
imp 250 4609
imp 4590 4610
all 4611
= 2 17
imp 4613 89
all 4614
imp 4615 89
imp 328 756
all 4617
all 4618
imp 4619 89
all 4620
imp 4621 89
imp 4616 4622
ind 4590
= 0 336
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
imp 334 4629
imp 4630 89
imp 2850 4631
imp 328 4632
all 4633
all 4634
spec 4620 0 1000
= 169 17
imp 4637 89
all 4638
imp 4639 89
spec 181 5 1000
= 770 0
imp 4642 89
all 4643
imp 4644 89
imp 97 3203
imp 4645 4646
= 667 17
imp 4648 89
all 4649
imp 4650 89
= 667 5
imp 4652 89
all 4653
imp 4654 89
imp 108 4655
imp 4651 4656
all 4657
spec 125 6 1000
spec 4658 0 4659
spec 4647 5 4660
mp 328 4661 1000
spec 97 5 1000
mp 4616 4662 4663
mp 4640 4641 4664
intro 4665
dne 4666
intro 4667
intro 4668
gen 4669
gen 4670
mp 4635 4636 4671
intro 4672
intro 4673
mp 4623 4624 4674
mp 415 1000 1000
= 169 668
imp 4677 89
all 4678
imp 4679 89
imp 837 640
imp 4680 4681
all 4682
all 4683
imp 4684 89
all 4685
imp 4686 89
imp 3231 89
all 4688
imp 804 89
all 4690
imp 4691 89
= 828 336
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
imp 334 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
all 4702
spec 452 344 1000
spec 4703 127 4704
spec 4692 5 4705
imp 3307 4333
imp 898 4707
all 4708
all 4709
imp 4710 89
all 4711
imp 4712 89
* 666 344
s 4714
= 169 4715
imp 4716 89
all 4717
imp 4718 89
* 1 4715
+ 4720 17
= 5 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 4719 4726
imp 4727 89
imp 4462 4333
imp 788 4729
all 4730
all 4731
imp 4732 89
imp 4728 4733
imp 4734 89
imp 4735 89
all 4736
imp 4107 1206
imp 220 4738
all 4739
* 668 617
s 4741
= 169 4742
imp 4743 89
all 4744
imp 4745 89
* 1 4742
+ 4747 17
= 5 4748
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 4746 4753
imp 4754 89
= 617 830
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
imp 827 4760
imp 4761 89
= 112 830
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
imp 827 4767
imp 4768 89
imp 4762 4769
imp 1232 4770
all 4771
all 4772
imp 4773 89
imp 4755 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4107 4779
imp 4740 4780
imp 1489 4781
imp 415 1302
imp 220 4783
all 4784
= 5 3836
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 3835 4790
imp 4791 89
= 624 3300
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 3298 4797
imp 4798 89
= 112 3300
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
imp 3298 4804
imp 4805 89
imp 4799 4806
imp 616 4807
all 4808
all 4809
imp 4810 89
imp 4792 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4271 4816
imp 4785 4817
imp 1493 4818
all 4819
= 795 626
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 623 4825
imp 4826 89
imp 4827 640
imp 616 4828
all 4829
all 4830
imp 4831 89
imp 612 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 415 4837
imp 605 4838
imp 271 4839
all 4840
all 4841
spec 656 5 1000
spec 4842 112 4843
spec 4820 17 4844
spec 4782 1 4845
mp 473 4846 1000
= 8 624
imp 4848 89
all 4849
imp 4850 89
imp 4851 1206
imp 220 4852
spec 4853 1 1000
mp 220 4854 1000
= 128 617
imp 4856 89
all 4857
imp 4858 89
= 25 344
imp 4860 89
all 4861
imp 4862 89
imp 4103 108
imp 4863 4864
spec 125 1 1000
spec 124 112 4866
spec 4865 344 4867
mp 477 4868 1000
mp 4859 4869 1000
mp 4271 4855 4870
intro 4871
intro 4872
gen 4873
mp 484 4847 4874
= 2437 127
imp 4876 89
all 4877
imp 4878 89
imp 4143 108
imp 3449 4880
spec 124 617 4866
spec 4881 112 4882
* 666 624
s 4884
= 7 4885
imp 4886 89
all 4887
imp 4888 89
* 1 4885
+ 4890 5
= 795 4891
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
imp 4889 4896
imp 4897 89
= 8 795
imp 4899 89
all 4900
imp 4901 89
imp 4898 4902
= 8 828
imp 4904 89
all 4905
imp 4906 89
imp 837 4907
all 4908
= 8 2924
imp 4910 89
all 4911
imp 4912 89
imp 3824 4913
all 4914
all 4915
spec 661 617 1000
spec 4916 344 4917
spec 4909 17 4918
spec 4903 1 4919
mp 3231 4920 1000
mp 4851 4883 4921
mp 4879 4922 1000
mp 477 4875 4923
imp 3330 4769
imp 2658 4925
all 4926
all 4927
imp 4928 89
all 4929
imp 4930 89
spec 4929 1 1000
= 5 344
imp 4933 89
= 770 624
imp 4935 89
all 4936
imp 4937 89
= 617 3962
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 3961 4943
imp 4944 89
= 127 3962
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 3961 4950
imp 4951 89
imp 4945 4952
imp 4938 4953
= 344 3300
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
imp 3298 4959
imp 4960 89
imp 4799 4961
imp 3136 4962
all 4963
spec 4964 5 1000
spec 4954 1 4965
mp 788 4966 1000
* 228 2924
s 4968
= 7 4969
imp 4970 89
all 4971
imp 4972 89
* 1 4969
+ 4974 5
= 2976 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 4973 4980
imp 4981 89
imp 4982 4945
imp 4938 4983
imp 3354 4799
imp 3136 4985
all 4986
spec 4987 5 1000
spec 4984 1 4988
mp 788 4989 1000
mp 3307 4990 1000
mp 4462 4967 4991
intro 4992
= 25 617
imp 4994 89
all 4995
imp 4996 89
spec 3453 344 3454
spec 3460 344 3461
mp 898 4999 1000
mp 4997 4998 5000
mp 4934 5001 1000
mp 788 4993 5002
mp 4333 1000 5003
intro 5004
* 6 795
s 5006
= 169 5007
imp 5008 89
all 5009
imp 5010 89
* 1 5007
+ 5012 17
= 127 5013
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 5011 5018
imp 5019 89
subst 1771 5 344 1000 1773
* 894 828
s 5022
= 7 5023
imp 5024 89
all 5025
imp 5026 89
* 1 5023
+ 5028 5
= 2924 5029
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
imp 5027 5034
imp 5035 89
* 2654 795
s 5037
= 7 5038
imp 5039 89
all 5040
imp 5041 89
* 1 5038
+ 5043 5
= 127 5044
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
imp 5042 5049
imp 5050 89
= 667 5023
imp 5052 89
all 5053
imp 5054 89
+ 5028 127
= 2924 5056
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 5055 5061
imp 5062 89
* 2654 2924
s 5064
= 4198 5065
imp 5066 89
all 5067
imp 5068 89
* 1 5065
+ 5070 344
= 2976 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
imp 5069 5076
imp 5077 89
= 7 5065
imp 5079 89
all 5080
imp 5081 89
+ 5070 5
= 2976 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5082 5088
imp 5089 89
= 127 1
imp 5090 5091
imp 5078 5092
* 2799 2976
s 5094
= 169 5095
imp 5096 89
all 5097
imp 5098 89
* 1 5095
+ 5100 17
= 3287 5101
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
imp 5099 5106
imp 5107 89
= 7 5095
imp 5109 89
all 5110
imp 5111 89
+ 5100 5
= 3287 5113
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
imp 5112 5118
imp 5119 89
imp 5120 104
imp 5108 5121
all 5122
* 228 3287
s 5124
= 169 5125
imp 5126 89
all 5127
imp 5128 89
* 1 5125
+ 5130 17
= 3385 5131
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
imp 5129 5136
imp 5137 89
= 7 5125
imp 5139 89
all 5140
imp 5141 89
+ 5130 5
= 3385 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 5142 5148
imp 5149 89
imp 5150 104
imp 5138 5151
all 5152
all 5153
= 3406 571
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 569 5159
imp 5160 89
= 3406 722
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
imp 721 5166
imp 5167 89
imp 5168 104
imp 5161 5169
all 5170
all 5171
all 5172
spec 735 828 1000
spec 5173 795 5174
spec 5154 344 5175
spec 5123 112 5176
spec 5093 1 5177
mp 5063 5178 1000
mp 5036 5179 1000
subst 5051 112 1 5180 1000
intro 5181
* 6 2924
s 5183
= 169 5184
imp 5185 89
all 5186
imp 5187 89
* 1 5184
+ 5189 17
= 2976 5190
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
imp 5188 5195
imp 5196 89
refl 344
law 5198
subst 1303 344 5 5021 5199
subst 5197 5 344 5200 1000
mp 5036 5182 5201
subst 5020 344 5 5021 5202
mp 4333 1000 5203
intro 5204
mp 4934 5005 5205
intro 5206
dne 5207
intro 5208
intro 5209
gen 5210
gen 5211
mp 4710 4932 5212
intro 5213
intro 5214
mp 4732 1000 1000
intro 5216
intro 5217
mp 4734 1000 5218
intro 5219
dne 5220
mp 4732 5215 5221
intro 5222
mp 4728 1000 1000
intro 5224
intro 5225
mp 4734 1000 5226
intro 5227
dne 5228
mp 4728 5223 5229
intro 5230
mp 4735 5231 1000
mp 4931 1000 5232
intro 5233
gen 5234
mp 4737 4924 5235
intro 5236
dne 5237
mp 4713 1000 5238
intro 5239
gen 5240
mp 4689 4706 5241
intro 5242
dne 5243
mp 4687 1000 5244
intro 5245
gen 5246
mp 4588 4676 5247
intro 5248
dne 5249
intro 5250
= 25 168
imp 5252 89
all 5253
imp 5254 89
imp 186 108
imp 5255 5256
spec 124 193 4866
spec 5257 17 5258
spec 102 1 1000
mp 102 5259 5260
mp 250 5261 1000
mp 415 5251 5262
intro 5263
intro 5264
gen 5265
mp 4612 4675 5266
mp 4591 4599 5267
intro 5268
intro 5269
intro 5270
gen 5271
gen 5272
gen 5273
gen 5274
mp 769 4578 5275
intro 5276
+ 579 5
= 5278 344
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 721 5283
imp 5284 89
+ 579 17
= 5286 344
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 569 5291
imp 5292 89
= 770 4715
imp 5294 89
all 5295
imp 5296 89
* 4715 1
+ 5298 112
= 5299 617
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
imp 5297 5304
imp 5305 89
= 7 4715
imp 5307 89
all 5308
imp 5309 89
+ 5298 5
= 5311 617
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
imp 5310 5316
imp 5317 89
imp 5318 3450
imp 5306 5319
* 4742 1
+ 5321 17
= 5322 624
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
imp 4746 5327
imp 5328 89
= 7 4742
imp 5330 89
all 5331
imp 5332 89
+ 5321 5
= 5334 624
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
imp 5333 5339
imp 5340 89
imp 5341 104
imp 5329 5342
all 5343
= 692 795
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
imp 691 5349
imp 5350 89
= 234 795
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 232 5356
imp 5357 89
imp 5358 104
imp 5351 5359
all 5360
all 5361
spec 711 127 1000
spec 5362 329 5363
spec 5344 5 5364
spec 5320 1 5365
+ 4720 5
= 617 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 5310 5372
imp 5373 89
imp 5374 5318
* 619 1
+ 5376 5
= 5377 624
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
imp 623 5382
imp 5383 89
imp 633 5384
all 5385
= 795 336
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
imp 334 5391
imp 5392 89
= 435 795
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 334 5398
imp 5399 89
imp 5393 5400
all 5401
all 5402
spec 716 127 1000
spec 5403 112 5404
spec 5386 17 5405
spec 5375 5 5406
mp 578 5407 1000
mp 5293 5366 5408
spec 5375 1 5406
mp 729 5410 1000
mp 5285 5409 5411
intro 5412
intro 5413
gen 5414
gen 5415
gen 5416
gen 5417
gen 5418
mp 736 5277 5419
intro 5420
mp 334 1000 1000
intro 5422
intro 5423
mp 342 1000 5424
intro 5425
dne 5426
mp 334 1000 5427
mp 340 1000 1000
intro 5429
intro 5430
mp 342 1000 5431
intro 5432
dne 5433
spec 5288 1 1000
* 537 5
+ 5436 17
= 5437 1
refl 127
law 5439
subst 1207 127 336 1000 5440
= 5437 42
= 579 570
spec 66 330 1000
spec 5443 1 5444
refl 435
law 5446
subst 5442 434 335 5445 5447
subst 5438 336 127 5441 5448
mp 436 5435 5449
intro 5450
mp 5290 1000 5451
intro 5452
gen 5453
mp 339 5434 5454
intro 5455
dne 5456
mp 439 5428 5457
intro 5458
intro 5459
gen 5460
gen 5461
gen 5462
gen 5463
mp 717 5421 5464
intro 5465
imp 678 89
all 5467
= 112 17
+ 673 17
= 674 5470
= 1719 1958
= 127 112
imp 5472 5473
= 1990 13
= 344 5
imp 5475 5476
all 5477
spec 46 112 1000
spec 5478 17 5479
spec 5474 673 5480
* 668 17
+ 5482 127
= 5483 1
= 617 1
* 668 1
+ 5486 112
+ 5482 112
= 5487 5488
imp 415 3450
imp 121 5490
spec 214 5 1000
spec 5491 1 5492
= 770 668
imp 5494 89
all 5495
imp 5496 89
= 667 894
imp 5498 89
all 5499
imp 5500 89
+ 1236 112
= 5502 617
+ 5486 127
= 5504 617
imp 5505 204
imp 5503 5506
imp 5501 5507
= 4198 2654
imp 5509 89
all 5510
imp 5511 89
+ 4199 127
= 5513 624
* 894 1
+ 5515 344
= 5516 624
imp 5517 204
imp 5514 5518
imp 5512 5519
all 5520
= 4393 2799
imp 5522 89
all 5523
imp 5524 89
+ 4394 344
= 5526 795
* 2654 1
+ 5528 17
= 5529 795
imp 5530 204
imp 5527 5531
imp 5525 5532
all 5533
all 5534
= 667 2879
imp 5536 89
all 5537
imp 5538 89
* 2799 5
+ 5540 112
= 5541 828
* 2799 1
+ 5543 17
= 5544 828
imp 5545 204
imp 5542 5546
imp 5539 5547
all 5548
all 5549
all 5550
= 674 2924
= 677 2924
imp 5553 204
imp 5552 5554
imp 672 5555
all 5556
all 5557
all 5558
all 5559
spec 686 344 1000
spec 5560 127 5561
spec 5551 17 5562
spec 5535 112 5563
spec 5521 1 5564
spec 5508 5 5565
mp 5497 5566 1000
mp 678 5567 1000
mp 675 5568 1000
mp 108 5493 5569
= 4198 894
imp 5571 89
all 5572
imp 5573 89
= 5483 617
= 5487 617
imp 5576 415
imp 5575 5577
imp 5574 5578
= 4393 2654
imp 5580 89
all 5581
imp 5582 89
+ 4199 344
= 5584 624
+ 5515 127
= 5586 624
imp 5587 204
imp 5585 5588
imp 5583 5589
all 5590
= 3520 2799
imp 5592 89
all 5593
imp 5594 89
+ 4394 617
= 5596 795
imp 5597 5531
imp 5595 5598
all 5599
all 5600
spec 5551 112 5562
spec 5601 17 5602
spec 5591 5 5603
spec 5579 1 5604
mp 672 5605 1000
mp 675 5606 1000
mp 678 5607 1000
mp 204 5570 5608
subst 1771 5 1 5609 1773
refl 1
law 5611
subst 1030 1 5 5610 5612
refl 5470
law 5614
subst 5489 5 1 5613 5615
= 1 5502
refl 677
law 5618
subst 5617 677 344 1000 5619
subst 5485 677 5470 5616 5620
subst 5484 344 5470 5621 1000
mp 5471 5481 5622
mp 5469 1000 5623
intro 5624
gen 5625
mp 5468 1000 5626
intro 5627
dne 5628
mp 37 1000 5629
intro 5630
gen 5631
mp 695 1000 5632
intro 5633
dne 5634
intro 5635
mp 703 1000 1000
intro 5637
intro 5638
mp 705 1000 5639
intro 5640
dne 5641
mp 703 5636 5642
intro 5643
mp 232 1000 1000
intro 5645
intro 5646
mp 705 1000 5647
intro 5648
dne 5649
mp 232 5644 5650
intro 5651
mp 706 5652 1000
intro 5653
mp 696 1000 1000
intro 5655
intro 5656
mp 698 1000 5657
intro 5658
dne 5659
mp 696 5654 5660
intro 5661
mp 691 1000 1000
intro 5663
intro 5664
mp 698 1000 5665
intro 5666
dne 5667
mp 691 5662 5668
intro 5669
mp 699 5670 1000
intro 5671
intro 5672
gen 5673
gen 5674
gen 5675
gen 5676
mp 712 5466 5677
intro 5678
s 5483
+ 5680 1
= 5681 5483
imp 5682 89
all 5683
imp 5684 89
spec 181 674 1000
+ 5502 1
= 5687 5483
imp 5688 89
all 5689
imp 5690 89
= 5681 5502
imp 5692 89
all 5693
imp 5694 89
* 894 112
+ 5696 344
s 5697
+ 5698 1
* 894 17
+ 5700 127
= 5699 5701
imp 5702 89
all 5703
imp 5704 89
+ 5701 1
= 5706 5
imp 5707 89
all 5708
imp 5709 89
= 5699 5
imp 5711 89
all 5712
imp 5713 89
imp 5710 5714
imp 5705 5715
* 2654 127
+ 5717 617
s 5718
+ 5719 1
= 5720 17
imp 5721 89
all 5722
imp 5723 89
= 5720 5
imp 5725 89
all 5726
imp 5727 89
imp 108 5728
imp 5724 5729
all 5730
s 674
spec 125 5732 1000
spec 5731 677 5733
spec 5716 674 5734
+ 5482 668
+ 5736 1
= 5737 5502
imp 5738 89
all 5739
imp 5740 89
= 5681 5736
imp 5742 89
all 5743
imp 5744 89
+ 5696 894
= 5699 5746
imp 5747 89
all 5748
imp 5749 89
+ 5746 1
= 5751 5
imp 5752 89
all 5753
imp 5754 89
imp 5755 5714
imp 5750 5756
+ 673 666
spec 5731 5758 5733
spec 5757 677 5759
+ 5482 666
+ 5761 1
= 5762 5736
imp 5763 89
all 5764
imp 5765 89
= 5681 5761
imp 5767 89
all 5768
imp 5769 89
+ 5696 668
= 5699 5771
imp 5772 89
all 5773
imp 5774 89
+ 5771 1
= 5776 5
imp 5777 89
all 5778
imp 5779 89
imp 5780 5714
imp 5775 5781
+ 673 228
spec 5731 5783 5733
spec 5782 5758 5784
= 5732 5783
= 5680 1
imp 5787 5714
spec 110 5732 1000
spec 5788 5783 5789
= 1 5761
addS 673 112
law 5792
refl 5783
law 5794
subst 5791 5783 5732 5793 5795
mp 5786 5790 5796
mp 5770 5785 5797
+ 5482 1
= 5799 5482
imp 5800 89
all 5801
imp 5802 89
+ 5696 1
= 5804 5696
imp 5805 89
all 5806
imp 5807 89
= 4198 5
imp 5809 89
all 5810
imp 5811 89
+ 5696 5
= 5776 5813
imp 5814 89
all 5815
imp 5816 89
imp 5812 5817
imp 5808 5818
+ 5717 1
= 5820 5717
imp 5821 89
all 5822
imp 5823 89
+ 5717 17
+ 5825 1
+ 5717 5
= 5826 5827
imp 5828 89
all 5829
imp 5830 89
imp 108 5831
imp 5824 5832
all 5833
+ 3634 1
= 5835 112
imp 5836 89
all 5837
imp 5838 89
+ 3634 17
+ 5840 1
= 5841 135
imp 5842 89
all 5843
imp 5844 89
imp 108 5845
imp 5839 5846
all 5847
all 5848
spec 144 673 1000
spec 5849 673 5850
spec 5834 228 5851
spec 5819 666 5852
spec 92 673 1000
mp 5803 5853 5854
mp 672 5855 1000
mp 5766 5798 5856
mp 5745 5760 5857
+ 1236 1
= 5859 5502
imp 5860 89
all 5861
imp 5862 89
= 5737 1236
imp 5864 89
all 5865
imp 5866 89
= 5751 5700
imp 5868 89
all 5869
imp 5870 89
+ 5700 1
= 5872 5
imp 5873 89
all 5874
imp 5875 89
imp 5876 5755
imp 5871 5877
+ 5717 2654
+ 5879 1
= 5880 17
imp 5881 89
all 5882
imp 5883 89
= 5880 5
imp 5885 89
all 5886
imp 5887 89
imp 108 5888
imp 5884 5889
all 5890
spec 125 5758 1000
spec 5891 676 5892
spec 5878 677 5893
* 668 168
+ 5895 1
= 5896 1236
imp 5897 89
all 5898
imp 5899 89
= 5737 5895
imp 5901 89
all 5902
imp 5903 89
* 894 228
= 5751 5905
imp 5906 89
all 5907
imp 5908 89
+ 5905 1
= 5910 5
imp 5911 89
all 5912
imp 5913 89
imp 5914 5755
imp 5909 5915
* 666 6
spec 5891 5917 5892
spec 5916 676 5918
= 5758 5917
= 5736 1
imp 5921 5755
spec 110 5758 1000
spec 5922 5917 5923
= 1 5895
mulS 666 5
law 5926
refl 5917
law 5928
subst 5925 5917 5758 5927 5929
mp 5920 5924 5930
mp 5904 5919 5931
= 4198 668
imp 5933 89
all 5934
imp 5935 89
= 4393 894
imp 5937 89
all 5938
imp 5939 89
= 5910 4199
imp 5941 89
all 5942
imp 5943 89
imp 3203 5944
imp 5940 5945
= 3520 2654
imp 5947 89
all 5948
imp 5949 89
* 2654 17
+ 5951 1
= 5952 4394
imp 5953 89
all 5954
imp 5955 89
imp 108 5956
imp 5950 5957
all 5958
= 3533 112
imp 5960 89
all 5961
imp 5962 89
* 2799 17
+ 5964 1
= 5965 148
imp 5966 89
all 5967
imp 5968 89
imp 108 5969
imp 5963 5970
all 5971
all 5972
spec 157 666 1000
spec 5973 666 5974
spec 5959 6 5975
spec 5946 1 5976
spec 92 666 1000
mp 5936 5977 5978
mp 186 5979 1000
mp 5900 5932 5980
mp 5867 5894 5981
= 677 677
spec 5861 17 1000
mp 5983 5984 5619
intro 5985
mp 5863 5982 5986
mp 5741 5858 5987
mp 5695 5735 5988
= 677 674
= 5502 1
imp 5991 5710
spec 110 677 1000
spec 5992 674 5993
= 1 5483
refl 674
law 5996
subst 5995 674 344 1000 5997
subst 5991 344 674 5998 1000
mp 5990 5994 5999
mp 5691 5989 6000
mp 5685 5686 6001
intro 6002
imp 204 89
spec 664 1 1000
spec 663 5 6005
mp 6004 6006 1000
mp 186 6003 6007
intro 6008
dne 6009
intro 6010
intro 6011
intro 6012
gen 6013
gen 6014
gen 6015
gen 6016
gen 6017
gen 6018
mp 687 5679 6019
intro 6020
imp 1030 89
spec 210 1 1000
spec 209 5 6023
imp 423 415
spec 206 5 1000
spec 6025 1 6026
mp 200 6027 1000
mp 204 6024 6028
imp 3450 121
spec 110 5 1000
spec 6030 1 6031
subst 1030 1 5 1000 5612
mp 104 6032 6033
mp 108 1000 6034
intro 6035
mp 6022 6029 6036
intro 6037
gen 6038
gen 6039
mp 665 6021 6040
intro 6041
+ 5 335
= 6043 127
spec 4861 335 1000
* 5 537
+ 17 6046
= 6047 1
= 25 42
spec 15 5 1000
spec 6049 335 6050
subst 6048 336 127 5441 6051
mp 6044 6045 6052
intro 6053
mp 4863 1000 6054
intro 6055
gen 6056
mp 339 5434 6057
intro 6058
dne 6059
intro 6060
gen 6061
gen 6062
gen 6063
gen 6064
mp 662 6042 6065
intro 6066
* 6 344
s 6068
* 6069 1
* 4715 17
s 6071
= 6070 6072
imp 6073 89
all 6074
imp 6075 89
imp 275 6076
all 6077
imp 6078 89
all 6079
imp 204 481
imp 220 6081
all 6082
* 6 617
s 6084
* 6085 1
* 3218 17
s 6087
= 6086 6088
imp 6089 89
all 6090
imp 6091 89
imp 250 6092
all 6093
imp 6094 89
all 6095
imp 6096 89
imp 6083 6097
imp 473 6098
spec 551 17 1000
spec 6099 5 6100
mp 271 6101 1000
mp 605 6102 1000
+ 4720 112
= 5 6104
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 5297 6109
imp 6110 89
imp 804 4333
imp 788 6112
all 6113
all 6114
imp 6115 89
imp 6111 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
s 5436
* 536 344
+ 6123 17
* 6122 6124
+ 344 6125
= 6126 571
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
imp 569 6131
imp 6132 89
* 4742 112
s 6134
* 4741 624
+ 6136 127
* 6135 6137
+ 624 6138
= 6139 626
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 623 6144
imp 6145 89
imp 633 6146
imp 616 6147
all 6148
all 6149
imp 6150 89
imp 6133 6151
imp 6152 89
s 434
* 329 127
+ 6155 5
* 6154 6156
+ 127 6157
spec 6119 6158 1000
= 25 536
imp 6160 89
all 6161
imp 6162 89
imp 121 3459
spec 175 5 1000
spec 6164 329 6165
= 128 536
imp 6167 89
all 6168
imp 6169 89
= 25 127
imp 6171 89
all 6172
imp 6173 89
= 113 344
imp 6175 89
all 6176
imp 6177 89
imp 4103 121
imp 6178 6179
= 128 17
imp 6181 89
all 6182
imp 6183 89
imp 108 740
imp 6184 6185
all 6186
spec 125 5 1000
spec 6187 112 6188
spec 6180 329 6189
mp 6174 6190 1000
+ 3093 1
= 6192 536
imp 6193 89
all 6194
imp 6195 89
= 128 3093
imp 6197 89
all 6198
imp 6199 89
* 51 344
= 1989 6201
imp 6202 89
all 6203
imp 6204 89
+ 6201 1
= 6206 5
imp 6207 89
all 6208
imp 6209 89
imp 6210 4103
imp 6205 6211
= 2191 17
imp 6213 89
all 6214
imp 6215 89
imp 108 4114
imp 6216 6217
all 6218
spec 125 112 1000
spec 6219 3070 6220
spec 6212 329 6221
= 112 3070
imp 5091 4103
spec 110 112 1000
spec 6224 3070 6225
= 1 3093
spec 56 112 1000
refl 3070
law 6229
subst 6227 3070 112 6228 6230
mp 6223 6226 6231
mp 6200 6222 6232
= 128 127
imp 6234 89
all 6235
imp 6236 89
= 216 228
imp 6238 89
all 6239
imp 6240 89
= 216 666
imp 6242 89
all 6243
imp 6244 89
= 6206 673
imp 6246 89
all 6247
imp 6248 89
imp 4103 6249
imp 6245 6250
= 216 668
imp 6252 89
all 6253
imp 6254 89
+ 3108 1
= 6256 1236
imp 6257 89
all 6258
imp 6259 89
imp 108 6260
imp 6255 6261
all 6262
= 6256 148
imp 6264 89
all 6265
imp 6266 89
imp 108 6267
imp 271 6268
all 6269
all 6270
spec 157 51 1000
spec 6271 168 6272
spec 6263 112 6273
spec 6251 112 6274
spec 226 17 1000
mp 6241 6275 6276
spec 92 112 1000
mp 6237 6277 6278
mp 6196 6233 6279
mp 6170 6191 6280
mp 6163 6166 6281
mp 569 1000 6282
* 1 6156
+ 6284 127
* 6285 330
+ 6286 5
= 6158 6287
spec 6128 6285 1000
s 579
* 6290 6124
+ 344 6291
* 1 6124
+ 6293 344
* 6294 537
+ 6295 17
= 6292 6296
s 5298
* 4714 617
+ 6299 5
* 6298 6300
+ 617 6301
* 1 6300
+ 6303 617
* 6304 4715
+ 6305 5
= 6302 6306
all 6307
s 5321
* 4741 17
+ 6310 5
* 6309 6311
+ 17 6312
* 1 6311
+ 6314 17
* 6315 4742
+ 6316 5
= 6313 6317
all 6318
all 6319
spec 564 329 1000
spec 6320 127 6321
spec 6308 5 6322
spec 6297 1 6323
mp 6288 6289 6324
intro 6325
mp 6130 6283 6326
intro 6327
mp 6133 1000 6328
= 5376 6138
imp 6330 89
all 6331
imp 6332 89
* 3799 1
= 6334 5
imp 6335 89
all 6336
imp 6337 89
+ 795 5
= 6339 3836
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
imp 3835 6344
imp 6345 89
imp 6338 6346
imp 3843 6347
+ 6299 112
* 6072 6349
= 169 3845
imp 6351 89
all 6352
imp 6353 89
+ 3850 17
= 828 6355
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
imp 6354 6360
imp 6361 89
* 3845 1
= 6363 5
imp 6364 89
all 6365
imp 6366 89
+ 828 5
= 6368 6355
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
imp 6354 6373
imp 6374 89
imp 6367 6375
imp 6362 6376
all 6377
= 169 4470
imp 6379 89
all 6380
imp 6381 89
+ 4475 17
= 2924 6383
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
imp 6382 6388
imp 6389 89
* 4470 1
= 6391 5
imp 6392 89
all 6393
imp 6394 89
+ 2924 5
= 6396 6383
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6382 6401
imp 6402 89
imp 6395 6403
imp 6390 6404
all 6405
all 6406
= 2976 571
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 569 6412
imp 6413 89
+ 2976 5
= 6415 571
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 569 6420
imp 6421 89
imp 583 6422
imp 6414 6423
all 6424
all 6425
all 6426
spec 597 617 1000
spec 6427 344 6428
spec 6407 5 6429
spec 6378 1 6430
spec 6348 6350 6431
mp 633 6432 1000
= 5376 6135
imp 6434 89
all 6435
imp 6436 89
* 894 624
s 6438
* 6439 127
s 6440
= 6334 6441
imp 6442 89
all 6443
imp 6444 89
* 6441 5
= 6334 6446
imp 6447 89
all 6448
imp 6449 89
imp 6445 6450
= 6363 17
imp 6452 89
all 6453
imp 6454 89
= 6363 69
imp 6456 89
all 6457
imp 6458 89
imp 6455 6459
all 6460
spec 400 6069 1000
spec 6461 6072 6462
spec 6451 6349 6463
= 7 617
imp 6465 89
all 6466
imp 6467 89
* 6 624
s 6469
* 6470 1
= 6471 6441
imp 6472 89
all 6473
imp 6474 89
imp 6468 6475
spec 6476 5 1000
mp 616 6477 1000
mp 6437 6464 6478
mp 6333 6433 6479
intro 6480
intro 6481
gen 6482
gen 6483
mp 6150 6329 6484
intro 6485
mp 6153 6159 6486
intro 6487
mp 6121 1000 6488
intro 6489
gen 6490
mp 6080 6103 6491
intro 6492
dne 6493
intro 6494
intro 6495
intro 6496
gen 6497
gen 6498
gen 6499
gen 6500
mp 657 6067 6501
intro 6502
mp 569 1000 1000
intro 6504
intro 6505
mp 577 1000 6506
intro 6507
dne 6508
mp 569 1000 6509
mp 575 1000 1000
intro 6511
intro 6512
mp 577 1000 6513
intro 6514
dne 6515
= 1658 6104
imp 6517 89
all 6518
imp 6519 89
= 5298 17
imp 6521 89
all 6522
+ 624 112
+ 4747 127
= 6524 6525
imp 6526 89
all 6527
imp 6528 89
* 8 4715
+ 6530 112
= 1658 6531
spec 6527 8 1000
* 18 4742
+ 6534 127
= 1958 6535
* 5 4715
+ 6537 112
refl 617
law 6539
subst 1393 617 6538 1000 6540
* 17 4742
+ 6542 127
+ 6543 1
= 6544 6535
= 1 112
* 4742 5
= 1 6547
refl 5298
law 6549
subst 6548 5298 17 1000 6550
refl 17
law 6552
subst 6546 17 5298 6551 6553
+ 6543 6547
= 6555 1
* 127 344
* 1 6557
* 5 6557
+ 345 112
+ 6559 6560
+ 5 6561
+ 1871 6562
+ 6558 6563
+ 1 6564
= 1 6535
= 6535 1
+ 6559 345
+ 5 6568
+ 1871 6569
+ 6558 6570
+ 1 6571
+ 6572 112
* 344 617
* 5 6574
* 17 6574
+ 6576 1981
+ 17 6577
+ 1879 6578
+ 6575 6579
+ 5 6580
+ 6581 127
= 6582 1
+ 6571 112
+ 1 6584
+ 6580 127
+ 5 6586
= 6587 8
= 6586 1
+ 6570 112
+ 6558 6590
+ 6579 127
+ 6575 6592
+ 6575 1
= 6593 6594
= 6592 1
+ 6569 112
+ 1871 6597
+ 6578 127
+ 1879 6599
= 6600 1884
= 6599 1
+ 6568 112
+ 5 6603
+ 6577 127
+ 17 6605
= 6606 25
+ 6577 1
+ 6576 1987
= 6608 6609
* 617 624
* 112 6611
+ 6612 5
+ 6613 1
+ 6612 8
= 6614 6615
all 6616
spec 23 6559 1000
spec 6617 345 6618
spec 6610 112 6619
refl 6604
law 6621
subst 6607 6603 6561 6620 6622
+ 6578 1
+ 17 6608
= 6624 6625
+ 112 8
= 159 6627
all 6628
spec 23 5 1000
spec 6629 6568 6630
spec 6626 112 6631
subst 6602 6604 6562 6623 6632
refl 6598
law 6634
subst 6601 6597 6562 6633 6635
+ 6579 1
+ 1879 6624
= 6637 6638
spec 1953 6569 1954
spec 6639 112 6640
subst 6596 6598 6563 6636 6641
refl 6591
law 6643
subst 6595 6590 6563 6642 6644
+ 6580 1
+ 6575 6637
= 6646 6647
* 17 6611
+ 6649 5
+ 6650 1
+ 6649 8
= 6651 6652
all 6653
spec 23 6558 1000
spec 6654 6570 6655
spec 6648 112 6656
subst 6589 6591 6564 6645 6657
refl 6585
law 6659
subst 6588 6584 6564 6658 6660
+ 6581 1
+ 5 6646
= 6662 6663
spec 23 1 1000
spec 22 6571 6665
spec 6664 112 6666
subst 6583 6585 6565 6661 6667
= 6535 1719
= 6534 1
+ 6557 344
+ 51 6671
* 13 6672
+ 5 17
+ 6574 617
+ 51 6675
* 6674 6676
= 6677 1
+ 6558 1871
+ 1 6679
+ 6680 6569
+ 6575 1879
+ 5 6682
+ 6683 6578
= 6684 1
+ 6679 6569
+ 1 6686
+ 6682 6578
+ 5 6688
= 6689 8
+ 6682 1
+ 6575 1884
= 6691 6692
spec 6654 1871 6655
spec 6693 6569 6694
refl 6687
law 6696
subst 6690 6686 6571 6695 6697
+ 6683 1
+ 5 6691
= 6699 6700
spec 22 6679 6665
spec 6701 6569 6702
subst 6685 6687 6572 6698 6703
* 1 6672
* 5 6672
+ 6705 6706
* 5 6676
* 17 6676
+ 6708 6709
= 6710 1
+ 6680 6706
+ 6683 6709
= 6713 6699
= 6709 1
* 5 6671
+ 1802 6716
* 17 51
* 17 6675
+ 6718 6719
= 6720 1
+ 5 6716
+ 17 6719
= 6723 25
+ 6574 1
* 17 6725
+ 6576 70
= 6726 6727
* 112 8
+ 148 389
= 6729 6730
all 6731
spec 74 5 1000
spec 6732 6557 6733
spec 6728 344 6734
refl 6722
law 6736
subst 6724 6716 6568 6735 6737
+ 1 6719
= 6720 6739
spec 53 5 1000
refl 6717
law 6742
subst 6740 1802 5 6741 6743
subst 6721 6722 6569 6738 6744
* 17 216
+ 6718 70
= 6746 6747
spec 6732 51 6733
spec 6748 6671 6749
subst 6715 6717 6569 6745 6750
refl 6712
law 6752
subst 6714 6706 6569 6751 6753
+ 1 6709
= 6710 6755
= 6708 1
* 1 6671
+ 52 6758
* 5 6675
+ 1802 6760
= 6761 1
+ 1 6758
+ 5 6760
= 6764 8
* 5 6725
+ 6575 59
= 6766 6767
spec 74 1 1000
spec 73 6557 6769
spec 6768 344 6770
refl 6763
law 6772
subst 6765 6758 6679 6771 6773
+ 1 6760
= 6761 6775
refl 6759
law 6777
subst 6776 52 1 1808 6778
subst 6762 6763 6680 6774 6779
* 5 216
+ 1802 59
= 6781 6782
spec 73 51 6769
spec 6783 6671 6784
subst 6757 6759 6680 6780 6785
refl 6707
law 6787
subst 6756 6705 6680 6786 6788
subst 6711 6712 6681 6754 6789
* 6674 1
+ 59 70
= 6791 6792
spec 80 1 1000
spec 79 5 6794
spec 6793 6672 6795
subst 6678 6707 6681 6790 6796
subst 6678 6681 6572 6704 6797
* 13 4715
* 6674 4742
= 6800 6791
= 4742 1
+ 6671 51
+ 6675 51
= 6804 1
+ 51 344
+ 6557 6806
+ 6574 216
+ 51 6725
= 6808 6809
+ 6611 8
+ 6611 1
+ 5 6812
= 6811 6813
all 6814
spec 34 6557 1000
spec 6815 51 6816
spec 6810 344 6817
+ 6557 1536
+ 6574 1556
= 6820 6725
spec 2308 51 2309
refl 6819
law 6823
subst 6821 1536 6806 6822 6824
+ 6675 1
+ 6574 2191
= 6826 6827
+ 6611 5
+ 6829 1
= 6830 6811
all 6831
spec 23 6557 1000
spec 6832 344 6833
spec 6828 51 6834
subst 6805 6819 6807 6825 6835
subst 6805 6807 6672 6818 6836
s 6671
= 1 6804
+ 6671 0
s 6840
+ 6675 0
s 6842
= 6843 193
add0 6671
law 6845
refl 6841
law 6847
subst 6844 6840 6671 6846 6848
addS 6671 0
law 6850
subst 6805 6841 6838 6849 6851
refl 6803
law 6853
subst 6839 6803 6838 6852 6854
= 4742 193
= 4741 1
+ 51 127
* 6858 344
* 6806 617
= 6860 1
+ 344 6557
spec 2308 6557 2309
+ 6201 6557
* 51 617
+ 6865 6574
+ 1 6574
= 6866 6867
spec 56 344 1000
refl 6864
law 6870
subst 6868 6201 344 6869 6871
* 6806 1
+ 55 944
= 6873 6874
+ 51 5
* 6876 1
+ 55 59
= 6877 6878
all 6879
spec 80 51 1000
spec 6880 127 6881
spec 6875 344 6882
subst 6861 6864 6862 6872 6883
subst 6861 6862 6671 6863 6884
= 4741 1919
= 668 1
spec 1991 51 1992
= 1 1536
= 1536 1
+ 344 0
s 6891
= 6892 193
add0 127
law 6894
refl 1730
law 6896
subst 6893 1729 127 6895 6897
addS 127 0
law 6899
subst 6890 1730 666 6898 6900
refl 1717
law 6902
subst 6889 1717 666 6901 6903
subst 6887 1717 6858 6888 6904
refl 4714
law 6906
subst 6886 666 6858 6905 6907
subst 6857 6859 6671 6885 6908
refl 4715
law 6910
subst 6856 4714 6671 6909 6911
subst 6802 6838 6803 6855 6912
subst 6802 6803 6672 6837 6913
refl 6799
law 6915
subst 6801 4715 6672 6914 6916
= 6534 4747
spec 6049 1 6050
refl 6530
law 6920
subst 6918 8 13 6919 6921
subst 6670 6799 6673 6917 6922
subst 6670 6673 6572 6798 6923
refl 6531
law 6925
subst 6669 6530 6572 6924 6926
subst 6567 6573 6565 6668 6927
subst 6566 6531 6565 6928 6926
+ 6562 6680
+ 1981 127
+ 6576 6931
+ 17 6932
+ 6933 6683
= 6934 1
+ 1871 6561
+ 6558 6936
+ 1 6937
+ 5 6938
+ 1879 6932
+ 6575 6940
+ 5 6941
+ 17 6942
= 6943 1
+ 5 6937
+ 1 6945
+ 17 6941
+ 5 6947
= 6948 8
= 6947 1
+ 5 6936
+ 6558 6951
+ 17 6940
+ 6575 6953
= 6954 6594
+ 17 1884
+ 1879 25
= 6956 6957
+ 5 113
= 6627 6959
all 6960
spec 34 5 1000
spec 6961 1871 6962
spec 6958 6561 6963
refl 6952
law 6965
subst 6955 6951 6563 6964 6966
+ 17 6594
+ 6575 25
= 6968 6969
spec 6961 6558 6962
spec 6970 6936 6971
subst 6950 6952 6564 6967 6972
refl 6946
law 6974
subst 6949 6945 6564 6973 6975
spec 6961 1 6962
spec 32 6937 6977
subst 6944 6946 6565 6976 6978
+ 6561 6680
+ 5 6980
+ 6932 6683
+ 17 6982
= 6983 25
= 6982 1
+ 1871 6560
+ 6558 6986
+ 1 6987
+ 6559 6988
+ 1879 6931
+ 6575 6990
+ 5 6991
+ 6576 6992
= 6993 1
+ 6559 6987
+ 1 6995
+ 6576 6991
+ 5 6997
= 6998 8
= 6997 1
+ 6559 6986
+ 6558 7001
+ 6576 6990
+ 6575 7003
= 7004 6594
+ 6576 1884
+ 6576 1
+ 1879 7007
= 7006 7008
+ 6612 1
+ 5 7010
= 6615 7011
all 7012
spec 34 6559 1000
spec 7013 1871 7014
spec 7009 6560 7015
refl 7002
law 7017
subst 7005 7001 6936 7016 7018
+ 6576 6594
+ 6575 7007
= 7020 7021
spec 7013 6558 7014
spec 7022 6986 7023
subst 7000 7002 6937 7019 7024
refl 6996
law 7026
subst 6999 6995 6937 7025 7027
+ 6576 8
+ 5 7007
= 7029 7030
spec 7013 1 7014
spec 7031 6987 7032
subst 6994 6996 6938 7028 7033
+ 6560 6680
+ 6559 7035
+ 6931 6683
+ 6576 7037
= 7038 7007
= 7037 1
+ 6558 1882
+ 1 7041
+ 345 7042
+ 6575 1936
+ 5 7044
+ 1981 7045
= 7046 1
+ 345 7041
+ 1 7048
+ 1981 7044
+ 5 7050
= 7051 8
= 7050 1
+ 345 1882
+ 6558 7054
+ 1981 1936
+ 6575 7056
= 7057 6594
+ 1981 1884
+ 1879 1987
= 7059 7060
+ 2000 1
+ 5 7062
= 2003 7063
all 7064
spec 34 345 1000
spec 7065 1871 7066
spec 7061 112 7067
refl 7055
law 7069
subst 7058 7054 6986 7068 7070
+ 1981 6594
+ 6575 1987
= 7072 7073
spec 7065 6558 7066
spec 7074 1882 7075
subst 7053 7055 6987 7071 7076
refl 7049
law 7078
subst 7052 7048 6987 7077 7079
+ 1981 8
+ 5 1987
= 7081 7082
spec 7065 1 7066
spec 7083 7041 7084
subst 7047 7049 6988 7080 7085
+ 112 6680
+ 345 7087
+ 127 6683
+ 1981 7089
= 7090 1987
= 7089 1
+ 112 6679
+ 1 7093
+ 127 6682
+ 5 7095
= 7096 8
= 7095 1
+ 6558 1895
+ 6575 1897
= 7100 6594
refl 7099
law 7102
subst 7101 1895 1882 1900 7103
+ 127 6594
+ 6575 128
= 7105 7106
+ 344 8
+ 5 1989
= 7108 7109
all 7110
spec 34 112 1000
spec 7111 6558 7112
spec 7107 1871 7113
subst 7098 7099 7041 7104 7114
refl 7094
law 7116
subst 7097 7093 7041 7115 7117
spec 7111 1 7112
spec 1890 6679 7119
subst 7092 7094 7042 7118 7120
refl 7088
law 7122
subst 7091 7087 7042 7121 7123
+ 6931 1
+ 1981 128
= 7125 7126
spec 2005 112 2006
spec 7127 6680 7128
subst 7040 7088 7043 7124 7129
subst 7040 7043 6988 7086 7130
refl 7036
law 7132
subst 7039 7035 6988 7131 7133
+ 6932 1
+ 6576 7125
= 7135 7136
spec 6617 6560 6618
spec 7137 6680 7138
subst 6985 7036 6989 7134 7139
subst 6985 6989 6938 7034 7140
refl 6981
law 7142
subst 6984 6980 6938 7141 7143
+ 6933 1
+ 17 7135
= 7145 7146
spec 6629 6561 6630
spec 7147 6680 7148
subst 6935 6981 6939 7144 7149
subst 6935 6939 6565 6979 7150
+ 6562 5298
+ 6933 6547
= 7153 7145
= 6547 1
* 6672 1
* 6676 5
= 7157 1
* 6671 1
+ 55 7159
* 6675 5
+ 310 7161
= 7162 1
+ 1 7159
+ 5 7161
= 7165 8
= 7161 1
* 6557 1
+ 7168 944
* 6574 5
+ 7170 1141
= 7171 1
+ 6558 944
+ 6575 1141
= 7174 6594
refl 7173
law 7176
subst 7175 944 1871 1922 7177
= 7171 1926
= 7170 1
* 127 1871
* 344 1879
= 7182 1
* 1 127
* 7184 344
* 345 1
* 5 944
= 7186 7187
spec 86 1 1000
spec 85 127 7189
spec 7188 344 7190
* 127 1
* 7192 344
* 942 617
= 7194 1919
= 944 1871
spec 66 127 1000
spec 7196 1 7197
refl 7193
law 7199
subst 7195 7192 7184 7198 7200
= 1 7194
* 942 1
* 344 59
= 7203 7204
* 1141 1
* 617 59
= 7206 7207
all 7208
spec 86 127 1000
spec 7209 1 7210
spec 7205 344 7211
subst 7202 7193 7181 7212 7200
subst 7183 7193 7185 7201 7213
subst 7183 7185 6558 7191 7214
* 127 944
* 344 1141
= 7217 944
refl 7216
law 7219
subst 7218 944 1871 1922 7220
* 6574 1
* 344 1143
= 7222 7223
spec 7209 344 7210
spec 7224 1 7225
subst 7180 7216 7181 7221 7226
subst 7180 7181 6558 7215 7227
refl 7169
law 7229
subst 7179 7168 6558 7228 7230
subst 7172 7173 6679 7178 7231
* 6675 1
+ 7222 1143
= 7233 7234
* 6829 1
* 6611 1
+ 7237 59
= 7236 7238
all 7239
spec 80 6557 1000
spec 7240 344 7241
spec 7235 1 7242
subst 7167 7169 6679 7232 7243
refl 7164
law 7245
subst 7166 7159 6679 7244 7246
+ 1 7161
= 7162 7248
spec 56 1 1000
refl 7160
law 7251
subst 7249 55 1 7250 7252
subst 7163 7164 6680 7247 7253
* 6676 1
+ 55 7233
= 7255 7256
spec 6880 6671 6881
spec 7257 1 7258
subst 7158 7160 6680 7254 7259
= 6547 64
subst 7261 4715 6672 6914 6550
subst 7155 7156 6680 7260 7262
refl 7152
law 7264
subst 7154 5298 6680 7263 7265
+ 1 6547
= 6555 7267
= 6543 1
= 6543 1719
= 6542 1
= 6542 70
refl 6537
law 7273
subst 7272 4715 6672 6914 7274
subst 7271 6706 6569 6751 7275
refl 6538
law 7277
subst 7270 6537 6569 7276 7278
subst 7269 6597 6562 6633 7279
+ 6538 5298
refl 7281
law 7282
subst 7268 6538 6562 7280 7283
subst 6556 7152 6930 7266 7284
subst 6556 6930 6565 7151 7285
subst 6556 6565 6531 6929 7286
subst 6545 5298 17 6554 7287
subst 6536 6538 617 6541 7288
mp 6532 6533 7289
intro 7290
mp 6529 1000 7291
intro 7292
gen 7293
mp 6523 1000 7294
intro 7295
dne 7296
mp 6520 1000 7297
intro 7298
gen 7299
mp 574 6516 7300
intro 7301
dne 7302
mp 588 6510 7303
intro 7304
intro 7305
intro 7306
gen 7307
gen 7308
gen 7309
gen 7310
gen 7311
mp 598 6503 7312
intro 7313
* 127 112
+ 7315 17
* 771 7316
+ 112 7317
= 7318 1
* 5 112
* 1 7320
* 17 112
* 1 7322
* 17 1553
* 1 7324
+ 17 7322
+ 5 7326
+ 7325 7327
+ 7323 7328
+ 7321 7329
+ 64 7330
* 5 7316
+ 7332 112
* 7333 666
+ 7334 17
= 1 7335
= 7335 1
+ 7325 7326
+ 7323 7338
+ 7321 7339
+ 64 7340
+ 7341 5
* 5 17
* 5 2897
* 112 127
* 5 7345
* 112 1583
* 5 7347
+ 112 7345
+ 7348 7349
+ 7346 7350
+ 7344 7351
+ 7343 7352
+ 7353 17
= 7354 1
+ 7340 5
+ 64 7356
+ 7352 17
+ 7343 7358
+ 7343 1
= 7359 7360
= 7358 1
+ 7339 5
+ 7321 7363
+ 7351 17
+ 7344 7365
+ 7344 1
= 7366 7367
= 7365 1
+ 7338 5
+ 7323 7370
+ 7350 17
+ 7346 7372
+ 7346 1
= 7373 7374
= 7372 1
+ 7326 5
+ 7325 7377
+ 7349 17
+ 7348 7379
+ 7348 1
= 7380 7381
= 7379 1
+ 5 7322
+ 17 7384
+ 112 25
+ 17 113
= 7386 7387
spec 1891 5 1892
spec 7388 7322 7389
+ 7322 5
+ 17 7391
+ 7345 17
+ 112 7393
= 7394 113
+ 7345 1
+ 1 7345
= 7396 7397
spec 15 7322 1000
spec 7398 5 7399
refl 7392
law 7401
subst 7395 7391 7384 7400 7402
+ 7349 1
+ 112 7396
= 7404 7405
spec 1910 7322 1911
spec 7406 5 7407
subst 7383 7392 7385 7403 7408
subst 7383 7385 7327 7390 7409
refl 7378
law 7411
subst 7382 7377 7327 7410 7412
+ 7350 1
+ 7348 7404
= 7414 7415
* 344 344
* 127 7417
* 17 7418
+ 7419 5
+ 7420 1
+ 7419 8
= 7421 7422
all 7423
spec 23 7325 1000
spec 7424 7326 7425
spec 7416 5 7426
subst 7376 7378 7328 7413 7427
refl 7371
law 7429
subst 7375 7370 7328 7428 7430
+ 7351 1
+ 7346 7414
= 7432 7433
* 17 6557
+ 7435 5
+ 7436 1
+ 7435 8
= 7437 7438
all 7439
spec 23 7323 1000
spec 7440 7338 7441
spec 7434 5 7442
subst 7369 7371 7329 7431 7443
refl 7364
law 7445
subst 7368 7363 7329 7444 7446
+ 7352 1
+ 7344 7432
= 7448 7449
* 17 902
+ 7451 5
+ 7452 1
+ 7451 8
= 7453 7454
all 7455
spec 23 7321 1000
spec 7456 7339 7457
spec 7450 5 7458
subst 7362 7364 7330 7447 7459
refl 7357
law 7461
subst 7361 7356 7330 7460 7462
+ 7353 1
+ 7343 7448
= 7464 7465
+ 7391 1
+ 7322 8
= 7467 7468
all 7469
spec 23 64 1000
spec 7470 7340 7471
spec 7466 5 7472
subst 7355 7357 7331 7463 7473
= 7335 42
= 7334 1
+ 7323 17
+ 64 7477
* 7478 1716
+ 7346 112
+ 7343 7480
* 7481 6858
= 7482 1
+ 64 7321
+ 7484 7339
+ 7343 7344
+ 7486 1
+ 7343 7367
= 7487 7488
spec 7470 7321 7471
spec 7489 7339 7490
* 64 1716
* 7477 1716
+ 7492 7493
* 7343 6858
* 7480 6858
+ 7495 7496
= 7497 1
+ 7484 7493
+ 7486 7496
= 7500 7487
= 7496 1
+ 7323 7325
+ 7503 7326
+ 7346 7348
+ 7505 1
+ 7346 7381
= 7506 7507
spec 7440 7325 7441
spec 7508 7326 7509
* 7323 1716
* 17 1716
+ 7511 7512
* 7346 6858
* 112 6858
+ 7514 7515
= 7516 1
+ 7503 7512
+ 7505 7515
= 7519 7506
= 7515 1
+ 6718 7322
* 112 51
+ 7523 7345
= 7524 7397
spec 53 17 1000
refl 7522
law 7527
subst 7525 6718 17 7526 7528
* 112 216
+ 7523 389
= 7530 7531
* 127 8
* 127 5
+ 7534 7192
= 7533 7535
all 7536
spec 74 17 1000
spec 7537 51 7538
spec 7532 112 7539
subst 7521 7522 7326 7529 7540
refl 7518
law 7542
subst 7520 7512 7326 7541 7543
+ 1 7515
= 7516 7545
= 7514 1
* 7323 51
* 7323 112
+ 7548 7549
* 7346 51
* 7346 127
+ 7551 7552
= 7553 1
+ 7323 7549
+ 7346 7552
= 7556 7374
= 7552 1
* 7322 112
* 1 7559
* 7345 127
* 5 7561
= 7562 59
* 7345 1
* 112 7192
= 7564 7565
* 7534 1
* 127 59
= 7567 7568
all 7569
spec 86 17 1000
spec 7570 112 7571
spec 7566 112 7572
refl 7560
law 7574
subst 7563 7559 7324 7573 7575
* 7346 1
* 5 7564
= 7577 7578
spec 85 7322 7189
spec 7579 112 7580
subst 7558 7560 7325 7576 7581
refl 7555
law 7583
subst 7557 7549 7325 7582 7584
+ 1 7552
= 7553 7586
spec 53 7323 1000
refl 7550
law 7589
subst 7587 7548 7323 7588 7590
subst 7554 7555 7503 7585 7591
* 7346 216
+ 7551 7577
= 7593 7594
* 7435 8
* 7435 5
* 7435 1
+ 7597 7598
= 7596 7599
all 7600
spec 74 7323 1000
spec 7601 51 7602
spec 7595 112 7603
subst 7547 7550 7503 7592 7604
refl 7513
law 7606
subst 7546 7511 7503 7605 7607
subst 7517 7518 7504 7544 7608
* 7480 1
+ 7577 389
= 7610 7611
* 7436 1
+ 7598 59
= 7613 7614
all 7615
spec 80 7323 1000
spec 7616 17 7617
spec 7612 1716 7618
subst 7502 7513 7504 7609 7619
subst 7502 7504 7339 7510 7620
refl 7499
law 7622
subst 7501 7493 7339 7621 7623
+ 1 7496
= 7497 7625
= 7495 1
* 64 51
* 64 112
+ 7628 7629
* 7343 51
* 7343 127
+ 7631 7632
= 7633 1
+ 64 7629
+ 7343 7632
= 7636 7360
* 7343 1
* 5 70
= 7638 7639
spec 85 5 7189
spec 7640 112 7641
refl 7635
law 7643
subst 7637 7629 7321 7642 7644
+ 1 7632
= 7633 7646
spec 53 64 1000
refl 7630
law 7649
subst 7647 7628 64 7648 7650
subst 7634 7635 7484 7645 7651
* 7343 216
+ 7631 7638
= 7653 7654
* 7322 8
* 7322 5
* 7322 1
+ 7657 7658
= 7656 7659
all 7660
spec 74 64 1000
spec 7661 51 7662
spec 7655 112 7663
subst 7627 7630 7484 7652 7664
refl 7494
law 7666
subst 7626 7492 7484 7665 7667
subst 7498 7499 7485 7624 7668
* 7481 1
+ 7638 7610
= 7670 7671
* 7391 1
+ 7658 59
= 7673 7674
all 7675
spec 80 64 1000
spec 7676 7477 7677
spec 7672 1716 7678
subst 7483 7494 7485 7669 7679
subst 7483 7485 7341 7491 7680
* 7478 228
* 7481 666
= 7683 7670
refl 7682
law 7685
subst 7684 228 1716 1741 7686
* 1 666
= 7334 7688
= 7333 1
+ 64 7323
+ 7691 17
+ 7343 7346
+ 7693 1
+ 7343 7374
= 7694 7695
spec 7470 7323 7471
spec 7696 17 7697
= 7333 1958
= 7332 1
* 1 7384
* 5 25
+ 7343 59
= 7702 7703
spec 73 5 6769
spec 7704 7322 7705
= 7332 59
= 7316 1
= 7316 42
= 7192 7184
spec 66 112 1000
spec 7710 17 7711
refl 554
law 7713
subst 7709 276 7322 7712 7714
subst 7708 7391 7384 7400 7715
refl 557
law 7717
subst 7707 554 7384 7716 7718
subst 7700 7701 7691 7706 7719
refl 558
law 7721
subst 7699 557 7691 7720 7722
subst 7690 7692 7478 7698 7723
refl 559
law 7725
subst 7689 558 7478 7724 7726
subst 7476 7682 7479 7687 7727
subst 7476 7479 7341 7681 7728
refl 560
law 7730
subst 7475 559 7341 7729 7731
subst 7337 7342 7331 7474 7732
subst 7336 560 7331 7733 7731
+ 7325 7384
+ 7323 7735
+ 7321 7736
+ 64 7737
+ 17 7738
+ 17 7345
+ 7348 7740
+ 7346 7741
+ 7344 7742
+ 7343 7743
+ 112 7744
= 7745 1
+ 17 7737
+ 64 7747
+ 112 7743
+ 7343 7749
= 7750 7360
= 7749 1
+ 17 7736
+ 7321 7753
+ 112 7742
+ 7344 7755
= 7756 7367
= 7755 1
+ 17 7735
+ 7323 7759
+ 112 7741
+ 7346 7761
= 7762 7374
= 7761 1
+ 7325 7385
+ 112 7740
+ 7348 7766
= 7767 7381
refl 7765
law 7769
subst 7768 7385 7327 7390 7770
+ 112 7381
+ 7348 113
= 7772 7773
spec 1891 7325 1892
spec 7774 7384 7775
subst 7764 7765 7328 7771 7776
refl 7760
law 7778
subst 7763 7759 7328 7777 7779
+ 112 7374
+ 7346 113
= 7781 7782
spec 1891 7323 1892
spec 7783 7735 7784
subst 7758 7760 7329 7780 7785
refl 7754
law 7787
subst 7757 7753 7329 7786 7788
+ 112 7367
+ 7344 113
= 7790 7791
spec 1891 7321 1892
spec 7792 7736 7793
subst 7752 7754 7330 7789 7794
refl 7748
law 7796
subst 7751 7747 7330 7795 7797
+ 112 7360
+ 7343 113
= 7799 7800
spec 1891 64 1892
spec 7801 7737 7802
subst 7746 7748 7331 7798 7803
= 7318 113
= 7317 1
* 1 112
+ 1 7807
+ 51 7808
* 7809 7384
* 5 127
+ 5 7811
+ 51 7812
* 7813 7740
= 7814 1
+ 7321 7503
+ 64 7816
+ 7384 7817
+ 7344 7505
+ 7343 7819
+ 7740 7820
= 7821 1
+ 7325 7322
+ 7323 7823
+ 7321 7824
+ 64 7825
+ 5 7826
+ 7348 7345
+ 7346 7828
+ 7344 7829
+ 7343 7830
+ 17 7831
= 7832 1
+ 5 7825
+ 64 7834
+ 17 7830
+ 7343 7836
= 7837 7360
= 7836 1
+ 5 7824
+ 7321 7840
+ 17 7829
+ 7344 7842
= 7843 7367
= 7842 1
+ 5 7823
+ 7323 7846
+ 17 7828
+ 7346 7848
= 7849 7374
+ 17 7381
+ 7348 25
= 7851 7852
spec 6961 7325 6962
spec 7853 7322 7854
refl 7847
law 7856
subst 7850 7846 7735 7855 7857
+ 17 7374
+ 7346 25
= 7859 7860
spec 6961 7323 6962
spec 7861 7823 7862
subst 7845 7847 7736 7858 7863
refl 7841
law 7865
subst 7844 7840 7736 7864 7866
+ 17 7367
+ 7344 25
= 7868 7869
spec 6961 7321 6962
spec 7870 7824 7871
subst 7839 7841 7737 7867 7872
refl 7835
law 7874
subst 7838 7834 7737 7873 7875
+ 17 7360
+ 7343 25
= 7877 7878
spec 6961 64 6962
spec 7879 7825 7880
subst 7833 7835 7738 7876 7881
+ 7322 7817
+ 5 7883
+ 7345 7820
+ 17 7885
= 7886 25
= 7885 1
+ 7322 7816
+ 64 7889
+ 7345 7819
+ 7343 7891
= 7892 7360
= 7891 1
+ 7322 7503
+ 7321 7895
+ 7345 7505
+ 7344 7897
= 7898 7367
= 7897 1
+ 7322 7325
+ 7323 7901
+ 7345 7348
+ 7346 7903
= 7904 7374
spec 7398 7325 7399
refl 7902
law 7907
subst 7905 7901 7823 7906 7908
+ 7345 7374
+ 7346 7396
= 7910 7911
+ 6557 8
+ 6557 1
+ 5 7914
= 7913 7915
all 7916
spec 34 7322 1000
spec 7917 7323 7918
spec 7912 7325 7919
subst 7900 7902 7824 7909 7920
refl 7896
law 7922
subst 7899 7895 7824 7921 7923
+ 7345 7367
+ 7344 7396
= 7925 7926
spec 7917 7321 7918
spec 7927 7503 7928
subst 7894 7896 7825 7924 7929
refl 7890
law 7931
subst 7893 7889 7825 7930 7932
+ 7345 7360
+ 7343 7396
= 7934 7935
spec 7917 64 7918
spec 7936 7816 7937
subst 7888 7890 7826 7933 7938
refl 7884
law 7940
subst 7887 7883 7826 7939 7941
+ 7740 1
+ 17 7396
= 7943 7944
spec 6629 7322 6630
spec 7945 7817 7946
subst 7822 7884 7827 7942 7947
subst 7822 7827 7738 7882 7948
* 51 7384
* 7808 7384
+ 7950 7951
* 51 7740
* 7812 7740
+ 7953 7954
= 7955 1
+ 7384 7951
+ 7740 7954
= 7958 7943
= 7954 1
+ 7321 7325
+ 7691 7961
+ 7344 7348
+ 7693 7963
= 7964 1
+ 7323 7961
+ 64 7966
+ 7346 7963
+ 7343 7968
= 7969 7360
+ 7346 7367
+ 7344 7374
= 7971 7972
+ 7435 1
+ 5 7974
= 7438 7975
all 7976
spec 34 7323 1000
spec 7977 7321 7978
spec 7973 7325 7979
refl 7967
law 7981
subst 7970 7966 7816 7980 7982
spec 7696 7961 7697
subst 7965 7967 7817 7983 7984
* 7807 7384
+ 7701 7986
* 5 7740
* 7811 7740
+ 7988 7989
= 7990 1
+ 7691 7986
+ 7693 7989
= 7993 7694
= 7989 1
* 7807 5
* 7807 7322
+ 7996 7997
* 7811 17
* 7811 7345
+ 7999 8000
= 8001 1
+ 7321 7997
+ 7344 8000
= 8004 7367
= 8000 1
* 112 7322
* 1 8007
* 127 7345
* 5 8009
= 8010 59
= 8009 1
* 276 112
* 7315 127
= 8014 7184
refl 8013
law 8016
subst 8015 276 7322 7712 8017
= 1 8014
* 7315 1
* 127 389
= 8020 8021
all 7205
spec 86 112 1000
spec 8023 17 8024
spec 8022 112 8025
subst 8019 8013 8007 8026 8017
subst 8012 8013 7559 8018 8027
subst 8012 7559 7324 7573 8028
refl 8008
law 8030
subst 8011 8007 7324 8029 8031
* 7811 1
* 5 7192
= 8033 8034
spec 85 112 7189
spec 8035 7322 8036
subst 8006 8008 7325 8032 8037
refl 8003
law 8039
subst 8005 7997 7325 8038 8040
+ 1 8000
= 8001 8042
= 7999 1
* 1 148
* 5 146
= 8046 59
spec 7710 5 7711
refl 8045
law 8049
subst 8047 148 7320 8048 8050
spec 8035 5 8036
subst 8044 8045 7321 8051 8052
refl 7998
law 8054
subst 8043 7996 7321 8053 8055
subst 8002 8003 7961 8041 8056
* 7811 25
+ 7999 8033
= 8058 8059
* 17 344
* 8061 8
* 8061 5
* 8061 1
+ 8063 8064
= 8062 8065
all 8066
spec 74 7807 1000
spec 8067 5 8068
spec 8060 7322 8069
subst 7995 7998 7961 8057 8070
refl 7992
law 8072
subst 7994 7986 7961 8071 8073
+ 1 7989
= 7990 8075
refl 7987
law 8077
subst 8076 7701 7691 7706 8078
subst 7991 7992 7962 8074 8079
* 7812 1
+ 59 8033
= 8081 8082
spec 79 7807 6794
spec 8083 7384 8084
subst 7960 7987 7962 8080 8085
subst 7960 7962 7817 7985 8086
refl 7957
law 8088
subst 7959 7951 7817 8087 8089
+ 1 7954
= 7955 8091
= 7953 1
* 51 7322
+ 310 8094
* 51 7345
+ 3108 8096
= 8097 1
+ 5 8094
+ 17 8096
= 8100 25
spec 56 7322 1000
refl 8099
law 8103
subst 8101 8094 7322 8102 8104
+ 1 8096
= 8097 8106
spec 56 5 1000
refl 8095
law 8109
subst 8107 310 5 8108 8110
subst 8098 8099 7384 8105 8111
* 51 25
+ 3108 55
= 8113 8114
* 51 8
+ 310 55
= 8116 8117
all 8118
spec 74 51 1000
spec 8119 5 8120
spec 8115 7322 8121
subst 8093 8095 7384 8112 8122
refl 7952
law 8124
subst 8092 7950 7384 8123 8125
subst 7956 7957 7818 8090 8126
* 7813 1
+ 55 8081
= 8128 8129
spec 6880 7808 6881
spec 8130 7384 8131
subst 7815 7952 7818 8127 8132
subst 7815 7818 7738 7949 8133
* 7809 554
* 7813 7316
= 8136 8128
refl 8135
law 8138
subst 8137 554 7384 7716 8139
* 1 7316
= 7317 8141
= 771 1
+ 7808 51
+ 7812 51
= 8145 1
+ 51 7807
+ 1 8147
+ 5 216
+ 51 8
= 8149 8150
spec 34 1 1000
spec 33 51 8152
spec 8151 7807 8153
+ 7807 51
+ 1 8155
+ 7811 51
+ 5 8157
= 8158 8
+ 7811 1
+ 1 7811
= 8160 8161
spec 15 7807 1000
spec 8162 51 8163
refl 8156
law 8165
subst 8159 8155 8147 8164 8166
+ 7812 1
+ 5 8160
= 8168 8169
spec 22 7807 6665
spec 8170 51 8171
subst 8146 8156 8148 8167 8172
subst 8146 8148 7809 8154 8173
s 7808
= 1 8145
+ 7808 0
s 8177
+ 7812 0
s 8179
= 8180 193
add0 7808
law 8182
refl 8178
law 8184
subst 8181 8177 7808 8183 8185
addS 7808 0
law 8187
subst 8146 8178 8175 8186 8188
refl 8144
law 8190
subst 8176 8144 8175 8189 8191
= 771 193
= 673 1
* 1716 1
* 6858 5
= 8196 1
+ 55 389
+ 310 7534
= 8199 1
+ 1 389
+ 5 7534
= 8202 8
spec 7710 1 7711
refl 8201
law 8205
subst 8203 389 7807 8204 8206
+ 1 7534
= 8199 8208
refl 8198
law 8210
subst 8209 55 1 7250 8211
subst 8200 8201 7808 8207 8212
* 6858 1
+ 55 7192
= 8214 8215
spec 6880 112 6881
spec 8216 1 8217
subst 8197 8198 7808 8213 8218
= 673 64
refl 233
law 8221
subst 8220 228 1716 1741 8222
subst 8194 8195 7808 8219 8223
refl 553
law 8225
subst 8193 233 7808 8224 8226
subst 8143 8175 8144 8192 8227
subst 8143 8144 7809 8174 8228
refl 555
law 8230
subst 8142 553 7809 8229 8231
subst 7806 8135 7810 8140 8232
subst 7806 7810 7738 8134 8233
refl 556
law 8235
subst 7805 555 7738 8234 8236
subst 7319 7739 7331 7804 8237
subst 7319 7331 560 7734 8238
gen 8239
gen 8240
gen 8241
gen 8242
mp 565 7314 8243
intro 8244
imp 250 6076
all 8246
imp 8247 89
all 8248
imp 8249 89
imp 204 8250
all 8251
spec 8251 1 1000
spec 92 1 1000
mp 92 8253 8254
intro 8255
imp 232 6076
all 8257
imp 8258 89
all 8259
imp 8260 89
imp 492 8261
imp 8251 8262
all 8263
= 7 0
imp 8265 89
all 8266
imp 8267 89
imp 8268 543
all 8269
imp 8270 89
all 8271
imp 8272 89
imp 97 8273
ind 8251
* 6 112
s 8276
* 8277 1
* 330 0
s 8279
= 8278 8280
imp 8281 89
all 8282
imp 8283 89
imp 8268 8284
all 8285
spec 8271 0 1000
spec 181 1 1000
imp 97 186
imp 328 8289
= 770 17
imp 8291 89
all 8292
imp 8293 89
imp 108 3203
imp 8294 8295
all 8296
spec 125 193 1000
spec 8297 0 8298
spec 8290 1 8299
mp 8268 8300 1000
spec 97 1 1000
mp 97 8301 8302
mp 180 8288 8303
intro 8304
dne 8305
intro 8306
gen 8307
mp 8286 8287 8308
intro 8309
intro 8310
mp 8274 8275 8311
spec 5257 5 5258
mp 102 8313 5260
mp 492 8314 1000
mp 204 1000 8315
= 7 666
imp 8317 89
all 8318
imp 8319 89
* 4742 17
s 8321
= 6086 8322
imp 8323 89
all 8324
imp 8325 89
imp 8320 8326
all 8327
imp 8328 89
all 8329
imp 8330 89
* 497 5
= 8332 6298
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
all 8337
= 113 112
imp 8339 89
all 8340
imp 8341 89
* 619 5
= 8343 6309
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 275 8350
imp 6237 8351
imp 4740 8352
imp 1489 8353
imp 4271 1302
imp 220 8355
all 8356
* 790 5
s 6334
= 8358 8359
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 492 8366
imp 4863 8367
imp 8357 8368
imp 1493 8369
all 8370
= 216 624
imp 8372 89
all 8373
imp 8374 89
imp 477 1392
imp 220 8376
all 8377
* 823 5
* 3944 1
s 8380
= 8379 8381
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 492 8388
imp 488 8389
imp 8378 8390
imp 8375 8391
all 8392
all 8393
spec 513 112 1000
spec 8394 17 8395
spec 8371 17 8396
spec 8354 5 8397
mp 473 8398 1000
mp 484 8399 1000
spec 92 17 1000
mp 8342 8400 8401
mp 845 8402 1000
= 7 668
imp 8404 89
all 8405
imp 8406 89
* 6439 17
s 8408
= 6471 8409
imp 8410 89
all 8411
imp 8412 89
imp 8407 8413
all 8414
imp 8415 89
all 8416
imp 8417 89
= 7 894
imp 8419 89
all 8420
imp 8421 89
* 5007 1
* 5038 17
s 8424
= 8423 8425
imp 8426 89
all 8427
imp 8428 89
imp 8422 8429
all 8430
imp 8431 89
all 8432
imp 8433 89
* 127 8409
+ 8435 17
* 6439 8436
s 8437
= 6471 8438
imp 8439 89
all 8440
imp 8441 89
imp 8407 8442
all 8443
* 17 6298
+ 8445 1
spec 8432 8446 1000
* 823 1
= 8448 5
imp 8449 89
all 8450
imp 8451 89
s 6547
* 6135 8453
* 112 8453
+ 8455 5
* 4742 8456
s 8457
= 1 8438
* 6439 1
s 8460
* 127 8461
+ 8462 1
* 6439 8463
s 8464
* 6441 8461
= 8465 8466
* 5038 1
s 8468
* 5 8469
+ 8470 1
* 5038 8471
s 8472
* 5038 5
s 8474
* 8475 8469
= 8473 8476
all 8477
spec 524 4742 1000
spec 8478 112 8479
spec 8467 5 8480
refl 8458
law 8482
subst 8459 8458 8454 8481 8483
imp 1192 89
* 6441 8409
= 6471 8486
imp 8487 89
all 8488
imp 8489 89
* 5038 344
s 8491
= 8448 8492
imp 8493 89
all 8494
imp 8495 89
* 8492 5
= 8448 8497
imp 8498 89
all 8499
imp 8500 89
imp 8496 8501
= 6391 17
imp 8503 89
all 8504
imp 8505 89
= 6391 69
imp 8507 89
all 8508
imp 8509 89
imp 8506 8510
all 8511
* 193 617
s 8513
spec 400 8514 1000
spec 8512 6135 8515
spec 8502 8453 8516
= 7 344
imp 8518 89
all 8519
imp 8520 89
= 8423 8492
imp 8522 89
all 8523
imp 8524 89
imp 6468 8525
spec 8526 1 1000
spec 209 127 6023
spec 403 1 1000
spec 402 127 8529
mp 8407 8530 1000
mp 4107 8528 8531
mp 8485 8532 1000
mp 8521 8527 8533
mp 6475 8517 8534
mp 8490 1000 8535
intro 8536
* 5038 112
s 8538
* 8492 8539
= 8423 8540
imp 8541 89
all 8542
imp 8543 89
subst 1030 1 127 1000 5612
* 894 795
s 8546
* 8547 1
= 8548 5
imp 8549 89
all 8550
imp 8551 89
* 8453 6135
= 1 8486
* 6441 1
* 1 6441
= 8555 8556
spec 66 6135 1000
spec 8557 8453 8558
refl 8454
law 8560
subst 8554 8454 8553 8559 8561
* 3914 1
= 8563 8409
imp 8564 89
all 8565
imp 8566 89
= 8548 8539
imp 8568 89
all 8569
imp 8570 89
* 8539 5
= 8548 8572
imp 8573 89
all 8574
imp 8575 89
imp 8571 8576
* 2654 828
s 8578
* 8579 1
= 8580 17
imp 8581 89
all 8582
imp 8583 89
= 8580 69
imp 8585 89
all 8586
imp 8587 89
imp 8584 8588
all 8589
spec 400 3885 1000
spec 8590 8453 8591
spec 8577 6135 8592
* 3885 17
= 8594 8453
spec 8565 17 1000
mp 8595 8596 1000
intro 8597
mp 8567 8593 8598
subst 8552 8553 8454 8562 8599
subst 8544 127 1 8545 8600
mp 8490 1000 8601
intro 8602
mp 8485 8537 8603
intro 8604
dne 8605
subst 8452 8454 8458 8484 8606
intro 8607
gen 8608
mp 8444 8447 8609
intro 8610
mp 8434 1000 8611
intro 8612
gen 8613
mp 8335 1000 8614
intro 8615
dne 8616
mp 8418 1000 8617
intro 8618
gen 8619
mp 8338 8403 8620
intro 8621
dne 8622
mp 8331 1000 8623
intro 8624
gen 8625
mp 8249 8316 8626
intro 8627
dne 8628
intro 8629
intro 8630
gen 8631
mp 8264 8312 8632
mp 8252 8256 8633
intro 8634
intro 8635
gen 8636
gen 8637
mp 552 8245 8638
intro 8639
s 148
* 17 8641
+ 8642 5
* 112 8643
s 8644
= 8645 1
* 5 1140
* 1 8647
+ 2693 7343
+ 8648 8649
+ 51 8650
s 276
* 8652 8641
= 1 8653
= 8653 1
+ 51 7343
+ 51 2693
* 8656 8657
+ 51 7322
+ 51 7320
* 8659 8660
= 8661 1
+ 8648 7343
+ 8657 8663
* 5 7324
+ 8665 7322
+ 8660 8666
= 8667 1
+ 2693 8663
+ 51 8669
+ 7320 8666
+ 51 8671
= 8672 216
+ 8665 1
+ 7320 8674
+ 7320 1
+ 8665 8676
= 8675 8677
+ 2897 8
+ 2897 1
+ 5 8680
= 8679 8681
all 8682
spec 34 2693 1000
spec 8683 8648 8684
spec 8678 7343 8685
refl 8670
law 8687
subst 8673 8669 8650 8686 8688
+ 8660 1
+ 51 8676
= 8690 8691
+ 6876 1
= 8693 8150
all 8694
spec 23 51 1000
spec 8695 2693 8696
spec 8692 8663 8697
subst 8668 8670 8651 8689 8698
* 51 8657
* 7343 8657
+ 8700 8701
* 51 8660
* 7322 8660
+ 8703 8704
= 8705 1
+ 8657 8701
+ 8660 8704
= 8708 8690
= 8704 1
+ 7343 8648
+ 7322 1
+ 1 7322
= 8712 8713
spec 15 7343 1000
spec 8714 8648 8715
* 7343 2693
+ 7631 8717
* 7322 51
* 7322 7320
+ 8719 8720
= 8721 1
+ 7343 8717
+ 7322 8720
= 8724 8712
= 8720 1
* 1 1140
* 5 8727
* 5 1553
* 17 8729
= 8730 1
* 64 1140
spec 7640 1140 7641
* 59 1140
* 69 1553
* 1 1553
= 8735 8736
= 70 2693
spec 66 5 1000
spec 8738 1 8739
refl 8734
law 8741
subst 8737 59 64 8740 8742
= 1 8735
* 148 1
* 112 59
= 8745 8746
all 8747
spec 86 5 1000
spec 8748 1 8749
spec 84 1140 8750
subst 8744 8734 8728 8751 8742
subst 8731 8734 8732 8743 8752
subst 8731 8732 8648 8733 8753
* 17 2693
* 5 8755
* 112 7320
* 17 8757
= 8758 70
= 8757 1
* 2693 17
* 7320 1
* 5 389
= 8762 8763
spec 85 17 7189
spec 8764 17 8765
* 70 17
* 148 112
= 8768 7807
= 389 7807
spec 66 17 1000
spec 8770 1 8771
refl 8767
law 8773
subst 8769 70 2693 8772 8774
= 1 8768
spec 7570 1 7571
spec 8747 17 8777
subst 8776 8767 8755 8778 8774
subst 8760 8767 8761 8775 8779
subst 8760 8761 8727 8766 8780
refl 8756
law 8782
subst 8759 8755 8727 8781 8783
* 17 389
= 7658 8785
spec 8748 17 8749
spec 8786 2693 8787
subst 8726 8756 8728 8784 8788
subst 8726 8728 8648 8754 8789
refl 8723
law 8791
subst 8725 8717 8648 8790 8792
+ 1 8720
= 8721 8794
spec 53 7343 1000
refl 8718
law 8797
subst 8795 7631 7343 8796 8798
subst 8722 8723 8711 8793 8799
* 7322 216
+ 8719 7658
= 8801 8802
* 7345 8
* 7345 5
+ 8805 7564
= 8804 8806
all 8807
spec 74 7343 1000
spec 8808 51 8809
spec 8803 2693 8810
subst 8710 8718 8711 8800 8811
subst 8710 8711 8663 8716 8812
refl 8707
law 8814
subst 8709 8701 8663 8813 8815
+ 1 8704
= 8705 8817
= 8703 1
* 51 51
* 51 2693
+ 8820 8821
* 51 7320
+ 8820 8823
= 8824 1
+ 51 8821
+ 51 8823
= 8827 216
spec 56 2693 1000
refl 8826
law 8830
subst 8828 8821 2693 8829 8831
+ 1 8823
= 8824 8833
spec 56 51 1000
refl 8822
law 8836
subst 8834 8820 51 8835 8837
subst 8825 8826 8657 8832 8838
* 51 216
+ 8820 55
= 8840 8841
spec 8119 51 8120
spec 8842 2693 8843
subst 8819 8822 8657 8839 8844
refl 8702
law 8846
subst 8818 8700 8657 8845 8847
subst 8706 8707 8664 8816 8848
* 8659 1
+ 55 7658
= 8850 8851
spec 6880 7343 6881
spec 8852 8657 8853
subst 8662 8702 8664 8849 8854
subst 8662 8664 8651 8699 8855
* 8656 515
* 8659 8641
= 8858 8850
= 8641 1
+ 2693 51
+ 1 7320
= 8676 8862
spec 15 2693 1000
spec 8863 51 8864
s 2693
+ 7320 51
= 1 8867
= 8867 1
+ 2693 0
s 8870
+ 7320 0
s 8872
= 8873 193
add0 2693
law 8875
refl 8871
law 8877
subst 8874 8870 2693 8876 8878
addS 2693 0
law 8880
subst 8869 8871 8866 8879 8881
refl 8861
law 8883
subst 8868 8861 8866 8882 8884
= 8641 193
refl 515
law 8887
subst 8886 70 2693 8772 8888
subst 8860 8866 8861 8885 8889
subst 8860 8861 8657 8865 8890
refl 8857
law 8892
subst 8859 515 8657 8891 8893
* 1 8641
= 8653 8895
= 8652 1
+ 7343 51
spec 8714 51 8715
s 7343
+ 7322 51
= 1 8901
= 8901 1
+ 7343 0
s 8904
+ 7322 0
s 8906
= 8907 193
add0 7343
law 8909
refl 8905
law 8911
subst 8908 8904 7343 8910 8912
addS 7343 0
law 8914
subst 8903 8905 8900 8913 8915
refl 8898
law 8917
subst 8902 8898 8900 8916 8918
= 8652 193
spec 8770 5 8771
refl 520
law 8922
subst 8920 69 7343 8921 8923
subst 8897 8900 8898 8919 8924
subst 8897 8898 8656 8899 8925
refl 521
law 8927
subst 8896 520 8656 8926 8928
subst 8655 8857 8658 8894 8929
subst 8655 8658 8651 8856 8930
subst 8654 521 8651 8931 8928
+ 8650 51
+ 7320 7322
+ 8665 8934
+ 8935 51
= 8936 1
+ 51 8649
+ 8648 8938
+ 8665 216
+ 51 8674
= 8940 8941
* 17 7347
+ 8943 8
+ 8943 1
+ 5 8945
= 8944 8946
all 8947
spec 34 8648 1000
spec 8948 51 8949
spec 8942 8649 8950
+ 8649 51
+ 8648 8952
+ 8934 51
+ 8665 8954
= 8955 8674
= 8954 1
+ 2693 8656
+ 7320 216
= 8959 8691
spec 8683 51 8684
spec 8960 7343 8961
+ 2693 8898
+ 7320 8901
= 8964 8676
refl 8963
law 8966
subst 8965 8898 8656 8899 8967
+ 8934 1
+ 7320 8712
= 8969 8970
+ 2897 5
+ 8972 1
= 8973 8679
all 8974
spec 23 2693 1000
spec 8975 7343 8976
spec 8971 51 8977
subst 8957 8963 8958 8968 8978
subst 8957 8958 8938 8962 8979
refl 8953
law 8981
subst 8956 8952 8938 8980 8982
+ 8935 1
+ 8665 8969
= 8984 8985
+ 8943 5
+ 8987 1
= 8988 8944
all 8989
spec 23 8648 1000
spec 8990 8649 8991
spec 8986 51 8992
subst 8937 8953 8939 8983 8993
subst 8937 8939 8651 8951 8994
s 8650
= 1 8936
+ 8650 0
s 8998
+ 8935 0
s 9000
= 9001 193
add0 8650
law 9003
refl 8999
law 9005
subst 9002 8998 8650 9004 9006
addS 8650 0
law 9008
subst 8937 8999 8996 9007 9009
refl 8933
law 9011
subst 8997 8933 8996 9010 9012
= 8645 193
= 8644 1
* 1 7343
+ 9016 5
+ 1 9017
* 17 9018
* 5 7322
+ 9020 17
+ 5 9021
* 112 9022
= 9023 1
* 17 9017
+ 70 9025
* 112 9021
+ 148 9027
= 9028 1
+ 2693 9025
+ 7320 9027
= 9031 8676
= 9027 1
* 17 9016
+ 9034 69
* 112 9020
+ 9036 276
= 9037 1
+ 8648 69
+ 8665 276
= 9040 8674
refl 9039
law 9042
subst 9041 69 7343 8921 9043
+ 1 276
= 9037 9045
= 9036 1
* 17 7343
* 1 9048
* 5 8007
= 9050 59
= 8007 1
* 7343 17
spec 8786 17 8787
* 69 17
= 8013 7807
refl 9055
law 9057
subst 9056 69 7343 8921 9058
= 1 8013
* 276 1
* 112 70
= 9061 9062
spec 7570 5 7571
spec 9063 17 9064
subst 9060 9055 9048 9065 9058
subst 9052 9055 9053 9059 9066
subst 9052 9053 8647 9054 9067
refl 9049
law 9069
subst 9051 9048 8647 9068 9070
* 2693 7343
spec 8764 7343 8765
* 70 7343
* 148 7322
= 9075 7323
refl 9074
law 9077
subst 9076 70 2693 8772 9078
= 1 9075
spec 8747 7343 8777
subst 9080 9074 9034 9081 9078
subst 9047 9074 9072 9079 9082
subst 9047 9072 9049 9073 9083
subst 9047 9049 8648 9071 9084
refl 9035
law 9086
subst 9046 9034 8648 9085 9087
subst 9038 9039 8663 9044 9088
+ 9020 1
* 112 9090
+ 9036 389
= 9091 9092
spec 7537 9016 7538
spec 9093 5 9094
subst 9033 9035 8663 9089 9095
refl 9030
law 9097
subst 9032 9025 8663 9096 9098
+ 1 9027
= 9028 9100
refl 9026
law 9102
subst 9101 70 2693 8772 9103
subst 9029 9030 8669 9099 9104
spec 7537 1 7538
spec 6731 9017 9106
subst 9024 9026 8669 9105 9107
subst 9024 8669 8650 8686 9108
= 8644 389
= 8643 1
+ 9017 1
+ 9021 5
= 9113 1
+ 9016 13
+ 9020 8
+ 5 9090
= 9116 9117
* 17 7345
+ 9119 8
+ 9119 1
+ 5 9121
= 9120 9122
all 9123
spec 34 9016 1000
spec 9124 1 9125
spec 9118 5 9126
+ 9016 8
+ 9020 18
= 9129 9090
refl 9128
law 9131
subst 9130 8 13 6919 9132
+ 9021 1
+ 9020 25
= 9134 9135
+ 9119 5
+ 9137 1
= 9138 9120
all 9139
spec 23 9016 1000
spec 9140 5 9141
spec 9136 1 9142
subst 9114 9128 9115 9133 9143
subst 9114 9115 9018 9127 9144
= 8643 13
= 8642 1
* 5 8657
* 17 8660
= 9149 1
+ 5 9016
spec 6049 9016 6050
* 5 2693
+ 1802 9153
* 17 7320
+ 6718 9155
= 9156 1
+ 5 9153
+ 17 9155
= 9159 25
= 9155 1
* 64 17
spec 7640 17 7641
* 59 17
* 69 112
= 9165 7807
refl 9164
law 9167
subst 9166 59 64 8740 9168
= 1 9165
spec 84 17 8750
subst 9170 9164 9153 9171 9168
subst 9161 9164 9162 9169 9172
subst 9161 9162 9016 9163 9173
refl 9158
law 9175
subst 9160 9153 9016 9174 9176
+ 1 9155
= 9156 9178
refl 9154
law 9180
subst 9179 1802 5 6741 9181
subst 9157 9158 9151 9177 9182
spec 6748 2693 6749
subst 9150 9154 9151 9183 9184
subst 9150 9151 9017 9152 9185
= 8642 70
refl 516
law 9188
subst 9187 515 8657 8891 9189
subst 9147 9148 9017 9186 9190
refl 517
law 9192
subst 9146 516 9017 9191 9193
subst 9111 9112 9018 9145 9194
refl 518
law 9196
subst 9110 517 9018 9195 9197
subst 9015 9019 8650 9109 9198
refl 519
law 9200
subst 9014 518 8650 9199 9201
subst 8646 8996 8933 9013 9202
subst 8646 8933 8651 8995 9203
subst 8646 8651 521 8932 9204
gen 9205
gen 9206
gen 9207
mp 525 8640 9208
intro 9209
* 3218 5
* 3885 1
s 9212
= 9211 9213
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
= 58 344
imp 9221 89
all 9222
spec 4739 193 1000
spec 226 1 1000
mp 226 9224 9225
= 113 127
imp 9227 89
all 9228
imp 9229 89
imp 740 186
imp 4582 9231
spec 8297 17 8298
spec 9232 112 9233
+ 193 5
= 9235 17
spec 248 5 1000
+ 6 17
= 9238 1
+ 51 13
+ 168 5
= 1 9241
= 9241 1
+ 51 17
+ 9244 5
= 9245 1
+ 51 18
= 9247 216
refl 8150
law 9249
subst 9248 8 13 6919 9250
+ 9244 1
+ 51 25
= 9252 9253
spec 8695 5 8696
spec 9254 1 9255
subst 9246 8150 9240 9251 9256
= 9241 13
= 168 1
+ 5 51
spec 6049 51 6050
+ 17 51
= 1 9262
= 9262 1
+ 5 0
s 9265
+ 17 0
s 9267
= 9268 193
add0 5
law 9270
refl 9266
law 9272
subst 9269 9265 5 9271 9273
addS 5 0
law 9275
subst 9264 9266 6 9274 9276
refl 9260
law 9278
subst 9263 9260 6 9277 9279
subst 9259 9260 6876 9261 9280
refl 7
law 9282
subst 9258 6 6876 9281 9283
subst 9243 8693 9240 9257 9284
subst 9242 7 9240 9285 9283
+ 216 5
spec 8695 1 8696
spec 8694 5 9288
= 9238 42
= 6 1
+ 1 51
spec 15 1 1000
spec 14 51 9293
= 1 9260
= 9260 1
s 1814
= 9266 193
refl 9297
law 9299
subst 9298 1814 1 1816 9300
addS 1 0
law 9302
subst 9296 9297 193 9301 9303
refl 9292
law 9305
subst 9295 9292 193 9304 9306
subst 9291 9292 216 9294 9307
refl 9235
law 9309
subst 9290 193 216 9308 9310
subst 9239 9287 9240 9289 9311
subst 9239 9240 7 9286 9312
subst 9239 7 17 1000 9313
mp 9236 9237 9314
intro 9315
mp 250 9234 9316
mp 9230 9317 1000
mp 275 9226 9318
* 4885 5
s 8563
= 9320 9321
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
all 9326
imp 9327 89
* 3218 1
* 3217 3217
* 3217 9330
s 9331
= 9329 9332
imp 9333 89
all 9334
= 216 3217
imp 9336 89
all 9337
imp 9338 89
spec 461 493 1000
= 216 673
imp 9341 89
all 9342
imp 9343 89
imp 220 9344
imp 6245 9345
spec 387 168 1000
spec 9346 344 9347
mp 6241 9348 6276
mp 1493 9349 1000
mp 9339 9340 9350
* 668 795
s 9352
* 9353 5
s 8548
= 9354 9355
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
* 666 17
* 666 4884
* 9363 9364
+ 9365 5
* 4885 9366
= 9367 9321
imp 9368 89
all 9369
imp 9370 89
* 228 5
* 228 3217
* 9372 9373
+ 9374 1
spec 9360 9375 1000
* 3218 9375
* 3885 9374
s 9378
= 9377 9379
spec 9369 9374 1000
= 9367 1
* 3218 9374
+ 9383 9329
* 4885 9365
+ 9385 9320
= 9386 1
+ 9383 9332
* 4884 4884
* 4884 9389
s 9390
+ 9385 9391
= 9392 1
* 618 9374
s 9394
+ 9383 9395
* 3798 9365
s 9397
+ 9385 9398
= 9399 1
+ 3218 618
* 9401 9374
s 9402
+ 4885 3798
* 9404 9365
s 9405
* 1 9365
s 9407
= 9406 9408
= 1 3914
= 3914 1
+ 228 168
* 9412 617
s 9413
+ 666 228
* 9415 624
s 9416
= 9417 1
+ 3217 618
s 9419
= 1 9404
+ 4885 1
+ 4884 1
s 9423
= 9422 9424
spec 11 3217 1000
spec 9425 618 9426
refl 9401
law 9428
subst 9421 9401 9420 9427 9429
= 9417 193
* 9415 1
+ 676 233
= 9432 9433
+ 668 5
* 9435 1
+ 5486 59
= 9436 9437
all 9438
spec 80 228 1000
spec 9439 168 9440
spec 9434 617 9441
refl 9414
law 9443
subst 9431 9413 9419 9442 9444
subst 9418 9420 9401 9430 9445
s 2164
= 3914 9447
+ 228 17
s 9449
= 1 9415
addS 228 17
law 9452
refl 9412
law 9454
subst 9451 9412 9450 9453 9455
= 668 193
+ 666 112
= 1 9458
refl 9449
law 9460
subst 9459 9449 127 1000 9461
refl 666
law 9463
subst 9457 127 9449 9462 9464
subst 6887 9450 9412 9456 9465
refl 3885
law 9467
subst 9448 666 9412 9466 9468
subst 9411 9414 9401 9446 9469
subst 9410 3885 9401 9470 9468
refl 9403
law 9472
subst 9409 9401 3885 9471 9473
+ 9383 9394
s 9475
+ 9385 9397
s 9477
= 9478 193
= 1 9405
* 9404 1
* 4885 1
* 3798 1
+ 9482 9483
= 9481 9484
+ 9353 5
* 9486 1
* 9353 1
+ 9488 59
= 9487 9489
all 9490
spec 80 3218 1000
spec 9491 618 9492
spec 9485 9374 9493
refl 9402
law 9495
subst 9480 9402 9475 9494 9496
refl 9476
law 9498
subst 9479 9475 9402 9497 9499
addS 9383 9394
law 9501
subst 9400 9476 9403 9500 9502
subst 9400 9403 9379 9474 9503
+ 9385 193
= 9392 9505
= 1 9397
= 9397 1
* 168 9372
* 617 9373
* 9509 9510
* 624 9364
* 1 9512
= 9513 9390
* 228 9363
= 1 9515
= 9515 1
* 168 5
* 228 9518
* 228 17
* 666 9520
= 9521 676
refl 9519
law 9523
subst 9522 9518 617 1000 9524
+ 9020 7320
+ 7343 9526
+ 5 9527
= 1 9521
= 9521 1
+ 5 7343
* 1716 9531
* 6858 7326
= 9533 1
+ 9531 9526
+ 7326 1
+ 17 8712
= 9536 9537
spec 6629 7343 6630
spec 9538 9526 9539
* 51 9531
* 112 9531
+ 9541 9542
* 51 7326
* 127 7326
+ 9544 9545
= 9546 1
+ 9531 9542
+ 7326 9545
= 9549 9536
= 9545 1
+ 7320 9020
+ 1 2897
= 8680 9553
spec 15 7320 1000
spec 9554 9020 9555
* 112 7343
+ 148 9557
* 127 7322
+ 146 9559
= 9560 1
+ 7320 9557
+ 2897 9559
= 9563 8680
= 9559 1
* 5 276
* 17 7315
= 9567 70
refl 9566
law 9569
subst 9568 276 7322 7712 9570
* 7320 17
* 2897 1
* 17 7192
= 9573 9574
spec 8748 112 8749
spec 9575 17 9576
* 148 17
* 146 112
= 9579 7807
refl 9578
law 9581
subst 9580 148 7320 8048 9582
= 1 9579
* 146 1
* 127 70
= 9585 9586
spec 8023 5 8024
spec 9587 17 9588
subst 9584 9578 9557 9589 9582
subst 9565 9578 9572 9583 9590
subst 9565 9572 9566 9577 9591
subst 9565 9566 9020 9571 9592
refl 9562
law 9594
subst 9564 9557 9020 9593 9595
+ 1 9559
= 9560 9597
refl 9558
law 9599
subst 9598 148 7320 8048 9600
subst 9561 9562 9552 9596 9601
* 127 25
+ 146 7192
= 9603 9604
* 344 8
+ 942 944
= 9606 9607
all 9608
spec 74 112 1000
spec 9609 5 9610
spec 9605 7343 9611
subst 9551 9558 9552 9602 9612
subst 9551 9552 9526 9556 9613
refl 9548
law 9615
subst 9550 9542 9526 9614 9616
+ 1 9545
= 9546 9618
= 9544 1
* 51 7343
+ 310 9621
+ 3108 8094
= 9623 1
+ 5 9621
+ 17 8094
= 9626 25
spec 56 7343 1000
refl 9625
law 9629
subst 9627 9621 7343 9628 9630
+ 1 8094
= 9623 9632
refl 9622
law 9634
subst 9633 310 5 8108 9635
subst 9624 9625 9531 9631 9636
spec 8115 7343 8121
subst 9620 9622 9531 9637 9638
refl 9543
law 9640
subst 9619 9541 9531 9639 9641
subst 9547 9548 9535 9617 9642
spec 8216 9531 8217
subst 9534 9543 9535 9643 9644
subst 9534 9535 9528 9540 9645
* 1716 9518
* 6858 9520
= 9648 8214
= 9520 1
* 9244 5
* 1716 17
= 9652 1
+ 310 69
+ 3108 276
= 9655 1
+ 5 69
+ 17 276
= 9658 25
refl 9657
law 9660
subst 9659 69 7343 8921 9661
= 9655 9045
refl 9654
law 9664
subst 9663 310 5 8108 9665
subst 9656 9657 9531 9662 9666
= 8195 8198
spec 6880 17 6881
spec 9668 5 9669
subst 9653 9654 9531 9667 9670
= 9520 2693
= 228 1
spec 2237 51 2238
= 1 1613
= 1613 1
= 1728 193
add0 17
law 9678
refl 9268
law 9680
subst 9677 9267 17 9679 9681
addS 17 0
law 9683
subst 9676 9268 168 9682 9684
refl 9262
law 9686
subst 9675 9262 168 9685 9687
subst 9673 9262 9244 9674 9688
refl 9518
law 9690
subst 9672 168 9244 9689 9691
subst 9650 9651 9531 9671 9692
refl 9647
law 9694
subst 9649 9518 9531 9693 9695
* 1 9520
= 9521 9697
subst 9698 228 1716 1741 9524
subst 9530 9647 9532 9696 9699
subst 9530 9532 9528 9646 9700
subst 9529 9519 9528 9701 9524
+ 5 7320
* 9244 9703
+ 17 2897
* 1716 9705
= 9706 1
+ 7343 9020
+ 9703 9708
+ 7322 9119
+ 9705 9710
= 9711 1
+ 7320 9708
+ 5 9713
+ 2897 9710
+ 17 9715
= 9716 25
= 9715 1
+ 7343 9552
+ 2897 9119
+ 7322 9720
= 9721 8712
refl 9719
law 9723
subst 9722 9552 9526 9556 9724
+ 2897 8712
+ 7322 8680
= 9726 9727
+ 902 8
+ 902 1
+ 5 9730
= 9729 9731
all 9732
spec 34 7320 1000
spec 9733 7343 9734
spec 9728 9020 9735
subst 9718 9719 9527 9725 9736
refl 9714
law 9738
subst 9717 9713 9527 9737 9739
+ 9705 1
+ 17 8680
= 9741 9742
spec 6629 7320 6630
spec 9743 9708 9744
subst 9712 9714 9528 9740 9745
* 51 9703
* 17 9703
+ 9747 9748
* 51 9705
* 112 9705
+ 9750 9751
= 9752 1
+ 9703 9748
+ 9705 9751
= 9755 9741
= 9751 1
+ 69 9155
* 112 2897
+ 276 9759
= 9760 1
+ 7343 9155
+ 7322 9759
= 9763 8712
= 9759 1
* 7343 112
spec 8786 112 8787
* 276 127
= 9768 7184
refl 9165
law 9770
subst 9769 69 7343 8921 9771
= 1 9768
spec 9063 112 9064
subst 9773 9165 9155 9774 9771
subst 9765 9165 9766 9772 9775
subst 9765 9766 9020 9767 9776
refl 9762
law 9778
subst 9764 9155 9020 9777 9779
+ 1 9759
= 9760 9781
refl 9758
law 9783
subst 9782 69 7343 8921 9784
subst 9761 9762 9708 9780 9785
* 112 25
+ 276 389
= 9787 9788
spec 7537 5 7538
spec 9789 7320 9790
subst 9757 9758 9708 9786 9791
refl 9754
law 9793
subst 9756 9748 9708 9792 9794
+ 1 9751
= 9752 9796
= 9750 1
+ 310 8823
* 51 2897
+ 3108 9800
= 9801 1
+ 5 8823
+ 17 9800
= 9804 25
spec 56 7320 1000
refl 9803
law 9807
subst 9805 8823 7320 9806 9808
+ 1 9800
= 9801 9810
refl 9799
law 9812
subst 9811 310 5 8108 9813
subst 9802 9803 9703 9809 9814
spec 8115 7320 8121
subst 9798 9799 9703 9815 9816
refl 9749
law 9818
subst 9797 9747 9703 9817 9819
subst 9753 9754 9709 9795 9820
spec 9668 9703 9669
subst 9707 9749 9709 9821 9822
subst 9707 9709 9528 9746 9823
* 9244 9372
* 1716 9363
= 9826 8195
= 9363 1
* 1716 5
* 6858 17
= 9830 1
+ 310 148
+ 3108 146
= 9833 1
+ 5 148
+ 17 146
= 9836 25
refl 9835
law 9838
subst 9837 148 7320 8048 9839
+ 1 146
= 9833 9841
refl 9832
law 9843
subst 9842 310 5 8108 9844
subst 9834 9835 9703 9840 9845
spec 8216 5 8217
subst 9831 9832 9703 9846 9847
= 9363 2693
refl 9372
law 9850
subst 9849 228 1716 1741 9851
subst 9828 9829 9703 9848 9852
refl 9825
law 9854
subst 9827 9372 9703 9853 9855
* 1 9363
= 9515 9857
refl 9509
law 9859
subst 9858 168 9244 9689 9860
subst 9517 9825 9704 9856 9861
subst 9517 9704 9528 9824 9862
subst 9517 9528 9519 9702 9863
subst 9517 9519 3217 9525 9864
subst 9516 9509 3217 9865 9860
* 4884 1
= 9867 9390
= 1 9512
= 9512 1
* 617 228
* 9871 3217
* 624 666
* 9873 4884
* 1 4884
= 9874 9875
= 1265 2164
spec 66 617 1000
spec 9877 228 9878
refl 9872
law 9880
subst 9876 9871 3217 9879 9881
= 1 9874
* 9873 1
* 624 676
= 9884 9885
* 1352 1
* 795 59
= 9887 9888
all 9889
spec 86 617 1000
spec 9890 228 9891
spec 9886 3217 9892
subst 9883 9872 9510 9893 9881
subst 9870 9872 9330 9882 9894
refl 9510
law 9896
subst 9869 9510 9330 9895 9897
refl 9331
law 9899
subst 9868 9330 9510 9898 9900
subst 9514 3217 9509 9866 9901
* 9363 1
* 3798 9903
* 9515 1265
= 9904 9905
* 3844 59
* 673 1354
= 9907 9908
all 9909
* 5482 59
* 1236 70
= 9911 9912
all 9913
all 9914
spec 468 168 1000
spec 9915 617 9916
spec 9910 9372 9917
spec 9906 9373 9918
subst 9508 9511 9331 9902 9919
refl 9394
law 9921
subst 9507 9394 9331 9920 9922
refl 9388
law 9924
subst 9506 9331 9394 9923 9925
subst 9393 9396 9379 9504 9926
+ 9385 1
= 9386 9928
refl 9384
law 9930
subst 9929 9329 9332 1000 9931
subst 9387 9388 9379 9927 9932
+ 9365 1
* 4885 9934
+ 9385 9482
= 9935 9936
* 9353 8
+ 9354 9488
= 9938 9939
all 9940
spec 74 3218 1000
spec 9941 9374 9942
spec 9937 1 9943
subst 9382 9384 9379 9933 9944
mp 9380 9381 9945
intro 9946
mp 9371 9376 9947
intro 9948
mp 9362 1000 9949
intro 9950
gen 9951
mp 9335 9351 9952
intro 9953
dne 9954
mp 9328 1000 9955
intro 9956
gen 9957
mp 9223 9319 9958
intro 9959
dne 9960
mp 9220 1000 9961
intro 9962
gen 9963
mp 491 1000 9964
intro 9965
dne 9966
intro 9967
intro 9968
intro 9969
intro 9970
gen 9971
gen 9972
gen 9973
gen 9974
mp 514 9210 9975
intro 9976
* 7315 69
= 9978 1
* 112 83
* 112 69
* 127 9981
= 9982 1
* 112 7639
* 146 148
= 1 9985
spec 9587 70 9588
refl 464
law 9988
subst 9986 464 9984 9987 9989
= 9982 7192
= 9981 1
* 17 148
= 1 9993
= 9993 1
= 9993 70
refl 7639
law 9997
subst 9996 70 2693 8772 9998
subst 9995 9153 9016 9174 9999
subst 9994 7639 9016 10000 9998
* 17 64
= 9557 1
* 1 69
= 9566 59
refl 10004
law 10006
subst 10005 69 7343 8921 10007
* 2693 5
spec 8764 5 8765
* 70 5
= 9578 2693
refl 10011
law 10013
subst 10012 70 2693 8772 10014
= 1 9578
spec 8747 5 8777
subst 10016 10011 10002 10017 10014
subst 10003 10011 10009 10015 10018
subst 10003 10009 10004 10010 10019
subst 10003 10004 9016 10008 10020
= 9981 389
refl 83
law 10023
subst 10022 59 64 8740 10024
subst 9992 10002 9016 10021 10025
subst 9992 9016 7639 10001 10026
refl 9980
law 10028
subst 9991 83 7639 10027 10029
subst 9983 9984 464 9990 10030
spec 8022 59 8025
subst 9979 9980 464 10031 10032
gen 10033
gen 10034
gen 10035
gen 10036
mp 469 9977 10037
intro 10038
mp 220 1001 1000
* 168 1
* 17 1140
s 10042
= 10041 10043
imp 10044 89
all 10045
imp 10046 89
s 59
* 6 10048
= 10049 456
spec 10045 10048 1000
s 64
* 193 10052
* 1 1044
s 10054
= 10053 10055
* 6 5
s 10057
* 3472 10058
= 10059 1
+ 1044 10054
+ 1044 10061
+ 1044 10062
+ 1 10063
+ 1 10064
+ 1 10065
+ 51 10066
+ 51 10067
* 193 193
* 193 10069
s 10070
* 6 6
* 6 10072
s 10073
= 1 10074
= 10074 1
+ 10067 51
+ 454 455
+ 454 10078
+ 454 10079
+ 5 10080
+ 5 10081
+ 5 10082
+ 51 10083
+ 10084 51
= 10085 1
+ 10066 51
+ 51 10087
+ 10083 51
+ 51 10089
= 10090 216
= 10089 1
+ 51 10065
+ 1 10093
spec 8151 10065 8153
+ 10065 51
+ 1 10096
+ 10082 51
+ 5 10098
= 10099 8
= 10098 1
+ 51 10064
+ 1 10102
spec 8151 10064 8153
+ 10064 51
+ 1 10105
+ 10081 51
+ 5 10107
= 10108 8
= 10107 1
+ 51 10063
+ 1 10111
spec 8151 10063 8153
+ 10063 51
+ 1 10114
+ 10080 51
+ 5 10116
= 10117 8
= 10116 1
+ 51 10062
+ 1044 10120
+ 454 216
+ 454 1
+ 51 10123
= 10122 10124
+ 1140 8
+ 1140 1
+ 5 10127
= 10126 10128
all 10129
spec 34 1044 1000
spec 10130 51 10131
spec 10125 10062 10132
+ 10062 51
+ 1044 10134
+ 10079 51
+ 454 10136
= 10137 10123
= 10136 1
+ 51 10061
+ 1044 10140
spec 10125 10061 10132
+ 10061 51
+ 1044 10143
+ 10078 51
+ 454 10145
= 10146 10123
= 10145 1
+ 51 10054
+ 1044 10149
spec 10125 10054 10132
+ 10054 51
+ 1044 10152
+ 455 51
+ 454 10154
= 10155 10123
+ 455 1
+ 1 455
= 10157 10158
spec 15 10054 1000
spec 10159 51 10160
refl 10153
law 10162
subst 10156 10152 10149 10161 10163
+ 10078 1
+ 454 10157
= 10165 10166
+ 1140 5
+ 10168 1
= 10169 10126
all 10170
spec 23 1044 1000
spec 10171 10054 10172
spec 10167 51 10173
subst 10148 10153 10150 10164 10174
subst 10148 10150 10140 10151 10175
refl 10144
law 10177
subst 10147 10143 10140 10176 10178
+ 10079 1
+ 454 10165
= 10180 10181
spec 10171 10061 10172
spec 10182 51 10183
subst 10139 10144 10141 10179 10184
subst 10139 10141 10120 10142 10185
refl 10135
law 10187
subst 10138 10134 10120 10186 10188
+ 10080 1
+ 454 10180
= 10190 10191
spec 10171 10062 10172
spec 10192 51 10193
subst 10119 10135 10121 10189 10194
subst 10119 10121 10111 10133 10195
refl 10115
law 10197
subst 10118 10114 10111 10196 10198
+ 10081 1
+ 5 10190
= 10200 10201
spec 22 10063 6665
spec 10202 51 10203
subst 10110 10115 10112 10199 10204
subst 10110 10112 10102 10113 10205
refl 10106
law 10207
subst 10109 10105 10102 10206 10208
+ 10082 1
+ 5 10200
= 10210 10211
spec 22 10064 6665
spec 10212 51 10213
subst 10101 10106 10103 10209 10214
subst 10101 10103 10093 10104 10215
refl 10097
law 10217
subst 10100 10096 10093 10216 10218
+ 10083 1
+ 5 10210
= 10220 10221
spec 22 10065 6665
spec 10222 51 10223
subst 10092 10097 10094 10219 10224
subst 10092 10094 10067 10095 10225
refl 10088
law 10227
subst 10091 10087 10067 10226 10228
+ 10084 1
+ 51 10220
= 10230 10231
spec 8695 10066 8696
spec 10232 51 10233
subst 10086 10088 10068 10229 10234
s 10067
= 1 10085
+ 10067 0
s 10238
+ 10084 0
s 10240
= 10241 193
add0 10067
law 10243
refl 10239
law 10245
subst 10242 10238 10067 10244 10246
addS 10067 0
law 10248
subst 10086 10239 10236 10247 10249
refl 10077
law 10251
subst 10237 10077 10236 10250 10252
= 10074 193
= 10073 1
+ 1 1044
+ 1 10256
+ 51 10257
* 216 10258
+ 5 454
+ 5 10260
+ 51 10261
* 6876 10262
= 10263 1
+ 1 10062
+ 10258 10265
+ 5 10079
+ 10262 10267
= 10268 1
+ 10257 10265
+ 51 10270
+ 10261 10267
+ 51 10272
= 10273 216
= 10272 1
+ 10256 10265
+ 1 10276
+ 10260 10267
+ 5 10278
= 10279 8
= 10278 1
+ 1044 10265
+ 1 10282
+ 454 10267
+ 5 10284
= 10285 8
+ 454 8
+ 5 10123
= 10287 10288
spec 10130 1 10131
spec 10289 10062 10290
refl 10283
law 10292
subst 10286 10282 10064 10291 10293
+ 10260 1
= 10295 10288
spec 22 1044 6665
spec 10296 10265 10297
subst 10281 10283 10065 10294 10298
refl 10277
law 10300
subst 10280 10276 10065 10299 10301
+ 10261 1
+ 5 10295
= 10303 10304
spec 22 10256 6665
spec 10305 10265 10306
subst 10275 10277 10066 10302 10307
refl 10271
law 10309
subst 10274 10270 10066 10308 10310
+ 10262 1
+ 51 10303
= 10312 10313
spec 8695 10257 8696
spec 10314 10265 10315
subst 10269 10271 10067 10311 10316
* 51 10258
* 1 10258
+ 10318 10319
* 51 10262
* 5 10262
+ 10321 10322
= 10323 1
+ 10258 10319
+ 10262 10322
= 10326 10312
= 10322 1
* 1 10257
+ 52 10329
* 5 10261
+ 1802 10331
= 10332 1
+ 1 10329
+ 5 10331
= 10335 8
= 10331 1
* 1 10256
+ 1044 10338
* 5 10260
+ 454 10340
= 10341 10123
* 5 8
+ 454 59
= 10343 10344
spec 73 1 6769
spec 10345 1044 10346
refl 10339
law 10348
subst 10342 10338 10061 10347 10349
spec 10345 10256 10346
subst 10337 10339 10062 10350 10351
refl 10334
law 10353
subst 10336 10329 10062 10352 10354
+ 1 10331
= 10332 10356
refl 10330
law 10358
subst 10357 52 1 1808 10359
subst 10333 10334 10265 10355 10360
spec 6783 10257 6784
subst 10328 10330 10265 10361 10362
refl 10325
law 10364
subst 10327 10319 10265 10363 10365
+ 1 10322
= 10323 10367
= 10321 1
* 51 10257
+ 8820 10370
* 51 10261
+ 8820 10372
= 10373 1
+ 51 10370
+ 51 10372
= 10376 216
= 10372 1
* 51 10256
+ 55 10379
* 51 10260
+ 310 10381
= 10382 1
+ 1 10379
+ 5 10381
= 10385 8
= 10381 1
* 51 1044
+ 55 10388
* 51 454
+ 310 10390
= 10391 1
+ 1 10388
+ 5 10390
= 10394 8
spec 56 1044 1000
refl 10393
law 10397
subst 10395 10388 1044 10396 10398
+ 1 10390
= 10391 10400
refl 10389
law 10402
subst 10401 55 1 7250 10403
subst 10392 10393 10256 10399 10404
spec 8119 1 8120
spec 8118 1044 10406
subst 10387 10389 10256 10405 10407
refl 10384
law 10409
subst 10386 10379 10256 10408 10410
+ 1 10381
= 10382 10412
refl 10380
law 10414
subst 10413 55 1 7250 10415
subst 10383 10384 10257 10411 10416
spec 8118 10256 10406
subst 10378 10380 10257 10417 10418
refl 10375
law 10420
subst 10377 10370 10257 10419 10421
+ 1 10372
= 10373 10423
refl 10371
law 10425
subst 10424 8820 51 8835 10426
subst 10374 10375 10258 10422 10427
spec 8842 10257 8843
subst 10369 10371 10258 10428 10429
refl 10320
law 10431
subst 10368 10318 10258 10430 10432
subst 10324 10325 10266 10366 10433
spec 6880 1 6881
spec 6879 10258 10435
subst 10264 10320 10266 10434 10436
subst 10264 10266 10067 10317 10437
* 216 10069
* 6876 10072
= 10440 6877
= 10072 1
* 216 216
* 6876 6876
= 10444 1
+ 216 10256
spec 8694 10256 9288
* 1 216
+ 8840 10448
* 51 6876
* 5 6876
+ 10450 10451
= 10452 1
+ 216 10448
+ 6876 10451
= 10455 8693
= 10451 1
+ 52 1044
+ 1802 454
+ 1 454
= 10459 10460
refl 10458
law 10462
subst 10461 52 1 1808 10463
spec 6783 1 6784
subst 10457 10458 10256 10464 10465
refl 10454
law 10467
subst 10456 10448 10256 10466 10468
+ 1 10451
= 10452 10470
= 10450 1
+ 8820 310
= 10473 1
+ 51 55
+ 51 310
= 10476 216
refl 10475
law 10478
subst 10477 55 1 7250 10479
+ 1 310
= 10473 10481
refl 8841
law 10483
subst 10482 8820 51 8835 10484
subst 10474 10475 216 10480 10485
spec 8842 1 8843
subst 10472 8841 216 10486 10487
refl 10449
law 10489
subst 10471 8840 216 10488 10490
subst 10453 10454 10446 10469 10491
spec 6879 216 10435
subst 10445 10449 10446 10492 10493
subst 10445 10446 10258 10447 10494
* 216 193
* 6876 6
= 10497 6877
refl 10496
law 10499
subst 10498 193 216 9308 10500
* 1 6
= 10072 10502
refl 10069
law 10504
subst 10503 193 216 9308 10505
subst 10442 10496 10443 10501 10506
subst 10442 10443 10258 10495 10507
refl 10439
law 10509
subst 10441 10069 10258 10508 10510
* 1 10072
= 10073 10512
refl 10070
law 10514
subst 10513 193 216 9308 10515
subst 10255 10439 10259 10511 10516
subst 10255 10259 10067 10438 10517
refl 10071
law 10519
subst 10254 10070 10067 10518 10520
subst 10076 10236 10077 10253 10521
subst 10076 10077 10068 10235 10522
subst 10075 10071 10068 10523 10520
+ 51 216
+ 51 10256
* 10525 10526
+ 51 6876
+ 51 10260
* 10528 10529
= 10530 1
+ 1 10265
+ 51 10532
+ 10526 10533
+ 5 10267
+ 51 10535
+ 10529 10536
= 10537 1
+ 10256 10533
+ 51 10539
+ 10260 10536
+ 51 10541
= 10542 216
= 10541 1
+ 1044 10533
+ 1 10545
+ 454 10536
+ 5 10547
= 10548 8
= 10547 1
+ 1044 10532
+ 51 10551
+ 454 10535
+ 51 10553
= 10554 216
= 10553 1
spec 10289 10265 10290
subst 10556 10283 10065 10294 10557
refl 10552
law 10559
subst 10555 10551 10065 10558 10560
spec 10125 10532 10132
subst 10550 10552 10093 10561 10562
refl 10546
law 10564
subst 10549 10545 10093 10563 10565
spec 10296 10533 10297
subst 10544 10546 10094 10566 10567
subst 10544 10094 10067 10095 10568
refl 10540
law 10570
subst 10543 10539 10067 10569 10571
+ 10529 1
+ 51 10295
= 10573 10574
spec 8695 10256 8696
spec 10575 10533 10576
subst 10538 10540 10068 10572 10577
* 51 10526
* 216 10526
+ 10579 10580
* 51 10529
* 6876 10529
+ 10582 10583
= 10584 1
+ 10526 10580
+ 10529 10583
= 10587 10573
= 10583 1
+ 1 10061
+ 10526 10590
+ 5 10078
+ 10529 10592
= 10593 1
+ 10256 10590
+ 51 10595
+ 10260 10592
+ 51 10597
= 10598 216
= 10597 1
+ 1044 10590
+ 1 10601
+ 454 10592
+ 5 10603
= 10604 8
spec 10289 10061 10290
refl 10602
law 10607
subst 10605 10601 10265 10606 10608
spec 10296 10590 10297
subst 10600 10602 10532 10609 10610
refl 10596
law 10612
subst 10599 10595 10532 10611 10613
spec 10575 10590 10576
subst 10594 10596 10533 10614 10615
* 1 10526
+ 10579 10617
* 5 10529
+ 10582 10619
= 10620 1
+ 10526 10617
+ 10529 10619
= 10623 10573
= 10619 1
+ 52 10338
+ 1802 10340
= 10627 1
+ 1 10338
+ 5 10340
= 10630 8
refl 10629
law 10632
subst 10631 10338 10061 10347 10633
+ 1 10340
= 10627 10635
refl 10626
law 10637
subst 10636 52 1 1808 10638
subst 10628 10629 10590 10634 10639
spec 6783 10256 6784
subst 10625 10626 10590 10640 10641
refl 10622
law 10643
subst 10624 10617 10590 10642 10644
+ 1 10619
= 10620 10646
= 10582 1
+ 8820 10379
+ 8820 10381
= 10650 1
+ 51 10379
+ 51 10381
= 10653 216
refl 10652
law 10655
subst 10654 10379 10256 10408 10656
= 10650 10412
refl 10649
law 10659
subst 10658 8820 51 8835 10660
subst 10651 10652 10526 10657 10661
spec 8842 10256 8843
subst 10648 10649 10526 10662 10663
refl 10618
law 10665
subst 10647 10579 10526 10664 10666
subst 10621 10622 10591 10645 10667
spec 6879 10526 10435
subst 10589 10618 10591 10668 10669
subst 10589 10591 10533 10616 10670
refl 10586
law 10672
subst 10588 10580 10533 10671 10673
+ 1 10583
= 10584 10675
refl 10581
law 10677
subst 10676 10579 10526 10664 10678
subst 10585 10586 10534 10674 10679
* 10528 1
+ 55 6877
= 10681 10682
spec 6880 216 6881
spec 10683 10526 10684
subst 10531 10581 10534 10680 10685
subst 10531 10534 10068 10578 10686
* 193 1
s 10688
* 10525 10689
* 10528 10058
= 10691 10681
= 10058 1
+ 10256 51
+ 10260 51
= 10695 1
+ 51 1044
+ 1 10697
spec 8151 1044 8153
+ 1 1643
+ 454 51
+ 5 10701
= 10702 8
= 10123 10460
spec 15 1044 1000
spec 10704 51 10705
refl 10700
law 10707
subst 10703 1643 10697 10706 10708
spec 10296 51 10297
subst 10696 10700 10698 10709 10710
subst 10696 10698 10526 10699 10711
s 10256
= 1 10695
+ 10256 0
s 10715
+ 10260 0
s 10717
= 10718 193
add0 10256
law 10720
refl 10716
law 10722
subst 10719 10715 10256 10721 10723
addS 10256 0
law 10725
subst 10696 10716 10713 10724 10726
refl 10694
law 10728
subst 10714 10694 10713 10727 10729
= 10058 193
= 10057 1
* 216 1
* 6876 5
= 10734 1
+ 55 1044
+ 310 454
= 10737 10460
refl 10736
law 10739
subst 10738 55 1 7250 10740
spec 6879 1 10435
subst 10735 10736 10256 10741 10742
= 10057 64
refl 10688
law 10745
subst 10744 193 216 9308 10746
subst 10732 10733 10256 10743 10747
refl 10689
law 10749
subst 10731 10688 10256 10748 10750
subst 10693 10713 10694 10730 10751
subst 10693 10694 10526 10712 10752
refl 10690
law 10754
subst 10692 10689 10526 10753 10755
* 1 10058
= 10059 10757
s 193
= 3472 1
+ 216 51
+ 6876 51
= 10762 1
+ 51 9292
+ 51 9260
= 10765 216
refl 10764
law 10767
subst 10766 9292 216 9294 10768
spec 8694 51 9288
subst 10763 10764 10525 10769 10770
s 216
= 1 10762
+ 216 0
s 10774
+ 6876 0
s 10776
= 10777 193
add0 216
law 10779
refl 10775
law 10781
subst 10778 10774 216 10780 10782
addS 216 0
law 10784
subst 10763 10775 10772 10783 10785
refl 10761
law 10787
subst 10773 10761 10772 10786 10788
= 3472 193
refl 10759
law 10791
subst 10790 193 216 9308 10792
subst 10760 10772 10761 10789 10793
subst 10760 10761 10525 10771 10794
* 10759 10689
refl 10796
law 10797
subst 10758 10759 10525 10795 10798
subst 10060 10690 10527 10756 10799
subst 10060 10527 10068 10687 10800
subst 10060 10068 10071 10524 10801
subst 10056 193 5 1774 10802
mp 10050 10051 10803
intro 10804
mp 10047 1000 10805
intro 10806
gen 10807
mp 196 10040 10808
intro 10809
dne 10810
intro 10811
gen 10812
mp 462 10039 10813
intro 10814
imp 442 89
all 10816
= 5278 17
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
imp 721 10822
imp 10823 89
imp 10824 89
all 10825
imp 10826 89
* 193 5
spec 245 10828 1000
spec 10827 17 10829
imp 729 89
all 10831
imp 10832 89
spec 10831 1 1000
imp 5285 729
* 494 1
+ 10836 5
= 10837 617
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
imp 2841 10842
imp 10843 89
imp 10844 2850
all 10845
= 435 624
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
imp 334 10851
imp 10852 89
= 624 336
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
imp 334 10858
imp 10859 89
imp 10853 10860
all 10861
all 10862
spec 446 112 1000
spec 10863 17 10864
spec 10846 5 10865
spec 10835 1 10866
mp 442 10867 1000
mp 343 10834 10868
intro 10869
mp 10833 1000 10870
intro 10871
gen 10872
mp 10817 10830 10873
intro 10874
dne 10875
gen 10876
gen 10877
gen 10878
mp 453 10815 10879
intro 10880
mp 441 1000 5424
intro 10882
dne 10883
mp 334 1000 10884
mp 439 1000 1000
intro 10886
intro 10887
mp 441 1000 10888
intro 10889
dne 10890
spec 573 1 1000
= 1 5437
subst 10893 435 127 1000 5447
subst 1714 435 336 5448 10894
mp 337 10892 10895
intro 10896
mp 575 1000 10897
intro 10898
gen 10899
mp 438 10891 10900
intro 10901
dne 10902
mp 340 10885 10903
intro 10904
intro 10905
gen 10906
gen 10907
gen 10908
gen 10909
mp 447 10881 10910
intro 10911
= 8 228
imp 10913 89
all 10914
imp 10915 89
imp 10916 419
imp 220 10917
all 10918
imp 10919 423
imp 10920 89
imp 10921 89
imp 220 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
imp 431 10927
all 10928
= 8 0
imp 10930 89
all 10931
imp 10932 89
imp 10933 419
imp 220 10934
all 10935
imp 10936 200
imp 10937 89
imp 10938 89
imp 220 10939
imp 10940 89
imp 10941 89
all 10942
imp 10943 89
ind 431
= 59 168
imp 10946 89
all 10947
imp 10948 89
imp 10933 10949
imp 220 10950
all 10951
imp 102 89
imp 10952 10953
imp 10954 89
imp 10955 89
imp 226 10956
imp 10957 89
spec 10942 193 1000
mp 226 1000 9225
= 216 0
imp 10961 89
all 10962
imp 10963 89
spec 181 0 1000
spec 1014 1 1015
spec 1013 0 10966
mp 220 10967 1000
mp 10933 10968 1000
mp 10964 10965 10969
intro 10970
dne 10971
intro 10972
intro 10973
gen 10974
mp 10952 1000 10975
mp 102 10976 5260
intro 10977
mp 10955 10960 10978
intro 10979
mp 10958 10959 10980
intro 10981
mp 10944 10945 10982
= 8 666
imp 10984 89
all 10985
imp 10986 89
imp 10987 419
imp 220 10988
all 10989
imp 740 89
imp 10990 10991
imp 10992 89
imp 10993 89
imp 220 10994
imp 10995 89
imp 10996 89
all 10997
imp 10998 89
* 5 168
= 216 11000
imp 11001 89
all 11002
imp 11003 89
* 17 228
= 59 11005
imp 11006 89
all 11007
imp 11008 89
imp 10916 11009
imp 220 11010
all 11011
= 113 11000
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
imp 11012 11017
imp 11018 89
imp 11019 89
imp 11004 11020
imp 11021 89
spec 10997 10502 1000
= 216 168
imp 11024 89
all 11025
imp 11026 89
spec 387 1 1000
spec 386 6 11028
mp 220 11029 1000
spec 226 5 1000
mp 11027 11030 11031
mp 11004 1000 11032
= 1 168
imp 11034 89
= 70 112
imp 11036 89
all 11037
imp 11038 89
= 70 148
imp 11040 89
all 11041
imp 11042 89
imp 11039 11043
spec 400 1 1000
spec 399 5 11045
spec 11044 168 11046
imp 477 529
imp 220 11048
spec 11049 1 1000
mp 220 11050 1000
spec 402 17 8529
spec 209 168 6023
mp 10916 11053 1000
mp 11035 11054 1000
mp 232 11052 11055
mp 415 11051 11056
mp 419 11047 11057
mp 11009 1000 11058
intro 11059
= 64 11000
spec 11007 5 1000
= 2693 11005
subst 1030 1 168 1000 5612
* 1 228
= 233 11065
spec 66 168 1000
spec 11066 5 11067
subst 11063 168 1 11064 11068
mp 11061 11062 11069
intro 11070
mp 11009 1000 11071
intro 11072
mp 11035 11060 11073
intro 11074
dne 11075
intro 11076
intro 11077
gen 11078
mp 11012 1000 11079
= 8 11000
imp 11081 89
all 11082
imp 11083 89
spec 4380 1 4381
spec 6186 10502 11085
mp 121 11086 1000
spec 410 1 1000
spec 409 6 11088
mp 11027 11089 11031
mp 11084 11087 11090
mp 11016 11080 11091
intro 11092
mp 11019 11033 11093
intro 11094
mp 11022 11023 11095
intro 11096
intro 11097
mp 121 1000 1000
intro 11099
intro 11100
mp 424 1000 11101
intro 11102
dne 11103
mp 121 11098 11104
intro 11105
mp 422 1000 1000
intro 11107
intro 11108
mp 424 1000 11109
intro 11110
dne 11111
mp 422 11106 11112
intro 11113
mp 425 1000 1000
intro 11115
intro 11116
mp 427 1000 11117
intro 11118
dne 11119
mp 425 11114 11120
intro 11121
mp 427 1000 4560
intro 11123
dne 11124
mp 220 11122 11125
intro 11126
mp 428 11127 1000
mp 10999 1000 11128
intro 11129
gen 11130
mp 430 1000 11131
intro 11132
dne 11133
intro 11134
gen 11135
mp 10929 10983 11136
gen 11137
mp 433 10912 11138
intro 11139
+ 6718 1
= 11141 69
imp 11142 89
all 11143
imp 11144 89
= 25 6718
imp 11146 89
all 11147
imp 11148 89
= 113 7523
imp 11150 89
all 11151
imp 11152 89
+ 7523 1
= 11154 5
imp 11155 89
all 11156
imp 11157 89
imp 11158 121
imp 11153 11159
spec 6187 1802 6188
spec 11160 59 11161
= 5 1802
spec 6030 1802 6031
= 1 6718
refl 1802
law 11166
subst 11165 1802 5 6741 11167
mp 11163 11164 11168
mp 11149 11162 11169
= 11154 148
imp 11171 89
all 11172
imp 11173 89
imp 220 11174
imp 8342 11175
= 147 7534
imp 11177 89
all 11178
imp 11179 89
imp 108 11180
imp 6237 11181
all 11182
= 1989 112
imp 11184 89
all 11185
imp 11186 89
* 344 17
+ 11188 1
= 11189 148
imp 11190 89
all 11191
imp 11192 89
imp 108 11193
imp 11187 11194
all 11195
all 11196
spec 157 5 1000
spec 11197 5 11198
spec 11183 51 11199
spec 11176 1 11200
mp 4595 11201 4597
mp 220 11202 1000
mp 11145 11170 11203
intro 11204
gen 11205
gen 11206
mp 411 11140 11207
intro 11208
+ 9262 1
= 11210 9260
imp 11211 89
all 11212
imp 11213 89
= 1908 18
imp 11215 89
all 11216
imp 11217 89
imp 11218 6184
all 11219
spec 166 5 1000
spec 11220 1 11221
spec 164 51 11222
= 169 9260
imp 11224 89
all 11225
imp 11226 89
= 11210 168
imp 11228 89
all 11229
imp 11230 89
+ 1613 1
= 11232 228
imp 11233 89
all 11234
imp 11235 89
= 11232 5
imp 11237 89
all 11238
imp 11239 89
imp 3203 11240
imp 11236 11241
+ 1717 1
= 11243 17
imp 11244 89
all 11245
imp 11246 89
= 11243 5
imp 11248 89
all 11249
imp 11250 89
imp 108 11251
imp 11247 11252
all 11253
spec 125 9260 1000
spec 11254 6 11255
spec 11242 9292 11256
= 9260 6
imp 9264 11240
spec 110 9260 1000
spec 11259 6 11260
refl 6
law 11262
subst 11034 6 6876 9281 11263
subst 9264 6876 6 11264 9261
mp 11258 11261 11265
mp 11231 11257 11266
= 7 9260
imp 11268 89
all 11269
imp 11270 89
= 770 168
imp 11272 89
all 11273
imp 11274 89
imp 186 3203
imp 11275 11276
spec 4658 193 4659
spec 11277 9292 11278
mp 173 11279 1000
= 193 9292
imp 9291 186
spec 110 193 1000
spec 11282 9292 11283
subst 9295 9292 216 9294 9306
subst 9291 216 9292 11285 9308
mp 11281 11284 11286
mp 11271 11280 11287
mp 11227 11267 11288
mp 11214 11223 11289
intro 11290
gen 11291
gen 11292
mp 404 11209 11293
intro 11294
= 7192 276
imp 11296 89
all 11297
imp 11298 89
* 112 64
= 11300 69
spec 11297 64 1000
* 127 7343
= 11303 1
* 389 5
* 7534 17
= 11306 2693
refl 11305
law 11308
subst 11307 389 17 1000 11309
= 1 11306
spec 8023 1 8024
spec 7569 5 11312
subst 11311 11305 11300 11313 11309
subst 11304 11305 69 11310 11314
mp 11301 11302 11315
intro 11316
mp 11299 1000 11317
intro 11318
gen 11319
mp 392 1000 11320
intro 11321
dne 11322
intro 11323
gen 11324
gen 11325
gen 11326
mp 401 11295 11327
intro 11328
+ 8820 1
= 11330 69
imp 11331 89
all 11332
imp 11333 89
= 216 8820
imp 11335 89
all 11336
imp 11337 89
= 11330 5
imp 11339 89
all 11340
imp 11341 89
imp 11342 220
imp 11338 11343
spec 1014 8820 1015
spec 11344 59 11345
= 51 8820
= 51 1
imp 11348 220
spec 110 51 1000
spec 11349 8820 11350
= 1 8820
refl 8820
law 11353
subst 11352 8820 51 8835 11354
mp 11347 11351 11355
mp 11338 11346 11356
= 11330 148
imp 11358 89
all 11359
imp 11360 89
imp 220 11361
imp 271 11362
= 6256 7534
imp 11364 89
all 11365
imp 11366 89
imp 108 11367
imp 473 11368
all 11369
spec 6271 5 6272
spec 11370 51 11371
spec 11363 1 11372
mp 298 11373 1000
mp 220 11374 1000
mp 11334 11357 11375
intro 11376
intro 11377
gen 11378
gen 11379
mp 388 11329 11380
intro 11381
= 51 317
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
imp 315 11387
imp 11388 89
= 51 336
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
imp 334 11394
imp 11395 89
s 7811
+ 11397 1
= 11398 350
imp 11399 89
all 11400
imp 11401 89
+ 355 7811
= 51 11403
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
imp 11402 11408
imp 11409 89
imp 11396 11410
imp 328 11411
all 11412
all 11413
imp 11389 89
imp 11414 11415
imp 11416 89
imp 11417 89
imp 11389 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
spec 377 51 1000
s 8820
= 309 11425
imp 11426 89
all 11427
imp 11428 89
* 1 11425
+ 11430 51
= 51 11431
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
imp 11429 11436
imp 11437 89
* 168 51
s 11439
= 7 11440
imp 11441 89
all 11442
imp 11443 89
* 1 11440
+ 11445 5
= 51 11446
imp 11447 89
all 11448
imp 11449 89
imp 11450 89
imp 11444 11451
imp 11452 89
s 7320
+ 11454 1
* 348 51
s 11456
= 11455 11457
imp 11458 89
all 11459
imp 11460 89
* 1 11457
+ 11462 7320
= 51 11463
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
imp 11461 11468
imp 11469 89
imp 11453 11470
imp 328 11471
all 11472
all 11473
imp 11438 89
imp 11474 11475
imp 11476 89
imp 11477 89
imp 11438 11478
imp 11479 89
spec 11421 51 1000
+ 308 0
= 11482 11425
spec 11427 0 1000
= 11482 1
+ 51 51
= 1 11425
= 11425 1
= 1 11486
= 11486 1
+ 51 0
s 11491
= 11492 193
add0 51
law 11494
refl 11492
law 11496
subst 11493 11491 51 11495 11497
addS 51 0
law 11499
subst 11490 11492 308 11498 11500
refl 11486
law 11502
subst 11489 11486 308 11501 11503
= 11425 193
refl 11425
law 11506
subst 11505 8820 51 8835 11507
subst 11488 308 11486 11504 11508
subst 11487 11425 11486 11509 11507
+ 11486 0
add0 11486
law 11512
= 11482 1814
refl 11482
law 11515
subst 11514 308 11486 11504 11516
subst 11485 11511 11486 11513 11517
subst 11485 11486 11425 11510 11518
mp 11483 11484 11519
intro 11520
mp 11429 1000 11521
* 0 11425
+ 11523 51
= 51 11524
spec 11433 0 1000
= 1 11524
= 11524 1
+ 0 51
spec 3 51 1000
= 11524 9292
= 11523 1
* 0 11486
spec 49 11486 1000
= 11523 48
refl 11523
law 11536
subst 11535 11425 11486 11509 11537
subst 11532 11533 0 11534 11538
refl 11524
law 11540
subst 11531 11523 0 11539 11541
subst 11528 11529 51 11530 11542
subst 11527 11524 51 11543 11541
mp 11525 11526 11544
intro 11545
mp 11435 11522 11546
intro 11547
mp 11438 1000 11548
mp 11474 1000 4671
mp 11438 11550 11548
intro 11551
mp 11477 11549 11552
intro 11553
mp 11480 11481 11554
intro 11555
mp 11423 11424 11556
intro 11557
gen 11558
mp 380 11382 11559
intro 11560
imp 1081 89
all 11562
imp 11563 89
imp 220 11564
spec 263 5 1000
spec 11565 1 11566
= 0 1
imp 11568 89
imp 11569 220
imp 97 11570
spec 210 0 1000
spec 11571 1 11572
mp 97 11573 8302
refl 0
law 11575
subst 191 0 1 1000 11576
mp 191 1000 11577
intro 11578
mp 11569 11574 11579
mp 220 11567 11580
imp 265 191
+ 148 1
= 11583 127
imp 11584 89
imp 275 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 271 11590
imp 11591 89
imp 11582 11592
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
= 112 0
imp 11598 191
+ 7534 1
= 11600 344
imp 11601 89
imp 8521 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
imp 473 11607
imp 11608 89
imp 11599 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
spec 11612 5 1000
imp 11598 265
+ 7315 1
= 11617 344
imp 11618 89
imp 8521 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
imp 473 11624
imp 11625 89
imp 11616 11626
imp 11627 89
imp 281 11628
= 127 0
imp 11630 266
= 11189 617
imp 11632 89
imp 6468 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
imp 1489 11638
imp 11639 89
imp 11631 11640
imp 11641 89
imp 11604 11642
all 11643
= 251 617
imp 11645 89
imp 250 11646
imp 11647 89
= 277 624
imp 11649 89
imp 275 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
imp 271 11655
imp 11656 89
imp 267 11657
imp 11658 89
imp 11648 11659
all 11660
all 11661
spec 292 112 1000
spec 11662 17 11663
spec 11644 5 11664
spec 11629 1 11665
mp 255 11666 1000
mp 288 11615 11667
intro 11668
mp 11614 1000 11669
intro 11670
gen 11671
mp 257 1000 11672
intro 11673
dne 11674
mp 11597 1000 11675
intro 11676
gen 11677
mp 260 11581 11678
intro 11679
dne 11680
mp 305 1000 11681
intro 11682
= 0 0
imp 191 11684
+ 1788 1
= 11686 17
imp 11687 89
imp 492 11688
imp 11689 89
imp 11690 89
all 11691
imp 11692 89
imp 220 11693
imp 11694 89
imp 11685 11695
imp 11696 89
spec 303 0 1000
intro 11576
mp 11685 1000 11699
imp 220 11569
spec 189 0 1000
spec 11701 1 11702
mp 220 11703 1000
subst 1030 1 0 1000 5612
mp 11568 11704 11705
intro 11706
dne 11707
intro 11708
mp 11694 11700 11709
intro 11710
mp 11697 11698 11711
intro 11712
mp 305 1000 11713
intro 11714
mp 192 11683 11715
intro 11716
dne 11717
gen 11718
gen 11719
mp 307 11561 11720
intro 11721
= 0 17
spec 11701 17 11702
imp 186 220
imp 11027 11725
spec 1014 193 1015
spec 11726 17 11727
spec 1022 1 1023
mp 97 11729 8302
mp 226 11728 11730
mp 250 1000 1000
intro 11732
intro 11733
mp 254 1000 11734
intro 11735
dne 11736
mp 250 11731 11737
mp 271 11724 11738
subst 6546 17 0 1000 6553
mp 11723 11739 11740
intro 11741
dne 11742
intro 11743
mp 267 1000 11744
spec 282 1 1000
mp 255 11746 1000
intro 11747
intro 11748
mp 285 11745 11749
intro 11750
intro 11751
gen 11752
gen 11753
gen 11754
gen 11755
mp 293 11722 11756
intro 11757
imp 11590 89
all 11759
imp 11760 89
= 251 344
imp 11762 89
imp 250 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
all 11769
imp 11770 89
= 7 168
imp 11772 89
all 11773
imp 11774 89
+ 10041 5
= 11776 127
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
imp 11775 11781
imp 11782 89
imp 11783 89
all 11784
spec 245 1 1000
spec 244 17 11786
+ 9372 1
= 11788 344
imp 11789 89
imp 8320 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
+ 673 1
= 11799 617
imp 11800 89
imp 8407 11801
imp 11802 89
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
spec 11807 1 1000
imp 691 11778
imp 11811 89
spec 11793 5 1000
mp 11777 5663 1000
intro 11814
mp 11812 11813 11815
intro 11816
mp 11795 11810 11817
intro 11818
mp 11809 1000 11819
intro 11820
gen 11821
mp 11779 1000 11822
intro 11823
dne 11824
intro 11825
mp 11780 1000 1000
intro 11827
intro 11828
mp 11782 1000 11829
intro 11830
dne 11831
mp 11780 11826 11832
intro 11833
mp 11775 1000 1000
intro 11835
intro 11836
mp 11782 1000 11837
intro 11838
dne 11839
mp 11775 11834 11840
intro 11841
mp 11783 11842 1000
mp 11798 1000 11843
intro 11844
gen 11845
mp 11785 11787 11846
intro 11847
dne 11848
subst 11771 193 5 1774 11849
mp 11761 1000 11850
intro 11851
gen 11852
mp 196 10040 11853
intro 11854
dne 11855
intro 11856
gen 11857
gen 11858
mp 264 11758 11859
intro 11860
= 234 168
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
imp 232 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 244 11871
all 11872
= 11776 0
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
imp 11775 11878
imp 11879 89
imp 11880 89
all 11881
imp 11882 89
ind 244
+ 58 0
= 11885 0
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
imp 226 11890
imp 11891 89
spec 11881 0 1000
* 193 0
+ 11894 0
= 11895 0
spec 11887 0 1000
* 6 0
+ 11898 0
= 11899 1
mul0 193
law 11901
add0 11894
law 11903
subst 11900 11894 0 11902 11904
mp 11896 11897 11905
intro 11906
mp 11889 10960 11907
intro 11908
mp 11892 11893 11909
intro 11910
mp 11883 11884 11911
+ 676 5
= 11913 228
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
imp 8320 11918
imp 11919 89
imp 11920 89
all 11921
imp 11922 89
mp 238 1000 1000
intro 11924
intro 11925
mp 240 1000 11926
intro 11927
dne 11928
+ 5486 5
= 11930 666
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
imp 8407 11935
imp 11936 89
imp 11937 89
all 11938
imp 11939 89
= 6 228
imp 11941 89
= 3152 666
imp 11943 89
all 11944
imp 11945 89
+ 676 168
= 11947 228
imp 11948 89
all 11949
imp 11950 89
imp 11951 89
imp 11946 11952
imp 11953 89
spec 11938 6 1000
imp 9259 89
= 3158 5
imp 11957 89
all 11958
imp 11959 89
imp 11956 11960
imp 3203 11961
spec 210 6 1000
spec 11962 228 11963
mp 4603 11964 1000
mp 11942 11965 1000
mp 11946 1000 11966
+ 233 6
= 11968 168
spec 11949 1 1000
+ 673 168
= 11971 1
s 234
s 5470
= 11974 193
refl 11973
law 11976
subst 11975 234 17 1000 11977
addS 233 5
law 11979
subst 11972 11973 168 11978 11980
mp 11969 11970 11981
intro 11982
mp 11951 11967 11983
intro 11984
mp 11954 11955 11985
intro 11986
mp 11940 1000 11987
intro 11988
+ 676 0
= 11990 228
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
imp 6245 11995
imp 11996 89
spec 11938 0 1000
spec 226 112 1000
mp 6245 1000 11999
* 228 193
+ 12001 0
= 12002 168
spec 11992 193 1000
+ 5917 0
= 12005 1
+ 233 228
= 5758 1
+ 64 1
+ 64 168
= 12009 12010
subst 11034 6 228 1000 11263
subst 1743 228 6 12012 1745
+ 58 6
refl 12014
law 12015
subst 12011 6 228 12013 12016
subst 12008 11968 168 11981 12017
mulS 228 1
law 12019
add0 12001
law 12021
subst 12006 12001 12007 12020 12022
subst 12006 12007 168 12018 12023
mp 12003 12004 12024
intro 12025
mp 11994 12000 12026
intro 12027
mp 11997 11998 12028
intro 12029
mp 11940 1000 12030
intro 12031
mp 11942 11989 12032
intro 12033
dne 12034
mp 11940 1000 12035
intro 12036
gen 12037
mp 237 11929 12038
intro 12039
dne 12040
intro 12041
mp 240 1000 5647
intro 12043
dne 12044
mp 232 12042 12045
mp 11923 1000 12046
intro 12047
gen 12048
mp 243 1000 12049
intro 12050
dne 12051
intro 12052
gen 12053
mp 11873 11912 12054
gen 12055
mp 246 11861 12056
intro 12057
gen 11730
mp 227 12058 12059
intro 12060
spec 198 1 1000
mp 192 12062 11707
intro 12063
gen 12064
mp 222 12061 12065
intro 12066
spec 4658 1 4659
spec 8296 5 12068
spec 3453 1 3454
mp 108 12070 1000
mp 187 12071 1000
mp 186 12069 12072
mp 204 12073 1000
mp 4640 4641 12074
intro 12075
dne 12076
intro 12077
intro 12078
gen 12079
gen 12080
mp 215 12067 12081
intro 12082
mp 192 12062 1000
= 667 112
imp 12085 89
all 12086
imp 12087 89
spec 12086 1 1000
+ 666 5
= 12090 1
= 1 133
refl 135
law 12093
subst 12092 135 17 1000 12094
subst 6546 17 135 12095 6553
= 12090 128
+ 51 1958
+ 112 193
+ 127 6
= 1 12100
= 12100 1
+ 112 216
+ 127 6876
= 12104 1
+ 51 113
+ 51 1907
= 12107 216
spec 1720 1 1721
refl 12106
law 12110
subst 12108 113 1958 12109 12111
+ 127 216
+ 51 128
= 12113 12114
spec 7111 51 7112
spec 12115 1 12116
subst 12105 12106 12098 12112 12117
= 12100 128
refl 12099
law 12120
subst 12119 193 216 9308 12121
subst 12102 12103 12098 12118 12122
subst 12101 12099 12098 12123 12121
+ 1716 1
+ 6858 5
= 12126 1
+ 6858 1
= 12128 12114
spec 8695 112 8696
spec 12129 1 12130
subst 12127 12106 12098 12112 12131
= 12090 13
refl 770
law 12134
subst 12133 228 1716 1741 12135
subst 12091 12125 12098 12132 12136
subst 12091 12098 12099 12124 12137
subst 12097 193 5 1774 12138
subst 12091 135 17 12096 12139
mp 8291 12089 12140
intro 12141
mp 12088 1000 12142
intro 12143
gen 12144
mp 196 12084 12145
intro 12146
dne 12147
mp 8294 1000 12148
intro 12149
= 112 1
= 112 113
= 1 1727
refl 9267
law 12154
subst 12153 9267 17 9679 12155
subst 12152 0 1 11705 12156
subst 12151 25 5 1000 12157
mp 37 1000 12158
intro 12159
dne 12160
mp 8294 1000 12161
intro 12162
mp 192 12150 12163
intro 12164
dne 12165
mp 8294 1000 12166
intro 12167
gen 12168
mp 107 1000 12169
intro 12170
dne 12171
intro 12172
intro 12173
gen 12174
gen 12175
mp 211 12083 12176
intro 12177
imp 186 89
= 8 168
imp 12180 89
all 12181
imp 12182 89
imp 12179 12183
all 12184
imp 206 12185
all 12186
imp 97 89
imp 12188 10933
all 12189
ind 206
mp 97 1000 8302
intro 12192
dne 12193
intro 12194
gen 12195
mp 12190 12191 12196
= 25 228
imp 12198 89
all 12199
imp 12200 89
spec 175 1 1000
spec 174 17 12202
imp 10991 477
spec 12204 1 1000
= 667 6
imp 12206 89
all 12207
imp 12208 89
imp 740 12209
spec 175 17 1000
spec 12210 1 12211
mp 121 12212 1000
subst 4655 193 5 1774 12213
mp 8294 1000 12214
intro 12215
mp 423 12205 12216
mp 415 12203 12217
subst 10987 193 5 1774 12218
mp 12201 1000 12219
intro 12220
gen 12221
mp 196 12084 12222
intro 12223
dne 12224
mp 12183 1000 12225
intro 12226
spec 97 6 1000
subst 10916 0 1 11705 12228
mp 12183 1000 12229
intro 12230
mp 192 12227 12231
intro 12232
dne 12233
intro 12234
gen 12235
intro 12236
gen 12237
mp 12187 12197 12238
mp 207 12178 12239
intro 12240
= 193 0
imp 12242 89
= 6 193
imp 12244 89
all 12245
imp 12246 89
imp 12243 12247
imp 198 12248
all 12249
imp 11684 89
= 0 193
imp 12252 89
all 12253
imp 12254 89
imp 12251 12255
ind 198
mp 11684 1000 11576
intro 12258
dne 12259
intro 12260
mp 12256 12257 12261
= 193 193
spec 12245 1 1000
refl 193
law 12265
mp 12263 12264 12266
intro 12267
intro 12268
intro 12269
gen 12270
mp 12250 12262 12271
mp 199 12241 12272
intro 12273
mp 186 12069 1000
spec 110 1 1000
spec 109 5 12276
subst 1771 5 1 1000 1773
mp 1030 12277 12278
mp 204 12275 12279
mp 4640 4641 12280
intro 12281
intro 12282
gen 12283
gen 12284
mp 190 12274 12285
intro 12286
nz 1
law 12288
+ 5 193
= 12290 9265
+ 1 6
= 12292 1814
= 6 0
imp 12293 12294
+ 1 168
= 12296 13
= 168 5
imp 12297 12298
all 12299
spec 46 193 1000
spec 12300 0 12301
spec 12295 5 12302
+ 17 6
= 12304 1
= 1 9267
refl 9265
law 12307
subst 12306 9265 5 9271 12308
subst 9243 5 9265 12309 1000
+ 17 6876
= 12311 1
+ 17 216
= 12313 9253
spec 6961 51 6962
spec 12314 1 12315
subst 12312 8150 9240 9251 12316
= 12304 25
refl 12290
law 12319
subst 12318 193 216 9308 12320
subst 12305 8149 9240 12317 12321
subst 12305 9240 7 9286 12322
subst 12305 7 9265 12310 12323
mp 12291 12303 12324
mp 12242 12289 12325
mp 89 1000 12326
intro 12327
gen 12328
mp 179 1000 12329
intro 12330
dne 12331
intro 12332
gen 12333
mp 182 12287 12334
intro 12335
spec 11273 1 1000
+ 228 5
= 12338 193
= 1 135
refl 25
law 12341
subst 12340 25 5 1000 12342
subst 1771 5 25 12343 1773
= 12338 1
+ 51 42
s 25
s 135
= 1 12348
= 12348 1
+ 42 51
+ 2202 51
= 12352 1
+ 1 9244
spec 8151 17 8153
+ 1 9262
+ 5 1613
= 12357 8
refl 12356
law 12359
subst 12358 9262 9244 9674 12360
+ 2202 1
= 12362 6959
spec 22 17 6665
spec 12363 51 12364
subst 12353 12356 12354 12361 12365
subst 12353 12354 12346 12355 12366
s 42
= 1 12352
+ 42 0
s 12370
+ 2202 0
s 12372
= 12373 193
add0 42
law 12375
refl 12371
law 12377
subst 12374 12370 42 12376 12378
addS 42 0
law 12380
subst 12353 12371 12368 12379 12381
refl 12351
law 12383
subst 12369 12351 12368 12382 12384
= 12348 193
refl 12347
law 12387
subst 12386 25 42 2239 12388
subst 12350 12368 12351 12385 12389
subst 12350 12351 12346 12367 12390
subst 12349 12347 12346 12391 12388
+ 1716 5
= 12393 1
+ 51 135
= 12395 216
refl 9253
law 12397
subst 12396 25 42 2239 12398
= 12125 12106
spec 8695 17 8696
spec 12400 1 12401
subst 12394 9253 12346 12399 12402
= 12338 13
refl 169
law 12405
subst 12404 168 9244 9689 12406
subst 12345 9252 12346 12403 12407
subst 12345 12346 12347 12392 12408
subst 12339 25 5 12344 12409
mp 170 12337 12410
intro 12411
mp 11275 1000 12412
intro 12413
gen 12414
mp 107 1000 12415
intro 12416
dne 12417
intro 12418
gen 12419
gen 12420
mp 176 12336 12421
intro 12422
spec 130 1 1000
+ 113 5
= 12425 18
= 1908 113
= 1907 112
imp 12427 12428
= 4039 8
= 4038 5
imp 12430 12431
all 12432
spec 40 113 1000
spec 12433 17 12434
spec 12429 5 12435
+ 1907 17
= 12437 1
+ 1 2202
+ 133 5
= 1 12440
= 12440 1
+ 1976 5
= 12443 1
+ 5 1958
spec 32 112 6977
+ 17 1907
= 12447 25
refl 6959
law 12449
subst 12448 113 1958 12109 12450
+ 1976 1
+ 17 128
= 12452 12453
spec 6629 112 6630
spec 12454 1 12455
subst 12444 6959 12445 12451 12456
subst 12444 12445 12439 12446 12457
= 12440 13
refl 159
law 12460
subst 12459 135 2202 2527 12461
subst 12442 12362 12439 12458 12462
subst 12441 159 12439 12463 12461
+ 1958 5
+ 5 127
+ 12466 17
= 12467 1
+ 1 135
+ 5 133
= 12470 8
refl 12469
law 12472
subst 12471 135 2202 2527 12473
+ 12466 1
= 12475 1889
spec 22 112 6665
spec 12476 5 12477
subst 12468 12469 12439 12474 12478
= 12437 42
refl 12425
law 12481
subst 12480 113 1958 12109 12482
subst 12438 12465 12439 12479 12483
subst 12438 12439 159 12464 12484
subst 12438 159 18 1000 12485
mp 12426 12436 12486
mp 114 12424 12487
intro 12488
mp 132 1000 12489
intro 12490
gen 12491
mp 162 1000 12492
intro 12493
dne 12494
intro 12495
gen 12496
gen 12497
gen 12498
mp 167 12423 12499
intro 12500
* 344 112
+ 12502 1
= 12503 146
imp 12504 89
all 12505
imp 12506 89
* 617 127
+ 12508 1
= 12509 12502
imp 12510 89
all 12511
imp 12512 89
+ 7320 7192
+ 12502 12514
= 12515 146
spec 12511 12514 1000
+ 2897 64
+ 12508 12518
= 12519 7807
= 1 1658
refl 584
law 12522
subst 12521 584 127 1000 12523
subst 1207 127 584 12524 5440
* 1658 5
+ 2897 12526
+ 12508 12527
* 1658 1
= 12528 12529
= 1 1907
refl 113
law 12532
subst 12531 113 17 1000 12533
subst 6546 17 113 12534 6553
= 12528 1
+ 7320 902
+ 1871 12537
+ 64 12538
* 584 113
* 1658 1907
= 1 12541
= 12541 1
+ 5 344
* 12544 1958
+ 17 617
* 12546 12466
= 12547 1
+ 64 7320
+ 1871 902
+ 12549 12550
+ 7343 2897
+ 1879 2772
+ 12552 12553
= 12554 1
+ 7320 12550
+ 64 12556
+ 2897 12553
+ 7343 12558
= 12559 7360
+ 2897 1884
+ 1879 8680
= 12561 12562
spec 9733 1871 9734
spec 12563 902 12564
refl 12557
law 12566
subst 12560 12556 12538 12565 12567
+ 12552 1
+ 7343 8680
= 12569 12570
spec 7470 7320 7471
spec 12571 12550 12572
subst 12555 12557 12539 12568 12573
* 5 1958
* 344 1958
+ 12575 12576
* 17 12466
* 617 12466
+ 12578 12579
= 12580 1
+ 12549 12576
+ 12552 12579
= 12583 12569
= 12579 1
+ 944 12502
+ 1141 12508
= 12587 1
+ 1871 12502
+ 1879 12508
= 12590 1884
spec 1920 112 1921
refl 12589
law 12593
subst 12591 12502 902 12592 12594
+ 1 12508
= 12587 12596
refl 12586
law 12598
subst 12597 944 1871 1922 12599
subst 12588 12589 12550 12595 12600
* 617 8
+ 1141 1143
= 12602 12603
* 624 8
+ 1263 1265
= 12605 12606
all 12607
spec 74 344 1000
spec 12608 1 12609
spec 12604 112 12610
subst 12585 12586 12550 12601 12611
refl 12582
law 12613
subst 12584 12576 12550 12612 12614
+ 1 12579
= 12580 12616
= 12578 1
+ 59 7320
+ 69 2897
= 12620 9553
refl 12619
law 12622
subst 12621 59 64 8740 12623
spec 6732 1 6733
spec 72 112 12625
subst 12618 12619 12549 12624 12626
refl 12577
law 12628
subst 12617 12575 12549 12627 12629
subst 12581 12582 12551 12615 12630
* 12546 1
+ 70 1143
= 12632 12633
* 135 1
+ 389 59
= 12635 12636
all 12637
spec 80 5 1000
spec 12638 344 12639
spec 12634 1958 12640
subst 12548 12577 12551 12631 12641
subst 12548 12551 12539 12574 12642
* 12544 113
* 12546 1907
= 12645 12632
refl 12644
law 12647
subst 12646 113 1958 12109 12648
* 1 1907
= 12541 12650
spec 2308 5 2309
refl 12540
law 12653
subst 12651 584 12544 12652 12654
subst 12543 12644 12545 12649 12655
subst 12543 12545 12539 12643 12656
subst 12542 12540 12539 12657 12654
+ 1871 7320
+ 64 12659
+ 902 12660
+ 1879 2897
+ 7343 12662
+ 2772 12663
= 12664 1
+ 902 12659
+ 64 12666
+ 2772 12662
+ 7343 12668
= 12669 7360
= 12668 1
+ 902 7320
+ 1871 12672
+ 2772 2897
+ 1879 12674
= 12675 1884
+ 2772 1
+ 1 2772
= 12677 12678
spec 15 902 1000
spec 12679 7320 12680
refl 12673
law 12682
subst 12676 12672 12537 12681 12683
+ 2772 1884
+ 1879 12677
= 12685 12686
+ 2807 8
+ 2807 1
+ 5 12689
= 12688 12690
all 12691
spec 34 902 1000
spec 12692 1871 12693
spec 12687 7320 12694
subst 12671 12673 12538 12684 12695
refl 12667
law 12697
subst 12670 12666 12538 12696 12698
+ 2772 7360
+ 7343 12677
= 12700 12701
spec 12692 64 12693
spec 12702 12659 12703
subst 12665 12667 12539 12699 12704
* 584 1
+ 7320 12706
+ 902 12707
+ 2772 12527
= 12709 12677
= 12527 1
+ 64 1871
+ 7320 12712
+ 7343 1879
+ 2897 12714
= 12715 1
+ 7320 1871
+ 64 12717
+ 2897 1879
+ 7343 12719
= 12720 7360
spec 9554 1871 9555
refl 12718
law 12723
subst 12721 12717 12659 12722 12724
+ 2897 7360
= 12726 12570
spec 9733 64 9734
spec 12727 1871 12728
subst 12716 12718 12660 12725 12729
= 12527 8680
= 12526 1
* 12544 1
* 12546 5
= 12734 1
+ 59 944
+ 69 1141
= 12737 1
+ 64 944
+ 7343 1141
= 12740 7360
refl 12739
law 12742
subst 12741 944 1871 1922 12743
= 12737 1926
refl 12736
law 12746
subst 12745 59 64 8740 12747
subst 12738 12739 12712 12744 12748
spec 12634 1 12640
subst 12735 12736 12712 12749 12750
= 12526 64
refl 12706
law 12753
subst 12752 584 12544 12652 12754
subst 12732 12733 12712 12751 12755
refl 12707
law 12757
subst 12731 12706 12712 12756 12758
subst 12711 12713 12660 12730 12759
refl 12708
law 12761
subst 12710 12707 12660 12760 12762
+ 1 12527
= 12528 12764
+ 12502 12707
refl 12766
law 12767
subst 12765 12502 902 12592 12768
subst 12536 12708 12661 12763 12769
subst 12536 12661 12539 12705 12770
subst 12536 12539 12540 12658 12771
subst 12530 113 17 12535 12772
subst 12520 584 127 12525 12773
mp 12516 12517 12774
intro 12775
mp 12513 1000 12776
intro 12777
gen 12778
mp 116 1000 12779
intro 12780
dne 12781
mp 12507 1000 12782
intro 12783
gen 12784
mp 131 1000 12785
intro 12786
dne 12787
intro 12788
intro 12789
gen 12790
gen 12791
gen 12792
gen 12793
mp 158 12501 12794
intro 12795
+ 1832 1
= 12797 133
imp 12798 89
all 12799
imp 12800 89
+ 1843 1
= 12802 1832
imp 12803 89
all 12804
imp 12805 89
+ 1832 8
= 12807 133
spec 12804 8 1000
+ 1843 18
= 12810 1958
+ 1658 1
= 12810 12812
= 12810 1
+ 5 2023
+ 1 12815
+ 584 113
+ 1658 1907
= 1 12818
= 12818 1
+ 12544 1958
+ 12546 12466
= 12822 1
+ 1 2023
+ 5 12824
spec 32 2023 6977
+ 344 1958
+ 5 12827
+ 617 12466
+ 17 12829
= 12830 25
= 12829 1
+ 1 1832
+ 5 1843
= 12834 8
spec 2308 112 2309
refl 12833
law 12837
subst 12835 1832 2023 12836 12838
+ 624 8
+ 5 2437
= 12840 12841
all 12842
spec 34 344 1000
spec 12843 1 12844
spec 2193 112 12845
subst 12832 12833 12824 12839 12846
refl 12828
law 12848
subst 12831 12827 12824 12847 12849
+ 12546 1
+ 17 2191
= 12851 12852
spec 6629 344 6630
spec 12853 1958 12854
subst 12823 12828 12825 12850 12855
subst 12823 12825 12816 12826 12856
+ 12544 113
+ 12546 1907
= 12859 12851
refl 12858
law 12861
subst 12860 113 1958 12109 12862
+ 1 1907
= 12818 12864
refl 12817
law 12866
subst 12865 584 12544 12652 12867
subst 12820 12858 12821 12863 12868
subst 12820 12821 12816 12857 12869
subst 12819 12817 12816 12870 12867
+ 2023 13
+ 127 617
+ 12873 6674
= 12874 1
+ 1 12544
+ 112 12876
+ 5 12546
+ 127 12878
= 12879 1
+ 112 12544
+ 1 12881
+ 127 12546
+ 5 12883
= 12884 8
+ 127 25
= 12886 12453
spec 7111 5 7112
spec 12887 344 12888
refl 12882
law 12890
subst 12885 12881 12815 12889 12891
spec 1890 12544 7119
subst 12880 12882 12816 12892 12893
+ 344 13
+ 112 12895
+ 617 6674
+ 127 12897
= 12898 128
= 12897 1
+ 1 584
+ 5 1658
= 12902 8
refl 12901
law 12904
subst 12903 584 12544 12652 12905
spec 2193 5 12845
subst 12900 12901 12876 12906 12907
refl 12896
law 12909
subst 12899 12895 12876 12908 12910
+ 12873 1
+ 127 2191
= 12912 12913
+ 584 1
= 12915 7108
all 12916
spec 23 112 1000
spec 12917 344 12918
spec 12914 13 12919
subst 12875 12896 12877 12911 12920
subst 12875 12877 12816 12894 12921
+ 2023 8
+ 12873 18
= 12924 12912
refl 12923
law 12926
subst 12925 8 13 6919 12927
+ 1 18
= 12810 12929
refl 12807
law 12931
subst 12930 1832 2023 12836 12932
subst 12814 12923 12872 12928 12933
subst 12814 12872 12816 12922 12934
subst 12814 12816 12817 12871 12935
subst 12813 113 17 12535 12936
subst 12811 584 127 12525 12937
mp 12808 12809 12938
intro 12939
mp 12806 1000 12940
intro 12941
gen 12942
mp 116 1000 12943
intro 12944
dne 12945
mp 12801 1000 12946
intro 12947
gen 12948
mp 131 1000 12949
intro 12950
dne 12951
intro 12952
intro 12953
gen 12954
gen 12955
gen 12956
gen 12957
mp 145 12796 12958
intro 12959
= 1888 17
spec 11185 8 1000
+ 344 18
= 12963 1
= 12963 13
= 1 4038
subst 12966 1907 112 1000 4192
refl 112
law 12968
subst 1192 112 1907 12967 12969
+ 1 12466
+ 4038 5
= 1 12972
= 12972 1
+ 4384 5
= 12975 1
+ 5 1719
spec 32 127 6977
+ 17 584
= 12979 25
spec 1991 1 1992
refl 1889
law 12982
subst 12980 128 1719 12981 12983
+ 4384 1
+ 17 1989
= 12985 12986
spec 6629 127 6630
spec 12987 1 12988
subst 12976 1889 12977 12984 12989
subst 12976 12977 12971 12978 12990
= 12972 13
spec 1991 5 1992
refl 1908
law 12994
subst 12992 1907 12466 12993 12995
subst 12974 12475 12971 12991 12996
subst 12973 1908 12971 12997 12995
+ 127 13
+ 344 6674
= 13000 1
+ 5 4038
= 13002 8
refl 12864
law 13004
subst 13003 1907 12466 12993 13005
spec 2194 1 2195
spec 7110 5 13007
subst 13001 12864 12971 13006 13008
= 12963 1989
refl 1888
law 13011
subst 13010 8 13 6919 13012
subst 12964 12999 12971 13009 13013
subst 12964 12971 1908 12998 13014
subst 12965 1907 112 12970 13015
subst 12964 113 17 12535 13016
mp 12961 12962 13017
intro 13018
mp 11187 1000 13019
intro 13020
gen 13021
mp 116 1000 13022
intro 13023
dne 13024
mp 6184 1000 13025
intro 13026
gen 13027
mp 116 1000 13028
intro 13029
dne 13030
intro 13031
intro 13032
gen 13033
gen 13034
gen 13035
mp 126 12960 13036
intro 13037
= 9265 1
spec 106 0 1000
= 9267 1
subst 13041 5 1 1000 9271
mp 13039 13040 13042
intro 13043
intro 13044
gen 13045
gen 13046
mp 111 13038 13047
intro 13048
= 9292 193
spec 100 51 1000
= 1 6
subst 13052 193 216 9308 12266
subst 9296 216 193 13053 9294
mp 13050 13051 13054
intro 13055
gen 13056
mp 103 13049 13057
intro 13058
spec 95 1 1000
mp 3 13060 1806
intro 13061
gen 13062
mp 98 13059 13063
intro 13064
= 1814 1
spec 90 0 1000
mp 13066 13067 1816
intro 13068
gen 13069
mp 93 13065 13070
intro 13071
* 69 193
* 5 193
* 17 13074
= 13073 13075
imp 84 13076
all 13077
* 59 0
* 5 1796
= 13079 13080
ind 84
* 69 0
= 13083 1
* 17 0
= 13085 70
= 1 1788
refl 1796
law 13088
subst 13087 1796 0 1819 13089
refl 1788
law 13091
subst 13086 0 1796 13090 13092
= 1 13085
mul0 5
law 13095
subst 13094 1788 0 13096 13092
subst 11568 1788 13080 13093 13097
mul0 59
law 13099
subst 13084 0 13080 13098 13100
mp 13081 13082 13101
* 276 6
= 13103 1
+ 82 69
* 276 5
+ 13106 276
= 13107 1
+ 83 69
+ 9981 276
= 13110 1
+ 59 5
* 17 13112
+ 69 17
* 112 13114
= 13115 389
* 17 6
= 1 13117
mulS 5 1
law 13119
refl 13074
law 13121
subst 13118 13074 13112 13120 13122
refl 13113
law 13124
subst 13116 13112 13074 13123 13125
= 1 13115
* 112 251
+ 9981 389
= 13128 13129
spec 7537 59 7538
spec 13130 5 13131
subst 13127 13113 13109 13132 13125
subst 13111 13113 13075 13126 13133
= 13107 9045
refl 13105
law 13136
subst 13135 82 83 1000 13137
subst 13108 13109 13075 13134 13138
mulS 69 1
law 13140
subst 13104 13105 13075 13139 13141
intro 13142
gen 13143
mp 13078 13102 13144
gen 13145
gen 13146
mp 87 13072 13147
intro 13148
* 976 5
= 13150 1
* 1 18
* 5 976
= 13153 1
+ 2693 64
+ 7320 7343
= 13156 1
+ 70 64
+ 148 7343
= 13159 11583
spec 66 1 1000
spec 65 5 13161
refl 13158
law 13163
subst 13160 64 59 13162 13164
+ 1 7343
= 13156 13166
spec 65 17 13161
refl 13155
law 13169
subst 13167 2693 70 13168 13170
subst 13157 13158 77 13165 13171
* 5 113
+ 7320 59
= 13173 13174
spec 73 17 6769
spec 13175 5 13176
subst 13154 13155 77 13172 13177
* 976 1
* 1 976
= 13179 13180
spec 66 18 1000
spec 13181 1 13182
subst 13151 13152 77 13178 13183
gen 13184
gen 13185
gen 13186
mp 81 13149 13187
intro 13188
* 17 12290
* 17 193
+ 69 13191
= 13190 13192
imp 72 13193
all 13194
* 5 1814
+ 59 1788
= 13196 13197
ind 72
* 17 9265
= 13200 1
= 69 1
+ 59 0
+ 69 0
= 13204 251
refl 13203
law 13206
subst 13205 0 1788 13097 13207
= 1 13204
add0 59
law 13210
subst 13209 13203 59 13211 13207
subst 13202 13203 13197 13208 13212
= 13200 70
refl 13196
law 13215
subst 13214 1814 1 1816 13216
subst 13201 59 13197 13213 13217
mp 13198 13199 13218
* 112 12304
= 13220 1
* 17 9
s 18
* 112 13223
= 13224 1
+ 68 17
* 112 18
+ 13227 112
= 13228 1
+ 71 17
+ 276 148
+ 13231 112
= 13232 1
+ 70 17
+ 69 13234
+ 148 112
+ 276 13236
= 13237 277
* 112 6
= 1 13239
mulS 17 1
law 13241
refl 13191
law 13243
subst 13240 13191 13234 13242 13244
refl 13235
law 13246
subst 13238 13234 13191 13245 13247
+ 13231 1
+ 276 11583
= 13249 13250
+ 7315 5
+ 13252 1
+ 7315 8
= 13253 13254
all 13255
spec 23 69 1000
spec 13256 70 13257
spec 13251 17 13258
subst 13233 13235 13192 13248 13259
= 13228 1958
refl 13226
law 13262
subst 13261 68 71 1000 13263
subst 13229 13230 13192 13260 13264
mulS 17 8
law 13266
subst 13225 13226 13192 13265 13267
= 13220 389
addS 5 1
law 13270
refl 13190
law 13272
subst 13269 12290 9 13271 13273
subst 13221 13222 13192 13268 13274
intro 13275
gen 13276
mp 13195 13219 13277
gen 13278
gen 13279
mp 75 13189 13280
intro 13281
= 13074 10828
imp 65 13283
all 13284
= 1796 48
ind 65
= 1788 1
* 0 5
= 1 13289
spec 49 1 1000
refl 48
law 13292
subst 13290 48 0 13291 13293
subst 13288 0 48 13294 1819
mp 13286 13287 13295
= 13117 1
= 13114 1
+ 64 5
* 6 17
= 1 13300
spec 62 1 1000
spec 61 5 13302
refl 10828
law 13304
subst 13301 10828 13299 13303 13305
= 13114 42
refl 13112
law 13308
subst 13307 59 64 1000 13309
subst 13298 13299 10828 13306 13310
subst 13297 13112 10828 13311 13120
intro 13312
gen 13313
mp 13285 13296 13314
gen 13315
mp 67 13282 13316
intro 13317
* 6 193
+ 13074 193
= 13319 13320
imp 61 13321
all 13322
+ 1796 0
= 11894 13324
ind 61
= 11898 1
+ 1788 0
= 1 13328
add0 1796
law 13330
refl 13324
law 13332
subst 13329 13324 1796 13331 13333
subst 11568 1796 13324 13334 13090
subst 13327 0 13324 13335 11902
mp 13325 13326 13336
* 168 6
= 13338 1
+ 9518 168
= 13340 1
+ 60 6
+ 69 5
+ 13343 168
= 13344 1
+ 60 5
s 13346
+ 13343 17
s 13348
= 13349 1
+ 13112 1
s 13351
+ 13114 5
s 13353
= 13354 1
+ 13112 193
+ 13114 6
= 13357 12292
refl 13356
law 13359
subst 13358 13112 13074 13123 13360
= 1 13357
addS 13112 1
law 13363
subst 13362 13356 13352 13364 13360
subst 13355 13356 13320 13361 13365
= 13349 193
+ 13343 1
+ 251 5
= 13368 13369
+ 554 1
+ 277 5
= 13371 13372
all 13373
spec 29 59 1000
spec 13374 1 13375
spec 13370 5 13376
refl 13347
law 13378
subst 13367 13346 13351 13377 13379
subst 13350 13352 13320 13366 13380
addS 60 5
law 13382
subst 13345 13347 13320 13381 13383
= 13340 12296
subst 13385 58 60 1000 12016
subst 13341 13342 13320 13384 13386
mulS 6 1
law 13388
subst 13339 12014 13320 13387 13389
intro 13390
gen 13391
mp 13323 13337 13392
gen 13393
mp 63 13318 13394
intro 13395
* 51 193
= 13397 193
imp 56 13398
all 13399
* 51 0
= 13401 0
ind 56
mul0 51
law 13404
mp 13402 13403 13405
* 51 6
= 13407 1
+ 55 51
+ 310 51
= 13410 1
+ 55 0
s 13412
+ 310 0
s 13414
= 13415 1
s 55
= 311 193
refl 13417
law 13419
subst 13418 55 1 1000 13420
= 13415 193
add0 55
law 13423
refl 13413
law 13425
subst 13422 13412 55 13424 13426
subst 13416 13417 193 13421 13427
addS 55 0
law 13429
subst 13411 13413 193 13428 13430
mulS 51 1
law 13432
subst 13408 13409 193 13431 13433
intro 13434
gen 13435
mp 13400 13406 13436
mp 57 13396 13437
intro 13438
= 1802 1
+ 1796 1
+ 1788 5
= 13442 1
= 13442 13
refl 13441
law 13445
subst 13444 1796 0 1819 13446
subst 13443 2 1 1806 13447
mulS 1 0
law 13449
subst 13440 13441 1 13448 13450
gen 13451
mp 54 13439 13452
intro 13453
* 0 193
= 13455 0
imp 49 13456
all 13457
* 0 0
= 13459 0
ind 49
mul0 0
law 13462
mp 13460 13461 13463
* 0 6
= 13465 1
+ 48 0
+ 13289 0
= 13468 1
add0 48
law 13470
subst 13469 48 0 1000 13471
mulS 0 1
law 13473
subst 13466 13467 0 13472 13474
intro 13475
gen 13476
mp 13458 13464 13477
mp 50 13454 13478
intro 13479
= 113 25
imp 13481 5469
= 128 8
= 127 5
imp 13483 13484
all 13485
spec 40 17 1000
spec 13486 5 13487
spec 13482 1 13488
= 135 1
= 2202 1
spec 14 5 9293
subst 13491 13 8 13492 1000
subst 13490 42 8 13493 2239
mp 36 13489 13494
intro 13495
gen 13496
gen 13497
gen 13498
mp 47 13480 13499
intro 13500
+ 17 193
= 13502 12290
imp 13503 37
imp 38 13504
all 13505
= 9265 1814
imp 13507 104
ind 38
subst 13041 1814 1 1816 1000
subst 3450 9265 1 13510 12309
intro 13511
mp 13508 13509 13512
= 12347 9
inj 25 8
law 13515
+ 112 6
= 13517 1
subst 13518 12290 9 13271 1000
= 1 13517
addS 17 1
law 13521
refl 13502
law 13523
subst 13520 13502 12347 13522 13524
subst 12350 13502 9 13519 13525
mp 13514 13516 13526
mp 36 1000 13527
intro 13528
intro 13529
gen 13530
mp 13506 13513 13531
gen 13532
gen 13533
mp 41 13501 13534
intro 13535
+ 112 18
= 13537 1
+ 976 5
= 13539 1
+ 6674 1
+ 1872 1
= 13542 7387
spec 6629 17 6630
spec 13543 1 13544
= 13539 13
spec 2237 5 2238
refl 19
law 13548
subst 13546 18 6674 13547 13549
subst 13540 13541 31 13545 13550
= 1 13539
+ 976 1
= 13553 7386
spec 1910 5 1911
spec 13554 1 13555
subst 13552 19 20 13556 13549
subst 13538 19 31 13551 13557
gen 13558
gen 13559
gen 13560
mp 35 13536 13561
intro 13562
+ 17 13
+ 135 17
= 1 13565
spec 1910 1 1911
spec 6628 5 13567
refl 26
law 13569
subst 13566 26 13564 13568 13570
= 13537 113
refl 20
law 13573
subst 13572 8 13 6919 13574
subst 13538 13564 26 13571 13575
subst 13540 20 26 13576 13556
gen 13577
gen 13578
gen 13579
mp 30 13563 13580
intro 13581
+ 18 193
+ 17 12290
= 13583 13584
imp 21 13585
all 13586
+ 8 0
+ 5 1814
= 13588 13589
ind 21
+ 18 0
= 13592 1
= 18 25
= 1 9265
refl 1814
law 13596
subst 13595 1814 1 1816 13597
refl 8
law 13599
subst 13594 1 1814 13598 13600
add0 8
law 13602
subst 13593 8 13589 13601 13603
mp 13590 13591 13604
+ 976 6
= 13606 1
s 19
s 13539
= 13609 1
s 20
s 13537
= 13612 1
+ 17 9
+ 112 13223
= 13615 113
= 1 12304
subst 13617 12290 9 13271 12320
refl 13614
law 13619
subst 13616 9 12290 13618 13620
= 1 13615
addS 17 8
law 13623
subst 13622 13614 13611 13624 13620
subst 13613 13614 13584 13621 13625
= 13609 193
refl 13608
law 13628
subst 13627 19 20 1000 13629
subst 13610 13611 13584 13626 13630
addS 18 1
law 13632
subst 13607 13608 13584 13631 13633
intro 13634
gen 13635
mp 13587 13605 13636
gen 13637
gen 13638
mp 24 13582 13639
intro 13640
= 12290 9235
imp 14 13642
all 13643
= 1814 2
ind 14
+ 0 5
= 1 13647
refl 2
law 13649
subst 13648 2 1 1806 13650
subst 13039 1 2 13651 1816
mp 13645 13646 13652
= 13223 1
s 13
= 1 9238
spec 11 1 1000
spec 10 5 13657
subst 13656 9235 13655 13658 9310
= 13223 193
refl 9
law 13661
subst 13660 8 13 1000 13662
subst 13654 13655 9235 13659 13663
subst 12305 9 9235 13664 13271
intro 13665
gen 13666
mp 13644 13653 13667
gen 13668
mp 16 13641 13669
intro 13670
+ 6 193
s 12290
= 13672 13673
imp 10 13674
all 13675
+ 193 0
= 13677 9297
ind 10
+ 6 0
= 13680 1
subst 12244 1 1814 13598 12266
add0 193
law 13683
subst 13681 193 9297 13682 13684
mp 13678 13679 13685
+ 168 6
= 13687 1
s 7
s 9241
= 13690 1
s 9
s 13223
= 13693 193
refl 13692
law 13695
subst 13694 9 12290 13618 13696
= 13690 193
refl 13689
law 13699
subst 13698 7 9 1000 13700
subst 13691 13692 13673 13697 13701
addS 6 1
law 13703
subst 13688 13689 13673 13702 13704
intro 13705
gen 13706
mp 13676 13686 13707
gen 13708
mp 12 13671 13709
intro 13710
+ 0 193
= 13712 193
imp 3 13713
all 13714
+ 0 0
= 13716 0
ind 3
add0 0
law 13719
mp 13717 13718 13720
+ 0 6
= 13722 1
s 2
s 13647
= 13725 193
refl 13724
law 13727
subst 13726 2 1 1000 13728
addS 0 1
law 13730
subst 13723 13724 193 13729 13731
intro 13732
gen 13733
mp 13715 13721 13734
mp 4 13711 13735"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → (((Nat.succ n1) = n0) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))) → False)) → False) → False)) → False) → False)) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))) → False)) → False) → False)) → False) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((((n1 * n1) + (Nat.succ 0)) + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((n0 = ((n2 * n2) + (n3 * n3))) → False)) → False) → False)) → False))))) → (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → False)) → False) → False)) → False) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((n0 = ((n1 * n1) + (n2 * n2))) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (((Nat.succ n1) = n0) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))))) → False)) ∧ (((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))))) → False) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (∃ n3 : Nat, ((((n1 * n1) + (Nat.succ 0)) + (n0 * n2)) = (0 + (n0 * n3))))) → (∃ n2 : Nat, (∃ n3 : Nat, (n0 = ((n2 * n2) + (n3 * n3))))))))) → (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (((∃ n1 : Nat, (∃ n2 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))))) → False) → (∃ n1 : Nat, (∃ n2 : Nat, (n0 = ((n1 * n1) + (n2 * n2)))))))))) :=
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
