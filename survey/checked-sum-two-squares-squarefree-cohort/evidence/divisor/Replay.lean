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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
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
* 5 3
= 27 11
imp 28 7
all 29
imp 30 7
* 5 5
+ 32 1
* 13 11
+ 33 34
* 13 3
+ 0 36
= 35 37
imp 38 7
all 39
imp 40 7
imp 41 7
all 42
imp 43 7
imp 44 7
all 45
imp 46 7
s 2
s 48
* 49 11
+ 13 50
* 49 3
+ 48 52
= 51 53
imp 54 7
all 55
imp 56 7
imp 57 7
all 58
imp 59 7
imp 60 7
imp 47 61
imp 31 62
imp 26 63
all 64
all 65
* 11 11
* 67 3
= 68 5
imp 69 7
all 70
imp 71 7
imp 72 18
all 73
= 4 11
imp 75 7
all 76
imp 77 7
= 12 5
imp 79 7
all 80
imp 81 7
= 3 11
imp 19 83
imp 82 84
all 85
imp 86 7
imp 78 87
imp 88 7
+ 5 50
= 90 53
imp 91 7
all 92
imp 93 7
imp 94 7
all 95
imp 96 7
imp 97 7
imp 82 98
imp 89 99
all 100
imp 101 47
imp 74 102
all 103
imp 104 7
imp 66 105
imp 106 7
all 99
imp 47 108
imp 108 47
imp 110 7
imp 109 111
imp 112 7
imp 74 113
all 114
imp 107 115"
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
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
imp 183 118
all 226
all 227
s 51
+ 229 1
= 230 5
imp 231 89
all 232
imp 233 89
= 59 17
imp 235 89
all 236
imp 237 89
= 1 51
imp 239 89
= 1 5
imp 240 241
imp 238 242
all 243
imp 244 89
imp 234 245
imp 246 89
imp 247 89
imp 241 89
imp 249 89
imp 240 250
imp 251 89
imp 252 89
imp 238 253
imp 254 89
imp 255 89
all 256
imp 257 89
imp 248 258
imp 234 259
all 260
= 48 5
imp 262 89
all 263
imp 264 89
imp 265 201
all 266
= 70 5
imp 268 89
all 269
imp 270 89
= 5 0
imp 272 89
imp 202 273
imp 271 274
all 275
all 276
+ 51 1
= 278 5
imp 279 89
all 280
imp 281 89
= 25 69
imp 283 89
all 284
imp 285 89
imp 282 286
all 287
all 288
imp 202 118
imp 271 290
all 291
all 292
= 7 17
imp 294 89
all 295
imp 296 89
imp 297 89
imp 234 298
imp 299 89
imp 300 89
imp 238 301
imp 302 89
imp 303 89
all 304
imp 305 89
imp 248 306
imp 234 307
all 308
* 122 1
= 310 17
imp 311 89
all 312
imp 313 89
= 310 5
imp 315 89
all 316
imp 317 89
imp 271 318
imp 314 319
all 320
all 321
all 322
* 0 0
+ 324 1
= 325 0
imp 326 89
all 327
imp 328 89
* 51 51
= 278 330
imp 331 89
all 332
imp 333 89
imp 334 89
imp 329 335
imp 336 89
imp 210 297
all 338
all 339
imp 196 89
imp 341 214
all 342
all 343
* 5 5
s 345
+ 346 1
* 6 6
= 347 348
imp 349 89
all 350
imp 351 89
all 352
+ 345 1
= 354 345
imp 355 89
all 356
imp 357 89
imp 352 89
imp 358 359
imp 360 89
all 361
= 354 17
imp 363 89
all 364
imp 365 89
= 179 348
imp 367 89
all 368
imp 369 89
imp 370 89
imp 366 371
imp 372 89
s 122
= 354 374
imp 375 89
all 376
imp 377 89
s 374
+ 379 1
= 380 348
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
imp 387 89
all 388
imp 389 89
imp 373 390
all 391
all 392
imp 373 89
all 394
imp 395 89
all 396
= 5 51
imp 398 89
imp 197 248
imp 399 400
imp 271 401
all 402
all 403
= 230 17
imp 405 89
all 406
imp 407 89
imp 196 248
imp 408 409
imp 271 410
all 411
all 412
s 137
+ 414 1
= 415 122
imp 416 89
all 417
imp 418 89
= 278 17
imp 420 89
all 421
imp 422 89
s 156
+ 424 1
= 425 158
imp 426 89
all 427
imp 428 89
imp 118 429
imp 423 430
imp 419 431
all 432
all 433
all 434
all 435
= 7 345
imp 437 89
all 438
imp 439 89
imp 234 440
all 441
imp 373 297
imp 408 443
all 444
all 445
all 443
imp 234 447
all 448
* 17 17
+ 450 1
= 451 122
imp 452 89
all 453
imp 454 89
= 354 122
imp 456 89
all 457
imp 458 89
+ 374 1
= 460 348
imp 461 89
all 462
imp 463 89
imp 464 89
imp 459 465
imp 466 89
imp 467 118
imp 455 468
all 469
all 470
all 471
all 468
imp 238 89
imp 473 474
imp 234 475
all 476
imp 477 89
imp 234 478
imp 479 89
imp 247 480
imp 480 247
imp 482 89
imp 481 483
imp 484 89
all 485
= 59 122
imp 487 89
all 488
imp 489 89
imp 490 89
imp 214 491
imp 234 492
all 493
= 1 17
imp 240 495
imp 490 496
all 497
imp 498 89
imp 408 499
imp 500 89
imp 494 501
imp 370 502
imp 408 503
all 504
all 505
= 230 229
imp 507 89
all 508
imp 509 89
= 59 229
imp 511 89
all 512
imp 513 89
= 1 229
imp 240 515
imp 514 516
all 517
imp 518 89
imp 510 519
imp 520 89
imp 247 474
imp 522 89
imp 523 89
all 524
imp 525 89
imp 240 526
all 527
= 59 137
imp 529 89
all 530
imp 531 89
s 229
s 533
* 534 5
+ 17 535
* 534 1
+ 533 537
= 536 538
imp 539 89
all 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 545 89
imp 532 546
imp 247 547
all 548
imp 238 546
imp 247 550
all 551
imp 235 552
imp 549 553
all 554
all 555
all 556
imp 282 207
all 558
= 278 6
imp 560 89
all 561
imp 562 89
all 563
= 7 374
imp 565 89
all 566
imp 567 89
* 374 1
+ 569 5
= 570 17
imp 571 89
all 572
imp 573 89
imp 574 89
imp 568 575
imp 576 89
imp 577 89
all 578
imp 579 89
all 580
all 581
= 7 122
imp 583 89
all 584
imp 585 89
+ 69 1
= 587 122
imp 588 89
imp 586 589
imp 590 89
imp 591 89
all 592
imp 593 89
imp 594 89
all 595
imp 596 89
imp 282 597
all 598
all 599
* 137 122
+ 601 17
* 137 5
+ 602 603
* 137 1
+ 17 605
= 604 606
imp 607 89
all 608
imp 609 89
imp 610 89
all 611
imp 612 89
all 613
all 614
all 615
v n5
* 617 5
+ 137 618
* 617 1
+ 122 620
= 619 621
imp 622 89
all 623
imp 624 89
imp 625 89
all 626
imp 627 89
+ 122 618
+ 17 620
= 629 630
imp 631 89
all 632
imp 633 89
imp 634 89
all 635
imp 636 89
= 619 630
imp 638 89
all 639
imp 640 89
imp 641 89
all 642
imp 643 89
imp 637 644
imp 628 645
all 646
all 647
all 648
all 649
+ 17 158
+ 17 310
= 651 652
imp 653 89
all 654
imp 655 89
imp 656 89
all 657
imp 658 89
all 659
all 660
= 7 534
imp 662 89
all 663
imp 664 89
imp 515 89
imp 666 89
imp 240 667
imp 202 668
imp 546 669
imp 665 670
all 671
= 8 0
imp 673 89
all 674
imp 675 89
imp 676 201
all 677
= 310 18
imp 679 89
all 680
imp 681 89
imp 682 318
imp 314 683
all 684
all 685
all 686
imp 682 314
imp 318 688
all 689
all 690
all 691
+ 0 310
= 651 693
imp 694 89
all 695
imp 696 89
imp 697 89
all 698
imp 699 89
imp 700 271
all 701
all 702
+ 17 137
+ 704 618
+ 17 122
+ 706 620
= 705 707
imp 708 89
all 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 628
all 715
all 716
all 717
all 718
+ 122 603
= 720 606
imp 721 89
all 722
imp 723 89
imp 724 89
all 725
imp 726 89
+ 17 603
+ 122 605
= 728 729
imp 730 89
all 731
imp 732 89
imp 733 89
all 734
imp 735 89
imp 727 736
all 737
all 738
all 739
imp 628 714
all 741
all 742
all 743
all 744
imp 271 700
all 746
all 747
+ 122 17
+ 749 605
= 720 750
imp 751 89
all 752
imp 753 89
imp 754 89
all 755
imp 756 89
imp 757 318
imp 318 757
imp 759 89
imp 758 760
imp 761 89
all 762
all 763
all 764
+ 706 1
= 766 5
imp 767 89
all 768
imp 769 89
imp 196 770
imp 727 771
all 772
all 773
all 774
+ 5 122
= 179 776
imp 777 89
all 778
imp 779 89
imp 780 118
imp 727 781
all 782
all 783
all 784
= 179 122
imp 786 89
all 787
imp 788 89
imp 586 114
imp 789 790
imp 727 791
all 792
all 793
all 794
+ 0 535
= 796 538
imp 797 89
all 798
imp 799 89
imp 800 89
all 801
imp 802 89
imp 803 89
+ 156 618
* 122 17
+ 806 620
= 805 807
imp 808 89
all 809
imp 810 89
imp 811 89
all 812
imp 813 89
imp 628 814
all 815
all 816
all 817
all 818
* 17 137
+ 820 618
* 17 122
+ 822 620
= 821 823
imp 824 89
all 825
imp 826 89
imp 827 89
all 828
imp 829 89
imp 628 830
all 831
all 832
all 833
all 834
v n6
* 836 5
+ 617 837
* 836 1
+ 137 839
= 838 840
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
+ 122 837
+ 17 839
= 848 849
imp 850 89
all 851
imp 852 89
imp 853 89
all 854
imp 855 89
* 617 122
+ 857 837
+ 156 839
= 858 859
imp 860 89
all 861
imp 862 89
imp 863 89
all 864
imp 865 89
imp 856 866
imp 847 867
all 868
all 869
all 870
all 871
all 872
+ 229 535
= 874 538
imp 875 89
all 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
+ 51 535
= 883 538
imp 884 89
all 885
imp 886 89
imp 887 89
all 888
imp 889 89
imp 890 89
+ 122 535
= 892 538
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 899 89
+ 806 535
= 901 538
imp 902 89
all 903
imp 904 89
imp 905 89
all 906
imp 907 89
imp 908 89
imp 546 909
imp 900 910
all 911
all 912
imp 552 546
all 914
all 550
imp 552 916
all 917
imp 916 552
all 919
+ 450 51
+ 921 158
= 922 693
imp 923 89
all 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 929 89
all 930
imp 931 89
imp 932 900
imp 271 933
imp 501 934
all 935
all 936
* 345 1
= 938 17
imp 939 89
all 940
imp 941 89
imp 942 239
all 943
imp 552 932
imp 944 945
all 946
imp 947 89
imp 937 948
imp 949 89
imp 932 916
imp 916 932
imp 952 89
imp 951 953
imp 954 89
imp 944 955
imp 950 956
all 957
hyp
spec 957 1 959
mp 950 960 959
mp 944 961 959
intro 962
gen 963
intro 964
intro 965
spec 917 1 959
+ 921 603
+ 0 605
= 968 969
imp 970 89
all 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
mp 937 959 959
intro 980
intro 981
mp 949 959 982
intro 983
dne 984
spec 936 1 985
spec 935 5 986
mp 247 987 959
mp 238 988 959
mp 979 989 959
intro 990
intro 991
gen 992
mp 552 967 993
intro 994
mp 951 959 995
mp 947 959 959
intro 997
intro 998
mp 949 959 999
intro 1000
dne 1001
spec 946 1 1002
mp 944 1003 959
mp 552 1004 959
intro 1005
spec 919 1 959
mp 916 1007 959
mp 552 1006 1008
intro 1009
mp 952 996 1010
intro 1011
intro 1012
intro 1013
gen 1014
mp 958 966 1015
intro 1016
imp 490 546
spec 1018 1 959
mp 238 1019 959
intro 1020
intro 1021
gen 1022
intro 1023
gen 1024
mp 920 1017 1025
intro 1026
spec 914 1 959
spec 548 1 959
mp 247 1029 959
= 70 122
imp 1031 89
all 1032
imp 1033 89
imp 318 271
imp 1034 1035
spec 322 1 959
spec 321 5 1037
spec 1036 17 1038
mp 238 1039 959
mp 1034 1040 959
mp 490 1030 1041
intro 1042
intro 1043
gen 1044
mp 552 1028 1045
intro 1046
gen 1047
intro 1048
gen 1049
mp 918 1027 1050
intro 1051
imp 297 914
all 1053
all 1054
= 7 6
imp 1056 89
all 1057
imp 1058 89
= 7 178
imp 1060 89
all 1061
imp 1062 89
imp 1063 914
spec 1054 203 959
spec 1064 1 1065
spec 102 203 959
mp 1059 1066 1067
gen 1068
intro 1069
all 1064
imp 1054 1071
all 1072
= 7 0
imp 1074 89
all 1075
imp 1076 89
imp 1077 914
all 1078
ind 1054
spec 191 1 959
= 179 0
imp 1082 89
all 1083
imp 1084 89
imp 107 196
imp 1085 1086
= 460 17
imp 1088 89
all 1089
imp 1090 89
= 460 5
imp 1092 89
all 1093
imp 1094 89
imp 118 1095
imp 1091 1096
all 1097
spec 135 203 959
spec 1098 0 1099
spec 1087 1 1100
mp 1077 1101 959
spec 107 1 959
mp 107 1102 1103
mp 190 1081 1104
intro 1105
dne 1106
intro 1107
gen 1108
mp 1079 1080 1109
spec 527 1 959
mp 240 1111 959
+ 137 535
= 1113 538
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
+ 156 535
= 1122 538
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 546 1130
imp 1121 1131
spec 912 5 959
spec 1132 1 1133
mp 900 1134 959
mp 546 1135 959
subst 546 59 17 959 1136
intro 1137
= 7 137
imp 1139 89
all 1140
imp 1141 89
imp 1142 914
spec 1143 1 959
spec 56 1 959
* 51 17
s 1146
+ 1147 1
= 1148 5
imp 1149 89
all 1150
imp 1151 89
= 230 122
imp 1153 89
all 1154
imp 1155 89
= 1148 158
imp 1157 89
all 1158
imp 1159 89
imp 118 1160
imp 423 1161
imp 1156 1162
= 230 137
imp 1164 89
all 1165
imp 1166 89
= 1148 603
imp 1168 89
all 1169
imp 1170 89
imp 118 1171
imp 423 1172
imp 1167 1173
all 1174
all 1163
all 1176
spec 435 51 959
spec 1177 5 1178
spec 1175 1 1179
spec 1163 1 1180
mp 408 959 959
intro 1182
intro 1183
mp 500 959 1184
intro 1185
dne 1186
mp 408 1181 1187
= 0 1
imp 1189 89
imp 1190 282
imp 107 1191
spec 220 0 959
spec 1192 1 1193
mp 107 1194 1103
= 17 0
= 122 1
= 70 0
refl 1
law 1199
subst 241 1 0 959 1200
mul0 5
law 1202
subst 1198 0 1 1201 1203
= 1 69
refl 59
law 1206
subst 1205 59 17 959 1207
subst 1197 59 0 1204 1208
mp 1196 959 1209
intro 1210
refl 0
law 1212
subst 201 0 1 959 1213
mp 201 1211 1214
intro 1215
mp 1190 1195 1216
mp 282 1188 1217
spec 102 1 959
mp 102 1218 1219
subst 1152 59 17 959 1220
subst 1142 55 1 1145 1221
mp 586 1144 1222
= 59 617
imp 1224 89
all 1225
imp 1226 89
imp 1227 546
imp 247 1228
all 1229
imp 1031 552
imp 1230 1231
= 59 836
imp 1233 89
all 1234
imp 1235 89
imp 1236 546
imp 247 1237
all 1238
imp 529 552
imp 1239 1240
all 1241
spec 556 17 959
spec 1242 5 1243
spec 1232 1 1244
mp 549 1245 959
mp 235 1246 959
mp 552 1223 1247
mp 546 1138 1248
intro 1249
spec 548 5 959
mp 501 1251 959
mp 1034 1252 959
mp 900 1250 1253
mp 1121 959 1254
intro 1255
gen 1256
mp 237 959 1257
intro 1258
dne 1259
intro 1260
mp 238 959 959
intro 1262
intro 1263
mp 522 959 1264
intro 1265
dne 1266
mp 238 1261 1267
intro 1268
mp 247 959 959
intro 1270
intro 1271
mp 522 959 1272
intro 1273
dne 1274
mp 247 1269 1275
intro 1276
mp 523 1277 959
mp 900 959 1278
intro 1279
gen 1280
mp 525 1112 1281
intro 1282
dne 1283
mp 546 959 1284
intro 1285
subst 241 1 51 959 1200
subst 546 51 1 1287 959
mp 546 959 1288
intro 1289
mp 240 1286 1290
intro 1291
dne 1292
mp 546 959 1293
intro 1294
subst 546 0 1 1201 959
mp 546 959 1296
intro 1297
mp 202 1295 1298
intro 1299
dne 1300
intro 1301
intro 1302
= 25 122
imp 1304 89
all 1305
imp 1306 89
imp 131 196
imp 789 1308
spec 1098 5 1099
spec 1309 17 1310
mp 297 1311 959
= 179 374
imp 1313 89
all 1314
imp 1315 89
= 460 6
imp 1317 89
all 1318
imp 1319 89
imp 1320 131
spec 227 5 959
spec 1321 17 1322
mp 1316 1323 959
mp 1307 1312 1324
mp 586 1144 1325
intro 1326
gen 1327
mp 1054 1303 1328
intro 1329
gen 1330
intro 1331
gen 1332
mp 1073 1110 1333
mp 1055 1070 1334
mp 915 1052 1335
intro 1336
+ 535 1
= 1338 122
imp 1339 89
imp 665 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
= 278 534
imp 1348 89
all 1349
imp 1350 89
= 587 137
imp 1352 89
imp 586 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 282 1361
spec 599 5 959
spec 1362 534 1363
+ 51 533
= 1365 534
spec 1349 533 959
= 1365 1
+ 51 51
+ 51 1369
+ 51 1370
= 1 534
= 534 1
+ 1370 51
= 1374 1
+ 1369 51
+ 51 1376
= 1377 278
+ 1369 1
+ 51 278
= 1379 1380
+ 51 5
+ 1382 1
+ 51 8
= 1383 1384
all 1385
spec 23 51 959
spec 1386 51 1387
spec 1381 51 1388
refl 1377
law 1390
subst 1378 1376 1370 1389 1391
+ 1370 1
+ 51 1379
= 1393 1394
spec 1386 1369 1387
spec 1395 51 1396
subst 1375 1377 1371 1392 1397
s 1370
= 1 1374
+ 1370 0
s 1401
= 1402 203
add0 1370
law 1404
refl 1402
law 1406
subst 1403 1401 1370 1405 1407
addS 1370 0
law 1409
subst 1375 1402 1399 1408 1410
refl 1374
law 1412
subst 1400 1374 1399 1411 1413
= 534 203
= 533 1
s 1369
= 1 1376
= 1376 1
+ 1369 0
s 1420
= 1421 203
add0 1369
law 1423
refl 1421
law 1425
subst 1422 1420 1369 1424 1426
addS 1369 0
law 1428
subst 1419 1421 1417 1427 1429
refl 1376
law 1431
subst 1418 1376 1417 1430 1432
= 533 203
= 1 1369
= 1369 1
+ 51 0
s 1437
= 1438 203
add0 51
law 1440
refl 1438
law 1442
subst 1439 1437 51 1441 1443
addS 51 0
law 1445
subst 1436 1438 229 1444 1446
refl 1369
law 1448
subst 1435 1369 229 1447 1449
refl 533
law 1451
subst 1434 229 1369 1450 1452
subst 1416 1417 1376 1433 1453
subst 1416 1376 1370 1389 1454
refl 534
law 1456
subst 1415 533 1370 1455 1457
subst 1373 1399 1374 1414 1458
subst 1373 1374 1371 1398 1459
subst 1372 534 1371 1460 1457
= 1365 278
refl 1365
law 1463
subst 1462 533 1370 1455 1464
subst 1368 1371 534 1461 1465
mp 1366 1367 1466
intro 1467
mp 1351 1364 1468
= 1338 137
imp 1470 89
imp 665 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
all 1477
= 587 617
imp 1479 89
imp 586 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 282 1488
spec 599 17 959
spec 1489 534 1490
mp 1351 1491 1468
v n7
+ 1493 535
+ 137 537
= 1494 1495
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
+ 836 535
+ 17 537
= 1503 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1196 89
= 17 51
imp 1513 89
= 17 229
imp 1515 89
= 460 534
imp 1517 89
all 1518
imp 1519 89
spec 671 17 959
mp 1520 1521 959
mp 1121 1522 959
mp 1512 1523 959
mp 1514 1524 959
mp 1516 1525 959
mp 89 959 1526
intro 1527
spec 671 1 959
mp 665 1529 959
mp 546 1530 959
mp 202 1531 959
mp 240 1532 959
mp 666 1533 959
mp 89 959 1534
intro 1535
* 229 229
+ 1537 535
= 1538 538
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
+ 1537 537
= 796 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
= 1538 1504
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
= 796 1504
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1560 1567
imp 1553 1568
+ 122 537
= 796 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
= 892 1504
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 1567
imp 1577 1585
all 1586
= 1113 1570
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
= 1113 1504
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1584 1601
imp 1594 1602
all 1603
all 1604
spec 649 534 959
spec 1605 0 1606
spec 1587 1537 1607
spec 1569 533 1608
+ 0 537
= 1538 1610
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
= 536 1546
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1560 1624
= 536 1570
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1584 1632
all 1633
spec 739 534 959
spec 1634 1537 1635
spec 1625 0 1636
* 534 0
+ 1537 1638
= 1639 1610
imp 1640 89
all 1641
imp 1642 89
spec 1615 0 959
* 534 51
+ 0 1645
= 1639 1646
spec 1641 51 959
= 1639 1
= 1 1646
= 1646 1
+ 0 1371
spec 3 1371 959
= 1646 2
= 1645 1
* 1371 51
= 1656 1
* 1370 51
+ 330 1658
= 1659 1
+ 51 1658
= 1661 278
= 1658 1
* 1369 51
+ 330 1664
= 1665 1
+ 51 1664
= 1667 278
= 1664 1
+ 330 330
= 1670 1
+ 51 330
= 1672 278
spec 56 51 959
refl 1672
law 1675
subst 1673 330 51 1674 1676
+ 1 330
= 1670 1678
refl 1670
law 1680
subst 1679 330 51 1674 1681
subst 1671 1672 1369 1677 1682
* 1369 1
+ 55 55
= 1684 1685
* 1382 1
+ 55 59
= 1687 1688
all 1689
spec 80 51 959
spec 1690 51 1691
spec 1686 51 1692
subst 1669 1670 1369 1683 1693
refl 1667
law 1695
subst 1668 1664 1369 1694 1696
+ 1 1664
= 1665 1698
refl 1665
law 1700
subst 1699 330 51 1674 1701
subst 1666 1667 1370 1697 1702
* 1370 1
+ 55 1684
= 1704 1705
spec 1690 1369 1691
spec 1706 51 1707
subst 1663 1665 1370 1703 1708
refl 1661
law 1710
subst 1662 1658 1370 1709 1711
+ 1 1658
= 1659 1713
refl 1659
law 1715
subst 1714 330 51 1674 1716
subst 1660 1661 1371 1712 1717
* 1371 1
+ 55 1704
= 1719 1720
spec 1690 1370 1691
spec 1721 51 1722
subst 1657 1659 1371 1718 1723
= 1645 52
refl 1645
law 1726
subst 1725 534 1371 1460 1727
subst 1655 1656 1371 1724 1728
refl 1646
law 1730
subst 1654 1645 1371 1729 1731
subst 1651 1652 1371 1653 1732
subst 1650 1646 1371 1733 1731
+ 1371 0
add0 1371
law 1736
+ 1371 1638
+ 1371 1
= 1738 1739
= 1638 1
* 1371 0
mul0 1371
law 1743
* 1 0
= 1638 1745
refl 1638
law 1747
subst 1746 534 1371 1460 1748
subst 1741 1742 0 1744 1749
refl 1738
law 1751
subst 1740 1638 0 1750 1752
+ 1 1638
= 1639 1754
= 1537 1
* 1369 1369
= 1757 1
+ 1369 1369
spec 1381 1369 1388
* 51 1369
+ 1761 1761
= 1762 1
+ 1369 1761
= 1764 1379
= 1761 1
* 51 278
+ 330 55
= 1767 1768
* 51 8
* 51 5
+ 1771 55
= 1770 1772
all 1773
spec 74 51 959
spec 1774 51 1775
spec 1769 51 1776
subst 1766 1670 1369 1683 1777
refl 1764
law 1779
subst 1765 1761 1369 1778 1780
+ 1 1761
= 1762 1782
refl 1762
law 1784
subst 1783 1761 1369 1778 1785
subst 1763 1764 1759 1781 1786
spec 1686 1369 1692
subst 1758 1762 1759 1787 1788
subst 1758 1759 1371 1760 1789
* 1369 229
= 1791 1684
refl 1791
law 1793
subst 1792 229 1369 1450 1794
* 1 229
= 1537 1796
refl 1537
law 1798
subst 1797 229 1369 1450 1799
subst 1756 1791 1757 1795 1800
subst 1756 1757 1371 1790 1801
refl 1639
law 1803
subst 1755 1537 1371 1802 1804
subst 1649 1738 1735 1753 1805
subst 1649 1735 1371 1737 1806
subst 1649 1371 1646 1734 1807
mp 1647 1648 1808
intro 1809
mp 1643 1644 1810
intro 1811
mp 1617 1637 1812
mp 1553 1609 1813
* 1493 836
+ 1815 535
= 1816 538
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
+ 1815 537
= 1538 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
v n8
* 1832 1493
+ 1833 537
= 1538 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
+ 1833 535
= 1842 1504
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 1560
imp 1841 1850
= 1538 1570
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1584 1560
imp 1858 1859
all 1860
* 617 137
spec 1605 1537 1606
spec 1861 1862 1863
spec 1851 533 1864
= 1816 1546
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
= 536 1834
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1849 1879
spec 1634 1862 1635
spec 1880 1537 1881
+ 229 537
= 1503 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
= 1494 1883
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
+ 1832 535
= 1898 1883
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
= 1494 1504
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
* 229 17
+ 1913 537
= 1842 1914
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1912 1921
imp 1905 1922
v n9
+ 1924 535
= 1925 1883
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
* 1924 122
+ 1933 535
= 1934 1914
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1584 1941
imp 1932 1942
all 1943
v n10
+ 1945 535
= 1946 1495
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
* 1945 122
+ 1954 535
+ 156 537
= 1955 1956
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1584 1963
imp 1953 1964
all 1965
all 1966
+ 617 535
= 1968 1495
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
+ 857 535
= 1976 1956
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1584 1983
imp 1975 1984
all 1985
all 1986
all 1987
spec 872 534 959
spec 1988 617 1989
spec 1967 229 1990
spec 1944 137 1991
spec 1923 229 1992
= 1898 1504
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
subst 2000 17 229 959 959
mp 1897 1993 2001
subst 1912 1 229 959 959
mp 1890 2002 2003
mp 1872 1882 2004
mp 1831 1865 2005
mp 1823 2006 959
mp 1545 1814 2007
mp 803 959 2008
mp 89 959 2009
intro 2010
mp 666 1536 2011
intro 2012
dne 2013
mp 89 959 2014
intro 2015
* 229 51
+ 2017 535
= 2018 538
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
+ 2017 537
= 874 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
= 2018 1504
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
= 874 1504
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2040 2047
imp 2033 2048
= 874 1570
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 1584 2047
imp 2056 2057
all 2058
spec 1605 229 1606
spec 2059 2017 2060
spec 2049 533 2061
= 2018 1883
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
= 536 2026
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2040 2076
spec 1634 2017 1635
spec 2077 229 2078
+ 2017 1638
= 2080 1883
imp 2081 89
all 2082
imp 2083 89
spec 2067 0 959
+ 229 1638
= 2080 2086
spec 2082 0 959
= 2080 1
= 1 2086
= 2086 1
+ 1369 1638
= 2092 1379
refl 2092
law 2094
subst 2093 1638 0 1750 2095
= 2086 1754
refl 2086
law 2098
subst 2097 229 1369 1450 2099
subst 2091 2092 1420 2096 2100
subst 2091 1420 1369 1424 2101
subst 2090 2086 1369 2102 2099
= 2080 1754
= 2017 1
= 2017 52
refl 2017
law 2107
subst 2106 229 1369 1450 2108
subst 2105 1664 1369 1694 2109
refl 2080
law 2111
subst 2104 2017 1369 2110 2112
subst 2089 2092 1420 2096 2113
subst 2089 1420 1369 1424 2114
subst 2089 1369 2086 2103 2115
mp 2087 2088 2116
intro 2117
mp 2084 2085 2118
intro 2119
mp 2069 2079 2120
mp 2033 2062 2121
= 2018 1824
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
= 2018 1834
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 1849 2040
imp 2136 2137
= 2018 1570
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 1584 2040
imp 2145 2146
all 2147
spec 1605 2017 1606
spec 2148 1862 2149
spec 2138 533 2150
= 1816 2026
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
spec 1880 2017 1881
+ 51 537
= 1503 2160
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
spec 1923 51 1992
mp 1897 2168 2001
subst 1912 1 51 959 959
mp 2167 2169 2170
mp 2158 2159 2171
mp 2129 2151 2172
mp 1823 2173 959
mp 2025 2122 2174
mp 881 959 2175
mp 89 959 2176
intro 2177
mp 240 2016 2178
intro 2179
dne 2180
mp 89 959 2181
intro 2182
* 229 0
+ 2184 535
= 2185 538
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
+ 2184 537
= 796 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
= 2185 1504
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 1567
imp 2200 2208
spec 1587 2184 1607
spec 2209 533 2210
= 2185 1610
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
= 536 2193
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2207 2225
spec 1634 2184 1635
spec 2226 0 2227
+ 2184 1638
= 2229 1610
imp 2230 89
all 2231
imp 2232 89
spec 2216 0 959
+ 0 1638
= 2229 2235
spec 2231 0 959
= 2229 1
= 1 2235
= 2235 1
+ 0 0
add0 0
law 2242
= 2235 2
refl 2235
law 2245
subst 2244 1638 0 1750 2246
subst 2240 2241 0 2243 2247
subst 2239 2235 0 2248 2246
= 2229 1754
= 2184 1
* 1369 0
mul0 1369
law 2253
= 2184 1745
refl 2184
law 2256
subst 2255 229 1369 1450 2257
subst 2251 2252 0 2254 2258
refl 2229
law 2260
subst 2250 2184 0 2259 2261
subst 2238 2235 2241 2247 2262
subst 2238 2241 0 2243 2263
subst 2238 0 2235 2249 2264
mp 2236 2237 2265
intro 2266
mp 2233 2234 2267
intro 2268
mp 2218 2228 2269
mp 2200 2211 2270
= 2185 1824
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
= 2185 1834
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 1849 2207
imp 2285 2286
= 2185 1570
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 1584 2207
imp 2294 2295
all 2296
spec 1605 2184 1606
spec 2297 1862 2298
spec 2287 533 2299
= 1816 2193
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
spec 1880 2184 1881
= 1503 1610
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
spec 1923 0 1992
mp 1897 2316 2001
subst 1912 1 0 959 959
mp 2315 2317 2318
mp 2307 2308 2319
mp 2278 2300 2320
mp 1823 2321 959
mp 2192 2271 2322
mp 803 959 2323
mp 89 959 2324
intro 2325
mp 202 2183 2326
intro 2327
dne 2328
mp 89 959 2329
intro 2330
mp 1516 1528 2331
intro 2332
dne 2333
mp 89 959 2334
intro 2335
* 51 229
+ 2337 535
= 2338 538
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
+ 2337 537
= 874 2346
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
= 2338 1504
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 2047
imp 2353 2361
spec 2059 2337 2060
spec 2362 533 2363
= 2338 1883
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
= 536 2346
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2360 2378
spec 1634 2337 1635
spec 2379 229 2380
+ 2337 1638
= 2382 1883
imp 2383 89
all 2384
imp 2385 89
spec 2369 0 959
= 2382 2086
spec 2384 0 959
= 2382 1
= 2382 1754
= 2337 1
= 2337 55
refl 2337
law 2394
subst 2393 229 1369 1450 2395
subst 2392 1761 1369 1778 2396
refl 2382
law 2398
subst 2391 2337 1369 2397 2399
subst 2390 2092 1420 2096 2400
subst 2390 1420 1369 1424 2401
subst 2390 1369 2086 2103 2402
mp 2388 2389 2403
intro 2404
mp 2386 2387 2405
intro 2406
mp 2371 2381 2407
mp 2353 2364 2408
= 2338 1824
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
= 2338 1834
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 1849 2360
imp 2423 2424
= 2338 1570
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 1584 2360
imp 2432 2433
all 2434
spec 1605 2337 1606
spec 2435 1862 2436
spec 2425 533 2437
= 1816 2346
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
spec 1880 2337 1881
= 1494 2160
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
= 1898 2160
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
+ 1146 537
= 1842 2461
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 1912 2468
imp 2460 2469
= 1925 2160
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
= 1934 2461
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 1584 2484
imp 2477 2485
all 2486
spec 1967 51 1990
spec 2487 137 2488
spec 2470 229 2489
subst 2000 17 51 959 959
mp 2453 2490 2491
mp 1890 2492 2003
mp 2445 2446 2493
mp 2416 2438 2494
mp 1823 2495 959
mp 2345 2409 2496
mp 881 959 2497
mp 89 959 2498
intro 2499
mp 666 1536 2500
intro 2501
dne 2502
mp 89 959 2503
intro 2504
+ 330 535
= 2506 538
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
+ 330 537
= 883 2514
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
= 2506 1504
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
= 883 1504
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2528 2535
imp 2521 2536
= 883 1570
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 1584 2535
imp 2544 2545
all 2546
spec 1605 51 1606
spec 2547 330 2548
spec 2537 533 2549
= 2506 2160
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
= 536 2514
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2528 2564
spec 1634 330 1635
spec 2565 51 2566
+ 330 1638
= 2568 2160
imp 2569 89
all 2570
imp 2571 89
spec 2555 0 959
+ 51 1638
= 2568 2574
spec 2570 0 959
= 2568 1
= 1 2574
= 2574 1
= 2574 278
refl 2574
law 2581
subst 2580 1638 0 1750 2582
subst 2579 1437 51 1441 2583
subst 2578 2574 51 2584 2582
= 2568 1754
refl 2568
law 2587
subst 2586 330 51 1674 2588
subst 2577 2574 1437 2583 2589
subst 2577 1437 51 1441 2590
subst 2577 51 2574 2585 2591
mp 2575 2576 2592
intro 2593
mp 2572 2573 2594
intro 2595
mp 2557 2567 2596
mp 2521 2550 2597
= 2506 1824
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
= 2506 1834
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 1849 2528
imp 2612 2613
= 2506 1570
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 1584 2528
imp 2621 2622
all 2623
spec 1605 330 1606
spec 2624 1862 2625
spec 2614 533 2626
= 1816 2514
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
spec 1880 330 1881
spec 2470 51 2489
mp 2453 2636 2491
mp 2167 2637 2170
mp 2634 2635 2638
mp 2605 2627 2639
mp 1823 2640 959
mp 2513 2598 2641
mp 890 959 2642
mp 89 959 2643
intro 2644
mp 240 2505 2645
intro 2646
dne 2647
mp 89 959 2648
intro 2649
* 51 0
+ 2651 535
= 2652 538
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
+ 2651 537
= 796 2660
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
= 2652 1504
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 1567
imp 2667 2675
spec 1587 2651 1607
spec 2676 533 2677
= 2652 1610
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
= 536 2660
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2674 2692
spec 1634 2651 1635
spec 2693 0 2694
+ 2651 1638
= 2696 1610
imp 2697 89
all 2698
imp 2699 89
spec 2683 0 959
= 2696 2235
spec 2698 0 959
= 2696 1
= 2696 1754
mul0 51
law 2706
refl 2696
law 2708
subst 2705 2651 0 2707 2709
subst 2704 2235 2241 2247 2710
subst 2704 2241 0 2243 2711
subst 2704 0 2235 2249 2712
mp 2702 2703 2713
intro 2714
mp 2700 2701 2715
intro 2716
mp 2685 2695 2717
mp 2667 2678 2718
= 2652 1824
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
= 2652 1834
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 1849 2674
imp 2733 2734
= 2652 1570
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 1584 2674
imp 2742 2743
all 2744
spec 1605 2651 1606
spec 2745 1862 2746
spec 2735 533 2747
= 1816 2660
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
spec 1880 2651 1881
spec 2470 0 2489
mp 2453 2757 2491
mp 2315 2758 2318
mp 2755 2756 2759
mp 2726 2748 2760
mp 1823 2761 959
mp 2659 2719 2762
mp 803 959 2763
mp 89 959 2764
intro 2765
mp 202 2650 2766
intro 2767
dne 2768
mp 89 959 2769
intro 2770
mp 1514 2336 2771
intro 2772
dne 2773
mp 89 959 2774
intro 2775
* 0 229
+ 2777 535
= 2778 538
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
+ 2777 537
= 796 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
= 2778 1504
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 1567
imp 2793 2801
spec 1587 2777 1607
spec 2802 533 2803
= 2778 1610
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
= 536 2786
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2800 2818
spec 1634 2777 1635
spec 2819 0 2820
+ 2777 1638
= 2822 1610
imp 2823 89
all 2824
imp 2825 89
spec 2809 0 959
= 2822 2235
spec 2824 0 959
= 2822 1
= 2822 1754
= 2777 1
* 0 1369
spec 49 1369 959
= 2777 48
refl 2777
law 2836
subst 2835 229 1369 1450 2837
subst 2832 2833 0 2834 2838
refl 2822
law 2840
subst 2831 2777 0 2839 2841
subst 2830 2235 2241 2247 2842
subst 2830 2241 0 2243 2843
subst 2830 0 2235 2249 2844
mp 2828 2829 2845
intro 2846
mp 2826 2827 2847
intro 2848
mp 2811 2821 2849
mp 2793 2804 2850
= 2778 1824
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
= 2778 1834
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 1849 2800
imp 2865 2866
= 2778 1570
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 1584 2800
imp 2874 2875
all 2876
spec 1605 2777 1606
spec 2877 1862 2878
spec 2867 533 2879
= 1816 2786
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
spec 1880 2777 1881
= 1494 1610
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
= 1898 1610
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
* 0 17
+ 2903 537
= 1842 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 1912 2911
imp 2902 2912
= 1925 1610
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
= 1934 2904
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 1584 2927
imp 2920 2928
all 2929
spec 1967 0 1990
spec 2930 137 2931
spec 2913 229 2932
subst 2000 17 0 959 959
mp 2895 2933 2934
mp 1890 2935 2003
mp 2887 2888 2936
mp 2858 2880 2937
mp 1823 2938 959
mp 2785 2851 2939
mp 803 959 2940
mp 89 959 2941
intro 2942
mp 666 1536 2943
intro 2944
dne 2945
mp 89 959 2946
intro 2947
* 0 51
+ 2949 535
= 2950 538
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
+ 2949 537
= 796 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
= 2950 1504
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 1567
imp 2965 2973
spec 1587 2949 1607
spec 2974 533 2975
= 2950 1610
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
= 536 2958
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2972 2990
spec 1634 2949 1635
spec 2991 0 2992
+ 2949 1638
= 2994 1610
imp 2995 89
all 2996
imp 2997 89
spec 2981 0 959
= 2994 2235
spec 2996 0 959
= 2994 1
= 2994 1754
spec 49 51 959
refl 2994
law 3005
subst 3003 2949 0 3004 3006
subst 3002 2235 2241 2247 3007
subst 3002 2241 0 2243 3008
subst 3002 0 2235 2249 3009
mp 3000 3001 3010
intro 3011
mp 2998 2999 3012
intro 3013
mp 2983 2993 3014
mp 2965 2976 3015
= 2950 1824
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
= 2950 1834
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 1849 2972
imp 3030 3031
= 2950 1570
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 1584 2972
imp 3039 3040
all 3041
spec 1605 2949 1606
spec 3042 1862 3043
spec 3032 533 3044
= 1816 2958
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
spec 1880 2949 1881
spec 2913 51 2932
mp 2895 3054 2934
mp 2167 3055 2170
mp 3052 3053 3056
mp 3023 3045 3057
mp 1823 3058 959
mp 2957 3016 3059
mp 803 959 3060
mp 89 959 3061
intro 3062
mp 240 2948 3063
intro 3064
dne 3065
mp 89 959 3066
intro 3067
+ 324 535
= 3069 538
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
+ 324 537
= 796 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
= 3069 1504
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 1567
imp 3084 3092
spec 1587 324 1607
spec 3093 533 3094
= 3069 1610
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
= 536 3077
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3091 3109
spec 1634 324 1635
spec 3110 0 3111
+ 324 1638
= 3113 1610
imp 3114 89
all 3115
imp 3116 89
spec 3100 0 959
= 3113 2235
spec 3115 0 959
= 3113 1
= 3113 1754
mul0 0
law 3123
refl 3113
law 3125
subst 3122 324 0 3124 3126
subst 3121 2235 2241 2247 3127
subst 3121 2241 0 2243 3128
subst 3121 0 2235 2249 3129
mp 3119 3120 3130
intro 3131
mp 3117 3118 3132
intro 3133
mp 3102 3112 3134
mp 3084 3095 3135
= 3069 1824
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
= 3069 1834
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 1849 3091
imp 3150 3151
= 3069 1570
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 1584 3091
imp 3159 3160
all 3161
spec 1605 324 1606
spec 3162 1862 3163
spec 3152 533 3164
= 1816 3077
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
spec 1880 324 1881
spec 2913 0 2932
mp 2895 3174 2934
mp 2315 3175 2318
mp 3172 3173 3176
mp 3143 3165 3177
mp 1823 3178 959
mp 3076 3136 3179
mp 803 959 3180
mp 89 959 3181
intro 3182
mp 202 3068 3183
intro 3184
dne 3185
mp 89 959 3186
intro 3187
mp 1512 2776 3188
intro 3189
dne 3190
intro 3191
= 1503 538
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
= 1494 1570
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 1584 1912
imp 3206 3207
= 1898 1570
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 1584 2000
imp 3215 3216
all 3217
spec 1605 137 1606
spec 3218 1 3219
spec 3208 533 3220
mp 1511 3221 959
mp 545 3222 959
mp 3199 959 3223
intro 3224
mp 546 3192 3225
intro 3226
= 1494 538
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
+ 617 537
= 1898 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
= 1968 1504
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 2000
imp 3242 3250
= 1925 1570
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
= 1925 1504
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 1584 3265
imp 3258 3266
all 3267
spec 1605 617 1606
spec 3268 17 3269
spec 3251 533 3270
mp 1502 3271 959
mp 1120 3272 959
mp 3234 959 3273
intro 3274
mp 1121 3227 3275
intro 3276
mp 1470 959 959
intro 3278
intro 3279
mp 1472 959 3280
intro 3281
dne 3282
* 534 137
+ 3284 17
+ 3285 535
= 3286 1504
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
* 534 122
+ 3294 17
+ 3295 535
= 3296 1504
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
all 3303
spec 615 534 959
spec 3304 5 3305
spec 3293 1 3306
subst 1632 1338 137 3283 3307
mp 1511 3277 3308
intro 3309
= 536 3235
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
= 3295 617
imp 3318 89
imp 1520 3319
mp 3318 959 959
intro 3321
intro 3322
mp 3320 959 3323
intro 3324
dne 3325
* 534 836
+ 3327 17
+ 3328 535
= 3329 1504
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
spec 3304 122 3305
spec 3336 17 3337
subst 3317 3295 617 3326 3338
mp 1502 3310 3339
intro 3340
mp 1470 3341 3283
intro 3342
mp 665 959 959
intro 3344
intro 3345
mp 1472 959 3346
intro 3347
dne 3348
mp 665 3343 3349
intro 3350
mp 1473 3351 959
mp 89 959 3352
intro 3353
gen 3354
mp 1475 959 3355
intro 3356
dne 3357
mp 89 959 3358
intro 3359
gen 3360
mp 1478 1492 3361
intro 3362
dne 3363
intro 3364
mp 1339 959 959
intro 3366
intro 3367
mp 1341 959 3368
intro 3369
dne 3370
mp 1339 3365 3371
intro 3372
mp 1341 959 3346
intro 3374
dne 3375
mp 665 3373 3376
intro 3377
mp 1342 3378 959
mp 89 959 3379
intro 3380
gen 3381
mp 1344 959 3382
intro 3383
dne 3384
mp 89 959 3385
intro 3386
gen 3387
mp 1347 1469 3388
intro 3389
dne 3390
intro 3391
intro 3392
intro 3393
gen 3394
gen 3395
mp 913 1337 3396
intro 3397
= 51 533
= 230 533
imp 3400 89
all 3401
imp 3402 89
= 51 1
imp 3404 89
imp 234 3405
spec 199 51 959
spec 3406 533 3407
+ 229 51
= 3409 533
spec 3401 51 959
= 3409 1
= 1 533
subst 3413 533 1370 1455 1452
+ 1 51
= 3409 3415
refl 3409
law 3417
subst 3416 229 1369 1450 3418
subst 3412 1376 1370 1389 3419
subst 3412 1370 533 3414 3420
mp 3410 3411 3421
intro 3422
mp 3403 3408 3423
+ 534 1
= 3425 534
imp 3426 89
all 3427
imp 3428 89
= 230 534
imp 3430 89
all 3431
imp 3432 89
imp 665 3404
imp 3433 3434
imp 2535 3435
= 179 534
imp 3437 89
all 3438
imp 3439 89
imp 665 114
imp 3440 3441
imp 1584 3442
all 3443
spec 794 534 959
spec 3444 51 3445
spec 3436 533 3446
mp 890 3447 959
+ 229 229
= 3449 534
spec 3431 229 959
= 3449 1
+ 1369 229
= 3453 1379
refl 3453
law 3455
subst 3454 229 1369 1450 3456
+ 1 229
= 3449 3458
refl 3449
law 3460
subst 3459 229 1369 1450 3461
subst 3452 3453 1759 3457 3462
subst 3452 1759 1371 1760 3463
subst 3452 1371 534 1461 3464
mp 3450 3451 3465
intro 3466
mp 3433 3448 3467
+ 534 0
= 3469 534
spec 3427 0 959
= 3469 1
+ 1 0
= 3469 3473
refl 3469
law 3475
subst 3474 534 1371 1460 3476
subst 3472 1735 1371 1737 3477
subst 3472 1371 534 1461 3478
mp 3470 3471 3479
intro 3480
mp 3429 3468 3481
mp 3399 3424 3482
intro 3483
mp 891 3398 3484
intro 3485
= 229 533
+ 533 1
= 3488 533
imp 3489 89
all 3490
imp 3491 89
= 3488 5
imp 3493 89
all 3494
imp 3495 89
= 229 1
imp 3497 89
imp 3496 3498
spec 199 229 959
spec 3499 533 3500
+ 533 0
= 3502 533
spec 3490 0 959
= 3502 1
= 3502 3473
refl 3502
law 3507
subst 3506 533 1370 1455 3508
subst 3505 1401 1370 1405 3509
subst 3505 1370 533 3414 3510
mp 3503 3504 3511
intro 3512
mp 3492 3501 3513
= 3488 534
imp 3515 89
all 3516
imp 3517 89
imp 665 3497
imp 3518 3519
imp 2047 3520
spec 3444 229 3445
spec 3521 533 3522
mp 881 3523 959
+ 533 51
= 3525 534
spec 3516 51 959
= 3525 1
= 3525 3415
refl 3525
law 3530
subst 3529 533 1370 1455 3531
subst 3528 1374 1371 1398 3532
subst 3528 1371 534 1461 3533
mp 3526 3527 3534
intro 3535
mp 3518 3524 3536
mp 3429 3537 3481
mp 3487 3514 3538
intro 3539
mp 882 3486 3540
intro 3541
+ 601 837
= 3543 859
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
+ 601 839
= 858 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
* 836 137
* 1493 5
+ 3559 3560
* 1493 1
+ 1862 3562
= 3561 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
+ 1862 3560
+ 17 3562
= 3571 3572
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
= 3561 3572
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3579 3586
imp 3570 3587
* 1493 617
* 1832 5
+ 3589 3590
* 1832 1
+ 122 3592
= 3591 3593
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
+ 122 3590
+ 17 3592
= 3601 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
= 3591 3602
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3609 3616
imp 3600 3617
all 3618
* 1924 5
+ 137 3620
* 1924 1
+ 122 3622
= 3621 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
+ 122 3620
+ 17 3622
= 3631 3632
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
= 3621 3632
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3639 3646
imp 3630 3647
all 3648
all 3649
spec 649 137 959
spec 3650 158 3651
spec 3619 69 3652
spec 3588 70 3653
+ 836 3560
+ 617 3562
= 3655 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
* 836 17
+ 3664 3560
* 617 17
+ 3666 3562
= 3665 3667
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3663 3674
+ 1493 3590
= 3676 3593
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
* 1493 17
+ 3684 3590
+ 806 3592
= 3685 3686
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3683 3693
all 3694
+ 156 3620
+ 806 3622
= 3696 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3630 3704
all 3705
all 3706
spec 818 137 959
spec 3707 122 3708
spec 3695 17 3709
spec 3675 5 3710
mp 847 3711 959
mp 3558 3654 3712
+ 137 3560
+ 122 3562
= 3714 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
+ 820 3560
+ 822 3562
= 3723 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3722 3731
+ 617 3590
= 3733 3593
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
* 17 617
+ 3741 3590
+ 822 3592
= 3742 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3740 3750
all 3751
+ 820 3620
+ 822 3622
= 3753 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3630 3761
all 3762
all 3763
spec 834 137 959
spec 3764 5 3765
spec 3752 1 3766
spec 3732 17 3767
mp 856 3768 959
mp 3550 3713 3769
intro 3770
intro 3771
gen 3772
gen 3773
gen 3774
gen 3775
gen 3776
mp 873 3542 3777
intro 3778
* 122 617
+ 3780 837
* 122 137
+ 3782 839
= 3781 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
* 137 836
+ 3791 3560
* 137 617
+ 3793 3562
= 3792 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
* 836 806
+ 3780 3802
= 3803 3783
imp 3804 89
all 3805
imp 3806 89
spec 3799 69 959
* 617 69
+ 820 3809
* 617 70
+ 822 3811
= 3810 3812
spec 3805 70 959
= 3803 1
* 17 619
+ 617 3664
* 122 3817
= 3818 1
* 17 621
+ 137 837
* 122 3821
= 3822 1
* 1 3741
+ 3824 822
* 836 158
+ 3782 3826
= 1 3827
= 3827 1
+ 822 3824
+ 3782 1
+ 1 3782
= 3831 3832
spec 15 822 959
spec 3833 3824 3834
= 3827 3831
= 3826 1
* 1 17
* 617 3838
* 5 122
* 836 3840
= 3841 1
* 1 3666
* 836 122
* 5 3844
= 3845 59
* 1 836
= 839 3847
spec 66 617 959
spec 3848 17 3849
refl 3843
law 3851
subst 3846 3666 3741 3850 3852
* 1 617
* 3854 17
* 5 836
* 3856 1
* 5 839
= 3857 3858
spec 86 1 959
spec 85 617 3860
spec 3859 17 3861
* 620 17
* 837 122
* 1 122
= 3864 3865
spec 3848 1 3849
refl 3863
law 3868
subst 3866 620 3854 3867 3869
= 1 3864
* 837 1
* 836 59
= 3872 3873
* 3560 1
* 1493 59
= 3875 3876
all 3877
spec 86 617 959
spec 3878 1 3879
spec 3874 17 3880
subst 3871 3863 3839 3881 3869
subst 3842 3863 3855 3870 3882
subst 3842 3855 3843 3862 3883
subst 3842 3843 3824 3853 3884
= 3826 839
= 310 3865
spec 66 17 959
spec 3887 1 3888
refl 3811
law 3890
subst 3886 70 3838 3889 3891
subst 3837 3839 3824 3885 3892
refl 3812
law 3894
subst 3836 3811 3824 3893 3895
subst 3829 3830 3825 3835 3896
subst 3828 3812 3825 3897 3895
+ 3854 122
* 17 3899
+ 3856 137
* 122 3901
= 3902 1
* 17 3854
+ 3904 822
* 122 3856
+ 3906 3782
= 3907 3832
= 3906 1
* 3838 617
* 3840 1
* 5 310
= 3911 3912
spec 85 17 3860
spec 3913 617 3914
* 70 617
* 158 836
= 3917 3847
refl 3916
law 3919
subst 3918 70 3838 3889 3920
= 1 3917
* 158 1
* 122 59
= 3923 3924
* 603 1
* 137 59
= 3926 3927
all 3928
spec 86 17 959
spec 3929 1 3930
spec 3925 617 3931
subst 3922 3916 3904 3932 3920
subst 3909 3916 3910 3921 3933
subst 3909 3910 3824 3915 3934
refl 3905
law 3936
subst 3908 3904 3824 3935 3937
+ 3856 1
* 122 3939
+ 3906 310
= 3940 3941
* 137 8
+ 603 605
= 3943 3944
all 3945
spec 74 17 959
spec 3946 3854 3947
spec 3942 122 3948
subst 3903 3905 3825 3938 3949
= 3822 310
= 3821 1
+ 122 3854
+ 1 137
= 138 3954
spec 15 122 959
spec 3955 3854 3956
= 3821 138
refl 621
law 3959
subst 3958 620 3854 3867 3960
subst 3952 3953 3899 3957 3961
refl 3820
law 3963
subst 3951 621 3899 3962 3964
subst 3823 3900 3825 3950 3965
subst 3823 3825 3812 3898 3966
= 3818 310
refl 3816
law 3969
subst 3968 619 621 959 3970
subst 3819 3820 3812 3967 3971
* 5 3741
+ 3973 820
= 1 3818
* 5 617
+ 3976 137
* 17 3977
* 17 836
+ 3979 617
* 122 3980
= 3981 1
* 17 3976
+ 3983 820
* 122 3979
+ 3985 3780
+ 1 3780
= 3986 3987
= 3985 1
* 5 17
* 3990 617
* 822 1
* 17 310
= 3992 3993
all 3925
spec 86 5 959
spec 3995 17 3996
spec 3994 617 3997
* 69 617
* 806 836
= 4000 3847
spec 3887 5 3888
refl 3999
law 4003
subst 4001 69 3990 4002 4004
= 1 4000
* 806 1
* 122 70
= 4007 4008
spec 3929 5 3930
spec 4009 617 4010
subst 4006 3999 3983 4011 4004
subst 3989 3999 3991 4005 4012
subst 3989 3991 3973 3998 4013
refl 3984
law 4015
subst 3988 3983 3973 4014 4016
+ 3979 1
* 122 4018
+ 3985 310
= 4019 4020
spec 3946 3976 3947
spec 4021 137 4022
subst 3982 3984 3974 4017 4023
= 3817 1
+ 137 3976
+ 617 1
+ 1 617
= 4027 4028
spec 15 137 959
spec 4029 3976 4030
= 3817 4027
spec 3848 5 3849
refl 619
law 4034
subst 4032 618 3976 4033 4035
subst 4025 4026 3977 4031 4036
subst 3968 619 3977 4037 3970
subst 3819 3978 3974 4024 4038
subst 3975 3816 3974 4039 3970
+ 820 3973
+ 3780 1
= 4042 3987
spec 15 820 959
spec 4043 3973 4044
= 3803 4042
= 3802 1
* 617 3990
* 836 822
= 4049 1
* 5 3666
* 17 3844
= 4052 70
refl 4051
law 4054
subst 4053 3666 3741 3850 4055
* 3976 17
* 3979 1
* 17 839
= 4058 4059
spec 3995 617 3996
spec 4060 17 4061
* 618 17
* 3664 122
= 4064 3865
refl 4063
law 4066
subst 4065 618 3976 4033 4067
= 1 4064
* 3664 1
* 836 70
= 4070 4071
spec 3878 5 3879
spec 4072 17 4073
subst 4069 4063 4048 4074 4067
subst 4050 4063 4057 4068 4075
subst 4050 4057 4051 4062 4076
subst 4050 4051 3973 4056 4077
= 3802 839
refl 3809
law 4080
subst 4079 69 3990 4002 4081
subst 4047 4048 3973 4078 4082
refl 3810
law 4084
subst 4046 3809 3973 4083 4085
subst 3815 4041 3974 4045 4086
subst 3815 3974 3816 4040 4087
subst 3815 3816 3812 3972 4088
mp 3813 3814 4089
intro 4090
mp 3807 3808 4091
intro 4092
mp 3801 959 4093
intro 4094
gen 4095
mp 624 959 4096
intro 4097
dne 4098
mp 3790 959 4099
intro 4100
gen 4101
mp 627 959 4102
intro 4103
dne 4104
intro 4105
gen 4106
gen 4107
gen 4108
gen 4109
mp 835 3779 4110
intro 4111
+ 857 3802
= 4113 3551
imp 4114 89
all 4115
imp 4116 89
spec 3568 69 959
+ 156 3809
+ 806 3811
= 4119 4120
spec 4115 70 959
= 4113 1
* 619 17
* 3817 122
= 4125 1
* 621 17
* 3821 122
= 4128 1
+ 601 3826
= 1 4130
= 4130 1
+ 1 3826
= 4130 4133
* 1 137
= 605 4135
spec 66 122 959
spec 4136 17 4137
refl 4120
law 4139
subst 4134 806 822 4138 4140
subst 4132 3812 3830 3896 4141
subst 4132 3830 3825 3835 4142
subst 4131 4120 3825 4143 4140
* 3899 17
* 3901 122
= 4146 1
+ 3855 806
* 3856 122
+ 4149 601
= 4150 1
+ 3824 806
* 122 836
* 5 4153
+ 4154 601
+ 4154 1
= 4155 4156
refl 4152
law 4158
subst 4157 806 822 4138 4159
+ 1 601
= 4150 4161
= 4149 1
subst 4163 3843 3824 3853 3862
refl 4148
law 4165
subst 4162 3855 3824 4164 4166
subst 4151 4152 3825 4160 4167
* 3901 1
+ 3857 605
= 4169 4170
* 17 1493
+ 4172 5
* 4173 1
* 4172 1
+ 4175 59
= 4174 4176
all 4177
spec 80 3854 959
spec 4178 122 4179
spec 4171 17 4180
subst 4147 4148 3825 4168 4181
= 4128 3865
refl 4127
law 4184
subst 4183 621 3899 3962 4185
subst 4129 4145 3825 4182 4186
subst 4129 3825 4120 4144 4187
= 4125 3865
refl 4124
law 4190
subst 4189 619 621 959 4191
subst 4126 4127 4120 4188 4192
= 1 4125
* 3977 17
* 3980 122
= 4196 1
+ 4057 156
* 3979 122
+ 4199 857
= 4200 1
+ 3973 156
* 17 4153
+ 4203 857
+ 4203 1
= 4204 4205
= 620 3854
spec 66 137 959
spec 4207 17 4208
refl 4202
law 4210
subst 4206 156 820 4209 4211
+ 1 857
= 4200 4213
= 4199 1
subst 4215 4051 3973 4056 4062
refl 4198
law 4217
subst 4214 4057 3973 4216 4218
subst 4201 4202 3974 4212 4219
* 3980 1
+ 4058 620
= 4221 4222
* 122 1493
+ 4224 5
* 4225 1
* 4224 1
+ 4227 59
= 4226 4228
all 4229
spec 80 3976 959
spec 4230 137 4231
spec 4223 17 4232
subst 4197 4198 3974 4220 4233
subst 4189 619 3977 4037 4191
subst 4126 4195 3974 4234 4235
subst 4194 4124 3974 4236 4191
+ 1 3802
= 4113 4238
refl 4119
law 4240
subst 4239 156 820 4209 4241
subst 4123 3810 4041 4086 4242
subst 4123 4041 3974 4045 4243
subst 4123 3974 4124 4237 4244
subst 4123 4124 4120 4193 4245
mp 4121 4122 4246
intro 4247
mp 4117 4118 4248
intro 4249
mp 3570 959 4250
intro 4251
gen 4252
mp 624 959 4253
intro 4254
dne 4255
mp 3558 959 4256
intro 4257
gen 4258
mp 627 959 4259
intro 4260
dne 4261
intro 4262
gen 4263
gen 4264
gen 4265
gen 4266
mp 819 4112 4267
intro 4268
= 0 533
= 278 533
imp 4271 89
all 4272
imp 4273 89
imp 282 1190
spec 199 0 959
spec 4275 533 4276
+ 51 229
= 4278 533
spec 4272 229 959
= 4278 1
= 4278 278
refl 4278
law 4283
subst 4282 229 1369 1450 4284
subst 4281 1370 533 3414 4285
mp 4279 4280 4286
intro 4287
mp 4274 4277 4288
imp 665 1189
imp 1351 4290
imp 1567 4291
spec 3444 0 3445
spec 4292 533 4293
mp 803 4294 959
mp 1351 4295 1468
mp 3429 4296 3481
mp 4270 4289 4297
intro 4298
mp 804 4269 4299
intro 4300
= 8 122
imp 4302 89
all 4303
imp 4304 89
= 17 1
imp 4305 4306
imp 131 4307
spec 224 5 959
spec 4308 1 4309
+ 5 137
= 460 4311
imp 4312 89
all 4313
imp 4314 89
imp 4315 131
imp 644 4316
+ 5 617
= 179 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 118
imp 856 4323
all 4324
spec 784 17 959
spec 4325 5 4326
spec 4317 1 4327
mp 727 4328 959
= 123 776
imp 4330 89
all 4331
imp 4332 89
= 460 137
imp 4334 89
all 4335
imp 4336 89
= 138 5
imp 4338 89
all 4339
imp 4340 89
imp 4341 1095
imp 4337 4342
= 415 17
imp 4344 89
all 4345
imp 4346 89
= 415 5
imp 4348 89
all 4349
imp 4350 89
imp 118 4351
imp 4347 4352
all 4353
spec 135 6 959
spec 4354 17 4355
spec 4343 42 4356
mp 789 4357 959
= 25 42
spec 4331 1 959
+ 1 122
= 123 4361
spec 15 17 959
spec 4362 1 4363
mp 4359 4360 4364
intro 4365
mp 4333 4358 4366
mp 780 4329 4367
mp 118 4310 4368
= 7 706
imp 4370 89
all 4371
imp 4372 89
= 179 4311
imp 4374 89
all 4375
imp 4376 89
imp 4377 118
imp 637 4378
spec 4325 1 4326
spec 4379 5 4380
+ 17 618
+ 137 620
= 4382 4383
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 644 4390
+ 17 837
+ 122 839
= 4392 4393
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 856 4400
all 4401
spec 739 17 959
spec 4402 5 4403
spec 4391 1 4404
mp 727 4405 959
mp 736 4381 4406
= 123 706
imp 4408 89
all 4409
imp 4410 89
= 179 137
imp 4412 89
all 4413
imp 4414 89
imp 4341 196
imp 4415 4416
+ 5 17
spec 1098 17 1099
spec 4417 4418 4419
mp 586 4420 959
= 18 4418
spec 4409 5 959
spec 4362 5 4363
mp 4422 4423 4424
intro 4425
mp 4411 4421 4426
mp 4373 4407 4427
mp 214 4369 4428
intro 4429
intro 4430
intro 4431
gen 4432
gen 4433
gen 4434
mp 795 4301 4435
intro 4436
= 179 17
imp 4438 89
all 4439
imp 4440 89
spec 191 5 959
+ 776 1
= 4443 17
imp 4444 89
all 4445
imp 4446 89
= 460 704
imp 4448 89
all 4449
imp 4450 89
+ 704 1
= 4452 5
imp 4453 89
all 4454
imp 4455 89
imp 4456 1095
imp 4451 4457
spec 4354 42 4355
spec 4458 5 4459
mp 780 4460 959
imp 196 4456
imp 637 4462
+ 17 617
+ 4464 1
= 4465 5
imp 4466 89
all 4467
imp 4468 89
imp 196 4469
imp 856 4470
all 4471
spec 774 17 959
spec 4472 1 4473
spec 4463 5 4474
mp 736 4475 4406
imp 131 89
imp 4477 586
spec 339 5 959
spec 4478 1 4479
mp 210 4480 959
mp 297 4476 4481
mp 4447 4461 4482
mp 4441 4442 4483
intro 4484
dne 4485
intro 4486
intro 4487
gen 4488
gen 4489
gen 4490
mp 785 4437 4491
intro 4492
= 25 178
imp 4494 89
all 4495
imp 4496 89
= 123 374
imp 4498 89
all 4499
imp 4500 89
imp 1095 131
imp 4501 4502
= 138 17
imp 4504 89
all 4505
imp 4506 89
imp 118 4341
imp 4507 4508
all 4509
spec 135 5 959
spec 4510 6 4511
spec 4503 1 4512
spec 112 5 959
mp 4497 4513 4514
mp 196 4515 959
+ 122 137
+ 4517 1
= 4518 17
imp 4519 89
all 4520
imp 4521 89
= 169 17
imp 4523 89
all 4524
imp 4525 89
= 4518 145
imp 4527 89
all 4528
imp 4529 89
+ 137 617
+ 4531 1
= 4532 143
imp 4533 89
all 4534
imp 4535 89
= 144 5
imp 4537 89
all 4538
imp 4539 89
= 4532 5
imp 4541 89
all 4542
imp 4543 89
imp 4540 4544
imp 4536 4545
+ 617 836
+ 4547 1
= 4548 17
imp 4549 89
all 4550
imp 4551 89
= 4548 5
imp 4553 89
all 4554
imp 4555 89
imp 118 4556
imp 4552 4557
all 4558
spec 135 706 959
spec 4559 25 4560
spec 4546 5 4561
= 123 122
imp 4563 89
all 4564
imp 4565 89
= 138 137
imp 4567 89
all 4568
imp 4569 89
= 4027 5
imp 4571 89
all 4572
imp 4573 89
+ 137 5
= 4532 4575
imp 4576 89
all 4577
imp 4578 89
imp 4574 4579
imp 4570 4580
= 4027 617
imp 4582 89
all 4583
imp 4584 89
+ 617 17
+ 4586 1
+ 617 5
= 4587 4588
imp 4589 89
all 4590
imp 4591 89
imp 118 4592
imp 4585 4593
all 4594
+ 836 1
= 4596 122
imp 4597 89
all 4598
imp 4599 89
+ 836 17
+ 4601 1
= 4602 145
imp 4603 89
all 4604
imp 4605 89
imp 118 4606
imp 4600 4607
all 4608
all 4609
spec 154 17 959
spec 4610 17 4611
spec 4595 122 4612
spec 4581 1 4613
spec 102 17 959
mp 4566 4614 4615
= 605 5
imp 4617 89
all 4618
imp 4619 89
= 620 5
imp 4621 89
all 4622
imp 4623 89
imp 202 4574
imp 4624 4625
spec 292 122 959
spec 4626 1 4627
+ 143 620
= 619 4629
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 4620
imp 4620 4636
imp 4638 89
imp 4637 4639
+ 4586 839
= 838 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 4624
imp 4624 4648
imp 4650 89
imp 4649 4651
imp 4652 89
+ 122 3560
+ 749 3562
= 4654 4655
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
= 839 5
imp 4663 89
all 4664
imp 4665 89
imp 4662 4666
imp 4666 4662
imp 4668 89
imp 4667 4669
imp 4670 89
all 4671
spec 764 122 959
spec 4672 17 4673
spec 4653 1 4674
mp 4637 959 959
intro 4676
intro 4677
mp 4640 4675 4678
intro 4679
dne 4680
= 838 849
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
= 1 145
refl 25
law 4690
subst 4689 25 5 959 4691
subst 4688 5 25 4692 959
mp 4636 4681 4693
mp 4620 4628 4694
mp 202 4695 959
mp 4341 4616 4696
mp 4530 4562 4697
= 145 1
imp 4699 4540
spec 120 25 959
spec 4700 5 4701
mp 115 4702 959
mp 4526 4698 4703
intro 4704
imp 1197 89
imp 4351 4706
spec 199 17 959
spec 4707 5 4708
mp 1091 4709 959
+ 17 0
+ 122 0
= 4712 1
= 4712 123
refl 4711
law 4715
subst 4714 0 1 1201 4716
subst 4713 25 5 959 4717
= 1 4712
add0 17
law 4720
subst 4719 4711 17 4721 4716
subst 1197 4711 5 4718 4722
mp 37 4710 4723
intro 4724
mp 202 4705 4725
mp 4522 959 4726
intro 4727
gen 4728
mp 117 4516 4729
intro 4730
dne 4731
intro 4732
intro 4733
gen 4734
gen 4735
gen 4736
mp 775 4493 4737
intro 4738
= 728 969
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
+ 0 620
= 4382 4747
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 4620
spec 702 17 959
spec 4755 1 4756
+ 749 603
+ 4712 605
= 4758 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
+ 706 618
+ 4711 620
= 4767 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
= 629 4747
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4775 4782
+ 704 837
+ 706 839
= 4784 4785
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
= 3821 4393
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4792 4799
all 4800
+ 704 3560
+ 706 3562
= 4802 4803
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 3722
all 4811
all 4812
spec 718 17 959
spec 4813 1 4814
spec 4801 0 4815
spec 4783 5 4816
+ 137 122
+ 4818 618
= 4819 630
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
+ 5 0
= 1 4711
add0 5
law 4829
refl 4827
law 4831
subst 4828 4827 5 4830 4832
refl 8
law 4834
spec 4391 8 4404
mp 757 4836 959
subst 4390 8 8 4835 4837
subst 4826 5 4827 4833 4838
mp 4766 4817 4839
mp 4746 4757 4840
intro 4841
mp 758 959 4842
= 4758 729
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
+ 4818 620
= 4382 4851
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4826 4858
spec 4402 8 4403
spec 4859 5 4860
+ 137 0
+ 4862 620
= 4382 4863
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4782 4775
imp 4799 4792
all 4872
imp 3722 4810
all 4874
all 4875
spec 744 17 959
spec 4876 1 4877
spec 4873 0 4878
spec 4871 5 4879
imp 4620 4754
spec 747 17 959
spec 4881 1 4882
mp 318 4883 959
mp 4746 4880 4884
subst 4870 8 8 4835 4885
subst 4826 4827 5 4830 4886
mp 4850 4861 4887
intro 4888
mp 759 4843 4889
intro 4890
gen 4891
gen 4892
gen 4893
mp 765 4739 4894
intro 4895
= 720 969
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
* 122 0
+ 17 4904
= 4905 693
imp 4906 89
all 4907
imp 4908 89
spec 4901 0 959
* 17 0
+ 5 4911
+ 0 70
= 4912 4913
spec 4907 1 959
= 4905 1
= 158 1
+ 0 158
= 1 4918
= 4918 1
+ 0 3838
spec 3 3838 959
= 4918 2
refl 4913
law 4924
subst 4923 70 3838 3889 4925
subst 4920 4921 3838 4922 4926
subst 4919 4913 3838 4927 4925
subst 4917 3838 4913 4928 3889
= 1 158
refl 70
law 4931
subst 4930 70 5 959 4932
subst 4306 70 4913 4929 4933
= 4905 25
mul0 17
law 4936
refl 4912
law 4938
subst 4935 4911 0 4937 4939
subst 4916 4827 5 4830 4940
subst 4916 5 4913 4934 4941
mp 4914 4915 4942
intro 4943
mp 4909 4910 4944
intro 4945
mp 4903 959 4946
intro 4947
gen 4948
mp 270 959 4949
intro 4950
dne 4951
intro 4952
gen 4953
gen 4954
mp 748 4896 4955
intro 4956
+ 122 617
+ 4958 837
+ 4517 839
= 4959 4960
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
+ 137 836
+ 4968 3560
+ 4531 3562
= 4969 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
+ 4958 3664
= 4978 4960
imp 4979 89
all 4980
imp 4981 89
spec 4975 5 959
spec 4980 1 959
= 4978 1
+ 17 619
+ 122 3817
= 4987 1
+ 17 621
+ 122 3821
= 4990 1
+ 3854 706
+ 4517 837
= 1 4993
= 4993 1
+ 706 3854
+ 4517 3856
= 4997 1
+ 17 3899
+ 122 3939
+ 3856 123
= 5000 5001
+ 137 8
+ 5 138
= 5003 5004
all 5005
spec 34 17 959
spec 5006 3854 5007
spec 5002 122 5008
+ 17 3953
+ 137 3856
+ 122 5011
= 5012 123
refl 5010
law 5014
subst 5013 3953 3899 3957 5015
+ 122 138
= 4518 5017
+ 4575 1
= 5019 5003
all 5020
spec 23 17 959
spec 5021 122 5022
spec 5018 3854 5023
subst 4998 5010 4999 5016 5024
subst 4998 4999 4992 5009 5025
= 4993 4518
refl 707
law 5028
subst 5027 620 3854 3867 5029
subst 4995 4996 4992 5026 5030
subst 4994 707 4992 5031 5029
= 4990 123
refl 4989
law 5034
subst 5033 621 3899 3962 5035
subst 4991 4999 4992 5009 5036
subst 4991 4992 707 5032 5037
= 4987 123
refl 4986
law 5040
subst 5039 619 621 959 5041
subst 4988 4989 707 5038 5042
+ 3976 704
= 1 4987
+ 17 3977
+ 122 4018
+ 3979 123
= 5047 5048
spec 5006 3976 5007
spec 5049 137 5050
subst 5039 619 3977 4037 5041
subst 4988 5046 5044 5051 5052
subst 5045 4986 5044 5053 5041
+ 704 3976
+ 4958 3979
= 5056 1
+ 17 4026
+ 617 3979
+ 122 5059
= 5060 123
refl 5058
law 5062
subst 5061 4026 3977 4031 5063
+ 4958 1
+ 122 4027
= 5065 5066
spec 5021 137 5022
spec 5067 3976 5068
subst 5057 5058 5046 5064 5069
subst 5057 5046 5044 5051 5070
= 4978 5065
refl 705
law 5073
subst 5072 618 3976 4033 5074
subst 4985 5055 5044 5071 5075
subst 4985 5044 4986 5054 5076
subst 4985 4986 707 5043 5077
mp 708 4984 5078
intro 5079
mp 4982 4983 5080
intro 5081
mp 4977 959 5082
intro 5083
gen 5084
mp 624 959 5085
intro 5086
dne 5087
mp 4967 959 5088
intro 5089
gen 5090
mp 627 959 5091
intro 5092
dne 5093
intro 5094
gen 5095
gen 5096
gen 5097
gen 5098
mp 745 4957 5099
intro 5100
= 629 4383
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
+ 617 839
= 3821 5109
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
spec 5114 1 959
= 606 720
spec 5103 5 959
+ 137 3666
= 1 5120
refl 720
law 5122
subst 5121 720 606 959 5123
mp 5118 5119 5124
intro 5125
mp 5105 5117 5126
intro 5127
mp 5116 959 5128
intro 5129
gen 5130
mp 723 959 5131
intro 5132
dne 5133
mp 5108 959 5134
intro 5135
gen 5136
mp 726 959 5137
intro 5138
dne 5139
intro 5140
gen 5141
gen 5142
gen 5143
mp 740 5101 5144
intro 5145
= 3817 840
imp 5147 89
all 5148
imp 5149 89
spec 3661 5 959
spec 5148 1 959
= 4986 4989
+ 1 3817
+ 1 3821
= 5154 5155
= 3817 3821
imp 5156 5157
* 1493 122
+ 836 5159
+ 1 5160
= 5161 13
= 5160 5
imp 5162 5163
all 5164
spec 46 619 959
spec 5165 621 5166
spec 5158 17 5167
= 1 4990
subst 5169 4989 4992 5037 5035
subst 4995 4992 4989 5170 5031
subst 4985 707 4989 5171 959
= 1 4978
subst 5173 705 5044 5076 5074
subst 4988 5044 705 5174 5053
subst 4988 705 4989 5172 5175
mp 5153 5168 5176
mp 622 5152 5177
intro 5178
mp 5150 5151 5179
intro 5180
mp 3663 959 5181
intro 5182
gen 5183
mp 710 959 5184
intro 5185
dne 5186
mp 847 959 5187
intro 5188
gen 5189
mp 713 959 5190
intro 5191
dne 5192
intro 5193
gen 5194
gen 5195
gen 5196
gen 5197
mp 719 5146 5198
intro 5199
= 605 122
imp 5201 89
all 5202
imp 5203 89
+ 122 156
= 605 5205
imp 5206 89
all 5207
imp 5208 89
= 605 156
imp 5210 89
all 5211
imp 5212 89
= 620 4575
imp 5214 89
all 5215
imp 5216 89
= 620 137
imp 5218 89
all 5219
imp 5220 89
imp 5217 5221
imp 4624 5222
= 839 18
imp 5224 89
all 5225
imp 5226 89
= 839 17
imp 5228 89
all 5229
imp 5230 89
imp 5227 5231
imp 4666 5232
all 5233
spec 691 122 959
spec 5234 17 5235
spec 5223 158 5236
= 158 158
spec 5211 5 959
refl 158
law 5240
mp 5238 5239 5241
intro 5242
mp 5213 5237 5243
= 310 651
spec 5207 1 959
= 603 1
= 1 5205
refl 651
law 5249
subst 5248 651 693 959 5250
+ 0 603
= 1 5252
= 5252 1
+ 0 3865
spec 3 3865 959
= 5252 2
spec 4136 1 4137
refl 693
law 5259
subst 5257 310 3865 5258 5260
subst 5254 5255 3865 5256 5261
subst 5253 693 3865 5262 5260
subst 5247 3865 693 5263 5258
subst 5247 693 651 5251 5264
mp 5245 5246 5265
intro 5266
mp 5209 5244 5267
mp 5204 959 5268
intro 5269
gen 5270
mp 696 959 5271
intro 5272
dne 5273
mp 314 959 5274
intro 5275
gen 5276
mp 699 959 5277
intro 5278
dne 5279
intro 5280
gen 5281
gen 5282
mp 703 5200 5283
intro 5284
= 310 4418
imp 5286 89
all 5287
imp 5288 89
= 605 17
imp 5290 89
all 5291
imp 5292 89
= 605 18
imp 5294 89
all 5295
imp 5296 89
imp 5297 4620
imp 5293 5298
= 620 17
imp 5300 89
all 5301
imp 5302 89
= 620 18
imp 5304 89
all 5305
imp 5306 89
imp 5307 4624
imp 5303 5308
all 5309
spec 686 17 959
spec 5310 1 5311
spec 5299 5 5312
mp 318 5313 959
spec 15 5 959
spec 4359 1 5315
subst 4620 8 13 5316 959
mp 5289 5314 5317
intro 5318
intro 5319
gen 5320
gen 5321
gen 5322
mp 692 5285 5323
intro 5324
= 605 749
imp 5326 89
all 5327
= 620 122
imp 5329 89
all 5330
imp 5331 89
+ 4818 1
= 5333 137
imp 5334 89
all 5335
imp 5336 89
= 1 122
refl 17
law 5339
subst 5338 17 0 959 5340
spec 97 137 959
subst 4666 0 17 5341 5342
intro 5343
= 123 0
imp 5345 89
all 5346
imp 5347 89
spec 677 17 959
+ 0 137
= 4518 5350
imp 5351 89
all 5352
imp 5353 89
+ 0 5
= 5019 5355
imp 5356 89
all 5357
imp 5358 89
= 138 0
imp 5360 89
all 5361
imp 5362 89
imp 5359 5363
+ 4588 1
= 5365 18
imp 5366 89
all 5367
imp 5368 89
= 4027 17
imp 5370 89
all 5371
imp 5372 89
imp 5369 5373
all 5374
spec 176 17 959
spec 5375 0 5376
spec 5364 122 5377
= 5333 5350
imp 5379 89
all 5380
imp 5381 89
= 4518 4818
imp 5383 89
all 5384
imp 5385 89
+ 617 137
= 4532 5387
imp 5388 89
all 5389
imp 5390 89
+ 5387 1
= 5392 5
imp 5393 89
all 5394
imp 5395 89
imp 5396 4544
imp 5391 5397
+ 0 122
spec 4559 749 4560
spec 5398 5399 5400
= 706 749
= 4517 1
imp 5403 4544
spec 120 706 959
spec 5404 749 5405
= 1 4818
spec 3955 17 3956
refl 749
law 5409
subst 5407 749 706 5408 5410
mp 5402 5406 5411
mp 5386 5401 5412
= 138 5350
imp 5414 89
all 5415
imp 5416 89
= 5392 617
imp 5418 89
all 5419
imp 5420 89
imp 4574 5396
imp 5421 5422
+ 836 617
+ 5424 1
= 5425 17
imp 5426 89
all 5427
imp 5428 89
= 5425 5
imp 5430 89
all 5431
imp 5432 89
imp 118 5433
imp 5429 5434
all 5435
spec 135 749 959
spec 5436 122 5437
spec 5423 5399 5438
mp 5337 5439 959
= 122 5399
= 137 1
imp 5442 4574
spec 120 122 959
spec 5443 5399 5444
= 1 5350
spec 3 122 959
refl 5399
law 5448
subst 5446 5399 122 5447 5449
mp 5441 5445 5450
mp 5417 5440 5451
mp 5382 5413 5452
mp 5354 5378 5453
mp 5348 5349 5454
mp 1196 5344 5455
intro 5456
+ 618 1
= 5458 137
imp 5459 89
all 5460
imp 5461 89
= 5333 618
imp 5463 89
all 5464
imp 5465 89
= 5392 3664
imp 5467 89
all 5468
imp 5469 89
+ 3664 1
= 5471 5
imp 5472 89
all 5473
imp 5474 89
imp 5475 5396
imp 5470 5476
spec 5436 605 5437
spec 5477 122 5478
= 749 605
= 4818 1
imp 5481 5396
spec 120 749 959
spec 5482 605 5483
= 1 618
refl 605
law 5486
subst 5485 605 749 959 5487
mp 5480 5484 5488
mp 5466 5479 5489
+ 3666 1
= 5491 137
imp 5492 89
all 5493
imp 5494 89
= 5458 3666
imp 5496 89
all 5497
imp 5498 89
= 5471 3844
imp 5500 89
all 5501
imp 5502 89
+ 3844 1
= 5504 5
imp 5505 89
all 5506
imp 5507 89
imp 5508 5475
imp 5503 5509
+ 5159 1
= 5511 17
imp 5512 89
all 5513
imp 5514 89
= 5511 5
imp 5516 89
all 5517
imp 5518 89
imp 118 5519
imp 5515 5520
all 5521
spec 135 605 959
spec 5522 603 5523
spec 5510 122 5524
= 4596 836
imp 5526 89
all 5527
imp 5528 89
= 5471 837
imp 5530 89
all 5531
imp 5532 89
imp 118 5533
imp 5529 5534
+ 1493 1
= 5536 1493
imp 5537 89
all 5538
imp 5539 89
+ 3684 1
= 5541 3560
imp 5542 89
all 5543
imp 5544 89
imp 118 5545
imp 5540 5546
all 5547
+ 1832 1
= 5549 122
imp 5550 89
all 5551
imp 5552 89
* 1832 17
+ 5554 1
= 5555 158
imp 5556 89
all 5557
imp 5558 89
imp 118 5559
imp 5553 5560
all 5561
all 5562
spec 167 137 959
spec 5563 137 5564
spec 5548 1 5565
spec 5535 5 5566
spec 102 137 959
mp 4585 5567 5568
imp 4477 4305
spec 216 5 959
spec 5570 1 5571
mp 210 5572 959
mp 214 5569 5573
mp 5499 5525 5574
= 603 122
= 3666 1
imp 5577 5508
spec 120 603 959
spec 5578 122 5579
mp 5576 5580 959
mp 5495 5575 5581
mp 5462 5490 5582
mp 5337 5457 5583
mp 5332 959 5584
intro 5585
= 839 137
imp 5587 89
all 5588
imp 5589 89
spec 5588 1 959
= 4383 4818
+ 1 837
= 5593 3954
= 837 137
imp 5594 5595
+ 1 3684
= 5597 13
= 3684 5
imp 5598 5599
all 5600
spec 46 620 959
spec 5601 122 5602
spec 5596 137 5603
= 838 1
+ 3666 620
+ 3844 837
= 5607 1
* 617 25
* 836 145
= 5610 1
= 5610 839
refl 5609
law 5613
subst 5612 25 5 959 5614
subst 5611 618 4818 959 5615
= 1 5610
* 836 123
+ 3844 839
= 5618 5619
* 1493 8
+ 3560 3562
= 5621 5622
all 5623
spec 74 617 959
spec 5624 17 5625
spec 5620 1 5626
subst 5617 5609 5606 5627 5614
subst 5608 5609 4818 5616 5628
= 838 5593
= 1 3844
refl 3666
law 5632
subst 5631 3666 137 959 5633
refl 4383
law 5635
subst 5630 137 3666 5634 5636
subst 5605 5606 4818 5629 5637
mp 5592 5604 5638
mp 5329 5591 5639
intro 5640
mp 5590 959 5641
intro 5642
gen 5643
mp 117 959 5644
intro 5645
dne 5646
mp 5332 959 5647
intro 5648
mp 210 5586 5649
intro 5650
dne 5651
mp 5332 959 5652
intro 5653
gen 5654
mp 5328 959 5655
intro 5656
dne 5657
mp 5293 959 5658
intro 5659
gen 5660
mp 313 959 5661
intro 5662
dne 5663
intro 5664
intro 5665
gen 5666
gen 5667
gen 5668
mp 687 5325 5669
intro 5670
spec 224 1 959
spec 223 0 5672
mp 676 5673 959
mp 107 5674 1103
intro 5675
gen 5676
mp 678 5671 5677
intro 5678
= 8 533
imp 5680 89
all 5681
imp 5682 89
spec 223 533 5672
spec 227 1 959
spec 226 533 5685
mp 665 5686 959
mp 5683 5684 5687
imp 3498 3496
imp 234 5689
spec 220 229 959
spec 5690 1 5691
imp 3405 234
imp 282 5693
spec 220 51 959
spec 5694 1 5695
mp 201 959 1214
intro 5697
mp 1190 1195 5698
mp 282 5696 5699
refl 51
law 5701
subst 239 51 1 959 5702
mp 239 959 5703
intro 5704
mp 3405 5700 5705
mp 234 5692 5706
refl 229
law 5708
subst 515 229 1 959 5709
mp 515 959 5710
intro 5711
mp 3498 5707 5712
mp 3496 5688 5713
subst 241 1 533 5714 1200
= 536 1504
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
spec 660 534 959
spec 5722 533 5723
subst 545 533 1 5715 5724
mp 545 959 5725
intro 5726
intro 5727
intro 5728
intro 5729
intro 5730
gen 5731
mp 672 5679 5732
intro 5733
+ 5 70
= 4912 5735
imp 5736 89
all 5737
imp 5738 89
spec 657 0 959
* 5 0
+ 1 5741
= 5742 5742
spec 5737 0 959
refl 5742
law 5745
mp 5743 5744 5746
intro 5747
mp 5739 5740 5748
intro 5749
gen 5750
gen 5751
mp 661 5734 5752
intro 5753
= 838 4393
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
+ 137 3562
= 3655 5762
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
+ 617 3560
= 5770 5762
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
+ 617 3592
= 3676 5777
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
+ 1832 3620
+ 836 3622
= 5785 5786
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
* 1832 143
+ 1493 5794
= 5795 5777
imp 5796 89
all 5797
imp 5798 89
spec 5791 145 959
* 1493 145
+ 836 5801
* 1493 25
+ 137 5803
= 5802 5804
spec 5797 25 959
= 5795 1
+ 5160 3560
* 1832 137
+ 1493 5809
+ 5810 5554
= 5811 1
+ 617 3684
+ 5813 3560
* 1832 122
+ 836 5815
+ 5816 5554
= 5817 1
+ 5770 3684
+ 836 5554
+ 5820 5815
= 5821 1
+ 5762 3684
+ 3733 5815
= 5824 1
* 1 1493
+ 4172 137
+ 5826 5827
* 1832 145
+ 617 5829
= 1 5830
= 5830 1
+ 5826 4172
+ 137 5833
* 5 1832
* 122 1832
+ 5835 5836
+ 617 5837
= 5838 1
+ 137 4172
+ 5826 5840
+ 617 5836
+ 5835 5842
+ 5835 1
= 5843 5844
spec 4029 4172 4030
refl 5841
law 5847
subst 5845 5840 5827 5846 5848
+ 617 5844
+ 5835 4027
= 5850 5851
+ 836 8
+ 5 4596
= 5853 5854
all 5855
spec 34 137 959
spec 5856 5826 5857
spec 5852 4172 5858
subst 5839 5841 5828 5849 5859
= 5830 4027
= 5829 1
* 1493 42
* 1832 776
= 5864 1
+ 3562 3684
+ 3590 5815
= 5867 1
+ 5826 3684
+ 5835 5815
= 5870 5844
* 1 1832
= 3592 5872
spec 66 1493 959
spec 5873 17 5874
refl 5869
law 5876
subst 5871 3684 4172 5875 5877
+ 1 5815
= 5867 5879
spec 5873 1 5874
refl 5866
law 5882
subst 5880 3562 5826 5881 5883
subst 5868 5869 5833 5878 5884
* 1832 8
+ 3590 3592
= 5886 5887
* 1924 8
+ 3620 3622
= 5889 5890
all 5891
spec 74 1493 959
spec 5892 1 5893
spec 5888 17 5894
subst 5865 5866 5833 5885 5895
= 5829 3592
refl 5803
law 5898
subst 5897 25 42 4364 5899
subst 5862 5863 5833 5896 5900
refl 5804
law 5902
subst 5861 5803 5833 5901 5903
subst 5832 5834 5828 5860 5904
subst 5831 5804 5828 5905 5903
+ 5826 137
+ 5907 4172
+ 5835 617
+ 5909 5836
= 5910 1
+ 5909 1
= 5912 5851
* 17 1924
+ 5914 5
+ 5915 1
+ 5914 8
= 5916 5917
all 5918
spec 23 5826 959
spec 5919 137 5920
spec 5913 4172 5921
subst 5911 5841 5828 5849 5922
+ 5907 3684
+ 5909 5815
= 5925 5912
refl 5924
law 5927
subst 5926 3684 4172 5875 5928
= 5824 5879
= 3733 1
+ 137 5826
spec 4029 5826 4030
= 3733 4027
refl 5762
law 5935
subst 5934 3562 5826 5881 5936
subst 5931 5932 5907 5933 5937
refl 5823
law 5939
subst 5930 5762 5907 5938 5940
subst 5825 5924 5908 5929 5941
subst 5825 5908 5828 5923 5942
subst 5825 5828 5804 5906 5943
= 5821 5879
refl 5819
law 5946
subst 5945 5770 5762 959 5947
subst 5822 5823 5804 5944 5948
* 5 1493
+ 4172 617
+ 5950 5951
= 1 5821
+ 5950 617
+ 5954 4172
* 17 1832
+ 5956 836
+ 5957 5836
= 5958 1
+ 617 4172
+ 5950 5960
+ 836 5836
+ 5956 5962
+ 5956 1
= 5963 5964
+ 1 836
= 4596 5966
spec 15 617 959
spec 5967 4172 5968
refl 5961
law 5970
subst 5965 5960 5951 5969 5971
+ 5957 1
+ 5956 4596
= 5973 5974
* 122 1924
+ 5976 5
+ 5977 1
+ 5976 8
= 5978 5979
all 5980
spec 23 5950 959
spec 5981 617 5982
spec 5975 4172 5983
subst 5959 5961 5952 5972 5984
+ 5954 3684
+ 5957 5815
= 5987 5973
refl 5986
law 5989
subst 5988 3684 4172 5875 5990
= 5820 1
+ 617 5950
spec 5967 5950 5968
= 5820 4596
spec 5873 5 5874
refl 5770
law 5997
subst 5995 3560 5950 5996 5998
subst 5992 5993 5954 5994 5999
subst 5945 5770 5954 6000 5947
subst 5822 5986 5955 5991 6001
subst 5822 5955 5952 5985 6002
subst 5953 5819 5952 6003 5947
+ 5951 5950
+ 5836 836
+ 6006 5956
= 6007 1
+ 4172 5954
+ 5836 5964
+ 5836 1
+ 5956 6011
= 6010 6012
* 137 1924
+ 6014 8
+ 6014 1
+ 5 6016
= 6015 6017
all 6018
spec 34 4172 959
spec 6019 5950 6020
spec 6013 617 6021
+ 4172 5993
+ 836 5956
+ 5836 6024
= 6025 6011
refl 6023
law 6027
subst 6026 5993 5954 5994 6028
+ 6006 1
+ 5836 4596
= 6030 6031
+ 6014 5
+ 6033 1
= 6034 6015
all 6035
spec 23 4172 959
spec 6036 617 6037
spec 6032 5950 6038
subst 6008 6023 6009 6029 6039
subst 6008 6009 5952 6022 6040
+ 5951 3560
+ 6006 5554
= 6043 6030
refl 6042
law 6045
subst 6044 3560 5950 5996 6046
+ 1 5554
= 5817 6048
= 5816 1
= 5816 4596
refl 5813
law 6052
subst 6051 3684 4172 5875 6053
subst 6050 5960 5951 5969 6054
refl 5814
law 6056
subst 6049 5813 5951 6055 6057
subst 5818 6042 6005 6047 6058
subst 5818 6005 5952 6041 6059
subst 5818 5952 5819 6004 6060
subst 5818 5819 5804 5949 6061
= 5811 6048
refl 5808
law 6064
subst 6063 5160 5813 959 6065
subst 5812 5814 5804 6062 6066
+ 4224 836
+ 5950 6068
= 1 5811
+ 6068 5950
* 137 1832
+ 6072 1493
+ 6073 5956
= 6074 1
+ 5950 836
+ 4224 6076
+ 6072 5964
+ 6072 1
+ 5956 6079
= 6078 6080
* 617 1924
+ 6082 8
+ 6082 1
+ 5 6084
= 6083 6085
all 6086
spec 34 4224 959
spec 6087 5950 6088
spec 6081 836 6089
+ 836 5950
+ 4224 6091
+ 1493 5956
+ 6072 6093
= 6094 6079
+ 1 1493
= 5536 6096
spec 15 836 959
spec 6097 5950 6098
refl 6092
law 6100
subst 6095 6091 6076 6099 6101
+ 6073 1
+ 6072 5536
= 6103 6104
+ 6082 5
+ 6106 1
= 6107 6083
all 6108
spec 23 4224 959
spec 6109 836 6110
spec 6105 5950 6111
subst 6075 6092 6077 6102 6112
subst 6075 6077 6069 6090 6113
+ 6068 3560
+ 6073 5554
= 6116 6103
refl 6115
law 6118
subst 6117 3560 5950 5996 6119
= 5810 1
+ 836 4224
spec 6097 4224 6098
= 5810 5536
spec 5873 122 5874
refl 5160
law 6126
subst 6124 5159 4224 6125 6127
subst 6121 6122 6068 6123 6128
subst 6063 5160 6068 6129 6065
subst 5812 6115 6071 6120 6130
subst 5812 6071 6069 6114 6131
subst 6070 5808 6069 6132 6065
+ 5950 4224
+ 836 6134
+ 5956 6072
+ 1493 6136
= 6137 1
+ 5950 6122
+ 1493 6072
+ 5956 6140
= 6141 5964
refl 6139
law 6143
subst 6142 6122 6068 6123 6144
+ 1493 5964
+ 5956 5536
= 6146 6147
+ 1832 8
+ 5 5549
= 6149 6150
all 6151
spec 34 836 959
spec 6152 5950 6153
spec 6148 4224 6154
subst 6138 6139 6069 6145 6155
= 5795 5536
= 5794 1
* 1493 776
* 1832 704
= 6160 1
+ 3560 5159
+ 5554 5809
= 6163 1
+ 5950 5159
+ 5956 5809
= 6166 5964
refl 6165
law 6168
subst 6167 5159 4224 6125 6169
+ 1 5809
= 6163 6171
refl 6162
law 6173
subst 6172 3560 5950 5996 6174
subst 6164 6165 6134 6170 6175
* 1832 25
+ 5554 3592
= 6177 6178
spec 5892 5 5893
spec 6179 122 6180
subst 6161 6162 6134 6176 6181
= 5794 3592
spec 3955 5 3956
refl 5801
law 6185
subst 6183 145 776 6184 6186
subst 6158 6159 6134 6182 6187
refl 5802
law 6189
subst 6157 5801 6134 6188 6190
subst 5807 6135 6069 6156 6191
subst 5807 6069 5808 6133 6192
subst 5807 5808 5804 6067 6193
mp 5805 5806 6194
intro 6195
mp 5799 5800 6196
intro 6197
mp 5793 959 6198
intro 6199
gen 6200
mp 5773 959 6201
intro 6202
dne 6203
mp 5784 959 6204
intro 6205
gen 6206
mp 5776 959 6207
intro 6208
dne 6209
mp 5769 959 6210
intro 6211
gen 6212
mp 624 959 6213
intro 6214
dne 6215
mp 5761 959 6216
intro 6217
gen 6218
mp 627 959 6219
intro 6220
dne 6221
intro 6222
intro 6223
gen 6224
gen 6225
gen 6226
gen 6227
mp 650 5754 6228
intro 6229
+ 806 5
+ 6231 4904
+ 5 310
= 6232 6233
imp 6234 89
all 6235
imp 6236 89
spec 611 0 959
+ 587 4911
+ 1 69
= 6239 6240
spec 6235 5 959
= 6232 1
+ 1 3990
+ 5 806
= 1 6245
= 6245 8
refl 6240
law 6248
subst 6247 69 3990 4002 6249
subst 6246 6240 6244 6250 6249
+ 6244 0
add0 6244
law 6253
+ 6244 4911
+ 5 822
+ 6256 4904
+ 6256 1
= 6257 6258
refl 6255
law 6260
subst 6259 4911 0 4937 6261
+ 1 4904
= 6232 6263
= 6231 1
+ 3990 1
+ 822 1
+ 1 822
= 6267 6268
spec 15 3990 959
spec 6269 1 6270
= 6231 13
refl 587
law 6273
subst 6272 69 3990 4002 6274
subst 6265 6266 6244 6271 6275
refl 6239
law 6277
subst 6264 587 6244 6276 6278
subst 6243 6255 6252 6262 6279
subst 6243 6252 6244 6254 6280
subst 6243 6244 6240 6251 6281
mp 6241 6242 6282
intro 6283
mp 6237 6238 6284
intro 6285
gen 6286
gen 6287
gen 6288
mp 616 6230 6289
intro 6290
spec 558 1 959
mp 282 6292 959
+ 158 1
= 6294 137
imp 6295 89
imp 1142 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
refl 5
law 6305
subst 495 5 203 959 6306
* 178 1
+ 6308 5
= 6309 137
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
imp 1063 6314
imp 6315 89
imp 6316 89
all 6317
spec 581 1 959
spec 580 17 6319
= 7 414
imp 6321 89
all 6322
imp 6323 89
* 374 5
+ 6325 1
= 6326 617
imp 6327 89
imp 6324 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
s 617
= 7 6337
imp 6338 89
all 6339
imp 6340 89
* 414 5
+ 6342 1
= 6343 836
imp 6344 89
imp 6341 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
spec 6351 1 959
imp 1316 6311
imp 6355 89
spec 6331 5 959
mp 1316 959 959
mp 6310 6358 959
intro 6359
mp 6356 6357 6360
intro 6361
mp 6333 6354 6362
intro 6363
mp 6353 959 6364
intro 6365
gen 6366
mp 6312 959 6367
intro 6368
dne 6369
intro 6370
mp 6313 959 959
intro 6372
intro 6373
mp 6315 959 6374
intro 6375
dne 6376
mp 6313 6371 6377
intro 6378
mp 1063 959 959
intro 6380
intro 6381
mp 6315 959 6382
intro 6383
dne 6384
mp 1063 6379 6385
intro 6386
mp 6316 6387 959
mp 6336 959 6388
intro 6389
gen 6390
mp 6318 6320 6391
intro 6392
dne 6393
subst 1488 203 5 6307 6394
mp 6304 959 6395
intro 6396
gen 6397
mp 206 6293 6398
intro 6399
dne 6400
intro 6401
gen 6402
gen 6403
mp 600 6291 6404
intro 6405
= 570 178
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 568 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 580 6416
all 6417
= 6309 0
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
imp 1063 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
ind 580
+ 58 0
= 6430 0
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
imp 563 6435
imp 6436 89
spec 6426 0 959
spec 563 1 959
mp 563 959 6439
* 203 0
+ 6441 0
= 6442 0
spec 6432 0 959
* 6 0
+ 6445 0
= 6446 1
mul0 203
law 6448
add0 6441
law 6450
subst 6447 6441 0 6449 6451
mp 6443 6444 6452
intro 6453
mp 6434 6440 6454
intro 6455
mp 6437 6438 6456
intro 6457
mp 6428 6429 6458
* 414 1
+ 6460 5
= 6461 374
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
imp 6324 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
mp 574 959 959
intro 6472
intro 6473
mp 576 959 6474
intro 6475
dne 6476
* 6337 1
+ 6478 5
= 6479 414
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 6341 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
= 6 374
imp 6490 89
s 178
+ 6492 1
= 6493 414
imp 6494 89
all 6495
imp 6496 89
+ 6460 178
= 6498 374
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 6497 6503
imp 6504 89
spec 6487 6 959
= 179 414
imp 6507 89
all 6508
imp 6509 89
= 178 1
imp 6511 89
= 380 5
imp 6513 89
all 6514
imp 6515 89
imp 6512 6516
imp 1095 6517
spec 220 6 959
spec 6518 374 6519
mp 6510 6520 959
mp 6491 6521 959
mp 6497 959 6522
+ 569 6
= 6524 178
spec 6500 1 959
+ 6342 178
= 6527 1
s 570
+ 6342 17
s 6530
= 6531 203
refl 6529
law 6533
subst 6532 570 17 959 6534
addS 569 5
law 6536
subst 6528 6529 178 6535 6537
mp 6525 6526 6538
intro 6539
mp 6502 6523 6540
intro 6541
mp 6505 6506 6542
intro 6543
mp 6489 959 6544
intro 6545
= 278 414
imp 6547 89
all 6548
imp 6549 89
+ 6460 0
= 6551 374
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
imp 6550 6556
imp 6557 89
spec 6487 0 959
spec 563 122 959
mp 6550 959 6560
* 374 203
+ 6562 0
= 6563 178
spec 6553 203 959
* 414 6
+ 6566 0
= 6567 1
+ 569 374
+ 6342 414
= 6570 1
+ 64 1
+ 64 178
= 6572 6573
= 1 414
= 1 178
refl 6
law 6577
subst 6576 6 374 959 6578
refl 374
law 6580
subst 6575 374 6 6579 6581
+ 58 6
refl 6583
law 6584
subst 6574 6 374 6582 6585
subst 6571 6524 178 6538 6586
mulS 374 1
law 6588
add0 6562
law 6590
subst 6568 6562 6569 6589 6591
subst 6568 6569 178 6587 6592
mp 6564 6565 6593
intro 6594
mp 6555 6561 6595
intro 6596
mp 6558 6559 6597
intro 6598
mp 6489 959 6599
intro 6600
mp 6491 6546 6601
intro 6602
dne 6603
mp 6489 959 6604
intro 6605
gen 6606
mp 573 6477 6607
intro 6608
dne 6609
intro 6610
mp 568 959 959
intro 6612
intro 6613
mp 576 959 6614
intro 6615
dne 6616
mp 568 6611 6617
mp 6471 959 6618
intro 6619
gen 6620
mp 579 959 6621
intro 6622
dne 6623
intro 6624
gen 6625
mp 6418 6459 6626
gen 6627
mp 582 6406 6628
intro 6629
imp 107 563
spec 185 0 959
spec 6631 1 6632
mp 107 6633 1103
gen 6634
mp 564 6630 6635
intro 6636
spec 208 1 959
spec 4275 1 4276
mp 282 6639 959
mp 1189 6640 1201
intro 6641
mp 202 6638 6642
intro 6643
gen 6644
mp 559 6637 6645
intro 6646
spec 1229 1 959
mp 247 6648 959
= 70 137
imp 6650 89
all 6651
imp 6652 89
spec 1036 122 1038
mp 238 6654 959
= 3990 122
spec 6651 17 959
= 822 1
= 1 806
refl 69
law 6660
subst 6659 69 3990 4002 6661
subst 6658 69 122 959 6662
mp 6656 6657 6663
intro 6664
mp 6653 6655 6665
mp 532 6649 6666
intro 6667
intro 6668
gen 6669
intro 6670
intro 6671
gen 6672
gen 6673
gen 6674
mp 557 6647 6675
intro 6676
imp 297 527
all 6678
all 6679
imp 1063 527
spec 6679 203 959
spec 6681 1 6682
mp 1059 6683 1067
gen 6684
intro 6685
all 6681
imp 6679 6687
all 6688
imp 1077 527
all 6690
ind 6679
mp 6691 6692 1109
spec 308 1 959
mp 234 6694 5706
mp 248 6695 959
imp 247 491
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 586 527
spec 6702 1 959
mp 297 6703 959
spec 3406 1 3407
mp 234 6705 959
mp 3404 6706 1287
intro 6707
mp 240 6704 6708
imp 532 89
imp 247 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
spec 6713 1 959
mp 490 1270 1041
intro 6717
mp 6698 6716 6718
intro 6719
intro 6720
mp 238 6721 1267
intro 6722
mp 247 6723 1275
intro 6724
mp 523 6725 959
mp 6715 959 6726
intro 6727
gen 6728
mp 525 6709 6729
intro 6730
dne 6731
intro 6732
mp 297 959 959
intro 6734
intro 6735
mp 299 959 6736
intro 6737
dne 6738
mp 297 6733 6739
intro 6740
mp 234 959 959
intro 6742
intro 6743
mp 299 959 6744
intro 6745
dne 6746
mp 234 6741 6747
intro 6748
mp 300 959 959
intro 6750
intro 6751
mp 302 959 6752
intro 6753
dne 6754
mp 300 6749 6755
intro 6756
mp 302 959 1264
intro 6758
dne 6759
mp 238 6757 6760
intro 6761
mp 303 6762 959
mp 6701 959 6763
intro 6764
gen 6765
mp 305 6696 6766
intro 6767
dne 6768
mp 526 959 6769
intro 6770
imp 92 89
imp 247 6772
imp 6773 89
spec 524 1 959
spec 92 1 959
mp 92 1270 6776
intro 6777
mp 6774 6775 6778
intro 6779
mp 526 959 6780
intro 6781
mp 248 6771 6782
intro 6783
dne 6784
mp 526 959 6785
intro 6786
* 229 1
= 6788 5
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
imp 521 6793
imp 6794 89
spec 524 229 959
mp 521 959 959
spec 97 229 959
subst 6792 0 1 1201 6798
mp 6792 6797 6799
intro 6800
mp 6795 6796 6801
intro 6802
mp 526 959 6803
intro 6804
mp 202 6787 6805
intro 6806
dne 6807
intro 6808
intro 6809
imp 1142 527
spec 6811 1 959
mp 586 6812 1325
intro 6813
gen 6814
mp 6679 6810 6815
intro 6816
gen 6817
intro 6818
gen 6819
mp 6689 6693 6820
mp 6680 6686 6821
mp 528 6677 6822
intro 6823
= 8 51
imp 6825 89
all 6826
imp 6827 89
imp 514 89
imp 6828 6829
imp 234 6830
all 6831
= 3488 1537
imp 6833 89
all 6834
imp 6835 89
= 3488 348
imp 6837 89
all 6838
imp 6839 89
imp 214 6829
imp 234 6841
all 6842
imp 6843 521
imp 6840 6844
imp 510 6845
spec 505 229 959
spec 6846 51 6847
+ 229 0
= 6849 229
spec 508 0 959
= 6849 1
subst 515 229 1369 1450 5709
= 6849 3473
refl 6849
law 6855
subst 6854 229 1369 1450 6856
subst 6852 1420 1369 1424 6857
subst 6852 1369 229 6853 6858
mp 6850 6851 6859
intro 6860
mp 510 6848 6861
= 3525 1537
spec 6834 51 959
= 1 1537
subst 6865 1537 1371 1802 1799
subst 3528 1371 1537 6866 3533
mp 6863 6864 6867
intro 6868
mp 6836 6862 6869
= 230 51
imp 6871 89
all 6872
imp 6873 89
spec 191 51 959
imp 118 234
imp 408 6876
all 6877
spec 135 229 959
spec 6878 1 6879
spec 6877 51 6880
mp 234 6881 959
mp 6828 6882 959
mp 6874 6875 6883
intro 6884
intro 6885
intro 6886
gen 6887
mp 6832 6870 6888
mp 521 6824 6889
intro 6890
= 354 137
imp 6892 89
all 6893
imp 6894 89
= 415 348
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 6895 6900
imp 6901 89
imp 6902 118
all 6903
imp 6904 491
imp 234 6905
all 6906
imp 6907 89
imp 408 6908
imp 6909 89
imp 501 6910
imp 6910 501
imp 6912 89
imp 6911 6913
spec 485 5 959
mp 6912 959 959
intro 6916
intro 6917
mp 6914 6915 6918
intro 6919
dne 6920
imp 4305 6710
imp 234 6922
spec 6923 1 959
mp 234 6924 959
imp 1095 89
imp 6926 4305
spec 343 5 959
spec 6927 1 6928
imp 6902 89
all 6930
spec 396 17 959
= 415 137
imp 6933 89
all 6934
imp 6935 89
spec 191 122 959
* 374 374
+ 6938 1
= 6939 137
imp 6940 89
all 6941
imp 6942 89
= 415 6938
imp 6944 89
all 6945
imp 6946 89
+ 6337 1
* 414 414
= 6948 6949
imp 6950 89
all 6951
imp 6952 89
+ 6949 1
= 6954 5
imp 6955 89
all 6956
imp 6957 89
= 6948 5
imp 6959 89
all 6960
imp 6961 89
imp 6958 6962
imp 6953 6963
s 836
+ 6965 1
= 6966 17
imp 6967 89
all 6968
imp 6969 89
= 6966 5
imp 6971 89
all 6972
imp 6973 89
imp 118 6974
imp 6970 6975
all 6976
* 178 178
spec 135 374 959
spec 6977 6978 6979
spec 6964 122 6980
mp 6947 6981 959
= 6939 345
imp 6983 89
all 6984
imp 6985 89
= 6954 450
imp 6987 89
all 6988
imp 6989 89
= 451 5
imp 6991 89
all 6992
imp 6993 89
imp 6994 6958
imp 6990 6995
* 6337 6337
+ 6997 1
= 6998 17
imp 6999 89
all 7000
imp 7001 89
= 6998 5
imp 7003 89
all 7004
imp 7005 89
imp 118 7006
imp 7002 7007
all 7008
* 1 1
spec 135 6978 959
spec 7009 7010 7011
spec 6996 122 7012
= 6954 69
imp 7014 89
all 7015
imp 7016 89
imp 4351 7017
imp 4347 7018
= 6948 122
imp 7020 89
all 7021
imp 7022 89
* 6337 17
+ 7024 1
= 7025 158
imp 7026 89
all 7027
imp 7028 89
imp 118 7029
imp 7023 7030
all 7031
= 6966 122
imp 7033 89
all 7034
imp 7035 89
* 6965 17
+ 7037 1
= 7038 158
imp 7039 89
all 7040
imp 7041 89
imp 118 7042
imp 7036 7043
all 7044
all 7045
spec 167 178 959
spec 7046 1 7047
spec 7032 178 7048
spec 7019 1 7049
imp 131 4351
imp 419 7051
= 6948 17
imp 7053 89
all 7054
imp 7055 89
imp 118 6962
imp 7056 7057
all 7058
spec 135 178 959
spec 7059 5 7060
spec 7052 1 7061
mp 1091 7062 959
= 354 617
imp 7064 89
all 7065
imp 7066 89
= 6948 348
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
imp 7067 7072
imp 7073 89
imp 7074 131
spec 7075 1 959
mp 6902 7076 959
mp 118 7063 7077
mp 1095 7050 7078
mp 1095 7079 7078
mp 6986 7013 7080
mp 6895 959 959
intro 7082
intro 7083
mp 6901 959 7084
intro 7085
dne 7086
mp 6895 7081 7087
mp 6943 6982 7088
mp 6936 6937 7089
mp 89 959 7090
intro 7091
gen 7092
mp 6931 6932 7093
intro 7094
dne 7095
intro 7096
mp 341 6929 7097
mp 214 6925 7098
mp 490 7099 959
intro 7100
intro 7101
intro 7102
gen 7103
mp 6907 1182 7104
intro 7105
mp 6910 6921 7106
intro 7107
intro 7108
intro 7109
gen 7110
gen 7111
mp 506 6891 7112
intro 7113
mp 246 959 6744
intro 7115
dne 7116
mp 234 959 7117
imp 467 89
all 7119
spec 396 5 959
imp 240 5338
imp 532 7122
all 7123
imp 7124 89
imp 1156 7125
imp 7126 89
imp 1095 248
imp 1156 7128
imp 318 7129
spec 412 5 959
spec 7130 17 7131
mp 1034 7132 959
mp 408 7133 959
= 460 178
imp 7135 89
all 7136
imp 7137 89
imp 196 1095
imp 7138 7139
spec 4354 203 4355
spec 7140 17 7141
imp 131 1320
spec 185 5 959
spec 7143 1 7144
imp 6902 131
spec 7146 1 959
mp 467 7147 959
mp 118 7145 7148
mp 183 7142 7149
imp 6902 1142
spec 448 17 959
mp 1156 959 959
intro 7153
intro 7154
mp 7126 959 7155
intro 7156
dne 7157
mp 1156 7152 7158
spec 7151 1 7159
mp 467 7160 959
mp 586 7150 7161
mp 789 7134 7162
mp 7127 7163 959
mp 89 959 7164
intro 7165
gen 7166
mp 7120 7121 7167
intro 7168
dne 7169
intro 7170
intro 7171
intro 7172
gen 7173
mp 477 7118 7174
intro 7175
intro 7176
mp 481 959 7177
mp 234 6694 959
mp 248 7179 959
imp 7074 118
all 7181
imp 7182 6710
imp 234 7183
spec 7184 1 959
spec 276 1 959
spec 275 17 7186
= 64 17
spec 488 5 959
= 3990 1
= 70 3838
spec 66 5 959
spec 7191 1 7192
subst 1205 59 64 7193 1207
subst 7190 59 17 959 7194
mp 7188 7189 7195
intro 7196
mp 490 7187 7197
= 0 17
= 278 122
imp 7200 89
all 7201
imp 7202 89
spec 4275 17 4276
= 278 229
imp 7205 89
all 7206
imp 7207 89
imp 234 282
imp 7208 7209
imp 118 282
imp 423 7211
all 7212
spec 135 51 959
spec 7213 229 7214
spec 7210 17 7215
spec 112 51 959
mp 7208 7216 7217
mp 1156 7218 959
mp 7203 7204 7219
mp 7199 7220 5341
intro 7221
mp 1512 7198 7222
mp 201 7223 1214
intro 7224
mp 1190 1195 7225
mp 282 5696 7226
= 5 17
imp 4306 89
imp 1095 7229
spec 199 5 959
spec 7230 17 7231
mp 789 7232 959
= 70 17
spec 53 5 959
subst 7234 51 1 1287 7235
subst 1205 59 5 7236 1207
subst 4306 59 17 959 7237
mp 7228 7233 7238
intro 7239
mp 239 7240 5703
intro 7241
mp 3405 7227 7242
mp 234 7185 7243
= 451 137
imp 7245 89
all 7246
imp 7247 89
* 122 122
+ 7249 1
= 7250 617
imp 7251 89
all 7252
imp 7253 89
imp 7254 7075
= 451 836
imp 7256 89
all 7257
imp 7258 89
= 354 836
imp 7260 89
all 7261
imp 7262 89
= 6966 348
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
imp 7263 7268
imp 7269 89
imp 7270 118
imp 7259 7271
all 7272
spec 471 122 959
spec 7273 5 7274
spec 7255 1 7275
+ 806 1
= 7277 137
imp 7278 89
all 7279
imp 7280 89
= 451 806
imp 7282 89
all 7283
imp 7284 89
= 7250 601
imp 7286 89
all 7287
imp 7288 89
+ 601 1
= 7290 5
imp 7291 89
all 7292
imp 7293 89
= 7250 5
imp 7295 89
all 7296
imp 7297 89
imp 7294 7298
imp 7289 7299
* 137 137
+ 7301 1
= 7302 17
imp 7303 89
all 7304
imp 7305 89
= 7302 5
imp 7307 89
all 7308
imp 7309 89
imp 118 7310
imp 7306 7311
all 7312
spec 135 345 959
spec 7313 69 7314
spec 7300 122 7315
= 25 17
imp 7317 89
all 7318
imp 7319 89
= 123 137
imp 7321 89
all 7322
imp 7323 89
= 7250 603
imp 7325 89
all 7326
imp 7327 89
imp 131 7328
imp 7324 7329
= 138 617
imp 7331 89
all 7332
imp 7333 89
= 157 618
imp 7335 89
all 7336
imp 7337 89
imp 118 7338
imp 7334 7339
all 7340
= 4027 122
imp 7342 89
all 7343
imp 7344 89
= 5491 158
imp 7346 89
all 7347
imp 7348 89
imp 118 7349
imp 7345 7350
all 7351
all 7352
spec 167 5 959
spec 7353 17 7354
spec 7341 5 7355
spec 7330 5 7356
imp 127 89
imp 4341 89
= 8 137
imp 7360 89
all 7361
imp 7362 89
imp 7359 7363
spec 216 17 959
spec 7364 5 7365
mp 7358 7366 959
mp 1307 7357 7367
spec 102 5 959
mp 7320 7368 7369
mp 7285 7316 7370
= 69 122
= 806 1
imp 7373 7294
spec 120 69 959
spec 7374 122 7375
mp 7372 7376 959
mp 7281 7371 7377
mp 7248 7276 7378
mp 6902 7379 959
intro 7380
gen 7381
mp 6904 7244 7382
mp 490 7383 7197
mp 89 959 7384
intro 7385
all 7146
spec 7184 5 959
mp 408 7388 959
= 7250 137
imp 7390 89
all 7391
imp 7392 89
= 7302 617
imp 7394 89
all 7395
imp 7396 89
imp 7074 4341
imp 7397 7398
spec 7273 17 7274
spec 7399 1 7400
= 7250 806
imp 7402 89
all 7403
imp 7404 89
= 7302 601
imp 7406 89
all 7407
imp 7408 89
imp 7294 7310
imp 7409 7410
* 617 617
+ 7412 1
= 7413 17
imp 7414 89
all 7415
imp 7416 89
= 7413 5
imp 7418 89
all 7419
imp 7420 89
imp 118 7421
imp 7417 7422
all 7423
spec 135 450 959
spec 7424 69 7425
spec 7411 122 7426
= 7302 603
imp 7428 89
all 7429
imp 7430 89
imp 4341 7431
imp 4570 7432
= 5491 618
imp 7434 89
all 7435
imp 7436 89
imp 118 7437
imp 4585 7438
all 7439
= 5471 158
imp 7441 89
all 7442
imp 7443 89
imp 118 7444
imp 4600 7445
all 7446
all 7447
spec 167 17 959
spec 7448 17 7449
spec 7440 17 7450
spec 7433 5 7451
mp 4566 7452 4615
mp 127 7453 959
mp 7405 7427 7454
mp 7281 7455 7377
mp 7393 7401 7456
mp 6902 7457 959
intro 7458
gen 7459
mp 7387 7389 7460
mp 1034 7461 959
mp 89 959 7462
intro 7463
mp 210 7386 7464
intro 7465
dne 7466
mp 89 959 7467
intro 7468
gen 7469
mp 237 959 7470
intro 7471
dne 7472
intro 7473
mp 297 7474 6739
intro 7475
mp 234 7476 6747
intro 7477
mp 300 7478 6755
intro 7479
mp 238 7480 6760
intro 7481
mp 303 7482 959
mp 89 959 7483
intro 7484
gen 7485
mp 305 7180 7486
intro 7487
dne 7488
intro 7489
dne 7490
intro 7491
mp 477 959 959
intro 7493
intro 7494
mp 479 959 7495
intro 7496
dne 7497
mp 477 7492 7498
intro 7499
mp 479 959 6744
intro 7501
dne 7502
mp 234 7500 7503
intro 7504
mp 480 7505 959
intro 7506
mp 482 7178 7507
intro 7508
gen 7509
mp 486 7114 7510
intro 7511
spec 343 1 959
spec 342 5 7513
= 460 122
imp 7515 89
all 7516
imp 7517 89
spec 191 17 959
+ 348 1
= 7520 122
imp 7521 89
all 7522
imp 7523 89
= 415 6978
imp 7525 89
all 7526
imp 7527 89
+ 6978 1
= 7529 5
imp 7530 89
all 7531
imp 7532 89
imp 7533 4351
imp 7528 7534
* 203 203
spec 7059 7536 7060
spec 7535 17 7537
mp 464 959 959
intro 7539
intro 7540
mp 466 959 7541
intro 7542
dne 7543
mp 464 7538 7544
= 7520 450
imp 7546 89
all 7547
imp 7548 89
= 7529 7249
imp 7550 89
all 7551
imp 7552 89
imp 7298 7533
imp 7553 7554
= 6939 17
imp 7556 89
all 7557
imp 7558 89
= 6939 5
imp 7560 89
all 7561
imp 7562 89
imp 118 7563
imp 7559 7564
all 7565
spec 135 7536 959
spec 7566 345 7567
spec 7555 17 7568
= 7529 158
imp 7570 89
all 7571
imp 7572 89
imp 196 7573
imp 789 7574
* 374 17
+ 7576 1
= 7577 603
imp 7578 89
all 7579
imp 7580 89
imp 118 7581
imp 4337 7582
all 7583
* 414 17
+ 7585 1
= 7586 158
imp 7587 89
all 7588
imp 7589 89
imp 118 7590
imp 419 7591
all 7592
all 7593
spec 167 203 959
spec 7594 5 7595
spec 7584 203 7596
spec 7575 5 7597
mp 297 7598 959
mp 297 7599 959
mp 7549 7569 7600
mp 455 7601 959
mp 7524 7545 7602
mp 7518 7519 7603
intro 7604
mp 298 7514 7605
intro 7606
intro 7607
gen 7608
gen 7609
gen 7610
mp 472 7512 7611
intro 7612
imp 467 586
imp 1156 7614
spec 445 5 959
spec 7615 1 7616
mp 408 7617 959
mp 373 7618 959
intro 7619
gen 7620
intro 7621
gen 7622
mp 449 7613 7623
intro 7624
= 451 17
imp 7626 89
all 7627
imp 7628 89
= 179 450
imp 7630 89
all 7631
imp 7632 89
= 460 7249
imp 7634 89
all 7635
imp 7636 89
imp 7298 1095
imp 7637 7638
spec 4354 345 4355
spec 7639 5 7640
spec 441 5 959
mp 408 7642 959
mp 7633 7641 7643
= 451 345
imp 7645 89
all 7646
imp 7647 89
= 7250 450
imp 7649 89
all 7650
imp 7651 89
imp 6994 7298
imp 7652 7653
spec 7313 7010 7314
spec 7654 5 7655
= 7250 69
imp 7657 89
all 7658
imp 7659 89
imp 131 7660
imp 127 7661
spec 7353 1 7354
spec 165 5 7663
spec 7662 1 7664
mp 118 7665 959
mp 118 7666 959
mp 7648 7656 7667
mp 366 959 959
intro 7669
intro 7670
mp 372 959 7671
intro 7672
dne 7673
mp 366 7668 7674
mp 7629 7644 7675
mp 4441 4442 7676
intro 7677
mp 210 4480 7678
intro 7679
intro 7680
gen 7681
gen 7682
mp 446 7625 7683
intro 7684
s 1771
+ 7686 1
= 7687 345
imp 7688 89
all 7689
imp 7690 89
= 7 7686
imp 7692 89
all 7693
imp 7694 89
= 179 1147
imp 7696 89
all 7697
imp 7698 89
imp 1152 196
imp 7699 7700
s 55
spec 1098 7702 1099
spec 7701 7010 7703
= 203 7702
= 6 1
imp 7706 196
spec 120 203 959
spec 7707 7702 7708
= 1 7686
= 7686 1
spec 15 1 959
spec 14 51 7712
+ 5 51
= 1 7714
= 7714 1
s 3473
s 4827
= 7718 203
add0 1
law 7720
refl 7717
law 7722
subst 7719 3473 1 7721 7723
addS 1 0
law 7725
subst 7716 7717 203 7724 7726
refl 3415
law 7728
subst 7715 3415 203 7727 7729
= 7686 203
refl 7702
law 7732
subst 7731 55 1 1145 7733
subst 7711 203 3415 7730 7734
subst 7711 3415 278 7713 7735
subst 7710 7702 278 7736 7733
subst 7706 3415 278 7713 7730
subst 7706 278 7702 7737 7738
mp 7705 7709 7739
mp 7695 7704 7740
= 1148 450
imp 7742 89
all 7743
imp 7744 89
imp 6994 1152
imp 7745 7746
* 51 122
s 7748
+ 7749 1
= 7750 17
imp 7751 89
all 7752
imp 7753 89
= 7750 5
imp 7755 89
all 7756
imp 7757 89
imp 118 7758
imp 7754 7759
all 7760
spec 135 7702 959
spec 7761 7010 7762
spec 7747 7010 7763
= 1148 69
imp 7765 89
all 7766
imp 7767 89
imp 118 7768
imp 423 7769
imp 408 7770
spec 1177 1 1178
spec 1176 1 7772
spec 7771 1 7773
mp 234 7774 959
spec 7210 1 7215
mp 7208 7776 7217
mp 234 7777 959
mp 282 7775 7778
mp 102 7779 1219
mp 7691 7764 7780
= 7010 7010
= 345 1
imp 7783 6994
spec 120 7010 959
spec 7784 7010 7785
refl 7010
law 7787
mp 7782 7786 7788
mp 358 7781 7789
mp 7691 7741 7790
intro 7791
gen 7792
mp 442 7685 7793
intro 7794
= 425 7585
imp 7796 89
all 7797
imp 7798 89
s 857
+ 7800 1
* 6337 122
= 7801 7802
imp 7803 89
all 7804
imp 7805 89
+ 7802 1
= 7807 5
imp 7808 89
all 7809
imp 7810 89
= 7801 5
imp 7812 89
all 7813
imp 7814 89
imp 7811 7815
imp 7806 7816
s 3559
+ 7818 1
= 7819 17
imp 7820 89
all 7821
imp 7822 89
= 7819 5
imp 7824 89
all 7825
imp 7826 89
imp 118 7827
imp 7823 7828
all 7829
s 158
spec 135 7831 959
spec 7830 6325 7832
spec 7817 70 7833
+ 156 51
+ 7835 1
= 7836 7585
imp 7837 89
all 7838
imp 7839 89
= 425 7835
imp 7841 89
all 7842
imp 7843 89
+ 857 51
= 7801 7845
imp 7846 89
all 7847
imp 7848 89
+ 7845 1
= 7850 5
imp 7851 89
all 7852
imp 7853 89
imp 7854 7815
imp 7849 7855
+ 158 51
spec 7830 7857 7832
spec 7856 6325 7858
= 7831 7857
= 424 1
imp 7861 7815
spec 120 7831 959
spec 7862 7857 7863
+ 51 3840
= 1 7835
= 7835 1
+ 3840 51
+ 820 1
+ 1 820
= 7869 7870
spec 15 3840 959
spec 7871 51 7872
= 7835 3415
spec 4136 5 4137
refl 7857
law 7876
subst 7874 158 3840 7875 7877
subst 7867 7868 7865 7873 7878
subst 7866 7857 7865 7879 7877
s 3840
+ 820 51
= 1 7882
= 7882 1
+ 3840 0
s 7885
+ 820 0
s 7887
= 7888 203
add0 3840
law 7890
refl 7886
law 7892
subst 7889 7885 3840 7891 7893
addS 3840 0
law 7895
subst 7884 7886 7881 7894 7896
refl 7868
law 7898
subst 7883 7868 7881 7897 7899
= 424 203
refl 7831
law 7902
subst 7901 158 3840 7875 7903
subst 7861 7881 7868 7900 7904
subst 7861 7868 7865 7873 7905
subst 7861 7865 7857 7880 7906
mp 7860 7864 7907
mp 7844 7859 7908
+ 156 17
+ 7910 1
= 7911 7585
imp 7912 89
all 7913
imp 7914 89
= 7836 7910
imp 7916 89
all 7917
imp 7918 89
+ 857 122
= 7850 7920
imp 7921 89
all 7922
imp 7923 89
+ 7920 1
= 7925 5
imp 7926 89
all 7927
imp 7928 89
imp 7929 7854
imp 7924 7930
+ 3559 51
+ 7932 1
= 7933 17
imp 7934 89
all 7935
imp 7936 89
= 7933 5
imp 7938 89
all 7939
imp 7940 89
imp 118 7941
imp 7937 7942
all 7943
+ 158 5
spec 135 7857 959
spec 7944 7945 7946
spec 7931 6325 7947
= 157 156
imp 7949 89
all 7950
imp 7951 89
+ 857 1
= 7953 857
imp 7954 89
all 7955
imp 7956 89
+ 857 5
= 7850 7958
imp 7959 89
all 7960
imp 7961 89
imp 282 7962
imp 7957 7963
+ 3559 1
= 7965 3559
imp 7966 89
all 7967
imp 7968 89
+ 3559 17
+ 7970 1
+ 3559 5
= 7971 7972
imp 7973 89
all 7974
imp 7975 89
imp 118 7976
imp 7969 7977
all 7978
+ 3589 1
= 7980 122
imp 7981 89
all 7982
imp 7983 89
+ 3589 17
+ 7985 1
= 7986 145
imp 7987 89
all 7988
imp 7989 89
imp 118 7990
imp 7984 7991
all 7992
all 7993
spec 154 158 959
spec 7994 158 7995
spec 7979 51 7996
spec 7964 5 7997
spec 102 158 959
mp 7952 7998 7999
mp 423 8000 959
mp 7919 7948 8001
= 7945 6325
= 7910 1
imp 8004 7929
spec 120 7945 959
spec 8005 6325 8006
+ 5 3840
= 1 7585
= 7585 1
+ 51 122
* 8011 5
+ 51 137
* 8013 17
= 8014 1
+ 1771 158
+ 1146 156
= 8017 1
+ 5 158
+ 17 156
= 8020 25
refl 8019
law 8022
subst 8021 158 3840 7875 8023
+ 1 156
= 8017 8025
spec 56 5 959
refl 8016
law 8028
subst 8026 1771 5 8027 8029
subst 8018 8019 8008 8024 8030
* 8013 1
+ 55 605
= 8032 8033
spec 1690 122 1691
spec 8034 5 8035
subst 8015 8016 8008 8031 8036
= 7585 3838
= 414 1
+ 122 51
spec 3955 51 3956
+ 137 51
= 1 8042
= 8042 1
s 4712
s 4862
= 8046 203
add0 122
law 8048
refl 8045
law 8050
subst 8047 4712 122 8049 8051
addS 122 0
law 8053
subst 8044 8045 374 8052 8054
refl 8040
law 8056
subst 8043 8040 374 8055 8057
subst 8039 8040 8011 8041 8058
refl 6325
law 8060
subst 8038 374 8011 8059 8061
subst 8010 8012 8008 8037 8062
subst 8009 6325 8008 8063 8061
+ 3840 5
spec 7871 5 7872
= 7910 42
refl 7945
law 8068
subst 8067 158 3840 7875 8069
subst 8004 8065 8008 8066 8070
subst 8004 8008 6325 8064 8071
mp 8003 8007 8072
mp 7915 8002 8073
mp 7840 7909 8074
mp 7799 7834 8075
= 6948 137
imp 8077 89
all 8078
imp 8079 89
= 7807 603
imp 8081 89
all 8082
imp 8083 89
imp 131 8084
imp 8080 8085
= 6966 617
imp 8087 89
all 8088
imp 8089 89
= 7038 618
imp 8091 89
all 8092
imp 8093 89
imp 118 8094
imp 8090 8095
all 8096
s 1493
+ 8098 1
= 8099 122
imp 8100 89
all 8101
imp 8102 89
* 8098 17
+ 8104 1
= 8105 158
imp 8106 89
all 8107
imp 8108 89
imp 118 8109
imp 8103 8110
all 8111
all 8112
spec 167 374 959
spec 8113 17 8114
spec 8097 5 8115
spec 8086 1 8116
mp 419 8117 959
mp 118 8118 959
mp 7590 8076 8119
intro 8120
intro 8121
intro 8122
gen 8123
gen 8124
gen 8125
gen 8126
mp 436 7795 8127
intro 8128
imp 7229 248
imp 1514 8130
imp 318 8131
spec 403 5 959
spec 8132 1 8133
mp 271 8134 959
= 51 5
spec 3406 5 3407
mp 408 8137 959
subst 495 5 51 959 6306
mp 8136 8138 8139
intro 8140
mp 399 8135 8141
spec 7230 1 7231
mp 196 8143 959
mp 197 8142 8144
intro 8145
intro 8146
intro 8147
gen 8148
gen 8149
mp 413 8129 8150
intro 8151
mp 244 959 959
intro 8153
intro 8154
mp 246 959 8155
intro 8156
dne 8157
spec 243 5 8158
mp 271 8159 959
mp 399 8160 959
mp 114 959 8161
intro 8162
intro 8163
intro 8164
intro 8165
gen 8166
gen 8167
mp 404 8152 8168
intro 8169
= 354 178
imp 8171 89
all 8172
imp 8173 89
= 6493 348
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
imp 8174 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
imp 396 8184
all 8185
= 354 0
imp 8187 89
all 8188
imp 8189 89
= 278 348
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 8190 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
ind 396
spec 8198 0 959
mp 337 8202 959
intro 8203
mp 8200 8201 8204
= 354 414
imp 8206 89
all 8207
imp 8208 89
s 414
+ 8210 1
= 8211 348
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
imp 8209 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 467 8221
spec 392 5 959
spec 8222 1 8223
mp 373 8224 959
mp 390 959 8225
intro 8226
gen 8227
mp 395 959 8228
intro 8229
dne 8230
intro 8231
gen 8232
mp 8186 8205 8233
mp 397 8170 8234
intro 8235
= 7520 178
imp 8237 89
all 8238
imp 8239 89
s 6
* 8241 8241
= 6493 8242
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 8240 8247
imp 8248 89
spec 388 203 959
* 6492 6492
= 7 8251
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
imp 7533 8256
imp 8257 89
= 8 6978
imp 8259 89
all 8260
imp 8261 89
= 348 1
imp 8262 8263
imp 7533 8264
spec 224 7536 959
spec 8265 6 8266
imp 6516 89
= 8 374
imp 8269 89
all 8270
imp 8271 89
imp 8268 8272
spec 343 6 959
spec 8273 7536 8274
mp 8179 8275 959
mp 8240 8267 8276
mp 370 959 959
intro 8278
intro 8279
mp 372 959 8280
intro 8281
dne 8282
mp 370 8277 8283
spec 361 203 959
subst 8258 7536 6 8284 8285
mp 8249 8250 8286
intro 8287
mp 390 959 8288
intro 8289
spec 388 1 959
imp 131 6994
imp 455 8292
= 7250 17
imp 8294 89
all 8295
imp 8296 89
imp 118 7298
imp 8297 8298
all 8299
spec 135 7010 959
spec 8300 5 8301
spec 8293 6 8302
mp 366 8303 7674
mp 4497 8304 4514
mp 8174 959 8305
mp 8178 8306 959
intro 8307
mp 8181 8291 8308
intro 8309
mp 390 959 8310
intro 8311
mp 8179 8290 8312
intro 8313
dne 8314
intro 8315
gen 8316
gen 8317
mp 393 8236 8318
intro 8319
spec 102 7010 959
mp 358 959 8321
spec 352 1 959
mp 352 8322 8323
intro 8324
gen 8325
mp 362 8320 8326
intro 8327
s 7010
+ 1 1
+ 8329 8330
= 8331 7536
spec 350 8330 959
+ 5 5
+ 346 8334
= 8335 1
+ 1 7010
+ 1 8337
+ 51 8338
= 1 348
* 278 278
* 1382 1382
= 8342 1
+ 278 8337
spec 1386 1 1387
spec 1385 8337 8345
* 1 278
+ 1767 8347
* 51 1382
* 5 1382
+ 8349 8350
= 8351 1
+ 278 8347
+ 1382 8350
= 8354 1383
= 8350 1
+ 52 7010
* 5 51
+ 8358 345
+ 1 345
= 8359 8360
spec 53 1 959
refl 8357
law 8363
subst 8361 52 1 8362 8364
* 5 278
+ 8358 59
= 8366 8367
spec 74 1 959
spec 73 51 8369
spec 8368 1 8370
subst 8356 8357 8337 8365 8371
refl 8353
law 8373
subst 8355 8347 8337 8372 8374
+ 1 8350
= 8351 8376
= 8349 1
+ 330 1771
= 8379 1
+ 51 55
+ 51 1771
= 8382 278
refl 8381
law 8384
subst 8383 55 1 1145 8385
+ 1 1771
= 8379 8387
refl 1768
law 8389
subst 8388 330 51 1674 8390
subst 8380 8381 278 8386 8391
spec 1769 1 1776
subst 8378 1768 278 8392 8393
refl 8348
law 8395
subst 8377 1767 278 8394 8396
subst 8352 8353 8344 8375 8397
spec 1690 1 1691
spec 1689 278 8399
subst 8343 8348 8344 8398 8400
subst 8343 8344 8339 8346 8401
* 278 203
* 1382 6
= 8404 1687
refl 8403
law 8406
subst 8405 203 278 7738 8407
* 1 6
= 348 8409
refl 7536
law 8411
subst 8410 203 278 7738 8412
subst 8263 8403 8341 8408 8413
subst 8263 8341 8339 8402 8414
subst 8340 7536 8339 8415 8412
+ 51 7010
+ 8417 8330
+ 51 345
+ 8419 8334
= 8420 1
+ 7010 8330
+ 51 8422
+ 345 8334
+ 51 8424
= 8425 278
= 8424 1
+ 7010 1
+ 1 8428
+ 345 5
+ 5 8430
= 8431 8
= 354 8360
spec 15 7010 959
spec 8433 1 8434
refl 8429
law 8436
subst 8432 8428 8337 8435 8437
+ 345 8
+ 5 354
= 8439 8440
+ 450 8
+ 5 451
= 8442 8443
all 8444
spec 34 7010 959
spec 8445 1 8446
spec 8441 1 8447
subst 8427 8429 8338 8438 8448
refl 8423
law 8450
subst 8426 8422 8338 8449 8451
+ 8419 1
+ 51 354
= 8453 8454
spec 1386 7010 1387
spec 8455 8330 8456
subst 8421 8423 8339 8452 8457
+ 1 8334
= 8335 8459
= 346 1
+ 7010 51
spec 8433 51 8434
+ 345 51
= 1 8464
= 8464 1
+ 7010 0
s 8467
+ 345 0
s 8469
= 8470 203
add0 7010
law 8472
refl 8468
law 8474
subst 8471 8467 7010 8473 8475
addS 7010 0
law 8477
subst 8466 8468 8329 8476 8478
refl 8462
law 8480
subst 8465 8462 8329 8479 8481
subst 8461 8462 8417 8463 8482
refl 8331
law 8484
subst 8460 8329 8417 8483 8485
subst 8336 8418 8339 8458 8486
subst 8336 8339 7536 8416 8487
mp 8332 8333 8488
intro 8489
gen 8490
mp 353 8328 8491
intro 8492
imp 214 89
spec 339 1 959
spec 338 5 8495
mp 8494 8496 959
mp 196 959 8497
intro 8498
dne 8499
intro 8500
gen 8501
gen 8502
mp 344 8493 8503
intro 8504
spec 220 1 959
spec 219 5 8506
mp 214 8507 5573
imp 4306 131
spec 120 5 959
spec 8509 1 8510
subst 241 1 5 959 1200
mp 114 8511 8512
mp 118 959 8513
intro 8514
mp 249 8508 8515
intro 8516
gen 8517
gen 8518
mp 340 8505 8519
intro 8520
+ 324 0
= 8522 0
spec 327 0 959
= 8522 1
= 8522 3473
refl 8522
law 8527
subst 8526 324 0 3124 8528
subst 8525 2241 0 2243 8529
mp 8523 8524 8530
intro 8531
mp 329 959 8532
= 1437 330
spec 332 0 959
= 1437 1
= 1 330
refl 330
law 8538
subst 8537 330 51 1674 8539
subst 8536 51 330 8540 1441
mp 8534 8535 8541
intro 8542
mp 334 8533 8543
intro 8544
mp 337 8521 8545
intro 8546
= 3927 17
spec 5330 59 959
= 3809 1
* 3666 5
= 8551 1
= 8551 64
refl 3926
law 8554
subst 8553 603 122 959 8555
subst 8552 310 17 959 8556
= 1 8551
* 3666 1
= 8559 3811
all 3874
spec 86 137 959
spec 8561 5 8562
spec 8560 1 8563
subst 8558 3926 3927 8564 8555
subst 8550 3926 17 8557 8565
mp 8548 8549 8566
intro 8567
mp 5332 959 8568
intro 8569
gen 8570
mp 313 959 8571
intro 8572
dne 8573
mp 5293 959 8574
intro 8575
gen 8576
mp 313 959 8577
intro 8578
dne 8579
intro 8580
intro 8581
gen 8582
gen 8583
gen 8584
mp 323 8547 8585
intro 8586
spec 260 1 959
mp 234 8588 959
mp 248 8589 959
imp 586 89
imp 234 8591
imp 8592 89
imp 8593 89
imp 490 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
spec 8597 1 959
spec 275 5 7186
mp 238 8601 959
= 0 5
spec 4275 5 4276
spec 7210 5 7215
mp 7208 8605 7217
mp 408 8606 959
mp 423 8604 8607
subst 495 5 0 959 6306
mp 8603 8608 8609
intro 8610
mp 273 8602 8611
mp 201 8612 1214
intro 8613
mp 1190 1195 8614
mp 282 5696 8615
mp 3405 8616 5705
mp 234 959 8617
spec 292 1 959
spec 291 5 8619
mp 238 8620 959
mp 273 8621 8611
mp 214 8507 8622
mp 249 8623 959
mp 297 8618 8624
intro 8625
mp 300 1262 8626
intro 8627
mp 303 8600 8628
intro 8629
intro 8630
mp 249 959 959
intro 8632
intro 8633
mp 251 959 8634
intro 8635
dne 8636
mp 249 8631 8637
intro 8638
mp 240 959 959
intro 8640
intro 8641
mp 251 959 8642
intro 8643
dne 8644
mp 240 8639 8645
intro 8646
mp 252 959 959
intro 8648
intro 8649
mp 254 959 8650
intro 8651
dne 8652
mp 252 8647 8653
intro 8654
mp 254 959 1264
intro 8656
dne 8657
mp 238 8655 8658
intro 8659
mp 255 8660 959
mp 8599 959 8661
intro 8662
gen 8663
mp 257 8590 8664
intro 8665
dne 8666
intro 8667
intro 8668
gen 8669
mp 309 8587 8670
intro 8671
= 6294 17
imp 8673 89
all 8674
imp 8675 89
= 123 158
imp 8677 89
all 8678
imp 8679 89
= 138 156
imp 8681 89
all 8682
imp 8683 89
= 157 5
imp 8685 89
all 8686
imp 8687 89
imp 8688 4341
imp 8684 8689
imp 118 4574
imp 5373 8691
all 8692
spec 135 17 959
spec 8693 70 8694
spec 8690 5 8695
= 138 603
imp 8697 89
all 8698
imp 8699 89
imp 282 8700
spec 288 17 959
spec 8701 1 8702
mp 282 8703 5699
mp 8680 8696 8704
imp 4917 8688
spec 120 70 959
spec 8706 5 8707
mp 268 8708 959
mp 8676 8705 8709
intro 8710
= 158 310
subst 8712 1 0 959 4932
subst 4917 4911 0 4937 8713
subst 4306 70 0 8714 4933
mp 272 959 8715
intro 8716
mp 202 8711 8717
mp 127 959 8718
intro 8719
gen 8720
mp 270 959 8721
intro 8722
dne 8723
intro 8724
intro 8725
gen 8726
gen 8727
mp 293 8672 8728
intro 8729
* 17 51
+ 8731 1
= 8732 69
imp 8733 89
all 8734
imp 8735 89
= 25 8731
imp 8737 89
all 8738
imp 8739 89
* 122 51
= 123 8741
imp 8742 89
all 8743
imp 8744 89
+ 8741 1
= 8746 5
imp 8747 89
all 8748
imp 8749 89
imp 8750 131
imp 8745 8751
spec 4510 8358 4511
spec 8752 59 8753
= 5 8358
spec 8509 8358 8510
= 1 8731
refl 8358
law 8758
subst 8757 8358 5 7235 8759
mp 8755 8756 8760
mp 8740 8754 8761
= 8746 158
imp 8763 89
all 8764
imp 8765 89
imp 282 8766
imp 4566 8767
= 157 603
imp 8769 89
all 8770
imp 8771 89
imp 118 8772
imp 4570 8773
all 8774
spec 7353 5 7354
spec 8775 51 8776
spec 8768 1 8777
mp 7320 8778 7369
mp 282 8779 959
mp 8736 8762 8780
intro 8781
gen 8782
gen 8783
mp 289 8730 8784
intro 8785
spec 266 1 959
subst 238 5 0 959 959
mp 265 8787 8788
mp 201 959 8789
intro 8790
intro 8791
intro 8792
gen 8793
gen 8794
mp 277 8786 8795
intro 8796
spec 49 1 959
* 0 5
= 1 8799
refl 48
law 8801
subst 8800 48 5 959 8802
subst 4306 48 0 8798 8803
mp 272 959 8804
intro 8805
gen 8806
mp 264 959 8807
intro 8808
dne 8809
intro 8810
gen 8811
mp 267 8797 8812
intro 8813
imp 495 89
imp 8815 89
imp 240 8816
imp 8817 89
imp 8818 89
imp 490 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
spec 8822 1 959
mp 249 8640 959
intro 8826
mp 252 1262 8827
intro 8828
mp 255 8825 8829
intro 8830
mp 8824 959 8831
intro 8832
dne 8833
intro 8834
intro 8835
gen 8836
mp 244 6742 8837
intro 8838
mp 247 959 8839
intro 8840
dne 8841
intro 8842
intro 8843
gen 8844
mp 261 8814 8845
intro 8846
+ 17 51
+ 8848 1
= 8849 7714
imp 8850 89
all 8851
imp 8852 89
= 5019 18
imp 8854 89
all 8855
imp 8856 89
imp 8857 4507
all 8858
spec 176 5 959
spec 8859 1 8860
spec 174 51 8861
= 179 7714
imp 8863 89
all 8864
imp 8865 89
= 8849 178
imp 8867 89
all 8868
imp 8869 89
+ 8040 1
= 8871 374
imp 8872 89
all 8873
imp 8874 89
= 8871 5
imp 8876 89
all 8877
imp 8878 89
imp 1095 8879
imp 8875 8880
+ 8042 1
= 8882 17
imp 8883 89
all 8884
imp 8885 89
= 8882 5
imp 8887 89
all 8888
imp 8889 89
imp 118 8890
imp 8886 8891
all 8892
spec 135 7714 959
spec 8893 6 8894
spec 8881 3415 8895
= 7714 6
= 8848 1
imp 8898 8879
spec 120 7714 959
spec 8899 6 8900
spec 4359 51 5315
= 1 8848
s 4711
= 8904 203
refl 7718
law 8906
subst 8905 4827 5 4830 8907
addS 5 0
law 8909
subst 8898 7718 6 8908 8910
refl 7714
law 8912
subst 8903 7714 6 8911 8913
subst 6511 7714 1382 8902 8914
subst 6576 6 1382 8915 6578
subst 8898 1382 6 8916 8902
mp 8897 8901 8917
mp 8870 8896 8918
= 7 7714
imp 8920 89
all 8921
imp 8922 89
spec 7140 3415 7141
mp 183 8924 959
= 203 3415
spec 7707 3415 7708
subst 7715 3415 278 7713 7729
subst 7706 278 3415 8928 7738
mp 8926 8927 8929
mp 8923 8925 8930
mp 8866 8919 8931
mp 8853 8862 8932
intro 8933
gen 8934
gen 8935
mp 228 8847 8936
intro 8937
spec 4354 1 4355
spec 1097 5 8939
imp 7229 1095
imp 131 8941
spec 220 5 959
spec 8942 1 8943
mp 118 8944 959
mp 197 8945 959
mp 196 8940 8946
mp 214 8947 959
mp 4441 4442 8948
intro 8949
dne 8950
intro 8951
intro 8952
gen 8953
gen 8954
mp 225 8938 8955
intro 8956
mp 202 6638 959
spec 417 1 959
+ 414 5
= 8960 1
= 1 143
refl 145
law 8963
subst 8962 145 17 959 8964
subst 5338 17 145 8965 5340
= 8960 138
+ 51 4361
+ 122 203
+ 137 6
= 1 8970
= 8970 1
+ 122 278
+ 137 1382
= 8974 1
+ 51 123
+ 51 4575
= 8977 278
spec 3955 1 3956
refl 8976
law 8980
subst 8978 123 4361 8979 8981
+ 137 278
+ 51 138
= 8983 8984
+ 617 8
+ 5 4027
= 8986 8987
all 8988
spec 34 122 959
spec 8989 51 8990
spec 8985 1 8991
subst 8975 8976 8968 8982 8992
= 8970 138
refl 8969
law 8995
subst 8994 203 278 7738 8996
subst 8972 8973 8968 8993 8997
subst 8971 8969 8968 8998 8996
+ 8011 1
+ 8013 5
= 9001 1
+ 8013 1
= 9003 8984
spec 1386 122 1387
spec 9004 1 9005
subst 9002 8976 8968 8982 9006
= 8960 13
refl 460
law 9009
subst 9008 374 8011 8059 9010
subst 8961 9000 8968 9007 9011
subst 8961 8968 8969 8999 9012
subst 8967 203 5 6307 9013
subst 8961 145 17 8966 9014
mp 1088 8959 9015
intro 9016
mp 419 959 9017
intro 9018
gen 9019
mp 206 8958 9020
intro 9021
dne 9022
mp 1091 959 9023
intro 9024
= 122 123
subst 9026 0 1 1201 4722
subst 1197 25 5 959 9027
mp 37 959 9028
intro 9029
dne 9030
mp 1091 959 9031
intro 9032
mp 202 9025 9033
intro 9034
dne 9035
mp 1091 959 9036
intro 9037
gen 9038
mp 117 959 9039
intro 9040
dne 9041
intro 9042
intro 9043
gen 9044
gen 9045
mp 221 8957 9046
intro 9047
= 8 178
imp 9049 89
all 9050
imp 9051 89
imp 341 9052
all 9053
imp 216 9054
all 9055
imp 107 89
imp 9057 676
all 9058
ind 216
mp 107 959 1103
intro 9061
dne 9062
intro 9063
gen 9064
mp 9059 9060 9065
= 25 374
imp 9067 89
all 9068
imp 9069 89
= 8 414
imp 9071 89
all 9072
imp 9073 89
spec 185 1 959
spec 184 17 9075
spec 7364 1 959
= 415 6
imp 9078 89
all 9079
imp 9080 89
imp 4341 9081
spec 185 17 959
spec 9082 1 9083
mp 131 9084 959
subst 4351 203 5 6307 9085
mp 1091 959 9086
intro 9087
mp 4477 9077 9088
mp 4305 9076 9089
subst 9074 203 5 6307 9090
mp 9070 959 9091
intro 9092
gen 9093
mp 206 8958 9094
intro 9095
dne 9096
mp 9052 959 9097
intro 9098
spec 107 6 959
subst 8272 0 1 1201 9100
mp 9052 959 9101
intro 9102
mp 202 9099 9103
intro 9104
dne 9105
intro 9106
gen 9107
intro 9108
gen 9109
mp 9056 9066 9110
mp 217 9048 9111
intro 9112
= 203 0
imp 9114 89
= 6 203
imp 9116 89
all 9117
imp 9118 89
imp 9115 9119
imp 208 9120
all 9121
= 0 0
imp 9123 89
= 0 203
imp 9125 89
all 9126
imp 9127 89
imp 9124 9128
ind 208
mp 9123 959 1213
intro 9131
dne 9132
intro 9133
mp 9129 9130 9134
= 203 203
spec 9117 1 959
refl 203
law 9138
mp 9136 9137 9139
intro 9140
intro 9141
intro 9142
gen 9143
mp 9122 9135 9144
mp 209 9113 9145
intro 9146
mp 196 8940 959
spec 120 1 959
spec 119 5 9149
subst 495 5 1 959 6306
mp 241 9150 9151
mp 214 9148 9152
mp 4441 4442 9153
intro 9154
intro 9155
gen 9156
gen 9157
mp 200 9147 9158
intro 9159
nz 1
law 9161
+ 5 203
= 9163 4827
+ 1 6
= 9165 3473
= 6 0
imp 9166 9167
+ 1 178
= 9169 13
= 178 5
imp 9170 9171
all 9172
spec 46 203 959
spec 9173 0 9174
spec 9168 5 9175
+ 17 6
= 9177 1
+ 178 5
= 9179 1
subst 9180 5 4827 4833 959
+ 51 13
= 1 9179
+ 51 17
+ 9184 5
= 9185 1
+ 51 18
= 9187 278
refl 1384
law 9189
subst 9188 8 13 5316 9190
+ 9184 1
+ 51 25
= 9192 9193
spec 1386 5 1387
spec 9194 1 9195
subst 9186 1384 9182 9191 9196
= 9179 13
refl 7
law 9199
subst 9198 6 1382 8915 9200
subst 9180 1383 9182 9197 9201
subst 9183 7 9182 9202 9200
+ 5 278
+ 17 1382
= 9205 1
+ 17 278
= 9207 9193
+ 122 8
+ 5 123
= 9209 9210
all 9211
spec 34 5 959
spec 9212 51 9213
spec 9208 1 9214
subst 9206 1384 9182 9191 9215
= 9177 25
refl 9163
law 9218
subst 9217 203 278 7738 9219
subst 9178 9204 9182 9216 9220
subst 9178 9182 7 9203 9221
subst 9178 7 4827 9181 9222
mp 9164 9176 9223
mp 9114 9162 9224
mp 89 959 9225
intro 9226
gen 9227
mp 189 959 9228
intro 9229
dne 9230
intro 9231
gen 9232
mp 192 9160 9233
intro 9234
spec 7136 1 959
+ 374 5
= 9237 203
subst 495 5 25 4692 6306
= 9237 1
+ 51 42
s 25
s 145
= 1 9243
= 9243 1
+ 42 51
+ 776 51
= 9247 1
+ 1 9184
= 9204 1384
spec 34 1 959
spec 33 51 9251
spec 9250 17 9252
+ 1 8848
+ 5 8040
= 9255 8
spec 4362 51 4363
refl 9254
law 9258
subst 9256 8848 9184 9257 9259
= 4443 9210
spec 23 1 959
spec 22 17 9262
spec 9261 51 9263
subst 9248 9254 9249 9260 9264
subst 9248 9249 9241 9253 9265
s 42
= 1 9247
+ 42 0
s 9269
+ 776 0
s 9271
= 9272 203
add0 42
law 9274
refl 9270
law 9276
subst 9273 9269 42 9275 9277
addS 42 0
law 9279
subst 9248 9270 9267 9278 9280
refl 9246
law 9282
subst 9268 9246 9267 9281 9283
= 9243 203
refl 9242
law 9286
subst 9285 25 42 4364 9287
subst 9245 9267 9246 9284 9288
subst 9245 9246 9241 9266 9289
subst 9244 9242 9241 9290 9287
+ 8011 5
= 9292 1
+ 51 145
= 9294 278
refl 9193
law 9296
subst 9295 25 42 4364 9297
= 9000 8976
spec 1386 17 1387
spec 9299 1 9300
subst 9293 9193 9241 9298 9301
= 9237 13
= 374 1
= 1 8040
= 8040 1
= 8045 203
refl 8904
law 9308
subst 9307 4711 17 4721 9309
addS 17 0
law 9311
subst 9306 8904 178 9310 9312
refl 8848
law 9314
subst 9305 8848 178 9313 9315
subst 9304 8848 9184 9257 9316
refl 179
law 9318
subst 9303 178 9184 9317 9319
subst 9240 9192 9241 9302 9320
subst 9240 9241 9242 9291 9321
subst 9238 25 5 9239 9322
mp 180 9236 9323
intro 9324
mp 7138 959 9325
intro 9326
gen 9327
mp 117 959 9328
intro 9329
dne 9330
intro 9331
gen 9332
gen 9333
mp 186 9235 9334
intro 9335
spec 140 1 959
+ 123 5
= 9338 18
= 5019 123
= 4575 122
imp 9340 9341
= 4587 8
= 4586 5
imp 9343 9344
all 9345
spec 40 123 959
spec 9346 17 9347
spec 9342 5 9348
+ 4575 17
= 9350 1
+ 1 776
+ 143 5
= 1 9353
= 9353 1
+ 704 5
= 9356 1
+ 5 4361
spec 9212 1 9213
spec 32 122 9359
+ 17 4575
= 9361 25
refl 9210
law 9363
subst 9362 123 4361 8979 9364
+ 17 138
= 4452 9366
= 169 9209
all 9368
spec 23 5 959
spec 9369 122 9370
spec 9367 1 9371
subst 9357 9210 9358 9365 9372
subst 9357 9358 9352 9360 9373
= 9353 13
refl 169
law 9376
subst 9375 145 776 6184 9377
subst 9355 4443 9352 9374 9378
subst 9354 169 9352 9379 9377
+ 4361 5
+ 4311 17
= 9382 1
+ 1 145
+ 5 143
= 9385 8
refl 9384
law 9387
subst 9386 145 776 6184 9388
+ 4311 1
= 9390 5004
spec 22 122 9262
spec 9391 5 9392
subst 9383 9384 9352 9389 9393
= 9350 42
refl 9338
law 9396
subst 9395 123 4361 8979 9397
subst 9351 9381 9352 9394 9398
subst 9351 9352 169 9380 9399
subst 9351 169 18 959 9400
mp 9339 9349 9401
mp 124 9337 9402
intro 9403
mp 142 959 9404
intro 9405
gen 9406
mp 172 959 9407
intro 9408
dne 9409
intro 9410
gen 9411
gen 9412
gen 9413
mp 177 9336 9414
intro 9415
= 7953 156
imp 9417 89
all 9418
imp 9419 89
= 7965 857
imp 9421 89
all 9422
imp 9423 89
+ 3840 605
+ 857 9425
= 9426 156
spec 9422 9425 959
+ 820 64
+ 3559 9429
= 9430 3865
= 1 617
= 1 4601
refl 4588
law 9434
subst 9433 4588 137 959 9435
refl 137
law 9437
subst 9432 137 4588 9436 9438
* 4601 5
+ 820 9440
+ 3559 9441
* 4601 1
= 9442 9443
= 1 4575
refl 123
law 9446
subst 9445 123 17 959 9447
subst 5338 17 123 9448 5340
= 9442 1
+ 3840 3780
+ 3854 9451
+ 64 9452
* 4588 123
* 4601 4575
= 1 9455
= 9455 1
* 4318 4361
+ 17 836
* 9459 4311
= 9460 1
+ 64 3840
+ 3854 3780
+ 9462 9463
+ 3990 820
+ 3856 3791
+ 9465 9466
= 9467 1
+ 3840 9463
+ 64 9469
+ 820 9466
+ 3990 9471
= 9472 6266
+ 820 3939
+ 3856 7869
= 9474 9475
+ 3780 8
+ 5 4042
= 9477 9478
all 9479
spec 34 3840 959
spec 9480 3854 9481
spec 9476 3780 9482
refl 9470
law 9484
subst 9473 9469 9452 9483 9485
+ 9465 1
+ 3990 7869
= 9487 9488
+ 822 5
+ 9490 1
+ 822 8
= 9491 9492
all 9493
spec 23 64 959
spec 9494 3840 9495
spec 9489 9463 9496
subst 9468 9470 9453 9486 9497
* 5 4361
* 617 4361
+ 9499 9500
* 17 4311
* 836 4311
+ 9502 9503
= 9504 1
+ 9462 9500
+ 9465 9503
= 9507 9487
= 9503 1
+ 620 857
+ 837 3559
= 9511 1
+ 3854 857
+ 3856 3559
= 9514 3939
spec 3848 122 3849
refl 9513
law 9517
subst 9515 857 3780 9516 9518
+ 1 3559
= 9511 9520
refl 9510
law 9522
subst 9521 620 3854 3867 9523
subst 9512 9513 9463 9519 9524
* 836 8
+ 837 839
= 9526 9527
spec 5624 1 5625
spec 9528 122 9529
subst 9509 9510 9463 9525 9530
refl 9506
law 9532
subst 9508 9500 9463 9531 9533
+ 1 9503
= 9504 9535
= 9502 1
+ 59 3840
+ 69 820
= 9539 7870
refl 9538
law 9541
subst 9540 59 64 7193 9542
* 122 8
+ 158 310
= 9544 9545
all 9546
spec 74 5 959
spec 9547 1 9548
spec 72 122 9549
subst 9537 9538 9462 9543 9550
refl 9501
law 9552
subst 9536 9499 9462 9551 9553
subst 9505 9506 9464 9534 9554
* 9459 1
+ 70 839
= 9556 9557
* 145 1
+ 310 59
= 9559 9560
all 9561
spec 80 5 959
spec 9562 617 9563
spec 9558 4361 9564
subst 9461 9501 9464 9555 9565
subst 9461 9464 9453 9498 9566
* 4318 123
* 9459 4575
= 9569 9556
refl 9568
law 9571
subst 9570 123 4361 8979 9572
* 1 4575
= 9455 9574
spec 5967 5 5968
refl 9454
law 9577
subst 9575 4588 4318 9576 9578
subst 9457 9568 9458 9573 9579
subst 9457 9458 9453 9567 9580
subst 9456 9454 9453 9581 9578
+ 3854 3840
+ 64 9583
+ 3780 9584
+ 3856 820
+ 3990 9586
+ 3791 9587
= 9588 1
+ 3780 9583
+ 64 9590
+ 3791 9586
+ 3990 9592
= 9593 6266
= 9592 1
+ 3780 3840
+ 3854 9596
+ 3791 820
+ 3856 9598
= 9599 3939
+ 3791 1
+ 1 3791
= 9601 9602
spec 15 3780 959
spec 9603 3840 9604
refl 9597
law 9606
subst 9600 9596 9451 9605 9607
+ 3791 3939
+ 3856 9601
= 9609 9610
* 617 1493
+ 9612 8
+ 9612 1
+ 5 9614
= 9613 9615
all 9616
spec 34 3780 959
spec 9617 3854 9618
spec 9611 3840 9619
subst 9595 9597 9452 9608 9620
refl 9591
law 9622
subst 9594 9590 9452 9621 9623
+ 3791 6266
+ 3990 9601
= 9625 9626
spec 9617 64 9618
spec 9627 9583 9628
subst 9589 9591 9453 9624 9629
* 4588 1
+ 3840 9631
+ 3780 9632
+ 3791 9441
= 9634 9601
= 9441 1
+ 64 3854
+ 3840 9637
+ 3990 3856
+ 820 9639
= 9640 1
+ 3840 3854
+ 64 9642
+ 820 3856
+ 3990 9644
= 9645 6266
spec 7871 3854 7872
refl 9643
law 9648
subst 9646 9642 9583 9647 9649
+ 820 6266
= 9651 9488
spec 9480 64 9481
spec 9652 3854 9653
subst 9641 9643 9584 9650 9654
= 9441 7869
= 9440 1
* 4318 1
* 9459 5
= 9659 1
+ 59 620
+ 69 837
= 9662 1
+ 64 620
+ 3990 837
= 9665 6266
refl 9664
law 9667
subst 9666 620 3854 3867 9668
= 9662 5593
refl 9661
law 9671
subst 9670 59 64 7193 9672
subst 9663 9664 9637 9669 9673
spec 9558 1 9564
subst 9660 9661 9637 9674 9675
= 9440 64
refl 9631
law 9678
subst 9677 4588 4318 9576 9679
subst 9657 9658 9637 9676 9680
refl 9632
law 9682
subst 9656 9631 9637 9681 9683
subst 9636 9638 9584 9655 9684
refl 9633
law 9686
subst 9635 9632 9584 9685 9687
+ 1 9441
= 9442 9689
+ 857 9632
refl 9691
law 9692
subst 9690 857 3780 9516 9693
subst 9450 9633 9585 9688 9694
subst 9450 9585 9453 9630 9695
subst 9450 9453 9454 9582 9696
subst 9444 123 17 9449 9697
subst 9431 4588 137 9439 9698
mp 9427 9428 9699
intro 9700
mp 9424 959 9701
intro 9702
gen 9703
mp 126 959 9704
intro 9705
dne 9706
mp 9420 959 9707
intro 9708
gen 9709
mp 141 959 9710
intro 9711
dne 9712
intro 9713
intro 9714
gen 9715
gen 9716
gen 9717
gen 9718
mp 168 9416 9719
intro 9720
+ 617 122
+ 9722 1
= 9723 143
imp 9724 89
all 9725
imp 9726 89
+ 836 137
+ 9728 1
= 9729 9722
imp 9730 89
all 9731
imp 9732 89
+ 9722 8
= 9734 143
spec 9731 8 959
+ 9728 18
= 9737 4361
= 9737 4602
= 9737 1
+ 5 4958
+ 1 9741
+ 4588 123
+ 4601 4575
= 1 9744
= 9744 1
+ 4318 4361
+ 9459 4311
= 9748 1
+ 1 4958
+ 5 9750
spec 32 4958 9359
+ 617 4361
+ 5 9753
+ 836 4311
+ 17 9755
= 9756 25
= 9755 1
+ 1 9722
+ 5 9728
= 9760 8
spec 5967 122 5968
refl 9759
law 9763
subst 9761 9722 4958 9762 9764
+ 1493 8
+ 5 5536
= 9766 9767
all 9768
spec 34 617 959
spec 9769 1 9770
spec 5855 122 9771
subst 9758 9759 9750 9765 9772
refl 9754
law 9774
subst 9757 9753 9750 9773 9775
+ 9459 1
+ 17 4596
= 9777 9778
spec 9369 617 9370
spec 9779 4361 9780
subst 9749 9754 9751 9776 9781
subst 9749 9751 9742 9752 9782
+ 4318 123
+ 9459 4575
= 9785 9777
refl 9784
law 9787
subst 9786 123 4361 8979 9788
+ 1 4575
= 9744 9790
refl 9743
law 9792
subst 9791 4588 4318 9576 9793
subst 9746 9784 9747 9789 9794
subst 9746 9747 9742 9783 9795
subst 9745 9743 9742 9796 9793
+ 4958 13
+ 4968 4418
= 9799 1
+ 1 4318
+ 122 9801
+ 5 9459
+ 137 9803
= 9804 1
+ 122 4318
+ 1 9806
+ 137 9459
+ 5 9808
= 9809 8
+ 137 25
= 9811 9366
spec 8989 5 8990
spec 9812 617 9813
refl 9807
law 9815
subst 9810 9806 9741 9814 9816
spec 8989 1 8990
spec 5005 4318 9818
subst 9805 9807 9742 9817 9819
+ 617 13
+ 122 9821
+ 836 4418
+ 137 9823
= 9824 138
= 9823 1
+ 1 4588
+ 5 4601
= 9828 8
refl 9827
law 9830
subst 9829 4588 4318 9576 9831
spec 5855 5 9771
subst 9826 9827 9801 9832 9833
refl 9822
law 9835
subst 9825 9821 9801 9834 9836
+ 4968 1
+ 137 4596
= 9838 9839
= 5365 8986
all 9841
spec 23 122 959
spec 9842 617 9843
spec 9840 13 9844
subst 9800 9822 9802 9837 9845
subst 9800 9802 9742 9820 9846
+ 4958 8
+ 4968 18
= 9849 9838
refl 9848
law 9851
subst 9850 8 13 5316 9852
+ 1 18
= 9737 9854
refl 9734
law 9856
subst 9855 9722 4958 9762 9857
subst 9740 9848 9798 9853 9858
subst 9740 9798 9742 9847 9859
subst 9740 9742 9743 9797 9860
subst 9739 123 17 9449 9861
subst 9738 4588 137 9439 9862
mp 9735 9736 9863
intro 9864
mp 9733 959 9865
intro 9866
gen 9867
mp 126 959 9868
intro 9869
dne 9870
mp 9727 959 9871
intro 9872
gen 9873
mp 141 959 9874
intro 9875
dne 9876
intro 9877
intro 9878
gen 9879
gen 9880
gen 9881
gen 9882
mp 155 9721 9883
intro 9884
= 5003 17
spec 7343 8 959
+ 617 18
= 9888 1
= 9888 13
= 1 137
= 1 4586
refl 4575
law 9893
subst 9892 4575 122 959 9894
refl 122
law 9896
subst 9891 122 4575 9895 9897
+ 1 4311
+ 4586 5
= 1 9900
= 9900 1
+ 4464 5
= 9903 1
+ 5 3954
spec 32 137 9359
+ 17 4588
= 9907 25
spec 4029 1 4030
refl 5004
law 9910
subst 9908 138 3954 9909 9911
+ 17 4027
= 4465 9913
spec 9369 137 9370
spec 9914 1 9915
subst 9904 5004 9905 9912 9916
subst 9904 9905 9899 9906 9917
= 9900 13
spec 4029 5 4030
refl 5019
law 9921
subst 9919 4575 4311 9920 9922
subst 9902 9390 9899 9918 9923
subst 9901 5019 9899 9924 9922
+ 137 13
+ 617 4418
= 9927 1
+ 5 4586
= 9929 8
refl 9790
law 9931
subst 9930 4575 4311 9920 9932
spec 5856 1 5857
spec 8988 5 9934
subst 9928 9790 9899 9933 9935
= 9888 4027
refl 5003
law 9938
subst 9937 8 13 5316 9939
subst 9889 9926 9899 9936 9940
subst 9889 9899 5019 9925 9941
subst 9890 4575 122 9898 9942
subst 9889 123 17 9449 9943
mp 9886 9887 9944
intro 9945
mp 7345 959 9946
intro 9947
gen 9948
mp 126 959 9949
intro 9950
dne 9951
mp 4507 959 9952
intro 9953
gen 9954
mp 126 959 9955
intro 9956
dne 9957
intro 9958
intro 9959
gen 9960
gen 9961
gen 9962
mp 136 9885 9963
intro 9964
= 4827 1
spec 116 0 959
= 4711 1
subst 9968 5 1 959 4830
mp 9966 9967 9969
intro 9970
intro 9971
gen 9972
gen 9973
mp 121 9965 9974
intro 9975
= 3415 203
spec 110 51 959
= 1 6
subst 9979 203 278 7738 9139
subst 7716 278 203 9980 7713
mp 9977 9978 9981
intro 9982
gen 9983
mp 113 9976 9984
intro 9985
spec 105 1 959
spec 3 1 959
mp 3 9987 9988
intro 9989
gen 9990
mp 108 9986 9991
intro 9992
= 3473 1
spec 100 0 959
mp 9994 9995 7721
intro 9996
gen 9997
mp 103 9993 9998
intro 9999
= 1745 0
spec 95 0 959
mul0 1
law 10003
mp 10001 10002 10004
intro 10005
gen 10006
mp 98 10000 10007
intro 10008
spec 90 51 959
mp 53 10010 8362
intro 10011
gen 10012
mp 93 10009 10013
intro 10014
* 69 203
* 5 203
* 17 10017
= 10016 10018
imp 84 10019
all 10020
* 59 0
* 5 1745
= 10022 10023
ind 84
* 69 0
= 10026 1
= 4911 70
= 1 5741
refl 1745
law 10030
subst 10029 1745 0 10004 10031
refl 5741
law 10033
subst 10028 0 1745 10032 10034
= 1 4911
subst 10036 5741 0 1203 10034
subst 1189 5741 10023 10035 10037
mul0 59
law 10039
subst 10027 0 10023 10038 10040
mp 10024 10025 10041
* 806 6
= 10043 1
+ 82 69
* 806 5
+ 10046 806
= 10047 1
+ 83 69
* 122 69
+ 10050 806
= 10051 1
+ 59 5
* 17 10053
+ 69 17
* 122 10055
= 10056 310
* 17 6
= 1 10058
mulS 5 1
law 10060
refl 10017
law 10062
subst 10059 10017 10053 10061 10063
refl 10054
law 10065
subst 10057 10053 10017 10064 10066
= 1 10056
* 122 587
+ 10050 310
= 10069 10070
spec 3946 59 3947
spec 10071 5 10072
subst 10068 10054 10049 10073 10066
subst 10052 10054 10018 10067 10074
+ 1 806
= 10047 10076
refl 10045
law 10078
subst 10077 82 83 959 10079
subst 10048 10049 10018 10075 10080
mulS 69 1
law 10082
subst 10044 10045 10018 10081 10083
intro 10084
gen 10085
mp 10021 10042 10086
gen 10087
gen 10088
mp 87 10015 10089
intro 10090
* 749 5
= 10092 1
* 1 18
* 5 749
= 10095 1
+ 3838 64
+ 3840 3990
= 10098 1
+ 70 64
+ 158 3990
= 10101 6294
spec 66 1 959
spec 65 5 10103
refl 10100
law 10105
subst 10102 64 59 10104 10106
= 10098 6244
spec 65 17 10103
refl 10097
law 10110
subst 10108 3838 70 10109 10111
subst 10099 10100 77 10107 10112
* 5 123
+ 3840 59
= 10114 10115
spec 73 17 8369
spec 10116 5 10117
subst 10096 10097 77 10113 10118
* 749 1
* 1 749
= 10120 10121
spec 66 18 959
spec 10122 1 10123
subst 10093 10094 77 10119 10124
gen 10125
gen 10126
gen 10127
mp 81 10091 10128
intro 10129
* 17 9163
* 17 203
+ 69 10132
= 10131 10133
imp 72 10134
all 10135
* 5 3473
+ 59 5741
= 10137 10138
ind 72
* 17 4827
= 10141 1
= 69 1
+ 59 0
+ 69 0
= 10145 587
refl 10144
law 10147
subst 10146 0 5741 10037 10148
= 1 10145
add0 59
law 10151
subst 10150 10144 59 10152 10148
subst 10143 10144 10138 10149 10153
= 10141 70
refl 10137
law 10156
subst 10155 3473 1 7721 10157
subst 10142 59 10138 10154 10158
mp 10139 10140 10159
* 122 9177
= 10161 1
* 17 9
s 18
* 122 10164
= 10165 1
+ 68 17
* 122 18
+ 10168 122
= 10169 1
+ 71 17
+ 806 158
+ 10172 122
= 10173 1
+ 70 17
+ 69 10175
+ 158 122
+ 806 10177
= 10178 7277
* 122 6
= 1 10180
mulS 17 1
law 10182
refl 10132
law 10184
subst 10181 10132 10175 10183 10185
refl 10176
law 10187
subst 10179 10175 10132 10186 10188
+ 10172 1
+ 806 6294
= 10190 10191
+ 601 5
+ 10193 1
+ 601 8
= 10194 10195
all 10196
spec 23 69 959
spec 10197 70 10198
spec 10192 17 10199
subst 10174 10176 10133 10189 10200
= 10169 4361
refl 10167
law 10203
subst 10202 68 71 959 10204
subst 10170 10171 10133 10201 10205
mulS 17 8
law 10207
subst 10166 10167 10133 10206 10208
= 10161 310
addS 5 1
law 10211
refl 10131
law 10213
subst 10210 9163 9 10212 10214
subst 10162 10163 10133 10209 10215
intro 10216
gen 10217
mp 10136 10160 10218
gen 10219
gen 10220
mp 75 10130 10221
intro 10222
* 203 5
= 10017 10224
imp 65 10225
all 10226
= 1745 48
ind 65
= 5741 1
subst 8800 48 0 8798 8802
subst 10230 0 48 10231 10004
mp 10228 10229 10232
= 10058 1
= 10055 1
+ 64 5
* 6 17
= 1 10237
spec 62 1 959
spec 61 5 10239
refl 10224
law 10241
subst 10238 10224 10236 10240 10242
= 10055 42
refl 10053
law 10245
subst 10244 59 64 959 10246
subst 10235 10236 10224 10243 10247
subst 10234 10053 10224 10248 10061
intro 10249
gen 10250
mp 10227 10233 10251
gen 10252
mp 67 10223 10253
intro 10254
* 6 203
+ 10017 203
= 10256 10257
imp 61 10258
all 10259
+ 1745 0
= 6441 10261
ind 61
= 6445 1
+ 5741 0
= 1 10265
add0 1745
law 10267
refl 10261
law 10269
subst 10266 10261 1745 10268 10270
subst 1189 1745 10261 10271 10032
subst 10264 0 10261 10272 6449
mp 10262 10263 10273
* 178 6
= 10275 1
* 178 5
+ 10277 178
= 10278 1
+ 60 6
+ 69 5
+ 10281 178
= 10282 1
+ 60 5
s 10284
+ 10281 17
s 10286
= 10287 1
+ 10053 1
s 10289
+ 10055 5
s 10291
= 10292 1
+ 10053 203
+ 10055 6
= 10295 9165
refl 10294
law 10297
subst 10296 10053 10017 10064 10298
= 1 10295
addS 10053 1
law 10301
subst 10300 10294 10290 10302 10298
subst 10293 10294 10257 10299 10303
= 10287 203
+ 10281 1
+ 587 5
= 10306 10307
+ 6231 1
+ 7277 5
= 10309 10310
all 10311
spec 29 59 959
spec 10312 1 10313
spec 10308 5 10314
refl 10285
law 10316
subst 10305 10284 10289 10315 10317
subst 10288 10290 10257 10304 10318
addS 60 5
law 10320
subst 10283 10285 10257 10319 10321
= 10278 9169
subst 10323 58 60 959 6585
subst 10279 10280 10257 10322 10324
mulS 6 1
law 10326
subst 10276 6583 10257 10325 10327
intro 10328
gen 10329
mp 10260 10274 10330
gen 10331
mp 63 10255 10332
intro 10333
* 51 203
= 10335 203
imp 56 10336
all 10337
= 2651 0
ind 56
mp 10339 10340 2707
* 51 6
= 10342 1
+ 55 51
+ 1771 51
= 10345 1
+ 55 0
s 10347
+ 1771 0
s 10349
= 10350 1
subst 7731 55 1 959 7733
= 10350 203
add0 55
law 10354
refl 10348
law 10356
subst 10353 10347 55 10355 10357
subst 10351 7702 203 10352 10358
addS 55 0
law 10360
subst 10346 10348 203 10359 10361
mulS 51 1
law 10363
subst 10343 10344 203 10362 10364
intro 10365
gen 10366
mp 10338 10341 10367
mp 57 10334 10368
intro 10369
= 8358 1
+ 1745 1
+ 5741 5
= 10373 1
= 10373 13
refl 10372
law 10376
subst 10375 1745 0 10004 10377
subst 10374 2 1 9988 10378
mulS 1 0
law 10380
subst 10371 10372 1 10379 10381
gen 10382
mp 54 10370 10383
intro 10384
* 0 203
= 10386 0
imp 49 10387
all 10388
= 324 0
ind 49
mp 10390 10391 3124
* 0 6
= 10393 1
+ 48 0
+ 8799 0
= 10396 1
add0 48
law 10398
subst 10397 48 0 959 10399
mulS 0 1
law 10401
subst 10394 10395 0 10400 10402
intro 10403
gen 10404
mp 10389 10392 10405
mp 50 10385 10406
intro 10407
= 123 25
= 122 17
imp 10409 10410
= 138 8
= 137 5
imp 10412 10413
all 10414
spec 40 17 959
spec 10415 5 10416
spec 10411 1 10417
= 776 1
spec 14 5 7712
subst 10419 13 8 10420 959
subst 4699 42 8 10421 4364
mp 36 10418 10422
intro 10423
gen 10424
gen 10425
gen 10426
mp 47 10408 10427
intro 10428
+ 17 203
= 10430 9163
imp 10431 37
imp 38 10432
all 10433
= 4827 3473
imp 10435 114
ind 38
subst 9968 3473 1 7721 959
subst 4306 4827 1 10438 4833
intro 10439
mp 10436 10437 10440
= 9242 9
inj 25 8
law 10443
+ 122 6
= 10445 1
subst 10446 9163 9 10212 959
= 1 10445
addS 17 1
law 10449
refl 10430
law 10451
subst 10448 10430 9242 10450 10452
subst 9245 10430 9 10447 10453
mp 10442 10444 10454
mp 36 959 10455
intro 10456
intro 10457
gen 10458
mp 10434 10441 10459
gen 10460
gen 10461
mp 41 10429 10462
intro 10463
+ 122 18
= 10465 1
+ 749 5
= 10467 1
+ 4418 1
+ 17 123
= 766 10470
spec 9369 17 9370
spec 10471 1 10472
= 10467 13
refl 19
law 10475
subst 10474 18 4418 4424 10476
subst 10468 10469 31 10473 10477
= 1 10467
+ 749 1
+ 122 25
= 10480 10481
spec 5021 5 5022
spec 10482 1 10483
subst 10479 19 20 10484 10476
subst 10466 19 31 10478 10485
gen 10486
gen 10487
gen 10488
mp 35 10464 10489
intro 10490
+ 17 13
+ 145 17
= 1 10493
spec 5021 1 5022
spec 9368 5 10495
refl 26
law 10497
subst 10494 26 10492 10496 10498
= 10465 123
refl 20
law 10501
subst 10500 8 13 5316 10502
subst 10466 10492 26 10499 10503
subst 10468 20 26 10504 10484
gen 10505
gen 10506
gen 10507
mp 30 10491 10508
intro 10509
+ 18 203
+ 17 9163
= 10511 10512
imp 21 10513
all 10514
+ 8 0
+ 5 3473
= 10516 10517
ind 21
+ 18 0
= 10520 1
= 18 25
= 1 4827
refl 3473
law 10524
subst 10523 3473 1 7721 10525
subst 10522 1 3473 10526 4835
add0 8
law 10528
subst 10521 8 10517 10527 10529
mp 10518 10519 10530
+ 749 6
= 10532 1
s 19
s 10467
= 10535 1
s 20
s 10465
= 10538 1
+ 17 9
+ 122 10164
= 10541 123
= 1 9177
subst 10543 9163 9 10212 9219
refl 10540
law 10545
subst 10542 9 9163 10544 10546
= 1 10541
addS 17 8
law 10549
subst 10548 10540 10537 10550 10546
subst 10539 10540 10512 10547 10551
= 10535 203
refl 10534
law 10554
subst 10553 19 20 959 10555
subst 10536 10537 10512 10552 10556
addS 18 1
law 10558
subst 10533 10534 10512 10557 10559
intro 10560
gen 10561
mp 10515 10531 10562
gen 10563
gen 10564
mp 24 10510 10565
intro 10566
+ 203 5
= 9163 10568
imp 14 10569
all 10570
= 3473 2
ind 14
= 1 5355
refl 2
law 10575
subst 10574 2 1 9988 10576
subst 9966 1 2 10577 7721
mp 10572 10573 10578
= 10164 1
s 13
+ 6 17
= 1 10582
spec 11 1 959
spec 10 5 10584
refl 10568
law 10586
subst 10583 10568 10581 10585 10587
= 10164 203
refl 9
law 10590
subst 10589 8 13 959 10591
subst 10580 10581 10568 10588 10592
subst 9178 9 10568 10593 10212
intro 10594
gen 10595
mp 10571 10579 10596
gen 10597
mp 16 10567 10598
intro 10599
+ 6 203
s 9163
= 10601 10602
imp 10 10603
all 10604
+ 203 0
= 10606 7717
ind 10
+ 6 0
= 10609 1
subst 9116 1 3473 10526 9139
add0 203
law 10612
subst 10610 203 7717 10611 10613
mp 10607 10608 10614
+ 178 6
= 10616 1
s 7
s 9179
= 10619 1
s 9
s 10164
= 10622 203
refl 10621
law 10624
subst 10623 9 9163 10544 10625
= 10619 203
refl 10618
law 10628
subst 10627 7 9 959 10629
subst 10620 10621 10602 10626 10630
addS 6 1
law 10632
subst 10617 10618 10602 10631 10633
intro 10634
gen 10635
mp 10605 10615 10636
gen 10637
mp 12 10600 10638
intro 10639
+ 0 203
= 10641 203
imp 3 10642
all 10643
= 2241 0
ind 3
mp 10645 10646 2243
+ 0 6
= 10648 1
s 2
s 5355
= 10651 203
refl 10650
law 10653
subst 10652 2 1 959 10654
addS 0 1
law 10656
subst 10649 10650 203 10655 10657
intro 10658
gen 10659
mp 10644 10647 10660
mp 4 10640 10661"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((n2 * n2) + (Nat.succ 0)) + (n1 * n3)) = (0 + (n1 * n4))) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → False)) → False) → False)))))) → ((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0)))) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → False)) → False) → False)))) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((n1 * n1) + (Nat.succ 0)) + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False) → False)) → False)))) → False)) → False) → (∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0)))) → (((((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((n1 * n1) + (Nat.succ 0)) + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → False)) → False) → False)))) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → False)) → False) → False))) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((n1 * n1) + (Nat.succ 0)) + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → ((∃ n2 : Nat, ((n0 * n2) = n1)) → ((∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((((n2 * n2) + (Nat.succ 0)) + (n1 * n3)) = (0 + (n1 * n4)))))) → ((∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))))) → False)))))) ∧ (∀ n0 : Nat, ((∀ n1 : Nat, ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → (n1 = (Nat.succ 0)))) → ((∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, (∃ n3 : Nat, ((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))))) → False)))) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, ((((n1 * n1) + (Nat.succ 0)) + (n0 * n2)) = (0 + (n0 * n3)))))))))) → (∀ n0 : Nat, ((∀ n1 : Nat, ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → (n1 = (Nat.succ 0)))) → (((∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, ((((n1 * n1) + (Nat.succ 0)) + (n0 * n2)) = (0 + (n0 * n3)))))) → (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, (∃ n3 : Nat, ((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))))) → False)))) ∧ ((∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, (∃ n3 : Nat, ((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))))) → False))) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, ((((n1 * n1) + (Nat.succ 0)) + (n0 * n2)) = (0 + (n0 * n3))))))))))) :=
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
