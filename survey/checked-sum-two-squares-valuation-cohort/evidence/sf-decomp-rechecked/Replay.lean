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
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
= 3 10
imp 11 6
all 12
imp 13 6
* 2 2
* 15 4
= 16 10
* 4 4
* 18 2
v n3
= 19 20
imp 21 6
all 22
imp 23 6
= 2 1
imp 24 25
all 26
imp 27 6
imp 17 28
imp 29 6
imp 30 6
imp 9 31
imp 32 6
imp 33 6
imp 14 34
imp 35 6
imp 36 6
all 37
imp 38 6
imp 39 6
all 40
imp 41 6
imp 9 42
all 43"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 8 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 2 5
imp 91 86
all 92
imp 93 86
all 94
= 5 1
= 25 5
imp 97 86
all 98
imp 99 86
imp 96 100
all 101
all 102
v n3
+ 104 1
= 105 17
imp 106 86
all 107
imp 108 86
= 105 5
imp 110 86
all 111
imp 112 86
imp 100 113
imp 109 114
all 115
all 116
all 117
v n4
+ 119 1
= 120 104
imp 121 86
all 122
imp 123 86
+ 119 17
+ 125 1
+ 104 5
= 126 127
imp 128 86
all 129
imp 130 86
imp 100 131
imp 124 132
all 133
all 134
all 135
all 136
* 119 17
+ 138 1
* 104 5
= 139 140
imp 141 86
all 142
imp 143 86
imp 100 144
imp 124 145
all 146
all 147
all 148
all 149
+ 127 1
= 151 18
imp 152 86
all 153
imp 154 86
imp 155 109
all 156
all 157
all 158
s 17
+ 160 1
= 161 6
imp 162 86
all 163
imp 164 86
imp 100 165
all 166
all 167
= 7 5
imp 169 86
all 170
imp 171 86
imp 172 86
all 173
= 161 5
imp 175 86
all 176
imp 177 86
imp 96 86
imp 178 179
all 180
all 181
= 1 0
imp 183 86
s 1
= 5 185
imp 186 86
all 187
imp 188 86
imp 184 189
all 190
imp 179 178
imp 100 192
all 193
all 194
imp 165 100
all 196
all 197
s 119
+ 199 1
= 200 104
imp 201 86
all 202
imp 203 86
+ 51 1
= 205 17
imp 206 86
all 207
imp 208 86
s 138
+ 210 1
= 211 140
imp 212 86
all 213
imp 214 86
imp 100 215
imp 209 216
imp 204 217
all 218
all 219
all 220
all 221
= 205 6
imp 223 86
all 224
imp 225 86
all 226
= 205 5
imp 228 86
all 229
imp 230 86
= 205 66
imp 232 86
all 233
imp 234 86
imp 231 235
imp 209 236
all 237
all 238
= 7 17
imp 240 86
all 241
imp 242 86
* 1 1
* 244 5
= 245 17
* 5 5
* 247 1
= 248 104
imp 249 86
all 250
imp 251 86
= 1 51
imp 252 253
all 254
imp 255 86
imp 246 256
imp 257 86
imp 258 86
imp 231 259
imp 260 86
imp 261 86
imp 209 262
imp 263 86
imp 264 86
all 265
imp 266 86
imp 267 86
all 268
imp 269 86
imp 231 270
imp 243 271
all 272
all 273
= 7 6
imp 275 86
all 276
imp 277 86
= 7 160
imp 279 86
all 280
imp 281 86
imp 282 271
hyp
spec 273 185 284
spec 283 1 285
spec 89 185 284
mp 278 286 287
gen 288
intro 289
all 283
imp 273 291
all 292
= 7 0
imp 294 86
all 295
imp 296 86
imp 297 271
all 298
ind 273
spec 173 1 284
= 161 0
imp 302 86
all 303
imp 304 86
imp 94 178
imp 305 306
s 104
+ 308 1
= 309 17
imp 310 86
all 311
imp 312 86
= 309 5
imp 314 86
all 315
imp 316 86
imp 100 317
imp 313 318
all 319
spec 117 185 284
spec 320 0 321
spec 307 1 322
mp 297 323 284
spec 94 1 284
mp 94 324 325
mp 172 301 326
intro 327
dne 328
intro 329
gen 330
mp 299 300 331
= 248 17
imp 333 86
all 334
imp 335 86
imp 336 253
all 337
imp 338 86
imp 253 86
imp 340 86
imp 336 341
imp 342 86
imp 343 86
all 344
imp 252 341
imp 346 86
imp 347 86
all 348
imp 349 86
spec 348 1 284
mp 336 284 284
mp 340 352 284
intro 353
mp 343 351 354
intro 355
mp 350 284 356
intro 357
dne 358
intro 359
gen 360
mp 338 284 361
intro 362
dne 363
= 245 104
imp 365 256
imp 366 86
imp 367 86
imp 231 368
imp 369 86
imp 370 86
imp 209 371
imp 372 86
imp 373 86
all 374
imp 375 86
imp 376 86
all 377
imp 378 86
= 245 119
imp 380 256
imp 381 86
imp 382 86
imp 231 383
imp 384 86
imp 385 86
imp 209 386
imp 387 86
imp 388 86
all 389
imp 390 86
imp 391 86
all 392
imp 393 86
= 17 0
imp 395 86
= 5 0
imp 397 86
= 7 104
imp 399 86
all 400
imp 401 86
= 7 119
imp 403 86
all 404
imp 405 86
imp 406 271
spec 407 1 284
spec 53 1 284
* 51 17
s 410
+ 411 1
= 412 5
imp 413 86
all 414
imp 415 86
s 51
+ 417 1
* 17 17
= 418 419
imp 420 86
all 421
imp 422 86
* 104 104
= 418 424
imp 425 86
all 426
imp 427 86
* 424 5
= 412 429
imp 430 86
all 431
imp 432 86
imp 100 433
imp 209 434
imp 428 435
* 119 119
= 418 437
imp 438 86
all 439
imp 440 86
* 437 5
= 412 442
imp 443 86
all 444
imp 445 86
imp 100 446
imp 209 447
imp 441 448
all 449
= 418 104
imp 451 86
all 452
imp 453 86
= 412 140
imp 455 86
all 456
imp 457 86
imp 100 458
imp 209 459
imp 454 460
all 461
all 462
spec 221 51 284
spec 463 247 464
spec 450 1 465
spec 436 1 466
= 7 424
imp 468 86
all 469
imp 470 86
* 51 51
spec 53 51 284
= 205 51
imp 474 86
all 475
imp 476 86
= 418 17
imp 478 86
all 479
imp 480 86
s 472
+ 482 1
= 483 140
imp 484 86
all 485
imp 486 86
imp 231 487
imp 477 488
imp 454 489
= 418 119
imp 491 86
all 492
imp 493 86
* 119 5
= 412 495
imp 496 86
all 497
imp 498 86
imp 100 499
imp 209 500
imp 494 501
all 502
spec 463 5 464
spec 503 51 504
spec 490 5 505
= 51 5
imp 507 86
= 51 1
imp 509 86
= 418 5
imp 511 86
all 512
imp 513 86
imp 510 514
imp 231 515
spec 194 51 284
spec 516 5 517
= 0 5
imp 519 86
= 2 17
imp 521 86
all 522
imp 523 86
= 0 1
imp 525 86
imp 526 231
imp 94 527
spec 194 0 284
spec 528 5 529
spec 94 5 284
mp 524 530 531
= 104 1
= 245 0
= 1 17
refl 5
law 536
subst 535 5 0 284 537
* 0 0
* 539 5
= 540 1
spec 49 1 284
= 540 61
mul0 0
law 544
* 539 1
refl 546
law 547
subst 543 539 0 545 548
subst 541 48 0 542 549
subst 534 0 5 538 550
* 419 5
= 1 552
refl 248
law 554
subst 553 248 17 284 555
subst 533 248 0 551 556
mp 395 284 557
intro 558
refl 0
law 560
subst 183 0 5 284 561
mp 397 559 562
intro 563
mp 520 532 564
mp 209 518 565
= 5 51
refl 51
law 568
subst 253 51 5 284 569
mp 567 284 570
intro 571
mp 508 566 572
mp 481 506 573
spec 226 0 284
mp 477 574 575
mp 209 576 565
subst 471 472 51 473 577
mp 423 467 578
spec 528 1 529
mp 94 580 325
* 419 1
= 582 0
= 1 5
refl 1
law 585
subst 584 1 0 284 586
mul0 247
law 588
subst 583 0 1 587 589
subst 533 248 0 590 556
mp 395 284 591
intro 592
subst 183 0 1 284 561
mp 183 593 594
intro 595
mp 526 581 596
mp 231 579 597
spec 89 1 284
mp 89 598 599
subst 416 248 17 284 600
subst 406 52 1 409 601
mp 402 408 602
mp 231 603 597
v n5
= 245 605
imp 606 256
imp 607 86
imp 608 86
imp 231 609
imp 610 86
imp 611 86
imp 209 612
imp 613 86
imp 614 86
all 615
imp 616 86
imp 617 86
all 618
imp 619 86
v n6
= 245 621
imp 622 256
imp 623 86
imp 624 86
imp 231 625
imp 626 86
imp 627 86
imp 209 628
imp 629 86
imp 630 86
all 631
imp 632 86
imp 633 86
all 634
imp 635 86
= 205 104
imp 637 86
all 638
imp 639 86
* 244 17
= 641 605
= 248 119
imp 643 86
all 644
imp 645 86
imp 646 253
all 647
imp 648 86
imp 642 649
imp 650 86
imp 651 86
imp 231 652
imp 653 86
imp 654 86
imp 640 655
imp 656 86
imp 657 86
all 658
imp 659 86
spec 634 5 284
= 205 495
imp 662 86
all 663
imp 664 86
* 104 1
* 666 666
* 667 5
= 668 119
imp 669 256
imp 670 86
imp 671 86
imp 665 672
imp 673 86
imp 674 86
imp 209 675
imp 676 86
spec 658 666 284
mp 209 284 284
= 205 119
imp 680 86
all 681
imp 682 86
= 205 605
imp 684 86
all 685
imp 686 86
* 605 5
= 205 688
imp 689 86
all 690
imp 691 86
imp 231 692
imp 687 693
spec 238 104 284
spec 694 1 695
= 0 104
imp 697 86
= 2 119
imp 699 86
all 700
imp 701 86
spec 528 104 529
spec 94 104 284
mp 702 703 704
= 104 0
= 119 0
= 605 1
* 424 17
* 244 104
= 710 0
= 1 119
refl 104
law 713
subst 712 104 0 284 714
* 539 104
= 716 1
* 0 17
spec 49 17 284
* 1 104
= 716 720
* 539 17
refl 722
law 723
subst 721 539 0 545 724
subst 717 718 0 719 725
subst 711 0 104 715 726
* 437 104
= 1 728
refl 709
law 730
subst 729 709 119 284 731
subst 708 709 0 727 732
mp 707 284 733
intro 734
subst 183 0 104 284 561
mp 706 735 736
intro 737
mp 698 705 738
mp 683 696 739
mp 231 740 284
mp 665 284 741
* 495 495
* 743 17
= 744 1
* 424 245
* 247 17
* 437 747
= 748 1
* 437 1
= 748 750
refl 746
law 752
subst 751 245 17 284 753
subst 749 709 119 284 754
* 5 424
* 1 756
* 1 757
= 1 748
* 1 61
* 424 760
* 5 17
* 5 762
* 437 763
= 764 1
* 5 104
* 1 766
* 1 767
* 104 768
* 17 119
* 5 770
* 5 771
* 119 772
= 773 1
* 104 767
* 1 775
* 119 771
* 5 777
= 778 56
= 777 1
* 104 766
* 1 781
* 119 770
* 5 783
= 784 56
= 783 1
* 766 104
* 770 1
* 119 1
* 17 789
= 788 790
* 140 1
* 104 56
= 792 793
all 794
spec 83 5 284
spec 795 104 796
spec 791 104 797
* 140 104
* 138 119
* 1 119
= 800 801
= 789 801
spec 63 104 284
spec 803 5 804
refl 799
law 806
subst 802 140 766 805 807
= 1 800
* 138 1
* 119 67
= 810 811
* 688 1
* 605 56
= 813 814
all 815
spec 83 104 284
spec 816 5 817
spec 812 104 818
subst 809 799 781 819 807
subst 786 799 787 808 820
subst 786 787 756 798 821
refl 782
law 823
subst 785 781 756 822 824
* 720 766
* 5 119
* 827 1
* 5 789
= 828 829
spec 83 1 284
spec 82 104 831
spec 830 766 832
* 666 766
* 495 770
* 1 770
= 835 836
spec 803 1 804
refl 834
law 839
subst 837 666 720 838 840
= 1 835
* 495 1
* 119 56
= 843 844
spec 816 1 817
spec 845 766 846
subst 842 834 775 847 840
subst 780 834 826 841 848
subst 780 826 782 833 849
subst 780 782 757 825 850
refl 776
law 852
subst 779 775 757 851 853
* 720 767
spec 830 767 832
* 666 767
* 495 771
* 1 771
= 858 859
refl 857
law 861
subst 860 666 720 838 862
= 1 858
spec 845 767 846
subst 864 857 769 865 862
subst 774 857 855 863 866
subst 774 855 776 856 867
subst 774 776 758 854 868
* 104 760
* 104 870
* 119 763
* 119 872
= 873 789
= 872 1
* 104 61
* 1 876
* 119 762
* 5 878
= 879 56
= 878 1
* 1 140
* 5 138
= 883 56
refl 882
law 885
subst 884 140 766 805 886
* 720 5
spec 830 5 832
* 666 5
* 495 17
* 1 17
= 891 892
refl 890
law 894
subst 893 666 720 838 895
= 1 891
spec 845 5 846
subst 897 890 876 898 895
subst 881 890 888 896 899
subst 881 888 882 889 900
subst 881 882 767 887 901
refl 877
law 903
subst 880 876 767 902 904
* 720 61
spec 830 61 832
* 666 61
* 495 762
* 1 762
= 909 910
refl 908
law 912
subst 911 666 720 838 913
= 1 909
spec 845 61 846
subst 915 908 870 916 913
subst 875 908 906 914 917
subst 875 906 877 907 918
subst 875 877 768 905 919
refl 871
law 921
subst 874 870 768 920 922
* 119 789
= 750 924
spec 816 104 817
spec 925 760 926
subst 765 871 769 923 927
subst 765 769 758 869 928
* 5 56
= 248 930
spec 82 1 831
spec 931 5 932
subst 751 245 760 933 753
subst 749 761 758 929 934
subst 759 746 758 935 753
* 1 424
* 1 937
* 938 5
* 5 437
* 5 940
* 941 17
= 942 1
* 937 5
* 1 944
* 940 17
* 5 946
= 947 56
= 946 1
* 1 429
* 437 17
* 5 951
= 952 56
= 951 1
* 104 140
* 119 138
= 956 789
refl 955
law 958
subst 957 140 766 805 959
spec 925 5 926
subst 954 955 781 960 961
subst 954 781 756 822 962
refl 950
law 964
subst 953 429 756 963 965
* 940 1
* 5 750
= 967 968
spec 82 424 831
spec 969 5 970
subst 949 950 757 966 971
refl 945
law 973
subst 948 944 757 972 974
* 941 1
* 5 967
= 976 977
spec 82 937 831
spec 978 5 979
subst 943 945 758 975 980
= 744 892
= 743 1
* 720 720
* 827 827
= 985 1
* 104 720
* 1 987
* 119 827
* 5 989
= 990 56
= 989 1
* 720 104
spec 830 104 832
* 666 104
* 495 119
= 996 801
refl 995
law 998
subst 997 666 720 838 999
= 1 996
spec 845 104 846
subst 1001 995 987 1002 999
subst 992 995 993 1000 1003
subst 992 993 937 994 1004
refl 988
law 1006
subst 991 987 937 1005 1007
spec 830 720 832
subst 986 988 938 1008 1009
* 720 666
* 827 495
= 1012 828
refl 1011
law 1014
subst 1013 666 720 838 1015
* 1 495
= 743 1017
refl 667
law 1019
subst 1018 666 720 838 1020
subst 983 1011 984 1016 1021
subst 983 984 938 1010 1022
refl 668
law 1024
subst 982 667 938 1023 1025
subst 745 939 758 981 1026
subst 745 758 746 936 1027
subst 745 746 119 755 1028
mp 669 284 1029
mp 255 1030 284
intro 1031
mp 671 742 1032
intro 1033
mp 674 679 1034
intro 1035
mp 677 678 1036
intro 1037
mp 660 661 1038
intro 1039
intro 1040
mp 255 284 284
intro 1042
intro 1043
mp 257 284 1044
intro 1045
dne 1046
mp 255 1041 1047
intro 1048
mp 246 284 284
intro 1050
intro 1051
mp 257 284 1052
intro 1053
dne 1054
mp 246 1049 1055
intro 1056
mp 258 284 284
intro 1058
intro 1059
mp 260 284 1060
intro 1061
dne 1062
mp 258 1057 1063
intro 1064
mp 231 284 284
intro 1066
intro 1067
mp 260 284 1068
intro 1069
dne 1070
mp 231 1065 1071
intro 1072
mp 261 284 284
intro 1074
intro 1075
mp 263 284 1076
intro 1077
dne 1078
mp 261 1073 1079
intro 1080
intro 679
intro 1082
mp 263 284 1083
intro 1084
dne 1085
mp 209 1081 1086
intro 1087
mp 264 1088 284
mp 636 284 1089
intro 1090
gen 1091
mp 266 284 1092
intro 1093
dne 1094
mp 620 284 1095
intro 1096
gen 1097
mp 269 604 1098
intro 1099
dne 1100
intro 1101
mp 184 1102 593
intro 1103
mp 398 1104 559
intro 1105
= 0 17
imp 231 526
spec 181 0 284
spec 1108 17 1109
mp 640 1110 284
= 1 104
refl 17
law 1113
subst 1112 17 0 284 1114
mp 1107 1111 1115
intro 1116
mp 396 1106 1117
mp 394 284 1118
intro 1119
gen 1120
mp 335 284 1121
intro 1122
dne 1123
intro 1124
mp 340 284 284
intro 1126
intro 1127
mp 342 284 1128
intro 1129
dne 1130
mp 340 1125 1131
intro 1132
intro 352
intro 1134
mp 342 284 1135
intro 1136
dne 1137
mp 336 1133 1138
intro 1139
mp 343 1140 284
mp 379 284 1141
intro 1142
gen 1143
mp 345 364 1144
intro 1145
dne 1146
mp 270 284 1147
intro 1148
= 245 5
imp 1150 256
imp 1151 86
imp 1152 86
imp 231 1153
imp 1154 86
imp 1155 86
imp 209 1156
imp 1157 86
imp 1158 86
all 1159
imp 1160 86
spec 268 1 284
* 472 1
= 1163 1
imp 1164 339
imp 1165 86
imp 1166 86
imp 477 1167
imp 1168 86
imp 1169 86
imp 231 1170
imp 1171 86
spec 1159 51 284
mp 477 284 575
* 472 5
= 1175 1
= 1175 61
refl 1163
law 1178
subst 1177 472 51 473 1179
subst 1176 52 1 409 1180
mp 1164 284 1181
mp 338 1182 284
intro 1183
mp 1166 1174 1184
intro 1185
mp 1169 1066 1186
intro 1187
mp 1172 1173 1188
intro 1189
mp 1161 1162 1190
intro 1191
mp 270 284 1192
intro 1193
mp 339 1149 1194
intro 1195
dne 1196
intro 1197
intro 1198
= 25 104
imp 1200 86
all 1201
imp 1202 86
= 161 104
imp 1204 86
all 1205
imp 1206 86
imp 113 178
imp 1207 1208
spec 320 5 321
spec 1209 17 1210
mp 243 1211 284
= 161 308
imp 1213 86
all 1214
imp 1215 86
= 309 6
imp 1217 86
all 1218
imp 1219 86
imp 1220 113
spec 197 5 284
spec 1221 17 1222
mp 1216 1223 284
mp 1203 1212 1224
mp 402 408 1225
intro 1226
gen 1227
mp 273 1199 1228
intro 1229
gen 1230
intro 1231
gen 1232
mp 293 332 1233
mp 274 290 1234
intro 1235
+ 472 1
= 1237 66
imp 1238 86
all 1239
imp 1240 86
= 205 472
imp 1242 86
all 1243
imp 1244 86
= 1237 5
imp 1246 86
all 1247
imp 1248 86
imp 1249 231
imp 1245 1250
imp 100 231
imp 209 1252
all 1253
spec 117 51 284
spec 1254 472 1255
spec 1251 56 1256
= 51 472
imp 509 231
spec 102 51 284
spec 1259 472 1260
= 1 472
refl 472
law 1263
subst 1262 472 51 473 1264
mp 1258 1261 1265
mp 1245 1257 1266
= 1237 140
imp 1268 86
all 1269
imp 1270 86
imp 231 1271
imp 640 1272
+ 410 1
= 1274 495
imp 1275 86
all 1276
imp 1277 86
imp 100 1278
imp 683 1279
all 1280
= 1274 140
imp 1282 86
all 1283
imp 1284 86
imp 100 1285
imp 640 1286
all 1287
all 1288
spec 149 51 284
spec 1289 5 1290
spec 1281 51 1291
spec 1273 1 1292
mp 209 1293 284
mp 231 1294 284
mp 1241 1267 1295
intro 1296
intro 1297
gen 1298
gen 1299
mp 239 1236 1300
intro 1301
imp 94 226
spec 167 0 284
spec 1303 1 1304
mp 94 1305 325
gen 1306
mp 227 1302 1307
intro 1308
* 199 17
+ 1310 1
= 1311 140
imp 1312 86
all 1313
imp 1314 86
= 211 1310
imp 1316 86
all 1317
imp 1318 86
* 605 104
s 1320
+ 1321 1
s 605
* 1323 104
= 1322 1324
imp 1325 86
all 1326
imp 1327 86
+ 1324 1
= 1329 5
imp 1330 86
all 1331
imp 1332 86
= 1322 5
imp 1334 86
all 1335
imp 1336 86
imp 1333 1337
imp 1328 1338
* 621 119
s 1340
+ 1341 1
= 1342 17
imp 1343 86
all 1344
imp 1345 86
= 1342 5
imp 1347 86
all 1348
imp 1349 86
imp 100 1350
imp 1346 1351
all 1352
* 308 5
s 140
spec 117 1355 284
spec 1353 1354 1356
spec 1339 67 1357
+ 138 51
+ 1359 1
= 1360 1310
imp 1361 86
all 1362
imp 1363 86
= 211 1359
imp 1365 86
all 1366
imp 1367 86
+ 1320 51
= 1322 1369
imp 1370 86
all 1371
imp 1372 86
+ 1369 1
= 1374 5
imp 1375 86
all 1376
imp 1377 86
imp 1378 1337
imp 1373 1379
+ 140 51
spec 1353 1381 1356
spec 1380 1354 1382
= 1355 1381
= 210 1
imp 1385 1337
spec 102 1355 284
spec 1386 1381 1387
+ 51 766
= 1 1359
= 1359 1
+ 766 51
+ 770 1
+ 1 770
= 1393 1394
spec 15 766 284
spec 1395 51 1396
+ 1 51
= 1359 1398
refl 1381
law 1400
subst 1399 140 766 805 1401
subst 1391 1392 1389 1397 1402
subst 1390 1381 1389 1403 1401
s 766
+ 770 51
= 1 1406
= 1406 1
+ 766 0
s 1409
+ 770 0
s 1411
= 1412 185
add0 766
law 1414
refl 1410
law 1416
subst 1413 1409 766 1415 1417
addS 766 0
law 1419
subst 1408 1410 1405 1418 1420
refl 1392
law 1422
subst 1407 1392 1405 1421 1423
= 210 185
refl 1355
law 1426
subst 1425 140 766 805 1427
subst 1385 1405 1392 1424 1428
subst 1385 1392 1389 1397 1429
subst 1385 1389 1381 1404 1430
mp 1384 1388 1431
mp 1368 1383 1432
+ 138 17
+ 1434 1
= 1435 1310
imp 1436 86
all 1437
imp 1438 86
= 1360 1434
imp 1440 86
all 1441
imp 1442 86
+ 1320 104
= 1374 1444
imp 1445 86
all 1446
imp 1447 86
+ 1444 1
= 1449 5
imp 1450 86
all 1451
imp 1452 86
imp 1453 1378
imp 1448 1454
+ 1340 51
+ 1456 1
= 1457 17
imp 1458 86
all 1459
imp 1460 86
= 1457 5
imp 1462 86
all 1463
imp 1464 86
imp 100 1465
imp 1461 1466
all 1467
+ 140 5
spec 117 1381 284
spec 1468 1469 1470
spec 1455 1354 1471
= 139 138
imp 1473 86
all 1474
imp 1475 86
+ 1320 1
= 1477 1320
imp 1478 86
all 1479
imp 1480 86
+ 1320 5
= 1374 1482
imp 1483 86
all 1484
imp 1485 86
imp 231 1486
imp 1481 1487
+ 1340 1
= 1489 1340
imp 1490 86
all 1491
imp 1492 86
+ 1340 17
+ 1494 1
+ 1340 5
= 1495 1496
imp 1497 86
all 1498
imp 1499 86
imp 100 1500
imp 1493 1501
all 1502
v n7
* 1504 605
+ 1505 1
= 1506 104
imp 1507 86
all 1508
imp 1509 86
+ 1505 17
+ 1511 1
= 1512 127
imp 1513 86
all 1514
imp 1515 86
imp 100 1516
imp 1510 1517
all 1518
all 1519
spec 136 140 284
spec 1520 140 1521
spec 1503 51 1522
spec 1488 5 1523
spec 89 140 284
mp 1476 1524 1525
mp 209 1526 284
mp 1443 1472 1527
= 1469 1354
= 1434 1
imp 1530 1453
spec 102 1469 284
spec 1531 1354 1532
+ 5 766
= 1 1310
= 1310 1
+ 51 104
* 1537 5
+ 51 119
* 1539 17
= 1540 1
* 51 5
+ 1542 140
+ 410 138
= 1544 1
+ 5 140
+ 17 138
= 1547 25
refl 1546
law 1549
subst 1548 140 766 805 1550
+ 1 138
= 1544 1552
spec 53 5 284
refl 1543
law 1555
subst 1553 1542 5 1554 1556
subst 1545 1546 1534 1551 1557
* 1539 1
+ 52 789
= 1559 1560
+ 51 5
* 1562 1
+ 52 56
= 1563 1564
all 1565
spec 77 51 284
spec 1566 104 1567
spec 1561 5 1568
subst 1541 1543 1534 1558 1569
= 1310 892
= 199 1
+ 104 51
+ 1 119
= 120 1574
spec 15 104 284
spec 1575 51 1576
+ 119 51
= 1 1578
= 1578 1
+ 104 0
s 1581
+ 119 0
s 1583
= 1584 185
add0 104
law 1586
refl 1582
law 1588
subst 1585 1581 104 1587 1589
addS 104 0
law 1591
subst 1580 1582 308 1590 1592
refl 1573
law 1594
subst 1579 1573 308 1593 1595
subst 1572 1573 1537 1577 1596
refl 1354
law 1598
subst 1571 308 1537 1597 1599
subst 1536 1538 1534 1570 1600
subst 1535 1354 1534 1601 1599
+ 766 5
spec 1395 5 1396
= 1434 42
refl 1469
law 1606
subst 1605 140 766 805 1607
subst 1530 1603 1534 1604 1608
subst 1530 1534 1354 1602 1609
mp 1529 1533 1610
mp 1439 1528 1611
mp 1364 1433 1612
mp 1319 1358 1613
+ 1323 1
= 1615 119
imp 1616 86
all 1617
imp 1618 86
= 1329 495
imp 1620 86
all 1621
imp 1622 86
imp 113 1623
imp 1619 1624
s 621
+ 1626 1
= 1627 605
imp 1628 86
all 1629
imp 1630 86
* 1626 17
+ 1632 1
= 1633 688
imp 1634 86
all 1635
imp 1636 86
imp 100 1637
imp 1631 1638
all 1639
s 1504
+ 1641 1
= 1642 104
imp 1643 86
all 1644
imp 1645 86
* 1641 17
+ 1647 1
= 1648 140
imp 1649 86
all 1650
imp 1651 86
imp 100 1652
imp 1646 1653
all 1654
all 1655
spec 149 308 284
spec 1656 17 1657
spec 1640 5 1658
spec 1625 1 1659
mp 204 1660 284
mp 100 1661 284
mp 1315 1614 1662
intro 1663
intro 1664
intro 1665
gen 1666
gen 1667
gen 1668
gen 1669
mp 222 1309 1670
intro 1671
+ 17 51
+ 1673 1
+ 5 51
= 1674 1675
imp 1676 86
all 1677
imp 1678 86
+ 119 5
+ 1680 1
= 1681 18
imp 1682 86
all 1683
imp 1684 86
= 120 17
imp 1686 86
all 1687
imp 1688 86
imp 1685 1689
all 1690
spec 158 5 284
spec 1691 1 1692
spec 156 51 1693
= 161 1675
imp 1695 86
all 1696
imp 1697 86
= 1674 160
imp 1699 86
all 1700
imp 1701 86
+ 1573 1
= 1703 308
imp 1704 86
all 1705
imp 1706 86
= 1703 5
imp 1708 86
all 1709
imp 1710 86
imp 317 1711
imp 1707 1712
+ 1578 1
= 1714 17
imp 1715 86
all 1716
imp 1717 86
= 1714 5
imp 1719 86
all 1720
imp 1721 86
imp 100 1722
imp 1718 1723
all 1724
spec 117 1675 284
spec 1725 6 1726
spec 1713 1398 1727
= 1675 6
= 1673 1
imp 1730 1711
spec 102 1675 284
spec 1731 6 1732
= 1 160
= 160 1
= 25 42
spec 15 5 284
spec 1736 51 1737
= 1 1673
+ 5 0
s 1740
+ 17 0
s 1742
= 1743 185
add0 5
law 1745
refl 1741
law 1747
subst 1744 1740 5 1746 1748
addS 5 0
law 1750
subst 1730 1741 6 1749 1751
refl 1675
law 1753
subst 1739 1675 6 1752 1754
subst 1735 1675 1562 1738 1755
refl 6
law 1757
subst 1734 6 1562 1756 1758
subst 1730 1562 6 1759 1738
mp 1729 1733 1760
mp 1702 1728 1761
= 7 1675
imp 1763 86
all 1764
imp 1765 86
= 309 160
imp 1767 86
all 1768
imp 1769 86
imp 178 317
imp 1770 1771
= 200 17
imp 1773 86
all 1774
imp 1775 86
= 200 5
imp 1777 86
all 1778
imp 1779 86
imp 100 1780
imp 1776 1781
all 1782
spec 117 6 284
spec 1783 185 1784
spec 1772 1398 1785
mp 165 1786 284
= 185 1398
= 6 1
imp 1789 178
spec 102 185 284
spec 1790 1398 1791
= 1 1675
spec 15 1 284
spec 14 51 1794
refl 1398
law 1796
subst 1793 1398 205 1795 1797
= 1675 1
+ 1 0
s 1800
= 1741 185
add0 1
law 1803
refl 1801
law 1805
subst 1802 1800 1 1804 1806
addS 1 0
law 1808
subst 1799 1801 185 1807 1809
subst 1793 1398 185 1810 1797
subst 1789 1398 205 1795 1811
subst 1789 205 1398 1798 1812
mp 1788 1792 1813
mp 1766 1787 1814
mp 1698 1762 1815
mp 1679 1694 1816
intro 1817
gen 1818
gen 1819
mp 198 1672 1820
intro 1821
spec 190 1 284
mp 184 1823 284
spec 202 1 284
+ 199 5
= 1826 1
= 1 125
refl 127
law 1829
subst 1828 127 17 284 1830
subst 1112 17 127 1831 1114
= 1826 120
subst 535 5 185 284 537
+ 1 104
+ 51 1835
+ 104 185
+ 119 6
= 1 1838
= 1838 1
+ 104 205
+ 119 1562
= 1842 1
+ 51 105
+ 51 1680
= 1845 205
spec 1575 1 1576
refl 1844
law 1848
subst 1846 105 1835 1847 1849
+ 119 205
+ 51 120
= 1851 1852
+ 605 8
+ 605 1
+ 5 1855
= 1854 1856
all 1857
spec 34 104 284
spec 1858 51 1859
spec 1853 1 1860
subst 1843 1844 1836 1850 1861
= 1838 120
refl 1837
law 1864
subst 1863 185 205 1812 1865
subst 1840 1841 1836 1862 1866
subst 1839 1837 1836 1867 1865
+ 1537 1
+ 1539 5
= 1870 1
+ 1539 1
= 1872 1852
+ 1562 1
+ 51 8
= 1874 1875
all 1876
spec 23 51 284
spec 1877 104 1878
spec 1873 1 1879
subst 1871 1844 1836 1850 1880
= 1826 13
refl 309
law 1883
subst 1882 308 1537 1597 1884
subst 1827 1869 1836 1881 1885
subst 1827 1836 1837 1868 1886
subst 1833 185 5 1834 1887
subst 1827 127 17 1832 1888
mp 310 1825 1889
intro 1890
mp 204 284 1891
intro 1892
gen 1893
mp 188 1824 1894
intro 1895
dne 1896
mp 313 284 1897
intro 1898
= 104 105
= 1 1581
add0 17
law 1902
refl 1742
law 1904
subst 1901 1742 17 1903 1905
subst 1900 0 1 587 1906
subst 533 25 5 284 1907
mp 37 284 1908
intro 1909
dne 1910
mp 313 284 1911
intro 1912
mp 184 1899 1913
intro 1914
dne 1915
mp 313 284 1916
intro 1917
gen 1918
mp 99 284 1919
intro 1920
dne 1921
intro 1922
intro 1923
gen 1924
gen 1925
mp 195 1822 1926
intro 1927
= 185 0
imp 1929 86
= 6 185
imp 1931 86
all 1932
imp 1933 86
imp 1930 1934
imp 190 1935
all 1936
= 0 0
imp 1938 86
= 0 185
imp 1940 86
all 1941
imp 1942 86
imp 1939 1943
ind 190
mp 1938 284 561
intro 1946
dne 1947
intro 1948
mp 1944 1945 1949
= 185 185
spec 1932 1 284
refl 185
law 1953
mp 1951 1952 1954
intro 1955
intro 1956
intro 1957
gen 1958
mp 1937 1950 1959
mp 191 1928 1960
intro 1961
= 161 17
imp 1963 86
all 1964
imp 1965 86
spec 173 5 284
= 8 17
imp 1968 86
all 1969
imp 1970 86
spec 1783 1 1784
spec 319 5 1972
mp 178 1973 284
spec 102 1 284
spec 101 5 1975
subst 535 5 1 284 537
mp 584 1976 1977
mp 1971 1974 1978
mp 1966 1967 1979
intro 1980
intro 1981
gen 1982
gen 1983
mp 182 1962 1984
intro 1985
nz 1
law 1987
+ 5 185
= 1989 1740
+ 1 6
= 1991 1800
= 6 0
imp 1992 1993
+ 1 160
= 1995 13
= 160 5
imp 1996 1997
all 1998
spec 46 185 284
spec 1999 0 2000
spec 1994 5 2001
+ 17 6
= 2003 1
+ 160 5
= 2005 1
= 1 1742
refl 1740
law 2008
subst 2007 1740 5 1746 2009
subst 2006 5 1740 2010 284
+ 51 13
= 1 2005
+ 51 17
+ 2014 5
= 2015 1
+ 51 18
= 2017 205
spec 1736 1 1737
refl 1875
law 2020
subst 2018 8 13 2019 2021
+ 2014 1
+ 51 25
= 2023 2024
spec 1877 5 1878
spec 2025 1 2026
subst 2016 1875 2012 2022 2027
= 2005 13
refl 7
law 2030
subst 2029 6 1562 1756 2031
subst 2006 1874 2012 2028 2032
subst 2013 7 2012 2033 2031
+ 5 205
+ 17 1562
= 2036 1
+ 17 205
= 2038 2024
+ 104 8
+ 5 105
= 2040 2041
all 2042
spec 34 5 284
spec 2043 51 2044
spec 2039 1 2045
subst 2037 1875 2012 2022 2046
= 2003 25
refl 1989
law 2049
subst 2048 185 205 1812 2050
subst 2004 2035 2012 2047 2051
subst 2004 2012 7 2034 2052
subst 2004 7 1740 2011 2053
mp 1990 2002 2054
mp 1929 1988 2055
mp 86 284 2056
intro 2057
gen 2058
mp 171 284 2059
intro 2060
dne 2061
intro 2062
gen 2063
mp 174 1986 2064
intro 2065
spec 1768 1 284
+ 308 5
= 2068 185
= 1 127
refl 25
law 2071
subst 2070 25 5 284 2072
subst 535 5 25 2073 537
= 2068 1
+ 51 42
s 25
s 127
= 1 2078
= 2078 1
+ 42 51
+ 5 104
+ 2082 51
= 2083 1
+ 1 2014
= 2035 1875
spec 34 1 284
spec 33 51 2087
spec 2086 17 2088
+ 1 1673
+ 5 1573
= 2091 8
= 105 1835
spec 15 17 284
spec 2093 51 2094
refl 2090
law 2096
subst 2092 1673 2014 2095 2097
+ 2082 1
= 2099 2041
spec 23 1 284
spec 22 17 2101
spec 2100 51 2102
subst 2084 2090 2085 2098 2103
subst 2084 2085 2076 2089 2104
s 42
= 1 2083
+ 42 0
s 2108
+ 2082 0
s 2110
= 2111 185
add0 42
law 2113
refl 2109
law 2115
subst 2112 2108 42 2114 2116
addS 42 0
law 2118
subst 2084 2109 2106 2117 2119
refl 2081
law 2121
subst 2107 2081 2106 2120 2122
= 2078 185
spec 2093 1 2094
refl 2077
law 2126
subst 2124 25 42 2125 2127
subst 2080 2106 2081 2123 2128
subst 2080 2081 2076 2105 2129
subst 2079 2077 2076 2130 2127
+ 1537 5
= 2132 1
+ 51 127
= 2134 205
refl 2024
law 2136
subst 2135 25 42 2125 2137
= 1869 1844
spec 1877 17 1878
spec 2139 1 2140
subst 2133 2024 2076 2138 2141
= 2068 13
= 308 1
= 1 1573
= 1573 1
= 1582 185
refl 1743
law 2148
subst 2147 1742 17 1903 2149
addS 17 0
law 2151
subst 2146 1743 160 2150 2152
refl 1673
law 2154
subst 2145 1673 160 2153 2155
subst 2144 1673 2014 2095 2156
refl 161
law 2158
subst 2143 160 2014 2157 2159
subst 2075 2023 2076 2142 2160
subst 2075 2076 2077 2131 2161
subst 2069 25 5 2074 2162
mp 162 2067 2163
intro 2164
mp 1770 284 2165
intro 2166
gen 2167
mp 99 284 2168
intro 2169
dne 2170
intro 2171
gen 2172
gen 2173
mp 168 2066 2174
intro 2175
spec 122 1 284
+ 105 5
= 2178 18
= 1681 105
= 1680 104
imp 2180 2181
+ 605 17
+ 2183 1
= 2184 8
= 2183 5
imp 2185 2186
all 2187
spec 40 105 284
spec 2188 17 2189
spec 2182 5 2190
+ 1680 17
= 2192 1
+ 1 2082
+ 125 5
= 1 2195
= 2195 1
+ 17 119
+ 2198 5
= 2199 1
+ 5 1835
spec 2043 1 2044
spec 32 104 2202
+ 17 1680
= 2204 25
refl 2041
law 2206
subst 2205 105 1835 1847 2207
+ 2198 1
+ 17 120
= 2209 2210
= 151 2040
all 2212
spec 23 5 284
spec 2213 104 2214
spec 2211 1 2215
subst 2200 2041 2201 2208 2216
subst 2200 2201 2194 2203 2217
= 2195 13
spec 1575 5 1576
refl 151
law 2221
subst 2219 127 2082 2220 2222
subst 2197 2099 2194 2218 2223
subst 2196 151 2194 2224 2222
+ 1835 5
+ 5 119
+ 2227 17
= 2228 1
+ 1 127
+ 5 125
= 2231 8
refl 2230
law 2233
subst 2232 127 2082 2220 2234
+ 2227 1
+ 5 120
= 2236 2237
spec 22 104 2101
spec 2238 5 2239
subst 2229 2230 2194 2235 2240
= 2192 42
refl 2178
law 2243
subst 2242 105 1835 1847 2244
subst 2193 2226 2194 2241 2245
subst 2193 2194 151 2225 2246
subst 2193 151 18 284 2247
mp 2179 2191 2248
mp 106 2177 2249
intro 2250
mp 124 284 2251
intro 2252
gen 2253
mp 154 284 2254
intro 2255
dne 2256
intro 2257
gen 2258
gen 2259
gen 2260
mp 159 2176 2261
intro 2262
= 1477 138
imp 2264 86
all 2265
imp 2266 86
= 1489 1320
imp 2268 86
all 2269
imp 2270 86
+ 766 789
+ 1320 2272
= 2273 138
spec 2269 2272 284
+ 770 61
+ 1340 2276
= 2277 720
+ 605 5
= 1 605
+ 621 17
= 1 2281
refl 2279
law 2283
subst 2282 2279 119 284 2284
refl 119
law 2286
subst 2280 119 2279 2285 2287
* 2281 5
+ 770 2289
+ 1340 2290
* 2281 1
= 2291 2292
= 1 1680
refl 105
law 2295
subst 2294 105 17 284 2296
subst 1112 17 105 2297 1114
= 2291 1
* 1 605
* 104 605
+ 766 2301
+ 2300 2302
+ 61 2303
* 2279 105
* 2281 1680
= 1 2306
= 2306 1
+ 5 605
* 2309 1835
+ 17 621
* 2311 2227
= 2312 1
+ 61 766
+ 2300 2301
+ 2314 2315
+ 762 770
* 5 621
* 119 621
+ 2318 2319
+ 2317 2320
= 2321 1
+ 766 2315
+ 61 2323
+ 770 2320
+ 762 2325
+ 762 1
= 2326 2327
+ 2318 1
+ 770 2329
+ 2318 1393
= 2330 2331
+ 2301 8
+ 2301 1
+ 5 2334
= 2333 2335
all 2336
spec 34 766 284
spec 2337 2300 2338
spec 2332 2301 2339
refl 2324
law 2341
subst 2328 2323 2303 2340 2342
+ 2317 1
+ 762 1393
= 2344 2345
* 17 104
+ 2347 5
+ 2348 1
+ 2347 8
= 2349 2350
all 2351
spec 23 61 284
spec 2352 766 2353
spec 2346 2315 2354
subst 2322 2324 2304 2343 2355
* 5 1835
* 605 1835
+ 2357 2358
* 17 2227
* 621 2227
+ 2360 2361
= 2362 1
+ 2314 2358
+ 2317 2361
= 2365 2344
= 2361 1
* 605 1
+ 2368 1320
* 621 5
+ 2370 1340
= 2371 1
+ 2300 1320
+ 2318 1340
= 2374 2329
* 621 1
* 1 621
= 2376 2377
spec 63 605 284
spec 2378 104 2379
refl 2373
law 2381
subst 2375 1320 2301 2380 2382
+ 1 1340
= 2371 2384
spec 2378 1 2379
refl 2369
law 2387
subst 2385 2368 2300 2386 2388
subst 2372 2373 2315 2383 2389
* 621 8
+ 2370 2376
= 2391 2392
* 1504 8
* 1504 5
* 1504 1
+ 2395 2396
= 2394 2397
all 2398
spec 71 605 284
spec 2399 1 2400
spec 2393 104 2401
subst 2367 2369 2315 2390 2402
refl 2364
law 2404
subst 2366 2358 2315 2403 2405
+ 1 2361
= 2362 2407
= 2360 1
+ 56 766
+ 66 770
= 2411 1394
= 67 892
spec 63 5 284
spec 2413 1 2414
refl 2410
law 2416
subst 2412 56 61 2415 2417
* 104 8
+ 140 666
= 2419 2420
all 2421
spec 71 5 284
spec 2422 1 2423
spec 69 104 2424
subst 2409 2410 2314 2418 2425
refl 2359
law 2427
subst 2408 2357 2314 2426 2428
subst 2363 2364 2316 2406 2429
* 2311 1
+ 67 2376
= 2431 2432
* 127 1
+ 666 56
= 2434 2435
all 2436
spec 77 5 284
spec 2437 605 2438
spec 2433 1835 2439
subst 2313 2359 2316 2430 2440
subst 2313 2316 2304 2356 2441
* 2309 105
* 2311 1680
= 2444 2431
refl 2443
law 2446
subst 2445 105 1835 1847 2447
* 1 1680
= 2306 2449
+ 621 1
+ 1 621
= 2451 2452
spec 15 605 284
spec 2453 5 2454
refl 2305
law 2456
subst 2450 2279 2309 2455 2457
subst 2308 2443 2310 2448 2458
subst 2308 2310 2304 2442 2459
subst 2307 2305 2304 2460 2457
+ 2300 766
+ 61 2462
+ 2301 2463
+ 2318 770
+ 762 2465
+ 2319 2466
= 2467 1
+ 2301 2462
+ 61 2469
+ 2319 2465
+ 762 2471
= 2472 2327
= 2471 1
+ 2301 766
+ 2300 2475
+ 2319 770
+ 2318 2477
= 2478 2329
+ 2319 1
+ 1 2319
= 2480 2481
spec 15 2301 284
spec 2482 766 2483
refl 2476
law 2485
subst 2479 2475 2302 2484 2486
+ 2319 2329
+ 2318 2480
= 2488 2489
* 605 1504
+ 2491 8
+ 2491 1
+ 5 2493
= 2492 2494
all 2495
spec 34 2301 284
spec 2496 2300 2497
spec 2490 766 2498
subst 2474 2476 2303 2487 2499
refl 2470
law 2501
subst 2473 2469 2303 2500 2502
+ 2319 2327
+ 762 2480
= 2504 2505
spec 2496 61 2497
spec 2506 2462 2507
subst 2468 2470 2304 2503 2508
* 2279 1
+ 766 2510
+ 2301 2511
+ 2319 2290
= 2513 2480
= 2290 1
+ 61 2300
+ 766 2516
+ 762 2318
+ 770 2518
= 2519 1
+ 766 2300
+ 61 2521
+ 770 2318
+ 762 2523
= 2524 2327
spec 1395 2300 1396
refl 2522
law 2527
subst 2525 2521 2462 2526 2528
+ 770 2327
= 2530 2345
spec 2337 61 2338
spec 2531 2300 2532
subst 2520 2522 2463 2529 2533
= 2290 1393
= 2289 1
* 2309 1
* 2311 5
= 2538 1
+ 56 2368
+ 66 2370
= 2541 1
+ 61 2368
+ 762 2370
= 2544 2327
refl 2543
law 2546
subst 2545 2368 2300 2386 2547
+ 1 2370
= 2541 2549
refl 2540
law 2551
subst 2550 56 61 2415 2552
subst 2542 2543 2516 2548 2553
spec 2433 1 2439
subst 2539 2540 2516 2554 2555
= 2289 61
refl 2510
law 2558
subst 2557 2279 2309 2455 2559
subst 2536 2537 2516 2556 2560
refl 2511
law 2562
subst 2535 2510 2516 2561 2563
subst 2515 2517 2463 2534 2564
refl 2512
law 2566
subst 2514 2511 2463 2565 2567
+ 1 2290
= 2291 2569
+ 1320 2511
refl 2571
law 2572
subst 2570 1320 2301 2380 2573
subst 2299 2512 2464 2568 2574
subst 2299 2464 2304 2509 2575
subst 2299 2304 2305 2461 2576
subst 2293 105 17 2298 2577
subst 2278 2279 119 2288 2578
mp 2274 2275 2579
intro 2580
mp 2271 284 2581
intro 2582
gen 2583
mp 108 284 2584
intro 2585
dne 2586
mp 2267 284 2587
intro 2588
gen 2589
mp 123 284 2590
intro 2591
dne 2592
intro 2593
intro 2594
gen 2595
gen 2596
gen 2597
gen 2598
mp 150 2263 2599
intro 2600
+ 605 104
+ 2602 1
= 2603 125
imp 2604 86
all 2605
imp 2606 86
+ 621 119
+ 2608 1
= 2609 2602
imp 2610 86
all 2611
imp 2612 86
+ 2602 8
= 2614 125
spec 2611 8 284
+ 2608 18
= 2617 1835
+ 2281 1
= 2617 2619
= 2617 1
+ 104 605
+ 5 2622
+ 1 2623
+ 2279 105
+ 2281 1680
= 1 2626
= 2626 1
+ 2309 1835
+ 2311 2227
= 2630 1
+ 1 2622
+ 5 2632
spec 32 2622 2202
+ 605 1835
+ 5 2635
+ 621 2227
+ 17 2637
= 2638 25
= 2637 1
+ 1 2602
+ 5 2608
= 2642 8
spec 2453 104 2454
refl 2641
law 2645
subst 2643 2602 2622 2644 2646
+ 621 8
+ 5 2451
= 2648 2649
+ 1504 8
+ 1504 1
+ 5 2652
= 2651 2653
all 2654
spec 34 605 284
spec 2655 1 2656
spec 2650 104 2657
subst 2640 2641 2632 2647 2658
refl 2636
law 2660
subst 2639 2635 2632 2659 2661
+ 2311 1
+ 17 2451
= 2663 2664
spec 2213 605 2214
spec 2665 1835 2666
subst 2631 2636 2633 2662 2667
subst 2631 2633 2624 2634 2668
+ 2309 105
+ 2311 1680
= 2671 2663
refl 2670
law 2673
subst 2672 105 1835 1847 2674
+ 1 1680
= 2626 2676
refl 2625
law 2678
subst 2677 2279 2309 2455 2679
subst 2628 2670 2629 2675 2680
subst 2628 2629 2624 2669 2681
subst 2627 2625 2624 2682 2679
+ 2622 13
+ 119 621
+ 5 17
+ 2685 2686
= 2687 1
+ 1 2309
+ 104 2689
+ 5 2311
+ 119 2691
= 2692 1
+ 104 2309
+ 1 2694
+ 119 2311
+ 5 2696
= 2697 8
+ 119 25
= 2699 2210
spec 1858 5 1859
spec 2700 605 2701
refl 2695
law 2703
subst 2698 2694 2623 2702 2704
+ 119 8
= 2706 2237
spec 1858 1 1859
spec 2707 2309 2708
subst 2693 2695 2624 2705 2709
+ 605 13
+ 104 2711
+ 621 2686
+ 119 2713
= 2714 120
= 2713 1
+ 1 2279
+ 5 2281
= 2718 8
refl 2717
law 2720
subst 2719 2279 2309 2455 2721
spec 2650 5 2657
subst 2716 2717 2689 2722 2723
refl 2712
law 2725
subst 2715 2711 2689 2724 2726
+ 2685 1
+ 119 2451
= 2728 2729
+ 2279 1
= 2731 1854
all 2732
spec 23 104 284
spec 2733 605 2734
spec 2730 13 2735
subst 2688 2712 2690 2727 2736
subst 2688 2690 2624 2710 2737
+ 2622 8
+ 2685 18
= 2740 2728
refl 2739
law 2742
subst 2741 8 13 2019 2743
+ 1 18
= 2617 2745
refl 2614
law 2747
subst 2746 2602 2622 2644 2748
subst 2621 2739 2684 2744 2749
subst 2621 2684 2624 2738 2750
subst 2621 2624 2625 2683 2751
subst 2620 105 17 2298 2752
subst 2618 2279 119 2288 2753
mp 2615 2616 2754
intro 2755
mp 2613 284 2756
intro 2757
gen 2758
mp 108 284 2759
intro 2760
dne 2761
mp 2607 284 2762
intro 2763
gen 2764
mp 123 284 2765
intro 2766
dne 2767
intro 2768
intro 2769
gen 2770
gen 2771
gen 2772
gen 2773
mp 137 2601 2774
intro 2775
= 1855 104
imp 2777 86
all 2778
imp 2779 86
= 2706 17
spec 2778 8 284
+ 605 18
= 2783 1
= 2783 13
= 1 2183
refl 1680
law 2787
subst 2786 1680 104 284 2788
subst 712 104 1680 2789 714
+ 1 2227
+ 2183 5
= 1 2792
= 2792 1
+ 17 605
+ 2795 5
= 2796 1
+ 5 1574
spec 32 119 2202
+ 17 2279
= 2800 25
+ 1 605
= 1855 2802
spec 15 119 284
spec 2803 1 2804
refl 2237
law 2806
subst 2801 120 1574 2805 2807
+ 2795 1
+ 17 1855
= 2809 2810
spec 2213 119 2214
spec 2811 1 2812
subst 2797 2237 2798 2808 2813
subst 2797 2798 2791 2799 2814
= 2792 13
spec 2803 5 2804
refl 1681
law 2818
subst 2816 1680 2227 2817 2819
subst 2794 2236 2791 2815 2820
subst 2793 1681 2791 2821 2819
+ 119 13
+ 605 2686
= 2824 1
+ 5 2183
= 2826 8
refl 2676
law 2828
subst 2827 1680 2227 2817 2829
all 2650
spec 34 119 284
spec 2831 1 2832
spec 1857 5 2833
subst 2825 2676 2791 2830 2834
= 2783 1855
refl 2706
law 2837
subst 2836 8 13 2019 2838
subst 2784 2823 2791 2835 2839
subst 2784 2791 1681 2822 2840
subst 2785 1680 104 2790 2841
subst 2784 105 17 2298 2842
mp 2781 2782 2843
intro 2844
mp 2780 284 2845
intro 2846
gen 2847
mp 108 284 2848
intro 2849
dne 2850
mp 1689 284 2851
intro 2852
gen 2853
mp 108 284 2854
intro 2855
dne 2856
intro 2857
intro 2858
gen 2859
gen 2860
gen 2861
mp 118 2776 2862
intro 2863
= 1740 1
spec 98 0 284
= 1742 1
subst 2867 5 1 284 1746
mp 2865 2866 2868
intro 2869
intro 2870
gen 2871
gen 2872
mp 103 2864 2873
intro 2874
spec 92 1 284
spec 3 1 284
mp 3 2876 2877
intro 2878
gen 2879
mp 95 2875 2880
intro 2881
= 1800 1
spec 87 0 284
mp 2883 2884 1804
intro 2885
gen 2886
mp 90 2882 2887
intro 2888
* 66 185
* 5 185
* 17 2891
= 2890 2892
imp 81 2893
all 2894
* 56 0
* 1 0
* 5 2897
= 2896 2898
ind 81
* 66 0
= 2901 1
* 5 0
* 17 0
= 2904 67
= 1 2903
mul0 1
law 2907
refl 2897
law 2909
subst 2906 2897 0 2908 2910
refl 2903
law 2912
subst 2905 0 2897 2911 2913
= 1 2904
mul0 5
law 2916
subst 2915 2903 0 2917 2913
subst 525 2903 2898 2914 2918
mul0 56
law 2920
subst 2902 0 2898 2919 2921
mp 2899 2900 2922
* 104 17
* 2924 6
= 2925 1
+ 79 66
* 2924 5
+ 2928 2924
= 2929 1
+ 80 66
* 104 66
+ 2932 2924
= 2933 1
+ 56 5
* 17 2935
+ 66 17
* 104 2937
= 2938 666
* 17 6
= 1 2940
mulS 5 1
law 2942
refl 2891
law 2944
subst 2941 2891 2935 2943 2945
refl 2936
law 2947
subst 2939 2935 2891 2946 2948
= 1 2938
+ 66 1
* 104 2951
+ 2932 666
= 2952 2953
* 119 8
+ 495 789
= 2955 2956
all 2957
spec 71 17 284
spec 2958 56 2959
spec 2954 5 2960
subst 2950 2936 2931 2961 2948
subst 2934 2936 2892 2949 2962
+ 1 2924
= 2929 2964
refl 2927
law 2966
subst 2965 79 80 284 2967
subst 2930 2931 2892 2963 2968
mulS 66 1
law 2970
subst 2926 2927 2892 2969 2971
intro 2972
gen 2973
mp 2895 2923 2974
gen 2975
gen 2976
mp 84 2889 2977
intro 2978
+ 104 17
* 2980 5
= 2981 1
* 1 18
* 5 2980
= 2984 1
+ 892 61
+ 766 762
= 2987 1
+ 67 61
+ 140 762
+ 140 1
= 2990 2991
spec 63 1 284
spec 62 5 2993
refl 2989
law 2995
subst 2992 61 56 2994 2996
+ 1 762
= 2987 2998
spec 62 17 2993
refl 2986
law 3001
subst 2999 892 67 3000 3002
subst 2988 2989 74 2997 3003
* 5 105
+ 766 56
= 3005 3006
spec 71 1 284
spec 70 17 3008
spec 3007 5 3009
subst 2985 2986 74 3004 3010
* 2980 1
* 1 2980
= 3012 3013
spec 63 18 284
spec 3014 1 3015
subst 2982 2983 74 3011 3016
gen 3017
gen 3018
gen 3019
mp 78 2979 3020
intro 3021
* 17 1989
* 17 185
+ 66 3024
= 3023 3025
imp 69 3026
all 3027
* 5 1800
+ 56 2903
= 3029 3030
ind 69
* 17 1740
= 3033 1
= 66 1
+ 56 0
+ 66 0
= 3037 2951
refl 3036
law 3039
subst 3038 0 2903 2918 3040
= 1 3037
add0 56
law 3043
subst 3042 3036 56 3044 3040
subst 3035 3036 3030 3041 3045
= 3033 67
refl 3029
law 3048
subst 3047 1800 1 1804 3049
subst 3034 56 3030 3046 3050
mp 3031 3032 3051
* 104 2003
= 3053 1
* 17 9
s 18
* 104 3056
= 3057 1
+ 65 17
* 104 18
+ 3060 104
= 3061 1
+ 68 17
+ 2924 140
+ 3064 104
= 3065 1
+ 67 17
+ 66 3067
+ 140 104
+ 2924 3069
+ 2924 1
= 3070 3071
* 104 6
= 1 3073
mulS 17 1
law 3075
refl 3024
law 3077
subst 3074 3024 3067 3076 3078
refl 3068
law 3080
subst 3072 3067 3024 3079 3081
+ 3064 1
+ 2924 2991
= 3083 3084
* 119 104
+ 3086 5
+ 3087 1
+ 3086 8
= 3088 3089
all 3090
spec 23 66 284
spec 3091 67 3092
spec 3085 17 3093
subst 3066 3068 3025 3082 3094
= 3061 1835
refl 3059
law 3097
subst 3096 65 68 284 3098
subst 3062 3063 3025 3095 3099
mulS 17 8
law 3101
subst 3058 3059 3025 3100 3102
= 3053 666
addS 5 1
law 3105
refl 3023
law 3107
subst 3104 1989 9 3106 3108
subst 3054 3055 3025 3103 3109
intro 3110
gen 3111
mp 3028 3052 3112
gen 3113
gen 3114
mp 72 3022 3115
intro 3116
* 185 5
= 2891 3118
imp 62 3119
all 3120
= 2897 48
ind 62
= 2903 1
* 0 5
= 1 3125
refl 48
law 3127
subst 3126 48 0 542 3128
subst 3124 0 48 3129 2908
mp 3122 3123 3130
= 2940 1
= 2937 1
+ 61 5
* 6 17
= 1 3135
spec 59 1 284
spec 58 5 3137
refl 3118
law 3139
subst 3136 3118 3134 3138 3140
= 2937 42
refl 2935
law 3143
subst 3142 56 61 284 3144
subst 3133 3134 3118 3141 3145
subst 3132 2935 3118 3146 2943
intro 3147
gen 3148
mp 3121 3131 3149
gen 3150
mp 64 3117 3151
intro 3152
* 6 185
+ 2891 185
= 3154 3155
imp 58 3156
all 3157
* 185 0
+ 2897 0
= 3159 3160
ind 58
* 6 0
= 3163 1
+ 2903 0
= 1 3165
add0 2897
law 3167
refl 3160
law 3169
subst 3166 3160 2897 3168 3170
subst 525 2897 3160 3171 2911
mul0 185
law 3173
subst 3164 0 3160 3172 3174
mp 3161 3162 3175
* 160 6
= 3177 1
+ 55 6
* 160 5
+ 3180 160
= 3181 1
+ 57 6
+ 66 5
+ 3184 160
= 3185 1
+ 57 5
s 3187
+ 3184 17
s 3189
= 3190 1
+ 2935 1
s 3192
+ 2937 5
s 3194
= 3195 1
+ 2935 185
+ 2937 6
= 3198 1991
refl 3197
law 3200
subst 3199 2935 2891 2946 3201
= 1 3198
addS 2935 1
law 3204
subst 3203 3197 3193 3205 3201
subst 3196 3197 3155 3202 3206
= 3190 185
+ 3184 1
+ 2951 5
= 3209 3210
+ 2924 5
+ 3212 1
+ 3071 5
= 3213 3214
all 3215
spec 29 56 284
spec 3216 1 3217
spec 3211 5 3218
refl 3188
law 3220
subst 3208 3187 3192 3219 3221
subst 3191 3193 3155 3207 3222
addS 57 5
law 3224
subst 3186 3188 3155 3223 3225
= 3181 1995
refl 3179
law 3228
subst 3227 55 57 284 3229
subst 3182 3183 3155 3226 3230
mulS 6 1
law 3232
subst 3178 3179 3155 3231 3233
intro 3234
gen 3235
mp 3158 3176 3236
gen 3237
mp 60 3153 3238
intro 3239
* 51 185
= 3241 185
imp 53 3242
all 3243
* 51 0
= 3245 0
ind 53
mul0 51
law 3248
mp 3246 3247 3249
* 51 6
= 3251 1
+ 52 51
+ 1542 51
= 3254 1
+ 52 0
s 3256
+ 1542 0
s 3258
= 3259 1
s 52
s 1542
= 3262 185
refl 3261
law 3264
subst 3263 52 1 284 3265
= 3259 185
add0 52
law 3268
refl 3257
law 3270
subst 3267 3256 52 3269 3271
subst 3260 3261 185 3266 3272
addS 52 0
law 3274
subst 3255 3257 185 3273 3275
mulS 51 1
law 3277
subst 3252 3253 185 3276 3278
intro 3279
gen 3280
mp 3244 3250 3281
mp 54 3240 3282
intro 3283
* 0 185
= 3285 0
imp 49 3286
all 3287
= 539 0
ind 49
mp 3289 3290 545
* 0 6
= 3292 1
+ 48 0
+ 3125 0
= 3295 1
add0 48
law 3297
subst 3296 48 0 284 3298
mulS 0 1
law 3300
subst 3293 3294 0 3299 3301
intro 3302
gen 3303
mp 3288 3291 3304
mp 50 3284 3305
intro 3306
= 105 25
= 104 17
imp 3308 3309
= 120 8
= 119 5
imp 3311 3312
all 3313
spec 40 17 284
spec 3314 5 3315
spec 3310 1 3316
= 127 1
= 2082 1
spec 14 5 1794
subst 3319 13 8 3320 284
subst 3318 42 8 3321 2125
mp 36 3317 3322
intro 3323
gen 3324
gen 3325
gen 3326
mp 47 3307 3327
intro 3328
+ 17 185
= 3330 1989
imp 3331 37
imp 38 3332
all 3333
= 1740 1800
imp 3335 96
ind 38
= 17 1
subst 2867 1800 1 1804 284
subst 3338 1740 1 3339 2010
intro 3340
mp 3336 3337 3341
= 2077 9
inj 25 8
law 3344
+ 104 6
= 3346 1
subst 3347 1989 9 3106 284
= 1 3346
addS 17 1
law 3350
refl 3330
law 3352
subst 3349 3330 2077 3351 3353
subst 2080 3330 9 3348 3354
mp 3343 3345 3355
mp 36 284 3356
intro 3357
intro 3358
gen 3359
mp 3334 3342 3360
gen 3361
gen 3362
mp 41 3329 3363
intro 3364
+ 104 18
= 3366 1
+ 2980 5
= 3368 1
+ 2686 1
+ 17 104
+ 3371 1
+ 17 105
= 3372 3373
spec 2213 17 2214
spec 3374 1 3375
= 3368 13
spec 2093 5 2094
refl 19
law 3379
subst 3377 18 2686 3378 3380
subst 3369 3370 31 3376 3381
= 1 3368
+ 2980 1
+ 104 25
= 3384 3385
= 1681 2706
all 3387
spec 23 17 284
spec 3388 5 3389
spec 3386 1 3390
subst 3383 19 20 3391 3380
subst 3367 19 31 3382 3392
gen 3393
gen 3394
gen 3395
mp 35 3365 3396
intro 3397
+ 17 13
+ 127 17
= 1 3400
spec 3388 1 3389
spec 2212 5 3402
refl 26
law 3404
subst 3401 26 3399 3403 3405
= 3366 105
refl 20
law 3408
subst 3407 8 13 2019 3409
subst 3367 3399 26 3406 3410
subst 3369 20 26 3411 3391
gen 3412
gen 3413
gen 3414
mp 30 3398 3415
intro 3416
+ 18 185
+ 17 1989
= 3418 3419
imp 21 3420
all 3421
+ 8 0
+ 5 1800
= 3423 3424
ind 21
+ 18 0
= 3427 1
= 18 25
= 1 1740
refl 1800
law 3431
subst 3430 1800 1 1804 3432
refl 8
law 3434
subst 3429 1 1800 3433 3435
add0 8
law 3437
subst 3428 8 3424 3436 3438
mp 3425 3426 3439
+ 2980 6
= 3441 1
s 19
s 3368
= 3444 1
s 20
s 3366
= 3447 1
+ 17 9
+ 104 3056
= 3450 105
= 1 2003
subst 3452 1989 9 3106 2050
refl 3449
law 3454
subst 3451 9 1989 3453 3455
= 1 3450
addS 17 8
law 3458
subst 3457 3449 3446 3459 3455
subst 3448 3449 3419 3456 3460
= 3444 185
refl 3443
law 3463
subst 3462 19 20 284 3464
subst 3445 3446 3419 3461 3465
addS 18 1
law 3467
subst 3442 3443 3419 3466 3468
intro 3469
gen 3470
mp 3422 3440 3471
gen 3472
gen 3473
mp 24 3417 3474
intro 3475
+ 185 5
= 1989 3477
imp 14 3478
all 3479
= 1800 2
ind 14
+ 0 5
= 1 3483
refl 2
law 3485
subst 3484 2 1 2877 3486
subst 2865 1 2 3487 1804
mp 3481 3482 3488
= 3056 1
s 13
+ 6 17
= 1 3492
spec 11 1 284
spec 10 5 3494
refl 3477
law 3496
subst 3493 3477 3491 3495 3497
= 3056 185
refl 9
law 3500
subst 3499 8 13 284 3501
subst 3490 3491 3477 3498 3502
subst 2004 9 3477 3503 3106
intro 3504
gen 3505
mp 3480 3489 3506
gen 3507
mp 16 3476 3508
intro 3509
+ 6 185
s 1989
= 3511 3512
imp 10 3513
all 3514
+ 185 0
= 3516 1801
ind 10
+ 6 0
= 3519 1
subst 1931 1 1800 3433 1954
add0 185
law 3522
subst 3520 185 1801 3521 3523
mp 3517 3518 3524
+ 160 6
= 3526 1
s 7
s 2005
= 3529 1
s 9
s 3056
= 3532 185
refl 3531
law 3534
subst 3533 9 1989 3453 3535
= 3529 185
refl 3528
law 3538
subst 3537 7 9 284 3539
subst 3530 3531 3512 3536 3540
addS 6 1
law 3542
subst 3527 3528 3512 3541 3543
intro 3544
gen 3545
mp 3515 3525 3546
gen 3547
mp 12 3510 3548
intro 3549
+ 0 185
= 3551 185
imp 3 3552
all 3553
+ 0 0
= 3555 0
ind 3
add0 0
law 3558
mp 3556 3557 3559
+ 0 6
= 3561 1
s 2
s 3483
= 3564 185
refl 3563
law 3566
subst 3565 2 1 284 3567
addS 0 1
law 3569
subst 3562 3563 185 3568 3570
intro 3571
gen 3572
mp 3554 3560 3573
mp 4 3550 3574"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((((((n2 * n2) * n1) = n0) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((n3 * n3) * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∃ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((((n2 * n2) * n1) = n0) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((n3 * n3) * n4) = n1)) → (n3 = (Nat.succ 0))))))))))) :=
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
