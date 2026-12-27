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
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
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
= 4 27
imp 28 7
all 29
imp 30 7
+ 13 3
= 32 1
imp 33 7
all 34
imp 35 7
= 11 0
imp 36 37
s 27
= 39 0
imp 40 37
* 1 11
s 42
= 4 43
imp 44 7
all 45
imp 46 7
* 3 43
+ 48 1
= 27 49
imp 50 7
all 51
imp 52 7
imp 53 7
imp 47 54
imp 55 7
+ 39 3
v n7
= 57 58
imp 59 7
all 60
imp 61 7
s 11
+ 63 3
* 39 5
s 65
= 64 66
imp 67 7
all 68
imp 69 7
* 3 66
+ 71 11
= 13 72
imp 73 7
all 74
imp 75 7
imp 76 7
imp 70 77
imp 78 7
v n9
* 11 80
s 81
+ 82 3
s 39
* 84 5
s 85
= 83 86
imp 87 7
all 88
imp 89 7
* 3 86
+ 91 81
= 13 92
imp 93 7
all 94
imp 95 7
imp 96 7
imp 90 97
imp 98 7
imp 79 99
imp 62 100
all 101
all 102
s 5
+ 104 3
v n5
s 106
* 107 11
s 108
= 105 109
imp 110 7
all 111
imp 112 7
* 3 109
+ 114 5
= 27 115
imp 116 7
all 117
imp 118 7
imp 119 7
imp 113 120
imp 121 7
imp 122 7
imp 103 123
imp 124 7
imp 125 7
imp 56 126
imp 127 7
imp 128 7
all 129
imp 130 7
imp 131 7
all 132
imp 133 7
* 3 11
= 135 104
imp 136 7
imp 134 137
imp 138 7
imp 139 7
all 140
imp 141 7
= 4 13
imp 143 7
all 144
imp 145 7
imp 40 7
* 13 3
= 148 11
imp 149 7
all 150
imp 151 7
imp 152 7
imp 147 153
imp 146 154
imp 155 7
imp 142 156
imp 157 7
imp 158 7
imp 41 159
imp 160 7
imp 161 7
imp 38 162
imp 163 7
imp 164 7
all 165
imp 166 7
imp 26 167
imp 26 7
= 3 0
imp 169 170
imp 171 7
imp 168 172
imp 173 7
= 64 27
imp 175 7
all 176
imp 177 7
imp 174 178
imp 31 179
imp 26 180
all 181
all 182
all 183"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
imp 186 89
imp 223 204
all 224
all 225
+ 51 1
= 227 6
imp 228 89
all 229
imp 230 89
all 231
s 112
= 7 233
imp 234 89
all 235
imp 236 89
* 233 1
+ 238 5
= 239 17
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
imp 246 89
all 247
imp 248 89
all 249
all 250
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 253 1
+ 258 5
= 259 127
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 1 253
+ 267 5
= 127 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 257 273
imp 274 89
imp 266 275
all 276
all 277
all 278
all 279
imp 275 89
all 281
imp 282 89
all 283
all 284
all 285
s 127
+ 287 1
v n5
s 289
= 288 290
imp 291 89
all 292
imp 293 89
* 287 5
+ 295 112
= 296 289
* 287 1
+ 298 17
= 299 289
imp 300 204
imp 297 301
imp 294 302
all 303
all 304
all 305
all 306
all 307
all 308
= 169 233
imp 310 89
all 311
imp 312 89
+ 238 17
= 314 127
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
= 239 127
imp 322 89
all 323
imp 324 89
imp 325 89
imp 237 326
imp 327 89
imp 328 104
imp 321 329
all 330
all 331
all 332
all 333
imp 275 266
all 335
all 336
all 337
all 338
* 233 127
s 340
= 169 341
imp 342 89
all 343
imp 344 89
* 1 341
+ 346 17
= 289 347
imp 348 89
all 349
imp 350 89
imp 351 89
imp 345 352
imp 353 89
= 7 341
imp 355 89
all 356
imp 357 89
+ 346 5
= 289 359
imp 360 89
all 361
imp 362 89
imp 363 89
imp 358 364
imp 365 89
imp 366 104
imp 354 367
all 368
all 369
all 370
all 371
all 372
s 51
+ 374 1
* 51 5
s 376
= 375 377
imp 378 89
all 379
imp 380 89
* 1 377
+ 382 51
= 17 383
imp 384 89
all 385
imp 386 89
imp 387 89
imp 381 388
imp 389 89
v n6
s 391
= 169 392
imp 393 89
all 394
imp 395 89
v n7
* 5 397
s 398
+ 399 1
s 168
* 401 112
s 402
= 400 403
imp 404 89
all 405
imp 406 89
* 1 403
+ 408 398
= 127 409
imp 410 89
all 411
imp 412 89
imp 413 89
imp 407 414
imp 415 89
imp 275 416
imp 396 417
all 418
all 419
+ 233 1
s 287
* 422 5
s 423
= 421 424
imp 425 89
all 426
imp 427 89
* 1 424
+ 429 112
= 17 430
imp 431 89
all 432
imp 433 89
imp 434 89
imp 428 435
imp 436 89
imp 437 89
imp 420 438
imp 439 89
imp 440 89
imp 390 441
imp 442 89
imp 443 89
all 444
imp 445 89
imp 446 89
all 447
imp 448 89
= 169 397
imp 450 89
all 451
imp 452 89
v n8
* 5 454
s 455
+ 456 1
= 457 403
imp 458 89
all 459
imp 460 89
+ 408 455
= 127 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 461 467
imp 468 89
imp 275 469
imp 453 470
all 471
all 472
* 290 5
s 474
= 421 475
imp 476 89
all 477
imp 478 89
* 1 475
+ 480 112
= 17 481
imp 482 89
all 483
imp 484 89
imp 485 89
imp 479 486
imp 487 89
imp 488 89
imp 473 489
imp 490 89
imp 491 89
imp 390 492
imp 493 89
imp 494 89
all 495
imp 496 89
imp 497 89
all 498
imp 499 89
* 1 112
= 5 501
imp 502 89
imp 500 503
imp 504 89
imp 505 89
all 506
imp 507 89
imp 449 508
all 509
all 510
all 511
= 169 0
imp 513 89
all 514
imp 515 89
* 5 391
s 517
+ 518 1
= 519 403
imp 520 89
all 521
imp 522 89
+ 408 517
= 127 524
imp 525 89
all 526
imp 527 89
imp 528 89
imp 523 529
imp 530 89
imp 275 531
imp 516 532
all 533
all 534
= 421 377
imp 536 89
all 537
imp 538 89
+ 382 112
= 17 540
imp 541 89
all 542
imp 543 89
imp 544 89
imp 539 545
imp 546 89
imp 547 89
imp 535 548
imp 549 89
imp 550 89
imp 390 551
imp 552 89
imp 553 89
all 554
imp 555 89
imp 556 89
all 557
imp 558 89
= 1 51
imp 559 560
all 561
all 562
= 288 475
imp 564 89
all 565
imp 566 89
+ 480 127
= 17 568
imp 569 89
all 570
imp 571 89
imp 572 89
imp 567 573
imp 574 89
imp 575 89
imp 473 576
imp 577 89
imp 578 89
imp 390 579
imp 580 89
imp 581 89
all 582
imp 583 89
imp 584 89
all 585
imp 586 89
imp 500 104
imp 587 588
all 589
all 590
all 591
all 592
= 227 17
imp 594 89
all 595
imp 596 89
= 227 5
imp 598 89
all 599
imp 600 89
= 227 69
imp 602 89
all 603
imp 604 89
imp 601 605
imp 597 606
all 607
all 608
* 112 1
= 610 17
imp 611 89
all 612
imp 613 89
= 610 69
imp 615 89
all 616
imp 617 89
imp 614 618
all 619
all 620
all 621
imp 173 108
all 623
all 624
= 25 69
imp 626 89
all 627
imp 628 89
imp 601 629
all 630
all 631
= 8 112
imp 633 89
all 634
imp 635 89
= 59 17
imp 637 89
all 638
imp 639 89
imp 636 640
imp 601 641
all 642
imp 121 89
imp 643 644
imp 645 89
imp 646 89
imp 601 647
imp 648 89
imp 649 89
all 650
imp 651 89
all 652
all 653
imp 601 197
all 655
* 5 5
* 5 657
s 658
= 58 659
imp 660 89
all 661
imp 662 89
imp 601 663
all 664
* 112 17
* 666 59
* 148 70
= 667 668
all 669
all 670
all 671
all 672
= 227 127
imp 674 89
all 675
imp 676 89
= 8 127
imp 678 89
all 679
imp 680 89
= 59 289
imp 682 89
all 683
imp 684 89
imp 681 685
imp 601 686
all 687
= 25 112
imp 689 89
all 690
imp 691 89
* 168 289
s 693
* 694 5
* 233 289
s 696
* 697 1
s 698
= 695 699
imp 700 89
all 701
imp 702 89
imp 703 89
all 704
imp 705 89
imp 219 706
imp 692 707
imp 688 708
imp 677 709
all 710
all 711
all 712
all 713
s 70
* 5 715
+ 716 1
* 17 717
s 718
s 69
* 720 715
= 719 721
all 722
all 723
all 724
= 59 112
imp 726 89
all 727
imp 728 89
imp 204 729
imp 601 730
all 731
= 7 112
imp 733 89
all 734
imp 735 89
* 6 127
s 737
* 738 1
* 341 17
s 740
= 739 741
imp 742 89
all 743
imp 744 89
imp 736 745
all 746
imp 747 89
all 748
imp 749 89
imp 732 750
imp 597 751
all 752
all 753
s 238
+ 666 5
* 755 756
+ 17 757
* 1 756
+ 759 17
* 760 233
+ 761 5
= 758 762
all 763
all 764
all 765
all 766
* 341 1
= 768 5
imp 769 89
all 770
imp 771 89
+ 289 5
= 773 347
imp 774 89
all 775
imp 776 89
imp 777 89
imp 345 778
imp 779 89
imp 772 780
imp 354 781
all 782
all 783
all 784
all 785
all 786
= 227 112
imp 788 89
all 789
imp 790 89
= 59 127
imp 792 89
all 793
imp 794 89
imp 636 795
imp 601 796
all 797
= 5 347
imp 799 89
all 800
imp 801 89
imp 802 89
imp 345 803
imp 804 89
= 169 289
imp 806 89
all 807
imp 808 89
* 168 391
s 810
= 7 811
imp 812 89
all 813
imp 814 89
* 1 811
+ 816 5
= 397 817
imp 818 89
all 819
imp 820 89
imp 821 89
imp 815 822
imp 823 89
= 112 817
imp 825 89
all 826
imp 827 89
imp 828 89
imp 815 829
imp 830 89
imp 824 831
imp 809 832
all 833
all 834
imp 835 89
imp 805 836
imp 837 89
imp 838 89
all 839
imp 840 89
imp 636 841
imp 798 842
imp 791 843
all 844
all 845
all 846
all 847
imp 275 681
all 849
all 850
all 851
all 852
= 128 5
imp 854 89
all 855
imp 856 89
* 168 127
s 858
= 7 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 5
= 112 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 824 872
imp 809 873
all 874
all 875
imp 876 89
all 877
imp 878 89
imp 857 879
imp 643 880
imp 601 881
all 882
all 883
all 884
all 885
s 295
= 421 887
imp 888 89
all 889
imp 890 89
* 1 887
+ 892 112
= 17 893
imp 894 89
all 895
imp 896 89
imp 897 89
imp 891 898
imp 899 89
= 169 391
imp 901 89
all 902
imp 903 89
* 168 397
s 905
= 7 906
imp 907 89
all 908
imp 909 89
* 1 906
+ 911 5
= 454 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 910 917
imp 918 89
imp 919 275
imp 904 920
all 921
all 922
imp 923 89
imp 900 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 929 89
all 930
imp 931 89
all 932
all 933
all 934
all 935
* 168 454
s 937
= 7 938
imp 939 89
all 940
imp 941 89
v n9
* 1 938
+ 944 5
= 943 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 942 950
imp 951 89
imp 952 824
imp 809 953
all 954
all 955
= 169 112
imp 957 89
all 958
imp 959 89
= 289 865
imp 961 89
all 962
imp 963 89
imp 964 89
imp 863 965
imp 966 89
imp 967 824
imp 960 968
imp 956 969
all 970
all 971
all 972
all 973
all 974
all 975
all 976
imp 904 417
all 978
all 979
imp 900 89
imp 980 981
imp 982 89
imp 983 89
imp 390 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
* 112 289
s 993
+ 994 1
= 995 424
imp 996 89
all 997
imp 998 89
+ 429 993
= 17 1000
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
imp 999 1005
imp 1006 89
imp 1007 89
imp 420 1008
imp 1009 89
imp 1010 89
imp 390 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 992 1019
all 1020
all 1021
all 1022
* 5 289
s 1024
+ 1025 1
= 1026 403
imp 1027 89
all 1028
imp 1029 89
+ 408 1024
= 127 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1030 1036
imp 1037 89
imp 275 1038
imp 516 1039
all 1040
all 1041
imp 390 89
imp 1042 1043
imp 1044 89
imp 1045 89
imp 390 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
all 1054
= 169 51
imp 1056 89
all 1057
imp 1058 89
imp 1059 1039
all 1060
all 1061
* 374 5
s 1063
= 421 1064
imp 1065 89
all 1066
imp 1067 89
* 1 1064
+ 1069 112
= 17 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1068 1075
imp 1076 89
imp 1077 89
imp 1062 1078
imp 1079 89
imp 1080 89
imp 390 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
all 1089
imp 560 89
+ 666 1
= 1092 5
imp 1093 89
all 1094
imp 1095 89
imp 992 1096
all 1097
all 1098
imp 1091 1099
all 1100
= 70 5
imp 1102 89
all 1103
imp 1104 89
imp 192 108
imp 1105 1106
all 1107
all 1108
= 375 127
imp 1110 89
all 1111
imp 1112 89
= 375 112
imp 1114 89
all 1115
imp 1116 89
imp 904 470
all 1118
all 1119
imp 1120 981
imp 1121 89
imp 1122 89
imp 390 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
= 59 233
imp 1132 89
all 1133
imp 1134 89
imp 1135 960
imp 1131 1136
imp 1117 1137
imp 1113 1138
all 1139
all 1140
all 1141
all 1142
= 128 51
imp 1144 89
all 1145
imp 1146 89
= 5 0
imp 1147 1148
= 168 0
imp 1150 1148
* 5 943
s 1152
+ 1153 1
= 1154 403
imp 1155 89
all 1156
imp 1157 89
+ 408 1152
= 127 1159
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
imp 1158 1164
imp 1165 89
imp 275 1166
imp 453 1167
all 1168
all 1169
imp 1170 489
imp 1171 89
imp 1172 89
imp 390 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
= 64 233
imp 1182 89
imp 1181 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1150 89
* 127 1
= 1190 5
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 1189 1195
imp 1113 1196
imp 1197 89
imp 1188 1198
imp 1199 89
imp 1200 89
imp 1151 1201
imp 1202 89
imp 1203 89
imp 1149 1204
imp 1205 89
imp 1206 89
all 1207
= 1 112
imp 1091 1209
imp 795 1210
all 1211
imp 1212 89
imp 1117 1213
imp 1214 89
imp 1208 89
imp 1215 1216
imp 1215 89
imp 1218 191
imp 1219 89
imp 1217 1220
hyp
mp 1217 1222 1222
intro 1223
intro 1224
mp 1221 1222 1225
intro 1226
dne 1227
mp 1215 1228 1222
= 421 127
imp 1230 89
all 1231
imp 1232 89
= 59 287
imp 1234 89
all 1235
imp 1236 89
= 375 289
imp 1238 89
all 1239
imp 1240 89
= 375 391
imp 1242 89
all 1243
imp 1244 89
= 169 454
imp 1246 89
all 1247
imp 1248 89
v n10
* 5 1250
s 1251
+ 1252 1
= 1253 403
imp 1254 89
all 1255
imp 1256 89
+ 408 1251
= 127 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1257 1263
imp 1264 89
imp 275 1265
imp 1249 1266
all 1267
all 1268
* 392 5
s 1270
= 421 1271
imp 1272 89
all 1273
imp 1274 89
* 1 1271
+ 1276 112
= 17 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
imp 1275 1282
imp 1283 89
imp 1284 89
imp 1269 1285
imp 1286 89
imp 1287 89
imp 390 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
= 59 290
imp 1297 89
all 1298
imp 1299 89
= 288 289
imp 1301 89
all 1302
imp 1303 89
imp 1300 1304
imp 1296 1305
imp 1241 1306
imp 1245 1307
= 375 397
imp 1309 89
all 1310
imp 1311 89
v n11
* 5 1313
s 1314
+ 1315 1
= 1316 403
imp 1317 89
all 1318
imp 1319 89
+ 408 1314
= 127 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1320 1326
imp 1327 89
imp 275 1328
imp 904 1329
all 1330
all 1331
imp 1332 981
imp 1333 89
imp 1334 89
imp 390 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
= 59 392
imp 1344 89
all 1345
imp 1346 89
imp 1347 904
imp 1343 1348
imp 1245 1349
imp 1312 1350
all 1351
= 375 454
imp 1353 89
all 1354
imp 1355 89
v n12
* 5 1357
s 1358
+ 1359 1
= 1360 403
imp 1361 89
all 1362
imp 1363 89
+ 408 1358
= 127 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 1364 1370
imp 1371 89
imp 275 1372
imp 904 1373
all 1374
all 1375
imp 1376 981
imp 1377 89
imp 1378 89
imp 390 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1387 1136
imp 1117 1388
imp 1356 1389
all 1390
all 1391
spec 1142 127 1222
spec 1392 112 1393
spec 1352 17 1394
spec 1308 1 1395
= 59 391
imp 1397 89
all 1398
imp 1399 89
= 1 289
imp 1091 1401
imp 1400 1402
all 1403
imp 1404 89
imp 1241 1405
mp 1241 1222 1222
intro 1407
intro 1408
mp 1406 1222 1409
intro 1410
dne 1411
mp 1241 1396 1412
mp 1113 1413 1222
mp 1181 1414 1222
spec 1235 5 1222
mp 1182 1416 1222
intro 1417
mp 1237 1415 1418
intro 1419
mp 1182 1222 1222
intro 1421
intro 1422
mp 1184 1222 1423
intro 1424
dne 1425
mp 1182 1420 1426
intro 1427
mp 1181 1222 1222
intro 1429
intro 1430
mp 1184 1222 1431
intro 1432
dne 1433
mp 1181 1428 1434
intro 1435
mp 1185 1436 1222
mp 1233 1222 1437
intro 1438
gen 1439
mp 1187 1222 1440
intro 1441
dne 1442
intro 1443
mp 1197 1222 1222
intro 1445
intro 1446
mp 1199 1222 1447
intro 1448
dne 1449
mp 1197 1444 1450
intro 1451
mp 1188 1222 1222
intro 1453
intro 1454
mp 1199 1222 1455
intro 1456
dne 1457
mp 1188 1452 1458
intro 1459
mp 1200 1222 1222
intro 1461
intro 1462
mp 1202 1222 1463
intro 1464
dne 1465
mp 1200 1460 1466
intro 1467
mp 1151 1222 1222
intro 1469
intro 1470
mp 1202 1222 1471
intro 1472
dne 1473
mp 1151 1468 1474
intro 1475
mp 1203 1222 1222
intro 1477
intro 1478
mp 1205 1222 1479
intro 1480
dne 1481
mp 1203 1476 1482
intro 1483
mp 1149 1222 1222
intro 1485
intro 1486
mp 1205 1222 1487
intro 1488
dne 1489
mp 1149 1484 1490
intro 1491
mp 1206 1492 1222
mp 960 1222 1493
intro 1494
gen 1495
mp 1208 1229 1496
intro 1497
dne 1498
intro 1499
intro 1500
intro 1501
gen 1502
gen 1503
gen 1504
intro 1505
s 233
+ 1507 1
= 1508 233
imp 1509 89
all 1510
imp 1511 89
spec 181 168 1222
= 8 233
imp 1514 89
all 1515
imp 1516 89
= 1508 5
imp 1518 89
all 1519
imp 1520 89
+ 422 1
= 1522 17
imp 1523 89
all 1524
imp 1525 89
= 1522 5
imp 1527 89
all 1528
imp 1529 89
imp 108 1530
imp 1526 1531
s 290
+ 1533 1
= 1534 17
imp 1535 89
all 1536
imp 1537 89
= 1534 5
imp 1539 89
all 1540
imp 1541 89
imp 108 1542
imp 1538 1543
all 1544
spec 125 401 1222
spec 1545 1 1546
spec 1532 168 1547
* 374 112
+ 1549 1
= 1550 5
imp 1551 89
all 1552
imp 1553 89
= 1508 1549
imp 1555 89
all 1556
imp 1557 89
* 374 127
= 1522 1559
imp 1560 89
all 1561
imp 1562 89
+ 1559 1
= 1564 5
imp 1565 89
all 1566
imp 1567 89
imp 1568 1530
imp 1563 1569
* 374 17
spec 1545 1571 1546
spec 1570 1 1572
+ 112 374
+ 1574 1
= 1575 1549
imp 1576 89
all 1577
imp 1578 89
= 1508 1574
imp 1580 89
all 1581
imp 1582 89
+ 127 374
= 1522 1584
imp 1585 89
all 1586
imp 1587 89
+ 1584 1
= 1589 5
imp 1590 89
all 1591
imp 1592 89
imp 1593 1530
imp 1588 1594
+ 17 374
spec 1545 1596 1546
spec 1595 1571 1597
= 401 1596
= 1507 1
imp 1600 1530
spec 110 401 1222
spec 1601 1596 1602
+ 51 17
+ 51 1604
= 1 1574
= 1574 1
+ 51 51
+ 17 1608
+ 112 1608
= 1610 1
+ 17 51
+ 51 1612
+ 112 51
+ 51 1614
= 1615 227
+ 1 112
= 113 1617
spec 15 17 1222
spec 1618 51 1619
refl 1613
law 1621
subst 1616 1612 1604 1620 1622
+ 112 227
+ 51 113
= 1624 1625
+ 127 8
+ 5 128
= 1627 1628
all 1629
spec 34 17 1222
spec 1630 51 1631
spec 1626 51 1632
subst 1611 1613 1605 1623 1633
= 1574 113
= 1 1608
= 1608 1
+ 51 0
s 1638
= 1639 193
add0 51
law 1641
refl 1639
law 1643
subst 1640 1638 51 1642 1644
addS 51 0
law 1646
subst 1637 1639 374 1645 1647
refl 1608
law 1649
subst 1636 1608 374 1648 1650
refl 1596
law 1652
subst 1635 374 1608 1651 1653
subst 1607 1609 1605 1634 1654
subst 1606 1596 1605 1655 1653
+ 1604 51
+ 51 112
+ 1658 51
= 1659 1
+ 1658 1
= 1661 1625
+ 51 5
+ 1663 1
+ 51 8
= 1664 1665
all 1666
spec 23 51 1222
spec 1667 17 1668
spec 1662 51 1669
subst 1660 1613 1605 1623 1670
s 1604
= 1 1659
+ 1604 0
s 1674
+ 1658 0
s 1676
= 1677 193
add0 1604
law 1679
refl 1675
law 1681
subst 1678 1674 1604 1680 1682
addS 1604 0
law 1684
subst 1660 1675 1672 1683 1685
refl 1657
law 1687
subst 1673 1657 1672 1686 1688
= 1507 193
= 233 1
= 1 1614
= 1614 1
+ 17 0
s 1694
+ 112 0
s 1696
= 1697 193
add0 17
law 1699
refl 1695
law 1701
subst 1698 1694 17 1700 1702
addS 17 0
law 1704
subst 1693 1695 168 1703 1705
refl 1612
law 1707
subst 1692 1612 168 1706 1708
subst 1691 1612 1604 1620 1709
refl 401
law 1711
subst 1690 168 1604 1710 1712
subst 1600 1672 1657 1689 1713
subst 1600 1657 1605 1671 1714
subst 1600 1605 1596 1656 1715
mp 1599 1603 1716
mp 1583 1598 1717
+ 112 112
+ 1719 1
= 1720 1549
imp 1721 89
all 1722
imp 1723 89
= 1575 1719
imp 1725 89
all 1726
imp 1727 89
+ 127 127
= 1589 1729
imp 1730 89
all 1731
imp 1732 89
+ 1729 1
= 1734 5
imp 1735 89
all 1736
imp 1737 89
imp 1738 1593
imp 1733 1739
+ 289 374
+ 1741 1
= 1742 17
imp 1743 89
all 1744
imp 1745 89
= 1742 5
imp 1747 89
all 1748
imp 1749 89
imp 108 1750
imp 1746 1751
all 1752
+ 17 17
spec 125 1596 1222
spec 1753 1754 1755
spec 1740 1571 1756
= 113 112
imp 1758 89
all 1759
imp 1760 89
= 128 127
imp 1762 89
all 1763
imp 1764 89
= 375 5
imp 1766 89
all 1767
imp 1768 89
+ 127 5
= 1589 1770
imp 1771 89
all 1772
imp 1773 89
imp 1769 1774
imp 1765 1775
+ 289 1
= 1777 289
imp 1778 89
all 1779
imp 1780 89
+ 289 17
+ 1782 1
= 1783 773
imp 1784 89
all 1785
imp 1786 89
imp 108 1787
imp 1781 1788
all 1789
+ 391 1
= 1791 112
imp 1792 89
all 1793
imp 1794 89
+ 391 17
+ 1796 1
= 1797 135
imp 1798 89
all 1799
imp 1800 89
imp 108 1801
imp 1795 1802
all 1803
all 1804
spec 144 17 1222
spec 1805 17 1806
spec 1790 374 1807
spec 1776 17 1808
spec 92 17 1222
mp 1761 1809 1810
mp 1117 1811 1222
mp 1728 1757 1812
= 1754 1571
= 1719 1
imp 1815 1738
spec 110 1754 1222
spec 1816 1571 1817
= 1 1549
= 1549 1
* 1608 17
* 1608 112
= 1822 1
* 51 17
+ 1824 1824
* 51 112
+ 1826 1826
= 1827 1
+ 17 1824
+ 112 1826
= 1830 113
spec 56 17 1222
refl 1829
law 1833
subst 1831 1824 17 1832 1834
+ 1 1826
= 1827 1836
refl 1825
law 1838
subst 1837 1824 17 1832 1839
subst 1828 1829 1754 1835 1840
* 1608 1
+ 55 55
= 1842 1843
* 1663 1
+ 55 59
= 1845 1846
all 1847
spec 80 51 1222
spec 1848 51 1849
spec 1844 17 1850
subst 1823 1825 1754 1841 1851
= 1549 501
refl 1571
law 1854
subst 1853 374 1608 1651 1855
subst 1820 1821 1754 1852 1856
subst 1819 1571 1754 1857 1855
mp 1814 1818 1858
mp 1724 1813 1859
mp 1579 1718 1860
mp 1558 1573 1861
= 147 5
imp 1863 89
all 1864
imp 1865 89
= 1550 146
imp 1867 89
all 1868
imp 1869 89
* 289 112
= 1564 1871
imp 1872 89
all 1873
imp 1874 89
+ 1871 1
= 1876 5
imp 1877 89
all 1878
imp 1879 89
imp 1880 1568
imp 1875 1881
* 374 289
+ 1883 1
= 1884 17
imp 1885 89
all 1886
imp 1887 89
= 1884 5
imp 1889 89
all 1890
imp 1891 89
imp 108 1892
imp 1888 1893
all 1894
spec 125 1571 1222
spec 1895 148 1896
spec 1882 1 1897
* 289 5
= 1564 1899
imp 1900 89
all 1901
imp 1902 89
imp 857 1903
imp 1241 1904
+ 1571 1
* 391 5
= 1906 1907
imp 1908 89
all 1909
imp 1910 89
imp 108 1911
imp 1245 1912
all 1913
= 1906 148
imp 1915 89
all 1916
imp 1917 89
imp 108 1918
imp 1117 1919
all 1920
all 1921
spec 157 374 1222
spec 1922 112 1923
spec 1914 17 1924
spec 1905 5 1925
mp 1113 1926 1222
imp 960 89
= 421 5
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1933 636
spec 225 5 1222
spec 1934 17 1935
mp 1928 1936 1222
mp 117 1927 1937
mp 1870 1898 1938
imp 1181 1880
imp 904 1266
all 1941
all 1942
imp 1943 981
imp 1944 89
imp 1945 89
imp 390 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
* 391 17
+ 1955 1
= 1956 5
imp 1957 89
all 1958
imp 1959 89
imp 1954 1960
all 1961
= 112 51
imp 1963 89
spec 1100 112 1222
= 375 51
imp 1966 89
all 1967
imp 1968 89
spec 181 51 1222
= 227 51
imp 1971 89
all 1972
imp 1973 89
imp 601 1769
imp 1969 1975
= 375 17
imp 1977 89
all 1978
imp 1979 89
imp 108 1769
imp 1980 1981
all 1982
spec 125 374 1222
spec 1983 51 1984
spec 1976 51 1985
subst 1769 112 51 1222 1222
mp 1969 1986 1987
spec 92 51 1222
mp 1974 1988 1989
mp 1969 1970 1990
intro 1991
mp 1964 1965 1992
spec 1962 5 1993
spec 1940 1 1994
mp 1131 1995 1222
mp 1866 1939 1996
mp 1554 1862 1997
mp 1521 1548 1998
spec 1108 1 1222
spec 1107 168 2000
mp 1135 2001 1222
= 0 168
= 227 233
imp 2004 89
all 2005
imp 2006 89
= 0 1
imp 2008 89
imp 601 2009
spec 189 0 1222
spec 2010 168 2011
spec 231 17 1222
mp 2007 2012 2013
= 1 233
refl 168
law 2016
subst 2015 168 0 1222 2017
mp 2003 2014 2018
intro 2019
mp 1189 2002 2020
mp 1517 1999 2021
mp 1512 1513 2022
intro 2023
dne 2024
intro 2025
intro 2026
intro 2027
intro 2028
gen 2029
gen 2030
gen 2031
gen 2032
mp 1143 1506 2033
intro 2034
+ 148 1
= 2036 17
imp 2037 89
all 2038
imp 2039 89
= 113 148
imp 2041 89
all 2042
imp 2043 89
= 128 146
imp 2045 89
all 2046
imp 2047 89
imp 1866 857
imp 2048 2049
= 1777 17
imp 2051 89
all 2052
imp 2053 89
= 1777 5
imp 2055 89
all 2056
imp 2057 89
imp 108 2058
imp 2054 2059
all 2060
spec 125 17 1222
spec 2061 70 2062
spec 2050 5 2063
* 127 5
= 128 2065
imp 2066 89
all 2067
imp 2068 89
imp 601 2069
spec 631 17 1222
spec 2070 1 2071
imp 2009 601
imp 97 2073
spec 210 0 1222
spec 2074 1 2075
spec 97 1 1222
mp 97 2076 2077
refl 0
law 2079
subst 191 0 1 1222 2080
mp 191 1222 2081
intro 2082
mp 2009 2078 2083
mp 601 2072 2084
mp 2044 2064 2085
= 148 1
imp 2087 1866
spec 110 70 1222
spec 2088 5 2089
mp 1102 2090 1222
mp 2040 2086 2091
intro 2092
= 17 1
* 17 0
mul0 17
law 2096
= 148 610
refl 70
law 2099
subst 2098 1 0 1222 2100
subst 2087 2095 0 2097 2101
= 1 148
subst 2103 70 5 1222 2100
subst 2094 70 0 2102 2104
mp 1148 1222 2105
intro 2106
mp 192 2093 2107
mp 117 1222 2108
intro 2109
gen 2110
mp 1104 1222 2111
intro 2112
dne 2113
intro 2114
intro 2115
gen 2116
gen 2117
mp 1109 2035 2118
intro 2119
* 112 168
+ 2121 1
= 2122 5
imp 2123 89
all 2124
imp 2125 89
imp 449 2126
all 2127
imp 1098 2128
all 2129
+ 2095 1
= 2131 5
imp 2132 89
all 2133
imp 2134 89
imp 559 2135
all 2136
ind 1098
= 2131 0
imp 2139 89
all 2140
imp 2141 89
* 112 0
+ 2143 1
= 2144 0
imp 2145 89
all 2146
imp 2147 89
= 2144 5
imp 2149 89
all 2150
imp 2151 89
imp 97 2152
imp 2148 2153
* 127 0
+ 2155 1
= 2156 17
imp 2157 89
all 2158
imp 2159 89
= 2156 5
imp 2161 89
all 2162
imp 2163 89
imp 108 2164
imp 2160 2165
all 2166
* 5 0
spec 125 2168 1222
spec 2167 0 2169
spec 2154 1 2170
= 2168 0
= 2095 1
imp 2173 2152
spec 110 2168 1222
spec 2174 0 2175
mul0 5
law 2177
mp 2172 2176 2178
mp 2142 2171 2179
= 2 17
imp 2181 89
all 2182
imp 2183 89
imp 108 97
imp 2184 2185
all 2186
spec 125 0 1222
spec 2187 1 2188
spec 2186 1 2189
mp 97 2190 2077
= 1 1
spec 110 1 1222
spec 109 1 2193
refl 1
law 2195
mp 2192 2194 2196
mp 92 2191 2197
mp 97 2180 2198
intro 2199
gen 2200
mp 2137 2138 2201
= 17 0
imp 2203 89
imp 1148 89
s 397
= 169 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 470
all 2211
all 2212
* 1533 5
s 2214
= 421 2215
imp 2216 89
all 2217
imp 2218 89
* 1 2215
+ 2220 112
= 17 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2219 2226
imp 2227 89
imp 2228 89
imp 2213 2229
imp 2230 89
imp 2231 89
imp 390 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 1249 1167
all 2241
all 2242
imp 2243 1285
imp 2244 89
imp 2245 89
imp 390 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
* 1 127
= 5 2255
imp 2256 89
imp 2254 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2240 2262
imp 396 1167
all 2264
all 2265
imp 2266 438
imp 2267 89
imp 2268 89
imp 390 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 453 1266
all 2278
all 2279
imp 2280 489
imp 2281 89
imp 2282 89
imp 390 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
* 1 289
= 5 2292
imp 2293 89
imp 2291 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2277 2299
all 2300
spec 511 17 1222
spec 2301 5 2302
spec 2263 1 2303
mp 449 2304 1222
* 127 233
+ 2306 1
= 2307 17
imp 2308 89
all 2309
imp 2310 89
* 127 112
+ 2312 127
+ 2313 1
= 2314 17
imp 2315 89
all 2316
imp 2317 89
= 2307 2313
imp 2319 89
all 2320
imp 2321 89
* 289 287
+ 2323 1
* 289 127
+ 2325 289
= 2324 2326
imp 2327 89
all 2328
imp 2329 89
+ 2326 1
= 2331 5
imp 2332 89
all 2333
imp 2334 89
= 2324 5
imp 2336 89
all 2337
imp 2338 89
imp 2335 2339
imp 2330 2340
* 391 290
+ 2342 1
= 2343 17
imp 2344 89
all 2345
imp 2346 89
= 2343 5
imp 2348 89
all 2349
imp 2350 89
imp 108 2351
imp 2347 2352
all 2353
+ 666 112
spec 125 2121 1222
spec 2354 2355 2356
spec 2341 5 2357
= 2121 2355
= 2306 1
imp 2360 2339
spec 110 2121 1222
spec 2361 2355 2362
* 17 112
+ 2364 112
= 1 2313
+ 1 127
= 2313 2367
= 1190 2255
spec 66 112 1222
spec 2369 17 2370
refl 2355
law 2372
subst 2368 666 2364 2371 2373
subst 2366 2355 2365 2374 2373
* 112 1604
* 127 1658
= 2377 1
+ 112 2364
= 128 2367
spec 15 112 1222
spec 2380 2364 2381
* 112 51
+ 2383 666
* 127 51
+ 2385 2312
= 2386 1
+ 112 666
+ 127 2312
= 2389 128
refl 2388
law 2391
subst 2390 666 2364 2371 2392
+ 1 2312
= 2386 2394
spec 53 112 1222
refl 2384
law 2397
subst 2395 2383 112 2396 2398
subst 2387 2388 2379 2393 2399
* 127 227
+ 2385 1190
= 2401 2402
* 289 8
* 289 1
+ 1899 2405
= 2404 2406
all 2407
spec 74 112 1222
spec 2408 51 2409
spec 2403 17 2410
subst 2378 2384 2379 2400 2411
subst 2378 2379 2365 2382 2412
= 2306 1190
refl 2121
law 2415
subst 2414 168 1604 1710 2416
subst 2360 2376 2365 2413 2417
subst 2360 2365 2355 2375 2418
mp 2359 2363 2419
mp 2322 2358 2420
* 5 127
+ 2422 1
= 2423 17
imp 2424 89
all 2425
imp 2426 89
= 2314 2422
imp 2428 89
all 2429
imp 2430 89
* 17 289
= 2331 2432
imp 2433 89
all 2434
imp 2435 89
+ 2432 1
= 2437 5
imp 2438 89
all 2439
imp 2440 89
imp 2441 2335
imp 2436 2442
* 391 289
+ 2444 391
+ 2445 1
= 2446 17
imp 2447 89
all 2448
imp 2449 89
= 2446 5
imp 2451 89
all 2452
imp 2453 89
imp 108 2454
imp 2450 2455
all 2456
spec 125 2355 1222
spec 2457 501 2458
spec 2443 5 2459
+ 5 5
+ 2461 1
= 2462 2422
imp 2463 89
all 2464
imp 2465 89
= 2314 2461
imp 2467 89
all 2468
imp 2469 89
= 2331 1754
imp 2471 89
all 2472
imp 2473 89
+ 1754 1
= 2475 5
imp 2476 89
all 2477
imp 2478 89
imp 2479 2335
imp 2474 2480
+ 1 1
spec 2457 2482 2458
spec 2481 501 2483
+ 2312 1
= 2485 5
imp 2486 89
all 2487
imp 2488 89
+ 2325 1
= 2490 17
imp 2491 89
all 2492
imp 2493 89
= 2331 18
imp 2495 89
all 2496
imp 2497 89
imp 2058 2498
imp 2494 2499
+ 2444 1
= 2501 112
imp 2502 89
all 2503
imp 2504 89
+ 2444 17
+ 2506 1
= 2507 135
imp 2508 89
all 2509
imp 2510 89
imp 108 2511
imp 2505 2512
all 2513
* 397 391
+ 2515 1
= 2516 112
imp 2517 89
all 2518
imp 2519 89
+ 2515 17
+ 2521 1
= 2522 135
imp 2523 89
all 2524
imp 2525 89
imp 108 2526
imp 2520 2527
all 2528
all 2529
spec 144 666 1222
spec 2530 1 2531
spec 2514 112 2532
spec 2500 1 2533
= 2490 5
imp 2535 89
all 2536
imp 2537 89
imp 2254 2538
spec 2539 1 1222
mp 500 2540 1222
mp 2489 2534 2541
= 128 2312
imp 2543 89
all 2544
imp 2545 89
= 1777 2325
imp 2547 89
all 2548
imp 2549 89
imp 2538 2058
imp 2550 2551
= 1791 17
imp 2553 89
all 2554
imp 2555 89
= 1791 5
imp 2557 89
all 2558
imp 2559 89
imp 108 2560
imp 2556 2561
all 2562
spec 125 112 1222
spec 2563 666 2564
spec 2552 1 2565
+ 2385 1
= 2567 2312
imp 2568 89
all 2569
imp 2570 89
= 128 2385
imp 2572 89
all 2573
imp 2574 89
* 289 51
= 1777 2576
imp 2577 89
all 2578
imp 2579 89
+ 2576 1
= 2581 5
imp 2582 89
all 2583
imp 2584 89
imp 2585 2058
imp 2580 2586
spec 2563 2383 2564
spec 2587 666 2588
= 112 2383
= 127 1
imp 2591 2058
spec 110 112 1222
spec 2592 2383 2593
= 1 2385
refl 2383
law 2596
subst 2595 2383 112 2396 2597
mp 2590 2594 2598
mp 2575 2589 2599
= 2485 2312
imp 2601 89
all 2602
imp 2603 89
= 2581 2325
imp 2605 89
all 2606
imp 2607 89
imp 2538 2585
imp 2608 2609
* 391 51
+ 2611 1
= 2612 17
imp 2613 89
all 2614
imp 2615 89
= 2612 5
imp 2617 89
all 2618
imp 2619 89
imp 108 2620
imp 2616 2621
all 2622
spec 125 2383 1222
spec 2623 666 2624
spec 2610 666 2625
= 2581 1899
imp 2627 89
all 2628
imp 2629 89
imp 601 2630
imp 1781 2631
= 1791 391
imp 2633 89
all 2634
imp 2635 89
= 1956 1907
imp 2637 89
all 2638
imp 2639 89
imp 108 2640
imp 2636 2641
all 2642
+ 397 1
= 2644 112
imp 2645 89
all 2646
imp 2647 89
* 397 17
+ 2649 1
= 2650 148
imp 2651 89
all 2652
imp 2653 89
imp 108 2654
imp 2648 2655
all 2656
all 2657
spec 157 112 1222
spec 2658 112 2659
spec 2643 51 2660
spec 2632 17 2661
spec 92 112 1222
mp 1765 2662 2663
= 0 17
imp 2665 89
= 2 112
imp 2667 89
all 2668
imp 2669 89
spec 2074 17 2075
spec 97 17 1222
mp 2670 2671 2672
subst 191 0 17 1222 2080
mp 2203 1222 2674
intro 2675
mp 2666 2673 2676
mp 791 2664 2677
mp 2571 2626 2678
= 666 666
= 2312 1
imp 2681 2538
spec 110 666 1222
spec 2682 666 2683
refl 666
law 2685
mp 2680 2684 2686
mp 2604 2679 2687
mp 2571 2600 2688
mp 2546 2566 2689
mp 2489 2690 2541
mp 857 2542 2691
mp 2470 2484 2692
* 5 374
+ 2694 1
= 2695 2422
imp 2696 89
all 2697
imp 2698 89
= 2462 2694
imp 2700 89
all 2701
imp 2702 89
* 17 374
= 2475 2704
imp 2705 89
all 2706
imp 2707 89
+ 2704 1
= 2709 5
imp 2710 89
all 2711
imp 2712 89
imp 2713 2479
imp 2708 2714
= 1720 17
imp 2716 89
all 2717
imp 2718 89
= 1720 5
imp 2720 89
all 2721
imp 2722 89
imp 108 2723
imp 2719 2724
all 2725
* 1 374
spec 125 2482 1222
spec 2726 2727 2728
spec 2715 501 2729
= 2482 2727
= 2461 1
imp 2732 2479
spec 110 2482 1222
spec 2733 2727 2734
= 1 2694
= 2694 1
* 1 1608
* 5 1608
= 2739 1
+ 52 52
* 5 51
+ 2742 2742
= 2743 1
+ 1 52
+ 5 2742
= 2746 8
spec 53 1 1222
refl 2745
law 2749
subst 2747 52 1 2748 2750
+ 1 2742
= 2743 2752
refl 2741
law 2754
subst 2753 52 1 2748 2755
subst 2744 2745 2482 2751 2756
* 5 227
+ 2742 59
= 2758 2759
spec 74 1 1222
spec 73 51 2761
spec 2760 51 2762
subst 2740 2741 2482 2757 2763
= 2694 59
refl 2727
law 2766
subst 2765 374 1608 1651 2767
subst 2737 2738 2482 2764 2768
subst 2736 2727 2482 2769 2767
mp 2731 2735 2770
mp 2703 2730 2771
= 2423 2422
imp 2773 89
all 2774
imp 2775 89
= 2709 2432
imp 2777 89
all 2778
imp 2779 89
imp 2441 2713
imp 2780 2781
* 112 374
+ 2783 1
= 2784 17
imp 2785 89
all 2786
imp 2787 89
= 2784 5
imp 2789 89
all 2790
imp 2791 89
imp 108 2792
imp 2788 2793
all 2794
spec 125 2727 1222
spec 2795 501 2796
spec 2782 501 2797
= 25 17
imp 2799 89
all 2800
imp 2801 89
= 2709 69
imp 2803 89
all 2804
imp 2805 89
imp 1769 2806
imp 2802 2807
= 1092 148
imp 2809 89
all 2810
imp 2811 89
imp 108 2812
imp 1761 2813
all 2814
spec 157 1 1222
spec 156 1 2816
spec 2815 374 2817
spec 2808 112 2818
spec 92 1 1222
mp 92 2819 2820
= 51 112
imp 2822 89
= 51 1
imp 2824 89
imp 2825 1769
imp 601 2826
spec 210 51 1222
spec 2827 112 2828
= 0 112
imp 2830 89
= 2 127
imp 2832 89
all 2833
imp 2834 89
spec 2074 112 2075
spec 97 112 1222
mp 2835 2836 2837
= 112 0
subst 191 0 112 1222 2080
mp 2839 1222 2840
intro 2841
mp 2831 2838 2842
mp 677 2829 2843
refl 51
law 2845
subst 560 51 112 1222 2846
mp 1963 1222 2847
intro 2848
mp 2823 2844 2849
mp 1113 2821 2850
mp 2699 2798 2851
= 501 501
= 2422 1
imp 2854 2441
spec 110 501 1222
spec 2855 501 2856
refl 501
law 2858
mp 2853 2857 2859
mp 2776 2852 2860
mp 2699 2772 2861
mp 2466 2693 2862
mp 2431 2460 2863
= 501 5
spec 2855 5 2856
= 1 17
refl 5
law 2868
subst 2867 5 501 1222 2869
mp 2865 2866 2870
mp 2427 2864 2871
mp 2318 2421 2872
intro 2873
mp 502 1222 1222
intro 2875
intro 2876
mp 504 1222 2877
intro 2878
dne 2879
mp 502 2874 2880
intro 2881
mp 500 1222 1222
intro 2883
intro 2884
mp 504 1222 2885
intro 2886
dne 2887
mp 500 2882 2888
intro 2889
mp 505 2890 1222
mp 2311 1222 2891
intro 2892
gen 2893
mp 507 2305 2894
intro 2895
dne 2896
mp 2126 1222 2897
intro 2898
* 127 6
+ 2900 1
= 2901 17
imp 2902 89
all 2903
imp 2904 89
subst 2867 5 0 1222 2869
* 17 51
= 2907 1
= 2383 1
= 2567 5
imp 2910 89
all 2911
imp 2912 89
imp 2909 2913
spec 110 2907 1222
spec 2914 1 2915
= 1 5
imp 1059 417
all 2918
all 2919
+ 290 1
= 2921 1064
imp 2922 89
all 2923
imp 2924 89
+ 1069 289
= 17 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 2925 2931
imp 2932 89
imp 2933 89
imp 2920 2934
imp 2935 89
imp 2936 89
imp 390 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2920 1078
imp 2946 89
imp 2947 89
imp 390 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 1059 470
all 2957
all 2958
= 288 1064
imp 2960 89
all 2961
imp 2962 89
+ 1069 127
= 17 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 2963 2969
imp 2970 89
imp 2971 89
imp 2959 2972
imp 2973 89
imp 2974 89
imp 390 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2959 1078
imp 2984 89
imp 2985 89
imp 390 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 104
imp 2983 2995
imp 1059 1167
all 2997
all 2998
imp 2999 2972
imp 3000 89
imp 3001 89
imp 390 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 2999 1078
imp 3011 89
imp 3012 89
imp 390 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 104
imp 3010 3022
all 3023
imp 2280 576
imp 3025 89
imp 3026 89
imp 390 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 2291 104
imp 3035 3036
all 3037
all 3038
spec 592 17 1222
spec 3039 51 3040
spec 3024 1 3041
spec 2996 17 3042
imp 809 470
all 3044
all 3045
* 233 5
s 3047
= 288 3048
imp 3049 89
all 3050
imp 3051 89
* 1 3048
+ 3053 127
= 17 3054
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
imp 3052 3059
imp 3060 89
imp 3061 89
imp 3046 3062
imp 3063 89
imp 3064 89
imp 390 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
= 193 51
subst 3074 0 5 2906 2846
subst 3073 6 51 3075 1222
mp 2956 3043 3076
spec 1089 17 1222
mp 2945 3077 3078
subst 2917 1 17 3079 2196
spec 53 17 1222
subst 2909 17 1 3080 3081
mp 2908 2916 3082
subst 2905 0 5 2906 3083
mp 2126 1222 3084
intro 3085
mp 2205 2899 3086
intro 3087
dne 3088
mp 2126 1222 3089
intro 3090
* 5 233
+ 3092 1
= 3093 17
imp 3094 89
all 3095
imp 3096 89
refl 17
law 3098
subst 1209 17 0 1222 3099
* 0 168
+ 3101 1
= 3102 0
imp 3103 89
all 3104
imp 3105 89
* 0 233
+ 3107 1
= 3108 0
imp 3109 89
all 3110
imp 3111 89
= 3108 5
imp 3113 89
all 3114
imp 3115 89
imp 97 3116
imp 3112 3117
* 0 287
+ 3119 1
= 3120 17
imp 3121 89
all 3122
imp 3123 89
= 3120 5
imp 3125 89
all 3126
imp 3127 89
imp 108 3128
imp 3124 3129
all 3130
* 0 6
spec 125 3132 1222
spec 3131 0 3133
spec 3118 1 3134
= 3132 0
= 3101 1
imp 3137 3116
spec 110 3132 1222
spec 3138 0 3139
* 0 1663
spec 49 1663 1222
= 3101 48
= 168 1
+ 5 51
= 25 42
spec 15 5 1222
spec 3146 51 3147
= 1 1612
= 1612 1
+ 5 0
s 3151
= 1695 193
add0 5
law 3154
refl 3152
law 3156
subst 3153 3151 5 3155 3157
addS 5 0
law 3159
subst 3150 3152 6 3158 3160
refl 3145
law 3162
subst 3149 3145 6 3161 3163
subst 3144 3145 1663 3148 3164
refl 3132
law 3166
subst 3143 6 1663 3165 3167
subst 3137 3141 0 3142 3168
mp 3136 3140 3169
mp 3106 3135 3170
mp 97 3171 2198
subst 3097 0 17 3100 3172
mp 2126 1222 3173
intro 3174
mp 2204 3091 3175
intro 3176
dne 3177
intro 3178
gen 3179
intro 3180
gen 3181
mp 2130 2202 3182
intro 3183
gen 3184
mp 1101 2120 3185
intro 3186
imp 1059 532
all 3188
all 3189
imp 3190 1078
imp 3191 89
imp 3192 89
imp 390 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
spec 56 1 1222
* 112 127
s 3203
+ 3204 1
= 3205 1064
imp 3206 89
all 3207
imp 3208 89
+ 1069 3203
= 17 3210
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 3209 3215
imp 3216 89
imp 3217 89
imp 3190 3218
imp 3219 89
imp 3220 89
imp 390 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 559 3229
spec 1022 1 1222
spec 1021 0 3231
spec 3230 51 3232
spec 1054 1 1222
mp 1054 3233 3234
subst 3201 55 1 3202 3235
gen 3236
mp 1090 3187 3237
intro 3238
= 51 383
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 381 3244
imp 3245 89
= 51 268
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 257 3251
imp 3252 89
s 2422
+ 3254 1
= 3255 403
imp 3256 89
all 3257
imp 3258 89
+ 408 2422
= 51 3260
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
imp 3259 3265
imp 3266 89
imp 3253 3267
imp 516 3268
all 3269
all 3270
imp 3246 89
imp 3271 3272
imp 3273 89
imp 3274 89
imp 3246 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
spec 1052 51 1222
* 51 51
s 3282
= 375 3283
imp 3284 89
all 3285
imp 3286 89
* 1 3283
+ 3288 51
= 51 3289
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
imp 3287 3294
imp 3295 89
* 168 51
s 3297
= 7 3298
imp 3299 89
all 3300
imp 3301 89
* 1 3298
+ 3303 5
= 51 3304
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 3302 3309
imp 3310 89
* 5 112
s 3312
+ 3313 1
* 401 51
s 3315
= 3314 3316
imp 3317 89
all 3318
imp 3319 89
* 1 3316
+ 3321 3312
= 51 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 3320 3327
imp 3328 89
imp 3311 3329
imp 516 3330
all 3331
all 3332
imp 3296 89
imp 3333 3334
imp 3335 89
imp 3336 89
imp 3296 3337
imp 3338 89
spec 3278 51 1222
+ 374 0
= 3341 3283
spec 3285 0 1222
= 3341 1
= 1 3283
= 3283 1
= 3283 193
spec 56 51 1222
refl 3283
law 3349
subst 3347 3282 51 3348 3350
subst 3346 374 1608 1651 3351
subst 3345 3283 1608 3352 3350
+ 1608 0
add0 1608
law 3355
+ 1 0
= 3341 3357
refl 3341
law 3359
subst 3358 374 1608 1651 3360
subst 3344 3354 1608 3356 3361
subst 3344 1608 3283 3353 3362
mp 3342 3343 3363
intro 3364
mp 3287 1222 3365
* 0 3283
+ 3367 51
= 51 3368
spec 3291 0 1222
= 1 3368
= 3368 1
+ 0 51
spec 3 51 1222
+ 1 51
= 3368 3375
= 3367 1
* 0 1608
spec 49 1608 1222
= 3367 48
refl 3367
law 3381
subst 3380 3283 1608 3352 3382
subst 3377 3378 0 3379 3383
refl 3368
law 3385
subst 3376 3367 0 3384 3386
subst 3372 3373 51 3374 3387
subst 3371 3368 51 3388 3386
mp 3369 3370 3389
intro 3390
mp 3293 3366 3391
intro 3392
mp 3296 1222 3393
= 169 17
imp 3395 89
all 3396
imp 3397 89
spec 181 5 1222
= 421 0
imp 3400 89
all 3401
imp 3402 89
imp 97 1932
imp 3403 3404
= 288 17
imp 3406 89
all 3407
imp 3408 89
= 288 5
imp 3410 89
all 3411
imp 3412 89
imp 108 3413
imp 3409 3414
all 3415
spec 125 6 1222
spec 3416 0 3417
spec 3405 5 3418
mp 516 3419 1222
spec 97 5 1222
mp 2184 3420 3421
mp 3398 3399 3422
intro 3423
dne 3424
intro 3425
intro 3426
gen 3427
gen 3428
mp 3333 1222 3429
mp 3296 3430 3393
intro 3431
mp 3336 3394 3432
intro 3433
mp 3339 3340 3434
intro 3435
mp 3280 3281 3436
intro 3437
gen 3438
mp 1055 3239 3439
intro 3440
* 127 391
s 3442
+ 3443 1
= 3444 2215
imp 3445 89
all 3446
imp 3447 89
+ 2220 3442
= 17 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3448 3454
imp 3455 89
imp 3456 89
imp 2213 3457
imp 3458 89
imp 3459 89
imp 390 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
s 454
= 169 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 1167
all 3474
all 3475
* 289 397
s 3477
+ 3478 1
s 392
* 3480 5
s 3481
= 3479 3482
imp 3483 89
all 3484
imp 3485 89
* 1 3482
+ 3487 3477
= 17 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 3486 3493
imp 3494 89
imp 3495 89
imp 3476 3496
imp 3497 89
imp 3498 89
imp 390 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
= 7 694
imp 3508 89
all 3509
imp 3510 89
* 1 694
+ 3512 5
= 391 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3511 3518
imp 3519 89
imp 3520 275
imp 3473 3521
all 3522
all 3523
imp 3524 89
imp 3495 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
s 2206
* 3533 5
s 3534
= 421 3535
imp 3536 89
all 3537
imp 3538 89
* 1 3535
+ 3540 112
= 17 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3539 3546
imp 3547 89
s 943
= 169 3549
imp 3550 89
all 3551
imp 3552 89
imp 824 275
imp 3553 3554
all 3555
all 3556
imp 3557 89
imp 3548 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
* 17 127
= 943 912
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 910 3572
imp 3573 89
imp 3574 275
imp 904 3575
all 3576
all 3577
imp 3578 89
imp 900 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
all 3587
all 3588
spec 935 5 1222
spec 3589 1 3590
spec 933 233 3591
spec 3566 3567 3592
imp 3553 1266
all 3594
all 3595
* 391 454
s 3597
+ 3598 1
= 3599 3535
imp 3600 89
all 3601
imp 3602 89
+ 3540 3597
= 17 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3603 3609
imp 3610 89
imp 3611 89
imp 3596 3612
imp 3613 89
imp 3614 89
imp 390 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
s 1250
= 169 3624
imp 3625 89
all 3626
imp 3627 89
imp 3628 1329
all 3629
all 3630
* 397 943
s 3632
+ 3633 1
s 3469
* 3635 5
s 3636
= 3634 3637
imp 3638 89
all 3639
imp 3640 89
* 1 3637
+ 3642 3632
= 17 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 3641 3648
imp 3649 89
imp 3650 89
imp 3631 3651
imp 3652 89
imp 3653 89
imp 390 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
= 112 383
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 381 3667
imp 3668 89
= 289 268
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 257 3674
imp 3675 89
= 289 1258
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 1257 3681
imp 3682 89
imp 3676 3683
imp 3553 3684
all 3685
all 3686
= 112 3604
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
imp 3603 3692
imp 3693 89
imp 3694 89
imp 3687 3695
imp 3696 89
imp 3697 89
imp 3669 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
spec 3660 5 1222
spec 3701 1 1222
s 1826
= 375 3706
imp 3707 89
all 3708
imp 3709 89
* 1 3706
+ 3711 51
= 127 3712
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 3710 3717
imp 3718 89
= 227 392
imp 3720 89
all 3721
imp 3722 89
= 227 2206
imp 3724 89
all 3725
imp 3726 89
* 51 127
s 3728
= 7 3729
imp 3730 89
all 3731
imp 3732 89
* 1 3729
+ 3734 5
= 289 3735
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
imp 3733 3740
imp 3741 89
s 1824
= 7 3743
imp 3744 89
all 3745
imp 3746 89
* 1 3743
+ 3748 5
= 112 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 3747 3754
imp 3755 89
imp 3742 3756
imp 3727 3757
spec 3523 0 1222
spec 3758 51 3759
spec 231 289 1222
mp 3723 3760 3761
mp 3719 3762 1222
mp 390 1222 3763
= 5 397
imp 3765 89
* 401 289
s 3767
= 1154 3768
imp 3769 89
all 3770
imp 3771 89
* 1 3768
+ 3773 1152
= 391 3774
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 3772 3779
imp 3780 89
+ 401 1
= 3782 3469
imp 3783 89
all 3784
imp 3785 89
= 1508 3549
imp 3787 89
all 3788
imp 3789 89
* 1507 391
s 3791
= 7 3792
imp 3793 89
all 3794
imp 3795 89
* 1 3792
+ 3797 5
= 397 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 3796 3803
imp 3804 89
* 1507 127
s 3806
= 7 3807
imp 3808 89
all 3809
imp 3810 89
* 1 3807
+ 3812 5
= 289 3813
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
imp 3811 3818
imp 3819 89
imp 3805 3820
imp 3790 3821
* 1 454
imp 919 3520
imp 3628 3824
all 3825
spec 3826 6 1222
spec 3822 3823 3827
= 1508 6
imp 3829 89
all 3830
imp 3831 89
imp 1932 3832
spec 175 6 1222
spec 3833 397 3834
mp 1249 3835 1222
mp 3786 3828 3836
= 421 943
imp 3838 89
all 3839
imp 3840 89
* 233 391
s 3842
= 7 3843
imp 3844 89
all 3845
imp 3846 89
* 1 3843
+ 3848 5
= 397 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3847 3854
imp 3855 89
= 1253 3792
imp 3857 89
all 3858
imp 3859 89
+ 3797 1251
= 397 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3860 3866
imp 3867 89
imp 3856 3868
imp 3841 3869
= 169 1250
imp 3871 89
all 3872
imp 3873 89
* 401 397
s 3875
= 1316 3876
imp 3877 89
all 3878
imp 3879 89
* 1 3876
+ 3881 1314
= 454 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3880 3887
imp 3888 89
imp 919 3889
imp 3874 3890
all 3891
spec 3892 5 1222
spec 3870 1 3893
mp 1249 3894 1222
all 3826
s 1313
= 169 3897
imp 3898 89
all 3899
imp 3900 89
imp 3901 953
all 3902
all 3903
= 421 3549
imp 3905 89
all 3906
imp 3907 89
imp 366 3856
imp 3908 3909
imp 3904 3910
s 1357
= 169 3912
imp 3913 89
all 3914
imp 3915 89
* 168 943
s 3917
= 7 3918
imp 3919 89
all 3920
imp 3921 89
* 1 3918
+ 3923 5
= 1250 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3922 3929
imp 3930 89
imp 3931 919
imp 3916 3932
all 3933
all 3934
imp 3520 919
imp 3628 3936
imp 3935 3937
all 3938
* 168 1250
s 3940
= 7 3941
imp 3942 89
all 3943
imp 3944 89
* 1 3941
+ 3946 5
= 1313 3947
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 3945 3952
imp 3953 89
imp 3954 952
imp 809 3955
all 3956
all 3957
imp 824 952
imp 960 3959
imp 3958 3960
all 3961
all 3962
* 168 1313
s 3964
= 7 3965
imp 3966 89
all 3967
imp 3968 89
* 1 3965
+ 3970 5
= 1357 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3969 3976
imp 3977 89
= 1250 817
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 815 3983
imp 3984 89
imp 3978 3985
imp 809 3986
all 3987
all 3988
= 454 865
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 863 3994
imp 3995 89
imp 3996 3931
imp 960 3997
imp 3989 3998
all 3999
all 4000
all 4001
* 168 1357
s 4003
= 7 4004
imp 4005 89
all 4006
imp 4007 89
v n13
* 1 4004
+ 4010 5
= 4009 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 4008 4016
imp 4017 89
imp 4018 824
imp 809 4019
all 4020
all 4021
imp 967 3954
imp 960 4023
imp 4022 4024
all 4025
all 4026
all 4027
all 4028
v n14
= 4030 945
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
imp 942 4035
imp 4036 89
imp 4037 824
imp 809 4038
all 4039
all 4040
= 1357 817
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 815 4046
imp 4047 89
imp 967 4048
imp 960 4049
imp 4041 4050
all 4051
all 4052
all 4053
all 4054
all 4055
spec 976 289 1222
spec 4056 127 4057
spec 4029 112 4058
spec 4002 17 4059
spec 3963 2206 4060
spec 3939 5 4061
spec 3911 1 4062
mp 3896 4063 1222
mp 3473 4064 1222
mp 275 4065 1222
mp 3520 3895 4066
mp 3781 3837 4067
intro 4068
= 25 454
imp 4070 89
all 4071
imp 4072 89
imp 2094 89
imp 4074 1932
imp 121 4075
spec 210 5 1222
spec 4076 397 4077
= 421 6
imp 4079 89
all 4080
imp 4081 89
imp 4082 121
spec 624 5 1222
spec 4083 397 4084
mp 3473 4085 1222
mp 4073 4078 4086
mp 3766 4087 1222
mp 1249 4069 4088
mp 1166 1222 4089
intro 4090
* 17 1250
s 4092
+ 4093 1
s 6
* 4095 127
s 4096
= 4094 4097
imp 4098 89
all 4099
imp 4100 89
* 1 4097
+ 4102 4092
= 289 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4101 4108
imp 4109 89
subst 2867 5 397 1222 2869
s 3549
* 4112 127
s 4113
= 1253 4114
imp 4115 89
all 4116
imp 4117 89
* 1 4114
+ 4119 1251
= 289 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4118 4125
imp 4126 89
* 3469 112
s 4128
= 7 4129
imp 4130 89
all 4131
imp 4132 89
* 1 4129
+ 4134 5
= 127 4135
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
imp 4133 4140
imp 4141 89
+ 2206 1
= 4143 4129
imp 4144 89
all 4145
imp 4146 89
+ 4134 397
= 127 4148
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 4147 4153
imp 4154 89
+ 3469 1
* 3549 127
s 4157
= 4156 4158
imp 4159 89
all 4160
imp 4161 89
* 1 4158
+ 4163 454
= 289 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4162 4169
imp 4170 89
= 7 4158
imp 4172 89
all 4173
imp 4174 89
+ 4163 5
= 289 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
imp 4175 4181
imp 4182 89
= 397 1
imp 4183 4184
imp 4171 4185
* 3624 289
s 4187
= 169 4188
imp 4189 89
all 4190
imp 4191 89
* 1 4188
+ 4193 17
= 391 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4192 4199
imp 4200 89
= 7 4188
imp 4202 89
all 4203
imp 4204 89
+ 4193 5
= 391 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 4205 4211
imp 4212 89
imp 4213 104
imp 4201 4214
all 4215
= 169 3843
imp 4217 89
all 4218
imp 4219 89
+ 3848 17
= 397 4221
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 4220 4226
imp 4227 89
imp 3856 104
imp 4228 4229
all 4230
all 4231
= 454 347
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 345 4237
imp 4238 89
= 454 359
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 358 4244
imp 4245 89
imp 4246 104
imp 4239 4247
all 4248
all 4249
all 4250
spec 372 112 1222
spec 4251 17 4252
spec 4232 397 4253
spec 4216 391 4254
spec 4186 1 4255
* 3469 289
s 4257
= 4143 4258
imp 4259 89
all 4260
imp 4261 89
* 1 4258
+ 4263 397
= 391 4264
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
imp 4262 4269
imp 4270 89
= 4156 3469
imp 4272 89
all 4273
imp 4274 89
+ 3549 1
= 4276 3549
imp 4277 89
all 4278
imp 4279 89
* 3549 391
s 4281
= 7 4282
imp 4283 89
all 4284
imp 4285 89
* 1 4282
+ 4287 5
= 397 4288
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
imp 4286 4293
imp 4294 89
imp 4295 4183
imp 4280 4296
spec 3826 397 1222
spec 4297 391 4298
spec 92 2206 1222
mp 4275 4299 4300
mp 4271 4301 1222
mp 4155 4256 4302
= 169 738
imp 4304 89
all 4305
imp 4306 89
* 1 738
+ 4308 17
= 289 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 4307 4314
imp 4315 89
subst 4316 5 397 1222 1222
mp 4142 4303 4317
subst 4127 391 1 4318 1222
subst 4110 397 5 4111 4319
mp 1166 1222 4320
intro 4321
mp 3766 4091 4322
intro 4323
dne 4324
intro 4325
intro 4326
gen 4327
gen 4328
mp 3476 1222 4329
mp 3495 4330 1222
intro 4331
mp 3498 3764 4332
intro 4333
mp 3501 3705 4334
intro 4335
mp 3703 3704 4336
intro 4337
intro 4338
mp 3524 1222 1222
intro 4340
intro 4341
mp 3526 1222 4342
intro 4343
dne 4344
mp 3524 4339 4345
intro 4346
mp 3495 1222 1222
intro 4348
intro 4349
mp 3526 1222 4350
intro 4351
dne 4352
mp 3495 4347 4353
intro 4354
mp 3527 4355 1222
mp 3662 1222 4356
intro 4357
gen 4358
mp 3529 1222 4359
intro 4360
dne 4361
mp 3623 1222 4362
intro 4363
gen 4364
mp 3532 3593 4365
intro 4366
dne 4367
intro 4368
mp 900 1222 1222
intro 4370
intro 4371
mp 982 1222 4372
intro 4373
dne 4374
mp 900 4369 4375
intro 4376
mp 980 1222 1222
intro 4378
intro 4379
mp 982 1222 4380
intro 4381
dne 4382
mp 980 4377 4383
intro 4384
mp 983 1222 1222
intro 4386
intro 4387
mp 985 1222 4388
intro 4389
dne 4390
mp 983 4385 4391
intro 4392
mp 390 1222 1222
intro 4394
intro 4395
mp 985 1222 4396
intro 4397
dne 4398
mp 390 4393 4399
intro 4400
mp 986 4401 1222
mp 3507 1222 4402
intro 4403
gen 4404
mp 988 1222 4405
intro 4406
dne 4407
mp 3468 1222 4408
intro 4409
gen 4410
mp 991 1222 4411
intro 4412
dne 4413
intro 4414
gen 4415
gen 4416
gen 4417
mp 1023 3441 4418
intro 4419
* 233 397
s 4421
= 7 4422
imp 4423 89
all 4424
imp 4425 89
* 1 4422
+ 4427 5
= 454 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
imp 4426 4433
imp 4434 89
imp 4435 89
all 4436
imp 952 89
all 4438
imp 4439 89
= 1250 268
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 257 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
all 4450
spec 285 391 1222
spec 4451 289 4452
spec 4440 5 4453
= 169 4422
imp 4455 89
all 4456
imp 4457 89
+ 4427 17
= 454 4459
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 4458 4464
imp 4465 89
* 287 454
s 4467
= 7 4468
imp 4469 89
all 4470
imp 4471 89
* 1 4468
+ 4473 5
= 943 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 4472 4479
imp 4480 89
= 169 697
imp 4482 89
all 4483
imp 4484 89
* 1 697
+ 4486 17
= 391 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4485 4492
imp 4493 89
= 7 697
imp 4495 89
all 4496
imp 4497 89
+ 4486 5
= 391 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
imp 4498 4504
imp 4505 89
* 287 391
s 4507
= 169 4508
imp 4509 89
all 4510
imp 4511 89
* 1 4508
+ 4513 17
= 397 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 4512 4519
imp 4520 89
= 7 4508
imp 4522 89
all 4523
imp 4524 89
+ 4513 5
= 397 4526
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
imp 4525 4531
imp 4532 89
imp 4533 104
imp 4521 4534
* 290 397
s 4536
= 169 4537
imp 4538 89
all 4539
imp 4540 89
* 1 4537
+ 4542 17
= 454 4543
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 4541 4548
imp 4549 89
= 7 4537
imp 4551 89
all 4552
imp 4553 89
+ 4542 5
= 454 4555
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
imp 4554 4560
imp 4561 89
imp 4562 104
imp 4550 4563
all 4564
* 233 454
s 4566
= 169 4567
imp 4568 89
all 4569
imp 4570 89
* 1 4567
+ 4572 17
= 943 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4571 4578
imp 4579 89
= 7 4567
imp 4581 89
all 4582
imp 4583 89
+ 4572 5
= 943 4585
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 4584 4590
imp 4591 89
imp 4592 104
imp 4580 4593
all 4594
all 4595
= 1250 347
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
imp 345 4601
imp 4602 89
= 1250 359
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 358 4608
imp 4609 89
imp 4610 104
imp 4603 4611
all 4612
all 4613
all 4614
spec 372 289 1222
spec 4615 127 4616
spec 4596 17 4617
spec 4565 1 4618
spec 4535 5 4619
imp 4481 4533
imp 1304 4621
imp 904 3932
all 4623
spec 4624 17 1222
spec 4622 1 4625
mp 1233 4626 1222
mp 4435 4627 1222
mp 4506 4620 4628
mp 4494 4629 1222
subst 4481 1 5 4630 1222
mp 4466 1222 4631
intro 4632
gen 4633
mp 4437 4454 4634
intro 4635
dne 4636
intro 4637
intro 4638
intro 4639
gen 4640
gen 4641
gen 4642
gen 4643
gen 4644
gen 4645
gen 4646
mp 977 4420 4647
intro 4648
imp 681 640
imp 601 4650
all 4651
= 1783 5
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4652 4657
imp 4658 89
imp 4659 89
imp 601 4660
imp 4661 89
imp 4662 89
all 4663
+ 391 112
+ 4665 1
= 4666 5
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
imp 643 4671
imp 4672 89
imp 4673 89
imp 601 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
spec 653 113 1222
spec 4679 5 4680
imp 952 275
imp 453 4682
all 4683
all 4684
imp 4685 89
imp 575 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 919 872
imp 904 4695
all 4696
all 4697
imp 4698 89
all 4699
= 8 289
imp 4701 89
all 4702
imp 4703 89
imp 4704 640
imp 601 4705
all 4706
imp 952 872
imp 453 4708
all 4709
all 4710
imp 4711 89
all 4712
imp 4713 89
imp 2560 4714
imp 4707 4715
imp 601 4716
= 2644 5
imp 4718 89
all 4719
imp 4720 89
imp 3931 872
imp 809 4722
all 4723
all 4724
imp 4725 89
all 4726
imp 4727 89
imp 4721 4728
imp 643 4729
imp 601 4730
all 4731
+ 454 1
= 4733 5
imp 4734 89
all 4735
imp 4736 89
= 1313 817
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 815 4742
imp 4743 89
imp 4744 872
imp 809 4745
all 4746
all 4747
imp 4748 89
all 4749
imp 4750 89
imp 4737 4751
imp 643 4752
imp 601 4753
all 4754
all 4755
spec 885 127 1222
spec 4756 112 4757
spec 4732 17 4758
spec 4717 1 4759
mp 601 4760 1222
mp 4652 4761 1222
= 1777 1782
imp 4763 89
all 4764
imp 4765 89
= 1791 4665
imp 4767 89
all 4768
imp 4769 89
imp 4670 2560
imp 4770 4771
= 2644 17
imp 4773 89
all 4774
imp 4775 89
imp 108 4721
imp 4776 4777
all 4778
spec 125 127 1222
spec 4779 1770 4780
spec 4772 1 4781
= 1770 1770
spec 4764 5 1222
refl 1770
law 4785
mp 4783 4784 4786
intro 4787
mp 4766 4782 4788
mp 4656 4789 1222
mp 2058 4762 4790
= 2921 1271
imp 4792 89
all 4793
imp 4794 89
+ 1276 289
= 17 4796
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
imp 4795 4801
imp 4802 89
imp 3931 275
imp 1249 4804
all 4805
all 4806
imp 4807 89
imp 4803 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
* 290 112
s 4817
= 288 4818
imp 4819 89
all 4820
imp 4821 89
* 1 4818
+ 4823 127
= 5 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4822 4829
imp 4830 89
= 127 3513
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
imp 3511 4836
imp 4837 89
= 112 3513
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 3511 4843
imp 4844 89
imp 4838 4845
imp 453 4846
all 4847
all 4848
imp 4849 89
imp 4831 4850
imp 4851 89
imp 4852 89
all 4853
imp 4704 729
imp 601 4855
all 4856
= 8 391
imp 4858 89
all 4859
imp 4860 89
imp 4861 795
imp 601 4862
all 4863
* 392 127
s 4865
= 169 4866
imp 4867 89
all 4868
imp 4869 89
* 1 4866
+ 4871 17
= 5 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4870 4877
imp 4878 89
= 289 817
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 815 4884
imp 4885 89
imp 4886 831
imp 1249 4887
all 4888
all 4889
imp 4890 89
imp 4879 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 636 4896
imp 4864 4897
imp 791 4898
imp 636 685
imp 601 4900
all 4901
= 5 4487
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 4485 4907
imp 4908 89
= 391 912
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 910 4914
imp 4915 89
= 112 912
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 910 4921
imp 4922 89
imp 4916 4923
imp 809 4924
all 4925
all 4926
imp 4927 89
imp 4909 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 681 4933
imp 4902 4934
imp 677 4935
all 4936
spec 847 1 1222
spec 846 5 4938
spec 4937 112 4939
spec 4899 17 4940
mp 597 4941 1222
mp 4857 4942 1222
= 4666 17
imp 4944 89
all 4945
imp 4946 89
= 113 4665
imp 4948 89
all 4949
imp 4950 89
+ 397 127
= 128 4952
imp 4953 89
all 4954
imp 4955 89
+ 4952 1
= 4957 5
imp 4958 89
all 4959
imp 4960 89
imp 4961 857
imp 4956 4962
spec 2061 1782 2062
spec 4963 5 4964
+ 17 289
= 4966 1782
spec 4949 289 1222
spec 1618 289 1619
mp 4967 4968 4969
intro 4970
mp 4951 4965 4971
mp 4947 4972 1222
mp 117 4943 4973
+ 392 1
* 2206 5
s 4976
= 4975 4977
imp 4978 89
all 4979
imp 4980 89
* 1 4977
+ 4982 391
= 17 4983
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 4981 4988
imp 4989 89
= 169 943
imp 4991 89
all 4992
imp 4993 89
imp 3954 275
imp 4994 4995
all 4996
all 4997
imp 4998 89
imp 4990 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
spec 5005 1 1222
imp 952 4845
imp 453 5009
all 5010
all 5011
imp 5012 89
imp 4831 5013
imp 5014 89
spec 4811 17 1222
mp 4831 1222 1222
= 421 454
imp 5018 89
all 5019
imp 5020 89
= 289 3849
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 3847 5026
imp 5027 89
= 127 3849
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 3847 5033
imp 5034 89
imp 5028 5035
imp 5021 5036
= 289 912
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 910 5042
imp 5043 89
imp 4916 5044
imp 4994 5045
all 5046
spec 5047 5 1222
spec 5037 1 5048
mp 453 5049 1222
* 233 943
s 5051
= 7 5052
imp 5053 89
all 5054
imp 5055 89
* 1 5052
+ 5057 5
= 1250 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5056 5063
imp 5064 89
imp 5065 5028
imp 5021 5066
imp 3954 4916
imp 4994 5068
all 5069
spec 5070 5 1222
spec 5067 1 5071
mp 453 5072 1222
mp 952 5073 1222
mp 4838 5050 5074
intro 5075
intro 5076
gen 5077
gen 5078
mp 5012 5017 5079
intro 5080
mp 5015 5016 5081
intro 5082
mp 4813 5008 5083
intro 5084
intro 5085
mp 4849 1222 1222
intro 5087
intro 5088
mp 4851 1222 5089
intro 5090
dne 5091
mp 4849 5086 5092
intro 5093
intro 5017
intro 5095
mp 4851 1222 5096
intro 5097
dne 5098
mp 4831 5094 5099
intro 5100
mp 4852 5101 1222
mp 5007 1222 5102
intro 5103
gen 5104
mp 4854 4974 5105
intro 5106
dne 5107
mp 4816 1222 5108
intro 5109
gen 5110
mp 4700 4791 5111
intro 5112
dne 5113
intro 5114
mp 4656 1222 1222
intro 5116
intro 5117
mp 4658 1222 5118
intro 5119
dne 5120
mp 4656 5115 5121
intro 5122
mp 4652 1222 1222
intro 5124
intro 5125
mp 4658 1222 5126
intro 5127
dne 5128
mp 4652 5123 5129
intro 5130
mp 4659 1222 1222
intro 5132
intro 5133
mp 4661 1222 5134
intro 5135
dne 5136
mp 4659 5131 5137
intro 5138
mp 601 1222 1222
intro 5140
intro 5141
mp 4661 1222 5142
intro 5143
dne 5144
mp 601 5139 5145
intro 5146
mp 4662 5147 1222
mp 4694 1222 5148
intro 5149
gen 5150
mp 4664 4681 5151
intro 5152
dne 5153
gen 5154
gen 5155
gen 5156
gen 5157
mp 936 4649 5158
intro 5159
= 169 127
imp 5161 89
all 5162
imp 5163 89
imp 919 4845
imp 5164 5165
all 5166
all 5167
imp 5168 89
all 5169
imp 5170 89
imp 636 5171
all 5172
spec 5172 5 1222
spec 92 5 1222
mp 2802 5174 5175
intro 5176
= 169 287
imp 5178 89
all 5179
imp 5180 89
imp 5181 5165
all 5182
all 5183
imp 5184 89
all 5185
imp 5186 89
imp 736 5187
imp 5172 5188
all 5189
imp 516 873
all 5191
all 5192
imp 5193 89
all 5194
imp 5195 89
imp 2184 5196
ind 5172
= 0 268
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 257 5203
imp 5204 89
imp 3520 5205
imp 516 5206
all 5207
all 5208
spec 5194 0 1222
mp 5209 5210 3429
intro 5211
intro 5212
mp 5197 5198 5213
mp 636 1222 1222
= 169 290
imp 5216 89
all 5217
imp 5218 89
imp 952 831
imp 5219 5220
all 5221
all 5222
imp 5223 89
all 5224
imp 5225 89
imp 3856 89
all 5227
imp 919 89
all 5229
imp 5230 89
= 943 268
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
imp 257 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
all 5241
spec 285 289 1222
spec 5242 127 5243
spec 5231 5 5244
imp 3931 4923
imp 396 5246
all 5247
all 5248
imp 5249 89
all 5250
imp 5251 89
* 287 289
s 5253
= 169 5254
imp 5255 89
all 5256
imp 5257 89
* 1 5254
+ 5259 17
= 5 5260
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
imp 5258 5265
imp 5266 89
imp 5044 4923
imp 904 5268
all 5269
all 5270
imp 5271 89
imp 5267 5272
imp 5273 89
imp 5274 89
all 5275
= 227 289
imp 5277 89
all 5278
imp 5279 89
imp 4704 1400
imp 601 5281
all 5282
* 290 391
s 5284
= 169 5285
imp 5286 89
all 5287
imp 5288 89
* 1 5285
+ 5290 17
= 5 5291
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 5289 5296
imp 5297 89
= 391 945
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 942 5303
imp 5304 89
= 112 945
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 942 5310
imp 5311 89
imp 5305 5312
imp 453 5313
all 5314
all 5315
imp 5316 89
imp 5298 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 4704 5322
imp 5283 5323
imp 5280 5324
= 227 391
imp 5326 89
all 5327
imp 5328 89
= 59 397
imp 5330 89
all 5331
imp 5332 89
imp 636 5333
imp 601 5334
all 5335
= 5 4459
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
imp 4458 5341
imp 5342 89
= 397 3924
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 3922 5348
imp 5349 89
= 112 3924
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
imp 3922 5355
imp 5356 89
imp 5350 5357
imp 809 5358
all 5359
all 5360
imp 5361 89
imp 5343 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 4861 5367
imp 5336 5368
imp 5329 5369
all 5370
= 454 817
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 815 5376
imp 5377 89
imp 5378 831
imp 809 5379
all 5380
all 5381
imp 5382 89
imp 805 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 636 5388
imp 798 5389
imp 791 5390
all 5391
all 5392
spec 847 5 1222
spec 5393 112 5394
spec 5371 17 5395
spec 5325 1 5396
mp 677 5397 1222
= 8 397
imp 5399 89
all 5400
imp 5401 89
imp 5402 1400
imp 601 5403
spec 5404 1 1222
mp 601 5405 1222
= 128 391
imp 5407 89
all 5408
imp 5409 89
= 25 289
imp 5411 89
all 5412
imp 5413 89
imp 2058 108
imp 5414 5415
spec 125 1 1222
spec 124 112 5417
spec 5416 289 5418
mp 681 5419 1222
mp 5410 5420 1222
mp 4861 5406 5421
intro 5422
intro 5423
gen 5424
mp 688 5398 5425
= 2644 127
imp 5427 89
all 5428
imp 5429 89
imp 4737 108
imp 4073 5431
spec 124 391 5417
spec 5432 112 5433
* 287 397
s 5435
= 7 5436
imp 5437 89
all 5438
imp 5439 89
* 1 5436
+ 5441 5
= 454 5442
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
imp 5440 5447
imp 5448 89
= 8 454
imp 5450 89
all 5451
imp 5452 89
imp 5449 5453
= 8 943
imp 5455 89
all 5456
imp 5457 89
imp 952 5458
all 5459
= 8 1250
imp 5461 89
all 5462
imp 5463 89
imp 4447 5464
all 5465
all 5466
spec 852 391 1222
spec 5467 289 5468
spec 5460 17 5469
spec 5454 1 5470
mp 3856 5471 1222
mp 5402 5434 5472
mp 5430 5473 1222
mp 681 5426 5474
imp 3954 5312
imp 2210 5476
all 5477
all 5478
imp 5479 89
all 5480
imp 5481 89
spec 5480 1 1222
= 5 289
imp 5484 89
= 421 397
imp 5486 89
all 5487
imp 5488 89
= 391 4585
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 4584 5494
imp 5495 89
= 127 4585
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
imp 4584 5501
imp 5502 89
imp 5496 5503
imp 5489 5504
= 289 3924
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 3922 5510
imp 5511 89
imp 5350 5512
imp 1249 5513
all 5514
spec 5515 5 1222
spec 5505 1 5516
mp 904 5517 1222
* 233 1250
s 5519
= 7 5520
imp 5521 89
all 5522
imp 5523 89
* 1 5520
+ 5525 5
= 1313 5526
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
imp 5524 5531
imp 5532 89
imp 5533 5496
imp 5489 5534
imp 3978 5350
imp 1249 5536
all 5537
spec 5538 5 1222
spec 5535 1 5539
mp 904 5540 1222
mp 3931 5541 1222
mp 5044 5518 5542
intro 5543
= 25 391
imp 5545 89
all 5546
imp 5547 89
spec 4076 289 4077
spec 4083 289 4084
mp 396 5550 1222
mp 5548 5549 5551
mp 5485 5552 1222
mp 904 5544 5553
mp 4923 1222 5554
intro 5555
* 6 454
s 5557
= 169 5558
imp 5559 89
all 5560
imp 5561 89
* 1 5558
+ 5563 17
= 127 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5562 5569
imp 5570 89
subst 2867 5 289 1222 2869
* 392 943
s 5573
= 7 5574
imp 5575 89
all 5576
imp 5577 89
* 1 5574
+ 5579 5
= 1250 5580
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
imp 5578 5585
imp 5586 89
* 2206 454
s 5588
= 7 5589
imp 5590 89
all 5591
imp 5592 89
* 1 5589
+ 5594 5
= 127 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 5593 5600
imp 5601 89
= 288 5574
imp 5603 89
all 5604
imp 5605 89
+ 5579 127
= 1250 5607
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 5606 5612
imp 5613 89
* 2206 1250
s 5615
= 2921 5616
imp 5617 89
all 5618
imp 5619 89
* 1 5616
+ 5621 289
= 1313 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 5620 5627
imp 5628 89
= 7 5616
imp 5630 89
all 5631
imp 5632 89
+ 5621 5
= 1313 5634
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
imp 5633 5639
imp 5640 89
imp 5641 2591
imp 5629 5642
* 3469 1313
s 5644
= 169 5645
imp 5646 89
all 5647
imp 5648 89
* 1 5645
+ 5650 17
= 1357 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 5649 5656
imp 5657 89
= 7 5645
imp 5659 89
all 5660
imp 5661 89
+ 5650 5
= 1357 5663
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
imp 5662 5668
imp 5669 89
imp 5670 104
imp 5658 5671
all 5672
* 233 1357
s 5674
= 169 5675
imp 5676 89
all 5677
imp 5678 89
* 1 5675
+ 5680 17
= 4009 5681
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
imp 5679 5686
imp 5687 89
= 7 5675
imp 5689 89
all 5690
imp 5691 89
+ 5680 5
= 4009 5693
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
imp 5692 5698
imp 5699 89
imp 5700 104
imp 5688 5701
all 5702
all 5703
= 4030 347
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 345 5709
imp 5710 89
= 4030 359
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
imp 358 5716
imp 5717 89
imp 5718 104
imp 5711 5719
all 5720
all 5721
all 5722
spec 372 943 1222
spec 5723 454 5724
spec 5704 289 5725
spec 5673 112 5726
spec 5643 1 5727
mp 5614 5728 1222
mp 5587 5729 1222
subst 5602 112 1 5730 1222
intro 5731
* 6 1250
s 5733
= 169 5734
imp 5735 89
all 5736
imp 5737 89
* 1 5734
+ 5739 17
= 1313 5740
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 5738 5745
imp 5746 89
= 1 391
refl 289
law 5749
subst 5748 289 5 5572 5750
subst 5747 5 289 5751 1222
mp 5587 5732 5752
subst 5571 289 5 5572 5753
mp 4923 1222 5754
intro 5755
mp 5485 5556 5756
intro 5757
dne 5758
intro 5759
intro 5760
gen 5761
gen 5762
mp 5249 5483 5763
intro 5764
intro 5765
mp 5271 1222 1222
intro 5767
intro 5768
mp 5273 1222 5769
intro 5770
dne 5771
mp 5271 5766 5772
intro 5773
mp 5267 1222 1222
intro 5775
intro 5776
mp 5273 1222 5777
intro 5778
dne 5779
mp 5267 5774 5780
intro 5781
mp 5274 5782 1222
mp 5482 1222 5783
intro 5784
gen 5785
mp 5276 5475 5786
intro 5787
dne 5788
mp 5252 1222 5789
intro 5790
gen 5791
mp 5228 5245 5792
intro 5793
dne 5794
mp 5226 1222 5795
intro 5796
gen 5797
mp 5170 5215 5798
intro 5799
dne 5800
intro 5801
= 25 168
imp 5803 89
all 5804
imp 5805 89
imp 186 108
imp 5806 5807
spec 124 193 5417
spec 5808 17 5809
spec 102 1 1222
mp 102 5810 5811
mp 736 5812 1222
mp 636 5802 5813
intro 5814
intro 5815
gen 5816
mp 5190 5214 5817
mp 5173 5177 5818
intro 5819
intro 5820
intro 5821
gen 5822
gen 5823
gen 5824
gen 5825
mp 886 5160 5826
intro 5827
mp 272 1222 1222
intro 5829
intro 5830
mp 274 1222 5831
intro 5832
dne 5833
+ 5 267
= 5835 127
spec 5412 267 1222
* 5 341
+ 17 5838
= 5839 1
refl 127
law 5841
subst 1401 127 268 1222 5842
spec 3146 267 3147
subst 5840 268 127 5843 5844
mp 5836 5837 5845
intro 5846
mp 5414 1222 5847
intro 5848
gen 5849
mp 271 5834 5850
intro 5851
dne 5852
intro 5853
gen 5854
gen 5855
gen 5856
gen 5857
mp 853 5828 5858
intro 5859
= 7 127
imp 5861 89
all 5862
imp 5863 89
* 6 289
s 5865
* 5866 1
* 5254 17
s 5868
= 5867 5869
imp 5870 89
all 5871
imp 5872 89
imp 5864 5873
all 5874
imp 5875 89
all 5876
imp 204 685
imp 601 5878
all 5879
* 6 391
s 5881
* 5882 1
* 3843 17
s 5884
= 5883 5885
imp 5886 89
all 5887
imp 5888 89
imp 736 5889
all 5890
imp 5891 89
all 5892
imp 5893 89
imp 5880 5894
imp 677 5895
spec 753 17 1222
spec 5896 5 5897
mp 791 5898 1222
mp 798 5899 1222
= 421 5254
imp 5901 89
all 5902
imp 5903 89
+ 5259 112
= 5 5905
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
imp 5904 5910
imp 5911 89
imp 919 4923
imp 904 5913
all 5914
all 5915
imp 5916 89
imp 5912 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
* 341 5
s 5923
* 340 289
+ 5925 17
* 5924 5926
+ 289 5927
= 5928 347
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
imp 345 5933
imp 5934 89
* 5285 112
s 5936
* 5284 397
+ 5938 127
* 5937 5939
+ 397 5940
= 5941 817
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 815 5946
imp 5947 89
imp 824 5948
imp 809 5949
all 5950
all 5951
imp 5952 89
imp 5935 5953
imp 5954 89
s 258
* 252 127
+ 5957 5
* 5956 5958
+ 127 5959
spec 5920 5960 1222
= 25 340
imp 5962 89
all 5963
imp 5964 89
imp 121 4082
spec 175 5 1222
spec 5966 252 5967
= 128 340
imp 5969 89
all 5970
imp 5971 89
= 25 127
imp 5973 89
all 5974
imp 5975 89
= 113 289
imp 5977 89
all 5978
imp 5979 89
imp 2058 121
imp 5980 5981
= 128 17
imp 5983 89
all 5984
imp 5985 89
imp 108 857
imp 5986 5987
all 5988
spec 125 5 1222
spec 5989 112 5990
spec 5982 252 5991
mp 5976 5992 1222
+ 3728 1
= 5994 340
imp 5995 89
all 5996
imp 5997 89
= 128 3728
imp 5999 89
all 6000
imp 6001 89
* 51 289
= 1777 6003
imp 6004 89
all 6005
imp 6006 89
+ 6003 1
= 6008 5
imp 6009 89
all 6010
imp 6011 89
imp 6012 2058
imp 6007 6013
spec 2563 1826 2564
spec 6014 252 6015
= 112 1826
spec 2592 1826 2593
= 1 3728
spec 56 112 1222
refl 1826
law 6021
subst 6019 1826 112 6020 6022
mp 6017 6018 6023
mp 6002 6016 6024
= 227 287
imp 6026 89
all 6027
imp 6028 89
= 6008 295
imp 6030 89
all 6031
imp 6032 89
imp 2058 6033
imp 6029 6034
= 227 290
imp 6036 89
all 6037
imp 6038 89
+ 1824 1
= 6040 474
imp 6041 89
all 6042
imp 6043 89
imp 108 6044
imp 6039 6045
all 6046
= 6040 148
imp 6048 89
all 6049
imp 6050 89
imp 108 6051
imp 791 6052
all 6053
all 6054
spec 157 51 1222
spec 6055 168 6056
spec 6047 112 6057
spec 6035 112 6058
mp 2007 6059 2013
mp 1765 6060 2663
mp 5998 6025 6061
mp 5972 5993 6062
mp 5965 5968 6063
mp 345 1222 6064
* 1 5958
+ 6066 127
* 6067 253
+ 6068 5
= 5960 6069
spec 5930 6067 1222
s 768
* 6072 5926
+ 289 6073
* 1 5926
+ 6075 289
* 6076 341
+ 6077 17
= 6074 6078
* 5254 1
s 6080
* 5253 391
+ 6082 5
* 6081 6083
+ 391 6084
* 1 6083
+ 6086 391
* 6087 5254
+ 6088 5
= 6085 6089
all 6090
* 5285 1
s 6092
* 5284 17
+ 6094 5
* 6093 6095
+ 17 6096
* 1 6095
+ 6098 17
* 6099 5285
+ 6100 5
= 6097 6101
all 6102
all 6103
spec 766 252 1222
spec 6104 127 6105
spec 6091 5 6106
spec 6079 1 6107
mp 6070 6071 6108
intro 6109
mp 5932 6065 6110
intro 6111
mp 5935 1222 6112
* 811 1
= 6114 5940
imp 6115 89
all 6116
imp 6117 89
* 4422 1
= 6119 5
imp 6120 89
all 6121
imp 6122 89
+ 454 5
= 6124 4459
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 4458 6129
imp 6130 89
imp 6123 6131
imp 4466 6132
+ 6082 112
* 5869 6134
= 169 4468
imp 6136 89
all 6137
imp 6138 89
+ 4473 17
= 943 6140
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
imp 6139 6145
imp 6146 89
* 4468 1
= 6148 5
imp 6149 89
all 6150
imp 6151 89
+ 943 5
= 6153 6140
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
imp 6139 6158
imp 6159 89
imp 6152 6160
imp 6147 6161
all 6162
= 169 5052
imp 6164 89
all 6165
imp 6166 89
+ 5057 17
= 1250 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6167 6173
imp 6174 89
* 5052 1
= 6176 5
imp 6177 89
all 6178
imp 6179 89
+ 1250 5
= 6181 6168
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
imp 6167 6186
imp 6187 89
imp 6180 6188
imp 6175 6189
all 6190
all 6191
= 1313 347
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
imp 345 6197
imp 6198 89
+ 1313 5
= 6200 347
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 345 6205
imp 6206 89
imp 772 6207
imp 6199 6208
all 6209
all 6210
all 6211
spec 786 391 1222
spec 6212 289 6213
spec 6192 5 6214
spec 6163 1 6215
spec 6133 6135 6216
mp 824 6217 1222
= 6114 5937
imp 6219 89
all 6220
imp 6221 89
* 392 397
s 6223
* 6224 127
s 6225
= 6119 6226
imp 6227 89
all 6228
imp 6229 89
* 6226 5
= 6119 6231
imp 6232 89
all 6233
imp 6234 89
imp 6230 6235
= 6148 17
imp 6237 89
all 6238
imp 6239 89
= 6148 69
imp 6241 89
all 6242
imp 6243 89
imp 6240 6244
all 6245
spec 621 5866 1222
spec 6246 5869 6247
spec 6236 6134 6248
= 7 391
imp 6250 89
all 6251
imp 6252 89
* 6 397
s 6254
* 6255 1
= 6256 6226
imp 6257 89
all 6258
imp 6259 89
imp 6253 6260
spec 6261 5 1222
mp 809 6262 1222
mp 6222 6249 6263
mp 6118 6218 6264
intro 6265
intro 6266
gen 6267
gen 6268
mp 5952 6113 6269
intro 6270
mp 5955 5961 6271
intro 6272
mp 5922 1222 6273
intro 6274
gen 6275
mp 5877 5900 6276
intro 6277
dne 6278
intro 6279
intro 6280
intro 6281
gen 6282
gen 6283
gen 6284
gen 6285
mp 848 5860 6286
intro 6287
mp 345 1222 1222
intro 6289
intro 6290
mp 353 1222 6291
intro 6292
dne 6293
mp 345 1222 6294
mp 351 1222 1222
intro 6296
intro 6297
mp 353 1222 6298
intro 6299
dne 6300
= 1796 5905
imp 6302 89
all 6303
imp 6304 89
= 6080 17
imp 6306 89
all 6307
+ 397 112
+ 5290 127
= 6309 6310
imp 6311 89
all 6312
imp 6313 89
* 8 5254
+ 6315 112
= 1796 6316
spec 6312 8 1222
* 18 5285
+ 6319 127
= 1617 6320
* 5 5254
+ 6322 112
= 1 397
refl 391
law 6325
subst 6324 391 6323 1222 6326
* 17 5285
+ 6328 127
+ 6329 1
= 6330 6320
* 5285 5
= 1 6332
refl 6080
law 6334
subst 6333 6080 17 1222 6335
subst 1209 17 6080 6336 3099
+ 6329 6332
= 6338 1
* 127 289
* 1 6340
* 5 6340
+ 1024 112
+ 6342 6343
+ 5 6344
+ 2292 6345
+ 6341 6346
+ 1 6347
= 1 6320
= 6320 1
+ 6342 1024
+ 5 6351
+ 2292 6352
+ 6341 6353
+ 1 6354
+ 6355 112
* 289 391
* 5 6357
* 17 6357
* 17 391
+ 6359 6360
+ 17 6361
+ 517 6362
+ 6358 6363
+ 5 6364
+ 6365 127
= 6366 1
+ 6354 112
+ 1 6368
+ 6364 127
+ 5 6370
= 6371 8
= 6370 1
+ 6353 112
+ 6341 6374
+ 6363 127
+ 6358 6376
+ 6358 1
= 6377 6378
= 6376 1
+ 6352 112
+ 2292 6381
+ 6362 127
+ 517 6383
+ 517 1
= 6384 6385
= 6383 1
+ 6351 112
+ 5 6388
+ 6361 127
+ 17 6390
= 6391 25
+ 6361 1
+ 6360 1
+ 6359 6394
= 6393 6395
* 391 397
* 112 6397
+ 6398 5
+ 6399 1
+ 6398 8
= 6400 6401
all 6402
spec 23 6342 1222
spec 6403 1024 6404
spec 6396 112 6405
refl 6389
law 6407
subst 6392 6388 6344 6406 6408
+ 6362 1
+ 17 6393
= 6410 6411
+ 112 8
= 159 6413
all 6414
spec 23 5 1222
spec 6415 6351 6416
spec 6412 112 6417
subst 6387 6389 6345 6409 6418
refl 6382
law 6420
subst 6386 6381 6345 6419 6421
+ 6363 1
+ 517 6410
= 6423 6424
* 17 397
+ 6426 5
+ 6427 1
+ 6426 8
= 6428 6429
all 6430
spec 23 2292 1222
spec 6431 6352 6432
spec 6425 112 6433
subst 6380 6382 6346 6422 6434
refl 6375
law 6436
subst 6379 6374 6346 6435 6437
+ 6364 1
+ 6358 6423
= 6439 6440
* 17 6397
+ 6442 5
+ 6443 1
+ 6442 8
= 6444 6445
all 6446
spec 23 6341 1222
spec 6447 6353 6448
spec 6441 112 6449
subst 6373 6375 6347 6438 6450
refl 6369
law 6452
subst 6372 6368 6347 6451 6453
+ 6365 1
+ 5 6439
= 6455 6456
spec 23 1 1222
spec 22 6354 6458
spec 6457 112 6459
subst 6367 6369 6348 6454 6460
= 6320 2367
= 6319 1
+ 6340 289
+ 51 6464
* 13 6465
+ 5 17
+ 6357 391
+ 51 6468
* 6467 6469
= 6470 1
+ 6341 2292
+ 1 6472
+ 6473 6352
+ 6358 517
+ 5 6475
+ 6476 6362
= 6477 1
+ 6472 6352
+ 1 6479
+ 6475 6362
+ 5 6481
= 6482 8
+ 6475 1
+ 6358 6385
= 6484 6485
spec 6447 2292 6448
spec 6486 6352 6487
refl 6480
law 6489
subst 6483 6479 6354 6488 6490
+ 6476 1
+ 5 6484
= 6492 6493
spec 22 6472 6458
spec 6494 6352 6495
subst 6478 6480 6355 6491 6496
* 1 6465
* 5 6465
+ 6498 6499
* 5 6469
* 17 6469
+ 6501 6502
= 6503 1
+ 6473 6499
+ 6476 6502
= 6506 6492
= 6502 1
* 5 6464
+ 2742 6509
* 17 6468
+ 2907 6511
= 6512 1
+ 5 6509
+ 17 6511
= 6515 25
+ 6357 1
* 17 6517
+ 6359 70
= 6518 6519
* 112 8
+ 148 610
= 6521 6522
all 6523
spec 74 5 1222
spec 6524 6340 6525
spec 6520 289 6526
refl 6514
law 6528
subst 6516 6509 6351 6527 6529
+ 1 6511
= 6512 6531
spec 53 5 1222
refl 6510
law 6534
subst 6532 2742 5 6533 6535
subst 6513 6514 6352 6530 6536
* 17 227
+ 2907 70
= 6538 6539
spec 6524 51 6525
spec 6540 6464 6541
subst 6508 6510 6352 6537 6542
refl 6505
law 6544
subst 6507 6499 6352 6543 6545
+ 1 6502
= 6503 6547
= 6501 1
* 1 6464
+ 52 6550
* 5 6468
+ 2742 6552
= 6553 1
+ 1 6550
+ 5 6552
= 6556 8
* 5 6517
+ 6358 59
= 6558 6559
spec 73 6340 2761
spec 6560 289 6561
refl 6555
law 6563
subst 6557 6550 6472 6562 6564
+ 1 6552
= 6553 6566
refl 6551
law 6568
subst 6567 52 1 2748 6569
subst 6554 6555 6473 6565 6570
spec 2760 6464 2762
subst 6549 6551 6473 6571 6572
refl 6500
law 6574
subst 6548 6498 6473 6573 6575
subst 6504 6505 6474 6546 6576
* 6467 1
+ 59 70
= 6578 6579
spec 80 1 1222
spec 79 5 6581
spec 6580 6465 6582
subst 6471 6500 6474 6577 6583
subst 6471 6474 6355 6497 6584
* 13 5254
* 6467 5285
= 6587 6578
= 5285 1
+ 6464 51
+ 6468 51
= 6591 1
+ 51 289
+ 6340 6593
+ 6357 227
+ 51 6517
= 6595 6596
+ 6397 8
+ 6397 1
+ 5 6599
= 6598 6600
all 6601
spec 34 6340 1222
spec 6602 51 6603
spec 6597 289 6604
+ 289 51
+ 6340 6606
+ 391 51
+ 6357 6608
= 6609 6517
+ 1 391
= 1791 6611
spec 15 289 1222
spec 6612 51 6613
refl 6607
law 6615
subst 6610 6606 6593 6614 6616
+ 6468 1
+ 6357 1791
= 6618 6619
+ 6397 5
+ 6621 1
= 6622 6598
all 6623
spec 23 6340 1222
spec 6624 289 6625
spec 6620 51 6626
subst 6592 6607 6594 6617 6627
subst 6592 6594 6465 6605 6628
s 6464
= 1 6591
+ 6464 0
s 6632
+ 6468 0
s 6634
= 6635 193
add0 6464
law 6637
refl 6633
law 6639
subst 6636 6632 6464 6638 6640
addS 6464 0
law 6642
subst 6592 6633 6630 6641 6643
refl 6590
law 6645
subst 6631 6590 6630 6644 6646
= 5285 193
= 5284 1
+ 51 127
* 6650 289
* 6593 391
= 6652 1
+ 289 6340
spec 6612 6340 6613
+ 6003 6340
* 51 391
+ 6657 6357
+ 1 6357
= 6658 6659
spec 56 289 1222
refl 6656
law 6662
subst 6660 6003 289 6661 6663
* 6593 1
+ 55 2405
= 6665 6666
spec 1848 127 1849
spec 6667 289 6668
subst 6653 6656 6654 6664 6669
subst 6653 6654 6464 6655 6670
* 1 391
= 5284 6672
= 290 1
+ 127 51
+ 1 289
= 1777 6676
spec 15 127 1222
spec 6677 51 6678
= 1 6606
= 6606 1
+ 127 0
s 6682
+ 289 0
s 6684
= 6685 193
add0 127
law 6687
refl 6683
law 6689
subst 6686 6682 127 6688 6690
addS 127 0
law 6692
subst 6681 6683 287 6691 6693
refl 6675
law 6695
subst 6680 6675 287 6694 6696
subst 6674 6675 6650 6679 6697
refl 5253
law 6699
subst 6673 287 6650 6698 6700
subst 6649 6651 6464 6671 6701
refl 5254
law 6703
subst 6648 5253 6464 6702 6704
subst 6589 6630 6590 6647 6705
subst 6589 6590 6465 6629 6706
refl 6586
law 6708
subst 6588 5254 6465 6707 6709
= 6319 5290
spec 3146 1 3147
refl 6315
law 6713
subst 6711 8 13 6712 6714
subst 6463 6586 6466 6710 6715
subst 6463 6466 6355 6585 6716
refl 6316
law 6718
subst 6462 6315 6355 6717 6719
subst 6350 6356 6348 6461 6720
subst 6349 6316 6348 6721 6719
+ 6345 6473
+ 6360 127
+ 6359 6724
+ 17 6725
+ 6726 6476
= 6727 1
+ 2292 6344
+ 6341 6729
+ 1 6730
+ 5 6731
+ 517 6725
+ 6358 6733
+ 5 6734
+ 17 6735
= 6736 1
+ 5 6730
+ 1 6738
+ 17 6734
+ 5 6740
= 6741 8
= 6740 1
+ 5 6729
+ 6341 6744
+ 17 6733
+ 6358 6746
= 6747 6378
+ 17 6385
+ 517 25
= 6749 6750
+ 5 113
= 6413 6752
all 6753
spec 34 5 1222
spec 6754 2292 6755
spec 6751 6344 6756
refl 6745
law 6758
subst 6748 6744 6346 6757 6759
+ 17 6378
+ 6358 25
= 6761 6762
spec 6754 6341 6755
spec 6763 6729 6764
subst 6743 6745 6347 6760 6765
refl 6739
law 6767
subst 6742 6738 6347 6766 6768
spec 6754 1 6755
spec 32 6730 6770
subst 6737 6739 6348 6769 6771
+ 6344 6473
+ 5 6773
+ 6725 6476
+ 17 6775
= 6776 25
= 6775 1
+ 2292 6343
+ 6341 6779
+ 1 6780
+ 6342 6781
+ 517 6724
+ 6358 6783
+ 5 6784
+ 6359 6785
= 6786 1
+ 6342 6780
+ 1 6788
+ 6359 6784
+ 5 6790
= 6791 8
= 6790 1
+ 6342 6779
+ 6341 6794
+ 6359 6783
+ 6358 6796
= 6797 6378
+ 6359 6385
+ 6359 1
+ 517 6800
= 6799 6801
+ 6398 1
+ 5 6803
= 6401 6804
all 6805
spec 34 6342 1222
spec 6806 2292 6807
spec 6802 6343 6808
refl 6795
law 6810
subst 6798 6794 6729 6809 6811
+ 6359 6378
+ 6358 6800
= 6813 6814
spec 6806 6341 6807
spec 6815 6779 6816
subst 6793 6795 6730 6812 6817
refl 6789
law 6819
subst 6792 6788 6730 6818 6820
+ 6359 8
+ 5 6800
= 6822 6823
spec 6806 1 6807
spec 6824 6780 6825
subst 6787 6789 6731 6821 6826
+ 6343 6473
+ 6342 6828
+ 6724 6476
+ 6359 6830
= 6831 6800
= 6830 1
+ 2292 112
+ 6341 6834
+ 1 6835
+ 1024 6836
+ 517 127
+ 6358 6838
+ 5 6839
+ 6360 6840
= 6841 1
+ 1024 6835
+ 1 6843
+ 6360 6839
+ 5 6845
= 6846 8
= 6845 1
+ 1024 6834
+ 6341 6849
+ 6360 6838
+ 6358 6851
= 6852 6378
+ 6360 6385
+ 517 6394
= 6854 6855
* 112 397
+ 6857 8
+ 6857 1
+ 5 6859
= 6858 6860
all 6861
spec 34 1024 1222
spec 6862 2292 6863
spec 6856 112 6864
refl 6850
law 6866
subst 6853 6849 6779 6865 6867
+ 6360 6378
+ 6358 6394
= 6869 6870
spec 6862 6341 6863
spec 6871 6834 6872
subst 6848 6850 6780 6868 6873
refl 6844
law 6875
subst 6847 6843 6780 6874 6876
+ 6360 8
+ 5 6394
= 6878 6879
spec 6862 1 6863
spec 6880 6835 6881
subst 6842 6844 6781 6877 6882
+ 112 6473
+ 1024 6884
+ 127 6476
+ 6360 6886
= 6887 6394
= 6886 1
+ 112 6472
+ 1 6890
+ 127 6475
+ 5 6892
= 6893 8
= 6892 1
+ 112 2292
+ 6341 6896
+ 127 517
+ 6358 6898
= 6899 6378
spec 2380 2292 2381
refl 6897
law 6902
subst 6900 6896 6834 6901 6903
+ 127 6378
+ 6358 128
= 6905 6906
+ 289 8
+ 5 1777
= 6908 6909
all 6910
spec 34 112 1222
spec 6911 6341 6912
spec 6907 2292 6913
subst 6895 6897 6835 6904 6914
refl 6891
law 6916
subst 6894 6890 6835 6915 6917
spec 6911 1 6912
spec 1629 6472 6919
subst 6889 6891 6836 6918 6920
refl 6885
law 6922
subst 6888 6884 6836 6921 6923
+ 6724 1
+ 6360 128
= 6925 6926
+ 6857 5
+ 6928 1
= 6929 6858
all 6930
spec 23 1024 1222
spec 6931 112 6932
spec 6927 6473 6933
subst 6833 6885 6837 6924 6934
subst 6833 6837 6781 6883 6935
refl 6829
law 6937
subst 6832 6828 6781 6936 6938
+ 6725 1
+ 6359 6925
= 6940 6941
spec 6403 6343 6404
spec 6942 6473 6943
subst 6778 6829 6782 6939 6944
subst 6778 6782 6731 6827 6945
refl 6774
law 6947
subst 6777 6773 6731 6946 6948
+ 6726 1
+ 17 6940
= 6950 6951
spec 6415 6344 6416
spec 6952 6473 6953
subst 6728 6774 6732 6949 6954
subst 6728 6732 6348 6772 6955
+ 6345 6080
+ 6726 6332
= 6958 6950
= 6332 1
* 6465 1
* 6469 5
= 6962 1
* 6464 1
+ 55 6964
* 6468 5
+ 376 6966
= 6967 1
+ 1 6964
+ 5 6966
= 6970 8
= 6966 1
* 6340 1
+ 6973 2405
* 6357 5
+ 6975 1907
= 6976 1
+ 6341 2405
+ 6358 1907
= 6979 6378
* 391 1
= 6981 6672
spec 66 289 1222
spec 6982 1 6983
refl 6978
law 6985
subst 6980 2405 2292 6984 6986
+ 1 1907
= 6976 6988
= 6975 1
* 127 2292
* 289 517
= 6992 1
* 2255 289
* 1024 1
* 5 2405
= 6995 6996
spec 86 1 1222
spec 85 127 6998
spec 6997 289 6999
* 1190 289
* 1899 391
= 7002 6672
= 2405 2292
spec 66 127 1222
spec 7004 1 7005
refl 7001
law 7007
subst 7003 1190 2255 7006 7008
= 1 7002
* 1899 1
* 289 59
= 7011 7012
* 1907 1
* 391 59
= 7014 7015
all 7016
spec 86 127 1222
spec 7017 1 7018
spec 7013 289 7019
subst 7010 7001 6991 7020 7008
subst 6993 7001 6994 7009 7021
subst 6993 6994 6341 7000 7022
* 127 2405
* 289 1907
= 7025 2405
refl 7024
law 7027
subst 7026 2405 2292 6984 7028
* 6357 1
* 289 6981
= 7030 7031
spec 7017 289 7018
spec 7032 1 7033
subst 6990 7024 6991 7029 7034
subst 6990 6991 6341 7023 7035
refl 6974
law 7037
subst 6989 6973 6341 7036 7038
subst 6977 6978 6472 6987 7039
* 6468 1
+ 7030 6981
= 7041 7042
* 6621 1
* 6397 1
+ 7045 59
= 7044 7046
all 7047
spec 80 6340 1222
spec 7048 289 7049
spec 7043 1 7050
subst 6972 6974 6472 7040 7051
refl 6969
law 7053
subst 6971 6964 6472 7052 7054
+ 1 6966
= 6967 7056
refl 6965
law 7058
subst 7057 55 1 3202 7059
subst 6968 6969 6473 7055 7060
* 6469 1
+ 55 7041
= 7062 7063
spec 1848 6464 1849
spec 7064 1 7065
subst 6963 6965 6473 7061 7066
= 6332 64
subst 7068 5254 6465 6707 6335
subst 6960 6961 6473 7067 7069
refl 6957
law 7071
subst 6959 6080 6473 7070 7072
+ 1 6332
= 6338 7074
= 6329 1
= 6329 2367
= 6328 1
= 6328 70
refl 6322
law 7080
subst 7079 5254 6465 6707 7081
subst 7078 6499 6352 6543 7082
refl 6323
law 7084
subst 7077 6322 6352 7083 7085
subst 7076 6381 6345 6419 7086
+ 6323 6080
refl 7088
law 7089
subst 7075 6323 6345 7087 7090
subst 6339 6957 6723 7073 7091
subst 6339 6723 6348 6956 7092
subst 6339 6348 6316 6722 7093
subst 6331 6080 17 6337 7094
subst 6321 6323 391 6327 7095
mp 6317 6318 7096
intro 7097
mp 6314 1222 7098
intro 7099
gen 7100
mp 6308 1222 7101
intro 7102
dne 7103
mp 6305 1222 7104
intro 7105
gen 7106
mp 350 6301 7107
intro 7108
dne 7109
mp 777 6295 7110
intro 7111
intro 7112
intro 7113
gen 7114
gen 7115
gen 7116
gen 7117
gen 7118
mp 787 6288 7119
intro 7120
+ 2312 17
* 887 7122
+ 112 7123
= 7124 1
* 1 3312
* 1 2364
* 112 112
* 17 7128
* 1 7129
+ 17 2364
+ 5 7131
+ 7130 7132
+ 7127 7133
+ 7126 7134
+ 64 7135
* 5 7122
+ 7137 112
* 7138 287
+ 7139 17
= 1 7140
= 7140 1
+ 7130 7131
+ 7127 7143
+ 7126 7144
+ 64 7145
+ 7146 5
* 5 17
* 5 3567
* 5 3203
* 127 127
* 112 7151
* 5 7152
+ 112 3203
+ 7153 7154
+ 7150 7155
+ 7149 7156
+ 7148 7157
+ 7158 17
= 7159 1
+ 7145 5
+ 64 7161
+ 7157 17
+ 7148 7163
+ 7148 1
= 7164 7165
= 7163 1
+ 7144 5
+ 7126 7168
+ 7156 17
+ 7149 7170
+ 7149 1
= 7171 7172
= 7170 1
+ 7143 5
+ 7127 7175
+ 7155 17
+ 7150 7177
+ 7150 1
= 7178 7179
= 7177 1
+ 7131 5
+ 7130 7182
+ 7154 17
+ 7153 7184
+ 7153 1
= 7185 7186
= 7184 1
+ 5 2364
+ 17 7189
+ 112 25
+ 17 113
= 7191 7192
spec 1630 5 1631
spec 7193 2364 7194
+ 2364 5
+ 17 7196
+ 3203 17
+ 112 7198
= 7199 113
+ 3203 1
+ 1 3203
= 7201 7202
spec 15 2364 1222
spec 7203 5 7204
refl 7197
law 7206
subst 7200 7196 7189 7205 7207
+ 7154 1
+ 112 7201
= 7209 7210
+ 1770 1
= 7212 1627
all 7213
spec 23 17 1222
spec 7214 2364 7215
spec 7211 5 7216
subst 7188 7197 7190 7208 7217
subst 7188 7190 7132 7195 7218
refl 7183
law 7220
subst 7187 7182 7132 7219 7221
+ 7155 1
+ 7153 7209
= 7223 7224
* 289 289
* 127 7226
* 17 7227
+ 7228 5
+ 7229 1
+ 7228 8
= 7230 7231
all 7232
spec 23 7130 1222
spec 7233 7131 7234
spec 7225 5 7235
subst 7181 7183 7133 7222 7236
refl 7176
law 7238
subst 7180 7175 7133 7237 7239
+ 7156 1
+ 7150 7223
= 7241 7242
* 17 6340
+ 7244 5
+ 7245 1
+ 7244 8
= 7246 7247
all 7248
spec 23 7127 1222
spec 7249 7143 7250
spec 7243 5 7251
subst 7174 7176 7134 7240 7252
refl 7169
law 7254
subst 7173 7168 7134 7253 7255
+ 7157 1
+ 7149 7241
= 7257 7258
* 17 993
+ 7260 5
+ 7261 1
+ 7260 8
= 7262 7263
all 7264
spec 23 7126 1222
spec 7265 7144 7266
spec 7259 5 7267
subst 7167 7169 7135 7256 7268
refl 7162
law 7270
subst 7166 7161 7135 7269 7271
+ 7158 1
+ 7148 7257
= 7273 7274
+ 7196 1
+ 2364 8
= 7276 7277
all 7278
spec 23 64 1222
spec 7279 7145 7280
spec 7275 5 7281
subst 7160 7162 7136 7272 7282
= 7140 42
= 7139 1
+ 7127 17
+ 64 7286
* 7287 1658
+ 7150 112
+ 7148 7289
* 7290 6650
= 7291 1
+ 64 7126
+ 7293 7144
+ 7148 7149
+ 7295 1
+ 7148 7172
= 7296 7297
spec 7279 7126 7280
spec 7298 7144 7299
* 64 1658
* 7286 1658
+ 7301 7302
* 7148 6650
* 7289 6650
+ 7304 7305
= 7306 1
+ 7293 7302
+ 7295 7305
= 7309 7296
= 7305 1
+ 7127 7130
+ 7312 7131
+ 7150 7153
+ 7314 1
+ 7150 7186
= 7315 7316
spec 7249 7130 7250
spec 7317 7131 7318
* 7127 1658
* 17 1658
+ 7320 7321
* 7150 6650
* 112 6650
+ 7323 7324
= 7325 1
+ 7312 7321
+ 7314 7324
= 7328 7315
= 7324 1
+ 2907 2364
+ 2383 3203
= 7332 7202
refl 7331
law 7334
subst 7333 2907 17 3081 7335
* 112 227
+ 2383 610
= 7337 7338
* 127 8
+ 2065 1190
= 7340 7341
all 7342
spec 74 17 1222
spec 7343 51 7344
spec 7339 112 7345
subst 7330 7331 7131 7336 7346
refl 7327
law 7348
subst 7329 7321 7131 7347 7349
+ 1 7324
= 7325 7351
= 7323 1
* 7127 51
* 7127 112
+ 7354 7355
* 7150 51
* 7150 127
+ 7357 7358
= 7359 1
+ 7127 7355
+ 7150 7358
= 7362 7179
= 7358 1
* 2364 112
* 1 7365
* 3203 127
* 5 7367
= 7368 59
* 3203 1
* 112 1190
= 7370 7371
* 2065 1
* 127 59
= 7373 7374
all 7375
spec 86 17 1222
spec 7376 112 7377
spec 7372 112 7378
refl 7366
law 7380
subst 7369 7365 7129 7379 7381
* 7150 1
* 5 7370
= 7383 7384
spec 85 2364 6998
spec 7385 112 7386
subst 7364 7366 7130 7382 7387
refl 7361
law 7389
subst 7363 7355 7130 7388 7390
+ 1 7358
= 7359 7392
spec 53 7127 1222
refl 7356
law 7395
subst 7393 7354 7127 7394 7396
subst 7360 7361 7312 7391 7397
* 7150 227
+ 7357 7383
= 7399 7400
* 7244 8
* 7244 5
* 7244 1
+ 7403 7404
= 7402 7405
all 7406
spec 74 7127 1222
spec 7407 51 7408
spec 7401 112 7409
subst 7353 7356 7312 7398 7410
refl 7322
law 7412
subst 7352 7320 7312 7411 7413
subst 7326 7327 7313 7350 7414
* 7289 1
+ 7383 610
= 7416 7417
* 7245 1
+ 7404 59
= 7419 7420
all 7421
spec 80 7127 1222
spec 7422 17 7423
spec 7418 1658 7424
subst 7311 7322 7313 7415 7425
subst 7311 7313 7144 7319 7426
refl 7308
law 7428
subst 7310 7302 7144 7427 7429
+ 1 7305
= 7306 7431
= 7304 1
* 64 51
* 64 112
+ 7434 7435
* 7148 51
* 7148 127
+ 7437 7438
= 7439 1
+ 64 7435
+ 7148 7438
= 7442 7165
* 7148 1
* 5 70
= 7444 7445
spec 85 5 6998
spec 7446 112 7447
refl 7441
law 7449
subst 7443 7435 7126 7448 7450
+ 1 7438
= 7439 7452
spec 53 64 1222
refl 7436
law 7455
subst 7453 7434 64 7454 7456
subst 7440 7441 7293 7451 7457
* 7148 227
+ 7437 7444
= 7459 7460
* 2364 8
* 2364 5
* 2364 1
+ 7463 7464
= 7462 7465
all 7466
spec 74 64 1222
spec 7467 51 7468
spec 7461 112 7469
subst 7433 7436 7293 7458 7470
refl 7303
law 7472
subst 7432 7301 7293 7471 7473
subst 7307 7308 7294 7430 7474
* 7290 1
+ 7444 7416
= 7476 7477
* 7196 1
+ 7464 59
= 7479 7480
all 7481
spec 80 64 1222
spec 7482 7286 7483
spec 7478 1658 7484
subst 7292 7303 7294 7475 7485
subst 7292 7294 7146 7300 7486
* 7287 233
* 7290 287
= 7489 7476
= 287 1
spec 2380 51 2381
= 1 6675
= 6675 1
= 6683 193
add0 112
law 7496
refl 1697
law 7498
subst 7495 1696 112 7497 7499
addS 112 0
law 7501
subst 7494 1697 233 7500 7502
refl 1614
law 7504
subst 7493 1614 233 7503 7505
subst 7491 1614 1658 7492 7506
refl 7488
law 7508
subst 7490 233 1658 7507 7509
* 1 287
= 7139 7511
= 7138 1
+ 64 7127
+ 7514 17
+ 7148 7150
+ 7516 1
+ 7148 7179
= 7517 7518
spec 7279 7127 7280
spec 7519 17 7520
= 7138 1617
= 7137 1
* 1 7189
* 5 25
+ 7148 59
= 7525 7526
spec 73 5 2761
spec 7527 2364 7528
= 7137 59
= 7122 1
= 7122 42
refl 756
law 7533
subst 7532 666 2364 2371 7534
subst 7531 7196 7189 7205 7535
refl 759
law 7537
subst 7530 756 7189 7536 7538
subst 7523 7524 7514 7529 7539
refl 760
law 7541
subst 7522 759 7514 7540 7542
subst 7513 7515 7287 7521 7543
refl 761
law 7545
subst 7512 760 7287 7544 7546
subst 7285 7488 7288 7510 7547
subst 7285 7288 7146 7487 7548
refl 762
law 7550
subst 7284 761 7146 7549 7551
subst 7142 7147 7136 7283 7552
subst 7141 762 7136 7553 7551
+ 7130 7189
+ 7127 7555
+ 7126 7556
+ 64 7557
+ 17 7558
+ 17 3203
+ 7153 7560
+ 7150 7561
+ 7149 7562
+ 7148 7563
+ 112 7564
= 7565 1
+ 17 7557
+ 64 7567
+ 112 7563
+ 7148 7569
= 7570 7165
= 7569 1
+ 17 7556
+ 7126 7573
+ 112 7562
+ 7149 7575
= 7576 7172
= 7575 1
+ 17 7555
+ 7127 7579
+ 112 7561
+ 7150 7581
= 7582 7179
= 7581 1
+ 7130 7190
+ 112 7560
+ 7153 7586
= 7587 7186
refl 7585
law 7589
subst 7588 7190 7132 7195 7590
+ 112 7186
+ 7153 113
= 7592 7593
spec 1630 7130 1631
spec 7594 7189 7595
subst 7584 7585 7133 7591 7596
refl 7580
law 7598
subst 7583 7579 7133 7597 7599
+ 112 7179
+ 7150 113
= 7601 7602
spec 1630 7127 1631
spec 7603 7555 7604
subst 7578 7580 7134 7600 7605
refl 7574
law 7607
subst 7577 7573 7134 7606 7608
+ 112 7172
+ 7149 113
= 7610 7611
spec 1630 7126 1631
spec 7612 7556 7613
subst 7572 7574 7135 7609 7614
refl 7568
law 7616
subst 7571 7567 7135 7615 7617
+ 112 7165
+ 7148 113
= 7619 7620
spec 1630 64 1631
spec 7621 7557 7622
subst 7566 7568 7136 7618 7623
= 7124 113
= 7123 1
+ 1 501
+ 51 7627
* 7628 7189
+ 5 2422
+ 51 7630
* 7631 7560
= 7632 1
+ 7126 7312
+ 64 7634
+ 7189 7635
+ 7149 7314
+ 7148 7637
+ 7560 7638
= 7639 1
+ 7130 2364
+ 7127 7641
+ 7126 7642
+ 64 7643
+ 5 7644
+ 7153 3203
+ 7150 7646
+ 7149 7647
+ 7148 7648
+ 17 7649
= 7650 1
+ 5 7643
+ 64 7652
+ 17 7648
+ 7148 7654
= 7655 7165
= 7654 1
+ 5 7642
+ 7126 7658
+ 17 7647
+ 7149 7660
= 7661 7172
= 7660 1
+ 5 7641
+ 7127 7664
+ 17 7646
+ 7150 7666
= 7667 7179
+ 17 7186
+ 7153 25
= 7669 7670
spec 6754 7130 6755
spec 7671 2364 7672
refl 7665
law 7674
subst 7668 7664 7555 7673 7675
+ 17 7179
+ 7150 25
= 7677 7678
spec 6754 7127 6755
spec 7679 7641 7680
subst 7663 7665 7556 7676 7681
refl 7659
law 7683
subst 7662 7658 7556 7682 7684
+ 17 7172
+ 7149 25
= 7686 7687
spec 6754 7126 6755
spec 7688 7642 7689
subst 7657 7659 7557 7685 7690
refl 7653
law 7692
subst 7656 7652 7557 7691 7693
+ 17 7165
+ 7148 25
= 7695 7696
spec 6754 64 6755
spec 7697 7643 7698
subst 7651 7653 7558 7694 7699
+ 2364 7635
+ 5 7701
+ 3203 7638
+ 17 7703
= 7704 25
= 7703 1
+ 2364 7634
+ 64 7707
+ 3203 7637
+ 7148 7709
= 7710 7165
= 7709 1
+ 2364 7312
+ 7126 7713
+ 3203 7314
+ 7149 7715
= 7716 7172
= 7715 1
+ 2364 7130
+ 7127 7719
+ 3203 7153
+ 7150 7721
= 7722 7179
spec 7203 7130 7204
refl 7720
law 7725
subst 7723 7719 7641 7724 7726
+ 3203 7179
+ 7150 7201
= 7728 7729
+ 6340 8
+ 6340 1
+ 5 7732
= 7731 7733
all 7734
spec 34 2364 1222
spec 7735 7127 7736
spec 7730 7130 7737
subst 7718 7720 7642 7727 7738
refl 7714
law 7740
subst 7717 7713 7642 7739 7741
+ 3203 7172
+ 7149 7201
= 7743 7744
spec 7735 7126 7736
spec 7745 7312 7746
subst 7712 7714 7643 7742 7747
refl 7708
law 7749
subst 7711 7707 7643 7748 7750
+ 3203 7165
+ 7148 7201
= 7752 7753
spec 7735 64 7736
spec 7754 7634 7755
subst 7706 7708 7644 7751 7756
refl 7702
law 7758
subst 7705 7701 7644 7757 7759
+ 7560 1
+ 17 7201
= 7761 7762
spec 6415 2364 6416
spec 7763 7635 7764
subst 7640 7702 7645 7760 7765
subst 7640 7645 7558 7700 7766
* 51 7189
* 7627 7189
+ 7768 7769
* 51 7560
* 7630 7560
+ 7771 7772
= 7773 1
+ 7189 7769
+ 7560 7772
= 7776 7761
= 7772 1
+ 7126 7130
+ 7514 7779
+ 7149 7153
+ 7516 7781
= 7782 1
+ 7127 7779
+ 64 7784
+ 7150 7781
+ 7148 7786
= 7787 7165
+ 7150 7172
+ 7149 7179
= 7789 7790
+ 7244 1
+ 5 7792
= 7247 7793
all 7794
spec 34 7127 1222
spec 7795 7126 7796
spec 7791 7130 7797
refl 7785
law 7799
subst 7788 7784 7634 7798 7800
spec 7519 7779 7520
subst 7783 7785 7635 7801 7802
* 501 7189
+ 7524 7804
* 5 7560
* 2422 7560
+ 7806 7807
= 7808 1
+ 7514 7804
+ 7516 7807
= 7811 7517
= 7807 1
* 501 5
* 501 2364
+ 7814 7815
* 2422 17
* 2422 3203
+ 7817 7818
= 7819 1
+ 7126 7815
+ 7149 7818
= 7822 7172
= 7818 1
* 112 2364
* 1 7825
* 127 3203
* 5 7827
= 7828 59
= 7827 1
* 666 112
* 2312 127
= 7832 2255
refl 7831
law 7834
subst 7833 666 2364 2371 7835
= 1 7832
* 2312 1
* 127 610
= 7838 7839
all 7013
spec 86 112 1222
spec 7841 17 7842
spec 7840 112 7843
subst 7837 7831 7825 7844 7835
subst 7830 7831 7365 7836 7845
subst 7830 7365 7129 7379 7846
refl 7826
law 7848
subst 7829 7825 7129 7847 7849
* 2422 1
* 5 1190
= 7851 7852
spec 85 112 6998
spec 7853 2364 7854
subst 7824 7826 7130 7850 7855
refl 7821
law 7857
subst 7823 7815 7130 7856 7858
+ 1 7818
= 7819 7860
= 7817 1
* 1 148
* 5 146
= 7864 59
spec 2369 5 2370
refl 7863
law 7867
subst 7865 148 3312 7866 7868
spec 7853 5 7854
subst 7862 7863 7126 7869 7870
refl 7816
law 7872
subst 7861 7814 7126 7871 7873
subst 7820 7821 7779 7859 7874
* 2422 25
+ 7817 7851
= 7876 7877
* 2432 8
* 2432 5
* 2432 1
+ 7880 7881
= 7879 7882
all 7883
spec 74 501 1222
spec 7884 5 7885
spec 7878 2364 7886
subst 7813 7816 7779 7875 7887
refl 7810
law 7889
subst 7812 7804 7779 7888 7890
+ 1 7807
= 7808 7892
refl 7805
law 7894
subst 7893 7524 7514 7529 7895
subst 7809 7810 7780 7891 7896
* 7630 1
+ 59 7851
= 7898 7899
spec 79 501 6581
spec 7900 7189 7901
subst 7778 7805 7780 7897 7902
subst 7778 7780 7635 7803 7903
refl 7775
law 7905
subst 7777 7769 7635 7904 7906
+ 1 7772
= 7773 7908
= 7771 1
* 51 2364
+ 376 7911
* 51 3203
+ 1824 7913
= 7914 1
+ 5 7911
+ 17 7913
= 7917 25
spec 56 2364 1222
refl 7916
law 7920
subst 7918 7911 2364 7919 7921
+ 1 7913
= 7914 7923
spec 56 5 1222
refl 7912
law 7926
subst 7924 376 5 7925 7927
subst 7915 7916 7189 7922 7928
* 51 25
+ 1824 55
= 7930 7931
* 51 8
+ 376 55
= 7933 7934
all 7935
spec 74 51 1222
spec 7936 5 7937
spec 7932 2364 7938
subst 7910 7912 7189 7929 7939
refl 7770
law 7941
subst 7909 7768 7189 7940 7942
subst 7774 7775 7636 7907 7943
* 7631 1
+ 55 7898
= 7945 7946
spec 1848 7627 1849
spec 7947 7189 7948
subst 7633 7770 7636 7944 7949
subst 7633 7636 7558 7767 7950
* 7628 756
* 7631 7122
= 7953 7945
refl 7952
law 7955
subst 7954 756 7189 7536 7956
* 1 7122
= 7123 7958
= 887 1
+ 7627 51
+ 7630 51
= 7962 1
+ 51 501
+ 1 7964
+ 5 227
= 7966 1665
spec 34 1 1222
spec 33 51 7968
spec 7967 501 7969
+ 501 51
+ 1 7971
+ 2422 51
+ 5 7973
= 7974 8
+ 1 2422
= 2423 7976
spec 15 501 1222
spec 7977 51 7978
refl 7972
law 7980
subst 7975 7971 7964 7979 7981
+ 7630 1
+ 5 2423
= 7983 7984
spec 22 501 6458
spec 7985 51 7986
subst 7963 7972 7965 7982 7987
subst 7963 7965 7628 7970 7988
s 7627
= 1 7962
+ 7627 0
s 7992
+ 7630 0
s 7994
= 7995 193
add0 7627
law 7997
refl 7993
law 7999
subst 7996 7992 7627 7998 8000
addS 7627 0
law 8002
subst 7963 7993 7990 8001 8003
refl 7961
law 8005
subst 7991 7961 7990 8004 8006
= 887 193
= 295 1
* 1658 1
* 6650 5
= 8011 1
+ 55 610
+ 376 2065
= 8014 1
+ 1 610
+ 5 2065
= 8017 8
spec 2369 1 2370
refl 8016
law 8020
subst 8018 610 501 8019 8021
+ 1 2065
= 8014 8023
refl 8013
law 8025
subst 8024 55 1 3202 8026
subst 8015 8016 7627 8022 8027
* 6650 1
+ 55 1190
= 8029 8030
spec 1848 112 1849
spec 8031 1 8032
subst 8012 8013 7627 8028 8033
= 295 64
refl 238
law 8036
subst 8035 233 1658 7507 8037
subst 8009 8010 7627 8034 8038
refl 755
law 8040
subst 8008 238 7627 8039 8041
subst 7960 7990 7961 8007 8042
subst 7960 7961 7628 7989 8043
refl 757
law 8045
subst 7959 755 7628 8044 8046
subst 7626 7952 7629 7957 8047
subst 7626 7629 7558 7951 8048
refl 758
law 8050
subst 7625 757 7558 8049 8051
subst 7125 7559 7136 7624 8052
subst 7125 7136 762 7554 8053
gen 8054
gen 8055
gen 8056
gen 8057
mp 767 7121 8058
intro 8059
imp 736 5873
all 8061
imp 8062 89
all 8063
imp 8064 89
imp 204 8065
all 8066
spec 8066 1 1222
mp 92 8068 2820
intro 8069
imp 237 5873
all 8071
imp 8072 89
all 8073
imp 8074 89
imp 219 8075
imp 8066 8076
all 8077
= 7 0
imp 8079 89
all 8080
imp 8081 89
imp 8082 745
all 8083
imp 8084 89
all 8085
imp 8086 89
imp 97 8087
ind 8066
* 6 112
s 8090
* 8091 1
* 253 0
s 8093
= 8092 8094
imp 8095 89
all 8096
imp 8097 89
imp 8082 8098
all 8099
spec 8085 0 1222
spec 181 1 1222
imp 97 186
imp 516 8103
= 421 17
imp 8105 89
all 8106
imp 8107 89
imp 108 1932
imp 8108 8109
all 8110
spec 125 193 1222
spec 8111 0 8112
spec 8104 1 8113
mp 8082 8114 1222
mp 97 8115 2077
mp 180 8102 8116
intro 8117
dne 8118
intro 8119
gen 8120
mp 8100 8101 8121
intro 8122
intro 8123
mp 8088 8089 8124
spec 5808 5 5809
mp 102 8126 5811
mp 219 8127 1222
mp 204 1222 8128
= 7 287
imp 8130 89
all 8131
imp 8132 89
* 5285 17
s 8134
= 5883 8135
imp 8136 89
all 8137
imp 8138 89
imp 8133 8139
all 8140
imp 8141 89
all 8142
imp 8143 89
* 697 5
= 8145 6081
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
all 8150
* 811 5
= 8152 6093
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 5864 8159
imp 1765 8160
imp 5283 8161
imp 5280 8162
imp 4861 5333
imp 601 8164
all 8165
* 906 5
s 6119
= 8167 8168
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
imp 219 8175
imp 5414 8176
imp 8166 8177
imp 5329 8178
all 8179
= 227 397
imp 8181 89
all 8182
imp 8183 89
= 59 454
imp 8185 89
all 8186
imp 8187 89
imp 681 8188
imp 601 8189
all 8190
* 938 5
* 4567 1
s 8193
= 8192 8194
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 219 8201
imp 692 8202
imp 8191 8203
imp 8184 8204
all 8205
all 8206
spec 713 112 1222
spec 8207 17 8208
spec 8180 17 8209
spec 8163 5 8210
mp 677 8211 1222
mp 688 8212 1222
mp 1761 8213 1810
mp 960 8214 1222
= 7 290
imp 8216 89
all 8217
imp 8218 89
* 6224 17
s 8220
= 6256 8221
imp 8222 89
all 8223
imp 8224 89
imp 8219 8225
all 8226
imp 8227 89
all 8228
imp 8229 89
= 7 392
imp 8231 89
all 8232
imp 8233 89
* 5558 1
* 5589 17
s 8236
= 8235 8237
imp 8238 89
all 8239
imp 8240 89
imp 8234 8241
all 8242
imp 8243 89
all 8244
imp 8245 89
* 127 8221
+ 8247 17
* 6224 8248
s 8249
= 6256 8250
imp 8251 89
all 8252
imp 8253 89
imp 8219 8254
all 8255
* 17 6081
+ 8257 1
spec 8244 8258 1222
* 938 1
= 8260 5
imp 8261 89
all 8262
imp 8263 89
s 6332
* 5937 8265
* 112 8265
+ 8267 5
* 5285 8268
s 8269
= 1 8250
* 6224 1
s 8272
* 127 8273
+ 8274 1
* 6224 8275
s 8276
* 6226 8273
= 8277 8278
* 5589 1
s 8280
* 5 8281
+ 8282 1
* 5589 8283
s 8284
* 5589 5
s 8286
* 8287 8281
= 8285 8288
all 8289
spec 724 5285 1222
spec 8290 112 8291
spec 8279 5 8292
refl 8270
law 8294
subst 8271 8270 8266 8293 8295
= 1 127
imp 8297 89
* 6226 8221
= 6256 8299
imp 8300 89
all 8301
imp 8302 89
* 5589 289
s 8304
= 8260 8305
imp 8306 89
all 8307
imp 8308 89
* 8305 5
= 8260 8310
imp 8311 89
all 8312
imp 8313 89
imp 8309 8314
= 6176 17
imp 8316 89
all 8317
imp 8318 89
= 6176 69
imp 8320 89
all 8321
imp 8322 89
imp 8319 8323
all 8324
* 193 391
s 8326
spec 621 8327 1222
spec 8325 5937 8328
spec 8315 8265 8329
= 7 289
imp 8331 89
all 8332
imp 8333 89
= 8235 8305
imp 8335 89
all 8336
imp 8337 89
imp 6253 8338
spec 8339 1 1222
spec 210 1 1222
spec 209 127 8341
spec 624 1 1222
spec 623 127 8343
mp 8219 8344 1222
mp 4704 8342 8345
mp 8298 8346 1222
mp 8334 8340 8347
mp 6260 8330 8348
mp 8303 1222 8349
intro 8350
* 5589 112
s 8352
* 8305 8353
= 8235 8354
imp 8355 89
all 8356
imp 8357 89
subst 2917 1 127 1222 2196
* 392 454
s 8360
* 8361 1
= 8362 5
imp 8363 89
all 8364
imp 8365 89
* 8265 5937
= 1 8299
* 6226 1
* 1 6226
= 8369 8370
spec 66 5937 1222
spec 8371 8265 8372
refl 8266
law 8374
subst 8368 8266 8367 8373 8375
* 4537 1
= 8377 8221
imp 8378 89
all 8379
imp 8380 89
= 8362 8353
imp 8382 89
all 8383
imp 8384 89
* 8353 5
= 8362 8386
imp 8387 89
all 8388
imp 8389 89
imp 8385 8390
* 2206 943
s 8392
* 8393 1
= 8394 17
imp 8395 89
all 8396
imp 8397 89
= 8394 69
imp 8399 89
all 8400
imp 8401 89
imp 8398 8402
all 8403
spec 621 4508 1222
spec 8404 8265 8405
spec 8391 5937 8406
* 4508 17
= 8408 8265
spec 8379 17 1222
mp 8409 8410 1222
intro 8411
mp 8381 8407 8412
subst 8366 8367 8266 8376 8413
subst 8358 127 1 8359 8414
mp 8303 1222 8415
intro 8416
mp 8298 8351 8417
intro 8418
dne 8419
subst 8264 8266 8270 8296 8420
intro 8421
gen 8422
mp 8256 8259 8423
intro 8424
mp 8246 1222 8425
intro 8426
gen 8427
mp 8148 1222 8428
intro 8429
dne 8430
mp 8230 1222 8431
intro 8432
gen 8433
mp 8151 8215 8434
intro 8435
dne 8436
mp 8144 1222 8437
intro 8438
gen 8439
mp 8064 8129 8440
intro 8441
dne 8442
intro 8443
intro 8444
gen 8445
mp 8078 8125 8446
mp 8067 8070 8447
intro 8448
intro 8449
gen 8450
gen 8451
mp 754 8060 8452
intro 8453
s 148
* 17 8455
+ 8456 5
* 112 8457
s 8458
= 8459 1
* 17 17
* 5 8461
* 1 8462
* 1 17
+ 8464 7148
+ 8463 8465
+ 51 8466
s 666
* 8468 8455
= 1 8469
= 8469 1
+ 51 7148
+ 51 8464
* 8472 8473
+ 51 2364
+ 51 3312
* 8475 8476
= 8477 1
+ 8463 7148
+ 8473 8479
* 5 7129
+ 8481 2364
+ 8476 8482
= 8483 1
+ 8464 8479
+ 51 8485
+ 3312 8482
+ 51 8487
= 8488 227
+ 8481 1
+ 3312 8490
+ 3312 1
+ 8481 8492
= 8491 8493
+ 3567 8
+ 3567 1
+ 5 8496
= 8495 8497
all 8498
spec 34 8464 1222
spec 8499 8463 8500
spec 8494 7148 8501
refl 8486
law 8503
subst 8489 8485 8466 8502 8504
+ 8476 1
+ 51 8492
= 8506 8507
spec 1667 8464 1668
spec 8508 8479 8509
subst 8484 8486 8467 8505 8510
* 51 8473
* 7148 8473
+ 8512 8513
* 51 8476
* 2364 8476
+ 8515 8516
= 8517 1
+ 8473 8513
+ 8476 8516
= 8520 8506
= 8516 1
+ 7148 8463
+ 2364 1
+ 1 2364
= 8524 8525
spec 15 7148 1222
spec 8526 8463 8527
* 7148 8464
+ 7437 8529
* 2364 51
* 2364 3312
+ 8531 8532
= 8533 1
+ 7148 8529
+ 2364 8532
= 8536 8524
= 8532 1
* 1 8461
* 5 8539
* 5 7128
* 17 8541
= 8542 1
* 64 8461
spec 7446 8461 7447
* 59 8461
* 69 7128
* 1 7128
= 8547 8548
= 70 8464
spec 66 5 1222
spec 8550 1 8551
refl 8546
law 8553
subst 8549 59 64 8552 8554
= 1 8547
* 148 1
* 112 59
= 8557 8558
all 8559
spec 86 5 1222
spec 8560 1 8561
spec 84 8461 8562
subst 8556 8546 8540 8563 8554
subst 8543 8546 8544 8555 8564
subst 8543 8544 8463 8545 8565
* 17 8464
* 5 8567
* 112 3312
* 17 8569
= 8570 70
= 8569 1
* 8464 17
* 3312 1
* 5 610
= 8574 8575
spec 85 17 6998
spec 8576 17 8577
* 70 17
* 148 112
= 8580 501
= 610 501
spec 66 17 1222
spec 8582 1 8583
refl 8579
law 8585
subst 8581 70 8464 8584 8586
= 1 8580
spec 7376 1 7377
spec 8559 17 8589
subst 8588 8579 8567 8590 8586
subst 8572 8579 8573 8587 8591
subst 8572 8573 8539 8578 8592
refl 8568
law 8594
subst 8571 8567 8539 8593 8595
* 17 610
= 7464 8597
spec 8560 17 8561
spec 8598 8464 8599
subst 8538 8568 8540 8596 8600
subst 8538 8540 8463 8566 8601
refl 8535
law 8603
subst 8537 8529 8463 8602 8604
+ 1 8532
= 8533 8606
spec 53 7148 1222
refl 8530
law 8609
subst 8607 7437 7148 8608 8610
subst 8534 8535 8523 8605 8611
* 2364 227
+ 8531 7464
= 8613 8614
* 3203 8
* 3203 5
+ 8617 7370
= 8616 8618
all 8619
spec 74 7148 1222
spec 8620 51 8621
spec 8615 8464 8622
subst 8522 8530 8523 8612 8623
subst 8522 8523 8479 8528 8624
refl 8519
law 8626
subst 8521 8513 8479 8625 8627
+ 1 8516
= 8517 8629
= 8515 1
* 51 8464
+ 3282 8632
* 51 3312
+ 3282 8634
= 8635 1
+ 51 8632
+ 51 8634
= 8638 227
spec 56 8464 1222
refl 8637
law 8641
subst 8639 8632 8464 8640 8642
+ 1 8634
= 8635 8644
refl 8633
law 8646
subst 8645 3282 51 3348 8647
subst 8636 8637 8473 8643 8648
* 51 227
+ 3282 55
= 8650 8651
spec 7936 51 7937
spec 8652 8464 8653
subst 8631 8633 8473 8649 8654
refl 8514
law 8656
subst 8630 8512 8473 8655 8657
subst 8518 8519 8480 8628 8658
* 8475 1
+ 55 7464
= 8660 8661
spec 1848 7148 1849
spec 8662 8473 8663
subst 8478 8514 8480 8659 8664
subst 8478 8480 8467 8511 8665
* 8472 715
* 8475 8455
= 8668 8660
= 8455 1
+ 8464 51
+ 1 3312
= 8492 8672
spec 15 8464 1222
spec 8673 51 8674
s 8464
+ 3312 51
= 1 8677
= 8677 1
+ 8464 0
s 8680
+ 3312 0
s 8682
= 8683 193
add0 8464
law 8685
refl 8681
law 8687
subst 8684 8680 8464 8686 8688
addS 8464 0
law 8690
subst 8679 8681 8676 8689 8691
refl 8671
law 8693
subst 8678 8671 8676 8692 8694
= 8455 193
refl 715
law 8697
subst 8696 70 8464 8584 8698
subst 8670 8676 8671 8695 8699
subst 8670 8671 8473 8675 8700
refl 8667
law 8702
subst 8669 715 8473 8701 8703
* 1 8455
= 8469 8705
= 8468 1
+ 7148 51
spec 8526 51 8527
s 7148
+ 2364 51
= 1 8711
= 8711 1
+ 7148 0
s 8714
+ 2364 0
s 8716
= 8717 193
add0 7148
law 8719
refl 8715
law 8721
subst 8718 8714 7148 8720 8722
addS 7148 0
law 8724
subst 8713 8715 8710 8723 8725
refl 8708
law 8727
subst 8712 8708 8710 8726 8728
= 8468 193
spec 8582 5 8583
refl 720
law 8732
subst 8730 69 7148 8731 8733
subst 8707 8710 8708 8729 8734
subst 8707 8708 8472 8709 8735
refl 721
law 8737
subst 8706 720 8472 8736 8738
subst 8471 8667 8474 8704 8739
subst 8471 8474 8467 8666 8740
subst 8470 721 8467 8741 8738
+ 8466 51
+ 3312 2364
+ 8481 8744
+ 8745 51
= 8746 1
+ 51 8465
+ 8463 8748
+ 8481 227
+ 51 8490
= 8750 8751
* 17 7152
+ 8753 8
+ 8753 1
+ 5 8755
= 8754 8756
all 8757
spec 34 8463 1222
spec 8758 51 8759
spec 8752 8465 8760
+ 8465 51
+ 8463 8762
+ 8744 51
+ 8481 8764
= 8765 8490
= 8764 1
+ 8464 8472
+ 3312 227
= 8769 8507
spec 8499 51 8500
spec 8770 7148 8771
+ 8464 8708
+ 3312 8711
= 8774 8492
refl 8773
law 8776
subst 8775 8708 8472 8709 8777
+ 8744 1
+ 3312 8524
= 8779 8780
+ 3567 5
+ 8782 1
= 8783 8495
all 8784
spec 23 8464 1222
spec 8785 7148 8786
spec 8781 51 8787
subst 8767 8773 8768 8778 8788
subst 8767 8768 8748 8772 8789
refl 8763
law 8791
subst 8766 8762 8748 8790 8792
+ 8745 1
+ 8481 8779
= 8794 8795
+ 8753 5
+ 8797 1
= 8798 8754
all 8799
spec 23 8463 1222
spec 8800 8465 8801
spec 8796 51 8802
subst 8747 8763 8749 8793 8803
subst 8747 8749 8467 8761 8804
s 8466
= 1 8746
+ 8466 0
s 8808
+ 8745 0
s 8810
= 8811 193
add0 8466
law 8813
refl 8809
law 8815
subst 8812 8808 8466 8814 8816
addS 8466 0
law 8818
subst 8747 8809 8806 8817 8819
refl 8743
law 8821
subst 8807 8743 8806 8820 8822
= 8459 193
= 8458 1
* 1 7148
+ 8826 5
+ 1 8827
* 17 8828
* 5 2364
+ 8830 17
+ 5 8831
* 112 8832
= 8833 1
* 17 8827
+ 70 8835
* 112 8831
+ 148 8837
= 8838 1
+ 8464 8835
+ 3312 8837
= 8841 8492
= 8837 1
* 17 8826
+ 8844 69
* 112 8830
+ 8846 666
= 8847 1
+ 8463 69
+ 8481 666
= 8850 8490
refl 8849
law 8852
subst 8851 69 7148 8731 8853
+ 1 666
= 8847 8855
= 8846 1
* 17 7148
* 1 8858
* 5 7825
= 8860 59
= 7825 1
* 7148 17
spec 8598 17 8599
* 69 17
= 7831 501
refl 8865
law 8867
subst 8866 69 7148 8731 8868
= 1 7831
* 666 1
* 112 70
= 8871 8872
spec 7376 5 7377
spec 8873 17 8874
subst 8870 8865 8858 8875 8868
subst 8862 8865 8863 8869 8876
subst 8862 8863 8462 8864 8877
refl 8859
law 8879
subst 8861 8858 8462 8878 8880
* 8464 7148
spec 8576 7148 8577
* 70 7148
* 148 2364
= 8885 7127
refl 8884
law 8887
subst 8886 70 8464 8584 8888
= 1 8885
spec 8559 7148 8589
subst 8890 8884 8844 8891 8888
subst 8857 8884 8882 8889 8892
subst 8857 8882 8859 8883 8893
subst 8857 8859 8463 8881 8894
refl 8845
law 8896
subst 8856 8844 8463 8895 8897
subst 8848 8849 8479 8854 8898
+ 8830 1
* 112 8900
+ 8846 610
= 8901 8902
spec 7343 8826 7344
spec 8903 5 8904
subst 8843 8845 8479 8899 8905
refl 8840
law 8907
subst 8842 8835 8479 8906 8908
+ 1 8837
= 8838 8910
refl 8836
law 8912
subst 8911 70 8464 8584 8913
subst 8839 8840 8485 8909 8914
spec 7343 1 7344
spec 6523 8827 8916
subst 8834 8836 8485 8915 8917
subst 8834 8485 8466 8502 8918
= 8458 610
= 8457 1
+ 8827 1
+ 8831 5
= 8923 1
+ 8826 13
+ 8830 8
+ 5 8900
= 8926 8927
* 17 3203
+ 8929 8
+ 8929 1
+ 5 8931
= 8930 8932
all 8933
spec 34 8826 1222
spec 8934 1 8935
spec 8928 5 8936
+ 8826 8
+ 8830 18
= 8939 8900
refl 8938
law 8941
subst 8940 8 13 6712 8942
+ 8831 1
+ 8830 25
= 8944 8945
+ 8929 5
+ 8947 1
= 8948 8930
all 8949
spec 23 8826 1222
spec 8950 5 8951
spec 8946 1 8952
subst 8924 8938 8925 8943 8953
subst 8924 8925 8828 8937 8954
= 8457 13
= 8456 1
* 5 8473
* 17 8476
= 8959 1
+ 5 8826
spec 3146 8826 3147
* 5 8464
+ 2742 8963
* 17 3312
+ 2907 8965
= 8966 1
+ 5 8963
+ 17 8965
= 8969 25
= 8965 1
* 64 17
spec 7446 17 7447
* 59 17
* 69 112
= 8975 501
refl 8974
law 8977
subst 8976 59 64 8552 8978
= 1 8975
spec 84 17 8562
subst 8980 8974 8963 8981 8978
subst 8971 8974 8972 8979 8982
subst 8971 8972 8826 8973 8983
refl 8968
law 8985
subst 8970 8963 8826 8984 8986
+ 1 8965
= 8966 8988
refl 8964
law 8990
subst 8989 2742 5 6533 8991
subst 8967 8968 8961 8987 8992
spec 6540 8464 6541
subst 8960 8964 8961 8993 8994
subst 8960 8961 8827 8962 8995
= 8456 70
refl 716
law 8998
subst 8997 715 8473 8701 8999
subst 8957 8958 8827 8996 9000
refl 717
law 9002
subst 8956 716 8827 9001 9003
subst 8921 8922 8828 8955 9004
refl 718
law 9006
subst 8920 717 8828 9005 9007
subst 8825 8829 8466 8919 9008
refl 719
law 9010
subst 8824 718 8466 9009 9011
subst 8460 8806 8743 8823 9012
subst 8460 8743 8467 8805 9013
subst 8460 8467 721 8742 9014
gen 9015
gen 9016
gen 9017
mp 725 8454 9018
intro 9019
* 3843 5
* 4508 1
s 9022
= 9021 9023
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
all 9028
imp 9029 89
= 58 289
imp 9031 89
all 9032
spec 5282 193 1222
spec 231 1 1222
mp 231 9034 9035
= 113 127
imp 9037 89
all 9038
imp 9039 89
imp 857 186
imp 5164 9041
spec 8111 17 8112
spec 9042 112 9043
+ 193 5
= 9045 17
spec 734 5 1222
+ 6 17
= 9048 1
+ 51 13
+ 168 5
= 1 9051
= 9051 1
+ 1604 5
= 9054 1
+ 51 18
= 9056 227
refl 1665
law 9058
subst 9057 8 13 6712 9059
+ 1604 1
+ 51 25
= 9061 9062
spec 1667 5 1668
spec 9063 1 9064
subst 9055 1665 9050 9060 9065
= 9051 13
refl 7
law 9068
subst 9067 6 1663 3165 9069
subst 9053 1664 9050 9066 9070
subst 9052 7 9050 9071 9069
+ 227 5
spec 1667 1 1668
spec 1666 5 9074
= 9048 42
= 6 1
spec 15 1 1222
spec 14 51 9078
= 1 3145
= 3145 1
s 3357
= 3152 193
add0 1
law 9084
refl 9082
law 9086
subst 9083 3357 1 9085 9087
addS 1 0
law 9089
subst 9081 9082 193 9088 9090
refl 3375
law 9092
subst 9080 3375 193 9091 9093
subst 9077 3375 227 9079 9094
refl 9045
law 9096
subst 9076 193 227 9095 9097
subst 9049 9073 9050 9075 9098
subst 9049 9050 7 9072 9099
subst 9049 7 17 1222 9100
mp 9046 9047 9101
intro 9102
mp 736 9044 9103
mp 9040 9104 1222
mp 5864 9036 9105
* 5436 5
s 8377
= 9107 9108
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
* 3843 1
* 3842 3842
* 3842 9117
s 9118
= 9116 9119
imp 9120 89
all 9121
= 227 3842
imp 9123 89
all 9124
imp 9125 89
spec 664 693 1222
= 227 295
imp 9128 89
all 9129
imp 9130 89
imp 601 9131
imp 6029 9132
spec 608 168 1222
spec 9133 289 9134
mp 2007 9135 2013
mp 5329 9136 1222
mp 9126 9127 9137
* 290 454
s 9139
* 9140 5
s 8362
= 9141 9142
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
* 287 17
* 287 5435
* 9150 9151
+ 9152 5
* 5436 9153
= 9154 9108
imp 9155 89
all 9156
imp 9157 89
* 233 3842
* 3047 9159
+ 9160 1
spec 9147 9161 1222
* 3843 9161
* 4508 9160
s 9164
= 9163 9165
spec 9156 9160 1222
= 9154 1
* 3843 9160
+ 9169 9116
* 5436 9152
+ 9171 9107
= 9172 1
+ 9169 9119
* 5435 5435
* 5435 9175
s 9176
+ 9171 9177
= 9178 1
* 810 9160
s 9180
+ 9169 9181
* 4421 9152
s 9183
+ 9171 9184
= 9185 1
+ 3843 810
* 9187 9160
s 9188
+ 5436 4421
* 9190 9152
s 9191
* 1 9152
s 9193
= 9192 9194
= 1 4537
= 4537 1
+ 233 168
* 9198 391
s 9199
+ 287 233
* 9201 397
s 9202
= 9203 1
+ 3842 810
s 9205
= 1 9190
+ 5436 1
+ 5435 1
s 9209
= 9208 9210
spec 11 3842 1222
spec 9211 810 9212
refl 9187
law 9214
subst 9207 9187 9206 9213 9215
= 9203 193
* 9201 1
+ 298 238
= 9218 9219
+ 290 5
* 9221 1
* 290 1
+ 9223 59
= 9222 9224
all 9225
spec 80 233 1222
spec 9226 168 9227
spec 9220 391 9228
refl 9200
law 9230
subst 9217 9199 9205 9229 9231
subst 9204 9206 9187 9216 9232
* 1 397
s 9234
= 4537 9235
+ 233 17
s 9237
= 1 9201
addS 233 17
law 9240
refl 9198
law 9242
subst 9239 9198 9238 9241 9243
= 290 193
+ 287 112
= 1 9246
refl 9237
law 9248
subst 9247 9237 127 1222 9249
refl 287
law 9251
subst 9245 127 9237 9250 9252
subst 6674 9238 9198 9244 9253
refl 4508
law 9255
subst 9236 287 9198 9254 9256
subst 9197 9200 9187 9233 9257
subst 9196 4508 9187 9258 9256
refl 9189
law 9260
subst 9195 9187 4508 9259 9261
+ 9169 9180
s 9263
+ 9171 9183
s 9265
= 9266 193
= 1 9191
* 9190 1
* 5436 1
* 4421 1
+ 9270 9271
= 9269 9272
+ 9140 5
* 9274 1
* 9140 1
+ 9276 59
= 9275 9277
all 9278
spec 80 3843 1222
spec 9279 810 9280
spec 9273 9160 9281
refl 9188
law 9283
subst 9268 9188 9263 9282 9284
refl 9264
law 9286
subst 9267 9263 9188 9285 9287
addS 9169 9180
law 9289
subst 9186 9264 9189 9288 9290
subst 9186 9189 9165 9262 9291
+ 9171 193
= 9178 9293
= 1 9183
= 9183 1
* 168 3047
* 391 9159
* 9297 9298
* 397 9151
* 1 9300
= 9301 9176
* 233 9150
= 1 9303
= 9303 1
* 168 5
* 233 9306
* 233 17
* 287 9308
= 9309 298
refl 9307
law 9311
subst 9310 9306 391 1222 9312
+ 8830 3312
+ 7148 9314
+ 5 9315
= 1 9309
= 9309 1
+ 5 7148
* 1658 9319
* 6650 7131
= 9321 1
+ 9319 9314
+ 7131 1
+ 17 8524
= 9324 9325
spec 6415 7148 6416
spec 9326 9314 9327
* 51 9319
* 112 9319
+ 9329 9330
* 51 7131
* 127 7131
+ 9332 9333
= 9334 1
+ 9319 9330
+ 7131 9333
= 9337 9324
= 9333 1
+ 3312 8830
+ 1 3567
= 8496 9341
spec 15 3312 1222
spec 9342 8830 9343
* 112 7148
+ 148 9345
* 127 2364
+ 146 9347
= 9348 1
+ 3312 9345
+ 3567 9347
= 9351 8496
= 9347 1
* 5 666
* 17 2312
= 9355 70
refl 9354
law 9357
subst 9356 666 2364 2371 9358
* 3312 17
* 3567 1
* 17 1190
= 9361 9362
spec 8560 112 8561
spec 9363 17 9364
* 148 17
* 146 112
= 9367 501
refl 9366
law 9369
subst 9368 148 3312 7866 9370
= 1 9367
* 146 1
* 127 70
= 9373 9374
spec 7841 5 7842
spec 9375 17 9376
subst 9372 9366 9345 9377 9370
subst 9353 9366 9360 9371 9378
subst 9353 9360 9354 9365 9379
subst 9353 9354 8830 9359 9380
refl 9350
law 9382
subst 9352 9345 8830 9381 9383
+ 1 9347
= 9348 9385
refl 9346
law 9387
subst 9386 148 3312 7866 9388
subst 9349 9350 9340 9384 9389
* 127 25
+ 146 1190
= 9391 9392
spec 2408 5 2409
spec 9393 7148 9394
subst 9339 9346 9340 9390 9395
subst 9339 9340 9314 9344 9396
refl 9336
law 9398
subst 9338 9330 9314 9397 9399
+ 1 9333
= 9334 9401
= 9332 1
* 51 7148
+ 376 9404
+ 1824 7911
= 9406 1
+ 5 9404
+ 17 7911
= 9409 25
spec 56 7148 1222
refl 9408
law 9412
subst 9410 9404 7148 9411 9413
+ 1 7911
= 9406 9415
refl 9405
law 9417
subst 9416 376 5 7925 9418
subst 9407 9408 9319 9414 9419
spec 7932 7148 7938
subst 9403 9405 9319 9420 9421
refl 9331
law 9423
subst 9402 9329 9319 9422 9424
subst 9335 9336 9323 9400 9425
spec 8031 9319 8032
subst 9322 9331 9323 9426 9427
subst 9322 9323 9316 9328 9428
* 1658 9306
* 6650 9308
= 9431 8029
= 9308 1
* 1604 5
* 1658 17
= 9435 1
+ 376 69
+ 1824 666
= 9438 1
+ 5 69
+ 17 666
= 9441 25
refl 9440
law 9443
subst 9442 69 7148 8731 9444
= 9438 8855
refl 9437
law 9447
subst 9446 376 5 7925 9448
subst 9439 9440 9319 9445 9449
= 8010 8013
spec 1848 17 1849
spec 9451 5 9452
subst 9436 9437 9319 9450 9453
= 9308 8464
refl 9306
law 9456
subst 9455 168 1604 1710 9457
subst 9433 9434 9319 9454 9458
refl 9430
law 9460
subst 9432 9306 9319 9459 9461
* 1 9308
= 9309 9463
subst 9464 233 1658 7507 9312
subst 9318 9430 9320 9462 9465
subst 9318 9320 9316 9429 9466
subst 9317 9307 9316 9467 9312
+ 5 3312
* 1604 9469
+ 17 3567
* 1658 9471
= 9472 1
+ 7148 8830
+ 9469 9474
+ 2364 8929
+ 9471 9476
= 9477 1
+ 3312 9474
+ 5 9479
+ 3567 9476
+ 17 9481
= 9482 25
= 9481 1
+ 7148 9340
+ 3567 8929
+ 2364 9486
= 9487 8524
refl 9485
law 9489
subst 9488 9340 9314 9344 9490
+ 3567 8524
+ 2364 8496
= 9492 9493
+ 993 8
+ 993 1
+ 5 9496
= 9495 9497
all 9498
spec 34 3312 1222
spec 9499 7148 9500
spec 9494 8830 9501
subst 9484 9485 9315 9491 9502
refl 9480
law 9504
subst 9483 9479 9315 9503 9505
+ 9471 1
+ 17 8496
= 9507 9508
spec 6415 3312 6416
spec 9509 9474 9510
subst 9478 9480 9316 9506 9511
* 51 9469
* 17 9469
+ 9513 9514
* 51 9471
* 112 9471
+ 9516 9517
= 9518 1
+ 9469 9514
+ 9471 9517
= 9521 9507
= 9517 1
+ 69 8965
* 112 3567
+ 666 9525
= 9526 1
+ 7148 8965
+ 2364 9525
= 9529 8524
= 9525 1
* 7148 112
spec 8598 112 8599
* 666 127
= 9534 2255
refl 8975
law 9536
subst 9535 69 7148 8731 9537
= 1 9534
spec 8873 112 8874
subst 9539 8975 8965 9540 9537
subst 9531 8975 9532 9538 9541
subst 9531 9532 8830 9533 9542
refl 9528
law 9544
subst 9530 8965 8830 9543 9545
+ 1 9525
= 9526 9547
refl 9524
law 9549
subst 9548 69 7148 8731 9550
subst 9527 9528 9474 9546 9551
* 112 25
+ 666 610
= 9553 9554
spec 7343 5 7344
spec 9555 3312 9556
subst 9523 9524 9474 9552 9557
refl 9520
law 9559
subst 9522 9514 9474 9558 9560
+ 1 9517
= 9518 9562
= 9516 1
+ 376 8634
* 51 3567
+ 1824 9566
= 9567 1
+ 5 8634
+ 17 9566
= 9570 25
spec 56 3312 1222
refl 9569
law 9573
subst 9571 8634 3312 9572 9574
+ 1 9566
= 9567 9576
refl 9565
law 9578
subst 9577 376 5 7925 9579
subst 9568 9569 9469 9575 9580
spec 7932 3312 7938
subst 9564 9565 9469 9581 9582
refl 9515
law 9584
subst 9563 9513 9469 9583 9585
subst 9519 9520 9475 9561 9586
spec 9451 9469 9452
subst 9473 9515 9475 9587 9588
subst 9473 9475 9316 9512 9589
* 1604 3047
* 1658 9150
= 9592 8010
= 9150 1
* 1658 5
* 6650 17
= 9596 1
+ 376 148
+ 1824 146
= 9599 1
+ 5 148
+ 17 146
= 9602 25
refl 9601
law 9604
subst 9603 148 3312 7866 9605
+ 1 146
= 9599 9607
refl 9598
law 9609
subst 9608 376 5 7925 9610
subst 9600 9601 9469 9606 9611
spec 8031 5 8032
subst 9597 9598 9469 9612 9613
= 9150 8464
refl 3047
law 9616
subst 9615 233 1658 7507 9617
subst 9594 9595 9469 9614 9618
refl 9591
law 9620
subst 9593 3047 9469 9619 9621
* 1 9150
= 9303 9623
refl 9297
law 9625
subst 9624 168 1604 1710 9626
subst 9305 9591 9470 9622 9627
subst 9305 9470 9316 9590 9628
subst 9305 9316 9307 9468 9629
subst 9305 9307 3842 9313 9630
subst 9304 9297 3842 9631 9626
* 5435 1
= 9633 9176
= 1 9300
= 9300 1
* 391 233
* 9637 3842
* 397 287
* 9639 5435
* 1 5435
= 9640 9641
* 397 1
= 9643 9234
spec 66 391 1222
spec 9644 233 9645
refl 9638
law 9647
subst 9642 9637 3842 9646 9648
= 1 9640
* 9639 1
* 397 298
= 9651 9652
* 454 5
* 9654 1
* 454 59
= 9655 9656
all 9657
spec 86 391 1222
spec 9658 233 9659
spec 9653 3842 9660
subst 9650 9638 9298 9661 9648
subst 9636 9638 9117 9649 9662
refl 9298
law 9664
subst 9635 9298 9117 9663 9665
refl 9118
law 9667
subst 9634 9117 9298 9666 9668
subst 9302 3842 9297 9632 9669
* 9150 1
* 4421 9671
* 9303 9643
= 9672 9673
* 4467 59
* 454 1
* 295 9676
= 9675 9677
all 9678
* 290 17
* 9680 59
* 474 70
= 9681 9682
all 9683
all 9684
spec 672 168 1222
spec 9685 391 9686
spec 9679 3047 9687
spec 9674 9159 9688
subst 9296 9299 9118 9670 9689
refl 9180
law 9691
subst 9295 9180 9118 9690 9692
refl 9174
law 9694
subst 9294 9118 9180 9693 9695
subst 9179 9182 9165 9292 9696
+ 9171 1
= 9172 9698
refl 9170
law 9700
subst 9699 9116 9119 1222 9701
subst 9173 9174 9165 9697 9702
+ 9152 1
* 5436 9704
+ 9171 9270
= 9705 9706
* 9140 8
+ 9141 9276
= 9708 9709
all 9710
spec 74 3843 1222
spec 9711 9160 9712
spec 9707 1 9713
subst 9168 9170 9165 9703 9714
mp 9166 9167 9715
intro 9716
mp 9158 9162 9717
intro 9718
mp 9149 1222 9719
intro 9720
gen 9721
mp 9122 9138 9722
intro 9723
dne 9724
mp 9115 1222 9725
intro 9726
gen 9727
mp 9033 9106 9728
intro 9729
dne 9730
mp 9030 1222 9731
intro 9732
gen 9733
mp 218 1222 9734
intro 9735
dne 9736
intro 9737
intro 9738
intro 9739
intro 9740
gen 9741
gen 9742
gen 9743
gen 9744
mp 714 9020 9745
intro 9746
* 2312 69
= 9748 1
* 112 83
* 112 69
* 127 9751
= 9752 1
* 112 7445
* 146 148
= 1 9755
spec 9375 70 9376
refl 668
law 9758
subst 9756 668 9754 9757 9759
= 9752 1190
= 9751 1
* 17 148
= 1 9763
= 9763 1
= 9763 70
refl 7445
law 9767
subst 9766 70 8464 8584 9768
subst 9765 8963 8826 8984 9769
subst 9764 7445 8826 9770 9768
* 17 64
= 9345 1
* 1 69
= 9354 59
refl 9774
law 9776
subst 9775 69 7148 8731 9777
* 8464 5
spec 8576 5 8577
* 70 5
= 9366 8464
refl 9781
law 9783
subst 9782 70 8464 8584 9784
= 1 9366
spec 8559 5 8589
subst 9786 9781 9772 9787 9784
subst 9773 9781 9779 9785 9788
subst 9773 9779 9774 9780 9789
subst 9773 9774 8826 9778 9790
= 9751 610
refl 83
law 9793
subst 9792 59 64 8552 9794
subst 9762 9772 8826 9791 9795
subst 9762 8826 7445 9771 9796
refl 9750
law 9798
subst 9761 83 7445 9797 9799
subst 9753 9754 668 9760 9800
spec 7840 59 7843
subst 9749 9750 668 9801 9802
gen 9803
gen 9804
gen 9805
gen 9806
mp 673 9747 9807
intro 9808
spec 655 1 1222
mp 601 9810 1222
* 168 1
* 17 8461
s 9813
= 9812 9814
imp 9815 89
all 9816
imp 9817 89
s 59
* 6 9819
= 9820 659
spec 9816 9819 1222
s 64
* 193 9823
* 1 1
* 1 9825
s 9826
= 9824 9827
subst 2867 5 193 1222 2869
* 6 5
s 9830
* 4095 9831
= 9832 1
+ 9825 9826
+ 9825 9834
+ 9825 9835
+ 1 9836
+ 1 9837
+ 1 9838
+ 51 9839
+ 51 9840
* 193 193
* 193 9842
s 9843
* 6 6
* 6 9845
s 9846
= 1 9847
= 9847 1
+ 9840 51
+ 657 658
+ 657 9851
+ 657 9852
+ 5 9853
+ 5 9854
+ 5 9855
+ 51 9856
+ 9857 51
= 9858 1
+ 9839 51
+ 51 9860
+ 9856 51
+ 51 9862
= 9863 227
= 9862 1
+ 51 9838
+ 1 9866
spec 7967 9838 7969
+ 9838 51
+ 1 9869
+ 9855 51
+ 5 9871
= 9872 8
= 9871 1
+ 51 9837
+ 1 9875
spec 7967 9837 7969
+ 9837 51
+ 1 9878
+ 9854 51
+ 5 9880
= 9881 8
= 9880 1
+ 51 9836
+ 1 9884
spec 7967 9836 7969
+ 9836 51
+ 1 9887
+ 9853 51
+ 5 9889
= 9890 8
= 9889 1
+ 51 9835
+ 9825 9893
+ 657 227
+ 657 1
+ 51 9896
= 9895 9897
+ 8461 8
+ 8461 1
+ 5 9900
= 9899 9901
all 9902
spec 34 9825 1222
spec 9903 51 9904
spec 9898 9835 9905
+ 9835 51
+ 9825 9907
+ 9852 51
+ 657 9909
= 9910 9896
= 9909 1
+ 51 9834
+ 9825 9913
spec 9898 9834 9905
+ 9834 51
+ 9825 9916
+ 9851 51
+ 657 9918
= 9919 9896
= 9918 1
+ 51 9826
+ 9825 9922
spec 9898 9826 9905
+ 9826 51
+ 9825 9925
+ 658 51
+ 657 9927
= 9928 9896
+ 658 1
+ 1 658
= 9930 9931
spec 15 9826 1222
spec 9932 51 9933
refl 9926
law 9935
subst 9929 9925 9922 9934 9936
+ 9851 1
+ 657 9930
= 9938 9939
+ 8461 5
+ 9941 1
= 9942 9899
all 9943
spec 23 9825 1222
spec 9944 9826 9945
spec 9940 51 9946
subst 9921 9926 9923 9937 9947
subst 9921 9923 9913 9924 9948
refl 9917
law 9950
subst 9920 9916 9913 9949 9951
+ 9852 1
+ 657 9938
= 9953 9954
spec 9944 9834 9945
spec 9955 51 9956
subst 9912 9917 9914 9952 9957
subst 9912 9914 9893 9915 9958
refl 9908
law 9960
subst 9911 9907 9893 9959 9961
+ 9853 1
+ 657 9953
= 9963 9964
spec 9944 9835 9945
spec 9965 51 9966
subst 9892 9908 9894 9962 9967
subst 9892 9894 9884 9906 9968
refl 9888
law 9970
subst 9891 9887 9884 9969 9971
+ 9854 1
+ 5 9963
= 9973 9974
spec 22 9836 6458
spec 9975 51 9976
subst 9883 9888 9885 9972 9977
subst 9883 9885 9875 9886 9978
refl 9879
law 9980
subst 9882 9878 9875 9979 9981
+ 9855 1
+ 5 9973
= 9983 9984
spec 22 9837 6458
spec 9985 51 9986
subst 9874 9879 9876 9982 9987
subst 9874 9876 9866 9877 9988
refl 9870
law 9990
subst 9873 9869 9866 9989 9991
+ 9856 1
+ 5 9983
= 9993 9994
spec 22 9838 6458
spec 9995 51 9996
subst 9865 9870 9867 9992 9997
subst 9865 9867 9840 9868 9998
refl 9861
law 10000
subst 9864 9860 9840 9999 10001
+ 9857 1
+ 51 9993
= 10003 10004
spec 1667 9839 1668
spec 10005 51 10006
subst 9859 9861 9841 10002 10007
s 9840
= 1 9858
+ 9840 0
s 10011
+ 9857 0
s 10013
= 10014 193
add0 9840
law 10016
refl 10012
law 10018
subst 10015 10011 9840 10017 10019
addS 9840 0
law 10021
subst 9859 10012 10009 10020 10022
refl 9850
law 10024
subst 10010 9850 10009 10023 10025
= 9847 193
= 9846 1
+ 1 9825
+ 1 10029
+ 51 10030
* 227 10031
+ 5 657
+ 5 10033
+ 51 10034
* 1663 10035
= 10036 1
+ 1 9835
+ 10031 10038
+ 5 9852
+ 10035 10040
= 10041 1
+ 10030 10038
+ 51 10043
+ 10034 10040
+ 51 10045
= 10046 227
= 10045 1
+ 10029 10038
+ 1 10049
+ 10033 10040
+ 5 10051
= 10052 8
= 10051 1
+ 9825 10038
+ 1 10055
+ 657 10040
+ 5 10057
= 10058 8
+ 657 8
+ 5 9896
= 10060 10061
spec 9903 1 9904
spec 10062 9835 10063
refl 10056
law 10065
subst 10059 10055 9837 10064 10066
+ 10033 1
= 10068 10061
spec 22 9825 6458
spec 10069 10038 10070
subst 10054 10056 9838 10067 10071
refl 10050
law 10073
subst 10053 10049 9838 10072 10074
+ 10034 1
+ 5 10068
= 10076 10077
spec 22 10029 6458
spec 10078 10038 10079
subst 10048 10050 9839 10075 10080
refl 10044
law 10082
subst 10047 10043 9839 10081 10083
+ 10035 1
+ 51 10076
= 10085 10086
spec 1667 10030 1668
spec 10087 10038 10088
subst 10042 10044 9840 10084 10089
* 51 10031
* 1 10031
+ 10091 10092
* 51 10035
* 5 10035
+ 10094 10095
= 10096 1
+ 10031 10092
+ 10035 10095
= 10099 10085
= 10095 1
* 1 10030
+ 52 10102
* 5 10034
+ 2742 10104
= 10105 1
+ 1 10102
+ 5 10104
= 10108 8
= 10104 1
* 1 10029
+ 9825 10111
* 5 10033
+ 657 10113
= 10114 9896
* 5 8
+ 657 59
= 10116 10117
spec 73 1 2761
spec 10118 9825 10119
refl 10112
law 10121
subst 10115 10111 9834 10120 10122
spec 10118 10029 10119
subst 10110 10112 9835 10123 10124
refl 10107
law 10126
subst 10109 10102 9835 10125 10127
+ 1 10104
= 10105 10129
refl 10103
law 10131
subst 10130 52 1 2748 10132
subst 10106 10107 10038 10128 10133
spec 2760 10030 2762
subst 10101 10103 10038 10134 10135
refl 10098
law 10137
subst 10100 10092 10038 10136 10138
+ 1 10095
= 10096 10140
= 10094 1
* 51 10030
+ 3282 10143
* 51 10034
+ 3282 10145
= 10146 1
+ 51 10143
+ 51 10145
= 10149 227
= 10145 1
* 51 10029
+ 55 10152
* 51 10033
+ 376 10154
= 10155 1
+ 1 10152
+ 5 10154
= 10158 8
= 10154 1
* 51 9825
+ 55 10161
* 51 657
+ 376 10163
= 10164 1
+ 1 10161
+ 5 10163
= 10167 8
spec 56 9825 1222
refl 10166
law 10170
subst 10168 10161 9825 10169 10171
+ 1 10163
= 10164 10173
refl 10162
law 10175
subst 10174 55 1 3202 10176
subst 10165 10166 10029 10172 10177
spec 7936 1 7937
spec 7935 9825 10179
subst 10160 10162 10029 10178 10180
refl 10157
law 10182
subst 10159 10152 10029 10181 10183
+ 1 10154
= 10155 10185
refl 10153
law 10187
subst 10186 55 1 3202 10188
subst 10156 10157 10030 10184 10189
spec 7935 10029 10179
subst 10151 10153 10030 10190 10191
refl 10148
law 10193
subst 10150 10143 10030 10192 10194
+ 1 10145
= 10146 10196
refl 10144
law 10198
subst 10197 3282 51 3348 10199
subst 10147 10148 10031 10195 10200
spec 8652 10030 8653
subst 10142 10144 10031 10201 10202
refl 10093
law 10204
subst 10141 10091 10031 10203 10205
subst 10097 10098 10039 10139 10206
spec 1848 1 1849
spec 1847 10031 10208
subst 10037 10093 10039 10207 10209
subst 10037 10039 9840 10090 10210
* 227 9842
* 1663 9845
= 10213 1845
= 9845 1
* 227 227
* 1663 1663
= 10217 1
+ 227 10029
spec 1666 10029 9074
* 1 227
+ 8650 10221
* 51 1663
* 5 1663
+ 10223 10224
= 10225 1
+ 227 10221
+ 1663 10224
= 10228 1664
= 10224 1
+ 52 9825
+ 2742 657
+ 1 657
= 10232 10233
refl 10231
law 10235
subst 10234 52 1 2748 10236
spec 2760 1 2762
subst 10230 10231 10029 10237 10238
refl 10227
law 10240
subst 10229 10221 10029 10239 10241
+ 1 10224
= 10225 10243
= 10223 1
+ 3282 376
= 10246 1
+ 51 55
+ 51 376
= 10249 227
refl 10248
law 10251
subst 10250 55 1 3202 10252
+ 1 376
= 10246 10254
refl 8651
law 10256
subst 10255 3282 51 3348 10257
subst 10247 10248 227 10253 10258
spec 8652 1 8653
subst 10245 8651 227 10259 10260
refl 10222
law 10262
subst 10244 8650 227 10261 10263
subst 10226 10227 10219 10242 10264
spec 1847 227 10208
subst 10218 10222 10219 10265 10266
subst 10218 10219 10031 10220 10267
* 227 193
* 1663 6
= 10270 1845
refl 10269
law 10272
subst 10271 193 227 9095 10273
* 1 6
= 9845 10275
refl 9842
law 10277
subst 10276 193 227 9095 10278
subst 10215 10269 10216 10274 10279
subst 10215 10216 10031 10268 10280
refl 10212
law 10282
subst 10214 9842 10031 10281 10283
* 1 9845
= 9846 10285
refl 9843
law 10287
subst 10286 193 227 9095 10288
subst 10028 10212 10032 10284 10289
subst 10028 10032 9840 10211 10290
refl 9844
law 10292
subst 10027 9843 9840 10291 10293
subst 9849 10009 9850 10026 10294
subst 9849 9850 9841 10008 10295
subst 9848 9844 9841 10296 10293
+ 51 227
+ 51 10029
* 10298 10299
+ 51 1663
+ 51 10033
* 10301 10302
= 10303 1
+ 1 10038
+ 51 10305
+ 10299 10306
+ 5 10040
+ 51 10308
+ 10302 10309
= 10310 1
+ 10029 10306
+ 51 10312
+ 10033 10309
+ 51 10314
= 10315 227
= 10314 1
+ 9825 10306
+ 1 10318
+ 657 10309
+ 5 10320
= 10321 8
= 10320 1
+ 9825 10305
+ 51 10324
+ 657 10308
+ 51 10326
= 10327 227
= 10326 1
spec 10062 10038 10063
subst 10329 10056 9838 10067 10330
refl 10325
law 10332
subst 10328 10324 9838 10331 10333
spec 9898 10305 9905
subst 10323 10325 9866 10334 10335
refl 10319
law 10337
subst 10322 10318 9866 10336 10338
spec 10069 10306 10070
subst 10317 10319 9867 10339 10340
subst 10317 9867 9840 9868 10341
refl 10313
law 10343
subst 10316 10312 9840 10342 10344
+ 10302 1
+ 51 10068
= 10346 10347
spec 1667 10029 1668
spec 10348 10306 10349
subst 10311 10313 9841 10345 10350
* 51 10299
* 227 10299
+ 10352 10353
* 51 10302
* 1663 10302
+ 10355 10356
= 10357 1
+ 10299 10353
+ 10302 10356
= 10360 10346
= 10356 1
+ 1 9834
+ 10299 10363
+ 5 9851
+ 10302 10365
= 10366 1
+ 10029 10363
+ 51 10368
+ 10033 10365
+ 51 10370
= 10371 227
= 10370 1
+ 9825 10363
+ 1 10374
+ 657 10365
+ 5 10376
= 10377 8
spec 10062 9834 10063
refl 10375
law 10380
subst 10378 10374 10038 10379 10381
spec 10069 10363 10070
subst 10373 10375 10305 10382 10383
refl 10369
law 10385
subst 10372 10368 10305 10384 10386
spec 10348 10363 10349
subst 10367 10369 10306 10387 10388
* 1 10299
+ 10352 10390
* 5 10302
+ 10355 10392
= 10393 1
+ 10299 10390
+ 10302 10392
= 10396 10346
= 10392 1
+ 52 10111
+ 2742 10113
= 10400 1
+ 1 10111
+ 5 10113
= 10403 8
refl 10402
law 10405
subst 10404 10111 9834 10120 10406
+ 1 10113
= 10400 10408
refl 10399
law 10410
subst 10409 52 1 2748 10411
subst 10401 10402 10363 10407 10412
spec 2760 10029 2762
subst 10398 10399 10363 10413 10414
refl 10395
law 10416
subst 10397 10390 10363 10415 10417
+ 1 10392
= 10393 10419
= 10355 1
+ 3282 10152
+ 3282 10154
= 10423 1
+ 51 10152
+ 51 10154
= 10426 227
refl 10425
law 10428
subst 10427 10152 10029 10181 10429
= 10423 10185
refl 10422
law 10432
subst 10431 3282 51 3348 10433
subst 10424 10425 10299 10430 10434
spec 8652 10029 8653
subst 10421 10422 10299 10435 10436
refl 10391
law 10438
subst 10420 10352 10299 10437 10439
subst 10394 10395 10364 10418 10440
spec 1847 10299 10208
subst 10362 10391 10364 10441 10442
subst 10362 10364 10306 10389 10443
refl 10359
law 10445
subst 10361 10353 10306 10444 10446
+ 1 10356
= 10357 10448
refl 10354
law 10450
subst 10449 10352 10299 10437 10451
subst 10358 10359 10307 10447 10452
* 10301 1
+ 55 1845
= 10454 10455
spec 1848 227 1849
spec 10456 10299 10457
subst 10304 10354 10307 10453 10458
subst 10304 10307 9841 10351 10459
* 193 1
s 10461
* 10298 10462
* 10301 9831
= 10464 10454
= 9831 1
+ 10029 51
+ 10033 51
= 10468 1
+ 51 9825
+ 1 10470
spec 7967 9825 7969
+ 9825 51
+ 1 10473
+ 657 51
+ 5 10475
= 10476 8
= 9896 10233
spec 15 9825 1222
spec 10478 51 10479
refl 10474
law 10481
subst 10477 10473 10470 10480 10482
spec 10069 51 10070
subst 10469 10474 10471 10483 10484
subst 10469 10471 10299 10472 10485
s 10029
= 1 10468
+ 10029 0
s 10489
+ 10033 0
s 10491
= 10492 193
add0 10029
law 10494
refl 10490
law 10496
subst 10493 10489 10029 10495 10497
addS 10029 0
law 10499
subst 10469 10490 10487 10498 10500
refl 10467
law 10502
subst 10488 10467 10487 10501 10503
= 9831 193
= 9830 1
* 227 1
* 1663 5
= 10508 1
+ 55 9825
+ 376 657
= 10511 10233
refl 10510
law 10513
subst 10512 55 1 3202 10514
spec 1847 1 10208
subst 10509 10510 10029 10515 10516
= 9830 64
refl 10461
law 10519
subst 10518 193 227 9095 10520
subst 10506 10507 10029 10517 10521
refl 10462
law 10523
subst 10505 10461 10029 10522 10524
subst 10466 10487 10467 10504 10525
subst 10466 10467 10299 10486 10526
refl 10463
law 10528
subst 10465 10462 10299 10527 10529
* 1 9831
= 9832 10531
s 193
= 4095 1
+ 227 51
+ 1663 51
= 10536 1
+ 51 3375
+ 51 3145
= 10539 227
refl 10538
law 10541
subst 10540 3375 227 9079 10542
spec 1666 51 9074
subst 10537 10538 10298 10543 10544
s 227
= 1 10536
+ 227 0
s 10548
+ 1663 0
s 10550
= 10551 193
add0 227
law 10553
refl 10549
law 10555
subst 10552 10548 227 10554 10556
addS 227 0
law 10558
subst 10537 10549 10546 10557 10559
refl 10535
law 10561
subst 10547 10535 10546 10560 10562
= 4095 193
refl 10533
law 10565
subst 10564 193 227 9095 10566
subst 10534 10546 10535 10563 10567
subst 10534 10535 10298 10545 10568
* 10533 10462
refl 10570
law 10571
subst 10532 10533 10298 10569 10572
subst 9833 10463 10300 10530 10573
subst 9833 10300 9841 10460 10574
subst 9833 9841 9844 10297 10575
subst 9828 193 5 9829 10576
mp 9821 9822 10577
intro 10578
mp 9818 1222 10579
intro 10580
gen 10581
mp 196 9811 10582
intro 10583
dne 10584
intro 10585
gen 10586
mp 665 9809 10587
intro 10588
spec 198 1 1222
spec 2010 1 2011
mp 601 10591 1222
subst 2917 1 0 1222 2196
mp 2008 10592 10593
intro 10594
mp 192 10590 10595
intro 10596
gen 10597
mp 656 10589 10598
intro 10599
imp 1517 640
imp 601 10601
all 10602
imp 10603 644
imp 10604 89
imp 10605 89
imp 601 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 652 10611
all 10612
= 8 0
imp 10614 89
all 10615
imp 10616 89
imp 10617 640
imp 601 10618
all 10619
imp 10620 200
imp 10621 89
imp 10622 89
imp 601 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
ind 652
= 59 168
imp 10630 89
all 10631
imp 10632 89
imp 10617 10633
imp 601 10634
all 10635
imp 102 89
imp 10636 10637
imp 10638 89
imp 10639 89
imp 231 10640
imp 10641 89
spec 10626 193 1222
mp 231 1222 9035
= 227 0
imp 10645 89
all 10646
imp 10647 89
spec 181 0 1222
imp 108 601
imp 597 10650
all 10651
spec 125 51 1222
spec 10652 1 10653
spec 10651 0 10654
mp 601 10655 1222
mp 10617 10656 1222
mp 10648 10649 10657
intro 10658
dne 10659
intro 10660
intro 10661
gen 10662
mp 10636 1222 10663
mp 102 10664 5811
intro 10665
mp 10639 10644 10666
intro 10667
mp 10642 10643 10668
intro 10669
mp 10628 10629 10670
= 8 287
imp 10672 89
all 10673
imp 10674 89
imp 10675 640
imp 601 10676
all 10677
imp 857 89
imp 10678 10679
imp 10680 89
imp 10681 89
imp 601 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
* 5 168
= 227 10688
imp 10689 89
all 10690
imp 10691 89
* 17 233
= 59 10693
imp 10694 89
all 10695
imp 10696 89
imp 1517 10697
imp 601 10698
all 10699
= 113 10688
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
imp 10700 10705
imp 10706 89
imp 10707 89
imp 10692 10708
imp 10709 89
spec 10685 10275 1222
= 227 168
imp 10712 89
all 10713
imp 10714 89
spec 608 1 1222
spec 607 6 10716
mp 601 10717 1222
spec 231 5 1222
mp 10715 10718 10719
mp 10692 1222 10720
= 1 168
imp 10722 89
= 70 112
imp 10724 89
all 10725
imp 10726 89
= 70 148
imp 10728 89
all 10729
imp 10730 89
imp 10727 10731
spec 621 1 1222
spec 620 5 10733
spec 10732 168 10734
imp 681 729
imp 601 10736
spec 10737 1 1222
mp 601 10738 1222
spec 623 17 8343
spec 209 168 8341
mp 1517 10741 1222
mp 10723 10742 1222
mp 237 10740 10743
mp 636 10739 10744
mp 640 10735 10745
mp 10697 1222 10746
intro 10747
= 64 10688
spec 10695 5 1222
= 8464 10693
subst 2917 1 168 1222 2196
* 1 233
= 238 10753
spec 66 168 1222
spec 10754 5 10755
subst 10751 168 1 10752 10756
mp 10749 10750 10757
intro 10758
mp 10697 1222 10759
intro 10760
mp 10723 10748 10761
intro 10762
dne 10763
intro 10764
intro 10765
gen 10766
mp 10700 1222 10767
= 8 10688
imp 10769 89
all 10770
imp 10771 89
spec 2061 1 2062
spec 5988 10275 10773
mp 121 10774 1222
spec 631 1 1222
spec 630 6 10776
mp 10715 10777 10719
mp 10772 10775 10778
mp 10704 10768 10779
intro 10780
mp 10707 10721 10781
intro 10782
mp 10710 10711 10783
intro 10784
intro 10785
mp 121 1222 1222
intro 10787
intro 10788
mp 645 1222 10789
intro 10790
dne 10791
mp 121 10786 10792
intro 10793
mp 643 1222 1222
intro 10795
intro 10796
mp 645 1222 10797
intro 10798
dne 10799
mp 643 10794 10800
intro 10801
mp 646 1222 1222
intro 10803
intro 10804
mp 648 1222 10805
intro 10806
dne 10807
mp 646 10802 10808
intro 10809
mp 648 1222 5142
intro 10811
dne 10812
mp 601 10810 10813
intro 10814
mp 649 10815 1222
mp 10687 1222 10816
intro 10817
gen 10818
mp 651 1222 10819
intro 10820
dne 10821
intro 10822
gen 10823
mp 10613 10671 10824
gen 10825
mp 654 10600 10826
intro 10827
+ 2907 1
= 10829 69
imp 10830 89
all 10831
imp 10832 89
= 25 2907
imp 10834 89
all 10835
imp 10836 89
= 113 2383
imp 10838 89
all 10839
imp 10840 89
+ 2383 1
= 10842 5
imp 10843 89
all 10844
imp 10845 89
imp 10846 121
imp 10841 10847
spec 5989 2742 5990
spec 10848 59 10849
= 5 2742
imp 2094 121
spec 110 5 1222
spec 10852 2742 10853
= 1 2907
refl 2742
law 10856
subst 10855 2742 5 6533 10857
mp 10851 10854 10858
mp 10837 10850 10859
= 10842 148
imp 10861 89
all 10862
imp 10863 89
imp 601 10864
imp 1761 10865
= 147 2065
imp 10867 89
all 10868
imp 10869 89
imp 108 10870
imp 1765 10871
all 10872
= 1777 112
imp 10874 89
all 10875
imp 10876 89
* 289 17
+ 10878 1
= 10879 148
imp 10880 89
all 10881
imp 10882 89
imp 108 10883
imp 10877 10884
all 10885
all 10886
spec 157 5 1222
spec 10887 5 10888
spec 10873 51 10889
spec 10866 1 10890
mp 2802 10891 5175
mp 601 10892 1222
mp 10833 10860 10893
intro 10894
gen 10895
gen 10896
mp 632 10828 10897
intro 10898
+ 1612 1
= 10900 3145
imp 10901 89
all 10902
imp 10903 89
= 7212 18
imp 10905 89
all 10906
imp 10907 89
imp 10908 5986
all 10909
spec 166 5 1222
spec 10910 1 10911
spec 164 51 10912
= 169 3145
imp 10914 89
all 10915
imp 10916 89
= 10900 168
imp 10918 89
all 10919
imp 10920 89
+ 1614 1
= 10922 233
imp 10923 89
all 10924
imp 10925 89
= 10922 5
imp 10927 89
all 10928
imp 10929 89
imp 1932 10930
imp 10926 10931
+ 6675 1
= 10933 17
imp 10934 89
all 10935
imp 10936 89
= 10933 5
imp 10938 89
all 10939
imp 10940 89
imp 108 10941
imp 10937 10942
all 10943
spec 125 3145 1222
spec 10944 6 10945
spec 10932 3375 10946
= 3145 6
imp 3150 10930
spec 110 3145 1222
spec 10949 6 10950
refl 6
law 10952
subst 10722 6 1663 3165 10953
subst 3150 1663 6 10954 3148
mp 10948 10951 10955
mp 10921 10947 10956
= 7 3145
imp 10958 89
all 10959
imp 10960 89
= 421 168
imp 10962 89
all 10963
imp 10964 89
imp 186 1932
imp 10965 10966
spec 3416 193 3417
spec 10967 3375 10968
mp 173 10969 1222
= 193 3375
imp 9077 186
spec 110 193 1222
spec 10972 3375 10973
subst 9080 3375 227 9079 9093
subst 9077 227 3375 10975 9095
mp 10971 10974 10976
mp 10961 10970 10977
mp 10917 10957 10978
mp 10904 10913 10979
intro 10980
gen 10981
gen 10982
mp 625 10899 10983
intro 10984
= 1190 666
imp 10986 89
all 10987
imp 10988 89
* 112 64
= 10990 69
spec 10987 64 1222
* 127 7148
= 10993 1
* 610 5
* 2065 17
= 10996 8464
refl 10995
law 10998
subst 10997 610 17 1222 10999
= 1 10996
spec 7841 1 7842
spec 7375 5 11002
subst 11001 10995 10990 11003 10999
subst 10994 10995 69 11000 11004
mp 10991 10992 11005
intro 11006
mp 10989 1222 11007
intro 11008
gen 11009
mp 613 1222 11010
intro 11011
dne 11012
intro 11013
gen 11014
gen 11015
gen 11016
mp 622 10985 11017
intro 11018
+ 3282 1
= 11020 69
imp 11021 89
all 11022
imp 11023 89
= 227 3282
imp 11025 89
all 11026
imp 11027 89
= 11020 5
imp 11029 89
all 11030
imp 11031 89
imp 11032 601
imp 11028 11033
spec 10652 3282 10653
spec 11034 59 11035
= 51 3282
imp 2824 601
spec 110 51 1222
spec 11038 3282 11039
= 1 3282
refl 3282
law 11042
subst 11041 3282 51 3348 11043
mp 11037 11040 11044
mp 11028 11036 11045
= 11020 148
imp 11047 89
all 11048
imp 11049 89
imp 601 11050
imp 791 11051
= 6040 2065
imp 11053 89
all 11054
imp 11055 89
imp 108 11056
imp 677 11057
all 11058
spec 6055 5 6056
spec 11059 51 11060
spec 11052 1 11061
mp 597 11062 1222
mp 601 11063 1222
mp 11024 11046 11064
intro 11065
intro 11066
gen 11067
gen 11068
mp 609 11019 11069
intro 11070
= 288 2215
imp 11072 89
all 11073
imp 11074 89
+ 2220 127
= 17 11076
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
imp 11075 11081
imp 11082 89
imp 11083 89
imp 2213 11084
imp 11085 89
imp 11086 89
imp 390 11087
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
imp 11092 89
all 11093
imp 11094 89
imp 2240 104
imp 11095 11096
all 11097
all 11098
imp 591 11099
all 11100
imp 516 417
all 11102
all 11103
= 288 377
imp 11105 89
all 11106
imp 11107 89
+ 382 127
= 17 11109
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
imp 11108 11114
imp 11115 89
imp 11116 89
imp 11104 11117
imp 11118 89
imp 11119 89
imp 390 11120
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 11125 89
all 11126
imp 11127 89
imp 11104 548
imp 11129 89
imp 11130 89
imp 390 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 11139 104
imp 11128 11140
all 11141
all 11142
ind 591
imp 516 470
all 11145
all 11146
imp 11147 548
imp 11148 89
imp 11149 89
imp 390 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
all 11156
imp 11157 89
imp 11158 560
spec 562 17 1222
spec 11159 1 11160
mp 11139 11161 1222
subst 2917 1 51 11162 2196
spec 11159 5 11160
mp 11128 11164 1222
subst 2094 51 1 11163 11165
intro 11166
intro 11167
gen 11168
gen 11169
mp 11143 11144 11170
= 17 2255
imp 11172 89
imp 2254 11173
imp 11174 89
imp 11175 89
all 11176
= 421 3482
imp 11178 89
all 11179
imp 11180 89
+ 3487 112
= 17 11182
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
imp 11181 11187
imp 11188 89
imp 11189 89
imp 3476 11190
imp 11191 89
imp 11192 89
imp 390 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
all 11199
imp 11200 89
imp 4994 1266
all 11202
all 11203
= 421 4977
imp 11205 89
all 11206
imp 11207 89
+ 4982 112
= 17 11209
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
imp 11208 11214
imp 11215 89
imp 11216 89
imp 11204 11217
imp 11218 89
imp 11219 89
imp 390 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
all 11226
imp 11227 89
imp 11228 2294
imp 11229 89
imp 11230 89
all 11231
imp 11232 89
imp 11201 11233
imp 396 1266
all 11235
all 11236
imp 11237 438
imp 11238 89
imp 11239 89
imp 390 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 453 1329
all 11249
all 11250
imp 11251 489
imp 11252 89
imp 11253 89
imp 390 11254
imp 11255 89
imp 11256 89
all 11257
imp 11258 89
imp 11259 89
all 11260
imp 11261 89
= 5 6672
imp 11263 89
imp 11262 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 11248 11269
all 11270
spec 511 112 1222
spec 11271 17 11272
spec 11234 5 11273
mp 11095 11274 1222
= 17 2292
imp 11276 89
imp 11228 11277
imp 11278 89
imp 11279 89
all 11280
= 288 3482
imp 11282 89
all 11283
imp 11284 89
+ 3487 127
= 17 11286
imp 11287 89
all 11288
imp 11289 89
imp 11290 89
imp 11285 11291
imp 11292 89
imp 11293 89
imp 3476 11294
imp 11295 89
imp 11296 89
imp 390 11297
imp 11298 89
imp 11299 89
all 11300
imp 11301 89
imp 11302 89
all 11303
imp 11304 89
imp 3548 89
imp 3596 11306
imp 11307 89
imp 11308 89
imp 390 11309
imp 11310 89
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
imp 3874 1329
all 11318
all 11319
* 3469 5
s 11321
= 421 11322
imp 11323 89
all 11324
imp 11325 89
* 1 11322
+ 11327 112
= 17 11328
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
imp 11326 11333
imp 11334 89
imp 11335 89
imp 11320 11336
imp 11337 89
imp 11338 89
imp 390 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 11347 11264
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
imp 11317 11352
imp 396 1329
all 11354
all 11355
imp 11356 438
imp 11357 89
imp 11358 89
imp 390 11359
imp 11360 89
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
imp 453 1373
all 11368
all 11369
imp 11370 489
imp 11371 89
imp 11372 89
imp 390 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
= 5 9234
imp 11382 89
imp 11381 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 11367 11388
all 11389
spec 511 127 1222
spec 11390 112 11391
spec 11353 5 11392
mp 11305 11393 1222
= 112 17
= 6360 1
mp 11276 1222 1222
intro 11397
intro 11398
mp 11278 1222 11399
intro 11400
dne 11401
subst 1209 17 2292 11402 3099
= 6360 6672
= 288 4977
imp 11405 89
all 11406
imp 11407 89
+ 4982 127
= 17 11409
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
imp 11408 11414
imp 11415 89
imp 11416 89
imp 11204 11417
imp 11418 89
imp 11419 89
imp 390 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
= 2921 11322
imp 11429 89
all 11430
imp 11431 89
+ 11327 289
= 17 11433
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
imp 11432 11438
imp 11439 89
imp 11440 89
imp 11320 11441
imp 11442 89
imp 11443 89
imp 390 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 11347 2094
imp 11452 11453
= 169 1313
imp 11455 89
all 11456
imp 11457 89
imp 11458 1373
all 11459
all 11460
* 3549 5
s 11462
= 288 11463
imp 11464 89
all 11465
imp 11466 89
* 1 11463
+ 11468 127
= 17 11469
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
imp 11467 11474
imp 11475 89
imp 11476 89
imp 11461 11477
imp 11478 89
imp 11479 89
imp 390 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
= 421 11463
imp 11489 89
all 11490
imp 11491 89
+ 11468 112
= 17 11493
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
imp 11492 11498
imp 11499 89
imp 11500 89
imp 11461 11501
imp 11502 89
imp 11503 89
imp 390 11504
imp 11505 89
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
all 11510
imp 11511 89
imp 11512 104
imp 11488 11513
all 11514
spec 11515 5 1222
spec 11454 1 11516
= 112 1024
imp 11518 89
imp 11428 11519
mp 11428 1222 1222
intro 11521
intro 11522
mp 11520 1222 11523
intro 11524
dne 11525
mp 11428 11517 11526
mp 11228 1222 1222
intro 11528
intro 11529
mp 11278 1222 11530
intro 11531
dne 11532
mp 11228 11527 11533
refl 1024
law 11535
subst 11404 5 1 11534 11536
subst 11396 2292 17 11403 11537
mp 11518 1222 1222
intro 11539
intro 11540
mp 11520 1222 11541
intro 11542
dne 11543
subst 2591 1024 17 11538 11544
mp 11395 1222 11545
intro 11546
gen 11547
mp 11281 11394 11548
intro 11549
dne 11550
mp 37 1222 11551
intro 11552
gen 11553
mp 11177 11275 11554
intro 11555
dne 11556
intro 11557
intro 11558
gen 11559
gen 11560
intro 11561
gen 11562
mp 11101 11171 11563
gen 11564
mp 593 11071 11565
intro 11566
= 5 51
= 17 51
= 288 3743
imp 11570 89
all 11571
imp 11572 89
+ 3748 127
= 112 11574
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
imp 11573 11579
imp 11580 89
= 112 1
imp 3756 11582
imp 11581 11583
= 169 3706
imp 11585 89
all 11586
imp 11587 89
+ 3711 17
= 127 11589
imp 11590 89
all 11591
imp 11592 89
imp 11593 89
imp 11588 11594
imp 11595 89
= 7 3706
imp 11597 89
all 11598
imp 11599 89
+ 3711 5
= 127 11601
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
imp 11600 11606
imp 11607 89
imp 11608 104
imp 11596 11609
all 11610
= 391 347
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
imp 345 11616
imp 11617 89
= 391 359
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
imp 358 11623
imp 11624 89
imp 11625 104
imp 11618 11626
all 11627
all 11628
all 11629
spec 372 5 1222
spec 11630 1 11631
spec 370 0 11632
spec 11611 17 11633
spec 11584 51 11634
mp 547 11635 1222
mp 390 11636 1222
intro 11637
mp 547 1222 1222
intro 11639
intro 11640
mp 549 1222 11641
intro 11642
dne 11643
mp 547 11638 11644
intro 11645
mp 535 1222 1222
intro 11647
intro 11648
mp 549 1222 11649
intro 11650
dne 11651
mp 535 11646 11652
intro 11653
mp 550 1222 1222
intro 11655
intro 11656
mp 552 1222 11657
intro 11658
dne 11659
mp 550 11654 11660
intro 11661
mp 552 1222 4396
intro 11663
dne 11664
mp 390 11662 11665
intro 11666
mp 553 11667 1222
mp 11569 1222 11668
intro 11669
gen 11670
mp 555 1222 11671
intro 11672
dne 11673
mp 11568 1222 11674
intro 11675
gen 11676
mp 558 1222 11677
intro 11678
dne 11679
intro 11680
gen 11681
gen 11682
mp 563 11567 11683
intro 11684
imp 11177 89
= 112 2292
imp 11687 89
imp 11228 11688
imp 11689 89
imp 11690 89
all 11691
imp 11692 89
s 9680
= 7 11694
imp 11695 89
all 11696
imp 11697 89
* 1 11694
+ 11699 5
= 112 11700
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
imp 11698 11705
imp 11706 89
imp 11707 89
all 11708
imp 3676 89
all 11710
imp 11711 89
all 11712
spec 285 5 1222
spec 11713 1 11714
spec 283 112 11715
= 127 6672
imp 11717 89
imp 11347 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
spec 11721 1 1222
= 127 383
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
imp 381 11729
imp 11730 89
= 391 268
imp 11732 89
all 11733
imp 11734 89
imp 11735 89
imp 257 11736
imp 11737 89
= 391 1159
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
imp 1158 11743
imp 11744 89
imp 11738 11745
imp 1249 11746
all 11747
all 11748
= 169 1271
imp 11750 89
all 11751
imp 11752 89
+ 1276 17
= 127 11754
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
imp 11753 11759
imp 11760 89
imp 11761 89
imp 11749 11762
imp 11763 89
imp 11764 89
imp 11731 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
spec 11226 17 1222
= 375 3743
imp 11772 89
all 11773
imp 11774 89
+ 3748 51
= 112 11776
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
imp 11775 11781
imp 11782 89
* 401 127
s 11784
= 457 11785
imp 11786 89
all 11787
imp 11788 89
* 1 11785
+ 11790 455
= 289 11791
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
imp 11789 11796
imp 11797 89
imp 967 11798
imp 453 11799
all 11800
all 11801
imp 11802 11708
imp 11803 89
imp 11804 89
imp 11783 11805
imp 11806 89
spec 11768 5 1222
mp 11783 1222 1222
= 421 3469
imp 11810 89
all 11811
imp 11812 89
* 1507 289
s 11814
= 1154 11815
imp 11816 89
all 11817
imp 11818 89
* 1 11815
+ 11820 1152
= 391 11821
imp 11822 89
all 11823
imp 11824 89
imp 11825 89
imp 11819 11826
imp 11827 89
imp 4506 11828
imp 11813 11829
* 401 391
s 11831
= 1253 11832
imp 11833 89
all 11834
imp 11835 89
* 1 11832
+ 11837 1251
= 397 11838
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
imp 11836 11843
imp 11844 89
imp 824 11845
imp 3553 11846
all 11847
spec 11848 5 1222
spec 11830 1 11849
= 2644 2206
imp 11851 89
all 11852
imp 11853 89
imp 4737 1932
imp 5021 11855
spec 3416 391 3417
spec 11856 392 11857
mp 453 11858 1222
spec 102 391 1222
mp 11854 11859 11860
mp 2210 11850 11861
mp 967 11862 1222
intro 11863
intro 11864
gen 11865
gen 11866
mp 11802 1222 11867
mp 11707 11868 1222
intro 11869
mp 11804 11809 11870
intro 11871
mp 11807 11808 11872
intro 11873
mp 11770 11771 11874
intro 11875
mp 11228 1222 11876
* 1533 17
s 11878
= 519 11879
imp 11880 89
all 11881
imp 11882 89
* 1 11879
+ 11884 517
= 112 11885
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
imp 11883 11890
imp 11891 89
= 288 11879
imp 11893 89
all 11894
imp 11895 89
+ 11884 127
= 112 11897
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
imp 11896 11902
imp 11903 89
* 3480 112
s 11905
= 2921 11906
imp 11907 89
all 11908
imp 11909 89
* 1 11906
+ 11911 289
= 127 11912
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
imp 11910 11917
imp 11918 89
= 7 11906
imp 11920 89
all 11921
imp 11922 89
+ 11911 5
= 127 11924
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
imp 11923 11929
imp 11930 89
imp 11931 2591
imp 11919 11932
* 3533 127
s 11934
= 169 11935
imp 11936 89
all 11937
imp 11938 89
* 1 11935
+ 11940 17
= 289 11941
imp 11942 89
all 11943
imp 11944 89
imp 11945 89
imp 11939 11946
imp 11947 89
= 7 11935
imp 11949 89
all 11950
imp 11951 89
+ 11940 5
= 289 11953
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
imp 11952 11958
imp 11959 89
imp 11960 104
imp 11948 11961
all 11962
imp 4506 104
imp 4494 11964
all 11965
all 11966
= 397 347
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
imp 345 11972
imp 11973 89
= 397 359
imp 11975 89
all 11976
imp 11977 89
imp 11978 89
imp 358 11979
imp 11980 89
imp 11981 104
imp 11974 11982
all 11983
all 11984
all 11985
spec 372 17 1222
spec 11986 5 11987
spec 11967 287 11988
spec 11963 112 11989
spec 11933 2292 11990
mp 11904 11991 1222
= 2921 290
imp 11993 89
all 11994
imp 11995 89
= 4975 392
imp 11997 89
all 11998
imp 11999 89
* 392 112
s 12001
= 7 12002
imp 12003 89
all 12004
imp 12005 89
* 1 12002
+ 12007 5
= 127 12008
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
imp 12006 12013
imp 12014 89
= 400 11906
imp 12016 89
all 12017
imp 12018 89
+ 11911 398
= 127 12020
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
imp 12019 12025
imp 12026 89
imp 12015 12027
imp 12000 12028
imp 2210 11799
all 12030
spec 12031 127 1222
spec 12029 1 12032
spec 92 287 1222
mp 11996 12033 12034
mp 11707 12035 1222
mp 11892 11992 12036
mp 11687 11877 12037
intro 12038
mp 11690 11724 12039
intro 12040
mp 11723 1222 12041
intro 12042
gen 12043
mp 11709 11716 12044
intro 12045
dne 12046
intro 12047
mp 437 1222 1222
intro 12049
intro 12050
mp 439 1222 12051
intro 12052
dne 12053
mp 437 12048 12054
intro 12055
mp 420 1222 1222
intro 12057
intro 12058
mp 439 1222 12059
intro 12060
dne 12061
mp 420 12056 12062
intro 12063
mp 440 1222 1222
intro 12065
intro 12066
mp 442 1222 12067
intro 12068
dne 12069
mp 440 12064 12070
intro 12071
mp 442 1222 4396
intro 12073
dne 12074
mp 390 12072 12075
intro 12076
mp 443 12077 1222
mp 11693 1222 12078
intro 12079
gen 12080
mp 445 1222 12081
intro 12082
dne 12083
mp 11686 1222 12084
intro 12085
gen 12086
mp 448 1222 12087
intro 12088
dne 12089
intro 12090
gen 12091
gen 12092
gen 12093
mp 512 11685 12094
intro 12095
+ 768 5
= 12097 289
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
imp 358 12102
imp 12103 89
+ 768 17
= 12105 289
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
imp 345 12110
imp 12111 89
+ 6080 112
= 12113 391
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
imp 5904 12118
imp 12119 89
= 7 5254
imp 12121 89
all 12122
imp 12123 89
+ 6080 5
= 12125 391
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
imp 12124 12130
imp 12131 89
imp 12132 2094
imp 12120 12133
+ 6092 17
= 12135 397
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
imp 5289 12140
imp 12141 89
= 7 5285
imp 12143 89
all 12144
imp 12145 89
+ 6092 5
= 12147 397
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
imp 12146 12152
imp 12153 89
imp 12154 104
imp 12142 12155
all 12156
= 314 454
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
imp 313 12162
imp 12163 89
= 239 454
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
imp 237 12169
imp 12170 89
imp 12171 104
imp 12164 12172
all 12173
all 12174
spec 333 127 1222
spec 12175 252 12176
spec 12157 5 12177
spec 12134 1 12178
+ 5259 5
= 391 12180
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
imp 12124 12185
imp 12186 89
imp 12187 12132
+ 6114 5
= 12189 397
imp 12190 89
all 12191
imp 12192 89
imp 12193 89
imp 815 12194
imp 12195 89
imp 824 12196
all 12197
= 454 268
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
imp 257 12203
imp 12204 89
= 259 454
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
imp 257 12210
imp 12211 89
imp 12205 12212
all 12213
all 12214
spec 338 127 1222
spec 12215 112 12216
spec 12198 17 12217
spec 12188 5 12218
mp 354 12219 1222
mp 12112 12179 12220
spec 12188 1 12218
mp 366 12222 1222
mp 12104 12221 12223
intro 12224
intro 12225
gen 12226
gen 12227
gen 12228
gen 12229
gen 12230
mp 373 12096 12231
intro 12232
mp 257 1222 1222
intro 12234
intro 12235
mp 274 1222 12236
intro 12237
dne 12238
mp 257 1222 12239
spec 12107 1 1222
+ 5923 17
= 12242 1
= 12242 42
= 768 346
spec 66 253 1222
spec 12245 1 12246
refl 259
law 12248
subst 12244 258 267 12247 12249
subst 12243 268 127 5843 12250
mp 260 12241 12251
intro 12252
mp 12109 1222 12253
intro 12254
gen 12255
mp 271 5834 12256
intro 12257
dne 12258
mp 263 12240 12259
intro 12260
intro 12261
gen 12262
gen 12263
gen 12264
gen 12265
mp 339 12233 12266
intro 12267
imp 300 89
all 12269
+ 295 17
= 296 12271
= 2367 1617
= 127 112
imp 12273 12274
= 6676 13
= 289 5
imp 12276 12277
all 12278
spec 46 112 1222
spec 12279 17 12280
spec 12275 295 12281
+ 9680 127
= 12283 1
= 391 1
+ 9223 112
+ 9680 112
= 12286 12287
imp 636 2094
imp 121 12289
spec 214 5 1222
spec 12290 1 12291
= 421 290
imp 12293 89
all 12294
imp 12295 89
= 288 392
imp 12297 89
all 12298
imp 12299 89
+ 474 112
= 12301 391
+ 9223 127
= 12303 391
imp 12304 204
imp 12302 12305
imp 12300 12306
= 2921 2206
imp 12308 89
all 12309
imp 12310 89
+ 1270 127
= 12312 397
* 392 1
+ 12314 289
= 12315 397
imp 12316 204
imp 12313 12317
imp 12311 12318
all 12319
= 4975 3469
imp 12321 89
all 12322
imp 12323 89
+ 4976 289
= 12325 454
* 2206 1
+ 12327 17
= 12328 454
imp 12329 204
imp 12326 12330
imp 12324 12331
all 12332
all 12333
= 288 3549
imp 12335 89
all 12336
imp 12337 89
+ 11321 112
= 12339 943
* 3469 1
+ 12341 17
= 12342 943
imp 12343 204
imp 12340 12344
imp 12338 12345
all 12346
all 12347
all 12348
= 296 1250
= 299 1250
imp 12351 204
imp 12350 12352
imp 294 12353
all 12354
all 12355
all 12356
all 12357
spec 308 289 1222
spec 12358 127 12359
spec 12349 17 12360
spec 12334 112 12361
spec 12320 1 12362
spec 12307 5 12363
mp 12296 12364 1222
mp 300 12365 1222
mp 297 12366 1222
mp 108 12292 12367
= 2921 392
imp 12369 89
all 12370
imp 12371 89
= 12283 391
= 12286 391
imp 12374 636
imp 12373 12375
imp 12372 12376
= 4975 2206
imp 12378 89
all 12379
imp 12380 89
+ 1270 289
= 12382 397
+ 12314 127
= 12384 397
imp 12385 204
imp 12383 12386
imp 12381 12387
all 12388
= 4143 3469
imp 12390 89
all 12391
imp 12392 89
+ 4976 391
= 12394 454
imp 12395 12330
imp 12393 12396
all 12397
all 12398
spec 12349 112 12360
spec 12399 17 12400
spec 12389 5 12401
spec 12377 1 12402
mp 294 12403 1222
mp 297 12404 1222
mp 300 12405 1222
mp 204 12368 12406
subst 2867 5 1 12407 2869
subst 2917 1 5 12408 2196
refl 12271
law 12410
subst 12288 5 1 12409 12411
= 1 12301
refl 299
law 12414
subst 12413 299 289 1222 12415
subst 12285 299 12271 12412 12416
subst 12284 289 12271 12417 1222
mp 12272 12282 12418
mp 11395 1222 12419
intro 12420
gen 12421
mp 12270 1222 12422
intro 12423
dne 12424
mp 37 1222 12425
intro 12426
gen 12427
mp 317 1222 12428
intro 12429
dne 12430
intro 12431
mp 325 1222 1222
intro 12433
intro 12434
mp 327 1222 12435
intro 12436
dne 12437
mp 325 12432 12438
intro 12439
mp 237 1222 1222
intro 12441
intro 12442
mp 327 1222 12443
intro 12444
dne 12445
mp 237 12440 12446
intro 12447
mp 328 12448 1222
intro 12449
mp 318 1222 1222
intro 12451
intro 12452
mp 320 1222 12453
intro 12454
dne 12455
mp 318 12450 12456
intro 12457
mp 313 1222 1222
intro 12459
intro 12460
mp 320 1222 12461
intro 12462
dne 12463
mp 313 12458 12464
intro 12465
mp 321 12466 1222
intro 12467
intro 12468
gen 12469
gen 12470
gen 12471
gen 12472
mp 334 12268 12473
intro 12474
s 12283
+ 12476 1
= 12477 12283
imp 12478 89
all 12479
imp 12480 89
spec 181 296 1222
+ 12301 1
= 12483 12283
imp 12484 89
all 12485
imp 12486 89
= 12477 12301
imp 12488 89
all 12489
imp 12490 89
+ 12001 289
s 12492
+ 12493 1
* 392 17
+ 12495 127
= 12494 12496
imp 12497 89
all 12498
imp 12499 89
+ 12496 1
= 12501 5
imp 12502 89
all 12503
imp 12504 89
= 12494 5
imp 12506 89
all 12507
imp 12508 89
imp 12505 12509
imp 12500 12510
* 2206 127
+ 12512 391
s 12513
+ 12514 1
= 12515 17
imp 12516 89
all 12517
imp 12518 89
= 12515 5
imp 12520 89
all 12521
imp 12522 89
imp 108 12523
imp 12519 12524
all 12525
s 296
spec 125 12527 1222
spec 12526 299 12528
spec 12511 296 12529
+ 9680 290
+ 12531 1
= 12532 12301
imp 12533 89
all 12534
imp 12535 89
= 12477 12531
imp 12537 89
all 12538
imp 12539 89
+ 12001 392
= 12494 12541
imp 12542 89
all 12543
imp 12544 89
+ 12541 1
= 12546 5
imp 12547 89
all 12548
imp 12549 89
imp 12550 12509
imp 12545 12551
+ 295 287
spec 12526 12553 12528
spec 12552 299 12554
+ 9680 287
+ 12556 1
= 12557 12531
imp 12558 89
all 12559
imp 12560 89
= 12477 12556
imp 12562 89
all 12563
imp 12564 89
+ 12001 290
= 12494 12566
imp 12567 89
all 12568
imp 12569 89
+ 12566 1
= 12571 5
imp 12572 89
all 12573
imp 12574 89
imp 12575 12509
imp 12570 12576
+ 295 233
spec 12526 12578 12528
spec 12577 12553 12579
= 12527 12578
= 12476 1
imp 12582 12509
spec 110 12527 1222
spec 12583 12578 12584
= 1 12556
addS 295 112
law 12587
refl 12578
law 12589
subst 12586 12578 12527 12588 12590
mp 12581 12585 12591
mp 12565 12580 12592
+ 9680 1
= 12594 9680
imp 12595 89
all 12596
imp 12597 89
+ 12001 1
= 12599 12001
imp 12600 89
all 12601
imp 12602 89
= 2921 5
imp 12604 89
all 12605
imp 12606 89
+ 12001 5
= 12571 12608
imp 12609 89
all 12610
imp 12611 89
imp 12607 12612
imp 12603 12613
+ 12512 1
= 12615 12512
imp 12616 89
all 12617
imp 12618 89
+ 12512 17
+ 12620 1
+ 12512 5
= 12621 12622
imp 12623 89
all 12624
imp 12625 89
imp 108 12626
imp 12619 12627
all 12628
+ 4257 1
= 12630 112
imp 12631 89
all 12632
imp 12633 89
+ 4257 17
+ 12635 1
= 12636 135
imp 12637 89
all 12638
imp 12639 89
imp 108 12640
imp 12634 12641
all 12642
all 12643
spec 144 295 1222
spec 12644 295 12645
spec 12629 233 12646
spec 12614 287 12647
spec 92 295 1222
mp 12598 12648 12649
mp 294 12650 1222
mp 12561 12593 12651
mp 12540 12555 12652
+ 474 1
= 12654 12301
imp 12655 89
all 12656
imp 12657 89
= 12532 474
imp 12659 89
all 12660
imp 12661 89
= 12546 12495
imp 12663 89
all 12664
imp 12665 89
+ 12495 1
= 12667 5
imp 12668 89
all 12669
imp 12670 89
imp 12671 12550
imp 12666 12672
+ 12512 2206
+ 12674 1
= 12675 17
imp 12676 89
all 12677
imp 12678 89
= 12675 5
imp 12680 89
all 12681
imp 12682 89
imp 108 12683
imp 12679 12684
all 12685
spec 125 12553 1222
spec 12686 298 12687
spec 12673 299 12688
* 290 168
+ 12690 1
= 12691 474
imp 12692 89
all 12693
imp 12694 89
= 12532 12690
imp 12696 89
all 12697
imp 12698 89
* 392 233
= 12546 12700
imp 12701 89
all 12702
imp 12703 89
+ 12700 1
= 12705 5
imp 12706 89
all 12707
imp 12708 89
imp 12709 12550
imp 12704 12710
* 287 6
spec 12686 12712 12687
spec 12711 298 12713
= 12553 12712
= 12531 1
imp 12716 12550
spec 110 12553 1222
spec 12717 12712 12718
= 1 12690
mulS 287 5
law 12721
refl 12712
law 12723
subst 12720 12712 12553 12722 12724
mp 12715 12719 12725
mp 12699 12714 12726
= 12705 1270
imp 12728 89
all 12729
imp 12730 89
imp 1932 12731
imp 12000 12732
= 4143 2206
imp 12734 89
all 12735
imp 12736 89
* 2206 17
+ 12738 1
= 12739 4976
imp 12740 89
all 12741
imp 12742 89
imp 108 12743
imp 12737 12744
all 12745
= 4156 112
imp 12747 89
all 12748
imp 12749 89
* 3469 17
+ 12751 1
= 12752 148
imp 12753 89
all 12754
imp 12755 89
imp 108 12756
imp 12750 12757
all 12758
all 12759
spec 157 287 1222
spec 12760 287 12761
spec 12746 6 12762
spec 12733 1 12763
mp 11996 12764 12034
mp 186 12765 1222
mp 12695 12727 12766
mp 12662 12689 12767
= 299 299
spec 12656 17 1222
mp 12769 12770 12415
intro 12771
mp 12658 12768 12772
mp 12536 12653 12773
mp 12491 12530 12774
= 299 296
= 12301 1
imp 12777 12505
spec 110 299 1222
spec 12778 296 12779
= 1 12283
refl 296
law 12782
subst 12781 296 289 1222 12783
subst 12777 289 296 12784 1222
mp 12776 12780 12785
mp 12487 12775 12786
mp 12481 12482 12787
intro 12788
imp 204 89
spec 221 1 1222
spec 220 5 12791
mp 12790 12792 1222
mp 186 12789 12793
intro 12794
dne 12795
intro 12796
intro 12797
intro 12798
gen 12799
gen 12800
gen 12801
gen 12802
gen 12803
gen 12804
mp 309 12475 12805
intro 12806
imp 266 89
all 12808
= 12097 17
imp 12810 89
all 12811
imp 12812 89
imp 12813 89
imp 358 12814
imp 12815 89
imp 12816 89
all 12817
imp 12818 89
* 193 5
spec 250 12820 1222
spec 12819 17 12821
imp 366 89
all 12823
imp 12824 89
spec 12823 1 1222
imp 12104 366
* 694 1
+ 12828 5
= 12829 391
imp 12830 89
all 12831
imp 12832 89
imp 12833 89
imp 3511 12834
imp 12835 89
imp 12836 3520
all 12837
= 259 397
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
imp 257 12843
imp 12844 89
= 397 268
imp 12846 89
all 12847
imp 12848 89
imp 12849 89
imp 257 12850
imp 12851 89
imp 12845 12852
all 12853
all 12854
spec 279 112 1222
spec 12855 17 12856
spec 12838 5 12857
spec 12827 1 12858
mp 266 12859 1222
mp 275 12826 12860
intro 12861
mp 12825 1222 12862
intro 12863
gen 12864
mp 12809 12822 12865
intro 12866
dne 12867
gen 12868
gen 12869
gen 12870
mp 286 12807 12871
intro 12872
mp 265 1222 12236
intro 12874
dne 12875
mp 257 1222 12876
mp 263 1222 1222
intro 12878
intro 12879
mp 265 1222 12880
intro 12881
dne 12882
spec 349 1 1222
= 289 1
= 1 12242
subst 12886 259 127 1222 12249
subst 12885 259 268 12250 12887
mp 269 12884 12888
intro 12889
mp 351 1222 12890
intro 12891
gen 12892
mp 262 12883 12893
intro 12894
dne 12895
mp 272 12877 12896
intro 12897
intro 12898
gen 12899
gen 12900
gen 12901
gen 12902
mp 280 12873 12903
intro 12904
= 239 168
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
imp 237 12910
imp 12911 89
imp 12912 89
all 12913
imp 12914 89
imp 249 12915
all 12916
= 7 168
imp 12918 89
all 12919
imp 12920 89
+ 9812 5
= 12922 0
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
imp 12921 12927
imp 12928 89
imp 12929 89
all 12930
imp 12931 89
ind 249
+ 58 0
= 12934 0
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
imp 231 12939
imp 12940 89
spec 12930 0 1222
* 193 0
+ 12943 0
= 12944 0
spec 12936 0 1222
* 6 0
+ 12947 0
= 12948 1
mul0 193
law 12950
add0 12943
law 12952
subst 12949 12943 0 12951 12953
mp 12945 12946 12954
intro 12955
mp 12938 10644 12956
intro 12957
mp 12941 12942 12958
intro 12959
mp 12932 12933 12960
+ 298 5
= 12962 233
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
imp 8133 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
mp 243 1222 1222
intro 12973
intro 12974
mp 245 1222 12975
intro 12976
dne 12977
+ 9223 5
= 12979 287
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
imp 8219 12984
imp 12985 89
imp 12986 89
all 12987
imp 12988 89
= 6 233
imp 12990 89
= 3782 287
imp 12992 89
all 12993
imp 12994 89
+ 298 168
= 12996 233
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
imp 12995 13001
imp 13002 89
spec 12987 6 1222
imp 3144 89
imp 13005 1521
imp 1932 13006
spec 210 6 1222
spec 13007 233 13008
mp 5181 13009 1222
mp 12991 13010 1222
mp 12995 1222 13011
+ 238 6
= 13013 168
spec 12998 1 1222
+ 295 168
= 13016 1
s 239
s 12271
= 13019 193
refl 13018
law 13021
subst 13020 239 17 1222 13022
addS 238 5
law 13024
subst 13017 13018 168 13023 13025
mp 13014 13015 13026
intro 13027
mp 13000 13012 13028
intro 13029
mp 13003 13004 13030
intro 13031
mp 12989 1222 13032
intro 13033
+ 298 0
= 13035 233
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
imp 6029 13040
imp 13041 89
spec 12987 0 1222
spec 231 112 1222
mp 6029 1222 13044
* 233 193
+ 13046 0
= 13047 168
spec 13037 193 1222
+ 12712 0
= 13050 1
+ 238 233
= 12553 1
+ 64 1
+ 64 168
= 13054 13055
= 1 287
subst 10722 6 233 1222 10953
refl 233
law 13059
subst 13057 233 6 13058 13060
+ 58 6
refl 13062
law 13063
subst 13056 6 233 13061 13064
subst 13053 13013 168 13026 13065
mulS 233 1
law 13067
add0 13046
law 13069
subst 13051 13046 13052 13068 13070
subst 13051 13052 168 13066 13071
mp 13048 13049 13072
intro 13073
mp 13039 13045 13074
intro 13075
mp 13042 13043 13076
intro 13077
mp 12989 1222 13078
intro 13079
mp 12991 13034 13080
intro 13081
dne 13082
mp 12989 1222 13083
intro 13084
gen 13085
mp 242 12978 13086
intro 13087
dne 13088
intro 13089
mp 245 1222 12443
intro 13091
dne 13092
mp 237 13090 13093
mp 12972 1222 13094
intro 13095
gen 13096
mp 248 1222 13097
intro 13098
dne 13099
intro 13100
gen 13101
mp 12917 12961 13102
gen 13103
mp 251 12905 13104
intro 13105
imp 97 231
spec 175 0 1222
spec 13107 1 13108
mp 97 13109 2077
gen 13110
mp 232 13106 13111
intro 13112
mp 186 1222 12793
intro 13114
dne 13115
intro 13116
gen 13117
gen 13118
mp 226 13113 13119
intro 13120
imp 2917 89
spec 209 5 8341
imp 644 636
spec 206 5 1222
spec 13124 1 13125
mp 200 13126 1222
mp 204 13123 13127
spec 10852 1 10853
subst 2917 1 5 1222 2196
mp 104 13129 13130
mp 108 1222 13131
intro 13132
mp 13122 13128 13133
intro 13134
gen 13135
gen 13136
mp 222 13121 13137
intro 13138
spec 3416 1 3417
spec 8110 5 13140
spec 4076 1 4077
mp 108 13142 1222
mp 187 13143 1222
mp 186 13141 13144
mp 204 13145 1222
mp 3398 3399 13146
intro 13147
dne 13148
intro 13149
intro 13150
gen 13151
gen 13152
mp 215 13139 13153
intro 13154
mp 192 10590 1222
= 288 112
imp 13157 89
all 13158
imp 13159 89
spec 13158 1 1222
+ 287 5
= 13162 1
= 1 133
refl 135
law 13165
subst 13164 135 17 1222 13166
subst 1209 17 135 13167 3099
= 13162 128
+ 51 1617
+ 112 193
+ 127 6
= 1 13172
= 13172 1
+ 127 1663
= 13175 1
+ 51 1770
= 13177 227
spec 2380 1 2381
refl 1625
law 13180
subst 13178 113 1617 13179 13181
+ 127 227
+ 51 128
= 13183 13184
spec 6911 51 6912
spec 13185 1 13186
subst 13176 1625 13170 13182 13187
= 13172 128
refl 13171
law 13190
subst 13189 193 227 9095 13191
subst 13174 1624 13170 13188 13192
subst 13173 13171 13170 13193 13191
+ 6650 5
= 13195 1
+ 6650 1
= 13197 13184
spec 1667 112 1668
spec 13198 1 13199
subst 13196 1625 13170 13182 13200
= 13162 13
refl 421
law 13203
subst 13202 233 1658 7507 13204
subst 13163 1661 13170 13201 13205
subst 13163 13170 13171 13194 13206
subst 13169 193 5 9829 13207
subst 13163 135 17 13168 13208
mp 8105 13161 13209
intro 13210
mp 13160 1222 13211
intro 13212
gen 13213
mp 196 13156 13214
intro 13215
dne 13216
mp 8108 1222 13217
intro 13218
= 112 113
= 1 1696
refl 1694
law 13222
subst 13221 1694 17 1700 13223
subst 13220 0 1 10593 13224
subst 11582 25 5 1222 13225
mp 37 1222 13226
intro 13227
dne 13228
mp 8108 1222 13229
intro 13230
mp 192 13219 13231
intro 13232
dne 13233
mp 8108 1222 13234
intro 13235
gen 13236
mp 107 1222 13237
intro 13238
dne 13239
intro 13240
intro 13241
gen 13242
gen 13243
mp 211 13155 13244
intro 13245
= 8 168
imp 13247 89
all 13248
imp 13249 89
imp 223 13250
all 13251
imp 206 13252
all 13253
imp 97 89
imp 13255 10617
all 13256
ind 206
mp 97 1222 2077
intro 13259
dne 13260
intro 13261
gen 13262
mp 13257 13258 13263
= 25 233
imp 13265 89
all 13266
imp 13267 89
spec 175 1 1222
spec 174 17 13269
imp 10679 681
spec 13271 1 1222
= 288 6
imp 13273 89
all 13274
imp 13275 89
imp 857 13276
spec 175 17 1222
spec 13277 1 13278
mp 121 13279 1222
subst 3413 193 5 9829 13280
mp 8108 1222 13281
intro 13282
mp 644 13272 13283
mp 636 13270 13284
subst 10675 193 5 9829 13285
mp 13268 1222 13286
intro 13287
gen 13288
mp 196 13156 13289
intro 13290
dne 13291
mp 13250 1222 13292
intro 13293
spec 97 6 1222
subst 1517 0 1 10593 13295
mp 13250 1222 13296
intro 13297
mp 192 13294 13298
intro 13299
dne 13300
intro 13301
gen 13302
intro 13303
gen 13304
mp 13254 13264 13305
mp 207 13246 13306
intro 13307
= 193 0
imp 13309 89
= 6 193
imp 13311 89
all 13312
imp 13313 89
imp 13310 13314
imp 198 13315
all 13316
= 0 0
imp 13318 89
= 0 193
imp 13320 89
all 13321
imp 13322 89
imp 13319 13323
ind 198
mp 13318 1222 2080
intro 13326
dne 13327
intro 13328
mp 13324 13325 13329
= 193 193
spec 13312 1 1222
refl 193
law 13333
mp 13331 13332 13334
intro 13335
intro 13336
intro 13337
gen 13338
mp 13317 13330 13339
mp 199 13308 13340
intro 13341
mp 186 13141 1222
spec 109 5 2193
subst 2867 5 1 1222 2869
mp 2917 13344 13345
mp 204 13343 13346
mp 3398 3399 13347
intro 13348
intro 13349
gen 13350
gen 13351
mp 190 13342 13352
intro 13353
nz 1
law 13355
+ 5 193
= 13357 3151
+ 1 6
= 13359 3357
= 6 0
imp 13360 13361
+ 1 168
= 13363 13
= 168 5
imp 13364 13365
all 13366
spec 46 193 1222
spec 13367 0 13368
spec 13362 5 13369
+ 17 6
= 13371 1
= 1 1694
refl 3151
law 13374
subst 13373 3151 5 3155 13375
subst 9053 5 3151 13376 1222
+ 17 1663
= 13378 1
+ 17 227
= 13380 9062
spec 6754 51 6755
spec 13381 1 13382
subst 13379 1665 9050 9060 13383
= 13371 25
refl 13357
law 13386
subst 13385 193 227 9095 13387
subst 13372 7966 9050 13384 13388
subst 13372 9050 7 9072 13389
subst 13372 7 3151 13377 13390
mp 13358 13370 13391
mp 13309 13356 13392
mp 89 1222 13393
intro 13394
gen 13395
mp 179 1222 13396
intro 13397
dne 13398
intro 13399
gen 13400
mp 182 13354 13401
intro 13402
spec 10963 1 1222
+ 233 5
= 13405 193
= 1 135
refl 25
law 13408
subst 13407 25 5 1222 13409
subst 2867 5 25 13410 2869
= 13405 1
+ 51 42
s 25
s 135
= 1 13415
= 13415 1
+ 42 51
+ 5 112
+ 13419 51
= 13420 1
+ 1 1604
spec 7967 17 7969
+ 1 1612
+ 5 1614
= 13425 8
refl 13424
law 13427
subst 13426 1612 1604 1620 13428
+ 13419 1
= 13430 6752
spec 22 17 6458
spec 13431 51 13432
subst 13421 13424 13422 13429 13433
subst 13421 13422 13413 13423 13434
s 42
= 1 13420
+ 42 0
s 13438
+ 13419 0
s 13440
= 13441 193
add0 42
law 13443
refl 13439
law 13445
subst 13442 13438 42 13444 13446
addS 42 0
law 13448
subst 13421 13439 13436 13447 13449
refl 13418
law 13451
subst 13437 13418 13436 13450 13452
= 13415 193
spec 1618 1 1619
refl 13414
law 13456
subst 13454 25 42 13455 13457
subst 13417 13436 13418 13453 13458
subst 13417 13418 13413 13435 13459
subst 13416 13414 13413 13460 13457
+ 1658 5
= 13462 1
+ 51 135
= 13464 227
refl 9062
law 13466
subst 13465 25 42 13455 13467
spec 1662 1 1669
subst 13463 9062 13413 13468 13469
= 13405 13
refl 169
law 13472
subst 13471 168 1604 1710 13473
subst 13412 9061 13413 13470 13474
subst 13412 13413 13414 13461 13475
subst 13406 25 5 13411 13476
mp 170 13404 13477
intro 13478
mp 10965 1222 13479
intro 13480
gen 13481
mp 107 1222 13482
intro 13483
dne 13484
intro 13485
gen 13486
gen 13487
mp 176 13403 13488
intro 13489
spec 130 1 1222
+ 113 5
= 13492 18
= 7212 113
= 1770 112
imp 13494 13495
= 1783 8
= 1782 5
imp 13497 13498
all 13499
spec 40 113 1222
spec 13500 17 13501
spec 13496 5 13502
+ 1770 17
= 13504 1
+ 1 13419
+ 133 5
= 1 13507
= 13507 1
+ 17 127
+ 13510 5
= 13511 1
+ 5 1617
spec 32 112 6770
+ 17 1770
= 13515 25
refl 6752
law 13517
subst 13516 113 1617 13179 13518
+ 13510 1
+ 17 128
= 13520 13521
spec 6415 112 6416
spec 13522 1 13523
subst 13512 6752 13513 13519 13524
subst 13512 13513 13506 13514 13525
= 13507 13
spec 2380 5 2381
refl 159
law 13529
subst 13527 135 13419 13528 13530
subst 13509 13430 13506 13526 13531
subst 13508 159 13506 13532 13530
+ 1617 5
+ 5 127
+ 13535 17
= 13536 1
+ 1 135
+ 5 133
= 13539 8
refl 13538
law 13541
subst 13540 135 13419 13528 13542
+ 13535 1
= 13544 1628
spec 22 112 6458
spec 13545 5 13546
subst 13537 13538 13506 13543 13547
= 13504 42
refl 13492
law 13550
subst 13549 113 1617 13179 13551
subst 13505 13534 13506 13548 13552
subst 13505 13506 159 13533 13553
subst 13505 159 18 1222 13554
mp 13493 13503 13555
mp 114 13491 13556
intro 13557
mp 132 1222 13558
intro 13559
gen 13560
mp 162 1222 13561
intro 13562
dne 13563
intro 13564
gen 13565
gen 13566
gen 13567
mp 167 13490 13568
intro 13569
= 1876 146
imp 13571 89
all 13572
imp 13573 89
* 391 127
+ 13575 1
= 13576 1871
imp 13577 89
all 13578
imp 13579 89
+ 3312 1190
+ 1871 13581
= 13582 146
spec 13578 13581 1222
+ 3567 64
+ 13575 13585
= 13586 501
= 1 1796
refl 773
law 13589
subst 13588 773 127 1222 13590
subst 1401 127 773 13591 5842
* 1796 5
+ 3567 13593
+ 13575 13594
* 1796 1
= 13595 13596
= 1 1770
refl 113
law 13599
subst 13598 113 17 1222 13600
subst 1209 17 113 13601 3099
= 13595 1
+ 3312 993
+ 2292 13604
+ 64 13605
* 773 113
* 1796 1770
= 1 13608
= 13608 1
+ 5 289
* 13611 1617
+ 17 391
* 13613 13535
= 13614 1
+ 64 3312
+ 2292 993
+ 13616 13617
+ 7148 3567
+ 517 3442
+ 13619 13620
= 13621 1
+ 3312 13617
+ 64 13623
+ 3567 13620
+ 7148 13625
= 13626 7165
+ 3567 6385
+ 517 8496
= 13628 13629
spec 9499 2292 9500
spec 13630 993 13631
refl 13624
law 13633
subst 13627 13623 13605 13632 13634
+ 13619 1
+ 7148 8496
= 13636 13637
spec 7279 3312 7280
spec 13638 13617 13639
subst 13622 13624 13606 13635 13640
* 5 1617
* 289 1617
+ 13642 13643
* 17 13535
* 391 13535
+ 13645 13646
= 13647 1
+ 13616 13643
+ 13619 13646
= 13650 13636
= 13646 1
+ 2405 1871
+ 1907 13575
= 13654 1
+ 2292 1871
+ 517 13575
= 13657 6385
spec 6982 112 6983
refl 13656
law 13660
subst 13658 1871 993 13659 13661
+ 1 13575
= 13654 13663
refl 13653
law 13665
subst 13664 2405 2292 6984 13666
subst 13655 13656 13617 13662 13667
* 391 8
+ 1907 6981
= 13669 13670
* 397 8
* 397 5
+ 13673 9643
= 13672 13674
all 13675
spec 74 289 1222
spec 13676 1 13677
spec 13671 112 13678
subst 13652 13653 13617 13668 13679
refl 13649
law 13681
subst 13651 13643 13617 13680 13682
+ 1 13646
= 13647 13684
= 13645 1
+ 59 3312
+ 69 3567
= 13688 9341
refl 13687
law 13690
subst 13689 59 64 8552 13691
spec 6524 1 6525
spec 72 112 13693
subst 13686 13687 13616 13692 13694
refl 13644
law 13696
subst 13685 13642 13616 13695 13697
subst 13648 13649 13618 13683 13698
* 13613 1
+ 70 6981
= 13700 13701
* 135 1
+ 610 59
= 13703 13704
all 13705
spec 80 5 1222
spec 13706 289 13707
spec 13702 1617 13708
subst 13615 13644 13618 13699 13709
subst 13615 13618 13606 13641 13710
* 13611 113
* 13613 1770
= 13713 13700
refl 13712
law 13715
subst 13714 113 1617 13179 13716
* 1 1770
= 13608 13718
spec 6612 5 6613
refl 13607
law 13721
subst 13719 773 13611 13720 13722
subst 13610 13712 13612 13717 13723
subst 13610 13612 13606 13711 13724
subst 13609 13607 13606 13725 13722
+ 2292 3312
+ 64 13727
+ 993 13728
+ 517 3567
+ 7148 13730
+ 3442 13731
= 13732 1
+ 993 13727
+ 64 13734
+ 3442 13730
+ 7148 13736
= 13737 7165
= 13736 1
+ 993 3312
+ 2292 13740
+ 3442 3567
+ 517 13742
= 13743 6385
+ 3442 1
+ 1 3442
= 13745 13746
spec 15 993 1222
spec 13747 3312 13748
refl 13741
law 13750
subst 13744 13740 13604 13749 13751
+ 3442 6385
+ 517 13745
= 13753 13754
+ 3477 8
+ 3477 1
+ 5 13757
= 13756 13758
all 13759
spec 34 993 1222
spec 13760 2292 13761
spec 13755 3312 13762
subst 13739 13741 13605 13752 13763
refl 13735
law 13765
subst 13738 13734 13605 13764 13766
+ 3442 7165
+ 7148 13745
= 13768 13769
spec 13760 64 13761
spec 13770 13727 13771
subst 13733 13735 13606 13767 13772
* 773 1
+ 3312 13774
+ 993 13775
+ 3442 13594
= 13777 13745
= 13594 1
+ 64 2292
+ 3312 13780
+ 7148 517
+ 3567 13782
= 13783 1
+ 3312 2292
+ 64 13785
+ 3567 517
+ 7148 13787
= 13788 7165
spec 9342 2292 9343
refl 13786
law 13791
subst 13789 13785 13727 13790 13792
+ 3567 7165
= 13794 13637
spec 9499 64 9500
spec 13795 2292 13796
subst 13784 13786 13728 13793 13797
= 13594 8496
= 13593 1
* 13611 1
* 13613 5
= 13802 1
+ 59 2405
+ 69 1907
= 13805 1
+ 64 2405
+ 7148 1907
= 13808 7165
refl 13807
law 13810
subst 13809 2405 2292 6984 13811
= 13805 6988
refl 13804
law 13814
subst 13813 59 64 8552 13815
subst 13806 13807 13780 13812 13816
spec 13702 1 13708
subst 13803 13804 13780 13817 13818
= 13593 64
refl 13774
law 13821
subst 13820 773 13611 13720 13822
subst 13800 13801 13780 13819 13823
refl 13775
law 13825
subst 13799 13774 13780 13824 13826
subst 13779 13781 13728 13798 13827
refl 13776
law 13829
subst 13778 13775 13728 13828 13830
+ 1 13594
= 13595 13832
+ 1871 13775
refl 13834
law 13835
subst 13833 1871 993 13659 13836
subst 13603 13776 13729 13831 13837
subst 13603 13729 13606 13773 13838
subst 13603 13606 13607 13726 13839
subst 13597 113 17 13602 13840
subst 13587 773 127 13592 13841
mp 13583 13584 13842
intro 13843
mp 13580 1222 13844
intro 13845
gen 13846
mp 116 1222 13847
intro 13848
dne 13849
mp 13574 1222 13850
intro 13851
gen 13852
mp 131 1222 13853
intro 13854
dne 13855
intro 13856
intro 13857
gen 13858
gen 13859
gen 13860
gen 13861
mp 158 13570 13862
intro 13863
+ 289 112
+ 13865 1
= 13866 133
imp 13867 89
all 13868
imp 13869 89
+ 391 127
+ 13871 1
= 13872 13865
imp 13873 89
all 13874
imp 13875 89
+ 13865 8
= 13877 133
spec 13874 8 1222
+ 13871 18
= 13880 1617
= 13880 1797
= 13880 1
+ 112 289
+ 5 13884
+ 1 13885
+ 773 113
+ 1796 1770
= 1 13888
= 13888 1
+ 13611 1617
+ 13613 13535
= 13892 1
+ 1 13884
+ 5 13894
spec 32 13884 6770
+ 289 1617
+ 5 13897
+ 391 13535
+ 17 13899
= 13900 25
= 13899 1
+ 1 13865
+ 5 13871
= 13904 8
spec 6612 112 6613
refl 13903
law 13907
subst 13905 13865 13884 13906 13908
+ 391 8
+ 5 1791
= 13910 13911
+ 397 8
+ 5 2644
= 13913 13914
all 13915
spec 34 289 1222
spec 13916 1 13917
spec 13912 112 13918
subst 13902 13903 13894 13909 13919
refl 13898
law 13921
subst 13901 13897 13894 13920 13922
+ 13613 1
+ 17 1791
= 13924 13925
spec 6415 289 6416
spec 13926 1617 13927
subst 13893 13898 13895 13923 13928
subst 13893 13895 13886 13896 13929
+ 13611 113
+ 13613 1770
= 13932 13924
refl 13931
law 13934
subst 13933 113 1617 13179 13935
+ 1 1770
= 13888 13937
refl 13887
law 13939
subst 13938 773 13611 13720 13940
subst 13890 13931 13891 13936 13941
subst 13890 13891 13886 13930 13942
subst 13889 13887 13886 13943 13940
+ 13884 13
+ 127 391
+ 13946 6467
= 13947 1
+ 1 13611
+ 112 13949
+ 5 13613
+ 127 13951
= 13952 1
+ 112 13611
+ 1 13954
+ 127 13613
+ 5 13956
= 13957 8
+ 127 25
= 13959 13521
spec 6911 5 6912
spec 13960 289 13961
refl 13955
law 13963
subst 13958 13954 13885 13962 13964
spec 1629 13611 6919
subst 13953 13955 13886 13965 13966
+ 289 13
+ 112 13968
+ 391 6467
+ 127 13970
= 13971 128
= 13970 1
+ 1 773
+ 5 1796
= 13975 8
refl 13974
law 13977
subst 13976 773 13611 13720 13978
spec 13912 5 13918
subst 13973 13974 13949 13979 13980
refl 13969
law 13982
subst 13972 13968 13949 13981 13983
+ 13946 1
+ 127 1791
= 13985 13986
+ 773 1
= 13988 6908
all 13989
spec 23 112 1222
spec 13990 289 13991
spec 13987 13 13992
subst 13948 13969 13950 13984 13993
subst 13948 13950 13886 13967 13994
+ 13884 8
+ 13946 18
= 13997 13985
refl 13996
law 13999
subst 13998 8 13 6712 14000
+ 1 18
= 13880 14002
refl 13877
law 14004
subst 14003 13865 13884 13906 14005
subst 13883 13996 13945 14001 14006
subst 13883 13945 13886 13995 14007
subst 13883 13886 13887 13944 14008
subst 13882 113 17 13602 14009
subst 13881 773 127 13592 14010
mp 13878 13879 14011
intro 14012
mp 13876 1222 14013
intro 14014
gen 14015
mp 116 1222 14016
intro 14017
dne 14018
mp 13870 1222 14019
intro 14020
gen 14021
mp 131 1222 14022
intro 14023
dne 14024
intro 14025
intro 14026
gen 14027
gen 14028
gen 14029
gen 14030
mp 145 13864 14031
intro 14032
= 1627 17
spec 10875 8 1222
+ 289 18
= 14036 1
= 14036 13
= 1 1782
subst 14039 1770 112 1222 4786
refl 112
law 14041
subst 8297 112 1770 14040 14042
+ 1 13535
+ 1782 5
= 1 14045
= 14045 1
+ 4966 5
= 14048 1
+ 5 2367
spec 32 127 6770
+ 17 773
= 14052 25
spec 6677 1 6678
refl 1628
law 14055
subst 14053 128 2367 14054 14056
+ 4966 1
+ 17 1777
= 14058 14059
spec 6415 127 6416
spec 14060 1 14061
subst 14049 1628 14050 14057 14062
subst 14049 14050 14044 14051 14063
= 14045 13
spec 6677 5 6678
refl 7212
law 14067
subst 14065 1770 13535 14066 14068
subst 14047 13544 14044 14064 14069
subst 14046 7212 14044 14070 14068
+ 127 13
+ 289 6467
= 14073 1
+ 5 1782
= 14075 8
refl 13937
law 14077
subst 14076 1770 13535 14066 14078
all 13912
spec 34 127 1222
spec 14080 1 14081
spec 6910 5 14082
subst 14074 13937 14044 14079 14083
= 14036 1777
refl 1627
law 14086
subst 14085 8 13 6712 14087
subst 14037 14072 14044 14084 14088
subst 14037 14044 7212 14071 14089
subst 14038 1770 112 14043 14090
subst 14037 113 17 13602 14091
mp 14034 14035 14092
intro 14093
mp 10877 1222 14094
intro 14095
gen 14096
mp 116 1222 14097
intro 14098
dne 14099
mp 5986 1222 14100
intro 14101
gen 14102
mp 116 1222 14103
intro 14104
dne 14105
intro 14106
intro 14107
gen 14108
gen 14109
gen 14110
mp 126 14033 14111
intro 14112
= 3151 1
spec 106 0 1222
= 1694 1
subst 14116 5 1 1222 3155
mp 14114 14115 14117
intro 14118
intro 14119
gen 14120
gen 14121
mp 111 14113 14122
intro 14123
= 3375 193
spec 100 51 1222
= 1 6
subst 14127 193 227 9095 13334
subst 9081 227 193 14128 9079
mp 14125 14126 14129
intro 14130
gen 14131
mp 103 14124 14132
intro 14133
spec 95 1 1222
spec 3 1 1222
mp 3 14135 14136
intro 14137
gen 14138
mp 98 14134 14139
intro 14140
= 3357 1
spec 90 0 1222
mp 14142 14143 9085
intro 14144
gen 14145
mp 93 14141 14146
intro 14147
* 69 193
* 5 193
* 17 14150
= 14149 14151
imp 84 14152
all 14153
* 59 0
* 1 0
* 5 14156
= 14155 14157
ind 84
* 69 0
= 14160 1
= 2095 70
= 1 2168
mul0 1
law 14164
refl 14156
law 14166
subst 14163 14156 0 14165 14167
refl 2168
law 14169
subst 14162 0 14156 14168 14170
= 1 2095
subst 14172 2168 0 2178 14170
subst 2008 2168 14157 14171 14173
mul0 59
law 14175
subst 14161 0 14157 14174 14176
mp 14158 14159 14177
* 666 6
= 14179 1
+ 82 69
* 666 5
+ 14182 666
= 14183 1
+ 83 69
+ 9751 666
= 14186 1
+ 59 5
* 17 14188
+ 69 17
* 112 14190
= 14191 610
* 17 6
= 1 14193
mulS 5 1
law 14195
refl 14150
law 14197
subst 14194 14150 14188 14196 14198
refl 14189
law 14200
subst 14192 14188 14150 14199 14201
= 1 14191
+ 69 1
* 112 14204
+ 9751 610
= 14205 14206
spec 7343 59 7344
spec 14207 5 14208
subst 14203 14189 14185 14209 14201
subst 14187 14189 14151 14202 14210
= 14183 8855
refl 14181
law 14213
subst 14212 82 83 1222 14214
subst 14184 14185 14151 14211 14215
mulS 69 1
law 14217
subst 14180 14181 14151 14216 14218
intro 14219
gen 14220
mp 14154 14178 14221
gen 14222
gen 14223
mp 87 14148 14224
intro 14225
+ 112 17
* 14227 5
= 14228 1
* 1 18
* 5 14227
= 14231 1
+ 8464 64
+ 3312 7148
= 14234 1
+ 70 64
+ 148 7148
= 14237 2036
spec 66 1 1222
spec 65 5 14239
refl 14236
law 14241
subst 14238 64 59 14240 14242
+ 1 7148
= 14234 14244
spec 65 17 14239
refl 14233
law 14247
subst 14245 8464 70 14246 14248
subst 14235 14236 77 14243 14249
* 5 113
+ 3312 59
= 14251 14252
spec 73 17 2761
spec 14253 5 14254
subst 14232 14233 77 14250 14255
* 14227 1
* 1 14227
= 14257 14258
spec 66 18 1222
spec 14259 1 14260
subst 14229 14230 77 14256 14261
gen 14262
gen 14263
gen 14264
mp 81 14226 14265
intro 14266
* 17 13357
* 17 193
+ 69 14269
= 14268 14270
imp 72 14271
all 14272
* 5 3357
+ 59 2168
= 14274 14275
ind 72
* 17 3151
= 14278 1
= 69 1
+ 59 0
+ 69 0
= 14282 14204
refl 14281
law 14284
subst 14283 0 2168 14173 14285
= 1 14282
add0 59
law 14288
subst 14287 14281 59 14289 14285
subst 14280 14281 14275 14286 14290
= 14278 70
refl 14274
law 14293
subst 14292 3357 1 9085 14294
subst 14279 59 14275 14291 14295
mp 14276 14277 14296
* 112 13371
= 14298 1
* 17 9
s 18
* 112 14301
= 14302 1
+ 68 17
* 112 18
+ 14305 112
= 14306 1
+ 71 17
+ 666 148
+ 14309 112
= 14310 1
+ 70 17
+ 69 14312
+ 148 112
+ 666 14314
= 14315 1092
* 112 6
= 1 14317
mulS 17 1
law 14319
refl 14269
law 14321
subst 14318 14269 14312 14320 14322
refl 14313
law 14324
subst 14316 14312 14269 14323 14325
+ 14309 1
+ 666 2036
= 14327 14328
+ 2312 5
+ 14330 1
+ 2312 8
= 14331 14332
all 14333
spec 23 69 1222
spec 14334 70 14335
spec 14329 17 14336
subst 14311 14313 14270 14326 14337
= 14306 1617
refl 14304
law 14340
subst 14339 68 71 1222 14341
subst 14307 14308 14270 14338 14342
mulS 17 8
law 14344
subst 14303 14304 14270 14343 14345
= 14298 610
addS 5 1
law 14348
refl 14268
law 14350
subst 14347 13357 9 14349 14351
subst 14299 14300 14270 14346 14352
intro 14353
gen 14354
mp 14273 14297 14355
gen 14356
gen 14357
mp 75 14267 14358
intro 14359
= 14150 12820
imp 65 14361
all 14362
= 14156 48
ind 65
= 2168 1
* 0 5
= 1 14367
spec 49 1 1222
refl 48
law 14370
subst 14368 48 0 14369 14371
subst 14366 0 48 14372 14165
mp 14364 14365 14373
= 14193 1
= 14190 1
+ 64 5
* 6 17
= 1 14378
spec 62 1 1222
spec 61 5 14380
refl 12820
law 14382
subst 14379 12820 14377 14381 14383
= 14190 42
refl 14188
law 14386
subst 14385 59 64 1222 14387
subst 14376 14377 12820 14384 14388
subst 14375 14188 12820 14389 14196
intro 14390
gen 14391
mp 14363 14374 14392
gen 14393
mp 67 14360 14394
intro 14395
* 6 193
+ 14150 193
= 14397 14398
imp 61 14399
all 14400
+ 14156 0
= 12943 14402
ind 61
= 12947 1
+ 2168 0
= 1 14406
add0 14156
law 14408
refl 14402
law 14410
subst 14407 14402 14156 14409 14411
subst 2008 14156 14402 14412 14168
subst 14405 0 14402 14413 12951
mp 14403 14404 14414
* 168 6
= 14416 1
+ 9306 168
= 14418 1
+ 60 6
+ 69 5
+ 14421 168
= 14422 1
+ 60 5
s 14424
+ 14421 17
s 14426
= 14427 1
+ 14188 1
s 14429
+ 14190 5
s 14431
= 14432 1
+ 14188 193
+ 14190 6
= 14435 13359
refl 14434
law 14437
subst 14436 14188 14150 14199 14438
= 1 14435
addS 14188 1
law 14441
subst 14440 14434 14430 14442 14438
subst 14433 14434 14398 14439 14443
= 14427 193
+ 14421 1
+ 14204 5
= 14446 14447
+ 756 1
+ 1092 5
= 14449 14450
all 14451
spec 29 59 1222
spec 14452 1 14453
spec 14448 5 14454
refl 14425
law 14456
subst 14445 14424 14429 14455 14457
subst 14428 14430 14398 14444 14458
addS 60 5
law 14460
subst 14423 14425 14398 14459 14461
= 14418 13363
subst 14463 58 60 1222 13064
subst 14419 14420 14398 14462 14464
mulS 6 1
law 14466
subst 14417 13062 14398 14465 14467
intro 14468
gen 14469
mp 14401 14415 14470
gen 14471
mp 63 14396 14472
intro 14473
* 51 193
= 14475 193
imp 56 14476
all 14477
* 51 0
= 14479 0
ind 56
mul0 51
law 14482
mp 14480 14481 14483
* 51 6
= 14485 1
+ 55 51
+ 376 51
= 14488 1
+ 55 0
s 14490
+ 376 0
s 14492
= 14493 1
s 55
= 377 193
refl 14495
law 14497
subst 14496 55 1 1222 14498
= 14493 193
add0 55
law 14501
refl 14491
law 14503
subst 14500 14490 55 14502 14504
subst 14494 14495 193 14499 14505
addS 55 0
law 14507
subst 14489 14491 193 14506 14508
mulS 51 1
law 14510
subst 14486 14487 193 14509 14511
intro 14512
gen 14513
mp 14478 14484 14514
mp 57 14474 14515
intro 14516
= 2742 1
+ 14156 1
+ 2168 5
= 14520 1
= 14520 13
refl 14519
law 14523
subst 14522 14156 0 14165 14524
subst 14521 2 1 14136 14525
mulS 1 0
law 14527
subst 14518 14519 1 14526 14528
gen 14529
mp 54 14517 14530
intro 14531
* 0 193
= 14533 0
imp 49 14534
all 14535
* 0 0
= 14537 0
ind 49
mul0 0
law 14540
mp 14538 14539 14541
= 3132 1
+ 48 0
+ 14367 0
= 14545 1
add0 48
law 14547
subst 14546 48 0 1222 14548
mulS 0 1
law 14550
subst 14543 14544 0 14549 14551
intro 14552
gen 14553
mp 14536 14542 14554
mp 50 14532 14555
intro 14556
= 113 25
imp 14558 11395
= 128 8
= 127 5
imp 14560 14561
all 14562
spec 40 17 1222
spec 14563 5 14564
spec 14559 1 14565
= 135 1
= 13419 1
spec 14 5 9078
subst 14568 13 8 14569 1222
subst 14567 42 8 14570 13455
mp 36 14566 14571
intro 14572
gen 14573
gen 14574
gen 14575
mp 47 14557 14576
intro 14577
+ 17 193
= 14579 13357
imp 14580 37
imp 38 14581
all 14582
= 3151 3357
imp 14584 104
ind 38
subst 14116 3357 1 9085 1222
subst 2094 3151 1 14587 13376
intro 14588
mp 14585 14586 14589
= 13414 9
inj 25 8
law 14592
+ 112 6
= 14594 1
subst 14595 13357 9 14349 1222
= 1 14594
addS 17 1
law 14598
refl 14579
law 14600
subst 14597 14579 13414 14599 14601
subst 13417 14579 9 14596 14602
mp 14591 14593 14603
mp 36 1222 14604
intro 14605
intro 14606
gen 14607
mp 14583 14590 14608
gen 14609
gen 14610
mp 41 14578 14611
intro 14612
+ 112 18
= 14614 1
+ 14227 5
= 14616 1
+ 6467 1
+ 17 112
+ 14619 1
= 14620 7192
spec 6415 17 6416
spec 14621 1 14622
= 14616 13
spec 1618 5 1619
refl 19
law 14626
subst 14624 18 6467 14625 14627
subst 14617 14618 31 14623 14628
= 1 14616
+ 14227 1
= 14631 7191
spec 7214 5 7215
spec 14632 1 14633
subst 14630 19 20 14634 14627
subst 14615 19 31 14629 14635
gen 14636
gen 14637
gen 14638
mp 35 14613 14639
intro 14640
+ 17 13
+ 135 17
= 1 14643
spec 7214 1 7215
spec 6414 5 14645
refl 26
law 14647
subst 14644 26 14642 14646 14648
= 14614 113
refl 20
law 14651
subst 14650 8 13 6712 14652
subst 14615 14642 26 14649 14653
subst 14617 20 26 14654 14634
gen 14655
gen 14656
gen 14657
mp 30 14641 14658
intro 14659
+ 18 193
+ 17 13357
= 14661 14662
imp 21 14663
all 14664
+ 8 0
+ 5 3357
= 14666 14667
ind 21
+ 18 0
= 14670 1
= 18 25
= 1 3151
refl 3357
law 14674
subst 14673 3357 1 9085 14675
refl 8
law 14677
subst 14672 1 3357 14676 14678
add0 8
law 14680
subst 14671 8 14667 14679 14681
mp 14668 14669 14682
+ 14227 6
= 14684 1
s 19
s 14616
= 14687 1
s 20
s 14614
= 14690 1
+ 17 9
+ 112 14301
= 14693 113
= 1 13371
subst 14695 13357 9 14349 13387
refl 14692
law 14697
subst 14694 9 13357 14696 14698
= 1 14693
addS 17 8
law 14701
subst 14700 14692 14689 14702 14698
subst 14691 14692 14662 14699 14703
= 14687 193
refl 14686
law 14706
subst 14705 19 20 1222 14707
subst 14688 14689 14662 14704 14708
addS 18 1
law 14710
subst 14685 14686 14662 14709 14711
intro 14712
gen 14713
mp 14665 14683 14714
gen 14715
gen 14716
mp 24 14660 14717
intro 14718
= 13357 9045
imp 14 14720
all 14721
= 3357 2
ind 14
+ 0 5
= 1 14725
refl 2
law 14727
subst 14726 2 1 14136 14728
subst 14114 1 2 14729 9085
mp 14723 14724 14730
= 14301 1
s 13
= 1 9048
spec 11 1 1222
spec 10 5 14735
subst 14734 9045 14733 14736 9097
= 14301 193
refl 9
law 14739
subst 14738 8 13 1222 14740
subst 14732 14733 9045 14737 14741
subst 13372 9 9045 14742 14349
intro 14743
gen 14744
mp 14722 14731 14745
gen 14746
mp 16 14719 14747
intro 14748
+ 6 193
s 13357
= 14750 14751
imp 10 14752
all 14753
+ 193 0
= 14755 9082
ind 10
+ 6 0
= 14758 1
subst 13311 1 3357 14676 13334
add0 193
law 14761
subst 14759 193 9082 14760 14762
mp 14756 14757 14763
+ 168 6
= 14765 1
s 7
s 9051
= 14768 1
s 9
s 14301
= 14771 193
refl 14770
law 14773
subst 14772 9 13357 14696 14774
= 14768 193
refl 14767
law 14777
subst 14776 7 9 1222 14778
subst 14769 14770 14751 14775 14779
addS 6 1
law 14781
subst 14766 14767 14751 14780 14782
intro 14783
gen 14784
mp 14754 14764 14785
gen 14786
mp 12 14749 14787
intro 14788
+ 0 193
= 14790 193
imp 3 14791
all 14792
+ 0 0
= 14794 0
ind 3
add0 0
law 14797
mp 14795 14796 14798
+ 0 6
= 14800 1
s 2
s 14725
= 14803 193
refl 14802
law 14805
subst 14804 2 1 1222 14806
addS 0 1
law 14808
subst 14801 14802 193 14807 14809
intro 14810
gen 14811
mp 14793 14799 14812
mp 4 14789 14813"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((Nat.succ n1) = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = (Nat.succ n1)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((((Nat.succ n1) = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → (((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ ((((Nat.succ n1) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = (Nat.succ n1)))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((((Nat.succ n1) = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False)))))))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → False) → (n2 = 0))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)))))))) :=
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
