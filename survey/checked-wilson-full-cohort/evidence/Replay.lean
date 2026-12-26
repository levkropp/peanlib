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
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
z
s 82
s 83
+ 84 2
= 85 0
imp 86 10
all 87
imp 88 10
* 6 2
= 90 4
imp 91 10
all 92
imp 93 10
= 2 83
imp 95 10
= 2 0
imp 96 97
imp 94 98
all 99
imp 100 10
imp 89 101
imp 102 10
+ 83 2
= 104 0
imp 105 10
all 106
imp 107 10
+ 83 6
= 109 14
imp 108 110
+ 0 2
= 112 83
imp 113 10
all 114
imp 115 10
= 6 82
imp 116 117
imp 118 10
imp 111 119
imp 120 10
* 83 6
s 122
= 85 123
imp 124 10
all 125
imp 126 10
* 2 123
+ 128 83
= 14 129
imp 130 10
all 131
imp 132 10
imp 133 10
imp 127 134
imp 135 10
* 24 6
s 137
+ 138 2
s 24
* 140 0
s 141
= 139 142
imp 143 10
all 144
imp 145 10
* 2 142
+ 147 137
= 4 148
imp 149 10
all 150
imp 151 10
imp 152 10
imp 146 153
imp 154 10
imp 64 155
imp 30 156
all 157
all 158
imp 23 10
imp 159 160
imp 161 10
imp 162 10
imp 136 163
imp 164 10
imp 165 10
all 166
imp 167 10
imp 168 10
all 169
imp 170 10
* 4 6
+ 14 172
* 4 2
+ 0 174
= 173 175
imp 176 10
all 177
imp 178 10
imp 179 10
all 180
imp 181 10
imp 171 182
imp 121 183
imp 103 184
all 185
all 186
all 187
= 14 83
imp 189 10
* 0 2
= 191 31
imp 192 10
all 193
imp 194 10
imp 195 103
imp 171 196
imp 121 197
imp 190 198
all 199
all 200
all 201
imp 202 10
imp 188 203
imp 204 10
imp 205 10
imp 81 206
imp 207 10"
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
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
s 51
+ 747 1
= 748 5
imp 749 89
all 750
imp 751 89
= 1 51
imp 753 89
= 1 5
imp 754 755
imp 298 756
all 757
imp 758 89
imp 752 759
imp 760 89
imp 761 752
all 762
imp 761 754
all 764
* 51 5
s 766
= 748 767
imp 768 89
all 769
imp 770 89
* 1 767
+ 772 51
= 17 773
imp 774 89
all 775
imp 776 89
imp 777 89
imp 771 778
imp 779 89
= 7 0
imp 781 89
all 782
imp 783 89
= 748 142
imp 785 89
all 786
imp 787 89
s 591
+ 789 1
= 790 720
imp 791 89
all 792
imp 793 89
imp 794 89
imp 788 795
imp 796 89
s 6
+ 798 1
= 799 720
imp 800 89
all 801
imp 802 89
imp 803 89
imp 752 804
imp 805 89
* 394 17
v n9
* 808 5
+ 807 809
* 808 1
+ 51 811
= 810 812
imp 813 89
all 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 819 89
imp 806 820
imp 821 89
imp 822 89
imp 797 823
imp 824 89
= 592 549
imp 826 89
all 827
imp 828 89
= 7 549
imp 830 89
all 831
imp 832 89
imp 833 89
imp 829 834
imp 835 89
imp 836 89
imp 825 837
imp 838 89
imp 839 89
all 840
imp 841 89
= 1 17
imp 842 843
imp 842 89
imp 845 753
imp 846 89
imp 844 847
imp 848 89
+ 437 1
s 313
* 851 142
s 852
= 850 853
imp 854 89
all 855
imp 856 89
* 1 853
+ 858 69
= 394 859
imp 860 89
all 861
imp 862 89
imp 863 89
imp 857 864
imp 865 89
imp 866 89
imp 849 867
imp 868 89
imp 869 89
imp 499 870
imp 871 89
imp 872 89
all 873
imp 874 89
imp 875 89
all 876
imp 877 89
imp 784 878
all 879
imp 880 89
imp 780 881
imp 882 89
imp 883 89
imp 780 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 89
all 890
imp 891 89
all 892
all 893
* 593 5
s 895
= 592 896
imp 897 89
all 898
imp 899 89
* 1 896
+ 901 142
= 17 902
imp 903 89
all 904
imp 905 89
imp 906 89
imp 900 907
imp 908 89
= 7 542
imp 910 89
all 911
imp 912 89
v n11
= 790 914
imp 915 89
all 916
imp 917 89
imp 918 89
imp 788 919
imp 920 89
= 799 914
imp 922 89
all 923
imp 924 89
imp 925 89
imp 752 926
imp 927 89
v n12
* 929 5
+ 807 930
* 929 1
+ 51 932
= 931 933
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
imp 940 89
imp 928 941
imp 942 89
imp 943 89
imp 921 944
imp 945 89
v n10
= 592 947
imp 948 89
all 949
imp 950 89
= 7 947
imp 952 89
all 953
imp 954 89
imp 955 89
imp 951 956
imp 957 89
imp 958 89
imp 946 959
imp 960 89
imp 961 89
all 962
imp 963 89
imp 964 843
imp 964 89
imp 966 753
imp 967 89
imp 965 968
imp 969 89
imp 970 867
imp 971 89
imp 972 89
imp 499 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 913 981
all 982
imp 983 89
imp 909 984
imp 985 89
imp 986 89
imp 780 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
= 790 542
imp 996 89
all 997
imp 998 89
imp 999 89
imp 788 1000
imp 1001 89
= 799 542
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 752 1007
imp 1008 89
* 549 5
+ 807 1010
* 549 1
+ 51 1012
= 1011 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
imp 1009 1021
imp 1022 89
imp 1023 89
imp 1002 1024
imp 1025 89
= 592 394
imp 1027 89
all 1028
imp 1029 89
= 7 394
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
imp 1030 1035
imp 1036 89
imp 1037 89
imp 1026 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 843
imp 1043 89
imp 1045 753
imp 1046 89
imp 1044 1047
imp 1048 89
* 142 127
s 1050
+ 1051 1
s 593
* 1053 5
s 1054
= 1052 1055
imp 1056 89
all 1057
imp 1058 89
* 1 1055
+ 1060 1050
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1059 1066
imp 1067 89
s 542
= 7 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 981
all 1074
imp 1075 89
imp 1068 1076
imp 1077 89
imp 1078 89
imp 780 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1049 1087
imp 995 1088
all 1089
all 1090
all 1091
all 1092
all 1093
= 790 947
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 788 1099
imp 1100 89
= 799 947
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 752 1106
imp 1107 89
* 914 5
+ 807 1109
* 914 1
+ 51 1111
= 1110 1112
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1108 1120
imp 1121 89
imp 1122 89
imp 1101 1123
imp 1124 89
= 592 808
imp 1126 89
all 1127
imp 1128 89
= 7 808
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1129 1134
imp 1135 89
imp 1136 89
imp 1125 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
imp 1142 843
imp 1142 89
imp 1144 753
imp 1145 89
imp 1143 1146
imp 1147 89
imp 1148 867
imp 1149 89
imp 1150 89
imp 499 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1034 1159
all 1160
imp 1161 89
imp 709 1162
imp 1163 89
imp 1164 89
imp 780 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
all 1176
all 1177
all 1178
* 789 5
s 1180
= 695 1181
imp 1182 89
all 1183
imp 1184 89
* 1 1181
+ 1186 127
= 17 1187
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1185 1192
imp 1193 89
= 7 593
imp 1195 89
all 1196
imp 1197 89
imp 1198 1159
all 1199
imp 1200 89
imp 1194 1201
imp 1202 89
imp 1203 89
imp 780 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
* 1069 5
s 1213
= 592 1214
imp 1215 89
all 1216
imp 1217 89
* 1 1214
+ 1219 142
= 17 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
imp 1218 1225
imp 1226 89
= 790 929
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
imp 788 1232
imp 1233 89
= 799 929
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 752 1239
imp 1240 89
v n13
* 1242 5
+ 807 1243
* 1242 1
+ 51 1245
= 1244 1246
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1241 1254
imp 1255 89
imp 1256 89
imp 1234 1257
imp 1258 89
= 592 914
imp 1260 89
all 1261
imp 1262 89
= 7 914
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1263 1268
imp 1269 89
imp 1270 89
imp 1259 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 843
imp 1276 89
imp 1278 753
imp 1279 89
imp 1277 1280
imp 1281 89
imp 1282 867
imp 1283 89
imp 1284 89
imp 499 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 833 1293
all 1294
imp 1295 89
imp 1227 1296
imp 1297 89
imp 1298 89
imp 780 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
= 748 394
imp 1308 89
all 1309
imp 1310 89
+ 1053 1
= 1312 549
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1311 1317
imp 1318 89
= 799 549
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 752 1324
imp 1325 89
* 542 17
* 720 5
+ 1327 1328
* 720 1
+ 51 1330
= 1329 1331
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 1326 1339
imp 1340 89
imp 1341 89
imp 1319 1342
imp 1343 89
+ 593 1
= 1345 542
imp 1346 89
all 1347
imp 1348 89
imp 913 89
imp 1349 1350
imp 1351 89
imp 1352 89
imp 1344 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
= 1 127
imp 1358 1359
imp 1358 89
imp 1361 753
imp 1362 89
imp 1360 1363
imp 1364 89
= 17 59
imp 1366 89
imp 1365 1367
imp 1368 89
imp 1369 89
imp 1307 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1212 1378
all 1379
all 1380
all 1381
all 1382
= 184 1069
imp 1384 89
all 1385
imp 1386 89
* 183 5
s 1388
+ 1389 1
s 183
* 1391 127
s 1392
= 1390 1393
imp 1394 89
all 1395
imp 1396 89
* 1 1393
+ 1398 1388
= 142 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1397 1404
imp 1405 89
imp 355 1406
imp 1387 1407
all 1408
all 1409
imp 1194 89
imp 1410 1411
imp 1412 89
imp 1413 89
imp 780 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
= 184 549
imp 1423 89
all 1424
imp 1425 89
imp 1426 1407
all 1427
all 1428
= 695 896
imp 1430 89
all 1431
imp 1432 89
+ 901 127
= 17 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1433 1439
imp 1440 89
imp 1441 89
imp 1429 1442
imp 1443 89
imp 1444 89
imp 780 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
* 183 1
= 5 1454
imp 1455 89
imp 1453 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1422 1461
all 1462
all 1463
= 695 767
imp 1465 89
all 1466
imp 1467 89
+ 772 127
= 17 1469
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
imp 1468 1474
imp 1475 89
= 790 808
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 788 1481
imp 1482 89
= 799 808
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 752 1488
imp 1489 89
* 947 5
+ 807 1491
* 947 1
+ 51 1493
= 1492 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
imp 1490 1502
imp 1503 89
imp 1504 89
imp 1483 1505
imp 1506 89
= 592 720
imp 1508 89
all 1509
imp 1510 89
= 7 720
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
imp 1511 1516
imp 1517 89
imp 1518 89
imp 1507 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 843
imp 1524 89
imp 1526 753
imp 1527 89
imp 1525 1528
imp 1529 89
imp 1530 867
imp 1531 89
imp 1532 89
imp 499 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 784 1541
all 1542
imp 1543 89
imp 1476 1544
imp 1545 89
imp 1546 89
imp 780 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 753
all 1556
all 1557
all 1558
= 748 0
imp 1560 89
all 1561
imp 1562 89
= 748 127
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 1563 1568
imp 1569 89
= 799 127
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 752 1575
imp 1576 89
* 0 17
* 142 5
+ 1578 1579
* 142 1
+ 51 1581
= 1580 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 1577 1590
imp 1591 89
imp 1592 89
imp 1570 1593
imp 1594 89
imp 453 89
imp 523 1596
imp 1597 89
imp 1598 89
imp 1595 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 206
imp 1604 89
imp 1606 753
imp 1607 89
imp 1605 1608
imp 1609 89
imp 1610 753
all 1611
all 1612
= 184 0
imp 1614 89
all 1615
imp 1616 89
imp 1617 1407
all 1618
all 1619
imp 1476 89
imp 1620 1621
imp 1622 89
imp 1623 89
imp 780 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 753
all 1633
= 70 5
imp 1635 89
all 1636
imp 1637 89
imp 207 123
imp 1638 1639
all 1640
all 1641
= 48 5
imp 1643 89
all 1644
imp 1645 89
imp 1646 206
all 1647
imp 298 119
imp 1638 1649
all 1650
all 1651
= 70 142
imp 1653 89
all 1654
imp 1655 89
= 70 127
imp 1657 89
all 1658
imp 1659 89
imp 527 446
imp 398 1661
all 1662
imp 1663 89
imp 1660 1664
imp 1665 89
imp 1666 89
imp 1656 1667
imp 1668 89
imp 527 298
imp 398 1670
all 1671
imp 1672 89
imp 446 1673
imp 1674 89
imp 1675 89
imp 527 1676
imp 1677 89
imp 1678 119
imp 1669 1679
all 1680
all 1681
all 1682
all 1683
imp 231 89
all 1685
imp 1686 89
imp 1687 206
all 1688
imp 298 298
imp 102 1690
all 1691
imp 1692 89
imp 92 1693
imp 1694 89
imp 1695 89
imp 102 1696
imp 1697 89
all 1698
+ 69 1
= 1700 127
imp 1701 89
imp 453 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 259 1710
all 1711
all 1712
= 17 0
imp 1714 1359
+ 268 5
= 1716 142
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 453 1721
imp 1722 89
imp 523 1723
imp 1724 89
imp 1715 1725
imp 1726 89
imp 1704 1727
all 1728
all 1729
all 1730
all 1731
= 5 0
imp 1733 843
+ 70 5
= 1735 127
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 409 1740
imp 1741 89
imp 255 1742
imp 1743 89
imp 1734 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
all 1749
all 1750
= 268 18
imp 1752 89
all 1753
imp 1754 89
= 268 5
imp 1756 89
all 1757
imp 1758 89
imp 1755 1759
imp 272 1760
all 1761
all 1762
all 1763
imp 1755 272
imp 1759 1765
all 1766
all 1767
all 1768
+ 17 163
+ 0 268
= 1770 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 1638
all 1779
all 1780
* 394 5
+ 142 1782
* 394 1
+ 127 1784
= 1783 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
+ 127 1782
+ 17 1784
= 1793 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
= 1783 1794
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1801 1808
imp 1792 1809
all 1810
all 1811
all 1812
all 1813
+ 127 1579
+ 17 1581
= 1815 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
+ 17 1579
+ 127 1581
= 1824 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1823 1832
all 1833
all 1834
all 1835
= 1581 127
imp 1837 89
all 1838
imp 1839 89
imp 1823 1801
imp 1840 1841
all 1842
all 1843
all 1844
all 1845
imp 1638 1778
all 1847
all 1848
imp 398 298
imp 527 1850
all 1851
imp 1852 89
imp 527 1853
imp 1854 89
imp 1855 89
imp 446 1856
imp 1857 89
imp 446 1850
all 1859
imp 1860 89
imp 527 1861
imp 1862 89
imp 1863 89
imp 298 1864
imp 1865 89
imp 1858 1866
imp 1792 1867
all 1868
all 1869
all 1870
all 1871
imp 1714 1733
= 7 142
imp 1874 89
all 1875
imp 1876 89
+ 378 1
= 1878 142
imp 1879 89
imp 1877 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 523 1885
imp 1886 89
imp 1873 1887
imp 1888 89
imp 1704 1889
all 1890
all 1891
all 1892
all 1893
imp 1733 206
imp 255 1707
imp 1896 89
imp 1895 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
all 1902
all 1903
= 695 394
imp 1905 89
all 1906
imp 1907 89
+ 1050 17
= 1909 394
imp 1910 89
imp 1908 1911
imp 1912 89
+ 1579 1
= 1914 394
imp 1915 89
imp 1034 1916
imp 1917 89
= 127 5
= 17 1
imp 1920 89
imp 1919 1921
imp 1922 89
imp 1918 1923
imp 1913 1924
all 1925
all 1926
all 1927
all 1928
all 1929
all 1930
imp 1727 1704
imp 1889 1932
imp 523 1933
all 1934
all 1935
all 1936
all 1937
imp 1727 1701
imp 1889 1939
all 1940
all 1941
all 1942
all 1943
+ 142 268
= 1770 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1746 1952
all 1953
all 1954
all 1955
imp 446 298
imp 527 1957
all 1958
imp 1959 89
imp 298 1960
imp 1961 89
imp 1962 89
imp 446 1963
imp 1964 89
imp 446 1670
all 1966
imp 1967 89
imp 446 1968
imp 1969 89
imp 1970 89
imp 298 1971
imp 1972 89
imp 1965 1973
all 1974
all 1975
all 1976
* 720 394
+ 1978 142
= 1979 549
* 720 17
+ 1050 1981
+ 1579 1330
+ 1983 542
= 1982 1984
+ 17 1782
* 720 1986
* 549 127
+ 1987 1988
* 394 127
+ 1 1990
* 720 1991
+ 1992 1010
+ 1993 542
= 1989 1994
imp 1985 1995
imp 1980 1996
all 1997
all 1998
all 1999
all 2000
all 2001
all 2002
all 2003
all 2004
all 2005
= 128 142
imp 2007 89
all 2008
imp 2009 89
* 542 127
+ 2011 807
* 542 5
+ 2013 1784
+ 2014 142
= 2012 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 1965 2028
imp 2010 2029
all 2030
all 2031
all 2032
all 2033
all 2029
all 2035
all 2036
+ 807 1579
= 2038 1825
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 255 2048
imp 1965 2049
all 2050
all 2051
all 2052
* 17 142
+ 2054 1782
* 17 127
+ 2056 1784
= 2055 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 1792 2064
all 2065
all 2066
all 2067
all 2068
+ 161 1782
+ 378 1784
= 2070 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 1792 2078
all 2079
all 2080
all 2081
all 2082
+ 1327 1782
= 2084 1785
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 1877 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 523 2097
imp 1638 2098
imp 1669 2099
all 2100
all 2101
all 2102
all 2103
imp 119 1638
all 2105
all 2106
imp 298 753
imp 446 2108
all 2109
= 55 17
imp 2111 89
all 2112
imp 2113 89
= 59 51
imp 2115 89
all 2116
imp 2117 89
imp 298 2118
imp 446 2119
all 2120
imp 2121 89
imp 97 2122
imp 2123 89
imp 2124 89
imp 2114 2125
imp 2126 89
imp 2110 2127
all 2128
all 2129
imp 446 753
imp 298 2131
all 2132
imp 2110 2133
all 2134
all 2135
imp 1733 89
imp 761 2133
imp 201 2138
imp 2137 2139
all 2140
all 2141
+ 17 142
+ 2143 1782
+ 17 127
+ 2145 1784
= 2144 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 1792
all 2154
all 2155
all 2156
all 2157
imp 1792 2153
all 2159
all 2160
all 2161
all 2162
+ 127 17
+ 2164 1581
= 1815 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 1759
imp 1759 2172
imp 2174 89
imp 2173 2175
imp 2176 89
all 2177
all 2178
all 2179
+ 2145 1
= 2181 5
imp 2182 89
all 2183
imp 2184 89
imp 201 2185
imp 1823 2186
all 2187
all 2188
all 2189
+ 5 127
= 184 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 123
imp 1823 2196
all 2197
all 2198
all 2199
= 184 127
imp 2201 89
all 2202
imp 2203 89
imp 453 119
imp 2204 2205
imp 1823 2206
all 2207
all 2208
all 2209
imp 754 1359
imp 527 2211
all 2212
imp 2213 89
imp 1567 2214
imp 2215 89
+ 378 1579
= 2217 1582
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 207
imp 2216 2225
all 2226
all 2227
all 2228
= 748 17
imp 2230 89
all 2231
imp 2232 89
+ 1391 1
= 2234 127
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
imp 2233 2239
imp 2240 89
imp 2224 754
imp 2241 2242
imp 2216 2243
all 2244
all 2245
all 2246
+ 1050 1782
+ 51 1784
= 2248 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
= 2070 2249
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
= 184 142
imp 2264 89
all 2265
imp 2266 89
imp 1877 119
imp 2267 2268
imp 2263 2269
imp 2256 2270
all 2271
all 2272
all 2273
all 2274
imp 754 843
imp 446 2276
all 2277
imp 2278 89
imp 2233 2279
imp 2280 89
= 208 5
* 17 17
+ 2283 163
+ 51 268
= 2284 2285
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2282 2292
imp 2281 2293
all 2294
all 2295
imp 201 89
imp 2297 219
all 2298
all 2299
imp 2224 1577
imp 453 2301
imp 2241 2302
imp 2216 2303
all 2304
all 2305
all 2306
= 799 17
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 752 2312
imp 2313 89
imp 2224 89
imp 1577 2315
imp 2316 89
imp 2317 89
imp 2241 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2314 2323
imp 2281 2324
all 2325
all 2326
+ 851 1
= 2328 142
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 1567 2333
imp 2334 89
= 799 142
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 752 2340
imp 2341 89
imp 2263 89
imp 2342 2343
imp 2344 89
imp 2345 89
imp 2335 2346
imp 2347 89
= 695 142
imp 2349 89
all 2350
imp 2351 89
imp 1877 89
imp 2352 2353
imp 2354 89
imp 2355 89
imp 2348 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 755
imp 2361 89
imp 2363 753
imp 2364 89
imp 2362 2365
imp 2366 89
imp 2367 755
imp 2238 2368
imp 2137 2369
imp 2216 2370
all 2371
all 2372
all 2373
= 592 1055
imp 2375 89
all 2376
imp 2377 89
+ 1060 142
= 17 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2378 2384
imp 2385 89
imp 1125 959
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 843
imp 2391 89
imp 2393 753
imp 2394 89
imp 2392 2395
imp 2396 89
imp 2397 867
imp 2398 89
imp 2399 89
imp 499 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 1073 2408
all 2409
imp 2410 89
imp 2386 2411
imp 2412 89
imp 2413 89
imp 780 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 1453 119
imp 2422 2423
all 2424
all 2425
imp 2311 2426
all 2427
imp 761 2428
all 2429
= 6 17
imp 2367 753
imp 2431 2432
all 2433
all 2434
all 2435
imp 784 89
imp 1617 2437
imp 2438 89
imp 2439 89
imp 2320 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
all 2447
= 592 0
imp 2449 89
all 2450
imp 2451 89
imp 2452 2437
imp 2453 89
imp 2454 89
imp 1507 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 843
imp 2460 89
imp 2462 753
imp 2463 89
imp 2461 2464
imp 2465 89
imp 2466 867
imp 2467 89
imp 2468 89
imp 499 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 1034 2477
all 2478
imp 2479 89
imp 709 2480
imp 2481 89
imp 2482 89
imp 780 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 753
all 2492
all 2493
all 2494
+ 17 268
= 1770 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
all 2503
all 2504
+ 2056 1579
= 2506 1582
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2241 2514
imp 2515 89
imp 2516 89
imp 1577 2517
imp 2518 89
imp 2320 2519
all 2520
all 2521
all 2522
= 127 0
= 5 17
imp 2524 2525
+ 1581 17
= 2527 127
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
imp 2267 2532
imp 2533 89
imp 389 2534
imp 2535 89
imp 2526 2536
imp 2537 89
imp 1866 1678
imp 2538 2539
all 2540
all 2541
all 2542
all 2543
imp 1965 89
all 2545
imp 2546 89
imp 405 2547
all 2548
all 2549
all 2550
all 2547
all 2552
imp 1638 1759
imp 272 2554
all 2555
all 2556
all 2557
* 378 1
= 2559 163
imp 2560 89
all 2561
imp 2562 89
imp 1638 2563
all 2564
all 2565
all 2566
imp 1714 89
imp 2563 1638
imp 2568 2569
all 2570
all 2571
all 2572
= 268 394
imp 2574 89
all 2575
imp 2576 89
= 268 142
imp 2578 89
all 2579
imp 2580 89
= 59 542
imp 2582 89
all 2583
imp 2584 89
imp 398 527
imp 2585 2586
all 2587
imp 2588 89
imp 2581 2589
imp 2590 89
imp 2591 89
imp 2577 2592
imp 2593 89
* 17 394
= 59 2595
imp 2596 89
all 2597
imp 2598 89
= 59 2054
imp 2600 89
all 2601
imp 2602 89
= 59 2056
imp 2604 89
all 2605
imp 2606 89
imp 2603 2607
imp 2599 2608
imp 2594 2609
all 2610
all 2611
all 2612
all 2613
all 2614
= 59 378
imp 2616 89
all 2617
imp 2618 89
imp 2619 446
imp 446 2619
imp 2621 89
imp 2620 2622
imp 2623 89
imp 2133 2624
all 2625
all 2626
all 2627
imp 527 753
imp 298 2629
all 2630
imp 2619 298
imp 298 2619
imp 2633 89
imp 2632 2634
imp 2635 89
imp 2631 2636
all 2637
all 2638
all 2639
imp 272 89
imp 2641 1759
imp 276 2642
imp 2642 276
imp 2644 89
imp 2643 2645
imp 2646 89
imp 2216 2647
all 2648
all 2649
all 2650
+ 148 1782
+ 2164 1784
= 2652 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 1792
all 2661
all 2662
all 2663
all 2664
imp 1792 2660
all 2666
all 2667
all 2668
all 2669
+ 2164 1579
= 2671 1816
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 272
imp 272 2678
imp 2680 89
imp 2679 2681
imp 2682 89
all 2683
all 2684
all 2685
imp 2292 89
imp 2314 2687
imp 2281 2688
all 2689
all 2690
imp 2320 202
imp 2216 2692
all 2693
all 2694
all 2695
= 2234 142
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2233 2701
imp 2702 89
+ 378 1782
= 2704 2249
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
imp 2342 2712
imp 2713 89
imp 2714 89
imp 2703 2715
imp 2716 89
imp 317 89
imp 616 2718
imp 2719 89
imp 2720 89
imp 2717 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2204 1596
imp 2727 89
imp 2728 89
imp 2717 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2348 1596
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2735 2740
imp 2726 2741
imp 2216 2742
all 2743
all 2744
all 2745
imp 2740 89
imp 2726 2734
imp 2747 2748
imp 2216 2749
all 2750
all 2751
all 2752
imp 2734 2726
all 2754
all 2755
all 2756
= 1 394
imp 754 2758
imp 2585 2759
all 2760
imp 2761 89
imp 1311 2762
imp 2763 89
= 1312 542
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 1311 2769
imp 2770 89
+ 1327 1010
= 2772 1013
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
imp 1009 2780
imp 2781 89
imp 2782 89
imp 2771 2783
imp 2784 89
imp 2785 1035
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 1043 2525
= 5 51
imp 1045 2793
imp 2794 89
imp 2792 2795
imp 2796 89
imp 1198 89
imp 597 2798
imp 2799 89
imp 2800 89
imp 1026 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 843
imp 2806 89
imp 2808 753
imp 2809 89
imp 2807 2810
imp 2811 89
imp 2812 119
imp 2797 2813
imp 2791 2814
imp 2764 2815
all 2816
all 2817
all 2818
all 2819
all 2820
imp 409 89
imp 2320 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
s 947
= 592 2829
imp 2830 89
all 2831
imp 2832 89
= 7 2829
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2833 2838
imp 2839 89
imp 2840 89
imp 946 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 843
imp 2846 89
imp 2848 753
imp 2849 89
imp 2847 2850
imp 2851 89
imp 2852 867
imp 2853 89
imp 2854 89
imp 499 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 913 2863
all 2864
imp 2865 89
imp 1441 2866
imp 2867 89
imp 2868 89
imp 780 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 119
imp 995 2878
all 2879
all 2880
all 2881
imp 2828 2882
imp 2281 2883
all 2884
all 2885
= 17 394
imp 2887 2758
imp 2887 89
imp 2889 753
imp 2890 89
imp 2888 2891
imp 2892 89
imp 2893 867
imp 2894 89
imp 2895 89
imp 499 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 784 2904
all 2905
imp 2906 89
imp 780 2907
imp 2908 89
imp 2909 89
imp 780 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
all 2918
= 17 720
= 1 720
imp 2920 2921
imp 2920 89
imp 2923 753
imp 2924 89
imp 2922 2925
imp 2926 89
imp 2927 867
imp 2928 89
imp 2929 89
imp 499 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 913 2938
all 2939
imp 2940 89
imp 909 2941
imp 2942 89
imp 2943 89
imp 780 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
= 17 127
imp 2953 1359
imp 2953 89
imp 2955 753
imp 2956 89
imp 2954 2957
imp 2958 89
imp 1073 2938
all 2960
imp 2961 89
imp 1068 2962
imp 2963 89
imp 2964 89
imp 780 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2959 2973
imp 2952 2974
all 2975
all 2976
all 2977
all 2978
= 17 549
= 1 549
imp 2980 2981
imp 2980 89
imp 2983 753
imp 2984 89
imp 2982 2985
imp 2986 89
imp 2987 867
imp 2988 89
imp 2989 89
imp 499 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 1034 2998
all 2999
imp 3000 89
imp 709 3001
imp 3002 89
imp 3003 89
imp 780 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
all 3015
all 3016
= 17 542
= 1 542
imp 3018 3019
imp 3018 89
imp 3021 753
imp 3022 89
imp 3020 3023
imp 3024 89
imp 3025 867
imp 3026 89
imp 3027 89
imp 499 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 784 3036
all 3037
imp 3038 89
imp 1476 3039
imp 3040 89
imp 3041 89
imp 780 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 753
all 3051
all 3052
imp 1198 2998
all 3054
imp 3055 89
imp 1194 3056
imp 3057 89
imp 3058 89
imp 780 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
= 17 808
= 1 808
imp 3068 3069
imp 3068 89
imp 3071 753
imp 3072 89
imp 3070 3073
imp 3074 89
imp 3075 867
imp 3076 89
imp 3077 89
imp 499 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 833 3086
all 3087
imp 3088 89
imp 1227 3089
imp 3090 89
imp 3091 89
imp 780 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
= 127 142
= 1 142
imp 3101 3102
imp 3101 89
imp 3104 753
imp 3105 89
imp 3103 3106
imp 3107 89
imp 3108 1367
imp 3109 89
imp 3110 89
imp 3100 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3067 3119
all 3120
all 3121
all 3122
= 695 17
imp 3124 89
all 3125
imp 3126 89
imp 3127 843
imp 3127 89
imp 3129 753
imp 3130 89
imp 3128 3131
imp 3132 89
imp 3012 3133
all 3134
all 3135
all 3136
imp 2256 89
imp 2703 3138
imp 3139 89
imp 3140 89
imp 2335 3141
imp 3142 89
imp 2348 119
imp 3143 3144
all 3145
all 3146
all 3147
all 3148
imp 754 3102
imp 398 3150
all 3151
imp 3152 89
imp 788 3153
imp 3154 89
imp 843 89
imp 755 89
= 2234 394
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
imp 2233 3162
imp 3163 89
= 799 394
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 752 3169
imp 3170 89
+ 378 2013
* 542 1
+ 51 3173
= 3172 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3171 3182
imp 3183 89
imp 3184 89
imp 3164 3185
imp 3186 89
= 184 591
imp 3188 89
all 3189
imp 3190 89
= 7 591
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 3191 3196
imp 3197 89
imp 3198 89
imp 3187 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 2267 2353
imp 3205 89
imp 3206 89
imp 3187 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3204 3212
imp 3157 3213
imp 3156 3214
imp 2204 3215
imp 3143 3216
imp 3155 3217
all 3218
all 3219
all 3220
all 3221
imp 409 2735
imp 2320 3223
all 3224
all 3225
all 3226
= 695 127
imp 3228 89
all 3229
imp 3230 89
imp 3231 1596
imp 3232 89
imp 3233 89
imp 2348 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 409 3240
imp 2320 3241
all 3242
all 3243
all 3244
= 748 720
imp 3246 89
all 3247
imp 3248 89
= 59 808
imp 3250 89
all 3251
imp 3252 89
imp 754 2921
imp 3253 3254
all 3255
imp 3256 89
imp 3249 3257
imp 3258 89
= 748 549
imp 3260 89
all 3261
imp 3262 89
s 549
s 3264
+ 3265 1
= 3266 720
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3263 3271
imp 3272 89
= 748 542
imp 3274 89
all 3275
imp 3276 89
s 1069
+ 3278 1
= 3279 720
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3277 3284
imp 3285 89
* 720 549
+ 3287 809
= 3288 812
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3286 3296
imp 3297 89
imp 3298 89
imp 3273 3299
imp 3300 89
+ 1069 1
= 3302 549
imp 3303 89
all 3304
imp 3305 89
= 3279 808
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 3277 3311
imp 3312 89
* 549 17
+ 3314 1491
= 3315 1494
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 1490 3323
imp 3324 89
imp 3325 89
imp 3313 3326
imp 3327 89
= 3302 720
imp 3329 89
all 3330
imp 3331 89
imp 3332 1516
imp 3333 89
imp 3334 89
imp 3328 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 3101
imp 3340 89
= 127 51
imp 3342 3343
imp 3344 89
imp 3341 3345
imp 3346 89
s 720
= 3302 3348
imp 3349 89
all 3350
imp 3351 89
= 7 3348
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 3352 3357
imp 3358 89
imp 3359 89
imp 3328 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
= 17 142
imp 3365 3366
imp 3365 89
= 17 51
imp 3368 3369
imp 3370 89
imp 3367 3371
imp 3372 89
= 142 394
= 5 394
imp 3374 3375
imp 3374 89
imp 3377 2793
imp 3378 89
imp 3376 3379
imp 3380 89
= 142 542
imp 3382 3019
imp 3382 89
imp 3384 753
imp 3385 89
imp 3383 3386
imp 3387 89
* 163 1
= 17 3389
imp 3388 3390
imp 3381 3391
imp 3373 3392
imp 3347 3393
imp 3306 3394
imp 3301 3395
imp 3259 3396
all 3397
all 3398
all 3399
all 3400
all 3401
all 3402
all 3403
all 3404
* 3264 5
s 3406
= 3302 3407
imp 3408 89
all 3409
imp 3410 89
* 1 3407
+ 3412 542
= 17 3413
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 3411 3418
imp 3419 89
v n14
= 790 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 788 3426
imp 3427 89
= 799 3421
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 752 3433
imp 3434 89
v n15
* 3436 5
+ 807 3437
* 3436 1
+ 51 3439
= 3438 3440
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
imp 3435 3448
imp 3449 89
imp 3450 89
imp 3428 3451
imp 3452 89
= 592 1242
imp 3454 89
all 3455
imp 3456 89
= 7 1242
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3457 3462
imp 3463 89
imp 3464 89
imp 3453 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3470 843
imp 3470 89
imp 3472 753
imp 3473 89
imp 3471 3474
imp 3475 89
imp 3476 867
imp 3477 89
imp 3478 89
imp 499 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 1515 3487
all 3488
imp 3489 89
imp 3420 3490
imp 3491 89
imp 3492 89
imp 780 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
= 1345 3407
imp 3502 89
all 3503
imp 3504 89
+ 3412 394
= 17 3506
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
imp 3505 3511
imp 3512 89
s 1242
= 592 3514
imp 3515 89
all 3516
imp 3517 89
= 7 3514
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3518 3523
imp 3524 89
imp 3525 89
imp 3453 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 843
imp 3531 89
imp 3533 753
imp 3534 89
imp 3532 3535
imp 3536 89
imp 3537 867
imp 3538 89
imp 3539 89
imp 499 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 1515 3548
all 3549
imp 3550 89
imp 3513 3551
imp 3552 89
imp 3553 89
imp 780 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
= 592 3407
imp 3563 89
all 3564
imp 3565 89
+ 3412 142
= 17 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3566 3572
imp 3573 89
= 17 947
= 1 947
imp 3575 3576
imp 3575 89
imp 3578 753
imp 3579 89
imp 3577 3580
imp 3581 89
imp 3582 867
imp 3583 89
imp 3584 89
imp 499 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 1515 3593
all 3594
imp 3595 89
imp 3574 3596
imp 3597 89
imp 3598 89
imp 780 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
= 695 3407
imp 3608 89
all 3609
imp 3610 89
+ 3412 127
= 17 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 3611 3617
imp 3618 89
= 17 914
= 1 914
imp 3620 3621
imp 3620 89
imp 3623 753
imp 3624 89
imp 3622 3625
imp 3626 89
imp 3627 867
imp 3628 89
imp 3629 89
imp 499 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 1515 3638
all 3639
imp 3640 89
imp 3619 3641
imp 3642 89
imp 3643 89
imp 780 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 3390
imp 3607 3653
imp 3562 3654
imp 3501 3655
all 3656
all 3657
all 3658
all 3659
all 3660
imp 409 3661
imp 2320 3662
imp 2216 3663
all 3664
all 3665
all 3666
imp 833 1159
all 3668
imp 3669 89
imp 1227 3670
imp 3671 89
imp 3672 89
imp 780 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
= 695 1214
imp 3682 89
all 3683
imp 3684 89
+ 1219 127
= 17 3686
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
imp 3685 3691
imp 3692 89
s 808
= 592 3694
imp 3695 89
all 3696
imp 3697 89
= 7 3694
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 3698 3703
imp 3704 89
imp 3705 89
imp 1125 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 843
imp 3711 89
imp 3713 753
imp 3714 89
imp 3712 3715
imp 3716 89
imp 3717 867
imp 3718 89
imp 3719 89
imp 499 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 833 3728
all 3729
imp 3730 89
imp 3693 3731
imp 3732 89
imp 3733 89
imp 780 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
= 1986 1785
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3742 3749
imp 3681 3750
imp 2352 3751
imp 3155 3752
all 3753
all 3754
all 3755
all 3756
imp 913 1541
all 3758
imp 3759 89
imp 1441 3760
imp 3761 89
imp 3762 89
imp 780 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
= 1824 1582
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3771 3778
all 3779
imp 219 3780
all 3781
imp 761 3782
all 3783
+ 51 5
= 3785 17
imp 523 3786
= 128 51
imp 3788 89
all 3789
imp 3790 89
imp 3791 1733
imp 3792 89
imp 3787 3793
imp 3794 89
imp 713 1407
all 3796
all 3797
imp 709 89
imp 3798 3799
imp 3800 89
imp 3801 89
imp 780 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3810 1832
imp 3795 3811
imp 2216 3812
all 3813
all 3814
all 3815
= 70 6
imp 3817 89
all 3818
imp 3819 89
imp 3820 2137
all 3821
all 3822
imp 2118 753
all 3824
imp 780 89
imp 1620 3826
imp 3827 89
imp 3828 89
imp 780 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
* 183 720
s 3838
= 7 3839
imp 3840 89
all 3841
imp 3842 89
* 1 3839
+ 3844 5
= 808 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3843 3850
imp 3851 89
imp 3852 558
imp 541 3853
all 3854
all 3855
= 394 673
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
imp 671 3861
imp 3862 89
imp 3863 558
imp 2204 3864
imp 3856 3865
all 3866
all 3867
all 3868
all 3869
all 3870
all 3871
all 3872
* 591 127
s 3874
+ 3875 1
= 3876 1181
imp 3877 89
all 3878
imp 3879 89
+ 1186 3874
= 17 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 3880 3886
imp 3887 89
imp 3888 89
imp 1410 3889
imp 3890 89
imp 3891 89
imp 780 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3810 3900
all 3901
all 3902
imp 3810 89
all 3904
imp 3905 89
all 3906
imp 3810 1638
imp 255 3908
all 3909
all 3910
imp 909 89
imp 1429 3912
imp 3913 89
imp 3914 89
imp 780 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 2423
all 3924
all 3925
all 3926
+ 720 542
= 184 3928
imp 3929 89
all 3930
imp 3931 89
imp 3932 1407
all 3933
all 3934
+ 542 142
s 3936
* 3937 5
s 3938
= 695 3939
imp 3940 89
all 3941
imp 3942 89
* 1 3939
+ 3944 127
= 17 3945
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
imp 3943 3950
imp 3951 89
imp 3952 89
imp 3935 3953
imp 3954 89
imp 3955 89
imp 780 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 1759
all 3965
all 3966
imp 3810 3967
all 3968
all 3969
= 184 720
imp 3971 89
all 3972
imp 3973 89
imp 3974 1407
all 3975
all 3976
imp 1227 89
imp 3977 3978
imp 3979 89
imp 3980 89
imp 780 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 1453 1638
imp 3989 3990
all 3991
all 3992
imp 123 3993
all 3994
all 3995
imp 3810 1759
all 3997
imp 123 3998
imp 255 3999
all 4000
all 4001
imp 3369 89
= 268 6
imp 4004 89
all 4005
imp 4006 89
imp 4007 2216
imp 3810 4008
imp 3795 4009
imp 4003 4010
all 4011
all 4012
all 4013
imp 4014 89
imp 3816 4015
imp 4016 89
hyp
mp 746 4018 4018
mp 3816 4018 4018
mp 4014 4020 4018
intro 4021
mp 4017 4019 4022
intro 4023
intro 4024
= 51 17
imp 4026 89
= 51 1
imp 4028 89
imp 4029 752
imp 259 4030
spec 225 51 4018
spec 4031 17 4032
= 0 17
imp 4034 89
= 2 127
imp 4036 89
all 4037
imp 4038 89
= 0 1
imp 4040 89
imp 4041 259
imp 112 4042
spec 225 0 4018
spec 4043 17 4044
spec 112 17 4018
mp 4039 4045 4046
= 1581 6
imp 4048 89
all 4049
imp 4050 89
imp 2524 89
imp 4051 4052
spec 3822 17 4018
spec 4053 1 4054
mp 4007 4055 4018
refl 0
law 4057
subst 206 0 17 4018 4058
mp 1714 4056 4059
intro 4060
mp 4035 4047 4061
mp 523 4033 4062
refl 51
law 4064
subst 753 51 17 4018 4065
mp 3369 4018 4066
intro 4067
mp 4027 4063 4068
mp 1567 4018 4069
imp 1359 89
spec 3824 1 4018
+ 17 51
= 59 4073
imp 4074 89
all 4075
imp 4076 89
= 70 150
imp 4078 89
all 4079
imp 4080 89
imp 4081 1638
imp 1660 4082
spec 1763 1 4018
spec 1762 5 4084
spec 4083 51 4085
imp 3693 89
imp 3977 4087
imp 4088 89
imp 4089 89
imp 780 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 1638
spec 4001 1 4018
spec 4000 17 4100
spec 4043 1 4044
spec 112 1 4018
mp 112 4102 4103
= 1581 183
imp 4105 89
all 4106
imp 4107 89
= 1784 6
imp 4109 89
all 4110
imp 4111 89
= 142 0
imp 4113 89
imp 4112 4114
spec 3822 127 4018
spec 4115 5 4116
mp 4108 4117 4018
= 48 142
imp 4119 89
all 4120
imp 4121 89
spec 1647 127 4018
subst 398 1 0 4018 4018
mp 4122 4123 4124
mp 2524 4118 4125
intro 4126
subst 206 0 1 4018 4058
mp 206 4127 4128
intro 4129
mp 4041 4104 4130
mp 259 4101 4131
spec 282 1 4018
spec 281 17 4133
= 142 1
+ 51 17
= 1 313
= 313 1
+ 1 127
= 128 4139
spec 15 17 4018
spec 4140 51 4141
+ 127 51
= 1 4143
= 4143 1
+ 17 0
s 4146
+ 127 0
s 4148
= 4149 208
add0 17
law 4151
refl 4147
law 4153
subst 4150 4146 17 4152 4154
addS 17 0
law 4156
subst 4145 4147 183 4155 4157
refl 4073
law 4159
subst 4144 4073 183 4158 4160
subst 4138 4073 4136 4142 4161
refl 183
law 4163
subst 4137 183 4136 4162 4164
+ 51 127
= 1 4166
= 4136 127
imp 389 4168
= 143 51
imp 4170 89
all 4171
imp 4172 89
imp 4173 1714
imp 4174 89
imp 4169 4175
mp 4169 4018 4018
intro 4177
intro 4178
mp 4176 4018 4179
intro 4180
dne 4181
= 0 127
imp 4183 89
= 2 142
imp 4185 89
all 4186
imp 4187 89
spec 4043 127 4044
spec 112 127 4018
mp 4188 4189 4190
subst 206 0 127 4018 4058
mp 2524 4118 4192
intro 4193
mp 4184 4191 4194
mp 389 4182 4195
refl 4136
law 4197
subst 4167 4136 127 4196 4198
subst 4135 4136 183 4165 4199
spec 225 1 4018
spec 224 127 4201
spec 1641 1 4018
spec 1640 127 4203
mp 527 4204 4018
mp 4052 4205 4118
mp 393 4202 4206
mp 1359 4018 4018
intro 4208
mp 4071 4207 4209
subst 201 127 183 4200 4210
mp 317 4134 4211
mp 294 4132 4212
spec 4099 5 4213
mp 3923 4214 4018
mp 298 4086 4215
+ 5 51
= 183 1
= 1 4073
= 25 42
spec 15 5 4018
spec 4220 51 4221
refl 4217
law 4223
subst 4219 4217 3785 4222 4224
= 4073 1
+ 5 0
s 4227
= 4147 208
add0 5
law 4230
refl 4228
law 4232
subst 4229 4227 5 4231 4233
addS 5 0
law 4235
subst 4226 4228 6 4234 4236
subst 4219 4217 6 4237 4224
subst 4218 4217 3785 4222 4238
subst 4218 3785 4217 4225 4239
= 70 394
imp 4241 89
all 4242
imp 4243 89
= 1784 5
imp 4245 89
all 4246
imp 4247 89
imp 4248 1638
imp 4244 4249
spec 2557 1 4018
spec 2556 127 4251
spec 4250 6 4252
mp 527 4253 4018
mp 4108 4254 4018
subst 1638 6 4217 4240 4255
mp 4077 4216 4256
mp 2118 4072 4257
mp 753 4018 4258
intro 4259
dne 4260
mp 1359 4018 4261
intro 4262
mp 4071 4263 4209
intro 4264
dne 4265
intro 4266
intro 4267
gen 4268
mp 2213 4070 4269
intro 4270
intro 4271
intro 4272
intro 4273
intro 4274
gen 4275
gen 4276
gen 4277
mp 4014 4025 4278
intro 4279
imp 4098 89
all 4281
spec 3906 17 4018
= 1581 17
imp 4284 89
all 4285
imp 4286 89
= 1581 5
imp 4288 89
all 4289
imp 4290 89
= 1784 17
imp 4292 89
all 4293
imp 4294 89
imp 1638 4248
imp 4295 4296
= 3173 17
imp 4298 89
all 4299
imp 4300 89
= 3173 5
imp 4302 89
all 4303
imp 4304 89
imp 1638 4305
imp 4301 4306
all 4307
spec 2557 127 4018
spec 4308 1 4309
spec 4297 5 4310
= 246 394
imp 4312 89
all 4313
imp 4314 89
= 184 808
imp 4316 89
all 4317
imp 4318 89
imp 4319 1407
all 4320
all 4321
imp 3619 89
imp 4322 4323
imp 4324 89
imp 4325 89
imp 780 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 4248
imp 4315 4335
spec 3910 127 4018
spec 4336 1 4337
mp 389 4338 4018
mp 4098 4339 4018
mp 4291 4311 4340
imp 3574 89
imp 4322 4342
imp 4343 89
imp 4344 89
imp 780 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 4099
= 184 947
imp 4355 89
all 4356
imp 4357 89
imp 4358 1407
all 4359
all 4360
* 3348 5
s 4362
= 592 4363
imp 4364 89
all 4365
imp 4366 89
* 1 4363
+ 4368 142
= 17 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 4367 4374
imp 4375 89
imp 4376 89
imp 4361 4377
imp 4378 89
imp 4379 89
imp 780 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4334 1638
imp 4388 4389
all 4390
+ 394 1
= 4392 5
imp 4393 89
all 4394
imp 4395 89
= 184 914
imp 4397 89
all 4398
imp 4399 89
imp 4400 1407
all 4401
all 4402
* 3694 5
s 4404
= 592 4405
imp 4406 89
all 4407
imp 4408 89
* 1 4405
+ 4410 142
= 17 4411
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
imp 4409 4416
imp 4417 89
imp 4418 89
imp 4403 4419
imp 4420 89
imp 4421 89
imp 780 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 3990
all 4431
all 4432
imp 4396 4433
spec 3995 127 4018
spec 4434 17 4435
mp 147 4436 4018
spec 4391 1 4437
spec 4354 5 4438
mp 4098 4439 4018
mp 3923 4440 4018
mp 298 4341 4441
mp 4287 4018 4442
intro 4443
gen 4444
mp 4282 4283 4445
intro 4446
dne 4447
intro 4448
gen 4449
intro 4450
intro 4451
gen 4452
gen 4453
mp 4002 4280 4454
intro 4455
+ 808 394
= 184 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 1407
all 4462
all 4463
+ 549 127
s 4465
* 4466 5
s 4467
= 592 4468
imp 4469 89
all 4470
imp 4471 89
* 1 4468
+ 4473 142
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
imp 780 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
+ 947 542
= 184 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 1407
all 4499
all 4500
+ 720 142
s 4502
* 4503 5
s 4504
= 695 4505
imp 4506 89
all 4507
imp 4508 89
* 1 4505
+ 4510 127
= 17 4511
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 4509 4516
imp 4517 89
imp 4518 89
imp 4501 4519
imp 4520 89
imp 4521 89
imp 780 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 4291
+ 914 542
= 184 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 1407
all 4537
all 4538
+ 808 142
s 4540
* 4541 5
s 4542
= 695 4543
imp 4544 89
all 4545
imp 4546 89
* 1 4543
+ 4548 127
= 17 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 4547 4554
imp 4555 89
imp 4556 89
imp 4539 4557
imp 4558 89
imp 4559 89
imp 780 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 4248
all 4569
imp 3513 89
imp 4322 4571
imp 4572 89
imp 4573 89
imp 780 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
= 695 4363
imp 4583 89
all 4584
imp 4585 89
+ 4368 127
= 17 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 4586 4592
imp 4593 89
imp 4594 89
imp 4361 4595
imp 4596 89
imp 4597 89
imp 780 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
+ 929 542
= 184 4607
imp 4608 89
all 4609
imp 4610 89
imp 4611 1407
all 4612
all 4613
+ 947 142
s 4615
* 4616 5
s 4617
= 695 4618
imp 4619 89
all 4620
imp 4621 89
* 1 4618
+ 4623 127
= 17 4624
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
imp 4622 4629
imp 4630 89
imp 4631 89
imp 4614 4632
imp 4633 89
imp 4634 89
imp 780 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 1759
all 4644
all 4645
imp 4606 4646
spec 3969 142 4018
spec 4647 17 4648
mp 4582 4649 4018
spec 4570 1 4650
spec 4531 5 4651
imp 541 1407
all 4653
all 4654
* 313 5
s 4656
= 1345 4657
imp 4658 89
all 4659
imp 4660 89
* 1 4657
+ 4662 394
= 17 4663
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 4661 4668
imp 4669 89
imp 4670 89
imp 4655 4671
imp 4672 89
imp 4673 89
imp 780 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
= 1 505
refl 143
law 4684
subst 4683 143 127 4018 4685
subst 4682 127 143 4686 4018
mp 4493 4652 4687
mp 272 4018 4688
intro 4689
gen 4690
mp 146 4018 4691
intro 4692
dne 4693
intro 4694
intro 4695
gen 4696
gen 4697
intro 4698
gen 4699
gen 4700
mp 3996 4456 4701
intro 4702
+ 720 1069
= 184 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 1407
all 4709
all 4710
+ 542 591
s 4712
* 4713 5
s 4714
= 695 4715
imp 4716 89
all 4717
imp 4718 89
* 1 4715
+ 4720 127
= 17 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 4719 4726
imp 4727 89
imp 4728 89
imp 4711 4729
imp 4730 89
imp 4731 89
imp 780 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 1759
all 4741
imp 3966 4742
all 4743
+ 549 0
= 184 4745
imp 4746 89
all 4747
imp 4748 89
imp 4749 1407
all 4750
all 4751
+ 394 0
s 4753
* 4754 5
s 4755
= 695 4756
imp 4757 89
all 4758
imp 4759 89
* 1 4756
+ 4761 127
= 17 4762
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
imp 4760 4767
imp 4768 89
imp 4769 89
imp 4752 4770
imp 4771 89
imp 4772 89
imp 780 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 1638
all 4782
ind 3966
imp 1920 1759
spec 2106 5 4018
spec 4785 1 4786
= 1345 1214
imp 4788 89
all 4789
imp 4790 89
+ 1219 394
= 17 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4791 4797
imp 4798 89
imp 4799 89
imp 3977 4800
imp 4801 89
imp 4802 89
imp 780 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4098 1920
imp 4811 4812
imp 4334 119
imp 4353 4814
all 4815
spec 3926 17 4018
spec 4816 5 4817
spec 4813 1 4818
mp 3923 4819 4018
= 592 4657
imp 4821 89
all 4822
imp 4823 89
+ 4662 142
= 17 4825
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
imp 4824 4830
imp 4831 89
imp 4832 89
imp 4655 4833
imp 4834 89
imp 4835 89
imp 780 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
subst 4844 4146 17 4152 4018
mp 1453 4820 4845
mp 119 4787 4846
intro 4847
gen 4848
mp 4783 4784 4849
+ 808 549
= 184 4851
imp 4852 89
all 4853
imp 4854 89
imp 4855 1407
all 4856
all 4857
+ 549 394
s 4859
* 4860 5
s 4861
= 695 4862
imp 4863 89
all 4864
imp 4865 89
* 1 4862
+ 4867 127
= 17 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 4866 4873
imp 4874 89
imp 4875 89
imp 4858 4876
imp 4877 89
imp 4878 89
imp 780 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
s 148
* 4888 1
= 5 4889
imp 4890 89
imp 4887 4891
imp 4892 89
imp 4893 89
all 4894
s 3928
= 184 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 1407
all 4901
all 4902
s 3937
* 4904 5
s 4905
= 695 4906
imp 4907 89
all 4908
imp 4909 89
* 1 4906
+ 4911 127
= 17 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4910 4917
imp 4918 89
imp 4919 89
imp 4903 4920
imp 4921 89
imp 4922 89
imp 780 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
s 4851
= 184 4932
imp 4933 89
all 4934
imp 4935 89
imp 4936 1407
all 4937
all 4938
s 4860
* 4940 5
s 4941
= 695 4942
imp 4943 89
all 4944
imp 4945 89
* 1 4942
+ 4947 127
= 17 4948
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
imp 4946 4953
imp 4954 89
imp 4955 89
imp 4939 4956
imp 4957 89
imp 4958 89
imp 780 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
+ 947 720
= 184 4968
imp 4969 89
all 4970
imp 4971 89
imp 4972 1407
all 4973
all 4974
* 4896 5
s 4976
= 695 4977
imp 4978 89
all 4979
imp 4980 89
* 1 4977
+ 4982 127
= 17 4983
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 4981 4988
imp 4989 89
imp 4990 89
imp 4975 4991
imp 4992 89
imp 4993 89
imp 780 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
+ 394 127
s 5003
* 5004 1
= 5 5005
imp 5006 89
imp 5002 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 4967 5012
spec 1463 150 4018
spec 5013 1 5014
+ 127 6
s 150
+ 142 183
= 5018 1
+ 51 2191
= 1 4888
= 4888 1
+ 2191 51
+ 2143 51
= 5024 1
+ 5 4166
+ 17 246
+ 51 25
= 5027 5028
+ 127 8
+ 5 128
= 5030 5031
all 5032
spec 34 5 4018
spec 5033 51 5034
spec 5029 127 5035
+ 5 4143
+ 142 51
+ 17 5038
= 5039 25
+ 1 142
= 143 5041
spec 15 127 4018
spec 5042 51 5043
refl 5037
law 5045
subst 5040 4143 4166 5044 5046
+ 2143 1
+ 17 143
= 5048 5049
= 174 5030
all 5051
spec 23 5 4018
spec 5052 127 5053
spec 5050 51 5054
subst 5025 5037 5026 5047 5055
subst 5025 5026 5020 5036 5056
s 2191
= 1 5024
+ 2191 0
s 5060
+ 2143 0
s 5062
= 5063 208
add0 2191
law 5065
refl 5061
law 5067
subst 5064 5060 2191 5066 5068
addS 2191 0
law 5070
subst 5025 5061 5058 5069 5071
refl 5023
law 5073
subst 5059 5023 5058 5072 5074
= 4888 208
spec 5042 5 5043
refl 5017
law 5078
subst 5076 150 2191 5077 5079
subst 5022 5058 5023 5075 5080
subst 5022 5023 5020 5057 5081
subst 5021 5017 5020 5082 5079
+ 127 3785
+ 142 4136
= 5085 1
+ 51 150
+ 51 148
= 5088 246
refl 5087
law 5090
subst 5089 150 2191 5077 5091
+ 142 246
+ 51 143
= 5093 5094
+ 394 8
+ 5 4392
= 5096 5097
all 5098
spec 34 127 4018
spec 5099 51 5100
spec 5095 5 5101
subst 5086 5087 5020 5092 5102
= 5018 143
refl 5016
law 5105
subst 5104 6 3785 4239 5106
subst 5019 5084 5020 5103 5107
subst 5019 5020 5017 5083 5108
subst 4844 5016 5017 5109 4018
mp 4931 5015 5110
refl 5
law 5112
subst 843 5 4889 4018 5113
* 1 4888
* 5 5004
= 5116 1
* 1 17
* 1 142
+ 5118 5119
+ 1 5120
* 5004 5
= 1 5122
= 5122 1
+ 51 2143
* 5125 1
+ 127 394
+ 51 5127
* 5128 5
= 5129 1
* 2143 1
+ 55 5131
* 5127 5
+ 766 5133
= 5134 1
+ 1 5131
+ 5 5133
= 5137 8
= 5133 1
+ 70 1581
+ 163 1782
= 5141 1
+ 5118 1581
* 5 127
+ 5144 1782
+ 5144 1
= 5145 5146
* 1 394
= 1784 5148
spec 66 142 4018
spec 5149 1 5150
refl 5143
law 5152
subst 5147 1581 5119 5151 5153
+ 1 1782
= 5141 5155
* 1 127
= 268 5157
spec 66 17 4018
spec 5158 1 5159
refl 5140
law 5161
subst 5156 70 5118 5160 5162
subst 5142 5143 5120 5154 5163
* 5127 1
+ 268 1784
= 5165 5166
+ 142 5
* 5168 1
+ 1581 59
= 5169 5170
all 5171
spec 80 17 4018
spec 5172 142 5173
spec 5167 1 5174
subst 5139 5140 5120 5164 5175
refl 5136
law 5177
subst 5138 5131 5120 5176 5178
+ 1 5133
= 5134 5180
spec 56 1 4018
refl 5132
law 5183
subst 5181 55 1 5182 5184
subst 5135 5136 5121 5179 5185
* 5128 1
+ 55 5165
= 5187 5188
* 3785 1
+ 55 59
= 5190 5191
all 5192
spec 80 51 4018
spec 5193 2143 5194
spec 5189 1 5195
subst 5130 5132 5121 5186 5196
= 5122 64
= 5004 1
+ 5127 51
= 5200 1
+ 51 142
+ 17 5202
+ 127 246
+ 51 128
= 5204 5205
+ 142 8
+ 5 143
= 5207 5208
all 5209
spec 34 17 4018
spec 5210 51 5211
spec 5206 142 5212
+ 394 51
+ 127 5214
= 5215 128
+ 1 394
= 4392 5217
spec 15 142 4018
spec 5218 51 5219
refl 5039
law 5221
subst 5216 5038 5202 5220 5222
+ 5127 1
+ 127 4392
= 5224 5225
+ 5168 1
= 5227 5207
all 5228
spec 23 17 4018
spec 5229 142 5230
spec 5226 51 5231
subst 5201 5039 5203 5223 5232
subst 5201 5203 5125 5213 5233
s 2143
= 1 5200
+ 5127 0
s 5237
= 5238 208
add0 2143
law 5240
refl 5063
law 5242
subst 5239 5062 2143 5241 5243
addS 2143 0
law 5245
subst 5201 5063 5235 5244 5246
refl 5024
law 5248
subst 5236 5024 5235 5247 5249
= 5004 208
spec 5218 17 5219
refl 4888
law 5253
subst 5251 148 2143 5252 5254
subst 5199 5235 5024 5250 5255
subst 5199 5024 5125 5234 5256
refl 4889
law 5258
subst 5198 4888 5125 5257 5259
subst 5124 5126 5121 5197 5260
subst 5123 4889 5121 5261 5259
* 1 5125
* 5 5128
= 5264 1
* 1 2143
+ 52 5266
* 5 51
* 5 5127
+ 5268 5269
= 5270 1
+ 1 5266
+ 5 5269
= 5273 8
* 5 128
+ 5144 59
= 5275 5276
spec 74 1 4018
spec 73 17 5278
spec 5277 142 5279
refl 5272
law 5281
subst 5274 5266 5120 5280 5282
+ 1 5269
= 5270 5284
spec 53 1 4018
refl 5267
law 5287
subst 5285 52 1 5286 5288
subst 5271 5272 5121 5283 5289
* 5 246
+ 5268 59
= 5291 5292
spec 73 51 5278
spec 5293 2143 5294
subst 5265 5267 5121 5290 5295
= 5116 59
refl 5115
law 5298
subst 5297 4888 5125 5257 5299
subst 5117 5263 5121 5296 5300
subst 5117 5121 4889 5262 5301
= 1784 69
imp 5303 89
all 5304
imp 5305 89
imp 4295 5306
= 3173 69
imp 5308 89
all 5309
imp 5310 89
imp 4301 5311
all 5312
spec 279 127 4018
spec 5313 1 5314
spec 5307 4888 5315
imp 5002 4248
spec 5317 1 4018
mp 4887 5318 4018
mp 4291 5316 5319
subst 4248 5115 4889 5302 5320
subst 4248 4889 5 5114 5321
intro 5322
mp 4890 4018 4018
intro 5324
intro 5325
mp 4892 4018 5326
intro 5327
dne 5328
mp 4890 5323 5329
intro 5330
mp 4887 4018 4018
intro 5332
intro 5333
mp 4892 4018 5334
intro 5335
dne 5336
mp 4887 5331 5337
intro 5338
mp 4893 5339 4018
mp 4287 4018 5340
intro 5341
gen 5342
mp 4895 5111 5343
intro 5344
dne 5345
intro 5346
gen 5347
intro 5348
gen 5349
mp 4744 4850 5350
intro 5351
gen 5352
gen 5353
mp 3970 4703 5354
intro 5355
= 184 3264
imp 5357 89
all 5358
imp 5359 89
imp 5360 1407
all 5361
all 5362
imp 2386 89
imp 5363 5364
imp 5365 89
imp 5366 89
imp 780 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
= 695 1055
imp 5376 89
all 5377
imp 5378 89
+ 1060 127
= 17 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 5379 5385
imp 5386 89
imp 5387 89
imp 5363 5388
imp 5389 89
imp 5390 89
imp 780 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 119
imp 5375 5400
all 5401
all 5402
imp 3926 5403
all 5404
= 592 767
imp 5406 89
all 5407
imp 5408 89
+ 772 142
= 17 5410
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
imp 5409 5415
imp 5416 89
imp 5417 89
imp 1620 5418
imp 5419 89
imp 5420 89
imp 780 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 1632 119
imp 5429 5430
all 5431
all 5432
ind 3926
spec 1633 1 4018
mp 1632 5435 4018
refl 1
law 5437
subst 755 1 51 5436 5438
spec 1633 5 4018
mp 5429 5440 4018
subst 1920 51 1 5439 5441
intro 5442
intro 5443
gen 5444
gen 5445
mp 5433 5434 5446
= 17 318
imp 5448 89
imp 4098 5449
imp 5450 89
imp 5451 89
all 5452
= 184 3348
imp 5454 89
all 5455
imp 5456 89
imp 5457 1407
all 5458
all 5459
* 3278 5
s 5461
= 695 5462
imp 5463 89
all 5464
imp 5465 89
* 1 5462
+ 5467 127
= 17 5468
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
imp 5466 5473
imp 5474 89
imp 5475 89
imp 5460 5476
imp 5477 89
imp 5478 89
imp 780 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
= 5 601
imp 5488 89
imp 4334 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5487 5494
spec 1463 17 4018
spec 5495 5 5496
mp 5375 5497 4018
= 17 601
imp 5499 89
imp 4334 5500
imp 5501 89
imp 5502 89
all 5503
= 592 5462
imp 5505 89
all 5506
imp 5507 89
+ 5467 142
= 17 5509
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 5508 5514
imp 5515 89
imp 5516 89
imp 5460 5517
imp 5518 89
imp 5519 89
imp 780 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
= 184 3694
imp 5529 89
all 5530
imp 5531 89
imp 5532 1407
all 5533
all 5534
* 3265 5
s 5536
= 695 5537
imp 5538 89
all 5539
imp 5540 89
* 1 5537
+ 5542 127
= 17 5543
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
imp 5541 5548
imp 5549 89
imp 5550 89
imp 5535 5551
imp 5552 89
imp 5553 89
imp 780 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
* 593 1
= 5 5563
imp 5564 89
imp 4606 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5562 5570
spec 1463 127 4018
spec 5571 5 5572
mp 5528 5573 4018
= 127 17
* 593 17
= 5576 1
mp 5499 4018 4018
intro 5578
intro 5579
mp 5501 4018 5580
intro 5581
dne 5582
refl 17
law 5584
subst 1359 17 601 5583 5585
= 5576 5563
= 1345 4363
imp 5588 89
all 5589
imp 5590 89
+ 4368 394
= 17 5592
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
imp 5591 5597
imp 5598 89
imp 5599 89
imp 4361 5600
imp 5601 89
imp 5602 89
imp 780 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 4606 1920
imp 5611 5612
= 695 4405
imp 5614 89
all 5615
imp 5616 89
+ 4410 127
= 17 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 5617 5623
imp 5624 89
imp 5625 89
imp 4403 5626
imp 5627 89
imp 5628 89
imp 780 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 119
imp 4430 5638
all 5639
spec 5640 5 4018
spec 5613 1 5641
= 127 598
imp 5643 89
imp 4353 5644
mp 4353 4018 4018
intro 5646
intro 5647
mp 5645 4018 5648
intro 5649
dne 5650
mp 4353 5642 5651
mp 4334 4018 4018
intro 5653
intro 5654
mp 5501 4018 5655
intro 5656
dne 5657
mp 4334 5652 5658
refl 598
law 5660
subst 5587 5 1 5659 5661
subst 5577 601 17 5586 5662
mp 5643 4018 4018
intro 5664
intro 5665
mp 5645 4018 5666
intro 5667
dne 5668
subst 4135 598 17 5663 5669
mp 5575 4018 5670
intro 5671
gen 5672
mp 5504 5574 5673
intro 5674
dne 5675
mp 37 4018 5676
intro 5677
gen 5678
mp 5453 5498 5679
intro 5680
dne 5681
intro 5682
intro 5683
gen 5684
gen 5685
intro 5686
gen 5687
mp 5405 5447 5688
mp 3927 5356 5689
intro 5690
= 17 208
imp 5692 89
all 5693
spec 367 5 4018
mp 255 5695 4018
= 17 58
imp 5697 89
imp 3810 5698
imp 5699 89
imp 5700 89
all 5701
= 184 593
imp 5703 89
all 5704
imp 5705 89
imp 5706 1407
all 5707
all 5708
* 851 5
s 5710
= 592 5711
imp 5712 89
all 5713
imp 5714 89
* 1 5711
+ 5716 142
= 17 5717
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
imp 5715 5722
imp 5723 89
imp 5724 89
imp 5709 5725
imp 5726 89
imp 5727 89
imp 780 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
spec 1463 1 4018
spec 1462 5 5737
subst 4682 17 208 4018 4018
mp 5736 5738 5739
spec 1838 1 4018
= 1579 1
subst 1359 17 58 4018 5585
= 1579 64
refl 268
law 5745
subst 5744 127 6 4018 5746
subst 5742 58 17 5743 5747
mp 269 5741 5748
intro 5749
intro 5750
mp 5697 4018 4018
intro 5752
intro 5753
mp 5699 4018 5754
intro 5755
dne 5756
mp 5697 5751 5757
intro 5758
mp 3810 4018 4018
intro 5760
intro 5761
mp 5699 4018 5762
intro 5763
dne 5764
mp 3810 5759 5765
intro 5766
mp 5700 5767 4018
mp 1840 4018 5768
intro 5769
gen 5770
mp 5702 5740 5771
intro 5772
dne 5773
mp 272 4018 5774
intro 5775
gen 5776
mp 5694 5696 5777
intro 5778
dne 5779
intro 5780
intro 5781
gen 5782
gen 5783
mp 3911 5691 5784
intro 5785
imp 1422 89
all 5787
imp 5788 89
imp 3906 5789
all 5790
imp 1632 89
all 5792
imp 5793 89
ind 3906
spec 5792 51 4018
mp 3837 5796 4018
intro 5797
mp 5794 5795 5798
imp 5399 89
all 5800
imp 5801 89
spec 5800 58 4018
* 593 127
s 5804
+ 5805 1
= 5806 1055
imp 5807 89
all 5808
imp 5809 89
+ 1060 5804
= 17 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
imp 5810 5816
imp 5817 89
imp 5818 89
imp 5363 5819
imp 5820 89
imp 5821 89
imp 780 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 1453 5830
spec 3902 5 4018
spec 5831 1 5832
mp 3810 5833 4018
mp 3900 5803 5834
intro 5835
mp 5802 4018 5836
intro 5837
gen 5838
mp 3905 4018 5839
intro 5840
dne 5841
intro 5842
gen 5843
mp 5791 5799 5844
mp 3907 5786 5845
intro 5846
* 593 142
s 5848
+ 5849 1
= 5850 1055
imp 5851 89
all 5852
imp 5853 89
+ 1060 5848
= 17 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 5854 5860
imp 5861 89
imp 5862 89
imp 5363 5863
imp 5864 89
imp 5865 89
imp 780 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
* 1069 394
s 5875
+ 5876 1
= 5877 5462
imp 5878 89
all 5879
imp 5880 89
+ 5467 5875
= 17 5882
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 5881 5887
imp 5888 89
imp 5889 89
imp 5460 5890
imp 5891 89
imp 5892 89
imp 780 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
= 7 411
imp 5902 89
all 5903
imp 5904 89
* 1 411
+ 5906 5
= 542 5907
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
imp 5905 5912
imp 5913 89
imp 5914 355
imp 5457 5915
all 5916
all 5917
imp 5918 89
imp 5889 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 558 355
imp 5532 5927
all 5928
all 5929
imp 5930 89
imp 5550 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
* 313 17
= 808 722
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 719 5945
imp 5946 89
imp 5947 355
imp 713 5948
all 5949
all 5950
imp 5951 89
imp 709 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
all 5960
all 5961
spec 745 5 4018
spec 5962 1 5963
spec 743 313 5964
spec 5939 5940 5965
* 3264 542
s 5967
+ 5968 1
= 5969 5537
imp 5970 89
all 5971
imp 5972 89
+ 5542 5967
= 17 5974
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
imp 5973 5979
imp 5980 89
imp 5981 89
imp 5535 5982
imp 5983 89
imp 5984 89
imp 780 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
= 184 2829
imp 5994 89
all 5995
imp 5996 89
imp 5997 1407
all 5998
all 5999
* 3348 549
s 6001
+ 6002 1
s 3348
* 6004 5
s 6005
= 6003 6006
imp 6007 89
all 6008
imp 6009 89
* 1 6006
+ 6011 6001
= 17 6012
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
imp 6010 6017
imp 6018 89
imp 6019 89
imp 6000 6020
imp 6021 89
imp 6022 89
imp 780 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
= 127 773
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
imp 771 6036
imp 6037 89
= 394 348
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
imp 337 6043
imp 6044 89
= 394 1399
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
imp 1397 6050
imp 6051 89
imp 6045 6052
imp 5532 6053
all 6054
all 6055
= 127 5974
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
imp 5973 6061
imp 6062 89
imp 6063 89
imp 6056 6064
imp 6065 89
imp 6066 89
imp 6038 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
spec 6029 5 4018
spec 6070 1 4018
* 51 127
s 6075
= 748 6076
imp 6077 89
all 6078
imp 6079 89
* 1 6076
+ 6081 51
= 142 6082
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 6080 6087
imp 6088 89
= 246 1069
imp 6090 89
all 6091
imp 6092 89
= 246 3264
imp 6094 89
all 6095
imp 6096 89
* 51 142
s 6098
= 7 6099
imp 6100 89
all 6101
imp 6102 89
* 1 6099
+ 6104 5
= 394 6105
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
imp 6103 6110
imp 6111 89
* 51 17
s 6113
= 7 6114
imp 6115 89
all 6116
imp 6117 89
* 1 6114
+ 6119 5
= 127 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6118 6125
imp 6126 89
imp 6112 6127
imp 6097 6128
spec 5917 0 4018
spec 6129 51 6130
spec 250 394 4018
mp 6093 6131 6132
mp 6089 6133 4018
mp 780 4018 6134
= 5 549
imp 6136 89
* 1391 394
s 6138
= 1390 6139
imp 6140 89
all 6141
imp 6142 89
* 1 6139
+ 6144 1388
= 542 6145
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
imp 6143 6150
imp 6151 89
= 2234 3348
imp 6153 89
all 6154
imp 6155 89
= 2328 3694
imp 6157 89
all 6158
imp 6159 89
* 851 542
s 6161
= 7 6162
imp 6163 89
all 6164
imp 6165 89
* 1 6162
+ 6167 5
= 549 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6166 6173
imp 6174 89
= 7 853
imp 6176 89
all 6177
imp 6178 89
+ 858 5
= 394 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6179 6185
imp 6186 89
imp 6175 6187
imp 6160 6188
imp 729 5914
imp 5997 6190
all 6191
spec 6192 6 4018
spec 6189 58 6193
= 695 5
imp 6195 89
all 6196
imp 6197 89
= 2328 6
imp 6199 89
all 6200
imp 6201 89
imp 6198 6202
spec 190 6 4018
spec 6203 549 6204
mp 3974 6205 4018
mp 6156 6194 6206
= 695 808
imp 6208 89
all 6209
imp 6210 89
* 313 542
s 6212
= 7 6213
imp 6214 89
all 6215
imp 6216 89
* 1 6213
+ 6218 5
= 549 6219
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 6217 6224
imp 6225 89
+ 4657 1
= 6227 6162
imp 6228 89
all 6229
imp 6230 89
+ 6167 4656
= 549 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 6231 6237
imp 6238 89
imp 6226 6239
imp 6211 6240
* 1391 549
s 6242
= 1390 6243
imp 6244 89
all 6245
imp 6246 89
* 1 6243
+ 6248 1388
= 720 6249
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 6247 6254
imp 6255 89
imp 729 6256
imp 4358 6257
all 6258
spec 6259 5 4018
spec 6241 1 6260
mp 3974 6261 4018
all 6192
s 914
= 184 6264
imp 6265 89
all 6266
imp 6267 89
imp 6268 3853
all 6269
all 6270
= 695 3694
imp 6272 89
all 6273
imp 6274 89
imp 654 6226
imp 6275 6276
imp 6271 6277
s 929
= 184 6279
imp 6280 89
all 6281
imp 6282 89
* 183 808
s 6284
= 7 6285
imp 6286 89
all 6287
imp 6288 89
* 1 6285
+ 6290 5
= 947 6291
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 6289 6296
imp 6297 89
imp 6298 729
imp 6283 6299
all 6300
all 6301
imp 5914 729
imp 5997 6303
imp 6302 6304
all 6305
* 183 947
s 6307
= 7 6308
imp 6309 89
all 6310
imp 6311 89
* 1 6308
+ 6313 5
= 914 6314
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 6312 6319
imp 6320 89
imp 6321 3852
imp 541 6322
all 6323
all 6324
imp 558 3852
imp 2204 6326
imp 6325 6327
all 6328
all 6329
* 183 914
s 6331
= 7 6332
imp 6333 89
all 6334
imp 6335 89
* 1 6332
+ 6337 5
= 929 6338
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
imp 6336 6343
imp 6344 89
= 947 551
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
imp 548 6350
imp 6351 89
imp 6345 6352
imp 541 6353
all 6354
all 6355
= 720 673
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 671 6361
imp 6362 89
imp 6363 6298
imp 2204 6364
imp 6356 6365
all 6366
all 6367
all 6368
* 183 929
s 6370
= 7 6371
imp 6372 89
all 6373
imp 6374 89
* 1 6371
+ 6376 5
= 1242 6377
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
imp 6375 6382
imp 6383 89
imp 6384 558
imp 541 6385
all 6386
all 6387
imp 3863 6321
imp 2204 6389
imp 6388 6390
all 6391
all 6392
all 6393
all 6394
= 3421 3845
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
imp 3843 6400
imp 6401 89
imp 6402 558
imp 541 6403
all 6404
all 6405
= 929 551
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 548 6411
imp 6412 89
imp 3863 6413
imp 2204 6414
imp 6406 6415
all 6416
all 6417
all 6418
all 6419
all 6420
spec 3872 394 4018
spec 6421 142 6422
spec 6395 127 6423
spec 6369 17 6424
spec 6330 3264 6425
spec 6306 5 6426
spec 6278 1 6427
mp 6263 6428 4018
mp 5457 6429 4018
mp 355 6430 4018
mp 5914 6262 6431
mp 6152 6207 6432
intro 6433
= 25 720
imp 6435 89
all 6436
imp 6437 89
imp 1921 6198
imp 136 6439
spec 225 5 4018
spec 6440 549 6441
= 695 6
imp 6443 89
all 6444
imp 6445 89
imp 6446 136
spec 282 5 4018
spec 6447 549 6448
mp 5457 6449 4018
mp 6438 6442 6450
mp 6137 6451 4018
mp 3974 6434 6452
mp 1406 4018 6453
intro 6454
* 6 17
s 6456
+ 6457 1
* 798 142
s 6459
= 6458 6460
imp 6461 89
all 6462
imp 6463 89
* 1 6460
+ 6465 6456
= 394 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 6464 6471
imp 6472 89
subst 843 5 549 4018 5113
+ 4405 1
s 3694
* 6476 142
s 6477
= 6475 6478
imp 6479 89
all 6480
imp 6481 89
* 1 6478
+ 6483 4404
= 394 6484
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 6482 6489
imp 6490 89
* 3348 127
s 6492
= 7 6493
imp 6494 89
all 6495
imp 6496 89
* 1 6493
+ 6498 5
= 142 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 6497 6504
imp 6505 89
+ 3264 1
= 6507 6493
imp 6508 89
all 6509
imp 6510 89
+ 6498 549
= 142 6512
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
imp 6511 6517
imp 6518 89
+ 3348 1
* 3694 142
s 6521
= 6520 6522
imp 6523 89
all 6524
imp 6525 89
* 1 6522
+ 6527 720
= 394 6528
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
imp 6526 6533
imp 6534 89
= 7 6522
imp 6536 89
all 6537
imp 6538 89
+ 6527 5
= 394 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 6539 6545
imp 6546 89
= 549 1
imp 6547 6548
imp 6535 6549
* 2829 394
s 6551
= 184 6552
imp 6553 89
all 6554
imp 6555 89
* 1 6552
+ 6557 17
= 542 6558
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 6556 6563
imp 6564 89
= 7 6552
imp 6566 89
all 6567
imp 6568 89
+ 6557 5
= 542 6570
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 6569 6575
imp 6576 89
imp 6577 119
imp 6565 6578
all 6579
= 184 6213
imp 6581 89
all 6582
imp 6583 89
+ 6218 17
= 549 6585
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
imp 6584 6590
imp 6591 89
imp 6226 119
imp 6592 6593
all 6594
all 6595
= 720 492
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 490 6601
imp 6602 89
= 720 647
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
imp 646 6608
imp 6609 89
imp 6610 119
imp 6603 6611
all 6612
all 6613
all 6614
spec 660 127 4018
spec 6615 17 6616
spec 6596 549 6617
spec 6580 542 6618
spec 6550 1 6619
* 3348 394
s 6621
= 6507 6622
imp 6623 89
all 6624
imp 6625 89
* 1 6622
+ 6627 549
= 542 6628
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 6626 6633
imp 6634 89
= 6520 3348
imp 6636 89
all 6637
imp 6638 89
+ 3694 1
= 6640 3694
imp 6641 89
all 6642
imp 6643 89
* 3694 542
s 6645
= 7 6646
imp 6647 89
all 6648
imp 6649 89
* 1 6646
+ 6651 5
= 549 6652
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
imp 6650 6657
imp 6658 89
imp 6659 6547
imp 6644 6660
spec 6192 549 4018
spec 6661 542 6662
spec 107 3264 4018
mp 6639 6663 6664
mp 6635 6665 4018
mp 6519 6620 6666
= 184 455
imp 6668 89
all 6669
imp 6670 89
* 1 455
+ 6672 17
= 394 6673
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
imp 6671 6678
imp 6679 89
subst 6680 5 549 4018 4018
mp 6506 6667 6681
subst 6491 542 1 6682 4018
subst 6473 549 5 6474 6683
mp 1406 4018 6684
intro 6685
mp 6137 6455 6686
intro 6687
dne 6688
intro 6689
intro 6690
gen 6691
gen 6692
mp 5460 4018 6693
mp 5889 6694 4018
intro 6695
mp 5892 6135 6696
intro 6697
mp 5895 6074 6698
intro 6699
mp 6072 6073 6700
intro 6701
intro 6702
mp 5918 4018 4018
intro 6704
intro 6705
mp 5920 4018 6706
intro 6707
dne 6708
mp 5918 6703 6709
intro 6710
mp 5889 4018 4018
intro 6712
intro 6713
mp 5920 4018 6714
intro 6715
dne 6716
mp 5889 6711 6717
intro 6718
mp 5921 6719 4018
mp 6031 4018 6720
intro 6721
gen 6722
mp 5923 4018 6723
intro 6724
dne 6725
mp 5993 4018 6726
intro 6727
gen 6728
mp 5926 5966 6729
intro 6730
dne 6731
intro 6732
mp 709 4018 4018
intro 6734
intro 6735
mp 3800 4018 6736
intro 6737
dne 6738
mp 709 6733 6739
intro 6740
mp 3798 4018 4018
intro 6742
intro 6743
mp 3800 4018 6744
intro 6745
dne 6746
mp 3798 6741 6747
intro 6748
mp 3801 4018 4018
intro 6750
intro 6751
mp 3803 4018 6752
intro 6753
dne 6754
mp 3801 6749 6755
intro 6756
mp 780 4018 4018
intro 6758
intro 6759
mp 3803 4018 6760
intro 6761
dne 6762
mp 780 6757 6763
intro 6764
mp 3804 6765 4018
mp 5901 4018 6766
intro 6767
gen 6768
mp 3806 4018 6769
intro 6770
dne 6771
mp 5874 4018 6772
intro 6773
gen 6774
mp 3809 4018 6775
intro 6776
dne 6777
intro 6778
gen 6779
gen 6780
mp 3903 5847 6781
intro 6782
* 313 549
s 6784
= 7 6785
imp 6786 89
all 6787
imp 6788 89
* 1 6785
+ 6790 5
= 720 6791
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 6789 6796
imp 6797 89
imp 6798 89
all 6799
imp 3852 89
all 6801
imp 6802 89
= 947 348
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
imp 337 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
all 6813
spec 365 542 4018
spec 6814 394 6815
spec 6803 5 6816
= 184 6785
imp 6818 89
all 6819
imp 6820 89
+ 6790 17
= 720 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6821 6827
imp 6828 89
* 591 720
s 6830
= 7 6831
imp 6832 89
all 6833
imp 6834 89
* 1 6831
+ 6836 5
= 808 6837
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 6835 6842
imp 6843 89
= 184 414
imp 6845 89
all 6846
imp 6847 89
* 1 414
+ 6849 17
= 542 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6848 6855
imp 6856 89
= 7 414
imp 6858 89
all 6859
imp 6860 89
+ 6849 5
= 542 6862
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 6861 6867
imp 6868 89
* 591 542
s 6870
= 184 6871
imp 6872 89
all 6873
imp 6874 89
* 1 6871
+ 6876 17
= 549 6877
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 6875 6882
imp 6883 89
= 7 6871
imp 6885 89
all 6886
imp 6887 89
+ 6876 5
= 549 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 6888 6894
imp 6895 89
imp 6896 119
imp 6884 6897
* 593 549
s 6899
= 184 6900
imp 6901 89
all 6902
imp 6903 89
* 1 6900
+ 6905 17
= 720 6906
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
imp 6904 6911
imp 6912 89
= 7 6900
imp 6914 89
all 6915
imp 6916 89
+ 6905 5
= 720 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 6917 6923
imp 6924 89
imp 6925 119
imp 6913 6926
all 6927
* 313 720
s 6929
= 184 6930
imp 6931 89
all 6932
imp 6933 89
* 1 6930
+ 6935 17
= 808 6936
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 6934 6941
imp 6942 89
= 7 6930
imp 6944 89
all 6945
imp 6946 89
+ 6935 5
= 808 6948
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
imp 6947 6953
imp 6954 89
imp 6955 119
imp 6943 6956
all 6957
all 6958
= 947 492
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 490 6964
imp 6965 89
= 947 647
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 646 6971
imp 6972 89
imp 6973 119
imp 6966 6974
all 6975
all 6976
all 6977
spec 660 394 4018
spec 6978 142 6979
spec 6959 17 6980
spec 6928 1 6981
spec 6898 5 6982
imp 6844 6896
imp 1030 6984
imp 713 6299
all 6986
spec 6987 17 4018
spec 6985 1 6988
mp 2352 6989 4018
mp 6798 6990 4018
mp 6869 6983 6991
mp 6857 6992 4018
subst 6844 1 5 6993 4018
mp 6829 4018 6994
intro 6995
gen 6996
mp 6800 6817 6997
intro 6998
dne 6999
intro 7000
intro 7001
intro 7002
gen 7003
gen 7004
gen 7005
gen 7006
gen 7007
gen 7008
gen 7009
mp 3873 6783 7010
intro 7011
= 51 773
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
imp 771 7017
imp 7018 89
= 51 348
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 337 7024
imp 7025 89
= 51 1399
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
imp 1397 7031
imp 7032 89
imp 7026 7033
imp 1617 7034
all 7035
all 7036
imp 7019 89
imp 7037 7038
imp 7039 89
imp 7040 89
imp 7019 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
spec 3835 51 4018
* 51 51
s 7048
= 748 7049
imp 7050 89
all 7051
imp 7052 89
* 1 7049
+ 7054 51
= 51 7055
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 7053 7060
imp 7061 89
* 183 51
s 7063
= 7 7064
imp 7065 89
all 7066
imp 7067 89
* 1 7064
+ 7069 5
= 51 7070
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 7068 7075
imp 7076 89
* 1391 51
s 7078
= 1390 7079
imp 7080 89
all 7081
imp 7082 89
* 1 7079
+ 7084 1388
= 51 7085
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
imp 7083 7090
imp 7091 89
imp 7077 7092
imp 1617 7093
all 7094
all 7095
imp 7062 89
imp 7096 7097
imp 7098 89
imp 7099 89
imp 7062 7100
imp 7101 89
spec 7044 51 4018
+ 747 0
= 7104 7049
spec 7051 0 4018
= 7104 1
+ 51 51
= 1 7049
= 7049 1
= 1 7108
= 7108 1
+ 51 0
s 7113
= 7114 208
add0 51
law 7116
refl 7114
law 7118
subst 7115 7113 51 7117 7119
addS 51 0
law 7121
subst 7112 7114 747 7120 7122
refl 7108
law 7124
subst 7111 7108 747 7123 7125
= 7049 208
spec 56 51 4018
refl 7049
law 7129
subst 7127 7048 51 7128 7130
subst 7110 747 7108 7126 7131
subst 7109 7049 7108 7132 7130
+ 7108 0
add0 7108
law 7135
+ 1 0
= 7104 7137
refl 7104
law 7139
subst 7138 747 7108 7126 7140
subst 7107 7134 7108 7136 7141
subst 7107 7108 7049 7133 7142
mp 7105 7106 7143
intro 7144
mp 7053 4018 7145
* 0 7049
+ 7147 51
= 51 7148
spec 7057 0 4018
= 1 7148
= 7148 1
+ 0 51
spec 3 51 4018
+ 1 51
= 7148 7155
= 7147 1
* 0 7108
spec 49 7108 4018
= 7147 48
refl 7147
law 7161
subst 7160 7049 7108 7132 7162
subst 7157 7158 0 7159 7163
refl 7148
law 7165
subst 7156 7147 0 7164 7166
subst 7152 7153 51 7154 7167
subst 7151 7148 51 7168 7166
mp 7149 7150 7169
intro 7170
mp 7059 7146 7171
intro 7172
mp 7062 4018 7173
= 184 17
imp 7175 89
all 7176
imp 7177 89
spec 196 5 4018
= 2 17
imp 7180 89
all 7181
imp 7182 89
= 695 0
imp 7184 89
all 7185
imp 7186 89
imp 112 6198
imp 7187 7188
= 592 17
imp 7190 89
all 7191
imp 7192 89
= 592 5
imp 7194 89
all 7195
imp 7196 89
imp 123 7197
imp 7193 7198
all 7199
spec 140 6 4018
spec 7200 0 7201
spec 7189 5 7202
mp 1617 7203 4018
spec 112 5 4018
mp 7183 7204 7205
mp 7178 7179 7206
intro 7207
dne 7208
intro 7209
intro 7210
gen 7211
gen 7212
mp 7096 4018 7213
mp 7062 7214 7173
intro 7215
mp 7099 7174 7216
intro 7217
mp 7102 7103 7218
intro 7219
mp 7046 7047 7220
intro 7221
mp 3837 7012 7222
intro 7223
spec 1651 1 4018
spec 1650 51 7225
mp 2118 7226 4018
spec 97 1 4018
mp 97 7227 7228
intro 7229
gen 7230
mp 3825 7224 7231
intro 7232
= 208 0
nz 1
law 7235
= 48 6
imp 7237 89
all 7238
imp 7239 89
spec 1647 208 4018
= 59 183
imp 7242 89
all 7243
imp 7244 89
subst 7245 5 0 4018 4018
mp 7240 7241 7246
mp 7234 7236 7247
intro 7248
intro 7249
gen 7250
gen 7251
mp 3823 7233 7252
intro 7253
spec 213 5 4018
spec 764 17 4018
mp 2216 7256 4018
= 127 1
= 208 51
subst 843 5 0 4018 5113
subst 7259 0 5 7260 4065
= 1 183
refl 6
law 7263
subst 7262 6 17 4018 7264
subst 7258 6 51 7261 7265
mp 3369 7257 7266
intro 7267
mp 2137 7255 7268
+ 142 1784
= 1793 7270
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 946 1271
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
imp 7282 843
imp 7282 89
imp 7284 753
imp 7285 89
imp 7283 7286
imp 7287 89
imp 7288 867
imp 7289 89
imp 7290 89
imp 499 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 1515 7299
all 7300
imp 7301 89
imp 3619 7302
imp 7303 89
imp 7304 89
imp 780 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
all 7314
= 592 929
imp 7316 89
all 7317
imp 7318 89
= 7 929
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
imp 7319 7324
imp 7325 89
imp 7326 89
imp 1259 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 7332 843
imp 7332 89
imp 7334 753
imp 7335 89
imp 7333 7336
imp 7337 89
imp 7338 867
imp 7339 89
imp 7340 89
imp 499 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
imp 1034 7349
all 7350
imp 7351 89
imp 709 7352
imp 7353 89
imp 7354 89
imp 780 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
= 790 1242
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 788 7371
imp 7372 89
= 799 1242
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
imp 752 7378
imp 7379 89
* 3421 5
+ 807 7381
* 3421 1
+ 51 7383
= 7382 7384
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
imp 7380 7392
imp 7393 89
imp 7394 89
imp 7373 7395
imp 7396 89
imp 7397 1137
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 843
imp 7402 89
imp 7404 753
imp 7405 89
imp 7403 7406
imp 7407 89
imp 7408 867
imp 7409 89
imp 7410 89
imp 499 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 1034 7419
all 7420
imp 7421 89
imp 709 7422
imp 7423 89
imp 7424 89
imp 780 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
all 7436
spec 1178 127 4018
spec 7437 127 7438
spec 7366 127 7439
+ 142 2013
+ 394 3173
= 7441 7442
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7397 3465
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 843
imp 7454 89
imp 7456 753
imp 7457 89
imp 7455 7458
imp 7459 89
imp 7460 867
imp 7461 89
imp 7462 89
imp 499 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
imp 1133 7471
all 7472
imp 7473 89
imp 4376 7474
imp 7475 89
imp 7476 89
imp 780 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
all 7483
imp 7484 89
+ 1981 809
= 7486 812
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
imp 806 7494
imp 7495 89
imp 7496 89
imp 3273 7497
imp 7498 89
= 6507 720
imp 7500 89
all 7501
imp 7502 89
imp 7503 1516
imp 7504 89
imp 7505 89
imp 7499 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 2758
imp 7511 89
imp 7513 753
imp 7514 89
imp 7512 7515
imp 7516 89
imp 7517 1367
imp 7518 89
imp 7519 89
imp 7485 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
all 7526
= 7 3264
imp 7528 89
all 7529
imp 7530 89
imp 7531 7299
all 7532
imp 7533 89
imp 5475 7534
imp 7535 89
imp 7536 89
imp 780 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 3356 7349
all 7546
imp 7547 89
imp 5550 7548
imp 7549 89
imp 7550 89
imp 780 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
= 592 3421
imp 7560 89
all 7561
imp 7562 89
= 7 3421
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
imp 7563 7568
imp 7569 89
imp 7570 89
imp 3453 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 843
imp 7576 89
imp 7578 753
imp 7579 89
imp 7577 7580
imp 7581 89
imp 7582 867
imp 7583 89
imp 7584 89
imp 499 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 955 7593
all 7594
imp 7595 89
imp 4418 7596
imp 7597 89
imp 7598 89
imp 780 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
+ 6004 1
= 7608 808
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
imp 3249 7613
imp 7614 89
* 808 17
+ 7616 1491
= 7617 1494
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
imp 1490 7625
imp 7626 89
imp 7627 89
imp 7615 7628
imp 7629 89
= 6520 808
imp 7631 89
all 7632
imp 7633 89
imp 7634 1134
imp 7635 89
imp 7636 89
imp 7630 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7642 3019
imp 7642 89
imp 7644 753
imp 7645 89
imp 7643 7646
imp 7647 89
imp 7648 1367
imp 7649 89
imp 7650 89
imp 7607 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7559 7659
imp 1198 7471
all 7661
imp 7662 89
imp 1194 7663
imp 7664 89
imp 7665 89
imp 780 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
= 790 3436
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 788 7679
imp 7680 89
= 799 3436
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
imp 752 7686
imp 7687 89
v n16
* 7689 5
+ 807 7690
* 7689 1
+ 51 7692
= 7691 7693
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
imp 7688 7701
imp 7702 89
imp 7703 89
imp 7681 7704
imp 7705 89
= 592 3436
imp 7707 89
all 7708
imp 7709 89
= 7 3436
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
imp 7710 7715
imp 7716 89
imp 7717 89
imp 7706 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7723 843
imp 7723 89
imp 7725 753
imp 7726 89
imp 7724 7727
imp 7728 89
imp 7729 867
imp 7730 89
imp 7731 89
imp 499 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 833 7740
all 7741
imp 7742 89
imp 1227 7743
imp 7744 89
imp 7745 89
imp 780 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
= 1312 947
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 1311 7759
imp 7760 89
+ 1327 1109
= 7762 1112
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
imp 1108 7770
imp 7771 89
imp 7772 89
imp 7761 7773
imp 7774 89
= 1345 947
imp 7776 89
all 7777
imp 7778 89
imp 7779 956
imp 7780 89
imp 7781 89
imp 7775 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 7787 1359
imp 7787 89
imp 7789 753
imp 7790 89
imp 7788 7791
imp 7792 89
imp 7793 1367
imp 7794 89
imp 7795 89
imp 7754 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7674 7804
all 7805
imp 3453 1137
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 843
imp 7811 89
imp 7813 753
imp 7814 89
imp 7812 7815
imp 7816 89
imp 7817 867
imp 7818 89
imp 7819 89
imp 499 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 1198 7828
all 7829
imp 7830 89
imp 1194 7831
imp 7832 89
imp 7833 89
imp 780 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
= 790 7689
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 788 7847
imp 7848 89
= 799 7689
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
imp 752 7854
imp 7855 89
v n17
* 7857 5
+ 807 7858
* 7857 1
+ 51 7860
= 7859 7861
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
imp 7856 7869
imp 7870 89
imp 7871 89
imp 7849 7872
imp 7873 89
imp 7874 1271
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 7879 843
imp 7879 89
imp 7881 753
imp 7882 89
imp 7880 7883
imp 7884 89
imp 7885 867
imp 7886 89
imp 7887 89
imp 499 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 833 7896
all 7897
imp 7898 89
imp 1227 7899
imp 7900 89
imp 7901 89
imp 780 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
= 1312 914
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
imp 1311 7915
imp 7916 89
+ 1327 930
= 7918 933
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
imp 928 7926
imp 7927 89
imp 7928 89
imp 7917 7929
imp 7930 89
imp 7931 1353
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 7936 1359
imp 7936 89
imp 7938 753
imp 7939 89
imp 7937 7940
imp 7941 89
imp 7942 1367
imp 7943 89
imp 7944 89
imp 7910 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 7842 7953
all 7954
all 7955
spec 1382 142 4018
spec 7956 142 7957
spec 7806 127 7958
spec 7660 1 7959
imp 1877 7349
all 7961
imp 7962 89
imp 4832 7963
imp 7964 89
imp 7965 89
imp 780 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
= 1 591
refl 313
law 7976
subst 7975 313 142 4018 7977
subst 7974 142 313 7978 4018
mp 7545 7960 7979
+ 394 1010
+ 542 1012
= 7981 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
+ 542 1328
+ 549 1330
= 7990 7991
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
= 394 601
imp 7999 89
imp 4334 8000
imp 8001 89
imp 8002 89
all 8003
= 6507 5462
imp 8005 89
all 8006
imp 8007 89
+ 5467 549
= 17 8009
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 8008 8014
imp 8015 89
imp 8016 89
imp 5460 8017
imp 8018 89
imp 8019 89
imp 780 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
spec 5571 142 5572
= 6520 4657
imp 8030 89
all 8031
imp 8032 89
+ 4662 720
= 17 8034
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
imp 8033 8039
imp 8040 89
imp 8041 89
imp 4655 8042
imp 8043 89
imp 8044 89
imp 780 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
subst 8053 394 313 4018 4018
mp 8028 8029 8054
+ 549 809
+ 720 811
= 8056 8057
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
+ 720 1491
+ 17 1493
= 8065 8066
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
* 542 51
spec 53 542 4018
+ 17 1491
* 808 51
+ 8077 1493
= 8076 8078
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
* 549 142
= 8086 1
= 542 1
= 895 1
refl 3173
law 8090
= 895 64
refl 542
law 8093
subst 2981 542 591 4018 8094
refl 601
law 8096
subst 8092 591 542 8095 8097
subst 8089 3173 3173 8091 8098
subst 8088 601 3173 8099 4018
refl 394
law 8101
subst 3019 394 3173 8100 8102
= 1012 1010
= 378 1
= 5118 5268
= 1345 5537
imp 8107 89
all 8108
imp 8109 89
+ 5542 394
= 17 8111
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
imp 8110 8116
imp 8117 89
imp 3356 7593
all 8119
imp 8120 89
imp 8118 8121
imp 8122 89
imp 8123 89
imp 780 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
= 3302 6006
imp 8133 89
all 8134
imp 8135 89
+ 6011 542
= 17 8137
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
imp 8136 8142
imp 8143 89
imp 3702 7740
all 8145
imp 8146 89
imp 8144 8147
imp 8148 89
imp 8149 89
imp 780 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
imp 4606 7258
imp 8158 8159
* 6476 5
s 8161
= 592 8162
imp 8163 89
all 8164
imp 8165 89
* 1 8162
+ 8167 142
= 17 8168
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
imp 8166 8173
imp 8174 89
= 592 7689
imp 8176 89
all 8177
imp 8178 89
= 7 7689
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
imp 8179 8184
imp 8185 89
imp 8186 89
imp 7874 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 8192 843
imp 8192 89
imp 8194 753
imp 8195 89
imp 8193 8196
imp 8197 89
imp 8198 867
imp 8199 89
imp 8200 89
imp 499 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 2837 8209
all 8210
imp 8211 89
imp 8175 8212
imp 8213 89
imp 8214 89
imp 780 8215
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
all 8221
imp 8222 89
imp 8223 5638
all 8224
= 1312 720
imp 8226 89
all 8227
imp 8228 89
= 790 7857
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 788 8234
imp 8235 89
= 799 7857
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
imp 752 8241
imp 8242 89
v n18
* 8244 5
+ 807 8245
* 8244 1
+ 51 8247
= 8246 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
imp 8243 8256
imp 8257 89
imp 8258 89
imp 8236 8259
imp 8260 89
= 592 7857
imp 8262 89
all 8263
imp 8264 89
= 7 7857
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 8265 8270
imp 8271 89
imp 8272 89
imp 8261 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8278 843
imp 8278 89
imp 8280 753
imp 8281 89
imp 8279 8282
imp 8283 89
imp 8284 867
imp 8285 89
imp 8286 89
imp 499 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 1073 8295
all 8296
imp 8297 89
imp 2386 8298
imp 8299 89
imp 8300 89
imp 780 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 8309 2423
all 8310
all 8311
imp 1487 8312
spec 2429 549 4018
mp 3259 8314 4018
spec 8313 142 8315
= 6520 5
imp 8317 89
all 8318
imp 8319 89
spec 107 1069 4018
subst 8320 1069 549 4018 8321
subst 1133 542 591 4018 8322
mp 8229 8316 8323
spec 8225 17 8324
spec 8160 1 8325
= 3302 4657
imp 8327 89
all 8328
imp 8329 89
+ 4662 542
= 17 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 8330 8336
imp 8337 89
imp 1877 7740
all 8339
imp 8340 89
imp 8338 8341
imp 8342 89
imp 8343 89
imp 780 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
subst 8352 542 591 4018 4018
mp 8132 8326 8353
mp 4334 8354 4018
subst 1359 17 1 8355 5585
= 59 5268
= 5 542
imp 7642 8358
imp 7644 2793
imp 8360 89
imp 8359 8361
imp 8362 89
= 1069 549
= 3264 720
= 748 808
imp 8366 89
all 8367
imp 8368 89
+ 6476 1
= 8370 947
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 8369 8375
imp 8376 89
* 947 17
+ 8378 1109
= 8379 1112
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 1108 8387
imp 8388 89
imp 8389 89
imp 8377 8390
imp 8391 89
= 6640 947
imp 8393 89
all 8394
imp 8395 89
imp 8396 956
imp 8397 89
imp 8398 89
imp 8392 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 8404 2981
imp 8404 89
imp 8406 753
imp 8407 89
imp 8405 8408
imp 8409 89
imp 8410 753
imp 8365 8411
= 6 808
= 2328 914
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 1567 8418
imp 8419 89
+ 161 930
= 8421 933
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
imp 928 8429
imp 8430 89
imp 8431 89
imp 8420 8432
imp 8433 89
= 695 914
imp 8435 89
all 8436
imp 8437 89
imp 8438 1268
imp 8439 89
imp 8440 89
imp 8434 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 8446 755
imp 8446 89
imp 8448 753
imp 8449 89
imp 8447 8450
imp 8451 89
imp 8452 753
imp 8413 8453
all 8454
spec 2435 549 4018
spec 8455 542 8456
spec 8412 5 8457
mp 8364 8458 4018
mp 8363 8459 4018
subst 843 5 51 8460 5113
refl 52
law 8462
subst 8357 51 5 8461 8463
subst 8106 1 17 8356 8464
subst 8105 52 1 5286 8465
subst 4135 69 1 8466 4018
refl 127
law 8468
subst 3102 127 1 8467 8469
subst 8104 1 127 8470 8091
subst 8087 3173 394 8103 8471
+ 394 809
= 8473 812
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
+ 542 1491
= 8481 1494
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
* 17 542
+ 8489 1491
* 17 51
+ 8491 1493
= 8490 8492
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
all 8497
imp 8498 89
imp 8488 8499
+ 549 1109
+ 127 1111
= 8501 8502
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
* 17 549
+ 8510 1109
+ 2056 1111
= 8511 8512
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 8509 8519
all 8520
+ 142 930
+ 127 932
= 8522 8523
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
+ 2054 930
+ 2056 932
= 8531 8532
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
imp 8530 8539
all 8540
all 8541
spec 2068 549 4018
spec 8542 127 8543
spec 8521 51 8544
spec 8500 542 8545
* 2829 5
s 8547
= 3302 8548
imp 8549 89
all 8550
imp 8551 89
* 1 8548
+ 8553 542
= 17 8554
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
imp 8552 8559
imp 8560 89
imp 1267 7593
all 8562
imp 8563 89
imp 8561 8564
imp 8565 89
imp 8566 89
imp 780 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
* 6264 5
s 8576
= 695 8577
imp 8578 89
all 8579
imp 8580 89
* 1 8577
+ 8582 127
= 17 8583
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
imp 8581 8588
imp 8589 89
imp 7323 7740
all 8591
imp 8592 89
imp 8590 8593
imp 8594 89
imp 8595 89
imp 780 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
= 8076 1494
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 8604 8611
+ 720 1
= 8613 720
imp 8614 89
all 8615
imp 8616 89
= 8 808
imp 8618 89
all 8619
imp 8620 89
* 6279 5
s 8622
= 695 8623
imp 8624 89
all 8625
imp 8626 89
* 1 8623
+ 8628 127
= 17 8629
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
imp 8627 8634
imp 8635 89
imp 7874 1519
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 843
imp 8641 89
imp 8643 753
imp 8644 89
imp 8642 8645
imp 8646 89
imp 8647 867
imp 8648 89
imp 8649 89
imp 499 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 3461 8658
all 8659
imp 8660 89
imp 8636 8661
imp 8662 89
imp 8663 89
imp 780 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
+ 17 1109
= 8673 1112
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 8672 8680
all 8681
imp 8621 8682
spec 3783 549 4018
mp 3259 8684 4018
spec 8683 549 8685
spec 107 549 4018
mp 8617 8686 8687
spec 8612 127 8688
mp 8575 8689 4018
mp 8480 8546 8690
subst 8085 2011 394 8472 8691
subst 8073 8074 542 8075 8692
intro 8693
mp 7999 4018 4018
intro 8695
intro 8696
mp 8001 4018 8697
intro 8698
dne 8699
mp 7999 8694 8700
intro 8701
mp 8001 4018 5655
intro 8703
dne 8704
mp 4334 8702 8705
intro 8706
mp 8002 8707 4018
mp 8064 4018 8708
intro 8709
gen 8710
mp 8004 8055 8711
intro 8712
dne 8713
intro 8714
mp 1366 4018 4018
intro 8716
intro 8717
mp 7518 4018 8718
intro 8719
dne 8720
mp 1366 8715 8721
intro 8722
mp 7517 4018 4018
intro 8724
intro 8725
mp 7518 4018 8726
intro 8727
dne 8728
mp 7517 8723 8729
intro 8730
mp 7519 4018 4018
intro 8732
intro 8733
mp 7521 4018 8734
intro 8735
dne 8736
mp 7519 8731 8737
intro 8738
mp 7485 4018 4018
intro 8740
intro 8741
mp 7521 4018 8742
intro 8743
dne 8744
mp 7485 8739 8745
intro 8746
mp 7522 8747 4018
mp 7998 4018 8748
intro 8749
gen 8750
mp 7524 4018 8751
intro 8752
dne 8753
mp 7989 4018 8754
intro 8755
gen 8756
mp 7527 7980 8757
intro 8758
dne 8759
mp 7449 4018 8760
intro 8761
gen 8762
mp 7315 7440 8763
intro 8764
dne 8765
mp 7277 4018 8766
intro 8767
gen 8768
mp 5694 7269 8769
intro 8770
dne 8771
intro 8772
subst 7262 6 3785 4239 7264
= 1 4136
mp 3787 4018 4018
intro 8776
intro 8777
mp 3794 4018 8778
intro 8779
dne 8780
= 246 747
imp 8782 89
all 8783
imp 8784 89
imp 752 259
imp 8785 8786
imp 123 259
imp 255 8788
all 8789
spec 140 51 4018
spec 8790 747 8791
spec 8787 17 8792
spec 117 51 4018
mp 8785 8793 8794
spec 762 17 4018
mp 2216 8796 4018
mp 1567 8795 8797
mp 523 8781 8798
refl 3785
law 8800
subst 8775 3785 17 8799 8801
subst 7258 3785 6 8774 8802
subst 1359 17 6 8803 5585
mp 2431 8773 8804
intro 8805
intro 8806
intro 8807
gen 8808
gen 8809
gen 8810
mp 3816 7254 8811
intro 8812
= 592 3348
imp 8814 89
all 8815
imp 8816 89
imp 8817 3357
imp 8818 89
imp 8819 89
imp 1507 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8825 843
imp 8825 89
imp 8827 753
imp 8828 89
imp 8826 8829
imp 8830 89
imp 8831 867
imp 8832 89
imp 8833 89
imp 499 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 913 8842
all 8843
imp 8844 89
imp 1441 8845
imp 8846 89
imp 8847 89
imp 780 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 8856 3778
all 8857
imp 409 8858
imp 3781 8859
all 8860
imp 825 2455
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 8866 843
imp 8866 89
imp 8868 753
imp 8869 89
imp 8867 8870
imp 8871 89
imp 8872 867
imp 8873 89
imp 8874 89
imp 499 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
all 8881
imp 8882 89
imp 1034 8883
all 8884
imp 8885 89
imp 709 8886
imp 8887 89
imp 8888 89
imp 780 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
= 1770 2285
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 8897 8904
all 8905
imp 112 8906
ind 3781
imp 913 2477
all 8909
imp 8910 89
imp 1441 8911
imp 8912 89
imp 8913 89
imp 780 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8922 753
imp 1125 2455
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8928 843
imp 8928 89
imp 8930 753
imp 8931 89
imp 8929 8932
imp 8933 89
imp 8934 867
imp 8935 89
imp 8936 89
imp 499 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 1034 8945
all 8946
imp 8947 89
imp 709 8948
imp 8949 89
imp 8950 89
imp 780 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 8959 753
all 8960
spec 2494 5 4018
spec 8961 5 8962
spec 8923 1 8963
mp 8897 8964 4018
subst 755 1 51 8965 5438
= 1824 1816
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
spec 2504 5 4018
spec 8973 51 8974
subst 3778 51 1 8966 8975
intro 8976
gen 8977
intro 8978
mp 8907 8908 8979
imp 3693 3670
imp 8981 89
imp 8982 89
imp 780 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
all 8992
imp 1034 981
all 8994
imp 8995 89
imp 709 8996
imp 8997 89
imp 8998 89
imp 780 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
all 9008
imp 9009 89
imp 1259 1137
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 9015 843
imp 9015 89
imp 9017 753
imp 9018 89
imp 9016 9019
imp 9020 89
imp 9021 867
imp 9022 89
imp 9023 89
imp 499 9024
imp 9025 89
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 1034 9032
all 9033
imp 9034 89
imp 709 9035
imp 9036 89
imp 9037 89
imp 780 9038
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
all 9049
spec 1178 17 4018
spec 9050 5 9051
spec 9010 17 9052
= 1793 2249
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
= 1986 2249
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
+ 127 3173
= 7441 9068
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
+ 127 2013
+ 17 3173
= 9076 9077
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
= 7441 9077
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 9084 9091
imp 9075 9092
+ 127 1012
= 7981 9094
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
+ 127 1010
+ 17 1012
= 9102 9103
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
= 7981 9103
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
imp 9110 9117
imp 9101 9118
all 9119
+ 142 1328
+ 127 1330
= 9121 9122
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
+ 127 1328
+ 17 1330
= 9130 9131
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
all 9136
imp 9137 89
= 9121 9131
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
all 9143
imp 9144 89
imp 9138 9145
imp 9129 9146
all 9147
all 9148
spec 1813 127 4018
spec 9149 5 9150
spec 9120 1 9151
spec 9093 51 9152
imp 1227 3731
imp 9154 89
imp 9155 89
imp 780 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 1515 981
all 9165
imp 9166 89
imp 3574 9167
imp 9168 89
imp 9169 89
imp 780 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 1515 2863
all 9179
imp 9180 89
imp 3619 9181
imp 9182 89
imp 9183 89
imp 780 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
all 9190
imp 9191 89
+ 17 2013
= 9193 9068
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 9192 9200
imp 9178 9201
imp 1030 9202
imp 2764 9203
= 59 549
imp 9205 89
all 9206
imp 9207 89
imp 754 3019
imp 9208 9209
all 9210
imp 9211 89
imp 3277 9212
imp 9213 89
imp 1133 1293
all 9215
imp 9216 89
imp 4376 9217
imp 9218 89
imp 9219 89
imp 780 9220
imp 9221 89
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
= 592 6264
imp 9229 89
all 9230
imp 9231 89
= 7 6264
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
imp 9232 9237
imp 9238 89
imp 9239 89
imp 1259 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
imp 9245 843
imp 9245 89
imp 9247 753
imp 9248 89
imp 9246 9249
imp 9250 89
imp 9251 867
imp 9252 89
imp 9253 89
imp 499 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 1133 9262
all 9263
imp 9264 89
imp 4594 9265
imp 9266 89
imp 9267 89
imp 780 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
+ 17 1010
= 9277 9094
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9276 9284
imp 9228 9285
imp 1349 9286
imp 9214 9287
all 9288
= 59 720
imp 9290 89
all 9291
imp 9292 89
imp 754 2981
imp 9293 9294
all 9295
imp 9296 89
imp 3263 9297
imp 9298 89
= 695 549
imp 9300 89
all 9301
imp 9302 89
imp 955 7419
all 9304
imp 9305 89
imp 4418 9306
imp 9307 89
imp 9308 89
imp 780 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
imp 7397 3706
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9322 843
imp 9322 89
imp 9324 753
imp 9325 89
imp 9323 9326
imp 9327 89
imp 9328 867
imp 9329 89
imp 9330 89
imp 499 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 955 9339
all 9340
imp 9341 89
imp 5625 9342
imp 9343 89
imp 9344 89
imp 780 9345
imp 9346 89
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
all 9351
imp 9352 89
+ 17 1328
= 9354 9122
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 9353 9361
imp 9317 9362
imp 9303 9363
imp 9299 9364
all 9365
all 9366
spec 3756 127 4018
spec 9367 17 9368
spec 9289 1 9369
spec 9204 5 9370
mp 3155 9371 4018
mp 2352 9372 4018
mp 8991 9373 4018
mp 9164 9374 4018
mp 1801 9153 9375
imp 3619 9167
imp 9377 89
imp 9378 89
imp 780 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
= 9193 3174
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 9387 9394
= 128 313
imp 9396 89
all 9397
imp 9398 89
= 143 591
imp 9400 89
all 9401
imp 9402 89
imp 7197 665
imp 9403 9404
= 4392 17
imp 9406 89
all 9407
imp 9408 89
imp 123 4396
imp 9409 9410
all 9411
spec 140 17 4018
spec 9412 183 9413
spec 9405 127 9414
spec 117 17 4018
mp 9399 9415 9416
mp 2352 9417 4018
mp 2010 4018 9418
spec 9395 1 9419
mp 8991 9420 4018
mp 9067 9376 9421
mp 9060 4018 9422
intro 9423
gen 9424
mp 8993 9053 9425
intro 9426
dne 9427
intro 9428
gen 9429
intro 9430
intro 9431
gen 9432
mp 8861 8980 9433
intro 9434
gen 9435
mp 3784 8813 9436
intro 9437
= 790 394
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
imp 788 9443
imp 9444 89
+ 807 2013
= 9446 3174
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
all 9451
imp 9452 89
imp 9453 89
imp 3171 9454
imp 9455 89
imp 9456 89
imp 9445 9457
imp 9458 89
imp 9459 2353
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
+ 142 3173
= 9193 9466
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 3513 9167
imp 9474 89
imp 9475 89
imp 780 9476
imp 9477 89
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 9192 1920
imp 9484 9485
imp 9276 119
imp 9228 9487
all 9488
imp 7397 7327
imp 9490 89
imp 9491 89
all 9492
imp 9493 89
imp 9494 843
imp 9494 89
imp 9496 753
imp 9497 89
imp 9495 9498
imp 9499 89
imp 9500 867
imp 9501 89
imp 9502 89
imp 499 9503
imp 9504 89
imp 9505 89
all 9506
imp 9507 89
imp 9508 89
all 9509
imp 9510 89
imp 913 9511
all 9512
imp 9513 89
imp 909 9514
imp 9515 89
imp 9516 89
imp 780 9517
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
all 9523
imp 9524 89
= 592 6279
imp 9526 89
all 9527
imp 9528 89
= 7 6279
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
imp 9529 9534
imp 9535 89
imp 9536 89
imp 7397 9537
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
imp 9542 843
imp 9542 89
imp 9544 753
imp 9545 89
imp 9543 9546
imp 9547 89
imp 9548 867
imp 9549 89
imp 9550 89
imp 499 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
all 9557
imp 9558 89
imp 913 9559
all 9560
imp 9561 89
imp 1441 9562
imp 9563 89
imp 9564 89
imp 780 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 9573 119
imp 9525 9574
all 9575
all 9576
= 2234 542
imp 9578 89
all 9579
imp 9580 89
imp 9581 89
imp 2233 9582
imp 9583 89
+ 378 1010
= 9585 1013
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 1009 9593
imp 9594 89
imp 9595 89
imp 9584 9596
imp 9597 89
imp 9598 2822
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
imp 3453 959
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
imp 9609 843
imp 9609 89
imp 9611 753
imp 9612 89
imp 9610 9613
imp 9614 89
imp 9615 867
imp 9616 89
imp 9617 89
imp 499 9618
imp 9619 89
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
imp 913 9626
all 9627
imp 9628 89
imp 909 9629
imp 9630 89
imp 9631 89
imp 780 9632
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
imp 3453 2841
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 9645 843
imp 9645 89
imp 9647 753
imp 9648 89
imp 9646 9649
imp 9650 89
imp 9651 867
imp 9652 89
imp 9653 89
imp 499 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 9659 89
all 9660
imp 9661 89
imp 913 9662
all 9663
imp 9664 89
imp 1441 9665
imp 9666 89
imp 9667 89
imp 780 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
all 9674
imp 9675 89
imp 9676 119
imp 9640 9677
all 9678
all 9679
all 9680
imp 9604 9681
imp 2764 9682
spec 2885 127 4018
spec 9683 17 9684
mp 3155 9685 4018
mp 9465 9686 4018
spec 9577 127 9687
spec 9489 5 9688
spec 9486 1 9689
mp 3681 9690 4018
mp 3742 9691 4018
= 9193 9077
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
spec 2504 127 4018
spec 9699 5 9700
subst 9473 5 1 9692 9701
mp 3749 4018 9702
intro 9703
= 9076 9466
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
imp 1133 3036
all 9712
imp 9713 89
imp 4594 9714
imp 9715 89
imp 9716 89
imp 780 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
all 9726
spec 3016 1 4018
spec 3015 142 9728
+ 142 1010
+ 394 1012
= 9730 9731
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
all 9736
imp 9737 89
imp 955 3593
all 9739
imp 9740 89
imp 5625 9741
imp 9742 89
imp 9743 89
imp 780 9744
imp 9745 89
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
imp 9752 89
all 9753
imp 1034 3638
all 9755
imp 9756 89
imp 709 9757
imp 9758 89
imp 9759 89
imp 780 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
spec 3016 142 4018
spec 9771 394 9772
+ 394 1328
+ 542 1330
= 9774 9775
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
+ 542 809
+ 17 811
= 9783 9784
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
* 142 51
spec 53 142 4018
+ 17 809
* 549 51
+ 9795 811
= 9794 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
* 142 807
* 394 2011
= 9805 1
* 1579 1
imp 955 2998
all 9808
imp 9809 89
imp 4418 9810
imp 9811 89
imp 9812 89
imp 780 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
all 9819
imp 9820 89
= 3302 4405
imp 9822 89
all 9823
imp 9824 89
+ 4410 542
= 17 9826
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
imp 9825 9831
imp 9832 89
imp 955 9559
all 9834
imp 9835 89
imp 9833 9836
imp 9837 89
imp 9838 89
imp 780 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
= 6507 4405
imp 9848 89
all 9849
imp 9850 89
+ 4410 549
= 17 9852
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
imp 9851 9857
imp 9858 89
imp 955 9511
all 9860
imp 9861 89
imp 9859 9862
imp 9863 89
imp 9864 89
imp 780 9865
imp 9866 89
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
all 9871
imp 9872 89
= 6520 8548
imp 9874 89
all 9875
imp 9876 89
+ 8553 720
= 17 9878
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
imp 9877 9883
imp 9884 89
imp 1267 3487
all 9886
imp 9887 89
imp 9885 9888
imp 9889 89
imp 9890 89
imp 780 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
= 6507 8548
imp 9900 89
all 9901
imp 9902 89
+ 8553 549
= 17 9904
imp 9905 89
all 9906
imp 9907 89
imp 9908 89
imp 9903 9909
imp 9910 89
imp 1267 3548
all 9912
imp 9913 89
imp 9911 9914
imp 9915 89
imp 9916 89
imp 780 9917
imp 9918 89
imp 9919 89
all 9920
imp 9921 89
imp 9922 89
all 9923
imp 9924 89
= 1345 8548
imp 9926 89
all 9927
imp 9928 89
+ 8553 394
= 17 9930
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
imp 9929 9935
imp 9936 89
imp 1267 2938
all 9938
imp 9939 89
imp 9937 9940
imp 9941 89
imp 9942 89
imp 780 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
= 695 8548
imp 9952 89
all 9953
imp 9954 89
+ 8553 127
= 17 9956
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
imp 9955 9961
imp 9962 89
imp 1267 3638
all 9964
imp 9965 89
imp 9963 9966
imp 9967 89
imp 9968 89
imp 780 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
* 807 1
= 142 9978
imp 9977 9979
imp 9951 9980
imp 9925 9981
imp 9899 9982
= 6640 8577
imp 9984 89
all 9985
imp 9986 89
+ 8582 808
= 17 9988
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
imp 9987 9993
imp 9994 89
imp 7706 7571
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
imp 10000 843
imp 10000 89
imp 10002 753
imp 10003 89
imp 10001 10004
imp 10005 89
imp 10006 867
imp 10007 89
imp 10008 89
imp 499 10009
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 7323 10017
all 10018
imp 10019 89
imp 9995 10020
imp 10021 89
imp 10022 89
imp 780 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
= 6520 8577
imp 10032 89
all 10033
imp 10034 89
+ 8582 720
= 17 10036
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 10035 10041
imp 10042 89
s 3421
= 592 10044
imp 10045 89
all 10046
imp 10047 89
= 7 10044
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
imp 10048 10053
imp 10054 89
imp 10055 89
imp 7706 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 843
imp 10061 89
imp 10063 753
imp 10064 89
imp 10062 10065
imp 10066 89
imp 10067 867
imp 10068 89
imp 10069 89
imp 499 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 7323 10078
all 10079
imp 10080 89
imp 10043 10081
imp 10082 89
imp 10083 89
imp 780 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
= 592 8577
imp 10093 89
all 10094
imp 10095 89
+ 8582 142
= 17 10097
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
imp 10096 10102
imp 10103 89
imp 7323 3086
all 10105
imp 10106 89
imp 10104 10107
imp 10108 89
imp 10109 89
imp 780 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
= 17 929
= 1 929
imp 10119 10120
imp 10119 89
imp 10122 753
imp 10123 89
imp 10121 10124
imp 10125 89
imp 10126 867
imp 10127 89
imp 10128 89
imp 499 10129
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 7323 10137
all 10138
imp 10139 89
imp 8590 10140
imp 10141 89
imp 10142 89
imp 780 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
all 10149
imp 10150 89
* 2013 1
= 394 10152
imp 10151 10153
imp 10118 10154
imp 10092 10155
imp 10031 10156
all 10157
+ 2829 1
= 10159 8623
imp 10160 89
all 10161
imp 10162 89
+ 8628 947
= 17 10164
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
imp 10163 10169
imp 10170 89
imp 7874 7718
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 10176 843
imp 10176 89
imp 10178 753
imp 10179 89
imp 10177 10180
imp 10181 89
imp 10182 867
imp 10183 89
imp 10184 89
imp 499 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
imp 3461 10193
all 10194
imp 10195 89
imp 10171 10196
imp 10197 89
imp 10198 89
imp 780 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
= 1345 8623
imp 10208 89
all 10209
imp 10210 89
+ 8628 394
= 17 10212
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
imp 10211 10217
imp 10218 89
s 3436
= 592 10220
imp 10221 89
all 10222
imp 10223 89
= 7 10220
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
imp 10224 10229
imp 10230 89
imp 10231 89
imp 7874 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 10237 843
imp 10237 89
imp 10239 753
imp 10240 89
imp 10238 10241
imp 10242 89
imp 10243 867
imp 10244 89
imp 10245 89
imp 499 10246
imp 10247 89
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
imp 3461 10254
all 10255
imp 10256 89
imp 10219 10257
imp 10258 89
imp 10259 89
imp 780 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
all 10266
imp 10267 89
= 592 8623
imp 10269 89
all 10270
imp 10271 89
+ 8628 142
= 17 10273
imp 10274 89
all 10275
imp 10276 89
imp 10277 89
imp 10272 10278
imp 10279 89
imp 3461 3593
all 10281
imp 10282 89
imp 10280 10283
imp 10284 89
imp 10285 89
imp 780 10286
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
= 17 1242
= 1 1242
imp 10295 10296
imp 10295 89
imp 10298 753
imp 10299 89
imp 10297 10300
imp 10301 89
imp 10302 867
imp 10303 89
imp 10304 89
imp 499 10305
imp 10306 89
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
imp 3461 10313
all 10314
imp 10315 89
imp 8636 10316
imp 10317 89
imp 10318 89
imp 780 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
* 1010 1
= 17 10328
imp 10327 10329
imp 10294 10330
imp 10268 10331
imp 10207 10332
all 10333
all 10334
* 3514 5
s 10336
= 3302 10337
imp 10338 89
all 10339
imp 10340 89
* 1 10337
+ 10342 542
= 17 10343
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
imp 10341 10348
imp 10349 89
imp 8261 8187
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
imp 10355 843
imp 10355 89
imp 10357 753
imp 10358 89
imp 10356 10359
imp 10360 89
imp 10361 867
imp 10362 89
imp 10363 89
imp 499 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 7567 10372
all 10373
imp 10374 89
imp 10350 10375
imp 10376 89
imp 10377 89
imp 780 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
= 1345 10337
imp 10387 89
all 10388
imp 10389 89
+ 10342 394
= 17 10391
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
imp 10390 10396
imp 10397 89
s 7689
= 592 10399
imp 10400 89
all 10401
imp 10402 89
= 7 10399
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
imp 10403 10408
imp 10409 89
imp 10410 89
imp 8261 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10416 843
imp 10416 89
imp 10418 753
imp 10419 89
imp 10417 10420
imp 10421 89
imp 10422 867
imp 10423 89
imp 10424 89
imp 499 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 7567 10433
all 10434
imp 10435 89
imp 10398 10436
imp 10437 89
imp 10438 89
imp 780 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
= 592 10337
imp 10448 89
all 10449
imp 10450 89
+ 10342 142
= 17 10452
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
imp 10451 10457
imp 10458 89
imp 7567 3638
all 10460
imp 10461 89
imp 10459 10462
imp 10463 89
imp 10464 89
imp 780 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
= 695 10337
imp 10474 89
all 10475
imp 10476 89
+ 10342 127
= 17 10478
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
imp 10477 10483
imp 10484 89
= 17 3421
= 1 3421
imp 10486 10487
imp 10486 89
imp 10489 753
imp 10490 89
imp 10488 10491
imp 10492 89
imp 10493 867
imp 10494 89
imp 10495 89
imp 499 10496
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
imp 7567 10504
all 10505
imp 10506 89
imp 10485 10507
imp 10508 89
imp 10509 89
imp 780 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
imp 10518 3390
imp 10473 10519
imp 10447 10520
imp 10386 10521
all 10522
all 10523
all 10524
= 790 8244
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
imp 788 10530
imp 10531 89
= 799 8244
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
imp 752 10537
imp 10538 89
v n19
* 10540 5
+ 807 10541
* 10540 1
+ 51 10543
= 10542 10544
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
imp 10539 10552
imp 10553 89
imp 10554 89
imp 10532 10555
imp 10556 89
imp 10557 8273
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 10562 843
imp 10562 89
imp 10564 753
imp 10565 89
imp 10563 10566
imp 10567 89
imp 10568 867
imp 10569 89
imp 10570 89
imp 499 10571
imp 10572 89
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
imp 1515 10579
all 10580
imp 10581 89
imp 3420 10582
imp 10583 89
imp 10584 89
imp 780 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
s 7857
= 592 10594
imp 10595 89
all 10596
imp 10597 89
= 7 10594
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
imp 10598 10603
imp 10604 89
imp 10605 89
imp 10557 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 10611 843
imp 10611 89
imp 10613 753
imp 10614 89
imp 10612 10615
imp 10616 89
imp 10617 867
imp 10618 89
imp 10619 89
imp 499 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
imp 1515 10628
all 10629
imp 10630 89
imp 3513 10631
imp 10632 89
imp 10633 89
imp 780 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
imp 1515 10137
all 10643
imp 10644 89
imp 3574 10645
imp 10646 89
imp 10647 89
imp 780 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
= 17 3436
= 1 3436
imp 10657 10658
imp 10657 89
imp 10660 753
imp 10661 89
imp 10659 10662
imp 10663 89
imp 10664 867
imp 10665 89
imp 10666 89
imp 499 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 1515 10675
all 10676
imp 10677 89
imp 3619 10678
imp 10679 89
imp 10680 89
imp 780 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
all 10687
imp 10688 89
imp 10689 3390
imp 10656 10690
imp 10642 10691
imp 10593 10692
all 10693
all 10694
all 10695
all 10696
= 695 542
imp 10698 89
all 10699
imp 10700 89
= 3279 549
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
imp 3277 10706
imp 10707 89
= 2328 549
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
imp 1567 10713
imp 10714 89
+ 8086 1328
= 10716 1331
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
imp 10715 10724
imp 10725 89
imp 10726 89
imp 10708 10727
imp 10728 89
= 790 10540
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
imp 788 10734
imp 10735 89
= 799 10540
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
imp 752 10741
imp 10742 89
v n20
* 10744 5
+ 807 10745
* 10744 1
+ 51 10747
= 10746 10748
imp 10749 89
all 10750
imp 10751 89
imp 10752 89
all 10753
imp 10754 89
imp 10755 89
imp 10743 10756
imp 10757 89
imp 10758 89
imp 10736 10759
imp 10760 89
= 592 8244
imp 10762 89
all 10763
imp 10764 89
= 7 8244
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
imp 10765 10770
imp 10771 89
imp 10772 89
imp 10761 10773
imp 10774 89
imp 10775 89
all 10776
imp 10777 89
imp 10778 843
imp 10778 89
imp 10780 753
imp 10781 89
imp 10779 10782
imp 10783 89
imp 10784 867
imp 10785 89
imp 10786 89
imp 499 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
all 10793
imp 10794 89
imp 1515 10795
all 10796
imp 10797 89
imp 3420 10798
imp 10799 89
imp 10800 89
imp 780 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
s 8244
= 592 10810
imp 10811 89
all 10812
imp 10813 89
= 7 10810
imp 10815 89
all 10816
imp 10817 89
imp 10818 89
imp 10814 10819
imp 10820 89
imp 10821 89
imp 10761 10822
imp 10823 89
imp 10824 89
all 10825
imp 10826 89
imp 10827 843
imp 10827 89
imp 10829 753
imp 10830 89
imp 10828 10831
imp 10832 89
imp 10833 867
imp 10834 89
imp 10835 89
imp 499 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 1515 10844
all 10845
imp 10846 89
imp 3513 10847
imp 10848 89
imp 10849 89
imp 780 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
= 17 7689
= 1 7689
imp 10859 10860
imp 10859 89
imp 10862 753
imp 10863 89
imp 10861 10864
imp 10865 89
imp 10866 867
imp 10867 89
imp 10868 89
imp 499 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 1515 10877
all 10878
imp 10879 89
imp 3619 10880
imp 10881 89
imp 10882 89
imp 780 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10891 3390
imp 3607 10892
imp 10858 10893
imp 10809 10894
all 10895
all 10896
all 10897
all 10898
all 10899
imp 833 10900
imp 7499 10901
imp 3259 10902
= 59 947
imp 10904 89
all 10905
imp 10906 89
imp 754 3069
imp 10907 10908
all 10909
imp 10910 89
imp 8369 10911
imp 10912 89
= 2234 808
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
imp 2233 10918
imp 10919 89
+ 378 1491
= 10921 1494
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
imp 1490 10929
imp 10930 89
imp 10931 89
imp 10920 10932
imp 10933 89
= 790 10744
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
imp 788 10939
imp 10940 89
= 799 10744
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
imp 752 10946
imp 10947 89
v n21
* 10949 5
+ 807 10950
* 10949 1
+ 51 10952
= 10951 10953
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
imp 10948 10961
imp 10962 89
imp 10963 89
imp 10941 10964
imp 10965 89
imp 10966 3465
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 10971 843
imp 10971 89
imp 10973 753
imp 10974 89
imp 10972 10975
imp 10976 89
imp 10977 867
imp 10978 89
imp 10979 89
imp 499 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
imp 1515 10988
all 10989
imp 10990 89
imp 3420 10991
imp 10992 89
imp 10993 89
imp 780 10994
imp 10995 89
imp 10996 89
all 10997
imp 10998 89
imp 10999 89
all 11000
imp 11001 89
imp 10966 3526
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
imp 11007 843
imp 11007 89
imp 11009 753
imp 11010 89
imp 11008 11011
imp 11012 89
imp 11013 867
imp 11014 89
imp 11015 89
imp 499 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
imp 1515 11024
all 11025
imp 11026 89
imp 3513 11027
imp 11028 89
imp 11029 89
imp 780 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 11035 89
all 11036
imp 11037 89
imp 11038 3654
imp 11002 11039
all 11040
all 11041
all 11042
all 11043
all 11044
imp 409 11045
imp 10934 11046
imp 10913 11047
all 11048
spec 3666 542 4018
spec 11049 394 11050
spec 10903 17 11051
mp 9299 11052 4018
mp 10729 11053 4018
mp 10701 11054 4018
spec 10697 542 11055
spec 10525 142 11056
spec 10335 127 11057
spec 10158 5 11058
spec 9983 1 11059
mp 9873 11060 4018
mp 9847 11061 4018
mp 9821 11062 4018
mp 9752 11063 4018
subst 3102 127 9807 11064 8469
* 1784 5
= 9805 11066
imp 9303 2525
imp 9303 89
imp 11069 2793
imp 11070 89
imp 11068 11071
imp 9963 9940
imp 11073 89
imp 11074 89
imp 780 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 1511 1359
imp 1511 89
imp 11085 753
imp 11086 89
imp 11084 11087
imp 11088 89
imp 11083 11089
imp 1034 3086
all 11091
imp 11092 89
imp 709 11093
imp 11094 89
imp 11095 89
imp 780 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
= 1345 17
imp 11105 89
all 11106
imp 11107 89
imp 11108 3102
imp 11108 89
imp 11110 753
imp 11111 89
imp 11109 11112
imp 11113 89
imp 11104 11114
all 11115
spec 3136 17 4018
spec 11116 542 11117
spec 11090 5 11118
mp 9821 11119 4018
mp 11068 4018 4018
intro 11121
intro 11122
mp 11072 11120 11123
intro 11124
dne 11125
+ 542 1
= 11127 549
imp 11128 89
all 11129
imp 11130 89
+ 549 1
= 11132 5
imp 11133 89
all 11134
imp 11135 89
imp 11136 7197
imp 829 11137
= 1345 5
imp 11139 89
all 11140
imp 11141 89
imp 123 11142
imp 11108 11143
all 11144
spec 140 183 4018
spec 11145 394 11146
spec 11138 542 11147
mp 10701 11148 4018
= 11127 1069
imp 11150 89
all 11151
imp 11152 89
= 11132 3264
imp 11154 89
all 11155
imp 11156 89
= 6507 5
imp 11158 89
all 11159
imp 11160 89
imp 11161 11136
imp 11157 11162
= 8613 17
imp 11164 89
all 11165
imp 11166 89
= 8613 5
imp 11168 89
all 11169
imp 11170 89
imp 123 11171
imp 11167 11172
all 11173
spec 140 394 4018
spec 11174 593 11175
spec 11163 542 11176
spec 117 394 4018
mp 11153 11177 11178
mp 3306 11179 4018
mp 11131 11149 11180
mp 9303 11126 11181
subst 843 5 17 11182 5113
* 1990 1
= 9805 11184
imp 3306 2758
imp 3306 89
imp 11187 753
imp 11188 89
imp 11186 11189
imp 7503 3019
imp 7503 89
imp 11192 753
imp 11193 89
imp 11191 11194
imp 11195 89
imp 9977 11196
imp 1034 10137
all 11198
imp 11199 89
imp 709 11200
imp 11201 89
imp 11202 89
imp 780 11203
imp 11204 89
imp 11205 89
all 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
= 6520 17
imp 11212 89
all 11213
imp 11214 89
imp 11215 2981
imp 11215 89
imp 11217 753
imp 11218 89
imp 11216 11219
imp 11220 89
imp 11211 11221
all 11222
spec 3136 394 4018
spec 11223 542 11224
spec 11197 1 11225
mp 9752 11226 4018
mp 11186 4018 4018
intro 11228
intro 11229
mp 11190 11227 11230
intro 11231
dne 11232
mp 3306 11233 4018
subst 755 1 394 11234 5438
* 142 394
* 17 11236
* 161 394
* 1990 542
= 1 11239
= 11239 1
* 2054 394
* 127 394
* 11243 1
* 127 1784
= 11244 11245
* 142 59
= 9807 11247
all 11248
spec 86 17 4018
spec 11249 142 11250
spec 11246 394 11251
* 1 542
= 11239 11253
spec 5149 17 5150
refl 11238
law 11256
subst 11254 161 2054 11255 11257
subst 11241 11242 11237 11252 11258
subst 11240 11238 11237 11259 11257
* 142 2595
* 127 542
* 394 11262
= 11263 1
* 394 268
= 11184 11265
* 542 59
= 10152 11267
all 11268
spec 86 142 4018
spec 11269 17 11270
spec 11266 394 11271
subst 11240 11238 11261 11272 11257
subst 11264 11238 11242 11258 11273
subst 11264 11242 11237 11252 11274
= 9805 1784
= 3173 11253
spec 66 394 4018
spec 11277 17 11278
refl 9804
law 11280
subst 11276 807 2595 11279 11281
subst 9806 11261 11237 11275 11282
subst 9806 11237 11238 11260 11283
subst 11185 394 1 11235 11284
subst 11067 17 5 11183 11285
subst 9806 9807 127 11065 11286
+ 1978 809
= 11288 812
imp 11289 89
all 11290
imp 11291 89
imp 11292 89
all 11293
imp 11294 89
* 17 1978
+ 11296 809
+ 8491 811
= 11297 11298
imp 11299 89
all 11300
imp 11301 89
imp 11302 89
all 11303
imp 11304 89
imp 11295 11305
* 808 542
+ 11307 1491
+ 127 1493
= 11308 11309
imp 11310 89
all 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
* 17 11307
+ 11317 1491
+ 2056 1493
= 11318 11319
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
all 11324
imp 11325 89
imp 11316 11326
all 11327
+ 142 1109
= 11329 8502
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
+ 2054 1109
= 11337 8512
imp 11338 89
all 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 11336 11344
all 11345
all 11346
spec 2068 542 4018
spec 11347 807 11348
spec 11328 51 11349
spec 11306 142 11350
mp 10723 11351 4018
intro 11352
mp 10723 4018 4018
intro 11354
intro 11355
mp 10725 4018 11356
intro 11357
dne 11358
mp 10723 11353 11359
intro 11360
mp 10715 4018 4018
intro 11362
intro 11363
mp 10725 4018 11364
intro 11365
dne 11366
mp 10715 11361 11367
intro 11368
mp 10726 4018 4018
intro 11370
intro 11371
mp 10728 4018 11372
intro 11373
dne 11374
mp 10726 11369 11375
intro 11376
mp 10708 4018 4018
intro 11378
intro 11379
mp 10728 4018 11380
intro 11381
dne 11382
mp 10708 11377 11383
intro 11384
mp 10729 11385 4018
subst 9803 9804 127 11287 11386
subst 9791 9792 142 9793 11387
mp 9782 4018 11388
intro 11389
gen 11390
mp 9754 9773 11391
intro 11392
dne 11393
mp 9738 4018 11394
intro 11395
gen 11396
mp 9727 9729 11397
intro 11398
dne 11399
intro 11400
mp 1877 4018 4018
intro 11402
intro 11403
mp 9460 4018 11404
intro 11405
dne 11406
mp 1877 11401 11407
intro 11408
mp 9459 4018 4018
intro 11410
intro 11411
mp 9460 4018 11412
intro 11413
dne 11414
mp 9459 11409 11415
intro 11416
mp 9461 11417 4018
mp 9711 4018 11418
intro 11419
gen 11420
mp 9463 4018 11421
intro 11422
dne 11423
mp 3749 4018 11424
intro 11425
mp 9465 9704 11426
intro 11427
dne 11428
intro 11429
intro 11430
intro 11431
intro 11432
gen 11433
gen 11434
gen 11435
gen 11436
mp 3757 9438 11437
intro 11438
= 3302 5537
imp 11440 89
all 11441
imp 11442 89
+ 5542 542
= 17 11444
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
imp 11443 11449
imp 11450 89
imp 3356 3487
all 11452
imp 11453 89
imp 11451 11454
imp 11455 89
imp 11456 89
imp 780 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 3356 3548
all 11466
imp 11467 89
imp 8118 11468
imp 11469 89
imp 11470 89
imp 780 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
= 592 5537
imp 11480 89
all 11481
imp 11482 89
+ 5542 142
= 17 11484
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
imp 11483 11489
imp 11490 89
imp 3356 3593
all 11492
imp 11493 89
imp 11491 11494
imp 11495 89
imp 11496 89
imp 780 11497
imp 11498 89
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
all 11503
imp 11504 89
imp 3356 3638
all 11506
imp 11507 89
imp 5550 11508
imp 11509 89
imp 11510 89
imp 780 11511
imp 11512 89
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
imp 11519 3390
imp 11505 11520
imp 11479 11521
imp 11465 11522
all 11523
all 11524
all 11525
all 11526
imp 3660 11527
all 11528
= 3302 767
imp 11530 89
all 11531
imp 11532 89
+ 772 542
= 17 11534
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
imp 11533 11539
imp 11540 89
imp 784 9511
all 11542
imp 11543 89
imp 11541 11544
imp 11545 89
imp 11546 89
imp 780 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
= 1345 767
imp 11556 89
all 11557
imp 11558 89
+ 772 394
= 17 11560
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 11559 11565
imp 11566 89
imp 784 9559
all 11568
imp 11569 89
imp 11567 11570
imp 11571 89
imp 11572 89
imp 780 11573
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
imp 784 3086
all 11582
imp 11583 89
imp 5417 11584
imp 11585 89
imp 11586 89
imp 780 11587
imp 11588 89
imp 11589 89
all 11590
imp 11591 89
imp 11592 89
all 11593
imp 11594 89
imp 784 3593
all 11596
imp 11597 89
imp 1476 11598
imp 11599 89
imp 11600 89
imp 780 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
imp 11609 3390
imp 11595 11610
imp 11581 11611
imp 11555 11612
all 11613
all 11614
all 11615
all 11616
ind 3660
* 5118 5
= 127 11619
imp 784 3487
all 11621
imp 11622 89
imp 1476 11623
imp 11624 89
imp 11625 89
imp 780 11626
imp 11627 89
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 753
imp 7706 1519
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 11640 843
imp 11640 89
imp 11642 753
imp 11643 89
imp 11641 11644
imp 11645 89
imp 11646 867
imp 11647 89
imp 11648 89
imp 499 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
imp 784 11657
all 11658
imp 11659 89
imp 1476 11660
imp 11661 89
imp 11662 89
imp 780 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
imp 11671 753
all 11672
spec 1558 542 4018
spec 11673 394 11674
spec 11635 127 11675
mp 11555 11676 4018
subst 3102 127 51 11677 8469
* 6113 5
= 1 11679
imp 784 3548
all 11681
imp 11682 89
imp 1476 11683
imp 11684 89
imp 11685 89
imp 780 11686
imp 11687 89
imp 11688 89
all 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 11694 753
spec 11673 593 11674
spec 11695 17 11696
mp 11581 11697 4018
subst 1359 17 51 11698 5585
* 55 5
= 51 11700
imp 11609 753
spec 3052 142 4018
spec 11702 5 11703
mp 11595 11704 4018
subst 843 5 51 11705 5113
* 7048 1
= 51 11707
imp 784 3638
all 11709
imp 11710 89
imp 1476 11711
imp 11712 89
imp 11713 89
imp 780 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
all 11720
imp 11721 89
imp 11722 753
spec 3052 394 4018
spec 11723 1 11724
mp 11609 11725 4018
subst 755 1 51 11726 5438
* 7048 51
= 1 11728
= 11728 1
= 11728 52
refl 11728
law 11732
subst 11731 7048 51 7128 11733
subst 11730 7048 51 7128 11734
subst 11729 11728 51 11735 11733
subst 11708 51 1 11727 11736
subst 11701 51 5 11706 11737
subst 11680 51 17 11699 11738
subst 11620 51 127 11678 11739
intro 11740
intro 11741
intro 11742
intro 11743
gen 11744
gen 11745
gen 11746
gen 11747
mp 11617 11618 11748
imp 955 10193
all 11750
imp 11751 89
imp 4418 11752
imp 11753 89
imp 11754 89
imp 780 11755
imp 11756 89
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
= 7608 914
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
imp 3249 11768
imp 11769 89
+ 7616 930
= 11771 933
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
imp 928 11779
imp 11780 89
imp 11781 89
imp 11770 11782
imp 11783 89
= 6520 947
imp 11785 89
all 11786
imp 11787 89
imp 11788 956
imp 11789 89
imp 11790 89
imp 11784 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 11796 3019
imp 11796 89
imp 11798 753
imp 11799 89
imp 11797 11800
imp 11801 89
= 394 59
imp 11803 89
imp 11802 11804
imp 11805 89
imp 11806 89
imp 11763 11807
imp 11808 89
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
all 11813
= 695 6006
imp 11815 89
all 11816
imp 11817 89
+ 6011 127
= 17 11819
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
imp 11818 11824
imp 11825 89
imp 3702 10017
all 11827
imp 11828 89
imp 11826 11829
imp 11830 89
imp 11831 89
imp 780 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
all 11838
imp 11839 89
= 592 8548
imp 11841 89
all 11842
imp 11843 89
+ 8553 142
= 17 11845
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
imp 11844 11850
imp 11851 89
imp 1267 10372
all 11853
imp 11854 89
imp 11852 11855
imp 11856 89
imp 11857 89
imp 780 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
= 8370 929
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
imp 8369 11871
imp 11872 89
+ 8378 1243
= 11874 1246
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
all 11879
imp 11880 89
imp 11881 89
imp 1241 11882
imp 11883 89
imp 11884 89
imp 11873 11885
imp 11886 89
= 6640 914
imp 11888 89
all 11889
imp 11890 89
imp 11891 1268
imp 11892 89
imp 11893 89
imp 11887 11894
imp 11895 89
imp 11896 89
all 11897
imp 11898 89
imp 11899 2981
imp 11899 89
imp 11901 753
imp 11902 89
imp 11900 11903
imp 11904 89
imp 11905 1367
imp 11906 89
imp 11907 89
imp 11866 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11840 11916
imp 1198 10193
all 11918
imp 11919 89
imp 1194 11920
imp 11921 89
imp 11922 89
imp 780 11923
imp 11924 89
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
all 11929
imp 11930 89
imp 833 10579
all 11932
imp 11933 89
imp 1227 11934
imp 11935 89
imp 11936 89
imp 780 11937
imp 11938 89
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
all 11943
imp 11944 89
= 1312 1242
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
imp 1311 11950
imp 11951 89
+ 1327 7381
= 11953 7384
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
imp 7380 11961
imp 11962 89
imp 11963 89
imp 11952 11964
imp 11965 89
= 1345 929
imp 11967 89
all 11968
imp 11969 89
imp 11970 7324
imp 11971 89
imp 11972 89
imp 11966 11973
imp 11974 89
imp 11975 89
all 11976
imp 11977 89
imp 11978 1359
imp 11978 89
imp 11980 753
imp 11981 89
imp 11979 11982
imp 11983 89
imp 11984 1367
imp 11985 89
imp 11986 89
imp 11945 11987
imp 11988 89
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
imp 11931 11995
all 11996
imp 8261 1137
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
imp 12002 843
imp 12002 89
imp 12004 753
imp 12005 89
imp 12003 12006
imp 12007 89
imp 12008 867
imp 12009 89
imp 12010 89
imp 499 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
all 12017
imp 12018 89
imp 1198 12019
all 12020
imp 12021 89
imp 1194 12022
imp 12023 89
imp 12024 89
imp 780 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
imp 10761 1271
imp 12034 89
imp 12035 89
all 12036
imp 12037 89
imp 12038 843
imp 12038 89
imp 12040 753
imp 12041 89
imp 12039 12042
imp 12043 89
imp 12044 867
imp 12045 89
imp 12046 89
imp 499 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
imp 833 12055
all 12056
imp 12057 89
imp 1227 12058
imp 12059 89
imp 12060 89
imp 780 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
= 1312 3421
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
imp 1311 12074
imp 12075 89
+ 1327 3437
= 12077 3440
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
imp 3435 12085
imp 12086 89
imp 12087 89
imp 12076 12088
imp 12089 89
imp 12090 1353
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
imp 12095 1359
imp 12095 89
imp 12097 753
imp 12098 89
imp 12096 12099
imp 12100 89
imp 12101 1367
imp 12102 89
imp 12103 89
imp 12069 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
imp 12033 12112
all 12113
all 12114
spec 1382 549 4018
spec 12115 542 12116
spec 11997 142 12117
spec 11917 127 12118
mp 11465 12119 4018
* 161 5
= 127 12121
* 1990 17
= 142 12123
imp 7323 10628
all 12125
imp 12126 89
imp 10104 12127
imp 12128 89
imp 12129 89
imp 780 12130
imp 12131 89
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
= 748 947
imp 12139 89
all 12140
imp 12141 89
s 2829
+ 12143 1
= 12144 1242
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
imp 12142 12149
imp 12150 89
* 914 17
+ 12152 7381
= 12153 7384
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
imp 7380 12161
imp 12162 89
imp 12163 89
imp 12151 12164
imp 12165 89
= 10159 6279
imp 12167 89
all 12168
imp 12169 89
imp 12170 9534
imp 12171 89
imp 12172 89
imp 12166 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
imp 12178 2921
imp 12178 89
imp 12180 753
imp 12181 89
imp 12179 12182
imp 12183 89
= 542 59
imp 12185 89
imp 12184 12186
imp 12187 89
imp 12188 89
imp 12138 12189
imp 12190 89
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
all 12195
= 6507 8162
imp 12197 89
all 12198
imp 12199 89
+ 8167 549
= 17 12201
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
imp 12200 12206
imp 12207 89
imp 2837 10254
all 12209
imp 12210 89
imp 12208 12211
imp 12212 89
imp 12213 89
imp 780 12214
imp 12215 89
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
* 12143 5
s 12223
= 695 12224
imp 12225 89
all 12226
imp 12227 89
* 1 12224
+ 12229 127
= 17 12230
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
imp 12228 12235
imp 12236 89
imp 9236 10433
all 12238
imp 12239 89
imp 12237 12240
imp 12241 89
imp 12242 89
imp 780 12243
imp 12244 89
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 3461 10844
all 12252
imp 12253 89
imp 10280 12254
imp 12255 89
imp 12256 89
imp 780 12257
imp 12258 89
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
all 12263
imp 12264 89
= 748 914
imp 12266 89
all 12267
imp 12268 89
s 6264
+ 12270 1
= 12271 3421
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
imp 12269 12276
imp 12277 89
* 929 17
+ 12279 3437
= 12280 3440
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
imp 3435 12288
imp 12289 89
imp 12290 89
imp 12278 12291
imp 12292 89
+ 6264 1
= 12294 3514
imp 12295 89
all 12296
imp 12297 89
imp 12298 3523
imp 12299 89
imp 12300 89
imp 12293 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 12306 3069
imp 12306 89
imp 12308 753
imp 12309 89
imp 12307 12310
imp 12311 89
imp 12312 1367
imp 12313 89
imp 12314 89
imp 12265 12315
imp 12316 89
imp 12317 89
all 12318
imp 12319 89
imp 12320 89
all 12321
imp 12322 89
imp 12251 12323
imp 1198 10628
all 12325
imp 12326 89
imp 1194 12327
imp 12328 89
imp 12329 89
imp 780 12330
imp 12331 89
imp 12332 89
all 12333
imp 12334 89
imp 12335 89
all 12336
imp 12337 89
s 10540
= 592 12339
imp 12340 89
all 12341
imp 12342 89
= 7 12339
imp 12344 89
all 12345
imp 12346 89
imp 12347 89
imp 12343 12348
imp 12349 89
imp 12350 89
imp 10966 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 12356 843
imp 12356 89
imp 12358 753
imp 12359 89
imp 12357 12360
imp 12361 89
imp 12362 867
imp 12363 89
imp 12364 89
imp 499 12365
imp 12366 89
imp 12367 89
all 12368
imp 12369 89
imp 12370 89
all 12371
imp 12372 89
imp 833 12373
all 12374
imp 12375 89
imp 1227 12376
imp 12377 89
imp 12378 89
imp 780 12379
imp 12380 89
imp 12381 89
all 12382
imp 12383 89
imp 12384 89
all 12385
imp 12386 89
= 1312 3436
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
imp 1311 12392
imp 12393 89
+ 1327 7690
= 12395 7693
imp 12396 89
all 12397
imp 12398 89
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
imp 7688 12403
imp 12404 89
imp 12405 89
imp 12394 12406
imp 12407 89
= 1345 10044
imp 12409 89
all 12410
imp 12411 89
imp 12412 10053
imp 12413 89
imp 12414 89
imp 12408 12415
imp 12416 89
imp 12417 89
all 12418
imp 12419 89
imp 12420 1359
imp 12420 89
imp 12422 753
imp 12423 89
imp 12421 12424
imp 12425 89
imp 12426 1367
imp 12427 89
imp 12428 89
imp 12387 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
imp 12434 89
all 12435
imp 12436 89
imp 12338 12437
all 12438
imp 10761 1137
imp 12440 89
imp 12441 89
all 12442
imp 12443 89
imp 12444 843
imp 12444 89
imp 12446 753
imp 12447 89
imp 12445 12448
imp 12449 89
imp 12450 867
imp 12451 89
imp 12452 89
imp 499 12453
imp 12454 89
imp 12455 89
all 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
imp 1198 12461
all 12462
imp 12463 89
imp 1194 12464
imp 12465 89
imp 12466 89
imp 780 12467
imp 12468 89
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
all 12473
imp 12474 89
= 790 10949
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 788 12480
imp 12481 89
= 799 10949
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
imp 752 12487
imp 12488 89
v n22
* 12490 5
+ 807 12491
* 12490 1
+ 51 12493
= 12492 12494
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
imp 12489 12502
imp 12503 89
imp 12504 89
imp 12482 12505
imp 12506 89
imp 12507 1271
imp 12508 89
imp 12509 89
all 12510
imp 12511 89
imp 12512 843
imp 12512 89
imp 12514 753
imp 12515 89
imp 12513 12516
imp 12517 89
imp 12518 867
imp 12519 89
imp 12520 89
imp 499 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
imp 12526 89
all 12527
imp 12528 89
imp 833 12529
all 12530
imp 12531 89
imp 1227 12532
imp 12533 89
imp 12534 89
imp 780 12535
imp 12536 89
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
= 1312 7689
imp 12544 89
all 12545
imp 12546 89
imp 12547 89
imp 1311 12548
imp 12549 89
+ 1327 7858
= 12551 7861
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
imp 7856 12559
imp 12560 89
imp 12561 89
imp 12550 12562
imp 12563 89
imp 12564 1353
imp 12565 89
imp 12566 89
all 12567
imp 12568 89
imp 12569 1359
imp 12569 89
imp 12571 753
imp 12572 89
imp 12570 12573
imp 12574 89
imp 12575 1367
imp 12576 89
imp 12577 89
imp 12543 12578
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
imp 12583 89
all 12584
imp 12585 89
imp 12475 12586
all 12587
all 12588
spec 1382 808 4018
spec 12589 3348 12590
spec 12439 542 12591
spec 12324 142 12592
mp 12222 12593 4018
* 542 142
* 12595 127
= 394 12596
* 549 394
* 12598 142
= 542 12599
imp 7567 10877
all 12601
imp 12602 89
imp 10459 12603
imp 12604 89
imp 12605 89
imp 780 12606
imp 12607 89
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
= 947 914
imp 12615 3621
imp 12615 89
imp 12617 753
imp 12618 89
imp 12616 12619
imp 12620 89
= 549 59
imp 12622 89
imp 12621 12623
imp 12624 89
imp 12625 89
imp 12614 12626
imp 12627 89
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
all 12632
* 12270 5
s 12634
= 6520 12635
imp 12636 89
all 12637
imp 12638 89
* 1 12635
+ 12640 720
= 17 12641
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
imp 12639 12646
imp 12647 89
imp 9533 10504
all 12649
imp 12650 89
imp 12648 12651
imp 12652 89
imp 12653 89
imp 780 12654
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
all 12660
imp 12661 89
s 6279
* 12663 5
s 12664
= 695 12665
imp 12666 89
all 12667
imp 12668 89
* 1 12665
+ 12670 127
= 17 12671
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
imp 12669 12676
imp 12677 89
imp 3522 10675
all 12679
imp 12680 89
imp 12678 12681
imp 12682 89
imp 12683 89
imp 780 12684
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
imp 12689 89
all 12690
imp 12691 89
* 10044 5
s 12693
= 592 12694
imp 12695 89
all 12696
imp 12697 89
* 1 12694
+ 12699 142
= 17 12700
imp 12701 89
all 12702
imp 12703 89
imp 12704 89
imp 12698 12705
imp 12706 89
= 17 7857
= 1 7857
imp 12708 12709
imp 12708 89
imp 12711 753
imp 12712 89
imp 12710 12713
imp 12714 89
imp 12715 867
imp 12716 89
imp 12717 89
imp 499 12718
imp 12719 89
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
all 12724
imp 12725 89
imp 7714 12726
all 12727
imp 12728 89
imp 12707 12729
imp 12730 89
imp 12731 89
imp 780 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
= 914 929
imp 12741 10120
imp 12741 89
imp 12743 753
imp 12744 89
imp 12742 12745
imp 12746 89
imp 12747 1367
imp 12748 89
imp 12749 89
imp 12740 12750
imp 12751 89
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
all 12756
imp 12757 89
imp 12692 12758
imp 1198 10877
all 12760
imp 12761 89
imp 1194 12762
imp 12763 89
imp 12764 89
imp 780 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
imp 12770 89
all 12771
imp 12772 89
= 17 8244
= 1 8244
imp 12774 12775
imp 12774 89
imp 12777 753
imp 12778 89
imp 12776 12779
imp 12780 89
imp 12781 867
imp 12782 89
imp 12783 89
imp 499 12784
imp 12785 89
imp 12786 89
all 12787
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
imp 833 12792
all 12793
imp 12794 89
imp 1227 12795
imp 12796 89
imp 12797 89
imp 780 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
all 12804
imp 12805 89
= 127 1242
imp 12807 10296
imp 12807 89
imp 12809 753
imp 12810 89
imp 12808 12811
imp 12812 89
imp 12813 1367
imp 12814 89
imp 12815 89
imp 12806 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
imp 12773 12824
all 12825
spec 3122 808 4018
spec 12826 720 12827
spec 12759 394 12828
mp 12662 12829 4018
* 720 542
* 12831 394
= 549 12832
* 808 549
* 12834 542
= 720 12835
* 10220 5
s 12837
= 592 12838
imp 12839 89
all 12840
imp 12841 89
* 1 12838
+ 12843 142
= 17 12844
imp 12845 89
all 12846
imp 12847 89
imp 12848 89
imp 12842 12849
imp 12850 89
= 17 10540
= 1 10540
imp 12852 12853
imp 12852 89
imp 12855 753
imp 12856 89
imp 12854 12857
imp 12858 89
imp 12859 867
imp 12860 89
imp 12861 89
imp 499 12862
imp 12863 89
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 8183 12870
all 12871
imp 12872 89
imp 12851 12873
imp 12874 89
imp 12875 89
imp 780 12876
imp 12877 89
imp 12878 89
all 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
= 929 3421
imp 12885 10487
imp 12885 89
imp 12887 753
imp 12888 89
imp 12886 12889
imp 12890 89
= 720 59
imp 12892 89
imp 12891 12893
imp 12894 89
imp 12895 89
imp 12884 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
all 12902
s 3514
* 12904 5
s 12905
= 6640 12906
imp 12907 89
all 12908
imp 12909 89
* 1 12906
+ 12911 808
= 17 12912
imp 12913 89
all 12914
imp 12915 89
imp 12916 89
imp 12910 12917
imp 12918 89
imp 10052 12726
all 12920
imp 12921 89
imp 12919 12922
imp 12923 89
imp 12924 89
imp 780 12925
imp 12926 89
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
s 10044
* 12934 5
s 12935
= 695 12936
imp 12937 89
all 12938
imp 12939 89
* 1 12936
+ 12941 127
= 17 12942
imp 12943 89
all 12944
imp 12945 89
imp 12946 89
imp 12940 12947
imp 12948 89
imp 10228 12792
all 12950
imp 12951 89
imp 12949 12952
imp 12953 89
imp 12954 89
imp 780 12955
imp 12956 89
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
* 10399 5
s 12964
= 592 12965
imp 12966 89
all 12967
imp 12968 89
* 1 12965
+ 12970 142
= 17 12971
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
imp 12969 12976
imp 12977 89
= 17 10744
= 1 10744
imp 12979 12980
imp 12979 89
imp 12982 753
imp 12983 89
imp 12981 12984
imp 12985 89
imp 12986 867
imp 12987 89
imp 12988 89
imp 499 12989
imp 12990 89
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
all 12995
imp 12996 89
imp 8269 12997
all 12998
imp 12999 89
imp 12978 13000
imp 13001 89
imp 13002 89
imp 780 13003
imp 13004 89
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
= 1242 3436
imp 13012 10658
imp 13012 89
imp 13014 753
imp 13015 89
imp 13013 13016
imp 13017 89
imp 13018 1367
imp 13019 89
imp 13020 89
imp 13011 13021
imp 13022 89
imp 13023 89
all 13024
imp 13025 89
imp 13026 89
all 13027
imp 13028 89
imp 12963 13029
imp 1198 12870
all 13031
imp 13032 89
imp 1194 13033
imp 13034 89
imp 13035 89
imp 780 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
= 17 10949
= 1 10949
imp 13045 13046
imp 13045 89
imp 13048 753
imp 13049 89
imp 13047 13050
imp 13051 89
imp 13052 867
imp 13053 89
imp 13054 89
imp 499 13055
imp 13056 89
imp 13057 89
all 13058
imp 13059 89
imp 13060 89
all 13061
imp 13062 89
imp 833 13063
all 13064
imp 13065 89
imp 1227 13066
imp 13067 89
imp 13068 89
imp 780 13069
imp 13070 89
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
all 13075
imp 13076 89
= 127 7689
imp 13078 10860
imp 13078 89
imp 13080 753
imp 13081 89
imp 13079 13082
imp 13083 89
imp 13084 1367
imp 13085 89
imp 13086 89
imp 13077 13087
imp 13088 89
imp 13089 89
all 13090
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
imp 13044 13095
all 13096
spec 3122 929 4018
spec 13097 947 13098
spec 13030 542 13099
mp 12933 13100 4018
* 947 720
* 13102 549
= 808 13103
* 914 808
* 13105 720
= 947 13106
* 1 947
* 13108 808
= 914 13109
* 549 542
refl 914
law 13112
subst 10120 914 13111 4018 13113
* 3287 947
* 13115 808
= 1 13116
* 394 142
refl 947
law 13119
subst 3621 947 13118 4018 13120
* 542 394
* 3287 1
* 13123 808
= 13122 13124
refl 808
law 13126
subst 3576 808 378 4018 13127
* 3287 1050
* 13129 1
= 13122 13130
refl 720
law 13132
subst 3069 720 59 4018 13133
* 13129 69
= 5148 13135
* 1988 5
= 3302 12838
imp 13138 89
all 13139
imp 13140 89
+ 12843 542
= 17 13142
imp 13143 89
all 13144
imp 13145 89
imp 13146 89
imp 13141 13147
imp 13148 89
imp 8183 12792
all 13150
imp 13151 89
imp 13149 13152
imp 13153 89
imp 13154 89
imp 780 13155
imp 13156 89
imp 13157 89
all 13158
imp 13159 89
imp 13160 89
all 13161
imp 13162 89
= 6520 12838
imp 13164 89
all 13165
imp 13166 89
+ 12843 720
= 17 13168
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
imp 13167 13173
imp 13174 89
= 790 12490
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
imp 788 13180
imp 13181 89
= 799 12490
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
imp 752 13187
imp 13188 89
v n23
* 13190 5
+ 807 13191
* 13190 1
+ 51 13193
= 13192 13194
imp 13195 89
all 13196
imp 13197 89
imp 13198 89
all 13199
imp 13200 89
imp 13201 89
imp 13189 13202
imp 13203 89
imp 13204 89
imp 13182 13205
imp 13206 89
s 10949
= 592 13208
imp 13209 89
all 13210
imp 13211 89
= 7 13208
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
imp 13212 13217
imp 13218 89
imp 13219 89
imp 13207 13220
imp 13221 89
imp 13222 89
all 13223
imp 13224 89
imp 13225 843
imp 13225 89
imp 13227 753
imp 13228 89
imp 13226 13229
imp 13230 89
imp 13231 867
imp 13232 89
imp 13233 89
imp 499 13234
imp 13235 89
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
all 13240
imp 13241 89
imp 8183 13242
all 13243
imp 13244 89
imp 13175 13245
imp 13246 89
imp 13247 89
imp 780 13248
imp 13249 89
imp 13250 89
all 13251
imp 13252 89
imp 13253 89
all 13254
imp 13255 89
= 10159 12838
imp 13257 89
all 13258
imp 13259 89
+ 12843 947
= 17 13261
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
imp 13260 13266
imp 13267 89
= 592 10949
imp 13269 89
all 13270
imp 13271 89
= 7 10949
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
imp 13272 13277
imp 13278 89
imp 13279 89
imp 13207 13280
imp 13281 89
imp 13282 89
all 13283
imp 13284 89
imp 13285 843
imp 13285 89
imp 13287 753
imp 13288 89
imp 13286 13289
imp 13290 89
imp 13291 867
imp 13292 89
imp 13293 89
imp 499 13294
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
imp 8183 13302
all 13303
imp 13304 89
imp 13268 13305
imp 13306 89
imp 13307 89
imp 780 13308
imp 13309 89
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
all 13314
imp 13315 89
= 12294 12965
imp 13317 89
all 13318
imp 13319 89
+ 12970 914
= 17 13321
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
imp 13320 13326
imp 13327 89
= 790 13190
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
imp 788 13333
imp 13334 89
= 799 13190
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
imp 752 13340
imp 13341 89
v n24
* 13343 5
+ 807 13344
* 13343 1
+ 51 13346
= 13345 13347
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
imp 13342 13355
imp 13356 89
imp 13357 89
imp 13335 13358
imp 13359 89
= 592 12490
imp 13361 89
all 13362
imp 13363 89
= 7 12490
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
imp 13364 13369
imp 13370 89
imp 13371 89
imp 13360 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
imp 13377 843
imp 13377 89
imp 13379 753
imp 13380 89
imp 13378 13381
imp 13382 89
imp 13383 867
imp 13384 89
imp 13385 89
imp 499 13386
imp 13387 89
imp 13388 89
all 13389
imp 13390 89
imp 13391 89
all 13392
imp 13393 89
imp 8269 13394
all 13395
imp 13396 89
imp 13328 13397
imp 13398 89
imp 13399 89
imp 780 13400
imp 13401 89
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
= 6640 12965
imp 13409 89
all 13410
imp 13411 89
+ 12970 808
= 17 13413
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
imp 13412 13418
imp 13419 89
s 12490
= 592 13421
imp 13422 89
all 13423
imp 13424 89
= 7 13421
imp 13426 89
all 13427
imp 13428 89
imp 13429 89
imp 13425 13430
imp 13431 89
imp 13432 89
imp 13360 13433
imp 13434 89
imp 13435 89
all 13436
imp 13437 89
imp 13438 843
imp 13438 89
imp 13440 753
imp 13441 89
imp 13439 13442
imp 13443 89
imp 13444 867
imp 13445 89
imp 13446 89
imp 499 13447
imp 13448 89
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
all 13453
imp 13454 89
imp 8269 13455
all 13456
imp 13457 89
imp 13420 13458
imp 13459 89
imp 13460 89
imp 780 13461
imp 13462 89
imp 13463 89
all 13464
imp 13465 89
imp 13466 89
all 13467
imp 13468 89
= 6507 12965
imp 13470 89
all 13471
imp 13472 89
+ 12970 549
= 17 13474
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
imp 13473 13479
imp 13480 89
imp 8269 12870
all 13482
imp 13483 89
imp 13481 13484
imp 13485 89
imp 13486 89
imp 780 13487
imp 13488 89
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
all 13493
imp 13494 89
= 695 12965
imp 13496 89
all 13497
imp 13498 89
+ 12970 127
= 17 13500
imp 13501 89
all 13502
imp 13503 89
imp 13504 89
imp 13499 13505
imp 13506 89
imp 13507 13000
imp 13508 89
imp 13509 89
imp 780 13510
imp 13511 89
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
all 13516
imp 13517 89
* 720 142
* 13519 1
= 542 13520
imp 13518 13521
imp 13495 13522
imp 13469 13523
imp 13408 13524
+ 6279 1
* 10594 5
s 13527
= 13526 13528
imp 13529 89
all 13530
imp 13531 89
* 1 13528
+ 13533 929
= 17 13534
imp 13535 89
all 13536
imp 13537 89
imp 13538 89
imp 13532 13539
imp 13540 89
= 790 13343
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
imp 788 13546
imp 13547 89
= 799 13343
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
imp 752 13553
imp 13554 89
v n25
* 13556 5
+ 807 13557
* 13556 1
+ 51 13559
= 13558 13560
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
all 13565
imp 13566 89
imp 13567 89
imp 13555 13568
imp 13569 89
imp 13570 89
imp 13548 13571
imp 13572 89
= 592 13190
imp 13574 89
all 13575
imp 13576 89
= 7 13190
imp 13578 89
all 13579
imp 13580 89
imp 13581 89
imp 13577 13582
imp 13583 89
imp 13584 89
imp 13573 13585
imp 13586 89
imp 13587 89
all 13588
imp 13589 89
imp 13590 843
imp 13590 89
imp 13592 753
imp 13593 89
imp 13591 13594
imp 13595 89
imp 13596 867
imp 13597 89
imp 13598 89
imp 499 13599
imp 13600 89
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
imp 10769 13607
all 13608
imp 13609 89
imp 13541 13610
imp 13611 89
imp 13612 89
imp 780 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
all 13619
imp 13620 89
= 10159 13528
imp 13622 89
all 13623
imp 13624 89
+ 13533 947
= 17 13626
imp 13627 89
all 13628
imp 13629 89
imp 13630 89
imp 13625 13631
imp 13632 89
s 13190
= 592 13634
imp 13635 89
all 13636
imp 13637 89
= 7 13634
imp 13639 89
all 13640
imp 13641 89
imp 13642 89
imp 13638 13643
imp 13644 89
imp 13645 89
imp 13573 13646
imp 13647 89
imp 13648 89
all 13649
imp 13650 89
imp 13651 843
imp 13651 89
imp 13653 753
imp 13654 89
imp 13652 13655
imp 13656 89
imp 13657 867
imp 13658 89
imp 13659 89
imp 499 13660
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
imp 13665 89
all 13666
imp 13667 89
imp 10769 13668
all 13669
imp 13670 89
imp 13633 13671
imp 13672 89
imp 13673 89
imp 780 13674
imp 13675 89
imp 13676 89
all 13677
imp 13678 89
imp 13679 89
all 13680
imp 13681 89
= 592 13528
imp 13683 89
all 13684
imp 13685 89
+ 13533 142
= 17 13687
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
imp 13686 13692
imp 13693 89
imp 10769 12997
all 13695
imp 13696 89
imp 13694 13697
imp 13698 89
imp 13699 89
imp 780 13700
imp 13701 89
imp 13702 89
all 13703
imp 13704 89
imp 13705 89
all 13706
imp 13707 89
= 695 13528
imp 13709 89
all 13710
imp 13711 89
+ 13533 127
= 17 13713
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
imp 13712 13718
imp 13719 89
imp 10769 13063
all 13721
imp 13722 89
imp 13720 13723
imp 13724 89
imp 13725 89
imp 780 13726
imp 13727 89
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
all 13732
imp 13733 89
* 809 1
= 549 13735
imp 13734 13736
imp 13708 13737
imp 13682 13738
imp 13621 13739
all 13740
+ 3514 1
* 10810 5
s 13743
= 13742 13744
imp 13745 89
all 13746
imp 13747 89
* 1 13744
+ 13749 1242
= 17 13750
imp 13751 89
all 13752
imp 13753 89
imp 13754 89
imp 13748 13755
imp 13756 89
= 7 10540
imp 13758 89
all 13759
imp 13760 89
= 790 13556
imp 13762 89
all 13763
imp 13764 89
imp 13765 89
imp 788 13766
imp 13767 89
= 799 13556
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
imp 752 13773
imp 13774 89
v n26
* 13776 5
+ 807 13777
* 13776 1
+ 51 13779
= 13778 13780
imp 13781 89
all 13782
imp 13783 89
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
imp 13775 13788
imp 13789 89
imp 13790 89
imp 13768 13791
imp 13792 89
= 592 13343
imp 13794 89
all 13795
imp 13796 89
= 7 13343
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
imp 13797 13802
imp 13803 89
imp 13804 89
imp 13793 13805
imp 13806 89
imp 13807 89
all 13808
imp 13809 89
imp 13810 843
imp 13810 89
imp 13812 753
imp 13813 89
imp 13811 13814
imp 13815 89
imp 13816 867
imp 13817 89
imp 13818 89
imp 499 13819
imp 13820 89
imp 13821 89
all 13822
imp 13823 89
imp 13824 89
all 13825
imp 13826 89
imp 13761 13827
all 13828
imp 13829 89
imp 13757 13830
imp 13831 89
imp 13832 89
imp 780 13833
imp 13834 89
imp 13835 89
all 13836
imp 13837 89
imp 13838 89
all 13839
imp 13840 89
= 1345 13744
imp 13842 89
all 13843
imp 13844 89
+ 13749 394
= 17 13846
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
imp 13845 13851
imp 13852 89
s 13343
= 592 13854
imp 13855 89
all 13856
imp 13857 89
= 7 13854
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
imp 13858 13863
imp 13864 89
imp 13865 89
imp 13793 13866
imp 13867 89
imp 13868 89
all 13869
imp 13870 89
imp 13871 843
imp 13871 89
imp 13873 753
imp 13874 89
imp 13872 13875
imp 13876 89
imp 13877 867
imp 13878 89
imp 13879 89
imp 499 13880
imp 13881 89
imp 13882 89
all 13883
imp 13884 89
imp 13885 89
all 13886
imp 13887 89
imp 13761 13888
all 13889
imp 13890 89
imp 13853 13891
imp 13892 89
imp 13893 89
imp 780 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
= 592 13744
imp 13903 89
all 13904
imp 13905 89
+ 13749 142
= 17 13907
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
imp 13906 13912
imp 13913 89
imp 13761 13063
all 13915
imp 13916 89
imp 13914 13917
imp 13918 89
imp 13919 89
imp 780 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
= 695 13744
imp 13929 89
all 13930
imp 13931 89
+ 13749 127
= 17 13933
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
imp 13932 13938
imp 13939 89
= 17 12490
= 1 12490
imp 13941 13942
imp 13941 89
imp 13944 753
imp 13945 89
imp 13943 13946
imp 13947 89
imp 13948 867
imp 13949 89
imp 13950 89
imp 499 13951
imp 13952 89
imp 13953 89
all 13954
imp 13955 89
imp 13956 89
all 13957
imp 13958 89
imp 13761 13959
all 13960
imp 13961 89
imp 13940 13962
imp 13963 89
imp 13964 89
imp 780 13965
imp 13966 89
imp 13967 89
all 13968
imp 13969 89
imp 13970 89
all 13971
imp 13972 89
* 1491 1
= 17 13974
imp 13973 13975
imp 13928 13976
imp 13902 13977
imp 13841 13978
all 13979
all 13980
* 12339 5
s 13982
= 3302 13983
imp 13984 89
all 13985
imp 13986 89
* 1 13983
+ 13988 542
= 17 13989
imp 13990 89
all 13991
imp 13992 89
imp 13993 89
imp 13987 13994
imp 13995 89
= 7 10744
imp 13997 89
all 13998
imp 13999 89
= 790 13776
imp 14001 89
all 14002
imp 14003 89
imp 14004 89
imp 788 14005
imp 14006 89
= 799 13776
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
imp 752 14012
imp 14013 89
v n27
* 14015 5
+ 807 14016
* 14015 1
+ 51 14018
= 14017 14019
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
imp 14014 14027
imp 14028 89
imp 14029 89
imp 14007 14030
imp 14031 89
= 592 13556
imp 14033 89
all 14034
imp 14035 89
= 7 13556
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
imp 14036 14041
imp 14042 89
imp 14043 89
imp 14032 14044
imp 14045 89
imp 14046 89
all 14047
imp 14048 89
imp 14049 843
imp 14049 89
imp 14051 753
imp 14052 89
imp 14050 14053
imp 14054 89
imp 14055 867
imp 14056 89
imp 14057 89
imp 499 14058
imp 14059 89
imp 14060 89
all 14061
imp 14062 89
imp 14063 89
all 14064
imp 14065 89
imp 14000 14066
all 14067
imp 14068 89
imp 13996 14069
imp 14070 89
imp 14071 89
imp 780 14072
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
all 14078
imp 14079 89
= 1345 13983
imp 14081 89
all 14082
imp 14083 89
+ 13988 394
= 17 14085
imp 14086 89
all 14087
imp 14088 89
imp 14089 89
imp 14084 14090
imp 14091 89
s 13556
= 592 14093
imp 14094 89
all 14095
imp 14096 89
= 7 14093
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
imp 14097 14102
imp 14103 89
imp 14104 89
imp 14032 14105
imp 14106 89
imp 14107 89
all 14108
imp 14109 89
imp 14110 843
imp 14110 89
imp 14112 753
imp 14113 89
imp 14111 14114
imp 14115 89
imp 14116 867
imp 14117 89
imp 14118 89
imp 499 14119
imp 14120 89
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
all 14125
imp 14126 89
imp 14000 14127
all 14128
imp 14129 89
imp 14092 14130
imp 14131 89
imp 14132 89
imp 780 14133
imp 14134 89
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
all 14139
imp 14140 89
= 592 13983
imp 14142 89
all 14143
imp 14144 89
+ 13988 142
= 17 14146
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
imp 14145 14151
imp 14152 89
imp 14000 13959
all 14154
imp 14155 89
imp 14153 14156
imp 14157 89
imp 14158 89
imp 780 14159
imp 14160 89
imp 14161 89
all 14162
imp 14163 89
imp 14164 89
all 14165
imp 14166 89
= 695 13983
imp 14168 89
all 14169
imp 14170 89
+ 13988 127
= 17 14172
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
imp 14171 14177
imp 14178 89
= 17 13190
= 1 13190
imp 14180 14181
imp 14180 89
imp 14183 753
imp 14184 89
imp 14182 14185
imp 14186 89
imp 14187 867
imp 14188 89
imp 14189 89
imp 499 14190
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
imp 14000 14198
all 14199
imp 14200 89
imp 14179 14201
imp 14202 89
imp 14203 89
imp 780 14204
imp 14205 89
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
all 14210
imp 14211 89
imp 14212 3390
imp 14167 14213
imp 14141 14214
imp 14080 14215
all 14216
all 14217
all 14218
spec 14219 549 4018
spec 13981 394 14220
spec 13741 127 14221
spec 13525 5 14222
mp 13316 14223 4018
mp 13256 14224 4018
mp 13163 14225 4018
mp 12884 14226 4018
subst 3019 394 13137 14227 8102
* 13519 17
* 14229 1
= 14230 13135
* 1327 1
= 929 1242
imp 14233 10295
imp 14233 89
imp 14235 3369
imp 14236 89
imp 14234 14237
imp 14238 89
= 748 3421
imp 14240 89
all 14241
imp 14242 89
+ 12934 1
= 14244 7857
imp 14245 89
all 14246
imp 14247 89
imp 14248 89
imp 14243 14249
imp 14250 89
* 3436 17
+ 14252 8245
= 14253 8248
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
imp 8243 14261
imp 14262 89
imp 14263 89
imp 14251 14264
imp 14265 89
+ 10044 1
= 14267 10399
imp 14268 89
all 14269
imp 14270 89
imp 14271 10408
imp 14272 89
imp 14273 89
imp 14266 14274
imp 14275 89
imp 14276 89
all 14277
imp 14278 89
= 142 929
imp 14279 14280
imp 14279 89
= 142 51
imp 14282 14283
imp 14284 89
imp 14281 14285
imp 14286 89
= 14267 7689
imp 14288 89
all 14289
imp 14290 89
imp 14291 8184
imp 14292 89
imp 14293 89
imp 14266 14294
imp 14295 89
imp 14296 89
all 14297
imp 14298 89
= 542 929
imp 14299 14300
imp 14299 89
= 542 51
imp 14302 14303
imp 14304 89
imp 14301 14305
imp 14306 89
= 14267 3436
imp 14308 89
all 14309
imp 14310 89
= 748 3436
imp 14312 89
all 14313
imp 14314 89
s 10220
+ 14316 1
= 14317 7689
imp 14318 89
all 14319
imp 14320 89
imp 14321 89
imp 14315 14322
imp 14323 89
= 14244 7689
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
imp 14243 14329
imp 14330 89
* 7689 3436
+ 14332 7858
= 14333 7861
imp 14334 89
all 14335
imp 14336 89
imp 14337 89
all 14338
imp 14339 89
imp 14340 89
imp 14331 14341
imp 14342 89
imp 14343 89
imp 14324 14344
imp 14345 89
= 748 7689
imp 14347 89
all 14348
imp 14349 89
= 59 7857
imp 14351 89
all 14352
imp 14353 89
imp 754 10860
imp 14354 14355
all 14356
imp 14357 89
imp 14350 14358
imp 14359 89
= 748 7857
imp 14361 89
all 14362
imp 14363 89
= 59 8244
imp 14365 89
all 14366
imp 14367 89
imp 754 12709
imp 14368 14369
all 14370
imp 14371 89
imp 14364 14372
imp 14373 89
s 10399
+ 14375 1
= 14376 7857
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
imp 14350 14381
imp 14382 89
= 14317 7857
imp 14384 89
all 14385
imp 14386 89
imp 14387 89
imp 14315 14388
imp 14389 89
* 7857 7689
+ 14391 8245
= 14392 8248
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
imp 14399 89
imp 14390 14400
imp 14401 89
imp 14402 89
imp 14383 14403
imp 14404 89
+ 10220 1
= 14406 7689
imp 14407 89
all 14408
imp 14409 89
= 14317 8244
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
imp 14315 14415
imp 14416 89
* 7689 17
+ 14418 10541
= 14419 10544
imp 14420 89
all 14421
imp 14422 89
imp 14423 89
all 14424
imp 14425 89
imp 14426 89
imp 10539 14427
imp 14428 89
imp 14429 89
imp 14417 14430
imp 14431 89
= 14406 7857
imp 14433 89
all 14434
imp 14435 89
imp 14436 8270
imp 14437 89
imp 14438 89
imp 14432 14439
imp 14440 89
imp 14441 89
all 14442
imp 14443 89
= 549 1242
imp 14444 14445
imp 14444 89
= 549 51
imp 14447 14448
imp 14449 89
imp 14446 14450
imp 14451 89
= 14406 10594
imp 14453 89
all 14454
imp 14455 89
imp 14456 10603
imp 14457 89
imp 14458 89
imp 14432 14459
imp 14460 89
imp 14461 89
all 14462
imp 14463 89
= 394 1242
imp 14464 14465
imp 14464 89
= 394 51
imp 14467 14468
imp 14469 89
imp 14466 14470
imp 14471 89
= 1242 3421
= 127 3421
imp 14473 14474
imp 14473 89
imp 14476 3343
imp 14477 89
imp 14475 14478
imp 14479 89
* 1988 1
= 394 14481
imp 13018 14482
imp 14480 14483
imp 14472 14484
imp 14452 14485
imp 14410 14486
imp 14405 14487
imp 14374 14488
= 748 8244
imp 14490 89
all 14491
imp 14492 89
= 59 10540
imp 14494 89
all 14495
imp 14496 89
imp 754 12775
imp 14497 14498
all 14499
imp 14500 89
imp 14493 14501
imp 14502 89
s 10594
+ 14504 1
= 14505 8244
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
imp 14364 14510
imp 14511 89
= 14376 8244
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
imp 14350 14517
imp 14518 89
* 8244 7857
+ 14520 10541
= 14521 10544
imp 14522 89
all 14523
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
imp 14528 89
imp 14519 14529
imp 14530 89
imp 14531 89
imp 14512 14532
imp 14533 89
+ 10399 1
= 14535 7857
imp 14536 89
all 14537
imp 14538 89
= 14376 10540
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
imp 14350 14544
imp 14545 89
* 7857 17
+ 14547 10745
= 14548 10748
imp 14549 89
all 14550
imp 14551 89
imp 14552 89
all 14553
imp 14554 89
imp 14555 89
imp 10743 14556
imp 14557 89
imp 14558 89
imp 14546 14559
imp 14560 89
= 14535 8244
imp 14562 89
all 14563
imp 14564 89
imp 14565 10770
imp 14566 89
imp 14567 89
imp 14561 14568
imp 14569 89
imp 14570 89
all 14571
imp 14572 89
= 720 3421
imp 14573 14574
imp 14573 89
= 720 51
imp 14576 14577
imp 14578 89
imp 14575 14579
imp 14580 89
= 14535 10810
imp 14582 89
all 14583
imp 14584 89
imp 14585 10819
imp 14586 89
imp 14587 89
imp 14561 14588
imp 14589 89
imp 14590 89
all 14591
imp 14592 89
= 542 3421
imp 14593 14594
imp 14593 89
imp 14596 14303
imp 14597 89
imp 14595 14598
imp 14599 89
= 3421 3436
= 5 3436
imp 14601 14602
imp 14601 89
imp 14604 2793
imp 14605 89
imp 14603 14606
imp 14607 89
= 3421 7689
imp 14609 10860
imp 14609 89
imp 14611 753
imp 14612 89
imp 14610 14613
imp 14614 89
* 1328 1
= 542 14616
imp 14615 14617
imp 14608 14618
imp 14600 14619
imp 14581 14620
imp 14539 14621
imp 14534 14622
imp 14503 14623
all 14624
= 748 10540
imp 14626 89
all 14627
imp 14628 89
= 59 10744
imp 14630 89
all 14631
imp 14632 89
imp 754 12853
imp 14633 14634
all 14635
imp 14636 89
imp 14629 14637
imp 14638 89
s 10810
+ 14640 1
= 14641 10540
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
imp 14493 14646
imp 14647 89
= 14505 10540
imp 14649 89
all 14650
imp 14651 89
imp 14652 89
imp 14364 14653
imp 14654 89
* 10540 8244
+ 14656 10745
= 14657 10748
imp 14658 89
all 14659
imp 14660 89
imp 14661 89
all 14662
imp 14663 89
imp 14664 89
imp 14655 14665
imp 14666 89
imp 14667 89
imp 14648 14668
imp 14669 89
+ 10594 1
= 14671 8244
imp 14672 89
all 14673
imp 14674 89
= 14505 10744
imp 14676 89
all 14677
imp 14678 89
imp 14679 89
imp 14364 14680
imp 14681 89
* 8244 17
+ 14683 10950
= 14684 10953
imp 14685 89
all 14686
imp 14687 89
imp 14688 89
all 14689
imp 14690 89
imp 14691 89
imp 10948 14692
imp 14693 89
imp 14694 89
imp 14682 14695
imp 14696 89
= 14671 10540
imp 14698 89
all 14699
imp 14700 89
imp 13761 89
imp 14701 14702
imp 14703 89
imp 14704 89
imp 14697 14705
imp 14706 89
imp 14707 89
all 14708
imp 14709 89
= 808 3436
imp 14710 14711
imp 14710 89
= 808 51
imp 14713 14714
imp 14715 89
imp 14712 14716
imp 14717 89
= 14671 12339
imp 14719 89
all 14720
imp 14721 89
imp 14722 12348
imp 14723 89
imp 14724 89
imp 14697 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 14730 10657
imp 14730 89
imp 14732 3369
imp 14733 89
imp 14731 14734
imp 14735 89
= 3436 7689
= 5 7689
imp 14737 14738
imp 14737 89
imp 14740 2793
imp 14741 89
imp 14739 14742
imp 14743 89
= 3436 7857
imp 14745 12709
imp 14745 89
imp 14747 753
imp 14748 89
imp 14746 14749
imp 14750 89
= 17 13735
imp 14751 14752
imp 14744 14753
imp 14736 14754
imp 14718 14755
imp 14675 14756
imp 14670 14757
imp 14639 14758
all 14759
all 14760
= 748 10744
imp 14762 89
all 14763
imp 14764 89
= 59 10949
imp 14766 89
all 14767
imp 14768 89
imp 754 12980
imp 14769 14770
all 14771
imp 14772 89
imp 14765 14773
imp 14774 89
s 12339
+ 14776 1
= 14777 10744
imp 14778 89
all 14779
imp 14780 89
imp 14781 89
imp 14629 14782
imp 14783 89
= 14641 10744
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
imp 14493 14789
imp 14790 89
* 10744 10540
+ 14792 10950
= 14793 10953
imp 14794 89
all 14795
imp 14796 89
imp 14797 89
all 14798
imp 14799 89
imp 14800 89
imp 14791 14801
imp 14802 89
imp 14803 89
imp 14784 14804
imp 14805 89
+ 10810 1
= 14807 10540
imp 14808 89
all 14809
imp 14810 89
= 14641 10949
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
imp 14493 14816
imp 14817 89
* 10540 17
+ 14819 12491
= 14820 12494
imp 14821 89
all 14822
imp 14823 89
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
imp 12489 14828
imp 14829 89
imp 14830 89
imp 14818 14831
imp 14832 89
= 14807 10744
imp 14834 89
all 14835
imp 14836 89
imp 14000 89
imp 14837 14838
imp 14839 89
imp 14840 89
imp 14833 14841
imp 14842 89
imp 14843 89
all 14844
imp 14845 89
imp 14846 13078
imp 14846 89
imp 14848 3343
imp 14849 89
imp 14847 14850
imp 14851 89
s 10744
= 14807 14853
imp 14854 89
all 14855
imp 14856 89
= 7 14853
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
imp 14857 14862
imp 14863 89
imp 14864 89
imp 14833 14865
imp 14866 89
imp 14867 89
all 14868
imp 14869 89
imp 14870 10859
imp 14870 89
imp 14872 3369
imp 14873 89
imp 14871 14874
imp 14875 89
= 7689 7857
= 5 7857
imp 14877 14878
imp 14877 89
imp 14880 2793
imp 14881 89
imp 14879 14882
imp 14883 89
= 7689 8244
imp 14885 12775
imp 14885 89
imp 14887 753
imp 14888 89
imp 14886 14889
imp 14890 89
imp 14891 3390
imp 14884 14892
imp 14876 14893
imp 14852 14894
imp 14811 14895
imp 14806 14896
imp 14775 14897
all 14898
all 14899
all 14900
= 748 10949
imp 14902 89
all 14903
imp 14904 89
= 59 12490
imp 14906 89
all 14907
imp 14908 89
imp 754 13046
imp 14909 14910
all 14911
imp 14912 89
imp 14905 14913
imp 14914 89
s 14853
+ 14916 1
= 14917 10949
imp 14918 89
all 14919
imp 14920 89
imp 14921 89
imp 14765 14922
imp 14923 89
= 14777 10949
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
imp 14629 14929
imp 14930 89
* 10949 10744
+ 14932 12491
= 14933 12494
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
all 14938
imp 14939 89
imp 14940 89
imp 14931 14941
imp 14942 89
imp 14943 89
imp 14924 14944
imp 14945 89
+ 12339 1
= 14947 10744
imp 14948 89
all 14949
imp 14950 89
= 3279 12490
imp 14952 89
all 14953
imp 14954 89
imp 14955 89
imp 3277 14956
imp 14957 89
+ 3314 13191
= 14959 13194
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
imp 13189 14967
imp 14968 89
imp 14969 89
imp 14958 14970
imp 14971 89
= 3302 10949
imp 14973 89
all 14974
imp 14975 89
imp 14976 13277
imp 14977 89
imp 14978 89
imp 14972 14979
imp 14980 89
imp 14981 89
all 14982
imp 14983 89
imp 14984 3101
imp 14984 89
imp 14986 3343
imp 14987 89
imp 14985 14988
imp 14989 89
= 3302 13208
imp 14991 89
all 14992
imp 14993 89
imp 14994 13217
imp 14995 89
imp 14996 89
imp 14972 14997
imp 14998 89
imp 14999 89
all 15000
imp 15001 89
imp 15002 3366
imp 15002 89
imp 15004 3369
imp 15005 89
imp 15003 15006
imp 15007 89
= 142 8244
= 5 8244
imp 15009 15010
imp 15009 89
imp 15012 2793
imp 15013 89
imp 15011 15014
imp 15015 89
= 142 10540
imp 15017 12853
imp 15017 89
imp 15019 753
imp 15020 89
imp 15018 15021
imp 15022 89
imp 15023 3390
imp 15016 15024
imp 15008 15025
imp 14990 15026
imp 14951 15027
imp 14946 15028
imp 14915 15029
all 15030
all 15031
all 15032
all 15033
= 748 12490
imp 15035 89
all 15036
imp 15037 89
= 59 13190
imp 15039 89
all 15040
imp 15041 89
imp 754 13942
imp 15042 15043
all 15044
imp 15045 89
imp 15038 15046
imp 15047 89
s 13208
+ 15049 1
= 15050 12490
imp 15051 89
all 15052
imp 15053 89
imp 15054 89
imp 14905 15055
imp 15056 89
* 12490 549
+ 15058 13191
= 15059 13194
imp 15060 89
all 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
imp 15066 89
imp 14958 15067
imp 15068 89
imp 15069 89
imp 15057 15070
imp 15071 89
= 3279 13190
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
imp 3277 15077
imp 15078 89
+ 3314 13344
= 15080 13347
imp 15081 89
all 15082
imp 15083 89
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
imp 13342 15088
imp 15089 89
imp 15090 89
imp 15079 15091
imp 15092 89
= 3302 12490
imp 15094 89
all 15095
imp 15096 89
imp 15097 13369
imp 15098 89
imp 15099 89
imp 15093 15100
imp 15101 89
imp 15102 89
all 15103
imp 15104 89
imp 15105 3101
imp 15105 89
imp 15107 3343
imp 15108 89
imp 15106 15109
imp 15110 89
= 3302 13421
imp 15112 89
all 15113
imp 15114 89
imp 15115 13430
imp 15116 89
imp 15117 89
imp 15093 15118
imp 15119 89
imp 15120 89
all 15121
imp 15122 89
imp 15123 3366
imp 15123 89
imp 15125 3369
imp 15126 89
imp 15124 15127
imp 15128 89
= 142 10744
imp 15130 12980
imp 15130 89
imp 15132 753
imp 15133 89
imp 15131 15134
imp 15135 89
imp 15136 3390
imp 3381 15137
imp 15129 15138
imp 15111 15139
imp 14976 15140
imp 15072 15141
imp 15048 15142
all 15143
all 15144
all 15145
all 15146
all 15147
= 748 13190
imp 15149 89
all 15150
imp 15151 89
= 59 13343
imp 15153 89
all 15154
imp 15155 89
imp 754 14181
imp 15156 15157
all 15158
imp 15159 89
imp 15152 15160
imp 15161 89
= 3266 13190
imp 15163 89
all 15164
imp 15165 89
imp 15166 89
imp 3263 15167
imp 15168 89
+ 3287 13344
= 15170 13347
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
imp 15079 15178
imp 15179 89
imp 15180 89
imp 15169 15181
imp 15182 89
= 3279 13343
imp 15184 89
all 15185
imp 15186 89
imp 15187 89
imp 3277 15188
imp 15189 89
+ 3314 13557
= 15191 13560
imp 15192 89
all 15193
imp 15194 89
imp 15195 89
all 15196
imp 15197 89
imp 15198 89
imp 13555 15199
imp 15200 89
imp 15201 89
imp 15190 15202
imp 15203 89
imp 15204 3335
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
imp 15209 3101
imp 15209 89
imp 15211 3343
imp 15212 89
imp 15210 15213
imp 15214 89
imp 15204 3360
imp 15216 89
imp 15217 89
all 15218
imp 15219 89
imp 15220 3366
imp 15220 89
imp 15222 3369
imp 15223 89
imp 15221 15224
imp 15225 89
imp 15226 3392
imp 15215 15227
imp 3306 15228
imp 15183 15229
imp 15162 15230
all 15231
all 15232
all 15233
all 15234
all 15235
all 15236
spec 3404 3436 4018
spec 15237 3421 15238
spec 15148 1242 15239
spec 15034 929 15240
spec 14901 542 15241
spec 14761 142 15242
spec 14625 17 15243
spec 14489 1 15244
mp 14360 15245 4018
mp 14346 15246 4018
mp 14311 15247 4018
mp 14307 15248 4018
mp 14287 15249 4018
mp 14239 15250 4018
mp 12891 15251 4018
refl 142
law 15253
subst 2758 142 14232 15252 15254
* 14229 13137
= 15256 1
* 542 549
* 127 15258
* 17 15259
* 5 15260
* 1 15261
* 13111 378
* 15263 59
= 1 13135
= 13135 1
* 15260 64
* 549 720
* 142 15268
* 127 15269
* 5 17
* 15270 15271
= 15272 1
* 5 15259
* 1 15274
* 17 15275
* 17 15269
* 5 15277
* 127 15278
= 15279 1
* 17 15274
* 1 15281
* 127 15277
* 5 15283
= 15284 59
= 15283 1
* 15271 15259
* 2056 1
* 17 268
= 15288 15289
* 127 59
= 3389 15291
all 15292
spec 86 5 4018
spec 15293 17 15294
spec 15290 15259 15295
* 69 15259
* 378 15269
* 1 15269
= 15298 15299
spec 5158 5 5159
refl 15297
law 15302
subst 15300 69 15271 15301 15303
= 1 15298
* 127 70
= 2559 15306
spec 11249 5 11250
spec 15307 15259 15308
subst 15305 15297 15281 15309 15303
subst 15286 15297 15287 15304 15310
subst 15286 15287 15261 15296 15311
refl 15282
law 15313
subst 15285 15281 15261 15312 15314
* 5118 15274
* 5144 1
* 5 268
= 15317 15318
spec 86 1 4018
spec 85 17 15320
spec 15319 15274 15321
* 70 15274
* 163 15277
* 1 15277
= 15324 15325
refl 15323
law 15327
subst 15326 70 5118 5160 15328
= 1 15324
spec 11249 1 11250
spec 15292 15274 15331
subst 15330 15323 15276 15332 15328
subst 15280 15323 15316 15329 15333
subst 15280 15316 15282 15322 15334
subst 15280 15282 15262 15315 15335
* 15259 64
* 17 15337
* 15269 15271
* 127 15339
= 15340 268
= 15339 1
* 5 15258
* 1 15343
* 127 15344
* 17 15268
* 5 15346
* 142 15347
= 15348 1
* 127 15343
* 1 15350
* 142 15346
* 5 15352
= 15353 59
= 15352 1
* 5144 15258
* 2054 1
* 17 1581
= 15357 15358
spec 15293 127 15294
spec 15359 15258 15360
* 163 15258
* 161 15268
* 1 15268
= 15363 15364
= 1581 5119
spec 66 127 4018
spec 15366 5 15367
refl 15362
law 15369
subst 15365 163 5144 15368 15370
= 1 15363
* 161 1
* 142 70
= 15373 15374
* 1782 1
* 394 59
= 15376 15377
all 15378
spec 86 127 4018
spec 15379 5 15380
spec 15375 15258 15381
subst 15372 15362 15350 15382 15370
subst 15355 15362 15356 15371 15383
subst 15355 15356 15274 15361 15384
refl 15351
law 15386
subst 15354 15350 15274 15385 15387
* 5157 15343
* 5 142
* 15390 1
* 5 1581
= 15391 15392
spec 85 127 15320
spec 15393 15343 15394
* 268 15343
* 1579 15346
* 1 15346
= 15397 15398
spec 15366 1 15367
refl 15396
law 15401
subst 15399 268 5157 15400 15402
= 1 15397
spec 15379 1 15380
spec 11248 15343 15405
subst 15404 15396 15345 15406 15402
subst 15349 15396 15389 15403 15407
subst 15349 15389 15351 15395 15408
subst 15349 15351 15275 15388 15409
* 15258 64
* 127 15411
* 15268 15271
* 142 15413
= 15414 1581
= 15413 1
* 5 549
* 1 15417
* 542 15418
* 17 720
* 5 15420
* 549 15421
= 15422 1
* 542 15417
* 1 15424
* 549 15420
* 5 15426
= 15427 59
= 15426 1
* 5 542
* 15430 549
* 8510 1
* 17 1012
= 15432 15433
spec 15293 542 15294
spec 15434 549 15435
* 2013 549
* 3314 720
* 1 720
= 15438 15439
* 1 549
= 1012 15441
spec 66 542 4018
spec 15442 5 15443
refl 15437
law 15445
subst 15440 2013 15430 15444 15446
= 1 15438
* 3314 1
* 549 70
= 15449 15450
* 720 59
= 14616 15452
all 15453
spec 86 542 4018
spec 15454 5 15455
spec 15451 549 15456
subst 15448 15437 15424 15457 15446
subst 15429 15437 15431 15447 15458
subst 15429 15431 15343 15436 15459
refl 15425
law 15461
subst 15428 15424 15343 15460 15462
* 11253 15417
* 15417 1
* 5 1012
= 15465 15466
spec 85 542 15320
spec 15467 15417 15468
* 3173 15417
* 1010 15420
* 1 15420
= 15471 15472
spec 15442 1 15443
refl 15470
law 15475
subst 15473 3173 11253 15474 15476
= 1 15471
* 549 59
= 10328 15479
spec 15454 1 15455
spec 15480 15417 15481
subst 15478 15470 15419 15482 15476
subst 15423 15470 15464 15477 15483
subst 15423 15464 15425 15469 15484
subst 15423 15425 15344 15463 15485
* 549 64
* 542 15487
* 720 15271
* 549 15489
= 15490 1012
= 15489 1
* 1 1010
* 5 1981
= 15494 59
= 1330 15439
spec 66 549 4018
spec 15496 5 15497
refl 15493
law 15499
subst 15495 1010 15417 15498 15500
* 15441 5
* 5 720
* 15503 1
* 5 1330
= 15504 15505
spec 85 549 15320
spec 15506 5 15507
* 1012 5
* 1328 17
= 15510 5118
spec 15496 1 15497
refl 15509
law 15513
subst 15511 1012 15441 15512 15514
= 1 15510
* 808 59
= 13735 15517
all 15518
spec 86 549 4018
spec 15519 1 15520
spec 15453 5 15521
subst 15516 15509 15487 15522 15514
subst 15492 15509 15502 15515 15523
subst 15492 15502 15493 15508 15524
subst 15492 15493 15418 15501 15525
refl 15488
law 15527
subst 15491 15487 15418 15526 15528
* 15268 1
* 549 1330
= 15530 15531
spec 15454 549 15455
spec 15532 64 15533
subst 15416 15488 15419 15529 15534
subst 15416 15419 15344 15486 15535
refl 15412
law 15537
subst 15415 15411 15344 15536 15538
* 15269 1
* 142 15530
= 15540 15541
spec 15379 15258 15380
spec 15542 64 15543
subst 15342 15412 15345 15539 15544
subst 15342 15345 15275 15410 15545
refl 15338
law 15547
subst 15341 15337 15275 15546 15548
* 15270 1
* 127 15540
= 15550 15551
spec 11249 15259 11250
spec 15552 64 15553
subst 15273 15338 15276 15549 15554
subst 15273 15276 15262 15336 15555
* 15260 59
* 15270 69
= 15558 15550
= 70 5118
spec 66 5 4018
spec 15560 1 15561
refl 15557
law 15563
subst 15559 59 64 15562 15564
* 1 69
= 13135 15566
= 13129 1
* 15258 2056
* 127 142
* 15268 15570
= 15571 1
* 127 549
* 17 15573
* 542 15574
* 142 720
* 127 15576
* 549 15577
= 15578 1
* 542 15573
* 17 15580
* 549 15576
* 127 15582
= 15583 268
= 15582 1
* 11262 549
* 142 549
* 15587 1
* 142 1012
= 15588 15589
spec 15379 542 15380
spec 15590 549 15591
* 2011 549
* 8086 720
= 15594 15439
spec 15442 127 15443
refl 15593
law 15597
subst 15595 2011 11262 15596 15598
= 1 15594
* 8086 1
* 549 1581
= 15601 15602
spec 15454 127 15455
spec 15603 549 15604
subst 15600 15593 15580 15605 15598
subst 15585 15593 15586 15599 15606
subst 15585 15586 15259 15592 15607
refl 15581
law 15609
subst 15584 15580 15259 15608 15610
* 8489 15573
* 15573 1
* 127 1012
= 15613 15614
spec 11249 542 11250
spec 15615 15573 15616
* 1327 15573
* 1988 15576
* 1 15576
= 15619 15620
spec 15442 17 15443
refl 15618
law 15623
subst 15621 1327 8489 15622 15624
= 1 15619
* 549 268
= 14481 15627
spec 15454 17 15455
spec 15628 15573 15629
subst 15626 15618 15575 15630 15624
subst 15579 15618 15612 15625 15631
subst 15579 15612 15581 15617 15632
subst 15579 15581 15260 15611 15633
* 549 2056
* 542 15635
* 720 15570
* 549 15637
= 15638 1012
= 15637 1
* 17 1988
* 127 13519
= 15642 268
spec 15496 127 15497
refl 15641
law 15645
subst 15643 1988 15573 15644 15646
* 8510 127
* 127 720
* 15649 1
* 127 1330
= 15650 15651
spec 11249 549 11250
spec 15652 127 15653
* 3314 127
* 720 127
* 15656 142
= 15657 5119
spec 15496 17 15497
refl 15655
law 15660
subst 15658 3314 8510 15659 15661
= 1 15657
* 15656 1
* 720 268
= 15664 15665
spec 15519 17 15520
spec 15666 127 15667
subst 15663 15655 15635 15668 15661
subst 15640 15655 15648 15662 15669
subst 15640 15648 15641 15654 15670
subst 15640 15641 15574 15647 15671
refl 15636
law 15673
subst 15639 15635 15574 15672 15674
spec 15532 2056 15533
subst 15572 15636 15575 15675 15676
subst 15572 15575 15260 15634 15677
* 15258 378
* 15268 1050
= 15680 15530
spec 15366 17 15367
refl 15679
law 15683
subst 15681 378 2056 15682 15684
* 1 1050
= 13129 15686
spec 15496 542 15497
refl 15263
law 15689
subst 15687 13111 15258 15688 15690
subst 15568 15679 15569 15685 15691
subst 15568 15569 15260 15678 15692
refl 15264
law 15694
subst 15567 15263 15260 15693 15695
subst 15266 15557 15267 15565 15696
subst 15266 15267 15262 15556 15697
subst 15265 15264 15262 15698 15695
* 5 15573
* 1 8489
* 15700 15701
* 17 15576
* 15703 15700
= 15704 1
* 1 15260
* 5 15706
* 5 15270
* 17 15708
= 15709 1
* 64 15260
* 15271 1
* 5 70
= 15712 15713
spec 85 5 15320
spec 15714 15260 15715
* 59 15260
* 69 15270
* 1 15270
= 15718 15719
refl 15717
law 15721
subst 15720 59 64 15562 15722
= 1 15718
spec 15293 1 15294
spec 84 15260 15725
subst 15724 15717 15707 15726 15722
subst 15710 15717 15711 15723 15727
subst 15710 15711 15262 15716 15728
* 15573 15701
* 5 15730
* 15576 15700
* 17 15732
= 15733 70
= 15732 1
* 17 15258
* 1 15736
* 127 15737
* 127 15268
* 5 15739
* 142 15740
= 15741 1
* 127 15736
* 1 15743
* 142 15739
* 5 15745
= 15746 59
= 15745 1
* 2056 15258
* 15570 1
* 127 1581
= 15750 15751
spec 11249 127 11250
spec 15752 15258 15753
* 378 15258
* 1050 15268
= 15756 15364
refl 15755
law 15758
subst 15757 378 2056 15682 15759
= 1 15756
* 1050 1
* 142 268
= 15762 15763
spec 15379 17 15380
spec 15764 15258 15765
subst 15761 15755 15743 15766 15759
subst 15748 15755 15749 15760 15767
subst 15748 15749 15260 15754 15768
refl 15744
law 15770
subst 15747 15743 15260 15769 15771
* 5157 15736
spec 15393 15736 15394
* 268 15736
* 1579 15739
* 1 15739
= 15776 15777
refl 15775
law 15779
subst 15778 268 5157 15400 15780
= 1 15776
spec 11248 15736 15405
subst 15782 15775 15738 15783 15780
subst 15742 15775 15773 15781 15784
subst 15742 15773 15744 15774 15785
subst 15742 15744 15706 15772 15786
* 549 15701
* 127 15788
* 720 15700
* 142 15790
= 15791 1581
= 15790 1
* 549 8489
* 1 15794
* 720 15573
* 5 15796
= 15797 59
= 15796 1
* 17 13111
* 127 3287
= 15801 268
refl 15800
law 15803
subst 15802 13111 15258 15688 15804
* 8510 542
spec 15652 542 15653
* 3314 542
* 15656 549
= 15809 15441
refl 15808
law 15811
subst 15810 3314 8510 15659 15812
= 1 15809
spec 15666 542 15667
subst 15814 15808 15794 15815 15812
subst 15799 15808 15806 15813 15816
subst 15799 15806 15800 15807 15817
subst 15799 15800 15736 15805 15818
refl 15795
law 15820
subst 15798 15794 15736 15819 15821
* 15441 8489
spec 15506 8489 15507
* 1012 8489
* 1328 15573
* 1 15573
= 15826 15827
refl 15825
law 15829
subst 15828 1012 15441 15512 15830
= 1 15826
spec 15453 8489 15521
subst 15832 15825 15788 15833 15830
subst 15793 15825 15823 15831 15834
subst 15793 15823 15795 15824 15835
subst 15793 15795 15737 15822 15836
refl 15789
law 15838
subst 15792 15788 15737 15837 15839
* 15576 1
* 142 1330
= 15841 15842
spec 15379 549 15380
spec 15843 15701 15844
subst 15735 15789 15738 15840 15845
subst 15735 15738 15706 15787 15846
refl 15731
law 15848
subst 15734 15730 15706 15847 15849
* 15703 1
* 17 15841
= 15851 15852
spec 15293 15573 15294
spec 15853 15701 15854
subst 15705 15731 15707 15850 15855
subst 15705 15707 15262 15729 15856
* 15700 14232
* 15703 13137
= 15859 15851
= 13137 1
* 8489 1
* 15573 5
= 15863 1
* 17 11253
* 127 15417
= 15866 1
* 5118 542
spec 15319 542 15321
* 70 542
* 163 549
= 15871 15441
refl 15870
law 15873
subst 15872 70 5118 5160 15874
= 1 15871
spec 15292 542 15331
subst 15876 15870 15865 15877 15874
subst 15867 15870 15868 15875 15878
subst 15867 15868 15701 15869 15879
* 17 3173
* 127 1010
= 15882 268
refl 15881
law 15884
subst 15883 3173 11253 15474 15885
spec 15615 1 15616
subst 15864 15881 15865 15886 15887
subst 15864 15865 15701 15880 15888
= 13137 64
refl 14232
law 15891
subst 15890 1327 8489 15622 15892
subst 15861 15862 15701 15889 15893
refl 15858
law 15895
subst 15860 14232 15701 15894 15896
* 1 13137
= 15256 15898
= 14229 1
* 15576 17
= 15901 1
* 142 15420
= 15903 1
* 5144 549
spec 15359 549 15360
* 161 720
= 15907 15439
refl 15871
law 15909
subst 15908 163 5144 15368 15910
= 1 15907
spec 15375 549 15381
subst 15912 15871 15866 15913 15910
subst 15904 15871 15905 15911 15914
subst 15904 15905 15700 15906 15915
* 142 1981
= 15917 1581
refl 15882
law 15919
subst 15918 1010 15417 15498 15920
spec 15843 5 15844
subst 15902 15882 15866 15921 15922
subst 15902 15866 15700 15916 15923
= 14229 5118
refl 13137
law 15926
subst 15925 1988 15573 15644 15927
subst 15900 15863 15700 15924 15928
* 13137 14232
refl 15930
law 15931
subst 15899 13137 15700 15929 15932
subst 15257 15858 15702 15897 15933
subst 15257 15702 15262 15857 15934
subst 15257 15262 15264 15699 15935
subst 14231 14232 142 15255 15936
subst 13136 13137 394 14228 15937
subst 13131 59 720 13134 15938
subst 13125 378 808 13128 15939
subst 13117 13118 947 13121 15940
subst 13110 13111 914 13114 15941
intro 15942
mp 12892 4018 4018
intro 15944
intro 15945
mp 12894 4018 15946
intro 15947
dne 15948
mp 12892 15943 15949
intro 15950
mp 12891 4018 4018
intro 15952
intro 15953
mp 12894 4018 15954
intro 15955
dne 15956
mp 12891 15951 15957
intro 15958
mp 12895 4018 4018
intro 15960
intro 15961
mp 12897 4018 15962
intro 15963
dne 15964
mp 12895 15959 15965
intro 15966
mp 12884 4018 4018
intro 15968
intro 15969
mp 12897 4018 15970
intro 15971
dne 15972
mp 12884 15967 15973
intro 15974
mp 12898 15975 4018
mp 13107 4018 15976
intro 15977
gen 15978
mp 12900 4018 15979
intro 15980
dne 15981
mp 13104 4018 15982
intro 15983
gen 15984
mp 12903 13101 15985
intro 15986
dne 15987
intro 15988
mp 12622 4018 4018
intro 15990
intro 15991
mp 12624 4018 15992
intro 15993
dne 15994
mp 12622 15989 15995
intro 15996
mp 12621 4018 4018
intro 15998
intro 15999
mp 12624 4018 16000
intro 16001
dne 16002
mp 12621 15997 16003
intro 16004
mp 12625 4018 4018
intro 16006
intro 16007
mp 12627 4018 16008
intro 16009
dne 16010
mp 12625 16005 16011
intro 16012
mp 12614 4018 4018
intro 16014
intro 16015
mp 12627 4018 16016
intro 16017
dne 16018
mp 12614 16013 16019
intro 16020
mp 12628 16021 4018
mp 12836 4018 16022
intro 16023
gen 16024
mp 12630 4018 16025
intro 16026
dne 16027
mp 12833 4018 16028
intro 16029
gen 16030
mp 12633 12830 16031
intro 16032
dne 16033
intro 16034
mp 12185 4018 4018
intro 16036
intro 16037
mp 12187 4018 16038
intro 16039
dne 16040
mp 12185 16035 16041
intro 16042
mp 12184 4018 4018
intro 16044
intro 16045
mp 12187 4018 16046
intro 16047
dne 16048
mp 12184 16043 16049
intro 16050
mp 12188 4018 4018
intro 16052
intro 16053
mp 12190 4018 16054
intro 16055
dne 16056
mp 12188 16051 16057
intro 16058
mp 12138 4018 4018
intro 16060
intro 16061
mp 12190 4018 16062
intro 16063
dne 16064
mp 12138 16059 16065
intro 16066
mp 12191 16067 4018
mp 12600 4018 16068
intro 16069
gen 16070
mp 12193 4018 16071
intro 16072
dne 16073
mp 12597 4018 16074
intro 16075
gen 16076
mp 12196 12594 16077
intro 16078
dne 16079
intro 16080
mp 11803 4018 4018
intro 16082
intro 16083
mp 11805 4018 16084
intro 16085
dne 16086
mp 11803 16081 16087
intro 16088
mp 11802 4018 4018
intro 16090
intro 16091
mp 11805 4018 16092
intro 16093
dne 16094
mp 11802 16089 16095
intro 16096
mp 11806 4018 4018
intro 16098
intro 16099
mp 11808 4018 16100
intro 16101
dne 16102
mp 11806 16097 16103
intro 16104
mp 11763 4018 4018
intro 16106
intro 16107
mp 11808 4018 16108
intro 16109
dne 16110
mp 11763 16105 16111
intro 16112
mp 11809 16113 4018
mp 12124 4018 16114
intro 16115
gen 16116
mp 11811 4018 16117
intro 16118
dne 16119
mp 12122 4018 16120
intro 16121
gen 16122
mp 11814 12120 16123
intro 16124
dne 16125
intro 16126
intro 16127
intro 16128
intro 16129
gen 16130
gen 16131
gen 16132
gen 16133
intro 16134
gen 16135
mp 11529 11749 16136
intro 16137
intro 16138
intro 16139
gen 16140
gen 16141
gen 16142
mp 3667 11439 16143
intro 16144
= 1 12121
mp 3370 4018 4018
intro 16147
intro 16148
mp 3372 4018 16149
intro 16150
dne 16151
= 3266 808
imp 16153 89
all 16154
imp 16155 89
imp 16156 89
imp 3263 16157
imp 16158 89
* 808 720
+ 16160 1491
= 16161 1494
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
all 16166
imp 16167 89
imp 16168 89
imp 16159 16169
imp 16170 89
imp 16171 89
imp 7615 16172
imp 16173 89
imp 2981 89
imp 3019 89
= 2234 947
imp 16177 89
all 16178
imp 16179 89
imp 16180 89
imp 2233 16181
imp 16182 89
+ 378 1109
= 16184 1112
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
all 16189
imp 16190 89
imp 16191 89
imp 1108 16192
imp 16193 89
imp 16194 89
imp 16183 16195
imp 16196 89
imp 5532 3703
imp 16198 89
imp 16199 89
imp 16197 16200
imp 16201 89
imp 16202 89
all 16203
imp 16204 89
imp 4319 1134
imp 16206 89
imp 16207 89
imp 16197 16208
imp 16209 89
imp 16210 89
all 16211
imp 16212 89
imp 16205 16213
imp 16176 16214
imp 16175 16215
imp 7503 16216
imp 16174 16217
imp 10913 16218
= 59 914
imp 16220 89
all 16221
imp 16222 89
imp 754 3576
imp 16223 16224
all 16225
imp 16226 89
imp 12142 16227
imp 16228 89
* 947 127
+ 16230 1109
= 16231 1112
imp 16232 89
all 16233
imp 16234 89
imp 16235 89
all 16236
imp 16237 89
imp 16238 89
imp 16183 16239
imp 16240 89
imp 16241 89
imp 8377 16242
imp 16243 89
imp 2921 89
= 2234 914
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
imp 2233 16250
imp 16251 89
+ 378 930
= 16253 933
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
imp 928 16261
imp 16262 89
imp 16263 89
imp 16252 16264
imp 16265 89
imp 5997 2838
imp 16267 89
imp 16268 89
imp 16266 16269
imp 16270 89
imp 16271 89
all 16272
imp 16273 89
imp 4358 956
imp 16275 89
imp 16276 89
imp 16266 16277
imp 16278 89
imp 16279 89
all 16280
imp 16281 89
imp 16274 16282
imp 3157 16283
imp 16245 16284
imp 4319 16285
imp 16244 16286
imp 16229 16287
all 16288
= 59 929
imp 16290 89
all 16291
imp 16292 89
imp 754 3621
imp 16293 16294
all 16295
imp 16296 89
imp 12269 16297
imp 16298 89
+ 1050 930
= 16300 933
imp 16301 89
all 16302
imp 16303 89
imp 16304 89
all 16305
imp 16306 89
imp 16307 89
imp 16252 16308
imp 16309 89
imp 16310 89
imp 8420 16311
imp 16312 89
= 2234 929
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
imp 2233 16318
imp 16319 89
+ 378 1243
= 16321 1246
imp 16322 89
all 16323
imp 16324 89
imp 16325 89
all 16326
imp 16327 89
imp 16328 89
imp 1241 16329
imp 16330 89
imp 16331 89
imp 16320 16332
imp 16333 89
imp 16334 3199
imp 16335 89
imp 16336 89
all 16337
imp 16338 89
imp 16334 3207
imp 16340 89
imp 16341 89
all 16342
imp 16343 89
imp 16339 16344
imp 3157 16345
imp 3156 16346
imp 2204 16347
imp 16313 16348
imp 16299 16349
all 16350
all 16351
spec 3221 549 4018
spec 16352 542 16353
spec 16289 394 16354
spec 16219 142 16355
mp 3259 16356 4018
mp 3301 16357 4018
mp 3306 16358 4018
mp 3384 16359 4018
mp 3377 16360 4018
mp 3365 16361 4018
mp 3340 4018 16362
intro 16363
mp 3368 16152 16364
subst 1359 17 51 16365 5585
mp 3344 4018 4018
intro 16367
intro 16368
mp 3346 4018 16369
intro 16370
dne 16371
mp 3342 16372 4018
subst 4135 51 17 16366 16373
mp 5575 4018 16374
intro 16375
mp 3367 4018 4018
intro 16377
intro 16378
mp 3372 4018 16379
intro 16380
dne 16381
imp 16213 16205
imp 16266 2729
imp 16384 89
imp 16385 89
all 16386
imp 16387 89
imp 16266 2721
imp 16389 89
imp 16390 89
all 16391
imp 16392 89
imp 16388 16393
all 16394
spec 2756 549 4018
spec 16395 542 16396
spec 16383 142 16397
mp 3340 16398 4018
mp 3365 16382 16399
subst 1359 17 142 16400 5585
mp 3341 4018 4018
intro 16402
intro 16403
mp 3346 4018 16404
intro 16405
dne 16406
mp 3340 16407 4018
subst 4135 142 17 16401 16408
mp 5575 4018 16409
intro 16410
mp 3342 16376 16411
intro 16412
dne 16413
subst 3102 127 17 16414 8469
subst 1359 17 127 16415 5585
* 1581 5
= 142 16417
mp 3378 4018 4018
intro 16419
intro 16420
mp 3380 4018 16421
intro 16422
dne 16423
mp 3377 16424 4018
subst 843 5 51 16425 5113
* 9792 1
= 142 16427
mp 3385 4018 4018
intro 16429
intro 16430
mp 3387 4018 16431
intro 16432
dne 16433
mp 3384 16434 4018
subst 755 1 51 16435 5438
* 9792 51
= 1 16437
* 127 51
* 16439 51
= 16437 1
spec 53 127 4018
= 16437 52
refl 16440
law 16444
subst 16443 16439 127 16442 16445
subst 16441 16439 127 16442 16446
subst 16438 16440 127 16447 16445
subst 16428 51 1 16436 16448
subst 16418 51 5 16426 16449
subst 16146 127 17 16416 16450
mp 3390 4018 16451
intro 16452
imp 16213 89
subst 2758 142 394 4018 15254
imp 1515 16454
imp 7630 16456
imp 16388 89
imp 409 16458
imp 16197 16459
all 16460
spec 3226 549 4018
spec 16461 542 16462
spec 16457 394 16463
mp 3301 16464 4018
mp 3306 16465 4018
subst 16454 394 142 16455 16466
mp 3342 16372 16467
subst 3102 127 51 16468 8469
+ 15268 809
= 16470 812
imp 16471 89
all 16472
imp 16473 89
imp 16474 89
all 16475
imp 16476 89
imp 16477 89
imp 3273 16478
imp 16479 89
imp 16480 89
imp 3286 16481
imp 16482 89
= 3302 3264
imp 16484 89
all 16485
imp 16486 89
= 6507 3264
imp 16488 89
all 16489
imp 16490 89
imp 16491 89
imp 16487 16492
imp 16493 89
imp 16494 89
imp 16483 16495
imp 16496 89
+ 1981 1491
= 16498 1494
imp 16499 89
all 16500
imp 16501 89
imp 16502 89
all 16503
imp 16504 89
imp 16505 89
imp 1490 16506
imp 16507 89
imp 16508 89
imp 16159 16509
imp 16510 89
= 6507 3348
imp 16512 89
all 16513
imp 16514 89
imp 16515 3357
imp 16516 89
imp 16517 89
imp 16511 16518
imp 16519 89
imp 16520 89
spec 16521 542 4018
* 17 808
+ 16523 1491
= 16524 1494
imp 16525 89
all 16526
imp 16527 89
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
imp 7615 16532
imp 16533 89
imp 16534 89
imp 1490 16535
imp 16536 89
imp 7630 16537
+ 2056 1109
= 16539 1112
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
all 16544
imp 16545 89
imp 16546 89
imp 16183 16547
imp 16548 89
imp 16549 89
imp 1108 16550
imp 16551 89
imp 16197 16552
all 16553
spec 2522 549 4018
spec 16554 542 16555
spec 16538 394 16556
mp 3301 16557 4018
mp 16483 4018 16558
imp 11171 11161
imp 7503 16560
imp 123 8320
imp 11215 16562
all 16563
spec 140 593 4018
spec 16564 542 16565
spec 16561 1069 16566
mp 3306 16567 4018
spec 117 542 4018
mp 11157 16568 16569
mp 16487 4018 16570
mp 16491 16571 8321
intro 16572
mp 16494 16559 16573
intro 16574
mp 16497 16522 16575
intro 16576
subst 16205 394 142 16455 16577
mp 3365 16382 16578
subst 1359 17 142 16579 5585
= 542 11700
mp 3376 4018 4018
intro 16582
intro 16583
mp 3380 4018 16584
intro 16585
dne 16586
mp 3374 16587 4018
subst 843 5 394 16588 5113
* 51 542
* 16590 1
= 542 16591
* 16590 51
= 1 16593
* 51 394
* 16595 51
= 16593 1
* 394 51
spec 53 394 4018
= 16593 52
spec 56 394 4018
refl 16596
law 16602
subst 16600 16595 394 16601 16603
subst 16597 16598 394 16599 16604
subst 16594 16596 394 16605 16603
subst 16592 51 1 16436 16606
subst 16581 394 5 16589 16607
subst 11680 394 142 16455 16608
subst 11680 142 17 16580 16609
subst 11620 51 127 16469 16610
mp 3390 4018 16611
intro 16612
mp 3377 16453 16613
intro 16614
dne 16615
mp 3390 4018 16616
intro 16617
subst 2758 142 542 4018 15254
= 6640 808
imp 16620 89
all 16621
imp 16622 89
imp 16623 1134
imp 16624 89
imp 16625 89
imp 8392 16626
imp 16627 89
imp 16628 89
all 16629
imp 16630 89
imp 16631 89
imp 1515 16632
imp 7630 16633
imp 8434 3234
imp 16635 89
imp 16636 89
all 16637
imp 16638 89
imp 16639 89
imp 409 16640
imp 16197 16641
all 16642
spec 3244 549 4018
spec 16643 542 16644
spec 16634 394 16645
mp 3301 16646 4018
mp 3306 16647 4018
subst 16454 542 142 16619 16648
mp 3342 16372 16649
subst 3102 127 51 16650 8469
imp 16487 89
imp 16491 16652
imp 16653 89
imp 16654 89
imp 3301 16655
imp 16656 89
imp 6639 3357
imp 16658 89
imp 16659 89
imp 7630 16660
imp 16661 89
imp 16662 89
spec 16663 394 4018
mp 3301 4018 4018
mp 16491 4018 8321
mp 16487 16666 16570
intro 16667
mp 16654 16665 16668
intro 16669
mp 16657 16664 16670
intro 16671
subst 16205 542 142 16619 16672
mp 3365 16382 16673
subst 1359 17 142 16674 5585
= 549 11700
= 394 542
imp 8088 89
imp 11161 16678
spec 204 394 4018
spec 16679 542 16680
mp 3306 16681 4018
subst 8088 142 542 4018 16455
mp 16677 16682 16683
intro 16684
mp 3377 16424 16685
subst 843 5 51 16686 5113
= 549 11707
mp 3383 4018 4018
intro 16689
intro 16690
mp 3387 4018 16691
intro 16692
dne 16693
mp 3382 16694 4018
subst 755 1 542 16695 5438
* 7048 549
= 1 16697
* 7048 542
= 16697 1
spec 56 542 4018
= 16697 15441
refl 16699
law 16703
subst 16702 7048 51 7128 16704
subst 16700 16590 542 16701 16705
subst 16698 16699 542 16706 16704
subst 16688 542 1 16696 16707
subst 16676 51 5 16687 16708
subst 11680 542 142 16619 16709
subst 11680 142 17 16675 16710
subst 11620 51 127 16651 16711
mp 3390 4018 16712
intro 16713
mp 3384 16618 16714
intro 16715
dne 16716
intro 16717
intro 16718
intro 16719
intro 16720
intro 16721
intro 16722
intro 16723
gen 16724
gen 16725
gen 16726
gen 16727
gen 16728
gen 16729
gen 16730
gen 16731
mp 3405 16145 16732
intro 16733
spec 196 17 4018
mp 3231 16735 4018
intro 16736
mp 453 4018 4018
intro 16738
intro 16739
mp 3232 4018 16740
intro 16741
dne 16742
mp 453 16737 16743
intro 16744
mp 3231 4018 4018
intro 16746
intro 16747
mp 3232 4018 16748
intro 16749
dne 16750
mp 3231 16745 16751
intro 16752
mp 3233 4018 4018
intro 16754
intro 16755
mp 3235 4018 16756
intro 16757
dne 16758
mp 3233 16753 16759
intro 16760
mp 2348 4018 4018
intro 16762
intro 16763
mp 3235 4018 16764
intro 16765
dne 16766
mp 2348 16761 16767
intro 16768
mp 3236 16769 4018
mp 89 4018 16770
intro 16771
gen 16772
mp 3238 4018 16773
intro 16774
dne 16775
intro 16776
intro 16777
intro 16778
gen 16779
gen 16780
gen 16781
mp 3245 16734 16782
intro 16783
+ 15570 1782
= 16785 2249
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
all 16790
imp 16791 89
imp 16792 89
imp 2335 16793
imp 16794 89
imp 16795 89
imp 2703 16796
imp 16797 89
= 2328 394
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
imp 1567 16803
imp 16804 89
+ 1050 2013
= 16806 3174
imp 16807 89
all 16808
imp 16809 89
imp 16810 89
all 16811
imp 16812 89
imp 16813 89
imp 3164 16814
imp 16815 89
imp 16816 89
imp 16805 16817
imp 16818 89
+ 161 2013
= 16820 3174
imp 16821 89
all 16822
imp 16823 89
imp 16824 89
all 16825
imp 16826 89
imp 16827 89
imp 3171 16828
imp 16829 89
imp 16830 89
imp 16805 16831
imp 16832 89
imp 16833 119
imp 16819 16834
+ 1990 1010
= 16836 1013
imp 16837 89
all 16838
imp 16839 89
imp 16840 89
all 16841
imp 16842 89
imp 16843 89
imp 9584 16844
imp 16845 89
imp 16846 89
imp 1002 16847
imp 16848 89
imp 1026 119
imp 16849 16850
all 16851
= 2234 549
imp 16853 89
all 16854
imp 16855 89
imp 16856 89
imp 2233 16857
imp 16858 89
+ 1050 1328
= 16860 1331
imp 16861 89
all 16862
imp 16863 89
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
imp 16859 16868
imp 16869 89
imp 16870 89
imp 10715 16871
imp 16872 89
+ 161 1328
= 16874 1331
imp 16875 89
all 16876
imp 16877 89
imp 16878 89
all 16879
imp 16880 89
imp 16881 89
imp 1326 16882
imp 16883 89
imp 16884 89
imp 10715 16885
imp 16886 89
imp 16887 119
imp 16873 16888
all 16889
all 16890
spec 3148 127 4018
spec 16891 5 16892
spec 16852 1 16893
spec 16835 17 16894
mp 2717 16895 4018
+ 2595 2013
= 16897 3174
imp 16898 89
all 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
imp 16904 89
imp 9445 16905
imp 16906 89
imp 16907 89
imp 3171 16908
imp 16909 89
imp 9459 16910
+ 2056 1010
= 16912 1013
imp 16913 89
all 16914
imp 16915 89
imp 16916 89
all 16917
imp 16918 89
imp 16919 89
imp 9584 16920
imp 16921 89
imp 16922 89
imp 1009 16923
imp 16924 89
imp 9598 16925
all 16926
spec 2522 127 4018
spec 16927 17 16928
spec 16911 5 16929
mp 3143 16930 4018
mp 16798 16896 16931
subst 1877 1 17 16932 4018
mp 3231 16735 16933
intro 16934
mp 2727 4018 16740
intro 16936
dne 16937
mp 453 16935 16938
intro 16939
mp 2204 4018 4018
intro 16941
intro 16942
mp 2727 4018 16943
intro 16944
dne 16945
mp 2204 16940 16946
intro 16947
mp 2728 4018 4018
intro 16949
intro 16950
mp 2730 4018 16951
intro 16952
dne 16953
mp 2728 16948 16954
intro 16955
mp 2717 4018 4018
intro 16957
intro 16958
mp 2730 4018 16959
intro 16960
dne 16961
mp 2717 16956 16962
intro 16963
mp 2731 16964 4018
mp 89 4018 16965
intro 16966
gen 16967
mp 2733 4018 16968
intro 16969
dne 16970
intro 16971
intro 16972
intro 16973
gen 16974
gen 16975
gen 16976
mp 3227 16784 16977
intro 16978
= 2328 542
imp 16980 89
all 16981
imp 16982 89
imp 16983 89
imp 1567 16984
imp 16985 89
+ 161 1010
= 16987 1013
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
all 16992
imp 16993 89
imp 16994 89
imp 1009 16995
imp 16996 89
imp 16997 89
imp 16986 16998
imp 16999 89
imp 1908 1035
imp 17001 89
imp 17002 89
imp 17000 17003
imp 17004 89
imp 17005 89
all 17006
imp 17007 89
spec 17006 1 4018
mp 3187 4018 4018
= 5 127
imp 17011 89
= 25 142
imp 17013 89
all 17014
imp 17015 89
spec 6440 127 6441
spec 6447 127 6448
mp 3191 17018 4018
mp 17016 17017 17019
mp 17012 17020 4018
mp 2267 4018 17021
spec 281 127 4133
mp 3195 17023 4018
mp 393 4202 17024
mp 4071 17025 4018
mp 1877 17022 17026
intro 17027
mp 3206 17010 17028
intro 17029
mp 3209 17009 17030
intro 17031
mp 17008 4018 17032
intro 17033
+ 13118 2013
= 17035 3174
imp 17036 89
all 17037
imp 17038 89
imp 17039 89
all 17040
imp 17041 89
imp 17042 89
imp 16805 17043
imp 17044 89
imp 17045 89
imp 9445 17046
imp 17047 89
+ 1990 2013
= 17049 3174
imp 17050 89
all 17051
imp 17052 89
imp 17053 89
all 17054
imp 17055 89
imp 17056 89
imp 3164 17057
imp 17058 89
imp 17059 89
imp 9445 17060
imp 17061 89
+ 12595 1010
= 17063 1013
imp 17064 89
all 17065
imp 17066 89
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
imp 16986 17071
imp 17072 89
imp 17073 89
imp 2771 17074
imp 17075 89
imp 2785 1920
imp 17076 17077
+ 1988 1328
= 17079 1331
imp 17080 89
all 17081
imp 17082 89
imp 17083 89
all 17084
imp 17085 89
imp 17086 89
imp 16859 17087
imp 17088 89
imp 17089 89
imp 10708 17090
imp 17091 89
+ 3314 1328
= 17093 1331
imp 17094 89
all 17095
imp 17096 89
imp 17097 89
all 17098
imp 17099 89
imp 17100 89
imp 1326 17101
imp 17102 89
imp 17103 89
imp 10708 17104
imp 17105 89
imp 17106 119
imp 17092 17107
all 17108
= 2328 720
imp 17110 89
all 17111
imp 17112 89
imp 17113 89
imp 1567 17114
imp 17115 89
= 2234 720
imp 17117 89
all 17118
imp 17119 89
imp 17120 89
imp 2233 17121
imp 17122 89
+ 1050 809
= 17124 812
imp 17125 89
all 17126
imp 17127 89
imp 17128 89
all 17129
imp 17130 89
imp 17131 89
imp 17123 17132
imp 17133 89
imp 17134 89
imp 17116 17135
imp 17136 89
+ 161 809
= 17138 812
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
imp 17145 89
imp 806 17146
imp 17147 89
imp 17148 89
imp 17116 17149
imp 17150 89
imp 17151 119
imp 17137 17152
all 17153
all 17154
spec 3148 142 4018
spec 17155 127 17156
spec 17109 5 17157
spec 17078 17 17158
+ 2054 1010
= 17160 1013
imp 17161 89
all 17162
imp 17163 89
imp 17164 89
all 17165
imp 17166 89
imp 17167 89
imp 16986 17168
imp 17169 89
imp 17170 89
imp 1009 17171
imp 17172 89
imp 17000 17173
+ 378 1328
= 17175 1331
imp 17176 89
all 17177
imp 17178 89
imp 17179 89
all 17180
imp 17181 89
imp 17182 89
imp 1326 17183
imp 17184 89
imp 17185 89
imp 16859 17186
imp 17187 89
+ 2056 1328
= 17189 1331
imp 17190 89
all 17191
imp 17192 89
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
imp 16859 17197
imp 17198 89
imp 17199 89
imp 1326 17200
imp 17201 89
imp 17188 17202
all 17203
spec 2522 142 4018
spec 17204 5 17205
spec 17174 1 17206
mp 3187 17207 4018
subst 17173 1 127 4018 17208
mp 17062 17159 17209
mp 17048 17210 4018
mp 2525 4018 17211
intro 17212
dne 17213
mp 17008 4018 17214
intro 17215
mp 4071 17034 17216
intro 17217
dne 17218
intro 17219
mp 3195 4018 4018
intro 17221
intro 17222
mp 3197 4018 17223
intro 17224
dne 17225
mp 3195 17220 17226
intro 17227
mp 3191 4018 4018
intro 17229
intro 17230
mp 3197 4018 17231
intro 17232
dne 17233
mp 3191 17228 17234
intro 17235
mp 3198 4018 4018
intro 17237
intro 17238
mp 3200 4018 17239
intro 17240
dne 17241
mp 3198 17236 17242
intro 17243
intro 17010
intro 17245
mp 3200 4018 17246
intro 17247
dne 17248
mp 3187 17244 17249
intro 17250
mp 3201 17251 4018
mp 17008 4018 17252
intro 17253
gen 17254
mp 3203 4018 17255
intro 17256
dne 17257
intro 17258
intro 17259
intro 17260
intro 17261
intro 17262
intro 17263
gen 17264
gen 17265
gen 17266
gen 17267
mp 3222 16979 17268
intro 17269
imp 1034 1920
imp 1908 17271
imp 9453 17272
imp 17042 17273
+ 2011 1010
= 17275 1013
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
imp 913 119
imp 713 17283
imp 2779 17284
imp 17282 17285
all 17286
imp 833 119
imp 1426 17288
imp 16881 17289
imp 16867 17290
all 17291
all 17292
spec 2274 127 4018
spec 17293 17 17294
spec 17287 5 17295
spec 17274 1 17296
mp 2256 17297 4018
mp 2263 17298 4018
= 184 183
imp 17300 89
all 17301
imp 17302 89
= 695 313
imp 17304 89
all 17305
imp 17306 89
imp 6198 6198
imp 17307 17308
spec 7200 6 7201
spec 17309 127 17310
spec 107 6 4018
mp 17303 17311 17312
= 184 1391
imp 17314 89
all 17315
imp 17316 89
= 695 851
imp 17318 89
all 17319
imp 17320 89
= 2328 5
imp 17322 89
all 17323
imp 17324 89
imp 17325 6198
imp 17321 17326
spec 7200 798 7201
spec 17327 127 17328
spec 117 6 4018
mp 17317 17329 17330
mp 2700 4018 4018
intro 17332
intro 17333
mp 2702 4018 17334
intro 17335
dne 17336
mp 2700 17331 17337
mp 2267 17313 17338
mp 2267 17299 17339
= 7 6
imp 17341 89
all 17342
imp 17343 89
imp 201 201
imp 17303 17345
imp 123 6198
imp 3127 17347
all 17348
spec 140 208 4018
spec 17349 208 17350
spec 17346 127 17351
spec 107 208 4018
mp 17344 17352 17353
= 7 798
imp 17355 89
all 17356
imp 17357 89
= 2234 5
imp 17359 89
all 17360
imp 17361 89
imp 17362 201
imp 17317 17363
s 208
spec 17349 17365 17350
spec 17364 127 17366
spec 117 208 4018
mp 17358 17367 17368
mp 2339 4018 4018
intro 17370
intro 17371
mp 2341 4018 17372
intro 17373
dne 17374
mp 2339 17369 17375
mp 1877 17354 17376
mp 1877 17340 17377
intro 17378
mp 2263 4018 4018
intro 17380
intro 17381
mp 2344 4018 17382
intro 17383
dne 17384
mp 2263 17379 17385
intro 17386
mp 2342 4018 4018
intro 17388
intro 17389
mp 2344 4018 17390
intro 17391
dne 17392
mp 2342 17387 17393
intro 17394
mp 2345 4018 4018
intro 17396
intro 17397
mp 2347 4018 17398
intro 17399
dne 17400
mp 2345 17395 17401
intro 17402
mp 2335 4018 4018
intro 17404
intro 17405
mp 2347 4018 17406
intro 17407
dne 17408
mp 2335 17403 17409
intro 17410
mp 2348 17411 4018
intro 17412
mp 2256 4018 4018
intro 17414
intro 17415
mp 3139 4018 17416
intro 17417
dne 17418
mp 2256 17413 17419
intro 17420
mp 2703 4018 4018
intro 17422
intro 17423
mp 3139 4018 17424
intro 17425
dne 17426
mp 2703 17421 17427
intro 17428
mp 3140 4018 4018
intro 17430
intro 17431
mp 3142 4018 17432
intro 17433
dne 17434
mp 3140 17429 17435
intro 17436
mp 3142 4018 17406
intro 17438
dne 17439
mp 2335 17437 17440
intro 17441
mp 3143 17442 4018
intro 17443
intro 17444
gen 17445
gen 17446
gen 17447
gen 17448
mp 3149 17270 17449
intro 17450
= 695 183
imp 17452 89
all 17453
imp 17454 89
imp 17455 843
imp 17455 89
imp 17457 753
imp 17458 89
imp 17456 17459
imp 17460 89
imp 3067 17461
all 17462
imp 3135 17463
all 17464
imp 1617 755
imp 1617 89
imp 17467 753
imp 17468 89
imp 17466 17469
imp 17470 89
imp 3050 17471
all 17472
ind 3135
mp 1617 7208 4018
intro 17475
dne 17476
intro 17477
mp 17466 4018 17478
imp 784 2998
all 17480
imp 17481 89
imp 1476 17482
imp 17483 89
imp 17484 89
imp 780 17485
imp 17486 89
imp 17487 89
all 17488
imp 17489 89
imp 17490 89
all 17491
imp 17492 89
imp 17493 753
spec 3052 5 4018
spec 17494 1 17495
mp 3050 17496 4018
intro 17497
mp 17468 17479 17498
intro 17499
intro 17500
gen 17501
mp 17473 17474 17502
imp 5387 2962
imp 17504 89
imp 17505 89
imp 780 17506
imp 17507 89
imp 17508 89
all 17509
imp 17510 89
imp 17511 89
all 17512
imp 17513 89
imp 3374 2758
imp 3377 753
imp 17516 89
imp 17515 17517
imp 17518 89
imp 17519 1367
imp 17520 89
imp 17521 89
imp 3607 17522
imp 17523 89
imp 17524 89
all 17525
imp 17526 89
imp 17527 89
all 17528
imp 17529 89
imp 17514 17530
imp 1198 3086
all 17532
imp 17533 89
imp 1194 17534
imp 17535 89
imp 17536 89
imp 780 17537
imp 17538 89
imp 17539 89
all 17540
imp 17541 89
imp 17542 89
all 17543
imp 17544 89
imp 833 3638
all 17546
imp 17547 89
imp 1227 17548
imp 17549 89
imp 17550 89
imp 780 17551
imp 17552 89
imp 17553 89
all 17554
imp 17555 89
imp 17556 89
all 17557
imp 17558 89
= 127 542
imp 17560 3019
imp 17560 89
imp 17562 753
imp 17563 89
imp 17561 17564
imp 17565 89
imp 17566 1367
imp 17567 89
imp 17568 89
imp 17559 17569
imp 17570 89
imp 17571 89
all 17572
imp 17573 89
imp 17574 89
all 17575
imp 17576 89
imp 17545 17577
all 17578
spec 3122 17 4018
spec 17579 5 17580
spec 17531 1 17581
mp 3067 17582 4018
= 592 313
imp 17584 89
all 17585
imp 17586 89
imp 17587 17011
imp 17587 89
imp 17589 2793
imp 17590 89
imp 17588 17591
imp 17592 89
= 1345 591
imp 17594 89
all 17595
imp 17596 89
imp 17597 3366
imp 17597 89
imp 17599 3369
imp 17600 89
imp 17598 17601
imp 17602 89
= 1345 142
imp 17604 89
all 17605
imp 17606 89
imp 17607 89
= 142 127
imp 17609 89
= 4392 142
imp 17611 89
all 17612
imp 17613 89
= 11127 5
imp 17615 89
all 17616
imp 17617 89
= 394 1
imp 17619 89
= 3302 5
imp 17621 89
all 17622
imp 17623 89
imp 17620 17624
imp 17618 17625
spec 225 142 4018
spec 17626 127 17627
= 3302 6
imp 17629 89
all 17630
imp 17631 89
imp 17632 17618
spec 282 142 4018
spec 17633 127 17634
mp 17597 17635 4018
mp 17614 17628 17636
subst 2758 142 127 4018 15254
mp 3101 4018 17638
intro 17639
mp 17610 17637 17640
mp 17607 4018 17641
intro 17642
mp 17597 17643 4018
intro 17644
dne 17645
intro 17646
mp 17598 4018 17647
= 69 1
= 64 7048
= 5 142
imp 17607 17651
imp 17608 2793
imp 17653 89
imp 17652 17654
imp 3619 3596
imp 17656 89
imp 17657 89
imp 780 17658
imp 17659 89
imp 17660 89
all 17661
imp 17662 89
imp 17663 89
all 17664
imp 17665 89
= 3302 394
imp 17667 89
all 17668
imp 17669 89
imp 17670 2758
imp 17670 89
imp 17672 753
imp 17673 89
imp 17671 17674
imp 17675 89
imp 17666 17676
spec 17677 5 4018
mp 3100 17678 4018
mp 17653 4018 4018
intro 17680
intro 17681
mp 17655 17679 17682
intro 17683
dne 17684
mp 17608 17685 4018
subst 843 5 51 17686 5113
= 55 7048
mp 3105 4018 4018
intro 17689
intro 17690
mp 3107 4018 17691
intro 17692
dne 17693
mp 3104 17694 4018
subst 755 1 51 17695 5438
refl 7048
law 17697
subst 17688 51 1 17696 17698
subst 17650 51 5 17687 17699
subst 17649 7048 51 7128 17700
subst 7258 59 51 17701 4018
intro 17702
mp 17600 17648 17703
intro 17704
mp 17603 4018 17705
intro 17706
spec 56 142 4018
= 64 16595
= 55 16595
mp 3103 4018 4018
intro 17711
intro 17712
mp 3107 4018 17713
intro 17714
dne 17715
mp 3101 17716 4018
subst 755 1 142 17717 5438
refl 6098
law 17719
subst 17710 142 1 17718 17720
subst 17709 51 5 17687 17721
subst 17649 6098 142 17708 17722
subst 7258 59 142 17723 4018
intro 17724
mp 17598 4018 17725
spec 107 313 4018
subst 1198 127 142 4018 17727
mp 17597 4018 17728
intro 17729
dne 17730
intro 17731
mp 17600 17726 17732
intro 17733
mp 17603 4018 17734
intro 17735
mp 3104 17707 17736
intro 17737
dne 17738
mp 17603 4018 17739
intro 17740
= 64 16598
mp 17652 4018 4018
intro 17743
intro 17744
mp 17655 17679 17745
intro 17746
dne 17747
mp 17607 17748 4018
subst 843 5 142 17749 5113
= 1784 16598
imp 17624 17620
spec 204 142 4018
spec 17752 127 17753
mp 17607 17754 4018
subst 3102 127 142 4018 8469
mp 17609 17755 17756
intro 17757
mp 3104 17694 17758
subst 755 1 51 17759 5438
refl 9792
law 17761
subst 17751 51 1 17760 17762
subst 17742 142 5 17750 17763
subst 17649 9792 142 9793 17764
subst 7258 59 142 17765 4018
intro 17766
mp 17598 4018 17767
imp 4396 17624
imp 17670 17769
= 6507 17
imp 17771 89
all 17772
imp 17773 89
imp 123 11161
imp 17774 17775
all 17776
spec 140 591 4018
spec 17777 127 17778
spec 17770 313 17779
mp 17607 17780 4018
spec 117 127 4018
mp 9403 17781 17782
mp 17597 4018 17783
intro 17784
dne 17785
intro 17786
mp 17600 17768 17787
intro 17788
mp 17603 4018 17789
intro 17790
mp 17608 17741 17791
intro 17792
dne 17793
intro 17794
mp 3109 4018 8718
intro 17796
dne 17797
mp 1366 17795 17798
intro 17799
mp 3108 4018 4018
intro 17801
intro 17802
mp 3109 4018 17803
intro 17804
dne 17805
mp 3108 17800 17806
intro 17807
mp 3110 4018 4018
intro 17809
intro 17810
mp 3112 4018 17811
intro 17812
dne 17813
mp 3110 17808 17814
intro 17815
mp 3100 4018 4018
intro 17817
intro 17818
mp 3112 4018 17819
intro 17820
dne 17821
mp 3100 17816 17822
intro 17823
mp 3113 17824 4018
mp 17603 4018 17825
intro 17826
gen 17827
mp 3115 4018 17828
intro 17829
dne 17830
mp 17593 4018 17831
intro 17832
gen 17833
mp 3118 17583 17834
intro 17835
dne 17836
intro 17837
gen 17838
intro 17839
gen 17840
mp 17465 17503 17841
gen 17842
mp 3137 17451 17843
intro 17844
= 127 59
imp 17846 89
imp 17519 17847
imp 17848 89
imp 17849 89
imp 3607 17850
imp 17851 89
imp 17852 89
all 17853
imp 17854 89
imp 17855 89
all 17856
imp 17857 89
imp 1133 3638
all 17859
imp 17860 89
imp 4376 17861
imp 17862 89
imp 17863 89
imp 780 17864
imp 17865 89
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
imp 16677 3019
imp 16677 89
imp 17874 753
imp 17875 89
imp 17873 17876
imp 17877 89
= 142 59
imp 17879 89
imp 17878 17880
imp 17881 89
imp 17882 89
imp 17872 17883
imp 17884 89
imp 17885 89
all 17886
imp 17887 89
imp 17888 89
all 17889
imp 17890 89
* 1069 127
s 17892
= 184 17893
imp 17894 89
all 17895
imp 17896 89
* 1 17893
+ 17898 17
= 142 17899
imp 17900 89
all 17901
imp 17902 89
imp 17903 89
imp 17897 17904
imp 17905 89
* 3278 127
s 17907
= 850 17908
imp 17909 89
all 17910
imp 17911 89
* 1 17908
+ 17913 69
= 142 17914
imp 17915 89
all 17916
imp 17917 89
imp 17918 89
imp 17912 17919
imp 17920 89
imp 17921 89
imp 17878 17922
imp 17923 89
imp 17924 89
imp 17906 17925
imp 17926 89
imp 17927 89
all 17928
imp 17929 89
imp 17930 89
all 17931
= 592 591
imp 17933 89
all 17934
imp 17935 89
spec 3054 127 4018
mp 17936 17937 17727
imp 955 10137
all 17939
imp 17940 89
imp 4418 17941
imp 17942 89
imp 17943 89
imp 780 17944
imp 17945 89
imp 17946 89
all 17947
imp 17948 89
imp 17949 89
all 17950
imp 17951 89
= 542 549
imp 17953 2981
imp 17953 89
imp 17955 753
imp 17956 89
imp 17954 17957
imp 17958 89
imp 17959 11804
imp 17960 89
imp 17961 89
imp 17952 17962
imp 17963 89
imp 17964 89
all 17965
imp 17966 89
imp 17967 89
all 17968
imp 17969 89
imp 1267 10313
all 17971
imp 17972 89
imp 11852 17973
imp 17974 89
imp 17975 89
imp 780 17976
imp 17977 89
imp 17978 89
all 17979
imp 17980 89
imp 17981 89
all 17982
imp 17983 89
= 549 720
imp 17985 2921
imp 17985 89
imp 17987 753
imp 17988 89
imp 17986 17989
imp 17990 89
imp 17991 12186
imp 17992 89
imp 17993 89
imp 17984 17994
imp 17995 89
imp 17996 89
all 17997
imp 17998 89
imp 17999 89
all 18000
imp 18001 89
= 1345 4405
imp 18003 89
all 18004
imp 18005 89
+ 4410 394
= 17 18007
imp 18008 89
all 18009
imp 18010 89
imp 18011 89
imp 18006 18012
imp 18013 89
imp 18014 17941
imp 18015 89
imp 18016 89
imp 780 18017
imp 18018 89
imp 18019 89
all 18020
imp 18021 89
imp 18022 89
all 18023
imp 18024 89
= 394 70
imp 18026 89
imp 17959 18027
imp 18028 89
imp 18029 89
imp 18025 18030
imp 18031 89
imp 18032 89
all 18033
imp 18034 89
spec 18000 5 4018
spec 18033 1 4018
= 394 773
imp 18038 89
all 18039
imp 18040 89
imp 18041 89
imp 771 18042
imp 18043 89
= 394 3612
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
imp 3611 18049
imp 18050 89
= 720 859
imp 18052 89
all 18053
imp 18054 89
imp 18055 89
imp 857 18056
imp 18057 89
imp 18058 89
imp 3582 18059
imp 18060 89
imp 18061 89
imp 6603 18062
imp 18063 89
imp 18064 89
all 18065
imp 18066 89
imp 18067 89
all 18068
imp 18069 89
imp 1515 18070
all 18071
imp 18072 89
imp 18051 18073
imp 18074 89
imp 18075 89
imp 18044 18076
imp 18077 89
imp 18078 89
all 18079
imp 18080 89
spec 17870 127 4018
= 850 6162
imp 18083 89
all 18084
imp 18085 89
+ 6167 69
= 549 18087
imp 18088 89
all 18089
imp 18090 89
imp 18091 89
imp 18086 18092
imp 18093 89
imp 18094 89
imp 3075 18095
imp 18096 89
imp 18097 89
imp 6592 18098
imp 18099 89
imp 18100 89
all 18101
imp 18102 89
imp 18103 89
all 18104
imp 18105 89
imp 833 18106
all 18107
imp 18108 89
imp 17906 18109
imp 18110 89
imp 18111 89
imp 6089 18112
imp 18113 89
spec 18079 17 4018
mp 6089 4018 4018
mp 17906 4018 4018
* 851 549
s 18118
= 850 18119
imp 18120 89
all 18121
imp 18122 89
* 1 18119
+ 18124 69
= 720 18125
imp 18126 89
all 18127
imp 18128 89
imp 18129 89
imp 18123 18130
imp 18131 89
imp 18132 89
imp 3582 18133
imp 18134 89
imp 18135 89
imp 6829 18136
imp 18137 89
imp 18138 89
all 18139
imp 18140 89
imp 18141 89
all 18142
imp 18143 89
imp 3356 18144
spec 18145 1 4018
imp 11171 201
imp 3974 18147
spec 17349 542 17350
spec 18148 1069 18149
mp 833 18150 4018
mp 11157 18151 16569
mp 7531 18146 18152
intro 18153
gen 18154
mp 18108 18117 18155
intro 18156
mp 18111 18116 18157
intro 18158
mp 18114 18115 18159
intro 18160
mp 18081 18082 18161
intro 18162
mp 17872 4018 18163
mp 17878 4018 4018
= 1345 17908
imp 18166 89
all 18167
imp 18168 89
+ 17913 394
= 142 18170
imp 18171 89
all 18172
imp 18173 89
imp 18174 89
imp 18169 18175
imp 18176 89
* 3265 142
s 18178
= 3302 18179
imp 18180 89
all 18181
imp 18182 89
* 1 18179
+ 18184 542
= 394 18185
imp 18186 89
all 18187
imp 18188 89
imp 18189 89
imp 18183 18190
imp 18191 89
= 7 18179
imp 18193 89
all 18194
imp 18195 89
+ 18184 5
= 394 18197
imp 18198 89
all 18199
imp 18200 89
imp 18201 89
imp 18196 18202
imp 18203 89
imp 18204 17619
imp 18192 18205
* 6004 394
s 18207
= 184 18208
imp 18209 89
all 18210
imp 18211 89
* 1 18208
+ 18213 17
= 542 18214
imp 18215 89
all 18216
imp 18217 89
imp 18218 89
imp 18212 18219
imp 18220 89
= 7 18208
imp 18222 89
all 18223
imp 18224 89
+ 18213 5
= 542 18226
imp 18227 89
all 18228
imp 18229 89
imp 18230 89
imp 18225 18231
imp 18232 89
imp 18233 119
imp 18221 18234
all 18235
spec 6596 593 6617
spec 18236 142 18237
spec 18206 59 18238
mp 18177 18239 4018
mp 17921 18240 4018
mp 17879 18165 18241
intro 18242
mp 17882 18164 18243
intro 18244
mp 17885 18037 18245
intro 18246
mp 18035 18036 18247
intro 18248
intro 18249
mp 17921 4018 4018
intro 18251
intro 18252
mp 17923 4018 18253
intro 18254
dne 18255
mp 17921 18250 18256
intro 18257
intro 18165
intro 18259
mp 17923 4018 18260
intro 18261
dne 18262
mp 17878 18258 18263
intro 18264
mp 17924 4018 4018
intro 18266
intro 18267
mp 17926 4018 18268
intro 18269
dne 18270
mp 17924 18265 18271
intro 18272
intro 18117
intro 18274
mp 17926 4018 18275
intro 18276
dne 18277
mp 17906 18273 18278
intro 18279
mp 17927 18280 4018
mp 18002 4018 18281
intro 18282
gen 18283
mp 17929 4018 18284
intro 18285
dne 18286
mp 17970 4018 18287
intro 18288
gen 18289
mp 17932 17938 18290
intro 18291
dne 18292
intro 18293
mp 3055 4018 4018
intro 18295
intro 18296
mp 3057 4018 18297
intro 18298
dne 18299
mp 3055 18294 18300
intro 18301
mp 1194 4018 4018
intro 18303
intro 18304
mp 3057 4018 18305
intro 18306
dne 18307
mp 1194 18302 18308
intro 18309
mp 3058 4018 4018
intro 18311
intro 18312
mp 3060 4018 18313
intro 18314
dne 18315
mp 3058 18310 18316
intro 18317
mp 3060 4018 6760
intro 18319
dne 18320
mp 780 18318 18321
intro 18322
mp 3061 18323 4018
mp 17891 4018 18324
intro 18325
gen 18326
mp 3063 4018 18327
intro 18328
dne 18329
mp 17858 4018 18330
intro 18331
gen 18332
mp 3066 4018 18333
intro 18334
dne 18335
intro 18336
gen 18337
gen 18338
gen 18339
mp 3123 17845 18340
intro 18341
= 592 6114
imp 18343 89
all 18344
imp 18345 89
+ 6119 142
= 127 18347
imp 18348 89
all 18349
imp 18350 89
imp 18351 89
imp 18346 18352
imp 18353 89
imp 6127 7258
imp 18354 18355
= 184 6076
imp 18357 89
all 18358
imp 18359 89
+ 6081 17
= 142 18361
imp 18362 89
all 18363
imp 18364 89
imp 18365 89
imp 18360 18366
imp 18367 89
= 7 6076
imp 18369 89
all 18370
imp 18371 89
+ 6081 5
= 142 18373
imp 18374 89
all 18375
imp 18376 89
imp 18377 89
imp 18372 18378
imp 18379 89
imp 18380 119
imp 18368 18381
all 18382
= 542 492
imp 18384 89
all 18385
imp 18386 89
imp 18387 89
imp 490 18388
imp 18389 89
= 542 647
imp 18391 89
all 18392
imp 18393 89
imp 18394 89
imp 646 18395
imp 18396 89
imp 18397 119
imp 18390 18398
all 18399
all 18400
all 18401
spec 660 5 4018
spec 18402 1 18403
spec 658 0 18404
spec 18383 17 18405
spec 18356 51 18406
mp 1476 18407 4018
mp 780 18408 4018
intro 18409
mp 3038 4018 4018
intro 18411
intro 18412
mp 3040 4018 18413
intro 18414
dne 18415
mp 3038 18410 18416
intro 18417
mp 1476 4018 4018
intro 18419
intro 18420
mp 3040 4018 18421
intro 18422
dne 18423
mp 1476 18418 18424
intro 18425
mp 3041 4018 4018
intro 18427
intro 18428
mp 3043 4018 18429
intro 18430
dne 18431
mp 3041 18426 18432
intro 18433
mp 3043 4018 6760
intro 18435
dne 18436
mp 780 18434 18437
intro 18438
mp 3044 18439 4018
mp 3369 4018 18440
intro 18441
gen 18442
mp 3046 4018 18443
intro 18444
dne 18445
mp 2793 4018 18446
intro 18447
gen 18448
mp 3049 4018 18449
intro 18450
dne 18451
intro 18452
gen 18453
gen 18454
mp 3053 18342 18455
intro 18456
imp 3067 89
all 18458
imp 18459 89
imp 3015 18460
all 18461
imp 3050 89
all 18463
imp 18464 89
ind 3015
spec 18463 51 4018
spec 2918 1 4018
mp 2918 18467 18468
intro 18469
mp 18465 18466 18470
imp 17514 89
all 18472
imp 18473 89
imp 2959 89
all 18475
imp 2525 89
imp 18476 89
imp 2525 4026
= 51 51
imp 18477 18480
imp 18481 89
imp 18479 18482
imp 18483 89
spec 18475 51 4018
mp 2525 4018 4018
intro 18486
dne 18487
intro 18488
mp 18479 4018 18489
intro 4065
mp 18481 18490 18491
intro 18492
mp 18484 18485 18493
intro 18494
mp 18478 4018 18495
intro 18496
= 17 17
imp 2525 18498
imp 18477 3369
imp 18500 89
imp 18499 18501
imp 18502 89
spec 18475 17 4018
intro 5585
mp 18499 4018 18505
mp 18500 18506 18489
intro 18507
mp 18503 18504 18508
intro 18509
mp 18478 4018 18510
intro 18511
mp 18477 18497 18512
intro 18513
dne 18514
imp 7531 3086
all 18516
imp 18517 89
imp 5475 18518
imp 18519 89
imp 18520 89
imp 780 18521
imp 18522 89
imp 18523 89
all 18524
imp 18525 89
imp 18526 89
all 18527
imp 18528 89
imp 18529 89
all 18530
imp 18531 89
spec 18530 59 4018
imp 4799 3089
imp 18534 89
imp 18535 89
imp 780 18536
imp 18537 89
imp 18538 89
all 18539
imp 18540 89
imp 18541 89
all 18542
imp 18543 89
s 1990
+ 18545 1
= 18546 5462
imp 18547 89
all 18548
imp 18549 89
+ 5467 1990
= 17 18551
imp 18552 89
all 18553
imp 18554 89
imp 18555 89
imp 18550 18556
imp 18557 89
imp 18558 18518
imp 18559 89
imp 18560 89
imp 780 18561
imp 18562 89
imp 18563 89
all 18564
imp 18565 89
imp 18566 89
all 18567
imp 18568 89
imp 3108 18569
imp 18544 18570
= 1052 5537
imp 18572 89
all 18573
imp 18574 89
+ 5542 1050
= 17 18576
imp 18577 89
all 18578
imp 18579 89
imp 18580 89
imp 18575 18581
imp 18582 89
imp 18583 11494
imp 18584 89
imp 18585 89
imp 780 18586
imp 18587 89
imp 18588 89
all 18589
imp 18590 89
imp 18591 89
all 18592
imp 18593 89
imp 17519 18594
imp 3607 18595
all 18596
imp 913 3638
all 18598
imp 18599 89
imp 909 18600
imp 18601 89
imp 18602 89
imp 780 18603
imp 18604 89
imp 18605 89
all 18606
imp 18607 89
imp 18608 89
all 18609
imp 18610 89
imp 1073 3638
all 18612
imp 18613 89
imp 1068 18614
imp 18615 89
imp 18616 89
imp 780 18617
imp 18618 89
imp 18619 89
all 18620
imp 18621 89
imp 18622 89
all 18623
imp 18624 89
imp 3025 18625
imp 18611 18626
all 18627
all 18628
spec 2978 127 4018
spec 18629 17 18630
spec 18597 5 18631
spec 18571 1 18632
mp 2952 18633 4018
mp 2959 18634 4018
mp 2973 18533 18635
intro 18636
mp 18532 4018 18637
intro 18638
gen 18639
mp 18476 18515 18640
intro 18641
dne 18642
mp 18474 4018 18643
intro 18644
gen 18645
mp 3014 4018 18646
intro 18647
dne 18648
intro 18649
gen 18650
mp 18462 18471 18651
gen 18652
mp 3017 18457 18653
intro 18654
s 13118
+ 18656 1
= 18657 5462
imp 18658 89
all 18659
imp 18660 89
+ 5467 13118
= 17 18662
imp 18663 89
all 18664
imp 18665 89
imp 18666 89
imp 18661 18667
imp 18668 89
imp 18669 18518
imp 18670 89
imp 18671 89
imp 780 18672
imp 18673 89
imp 18674 89
all 18675
imp 18676 89
imp 18677 89
all 18678
imp 18679 89
s 13122
+ 18681 1
= 18682 5537
imp 18683 89
all 18684
imp 18685 89
+ 5542 13122
= 17 18687
imp 18688 89
all 18689
imp 18690 89
imp 18691 89
imp 18686 18692
imp 18693 89
imp 18694 11494
imp 18695 89
imp 18696 89
imp 780 18697
imp 18698 89
imp 18699 89
all 18700
imp 18701 89
imp 18702 89
all 18703
imp 18704 89
imp 5532 5915
all 18706
all 18707
imp 18708 89
imp 18694 18709
imp 18710 89
imp 18711 89
all 18712
imp 18713 89
imp 18714 89
all 18715
imp 5997 5927
all 18717
all 18718
imp 18719 89
imp 11826 18720
imp 18721 89
imp 18722 89
all 18723
imp 18724 89
imp 18725 89
all 18726
imp 18727 89
spec 743 591 5964
spec 18728 378 18729
s 13111
+ 18731 1
= 18732 6006
imp 18733 89
all 18734
imp 18735 89
+ 6011 13111
= 17 18737
imp 18738 89
all 18739
imp 18740 89
imp 18741 89
imp 18736 18742
imp 18743 89
imp 3702 3638
all 18745
imp 18746 89
imp 18744 18747
imp 18748 89
imp 18749 89
imp 780 18750
imp 18751 89
imp 18752 89
all 18753
imp 18754 89
imp 18755 89
all 18756
imp 18757 89
s 3287
+ 18759 1
= 18760 8162
imp 18761 89
all 18762
imp 18763 89
+ 8167 3287
= 17 18765
imp 18766 89
all 18767
imp 18768 89
imp 18769 89
imp 18764 18770
imp 18771 89
imp 2837 10137
all 18773
imp 18774 89
imp 18772 18775
imp 18776 89
imp 18777 89
imp 780 18778
imp 18779 89
imp 18780 89
all 18781
imp 18782 89
imp 18783 89
all 18784
imp 18785 89
= 127 18737
imp 18787 89
all 18788
imp 18789 89
imp 18790 89
imp 18736 18791
imp 18792 89
= 542 859
imp 18794 89
all 18795
imp 18796 89
imp 18797 89
imp 857 18798
imp 18799 89
imp 18800 89
imp 3627 18801
imp 18802 89
imp 18803 89
imp 18390 18804
imp 18805 89
imp 18806 89
all 18807
imp 18808 89
imp 18809 89
all 18810
imp 18811 89
imp 3702 18812
all 18813
imp 18814 89
imp 18793 18815
imp 18816 89
imp 18817 89
imp 6038 18818
imp 18819 89
imp 18820 89
all 18821
imp 18822 89
spec 18784 5 4018
spec 18821 1 4018
= 246 3348
imp 18826 89
all 18827
imp 18828 89
imp 18829 6128
spec 18707 0 4018
spec 18830 51 18831
spec 250 542 4018
mp 6097 18832 18833
mp 6089 18834 4018
mp 780 4018 18835
mp 18694 4018 4018
imp 3582 18095
imp 18838 89
imp 18839 89
imp 6592 18840
imp 18841 89
imp 18842 89
all 18843
imp 18844 89
imp 18845 89
all 18846
imp 3627 18133
imp 18848 89
imp 18849 89
imp 6829 18850
imp 18851 89
imp 18852 89
all 18853
imp 18854 89
imp 18855 89
all 18856
imp 18857 89
imp 1133 18858
spec 18859 1 4018
mp 1515 18860 4018
* 591 394
s 18862
= 184 18863
imp 18864 89
all 18865
imp 18866 89
* 1 18863
+ 18868 17
= 542 18869
imp 18870 89
all 18871
imp 18872 89
imp 18873 89
imp 18867 18874
imp 18875 89
= 127 914
imp 18877 3621
imp 18877 89
imp 18879 753
imp 18880 89
imp 18878 18881
imp 18882 89
* 789 394
s 18884
= 850 18885
imp 18886 89
all 18887
imp 18888 89
* 1 18885
+ 18890 69
= 542 18891
imp 18892 89
all 18893
imp 18894 89
imp 18895 89
imp 18889 18896
imp 18897 89
imp 18898 89
imp 18883 18899
imp 18900 89
imp 18901 89
imp 18876 18902
imp 18903 89
imp 18904 89
all 18905
imp 18906 89
imp 18907 89
all 18908
imp 18909 89
* 593 542
s 18911
= 184 18912
imp 18913 89
all 18914
imp 18915 89
* 1 18912
+ 18917 17
= 549 18918
imp 18919 89
all 18920
imp 18921 89
imp 18922 89
imp 18916 18923
imp 18924 89
imp 14280 10120
imp 14280 89
imp 18927 753
imp 18928 89
imp 18926 18929
imp 18930 89
* 1053 542
s 18932
= 850 18933
imp 18934 89
all 18935
imp 18936 89
* 1 18933
+ 18938 69
= 549 18939
imp 18940 89
all 18941
imp 18942 89
imp 18943 89
imp 18937 18944
imp 18945 89
imp 18946 89
imp 18931 18947
imp 18948 89
imp 18949 89
imp 18925 18950
imp 18951 89
imp 18952 89
all 18953
imp 18954 89
imp 18955 89
all 18956
imp 18957 89
= 695 18863
imp 18959 89
all 18960
imp 18961 89
+ 18868 127
= 542 18963
imp 18964 89
all 18965
imp 18966 89
imp 18967 89
imp 18962 18968
imp 18969 89
s 163
+ 18971 1
= 18972 18885
imp 18973 89
all 18974
imp 18975 89
+ 18890 163
= 542 18977
imp 18978 89
all 18979
imp 18980 89
imp 18981 89
imp 18976 18982
imp 18983 89
imp 18984 89
imp 18883 18985
imp 18986 89
imp 18987 89
imp 18970 18988
imp 18989 89
imp 18990 89
all 18991
imp 18992 89
spec 18956 5 4018
spec 18991 1 4018
= 695 2829
imp 18996 89
all 18997
imp 18998 89
* 591 549
s 19000
= 7 19001
imp 19002 89
all 19003
imp 19004 89
* 1 19001
+ 19006 5
= 720 19007
imp 19008 89
all 19009
imp 19010 89
imp 19011 89
imp 19005 19012
imp 19013 89
= 7 18863
imp 19015 89
all 19016
imp 19017 89
+ 18868 5
= 542 19019
imp 19020 89
all 19021
imp 19022 89
imp 19023 89
imp 19018 19024
imp 19025 89
imp 19014 19026
imp 9232 19027
imp 6283 3853
all 19029
spec 19030 17 4018
spec 19028 5 19031
mp 18999 19032 4018
mp 6592 19033 4018
mp 499 4018 19034
mp 3582 4018 4018
= 2328 2829
imp 19037 89
all 19038
imp 19039 89
= 790 6264
imp 19041 89
all 19042
imp 19043 89
* 789 549
s 19045
= 7 19046
imp 19047 89
all 19048
imp 19049 89
* 1 19046
+ 19051 5
= 720 19052
imp 19053 89
all 19054
imp 19055 89
imp 19056 89
imp 19050 19057
imp 19058 89
= 7 18885
imp 19060 89
all 19061
imp 19062 89
+ 18890 5
= 542 19064
imp 19065 89
all 19066
imp 19067 89
imp 19068 89
imp 19063 19069
imp 19070 89
imp 19059 19071
imp 19044 19072
spec 19030 183 4018
spec 19073 59 19074
= 695 947
imp 19076 89
all 19077
imp 19078 89
= 790 6
imp 19080 89
all 19081
imp 19082 89
imp 7197 19083
spec 190 183 4018
spec 19084 808 19085
mp 19079 19086 4018
mp 19040 19075 19087
mp 18094 19088 4018
mp 866 19036 19089
intro 19090
mp 3584 19035 19091
intro 19092
mp 3587 18995 19093
intro 19094
mp 18993 18994 19095
intro 19096
intro 19097
mp 18094 4018 4018
intro 19099
intro 19100
mp 18838 4018 19101
intro 19102
dne 19103
mp 18094 19098 19104
intro 19105
intro 19036
intro 19107
mp 18838 4018 19108
intro 19109
dne 19110
mp 3582 19106 19111
intro 19112
mp 18839 4018 4018
intro 19114
intro 19115
mp 18841 4018 19116
intro 19117
dne 19118
mp 18839 19113 19119
intro 19120
mp 6592 4018 4018
intro 19122
intro 19123
mp 18841 4018 19124
intro 19125
dne 19126
mp 6592 19121 19127
intro 19128
mp 18842 19129 4018
mp 18958 4018 19130
intro 19131
gen 19132
mp 18844 4018 19133
intro 19134
dne 19135
mp 18910 4018 19136
intro 19137
gen 19138
mp 18847 18861 19139
intro 19140
dne 19141
intro 19142
= 8 720
imp 19144 89
all 19145
imp 19146 89
spec 224 549 4201
spec 281 549 4133
mp 3356 19149 4018
mp 19147 19148 19150
mp 16175 19151 4018
mp 1515 19143 19152
mp 3593 4018 19153
intro 19154
* 851 394
s 19156
= 850 19157
imp 19158 89
all 19159
imp 19160 89
* 1 19157
+ 19162 69
= 542 19163
imp 19164 89
all 19165
imp 19166 89
imp 19167 89
imp 19161 19168
imp 19169 89
imp 19170 89
imp 3627 19171
imp 19172 89
imp 19173 89
imp 6857 19174
imp 19175 89
imp 19176 89
all 19177
imp 19178 89
imp 19179 89
all 19180
imp 19181 89
subst 755 1 549 4018 5438
* 3694 127
s 19184
= 6520 19185
imp 19186 89
all 19187
imp 19188 89
* 1 19185
+ 19190 720
= 142 19191
imp 19192 89
all 19193
imp 19194 89
imp 19195 89
imp 19189 19196
imp 19197 89
= 720 808
imp 19199 3069
imp 19199 89
imp 19201 753
imp 19202 89
imp 19200 19203
imp 19204 89
s 1328
+ 19206 1
* 6476 127
s 19208
= 19207 19209
imp 19210 89
all 19211
imp 19212 89
* 1 19209
+ 19214 1328
= 142 19215
imp 19216 89
all 19217
imp 19218 89
imp 19219 89
imp 19213 19220
imp 19221 89
imp 19222 89
imp 19205 19223
imp 19224 89
imp 19225 89
imp 19198 19226
imp 19227 89
imp 19228 89
all 19229
imp 19230 89
* 2829 142
s 19232
= 184 19233
imp 19234 89
all 19235
imp 19236 89
* 1 19233
+ 19238 17
= 394 19239
imp 19240 89
all 19241
imp 19242 89
imp 19243 89
imp 19237 19244
imp 19245 89
= 808 947
imp 19247 3576
imp 19247 89
imp 19249 753
imp 19250 89
imp 19248 19251
imp 19252 89
* 12143 142
s 19254
= 850 19255
imp 19256 89
all 19257
imp 19258 89
* 1 19255
+ 19260 69
= 394 19261
imp 19262 89
all 19263
imp 19264 89
imp 19265 89
imp 19259 19266
imp 19267 89
imp 19268 89
imp 19253 19269
imp 19270 89
imp 19271 89
imp 19246 19272
imp 19273 89
imp 19274 89
all 19275
imp 19276 89
imp 19277 89
spec 19278 542 4018
* 3348 17
s 19280
= 6507 19281
imp 19282 89
all 19283
imp 19284 89
* 1 19281
+ 19286 549
= 127 19287
imp 19288 89
all 19289
imp 19290 89
imp 19291 89
imp 19285 19292
imp 19293 89
= 394 720
imp 17985 19295
imp 17987 14468
imp 19297 89
imp 19296 19298
imp 19299 89
* 6004 17
s 19301
= 18732 19302
imp 19303 89
all 19304
imp 19305 89
* 1 19302
+ 19307 13111
= 127 19308
imp 19309 89
all 19310
imp 19311 89
imp 19312 89
imp 19306 19313
imp 19314 89
imp 19315 89
imp 19300 19316
imp 19317 89
imp 19318 89
imp 19294 19319
imp 19320 89
spec 19229 394 4018
* 3348 142
s 19323
= 6507 19324
imp 19325 89
all 19326
imp 19327 89
* 1 19324
+ 19329 549
= 394 19330
imp 19331 89
all 19332
imp 19333 89
imp 19334 89
imp 19328 19335
imp 19336 89
* 3694 394
s 19338
= 7 19339
imp 19340 89
all 19341
imp 19342 89
* 1 19339
+ 19344 5
= 542 19345
imp 19346 89
all 19347
imp 19348 89
imp 19349 89
imp 19343 19350
imp 19351 89
= 7 19185
imp 19353 89
all 19354
imp 19355 89
+ 19190 5
= 142 19357
imp 19358 89
all 19359
imp 19360 89
imp 19361 89
imp 19356 19362
imp 19363 89
imp 19352 19364
imp 6644 19365
imp 558 3863
imp 5997 19367
all 19368
spec 19369 549 4018
spec 19366 542 19370
mp 6639 19371 6664
mp 19337 19372 4018
mp 19294 4018 19373
mp 19300 4018 4018
mp 19315 19375 4018
intro 19376
mp 19318 19374 19377
intro 19378
mp 19321 19322 19379
intro 19380
mp 19231 19279 19381
intro 19382
subst 19182 549 1 19183 19383
mp 3593 4018 19384
intro 19385
mp 16175 19155 19386
intro 19387
dne 19388
intro 19389
gen 19390
mp 11493 18837 19391
intro 19392
mp 18696 18836 19393
intro 19394
mp 18699 18825 19395
intro 19396
mp 18823 18824 19397
intro 19398
intro 19399
mp 18708 4018 4018
intro 19401
intro 19402
mp 18710 4018 19403
intro 19404
dne 19405
mp 18708 19400 19406
intro 19407
intro 18837
intro 19409
mp 18710 4018 19410
intro 19411
dne 19412
mp 18694 19408 19413
intro 19414
mp 18711 19415 4018
mp 18786 4018 19416
intro 19417
gen 19418
mp 18713 4018 19419
intro 19420
dne 19421
mp 18758 4018 19422
intro 19423
gen 19424
mp 18716 18730 19425
intro 19426
dne 19427
intro 19428
mp 2940 4018 4018
intro 19430
intro 19431
mp 2942 4018 19432
intro 19433
dne 19434
mp 2940 19429 19435
intro 19436
mp 909 4018 4018
intro 19438
intro 19439
mp 2942 4018 19440
intro 19441
dne 19442
mp 909 19437 19443
intro 19444
mp 2943 4018 4018
intro 19446
intro 19447
mp 2945 4018 19448
intro 19449
dne 19450
mp 2943 19445 19451
intro 19452
mp 2945 4018 6760
intro 19454
dne 19455
mp 780 19453 19456
intro 19457
mp 2946 19458 4018
mp 18705 4018 19459
intro 19460
gen 19461
mp 2948 4018 19462
intro 19463
dne 19464
mp 18680 4018 19465
intro 19466
gen 19467
mp 2951 4018 19468
intro 19469
dne 19470
intro 19471
intro 19472
gen 19473
gen 19474
gen 19475
gen 19476
mp 2979 18655 19477
intro 19478
= 51 492
imp 19480 89
all 19481
imp 19482 89
imp 19483 89
imp 490 19484
imp 19485 89
imp 3366 3102
imp 3366 89
imp 19488 753
imp 19489 89
imp 19487 19490
imp 19491 89
= 51 859
imp 19493 89
all 19494
imp 19495 89
imp 19496 89
imp 857 19497
imp 19498 89
imp 19499 89
imp 19492 19500
imp 19501 89
imp 19502 89
imp 19486 19503
imp 19504 89
imp 19505 89
all 19506
imp 19507 89
imp 19508 89
all 19509
imp 19510 89
imp 784 19511
all 19512
imp 19513 89
imp 7019 19514
imp 19515 89
imp 19516 89
imp 7019 19517
imp 19518 89
imp 19519 89
all 19520
imp 19521 89
spec 2916 51 4018
* 313 51
s 19524
= 184 19525
imp 19526 89
all 19527
imp 19528 89
* 1 19525
+ 19530 17
= 51 19531
imp 19532 89
all 19533
imp 19534 89
imp 19535 89
imp 19529 19536
imp 19537 89
* 851 51
s 19539
= 850 19540
imp 19541 89
all 19542
imp 19543 89
* 1 19540
+ 19545 69
= 51 19546
imp 19547 89
all 19548
imp 19549 89
imp 19550 89
imp 19544 19551
imp 19552 89
imp 19553 89
imp 2959 19554
imp 19555 89
imp 19556 89
imp 19538 19557
imp 19558 89
imp 19559 89
all 19560
imp 19561 89
imp 19562 89
all 19563
imp 19564 89
imp 784 19565
all 19566
imp 19567 89
imp 7062 19568
imp 19569 89
imp 19570 89
imp 7062 19571
imp 19572 89
spec 19520 51 4018
= 747 7049
= 747 1
imp 19576 752
spec 125 747 4018
spec 19577 7049 19578
subst 19576 7108 7049 7133 7126
mp 19575 19579 19580
mp 7053 4018 19581
mp 7059 19582 7171
intro 19583
mp 7062 4018 19584
spec 196 1 4018
imp 112 201
imp 1617 19587
spec 17349 0 17350
spec 19588 1 19589
mp 784 19590 4018
mp 112 19591 4103
mp 195 19586 19592
intro 19593
dne 19594
intro 19595
gen 19596
mp 19567 19585 19597
intro 19598
mp 19570 19585 19599
intro 19600
mp 19573 19574 19601
intro 19602
mp 19522 19523 19603
intro 19604
gen 19605
mp 2919 19479 19606
intro 19607
imp 2386 1076
imp 19609 89
imp 19610 89
imp 780 19611
imp 19612 89
imp 19613 89
all 19614
imp 19615 89
imp 19616 89
all 19617
imp 19618 89
imp 1073 2863
all 19620
imp 19621 89
imp 5387 19622
imp 19623 89
imp 19624 89
imp 780 19625
imp 19626 89
imp 19627 89
all 19628
imp 19629 89
imp 19630 89
all 19631
imp 19632 89
imp 19633 119
imp 19619 19634
all 19635
all 19636
imp 2881 19637
all 19638
imp 784 1159
all 19640
imp 19641 89
imp 5417 19642
imp 19643 89
imp 19644 89
imp 780 19645
imp 19646 89
imp 19647 89
all 19648
imp 19649 89
imp 19650 89
all 19651
imp 19652 89
imp 784 3728
all 19654
imp 19655 89
imp 1476 19656
imp 19657 89
imp 19658 89
imp 780 19659
imp 19660 89
imp 19661 89
all 19662
imp 19663 89
imp 19664 89
all 19665
imp 19666 89
imp 19667 119
imp 19653 19668
all 19669
all 19670
ind 2881
imp 784 2863
all 19673
imp 19674 89
imp 1476 19675
imp 19676 89
imp 19677 89
imp 780 19678
imp 19679 89
imp 19680 89
all 19681
imp 19682 89
imp 19683 89
all 19684
imp 19685 89
imp 19686 753
imp 1259 1519
imp 19688 89
imp 19689 89
all 19690
imp 19691 89
imp 19692 843
imp 19692 89
imp 19694 753
imp 19695 89
imp 19693 19696
imp 19697 89
imp 19698 867
imp 19699 89
imp 19700 89
imp 499 19701
imp 19702 89
imp 19703 89
all 19704
imp 19705 89
imp 19706 89
all 19707
imp 19708 89
imp 784 19709
all 19710
imp 19711 89
imp 1476 19712
imp 19713 89
imp 19714 89
imp 780 19715
imp 19716 89
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
all 19721
imp 19722 89
imp 19723 753
all 19724
spec 1558 127 4018
spec 19725 183 19726
spec 19687 1 19727
mp 19667 19728 4018
subst 755 1 51 19729 5438
imp 784 981
all 19731
imp 19732 89
imp 1476 19733
imp 19734 89
imp 19735 89
imp 780 19736
imp 19737 89
imp 19738 89
all 19739
imp 19740 89
imp 19741 89
all 19742
imp 19743 89
imp 19744 753
spec 19725 17 19726
spec 19745 5 19746
mp 19653 19747 4018
subst 1920 51 1 19730 19748
intro 19749
intro 19750
gen 19751
gen 19752
mp 19671 19672 19753
imp 1515 9511
all 19755
imp 19756 89
imp 3574 19757
imp 19758 89
imp 19759 89
imp 780 19760
imp 19761 89
imp 19762 89
all 19763
imp 19764 89
imp 19765 89
all 19766
imp 19767 89
+ 3314 809
= 19769 812
imp 19770 89
all 19771
imp 19772 89
imp 19773 89
all 19774
imp 19775 89
imp 19776 89
imp 806 19777
imp 19778 89
imp 19779 89
imp 3286 19780
imp 19781 89
imp 3306 834
imp 19783 89
imp 19784 89
imp 19782 19785
imp 19786 89
imp 19787 89
all 19788
imp 19789 89
imp 19790 3102
imp 19790 89
imp 19792 753
imp 19793 89
imp 19791 19794
imp 19795 89
imp 19796 17847
imp 19797 89
imp 19798 89
imp 19768 19799
imp 19800 89
imp 19801 89
all 19802
imp 19803 89
imp 19804 89
all 19805
imp 7531 1293
all 19807
imp 19808 89
imp 5475 19809
imp 19810 89
imp 19811 89
imp 780 19812
imp 19813 89
imp 19814 89
all 19815
imp 19816 89
imp 19817 89
all 19818
imp 19819 89
imp 1133 3487
all 19821
imp 19822 89
imp 4376 19823
imp 19824 89
imp 19825 89
imp 780 19826
imp 19827 89
imp 19828 89
all 19829
imp 19830 89
imp 19831 89
all 19832
imp 19833 89
imp 16511 7506
imp 19835 89
imp 19836 89
all 19837
imp 19838 89
imp 19839 2758
imp 19839 89
imp 19841 753
imp 19842 89
imp 19840 19843
imp 19844 89
imp 19845 1367
imp 19846 89
imp 19847 89
imp 19834 19848
imp 19849 89
imp 19850 89
all 19851
imp 19852 89
imp 19853 89
all 19854
imp 19855 89
imp 19820 19856
imp 1198 9511
all 19858
imp 19859 89
imp 1194 19860
imp 19861 89
imp 19862 89
imp 780 19863
imp 19864 89
imp 19865 89
all 19866
imp 19867 89
imp 19868 89
all 19869
imp 19870 89
imp 833 10017
all 19872
imp 19873 89
imp 1227 19874
imp 19875 89
imp 19876 89
imp 780 19877
imp 19878 89
imp 19879 89
all 19880
imp 19881 89
imp 19882 89
all 19883
imp 19884 89
= 1345 808
imp 19886 89
all 19887
imp 19888 89
imp 19889 1134
imp 19890 89
imp 19891 89
imp 7775 19892
imp 19893 89
imp 19894 89
all 19895
imp 19896 89
imp 19897 1359
imp 19897 89
imp 19899 753
imp 19900 89
imp 19898 19901
imp 19902 89
imp 19903 1367
imp 19904 89
imp 19905 89
imp 19885 19906
imp 19907 89
imp 19908 89
all 19909
imp 19910 89
imp 19911 89
all 19912
imp 19913 89
imp 19871 19914
all 19915
spec 7956 127 7957
spec 19916 17 19917
spec 19857 5 19918
mp 19619 19919 4018
imp 955 10078
all 19921
imp 19922 89
imp 4418 19923
imp 19924 89
imp 19925 89
imp 780 19926
imp 19927 89
imp 19928 89
all 19929
imp 19930 89
imp 19931 89
all 19932
imp 19933 89
= 7608 947
imp 19935 89
all 19936
imp 19937 89
imp 19938 89
imp 3249 19939
imp 19940 89
+ 7616 1109
= 19942 1112
imp 19943 89
all 19944
imp 19945 89
imp 19946 89
all 19947
imp 19948 89
imp 19949 89
imp 1108 19950
imp 19951 89
imp 19952 89
imp 19941 19953
imp 19954 89
= 6520 3694
imp 19956 89
all 19957
imp 19958 89
imp 19959 3703
imp 19960 89
imp 19961 89
imp 19955 19962
imp 19963 89
imp 19964 89
all 19965
imp 19966 89
imp 19967 3019
imp 19967 89
imp 19969 753
imp 19970 89
imp 19968 19971
imp 19972 89
imp 19973 17880
imp 19974 89
imp 19975 89
imp 19934 19976
imp 19977 89
imp 19978 89
all 19979
imp 19980 89
imp 19981 89
all 19982
imp 3356 9559
all 19984
imp 19985 89
imp 8118 19986
imp 19987 89
imp 19988 89
imp 780 19989
imp 19990 89
imp 19991 89
all 19992
imp 19993 89
imp 19994 89
all 19995
imp 19996 89
imp 3702 3548
all 19998
imp 19999 89
imp 11826 20000
imp 20001 89
imp 20002 89
imp 780 20003
imp 20004 89
imp 20005 89
all 20006
imp 20007 89
imp 20008 89
all 20009
imp 20010 89
imp 1267 10254
all 20012
imp 20013 89
imp 11852 20014
imp 20015 89
imp 20016 89
imp 780 20017
imp 20018 89
imp 20019 89
all 20020
imp 20021 89
imp 20022 89
all 20023
imp 20024 89
= 8370 914
imp 20026 89
all 20027
imp 20028 89
imp 20029 89
imp 8369 20030
imp 20031 89
+ 8378 930
= 20033 933
imp 20034 89
all 20035
imp 20036 89
imp 20037 89
all 20038
imp 20039 89
imp 20040 89
imp 928 20041
imp 20042 89
imp 20043 89
imp 20032 20044
imp 20045 89
= 6640 2829
imp 20047 89
all 20048
imp 20049 89
imp 20050 2838
imp 20051 89
imp 20052 89
imp 20046 20053
imp 20054 89
imp 20055 89
all 20056
imp 20057 89
imp 20058 2981
imp 20058 89
imp 20060 753
imp 20061 89
imp 20059 20062
imp 20063 89
imp 20064 1367
imp 20065 89
imp 20066 89
imp 20025 20067
imp 20068 89
imp 20069 89
all 20070
imp 20071 89
imp 20072 89
all 20073
imp 20074 89
imp 20011 20075
imp 1198 10078
all 20077
imp 20078 89
imp 1194 20079
imp 20080 89
imp 20081 89
imp 780 20082
imp 20083 89
imp 20084 89
all 20085
imp 20086 89
imp 20087 89
all 20088
imp 20089 89
imp 833 10433
all 20091
imp 20092 89
imp 1227 20093
imp 20094 89
imp 20095 89
imp 780 20096
imp 20097 89
imp 20098 89
all 20099
imp 20100 89
imp 20101 89
all 20102
imp 20103 89
= 1312 929
imp 20105 89
all 20106
imp 20107 89
imp 20108 89
imp 1311 20109
imp 20110 89
+ 1327 1243
= 20112 1246
imp 20113 89
all 20114
imp 20115 89
imp 20116 89
all 20117
imp 20118 89
imp 20119 89
imp 1241 20120
imp 20121 89
imp 20122 89
imp 20111 20123
imp 20124 89
= 1345 6264
imp 20126 89
all 20127
imp 20128 89
imp 20129 9237
imp 20130 89
imp 20131 89
imp 20125 20132
imp 20133 89
imp 20134 89
all 20135
imp 20136 89
imp 20137 1359
imp 20137 89
imp 20139 753
imp 20140 89
imp 20138 20141
imp 20142 89
imp 20143 1367
imp 20144 89
imp 20145 89
imp 20104 20146
imp 20147 89
imp 20148 89
all 20149
imp 20150 89
imp 20151 89
all 20152
imp 20153 89
imp 20090 20154
all 20155
imp 7874 1137
imp 20157 89
imp 20158 89
all 20159
imp 20160 89
imp 20161 843
imp 20161 89
imp 20163 753
imp 20164 89
imp 20162 20165
imp 20166 89
imp 20167 867
imp 20168 89
imp 20169 89
imp 499 20170
imp 20171 89
imp 20172 89
all 20173
imp 20174 89
imp 20175 89
all 20176
imp 20177 89
imp 1198 20178
all 20179
imp 20180 89
imp 1194 20181
imp 20182 89
imp 20183 89
imp 780 20184
imp 20185 89
imp 20186 89
all 20187
imp 20188 89
imp 20189 89
all 20190
imp 20191 89
imp 10557 1271
imp 20193 89
imp 20194 89
all 20195
imp 20196 89
imp 20197 843
imp 20197 89
imp 20199 753
imp 20200 89
imp 20198 20201
imp 20202 89
imp 20203 867
imp 20204 89
imp 20205 89
imp 499 20206
imp 20207 89
imp 20208 89
all 20209
imp 20210 89
imp 20211 89
all 20212
imp 20213 89
imp 833 20214
all 20215
imp 20216 89
imp 1227 20217
imp 20218 89
imp 20219 89
imp 780 20220
imp 20221 89
imp 20222 89
all 20223
imp 20224 89
imp 20225 89
all 20226
imp 20227 89
imp 11966 1353
imp 20229 89
imp 20230 89
all 20231
imp 20232 89
imp 20233 1359
imp 20233 89
imp 20235 753
imp 20236 89
imp 20234 20237
imp 20238 89
imp 20239 1367
imp 20240 89
imp 20241 89
imp 20228 20242
imp 20243 89
imp 20244 89
all 20245
imp 20246 89
imp 20247 89
all 20248
imp 20249 89
imp 20192 20250
all 20251
all 20252
spec 1382 542 4018
spec 20253 593 20254
spec 20156 142 20255
spec 20076 17 20256
mp 19997 20257 4018
= 394 142
subst 3019 394 378 4018 8102
= 1050 1
subst 2758 142 59 4018 15254
= 5157 69
imp 955 10017
all 20264
imp 20265 89
imp 9833 20266
imp 20267 89
imp 20268 89
imp 780 20269
imp 20270 89
imp 20271 89
all 20272
imp 20273 89
imp 20274 89
all 20275
imp 20276 89
imp 1267 10193
all 20278
imp 20279 89
imp 9911 20280
imp 20281 89
imp 20282 89
imp 780 20283
imp 20284 89
imp 20285 89
all 20286
imp 20287 89
imp 20288 89
all 20289
imp 20290 89
imp 9963 20014
imp 20292 89
imp 20293 89
imp 780 20294
imp 20295 89
imp 20296 89
all 20297
imp 20298 89
imp 20299 89
all 20300
imp 20301 89
imp 20302 4135
imp 20291 20303
imp 7323 10372
all 20305
imp 20306 89
imp 10104 20307
imp 20308 89
imp 20309 89
imp 780 20310
imp 20311 89
imp 20312 89
all 20313
imp 20314 89
imp 20315 89
all 20316
imp 20317 89
imp 7323 10433
all 20319
imp 20320 89
imp 8590 20321
imp 20322 89
imp 20323 89
imp 780 20324
imp 20325 89
imp 20326 89
all 20327
imp 20328 89
imp 20329 89
all 20330
imp 20331 89
imp 20332 119
imp 20318 20333
all 20334
spec 20335 127 4018
spec 20304 5 20336
mp 20277 20337 4018
mp 19934 20338 4018
subst 3102 127 5 20339 8469
= 70 69
imp 19955 7637
imp 20342 89
imp 20343 89
all 20344
imp 20345 89
imp 20346 3018
imp 20346 89
imp 20348 3369
imp 20349 89
imp 20347 20350
imp 20351 89
imp 8392 1134
imp 20353 89
imp 20354 89
all 20355
imp 20356 89
imp 20357 89
= 12144 914
imp 20359 89
all 20360
imp 20361 89
imp 20362 89
imp 12142 20363
imp 20364 89
+ 12152 930
= 20366 933
imp 20367 89
all 20368
imp 20369 89
imp 20370 89
all 20371
imp 20372 89
imp 20373 89
imp 928 20374
imp 20375 89
imp 20376 89
imp 20365 20377
imp 20378 89
imp 20379 956
imp 20380 89
imp 20381 89
all 20382
imp 20383 89
imp 20384 89
imp 20046 8399
imp 20386 89
imp 20387 89
all 20388
imp 20389 89
= 127 549
imp 20390 20391
imp 20390 89
imp 20393 3343
imp 20394 89
imp 20392 20395
imp 20396 89
imp 20064 7258
imp 20397 20398
imp 20385 20399
imp 16229 20400
= 12271 929
imp 20402 89
all 20403
imp 20404 89
imp 20405 89
imp 12269 20406
imp 20407 89
+ 12279 1243
= 20409 1246
imp 20410 89
all 20411
imp 20412 89
imp 20413 89
all 20414
imp 20415 89
imp 20416 89
imp 1241 20417
imp 20418 89
imp 20419 89
imp 20408 20420
imp 20421 89
imp 20422 1268
imp 20423 89
imp 20424 89
all 20425
imp 20426 89
imp 20427 89
= 12144 929
imp 20429 89
all 20430
imp 20431 89
imp 20432 89
imp 12142 20433
imp 20434 89
+ 12152 1243
= 20436 1246
imp 20437 89
all 20438
imp 20439 89
imp 20440 89
all 20441
imp 20442 89
imp 20443 89
imp 1241 20444
imp 20445 89
imp 20446 89
imp 20435 20447
imp 20448 89
= 10159 914
imp 20450 89
all 20451
imp 20452 89
imp 20453 1268
imp 20454 89
imp 20455 89
imp 20449 20456
imp 20457 89
imp 20458 89
all 20459
imp 20460 89
= 5 720
imp 20461 20462
imp 20461 89
imp 20464 2793
imp 20465 89
imp 20463 20466
imp 20467 89
= 10159 6264
imp 20469 89
all 20470
imp 20471 89
imp 20472 9237
imp 20473 89
imp 20474 89
imp 20449 20475
imp 20476 89
imp 20477 89
all 20478
imp 20479 89
imp 20480 2921
imp 20480 89
imp 20482 753
imp 20483 89
imp 20481 20484
imp 20485 89
imp 20486 119
imp 20468 20487
imp 20428 20488
imp 16299 20489
all 20490
= 748 929
imp 20492 89
all 20493
imp 20494 89
= 59 1242
imp 20496 89
all 20497
imp 20498 89
imp 754 10120
imp 20499 20500
all 20501
imp 20502 89
imp 20495 20503
imp 20504 89
+ 12663 1
= 20506 1242
imp 20507 89
all 20508
imp 20509 89
imp 20510 89
imp 20495 20511
imp 20512 89
* 1242 17
+ 20514 7381
= 20515 7384
imp 20516 89
all 20517
imp 20518 89
imp 20519 89
all 20520
imp 20521 89
imp 20522 89
imp 7380 20523
imp 20524 89
imp 20525 89
imp 20513 20526
imp 20527 89
imp 20528 7324
imp 20529 89
imp 20530 89
all 20531
imp 20532 89
imp 20533 89
imp 9494 2525
imp 9496 2793
imp 20536 89
imp 20535 20537
imp 20538 89
imp 9548 119
imp 20539 20540
imp 20534 20541
imp 20505 20542
all 20543
all 20544
= 748 1242
imp 20546 89
all 20547
imp 20548 89
= 59 3421
imp 20550 89
all 20551
imp 20552 89
imp 754 10296
imp 20553 20554
all 20555
imp 20556 89
imp 20549 20557
imp 20558 89
imp 12090 1035
imp 20560 89
imp 20561 89
all 20562
imp 20563 89
imp 20564 89
imp 3453 1038
imp 20566 89
imp 20567 89
all 20568
imp 20569 89
imp 20570 2525
imp 20570 89
imp 20572 2793
imp 20573 89
imp 20571 20574
imp 20575 89
imp 3453 2801
imp 20577 89
imp 20578 89
all 20579
imp 20580 89
imp 20581 843
imp 20581 89
imp 20583 753
imp 20584 89
imp 20582 20585
imp 20586 89
imp 20587 119
imp 20576 20588
imp 20565 20589
imp 20559 20590
all 20591
all 20592
all 20593
spec 2820 720 4018
spec 20594 549 20595
spec 20545 542 20596
spec 20491 17 20597
spec 20401 1 20598
mp 10913 20599 4018
mp 20358 20600 4018
mp 20352 20601 4018
mp 19973 20602 4018
subst 1359 17 1 20603 5585
refl 59
law 20605
subst 20341 1 17 20604 20606
subst 20263 5 127 20340 20607
subst 20261 59 142 20262 20608
subst 2758 378 394 20260 20609
intro 20610
mp 17879 4018 4018
intro 20612
intro 20613
mp 19974 4018 20614
intro 20615
dne 20616
mp 17879 20611 20617
intro 20618
mp 19973 4018 4018
intro 20620
intro 20621
mp 19974 4018 20622
intro 20623
dne 20624
mp 19973 20619 20625
intro 20626
mp 19975 4018 4018
intro 20628
intro 20629
mp 19977 4018 20630
intro 20631
dne 20632
mp 19975 20627 20633
intro 20634
mp 19934 4018 4018
intro 20636
intro 20637
mp 19977 4018 20638
intro 20639
dne 20640
mp 19934 20635 20641
intro 20642
mp 19978 20643 4018
mp 20259 4018 20644
intro 20645
gen 20646
mp 19980 4018 20647
intro 20648
dne 20649
mp 17609 4018 20650
intro 20651
gen 20652
mp 19983 20258 20653
intro 20654
dne 20655
intro 20656
mp 17846 4018 4018
intro 20658
intro 20659
mp 19797 4018 20660
intro 20661
dne 20662
mp 17846 20657 20663
intro 20664
mp 19796 4018 4018
intro 20666
intro 20667
mp 19797 4018 20668
intro 20669
dne 20670
mp 19796 20665 20671
intro 20672
mp 19798 4018 4018
intro 20674
intro 20675
mp 19800 4018 20676
intro 20677
dne 20678
mp 19798 20673 20679
intro 20680
mp 19768 4018 4018
intro 20682
intro 20683
mp 19800 4018 20684
intro 20685
dne 20686
mp 19768 20681 20687
intro 20688
mp 19801 20689 4018
mp 5575 4018 20690
intro 20691
gen 20692
mp 19803 4018 20693
intro 20694
dne 20695
mp 37 4018 20696
intro 20697
gen 20698
mp 19806 19920 20699
intro 20700
dne 20701
intro 20702
intro 20703
gen 20704
gen 20705
intro 20706
gen 20707
mp 19639 19754 20708
intro 20709
intro 20710
gen 20711
gen 20712
mp 2886 19608 20713
intro 20714
mp 2809 4018 4018
intro 20716
intro 20717
mp 2811 4018 20718
intro 20719
dne 20720
imp 17106 1350
imp 20722 89
imp 20723 89
all 20724
imp 20725 89
imp 20726 89
imp 1073 89
imp 1387 20728
imp 20729 89
imp 20730 89
imp 17188 20731
imp 20732 89
imp 20733 89
all 20734
imp 20735 89
imp 713 1350
imp 20737 89
imp 20738 89
imp 17188 20739
imp 20740 89
imp 20741 89
all 20742
imp 20743 89
imp 20736 20744
imp 20727 20745
imp 9214 20746
imp 17151 1596
imp 20748 89
imp 20749 89
all 20750
imp 20751 89
imp 20752 89
+ 378 809
= 20754 812
imp 20755 89
all 20756
imp 20757 89
imp 20758 89
all 20759
imp 20760 89
imp 20761 89
imp 806 20762
imp 20763 89
imp 20764 89
imp 17123 20765
imp 20766 89
imp 20767 2721
imp 20768 89
imp 20769 89
all 20770
imp 20771 89
imp 20767 2729
imp 20773 89
imp 20774 89
all 20775
imp 20776 89
imp 20772 20777
imp 20753 20778
imp 9299 20779
all 20780
spec 2752 142 4018
spec 20781 127 20782
spec 20747 17 20783
mp 2764 20784 4018
mp 2791 20785 4018
mp 2806 20786 4018
mp 1043 4018 20787
intro 20788
mp 2808 20721 20789
subst 755 1 51 20790 5438
mp 2794 4018 4018
intro 20792
intro 20793
mp 2796 4018 20794
intro 20795
dne 20796
mp 1045 20797 4018
subst 1920 51 1 20791 20798
mp 119 4018 20799
intro 20800
mp 2807 4018 4018
intro 20802
intro 20803
mp 2811 4018 20804
intro 20805
dne 20806
imp 20744 20736
imp 20777 20772
all 20809
spec 2756 142 4018
spec 20810 127 20811
spec 20808 17 20812
mp 1043 20813 4018
mp 2806 20807 20814
subst 755 1 17 20815 5438
mp 2792 4018 4018
intro 20817
intro 20818
mp 2796 4018 20819
intro 20820
dne 20821
mp 1043 20822 4018
subst 1920 17 1 20816 20823
mp 119 4018 20824
intro 20825
mp 1045 20801 20826
intro 20827
dne 20828
intro 20829
intro 20830
intro 20831
intro 20832
gen 20833
gen 20834
gen 20835
gen 20836
gen 20837
mp 2821 20715 20838
intro 20839
= 695 591
imp 20841 89
all 20842
imp 20843 89
imp 20844 3196
imp 20845 89
imp 20846 89
imp 16833 20847
imp 20848 89
imp 20849 89
all 20850
imp 20851 89
spec 20850 1 4018
imp 665 6198
imp 2352 20854
spec 7200 17 7201
spec 20855 183 20856
mp 2204 20857 4018
mp 9399 20858 9416
mp 616 4018 20859
imp 665 201
imp 2267 20861
spec 17349 17 17350
spec 20862 183 20863
mp 453 20864 4018
mp 9399 20865 9416
mp 317 20860 20866
intro 20867
mp 2720 16957 20868
intro 20869
mp 2723 20853 20870
intro 20871
intro 20872
mp 453 20873 16938
intro 20874
mp 2204 20875 16946
intro 20876
mp 2728 20877 16954
intro 20878
mp 2717 20879 16962
intro 20880
mp 2731 20881 4018
mp 20852 4018 20882
intro 20883
gen 20884
mp 2733 4018 20885
intro 20886
dne 20887
intro 20888
gen 20889
gen 20890
gen 20891
mp 2757 20840 20892
intro 20893
imp 3212 89
imp 20895 9464
imp 3204 20896
imp 3155 20897
imp 9598 2721
imp 20899 89
imp 20900 89
all 20901
imp 20902 89
imp 9598 2729
imp 20904 89
imp 20905 89
all 20906
imp 20907 89
imp 20908 89
imp 17000 1596
imp 20910 89
imp 20911 89
all 20912
imp 20913 89
imp 20909 20914
imp 20903 20915
imp 2764 20916
all 20917
spec 2745 17 4018
spec 20918 5 20919
spec 20898 1 20920
mp 2216 20921 4018
mp 2726 20922 4018
mp 2735 20923 4018
mp 2740 4018 20924
intro 20925
dne 20926
intro 20927
intro 20928
intro 20929
gen 20930
gen 20931
gen 20932
mp 2753 20894 20933
intro 20934
imp 16833 2356
imp 20936 89
imp 20937 89
all 20938
imp 20939 89
spec 20938 1 4018
spec 6440 17 6441
spec 6447 17 6448
mp 616 20943 4018
mp 405 20942 20944
mp 18477 20945 4018
mp 2204 4018 20946
spec 224 17 4201
mp 317 4134 4018
mp 294 20948 20949
mp 3156 20950 4018
mp 453 20947 20951
intro 20952
mp 2728 16957 20953
intro 20954
mp 2731 20941 20955
intro 20956
mp 20940 4018 20957
intro 20958
dne 20959
mp 9464 4018 20960
intro 20961
+ 2056 1782
= 20963 2249
imp 20964 89
all 20965
imp 20966 89
imp 20967 89
all 20968
imp 20969 89
imp 20970 89
imp 2703 20971
imp 20972 89
imp 20973 89
imp 2342 20974
imp 20975 89
imp 20976 2297
imp 20977 89
imp 3187 2822
imp 20979 89
imp 20980 89
spec 20981 5 4018
+ 2054 2013
= 20983 3174
imp 20984 89
all 20985
imp 20986 89
imp 20987 89
all 20988
imp 20989 89
imp 20990 89
imp 16805 20991
imp 20992 89
imp 20993 89
imp 3171 20994
imp 20995 89
imp 16833 20996
spec 16927 5 16928
spec 20997 1 20998
mp 2717 20999 4018
mp 20976 4018 21000
spec 6440 1 6441
spec 6447 1 6448
subst 755 1 17 4018 5438
subst 6446 17 1 21004 4018
mp 188 21003 21005
mp 123 21002 21006
imp 16833 1921
imp 2764 21008
imp 9598 202
imp 9214 21010
all 21011
spec 2695 127 4018
spec 21012 5 21013
spec 21009 1 21014
mp 3155 21015 4018
mp 2717 21016 4018
mp 202 21007 21017
mp 201 21001 21018
intro 21019
mp 20978 20982 21020
intro 21021
subst 9603 1 17 4018 21022
mp 9464 4018 21023
intro 21024
mp 3156 20962 21025
intro 21026
dne 21027
mp 9464 4018 21028
intro 21029
imp 2717 2822
imp 21031 89
imp 16833 1596
imp 21033 89
imp 21034 89
spec 21035 1 4018
spec 224 5 4201
= 7 183
imp 21038 89
all 21039
imp 21040 89
spec 281 5 4133
subst 843 5 17 4018 5113
subst 188 17 5 21043 4018
mp 21041 21042 21044
mp 219 21037 21045
subst 755 1 5 4018 5438
mp 119 21017 21047
intro 21048
mp 3157 21046 21049
mp 409 16957 21050
intro 21051
mp 21032 21036 21052
intro 21053
subst 9603 5 17 4018 21054
mp 9464 4018 21055
intro 21056
mp 18477 21030 21057
intro 21058
dne 21059
intro 21060
mp 317 4018 4018
intro 21062
intro 21063
mp 2719 4018 21064
intro 21065
dne 21066
mp 317 21061 21067
intro 21068
mp 616 4018 4018
intro 21070
intro 21071
mp 2719 4018 21072
intro 21073
dne 21074
mp 616 21069 21075
intro 21076
mp 2720 4018 4018
intro 21078
intro 21079
mp 2722 4018 21080
intro 21081
dne 21082
mp 2720 21077 21083
intro 21084
mp 2722 4018 16959
intro 21086
dne 21087
mp 2717 21085 21088
intro 21089
mp 2723 21090 4018
mp 9464 4018 21091
intro 21092
gen 21093
mp 2725 4018 21094
intro 21095
dne 21096
intro 21097
intro 21098
intro 21099
gen 21100
gen 21101
gen 21102
mp 2746 20935 21103
intro 21104
* 127 127
+ 21106 1579
= 21107 1582
imp 21108 89
all 21109
imp 21110 89
imp 21111 89
all 21112
imp 21113 89
+ 2283 1782
= 21115 2249
imp 21116 89
all 21117
imp 21118 89
imp 21119 89
all 21120
imp 21121 89
imp 21122 89
imp 2342 21123
imp 3155 21124
spec 2690 17 4018
spec 21125 5 21126
mp 2216 21127 4018
mp 2241 21128 4018
subst 843 5 1 4018 5113
subst 2263 1 5 21130 4018
mp 21114 21129 21131
intro 21132
mp 2224 4018 4018
intro 21134
intro 21135
mp 2316 4018 21136
intro 21137
dne 21138
mp 2224 21133 21139
intro 21140
mp 1577 4018 4018
intro 21142
intro 21143
mp 2316 4018 21144
intro 21145
dne 21146
mp 1577 21141 21147
intro 21148
mp 2317 4018 4018
intro 21150
intro 21151
mp 2319 4018 21152
intro 21153
dne 21154
mp 2317 21149 21155
intro 21156
mp 2241 4018 4018
intro 21158
intro 21159
mp 2319 4018 21160
intro 21161
dne 21162
mp 2241 21157 21163
intro 21164
mp 2320 21165 4018
intro 21166
intro 21167
intro 21168
gen 21169
gen 21170
gen 21171
mp 2696 21105 21172
intro 21173
spec 213 1 4018
imp 259 4041
spec 204 0 4018
spec 21176 1 21177
= 246 51
imp 21179 89
all 21180
imp 21181 89
imp 259 259
imp 21182 21183
spec 8790 51 8791
spec 21184 1 21185
spec 107 51 4018
mp 21182 21186 21187
spec 8787 1 8792
mp 8785 21189 8794
mp 752 4018 4018
intro 21191
intro 21192
mp 2313 4018 21193
intro 21194
dne 21195
mp 752 21190 21196
mp 259 21188 21197
mp 259 21178 21198
subst 755 1 0 4018 5438
mp 4040 21199 21200
intro 21201
mp 207 21175 21202
= 268 183
imp 21204 89
all 21205
imp 21206 89
= 2234 183
imp 21208 89
all 21209
imp 21210 89
spec 196 6 4018
= 128 183
imp 21213 89
all 21214
imp 21215 89
imp 665 17325
imp 2332 21217
= 790 17
imp 21219 89
all 21220
imp 21221 89
= 790 5
imp 21223 89
all 21224
imp 21225 89
imp 123 21226
imp 21222 21227
all 21228
spec 140 798 4018
spec 21229 17 21230
spec 21218 6 21231
mp 2238 4018 4018
intro 21233
intro 21234
mp 2240 4018 21235
intro 21236
dne 21237
mp 2238 21232 21238
= 6 0
imp 21240 89
imp 207 665
imp 4291 21242
spec 1641 17 4018
spec 21243 6 21244
mp 21207 21245 4018
nz 5
law 21247
mp 21241 21246 21248
mp 21216 21239 21249
mp 21211 21212 21250
intro 21251
imp 1759 89
* 5 183
= 268 21254
imp 21255 89
all 21256
imp 21257 89
imp 21253 21207
imp 21258 21259
imp 21259 21258
imp 21261 89
imp 21260 21262
= 1581 69
imp 21264 89
all 21265
imp 21266 89
imp 4287 89
imp 21268 4291
imp 21267 21269
imp 21269 21267
imp 21271 89
imp 21270 21272
imp 21273 89
imp 3155 21274
imp 4295 89
imp 21276 4248
imp 5306 21277
imp 21277 5306
imp 21279 89
imp 21278 21280
imp 21281 89
imp 2764 21282
all 21283
spec 2650 17 4018
spec 21284 1 21285
spec 21275 6 21286
mp 2216 21287 4018
mp 21260 4018 4018
intro 21289
intro 21290
mp 21263 21288 21291
intro 21292
dne 21293
* 17 313
+ 21295 51
+ 21296 1579
= 21297 1582
imp 21298 89
all 21299
imp 21300 89
imp 21301 89
all 21302
imp 21303 89
imp 21304 21258
imp 21258 21304
imp 21306 89
imp 21305 21307
* 127 591
+ 21309 17
+ 21310 1782
= 21311 1794
imp 21312 89
all 21313
imp 21314 89
imp 21315 89
all 21316
imp 21317 89
= 1581 21295
imp 21319 89
all 21320
imp 21321 89
imp 21318 21322
imp 21322 21318
imp 21324 89
imp 21323 21325
imp 21326 89
+ 2164 2013
= 21328 9077
imp 21329 89
all 21330
imp 21331 89
imp 21332 89
all 21333
imp 21334 89
imp 21335 4295
imp 4295 21335
imp 21337 89
imp 21336 21338
imp 21339 89
all 21340
* 1 6
spec 2685 17 4018
spec 21341 21342 21343
spec 21327 51 21344
mp 21305 4018 4018
intro 21346
intro 21347
mp 21308 21345 21348
intro 21349
dne 21350
+ 21309 51
+ 21352 1782
= 21353 1794
imp 21354 89
all 21355
imp 21356 89
imp 21357 89
all 21358
imp 21359 89
+ 21342 51
* 1 1
+ 236 51
= 21362 21363
subst 843 5 208 4018 5113
* 6 6
= 21366 1
+ 1 21362
+ 1 21368
+ 51 21369
* 1 17365
+ 21371 51
* 5 798
+ 21373 51
= 1 21374
= 21374 1
+ 21369 51
+ 5 369
+ 5 21378
+ 21379 51
= 21380 1
+ 51 21368
+ 1 21382
+ 5 246
+ 51 8
= 21384 21385
spec 34 1 4018
spec 33 51 21387
spec 21386 21368 21388
+ 21368 51
+ 1 21390
+ 21378 51
+ 5 21392
= 21393 8
= 21392 1
+ 51 21362
+ 1 21396
spec 21386 21362 21388
+ 21362 51
+ 1 21399
+ 369 51
+ 5 21401
= 21402 8
+ 369 1
+ 1 369
= 21404 21405
spec 15 21362 4018
spec 21406 51 21407
refl 21400
law 21409
subst 21403 21399 21396 21408 21410
+ 21378 1
+ 5 21404
= 21412 21413
spec 23 1 4018
spec 22 21362 21415
spec 21414 51 21416
subst 21395 21400 21397 21411 21417
subst 21395 21397 21382 21398 21418
refl 21391
law 21420
subst 21394 21390 21382 21419 21421
+ 21379 1
+ 5 21412
= 21423 21424
spec 22 21368 21415
spec 21425 51 21426
subst 21381 21391 21383 21422 21427
subst 21381 21383 21370 21389 21428
= 21374 7155
= 21373 1
+ 51 246
* 1 21432
+ 51 3785
* 5 21434
= 21435 1
* 1 246
+ 52 21437
* 5 3785
+ 5268 21439
= 21440 1
+ 1 21437
+ 5 21439
= 21443 8
= 21439 1
+ 52 21362
+ 5268 369
= 21447 21405
refl 21446
law 21449
subst 21448 52 1 5286 21450
spec 5293 1 5294
subst 21445 21446 21368 21451 21452
refl 21442
law 21454
subst 21444 21437 21368 21453 21455
+ 1 21439
= 21440 21457
refl 21438
law 21459
subst 21458 52 1 5286 21460
subst 21441 21442 21369 21456 21461
spec 5293 246 5294
subst 21436 21438 21369 21462 21463
= 21373 59
= 798 1
+ 246 51
+ 3785 51
= 21468 1
+ 51 7155
+ 51 4217
= 21471 246
spec 15 1 4018
spec 14 51 21473
refl 21470
law 21475
subst 21472 7155 246 21474 21476
+ 3785 1
= 21478 21385
all 21479
spec 23 51 4018
spec 21480 1 21481
spec 21479 51 21482
subst 21469 21470 21432 21477 21483
s 246
= 1 21468
+ 246 0
s 21487
+ 3785 0
s 21489
= 21490 208
add0 246
law 21492
refl 21488
law 21494
subst 21491 21487 246 21493 21495
addS 246 0
law 21497
subst 21469 21488 21485 21496 21498
refl 21467
law 21500
subst 21486 21467 21485 21499 21501
= 798 208
= 6 1
= 1 4217
= 4217 1
s 7137
= 4228 208
add0 1
law 21509
refl 21507
law 21511
subst 21508 7137 1 21510 21512
addS 1 0
law 21514
subst 21506 21507 208 21513 21515
refl 7155
law 21517
subst 21505 7155 208 21516 21518
subst 21504 7155 246 21474 21519
refl 17365
law 21521
subst 21503 208 246 21520 21522
subst 21466 21485 21467 21502 21523
subst 21466 21467 21432 21484 21524
refl 21371
law 21526
subst 21465 17365 21432 21525 21527
subst 21431 21433 21369 21464 21528
refl 21372
law 21530
subst 21430 21371 21369 21529 21531
subst 21376 21377 21370 21429 21532
subst 21375 21372 21370 21533 21531
* 246 246
* 3785 3785
= 21536 1
+ 246 21368
spec 21479 21368 21482
* 51 246
+ 21540 21437
* 51 3785
+ 21542 21439
= 21543 1
+ 246 21437
+ 3785 21439
= 21546 21478
refl 21545
law 21548
subst 21547 21437 21368 21453 21549
= 21543 21457
= 21542 1
+ 7048 55
+ 7048 766
= 21554 1
+ 51 55
+ 51 766
= 21557 246
refl 21556
law 21559
subst 21558 55 1 5182 21560
+ 1 766
= 21554 21562
refl 21553
law 21564
subst 21563 7048 51 7128 21565
subst 21555 21556 246 21561 21566
= 21540 21553
* 51 8
+ 766 55
= 21569 21570
all 21571
spec 74 51 4018
spec 21572 51 21573
spec 21568 1 21574
subst 21552 21553 246 21567 21575
refl 21541
law 21577
subst 21551 21540 246 21576 21578
subst 21544 21545 21538 21550 21579
spec 5193 1 5194
spec 5192 246 21581
subst 21537 21541 21538 21580 21582
subst 21537 21538 21370 21539 21583
* 246 208
* 3785 6
= 21586 5190
refl 21585
law 21588
subst 21587 208 246 21520 21589
= 21366 21342
* 208 208
refl 21592
law 21593
subst 21591 208 246 21520 21594
subst 21367 21585 21535 21590 21595
subst 21367 21535 21370 21584 21596
subst 21367 21370 21372 21534 21597
subst 21364 208 5 21365 21598
subst 9067 369 21361 21599 4018
subst 21360 51 51 4065 21600
mp 21304 21351 21601
mp 21258 21294 21602
spec 20862 1 20863
imp 136 201
imp 2204 21605
spec 17349 5 17350
spec 21606 17 21607
subst 201 208 5 21365 17353
mp 409 21608 21609
= 25 183
imp 21611 89
all 21612
imp 21613 89
imp 6198 136
imp 9399 21615
= 143 17
imp 21617 89
all 21618
imp 21619 89
imp 123 665
imp 21620 21621
all 21622
spec 140 5 4018
spec 21623 6 21624
spec 21616 17 21625
spec 117 5 4018
mp 21614 21626 21627
spec 17309 17 17310
mp 17303 21629 17312
spec 17327 17 17328
mp 17317 21631 17330
mp 2238 21632 21238
mp 2204 21630 21633
mp 2204 21628 21634
mp 405 21610 21635
mp 453 21604 21636
spec 21243 1 21244
mp 1759 21638 4018
= 51 5
imp 752 4029
spec 204 51 4018
spec 21641 5 21642
mp 2233 4018 4018
intro 21644
intro 21645
mp 2240 4018 21646
intro 21647
dne 21648
mp 2233 21643 21649
subst 843 5 51 4018 5113
mp 21640 21650 21651
intro 21652
subst 7259 0 1 21200 4065
subst 1920 208 51 21654 4018
mp 2793 21653 21655
intro 21656
mp 207 21639 21657
mp 136 21637 21658
mp 195 19586 21659
intro 21660
mp 21253 21603 21661
mp 21207 21252 21662
mp 89 4018 21663
intro 21664
gen 21665
mp 211 21203 21666
intro 21667
dne 21668
intro 21669
intro 21670
intro 21671
gen 21672
gen 21673
mp 2691 21174 21674
intro 21675
+ 0 1581
= 1815 21677
imp 21678 89
all 21679
imp 21680 89
imp 21681 89
all 21682
imp 21683 89
+ 0 1784
= 1986 21685
imp 21686 89
all 21687
imp 21688 89
imp 21689 89
all 21690
imp 21691 89
imp 21692 4291
spec 1780 17 4018
spec 21693 5 21694
+ 0 17
+ 21696 1581
= 2671 21697
imp 21698 89
all 21699
imp 21700 89
imp 21701 89
all 21702
imp 21703 89
+ 21696 1784
= 2652 21705
imp 21706 89
all 21707
imp 21708 89
imp 21709 89
all 21710
imp 21711 89
= 1783 21685
imp 21713 89
all 21714
imp 21715 89
imp 21716 89
all 21717
imp 21718 89
imp 21712 21719
+ 394 17
+ 21721 2013
+ 2164 3173
= 21722 21723
imp 21724 89
all 21725
imp 21726 89
imp 21727 89
all 21728
imp 21729 89
+ 394 2013
= 21731 9068
imp 21732 89
all 21733
imp 21734 89
imp 21735 89
all 21736
imp 21737 89
imp 21730 21738
all 21739
+ 148 1010
+ 2164 1012
= 21741 21742
imp 21743 89
all 21744
imp 21745 89
imp 21746 89
all 21747
imp 21748 89
= 9730 9094
imp 21750 89
all 21751
imp 21752 89
imp 21753 89
all 21754
imp 21755 89
imp 21749 21756
all 21757
all 21758
spec 2664 17 4018
spec 21759 5 21760
spec 21740 0 21761
spec 21720 1 21762
+ 142 127
+ 21764 1782
= 21765 1794
imp 21766 89
all 21767
imp 21768 89
imp 21769 89
all 21770
imp 21771 89
+ 0 5
= 1 21773
spec 3 1 4018
refl 2
law 21776
subst 21774 2 1 21775 21777
refl 8
law 21779
subst 3749 8 8 21780 4018
subst 21772 1 2 21778 21781
mp 21704 21763 21782
mp 21684 21695 21783
intro 21784
mp 2679 4018 21785
+ 0 127
+ 21787 1784
= 1986 21788
imp 21789 89
all 21790
imp 21791 89
imp 21792 89
all 21793
imp 21794 89
imp 21719 21712
imp 21738 21730
all 21797
imp 21756 21749
all 21799
all 21800
spec 2669 17 4018
spec 21801 5 21802
spec 21798 0 21803
spec 21796 1 21804
imp 4291 21692
spec 1848 17 4018
spec 21806 5 21807
mp 272 21808 4018
mp 21684 21805 21809
subst 21795 8 8 21780 21810
subst 21772 2 1 21775 21811
intro 21812
mp 2680 21786 21813
intro 21814
gen 21815
gen 21816
gen 21817
mp 2686 21676 21818
intro 21819
+ 5003 2013
+ 21764 3173
= 21821 21822
imp 21823 89
all 21824
imp 21825 89
imp 21826 89
all 21827
imp 21828 89
+ 3936 1010
+ 394 142
+ 21831 1012
= 21830 21832
imp 21833 89
all 21834
imp 21835 89
imp 21836 89
all 21837
imp 21838 89
+ 5003 1327
= 21840 21822
imp 21841 89
all 21842
imp 21843 89
spec 21837 5 4018
spec 21842 1 4018
= 21840 1
+ 1783 17
+ 394 1327
+ 21849 127
= 21850 1
+ 1785 17
+ 7441 127
= 21853 1
+ 5148 2145
+ 21764 2013
= 1 21856
= 21856 1
+ 2145 5148
+ 127 142
+ 21860 15430
= 21861 1
+ 5148 127
+ 17 21863
+ 15430 1
+ 127 21865
+ 15430 128
= 21866 21867
spec 5210 5148 5211
spec 21868 127 21869
+ 127 5148
+ 17 21871
+ 142 15430
+ 127 21873
= 21874 128
spec 5042 5148 5043
refl 21872
law 21877
subst 21875 21871 21863 21876 21878
+ 21860 1
+ 127 143
= 21880 21881
spec 5229 127 5230
spec 21882 5148 21883
subst 21862 21872 21864 21879 21884
subst 21862 21864 21855 21870 21885
+ 21860 2013
= 21887 21880
spec 11277 1 11278
refl 2146
law 21890
subst 21888 1784 5148 21889 21891
+ 1 2013
= 21856 21893
spec 5042 17 5043
refl 2653
law 21896
subst 21894 2164 2145 21895 21897
subst 21858 2146 21859 21892 21898
subst 21858 21859 21855 21886 21899
subst 21857 2653 21855 21900 21897
+ 21863 17
+ 15430 142
+ 21903 127
= 21904 1
+ 5148 2164
+ 15430 21764
= 21907 21865
refl 21906
law 21909
subst 21908 2164 2145 21895 21910
+ 21903 1
+ 15430 143
= 21912 21913
+ 8510 5
+ 21915 1
+ 8510 8
= 21916 21917
all 21918
spec 23 5148 4018
spec 21919 127 21920
spec 21914 17 21921
subst 21905 21906 21855 21911 21922
= 21853 4139
= 7441 1
= 7441 143
refl 1785
law 21927
subst 21926 1784 5148 21889 21928
subst 21925 21871 21863 21876 21929
refl 21852
law 21931
subst 21924 1785 21863 21930 21932
subst 21854 21902 21855 21923 21933
subst 21854 21855 2653 21901 21934
= 21850 4139
refl 21848
law 21937
subst 21936 1783 1785 4018 21938
subst 21851 21852 2653 21935 21939
* 5 394
+ 21941 2143
= 1 21850
+ 21941 142
+ 21944 17
+ 8489 394
+ 21946 127
= 21947 1
+ 21941 148
+ 8489 5003
+ 8489 1
= 21950 21951
refl 21949
law 21953
subst 21952 148 2143 5252 21954
+ 21946 1
+ 8489 4392
= 21956 21957
+ 15573 5
+ 21959 1
+ 15573 8
= 21960 21961
all 21962
spec 23 21941 4018
spec 21963 142 21964
spec 21958 17 21965
subst 21948 21949 21942 21955 21966
= 21849 1
+ 142 21941
spec 5218 21941 5219
= 21849 4392
spec 11277 5 11278
refl 1783
law 21973
subst 21971 1782 21941 21972 21974
subst 21968 21969 21944 21970 21975
subst 21936 1783 21944 21976 21938
subst 21851 21945 21942 21967 21977
subst 21943 21848 21942 21978 21938
+ 2143 21941
+ 5127 8489
= 21981 1
+ 17 21944
+ 127 21951
+ 8489 128
= 21984 21985
spec 5210 21941 5211
spec 21986 142 21987
+ 17 21969
+ 394 8489
+ 127 21990
= 21991 128
refl 21989
law 21993
subst 21992 21969 21944 21970 21994
spec 5226 21941 5231
subst 21982 21989 21983 21995 21996
subst 21982 21983 21942 21988 21997
+ 5127 1327
= 21999 5224
refl 2144
law 22001
subst 22000 1782 21941 21972 22002
+ 1 1327
= 21840 22004
refl 2652
law 22006
subst 22005 148 2143 5252 22007
subst 21847 2144 21980 22003 22008
subst 21847 21980 21942 21998 22009
subst 21847 21942 21848 21979 22010
subst 21847 21848 2653 21940 22011
mp 2654 21846 22012
intro 22013
mp 21844 21845 22014
intro 22015
mp 21839 4018 22016
intro 22017
gen 22018
mp 1788 4018 22019
intro 22020
dne 22021
mp 21829 4018 22022
intro 22023
gen 22024
mp 1791 4018 22025
intro 22026
dne 22027
intro 22028
gen 22029
gen 22030
gen 22031
gen 22032
mp 2670 21820 22033
intro 22034
= 21731 9466
imp 22036 89
all 22037
imp 22038 89
imp 22039 89
all 22040
imp 22041 89
+ 542 1010
= 22043 9731
imp 22044 89
all 22045
imp 22046 89
imp 22047 89
all 22048
imp 22049 89
= 21849 9466
imp 22051 89
all 22052
imp 22053 89
spec 22048 5 4018
spec 22052 1 4018
+ 17 1783
+ 17 1785
= 22057 22058
+ 1 21849
+ 1 7441
= 22060 22061
= 21849 7441
imp 22062 22063
+ 542 1988
+ 1 22065
= 22066 13
= 22065 5
imp 22067 22068
all 22069
spec 46 1783 4018
spec 22070 1785 22071
spec 22064 17 22072
+ 127 21849
= 22074 1
+ 127 7441
= 1 22076
= 22076 1
= 22076 128
refl 22058
law 22080
subst 22079 1785 21863 21930 22081
subst 22078 21864 21855 21870 22082
subst 22077 22058 21855 22083 22081
subst 21858 21855 22058 22084 21900
subst 21847 2653 22058 22085 4018
= 1 21840
subst 22087 2652 21942 22010 22007
= 22074 128
refl 22057
law 22090
subst 22089 1783 21944 21976 22091
subst 22075 21983 21942 21988 22092
subst 22075 21942 2652 22088 22093
subst 22075 2652 22058 22086 22094
mp 22059 22073 22095
mp 1786 22056 22096
intro 22097
mp 22054 22055 22098
intro 22099
mp 22050 4018 22100
intro 22101
gen 22102
mp 2656 4018 22103
intro 22104
dne 22105
mp 22042 4018 22106
intro 22107
gen 22108
mp 2659 4018 22109
intro 22110
dne 22111
intro 22112
gen 22113
gen 22114
gen 22115
gen 22116
mp 2665 22035 22117
intro 22118
imp 276 1759
imp 1759 276
imp 22121 89
imp 22120 22122
imp 527 2131
all 22124
imp 398 753
imp 298 22126
all 22127
= 59 161
imp 22129 89
all 22130
imp 22131 89
imp 22132 298
imp 298 22132
imp 22134 89
imp 22133 22135
imp 22136 89
imp 22128 22137
all 22138
spec 2639 5 4018
spec 22139 1 22140
spec 2637 17 22141
mp 3152 4018 4018
intro 22143
intro 22144
mp 3154 4018 22145
intro 22146
dne 22147
spec 3151 1 22148
mp 527 22149 4018
mp 754 22150 4018
subst 527 1 127 22151 4018
mp 1840 4018 22152
intro 22153
dne 22154
intro 22155
intro 22156
gen 22157
mp 22125 22142 22158
mp 22120 4018 4018
intro 22160
intro 22161
mp 22123 22159 22162
intro 22163
dne 22164
mp 276 22165 4018
intro 22166
intro 22167
mp 2643 4018 22168
= 1 69
subst 22170 59 64 15562 20606
imp 4287 21267
all 5307
spec 279 17 4018
spec 22173 1 22174
spec 22172 5 22175
mp 2641 4018 4018
mp 1759 22176 22177
subst 4291 64 59 22171 22178
mp 276 4018 22179
intro 22180
= 1581 163
imp 22182 89
all 22183
imp 22184 89
imp 1840 22185
spec 22173 5 22174
spec 22186 1 22187
mp 272 22188 4018
mp 276 4018 22189
intro 22190
mp 2641 22181 22191
intro 22192
dne 22193
intro 22194
mp 2644 22169 22195
intro 22196
intro 22197
gen 22198
gen 22199
gen 22200
mp 2651 22119 22201
intro 22202
imp 2607 298
imp 298 2607
imp 22205 89
imp 22204 22206
= 59 15570
imp 22208 89
all 22209
imp 22210 89
imp 22211 446
imp 446 22211
imp 22213 89
imp 22212 22214
imp 22215 89
imp 22128 22216
imp 22132 527
imp 527 22132
imp 22219 89
imp 22218 22220
imp 22221 89
imp 2133 22222
all 22223
spec 2627 5 4018
spec 22224 17 22225
spec 22217 1 22226
mp 2631 22227 4018
mp 22204 4018 4018
intro 22229
intro 22230
mp 22207 22228 22231
intro 22232
dne 22233
subst 1638 69 15271 15301 4018
mp 2607 22234 22235
intro 22236
mp 2632 4018 22237
= 1 378
refl 69
law 22240
subst 22239 69 15271 15301 22241
= 70 163
imp 22243 89
all 22244
imp 22245 89
imp 1660 22246
spec 279 1 4018
spec 278 5 22248
spec 22247 17 22249
mp 298 22250 4018
subst 1638 15271 69 22242 22251
intro 22252
mp 2633 22238 22253
intro 22254
intro 22255
gen 22256
gen 22257
gen 22258
mp 2640 22203 22259
intro 22260
spec 53 17 4018
= 59 163
imp 22263 89
all 22264
imp 22265 89
imp 446 2118
imp 298 22267
all 22268
imp 22269 89
imp 2114 22270
imp 22271 89
imp 22272 89
imp 97 22273
imp 22274 89
= 55 127
imp 22276 89
all 22277
imp 22278 89
imp 527 2118
imp 446 22280
all 22281
imp 22282 89
imp 22279 22283
imp 22284 89
imp 22285 89
imp 2114 22286
imp 22287 89
= 59 1050
imp 22289 89
all 22290
imp 22291 89
= 59 9792
imp 22293 89
all 22294
imp 22295 89
imp 22292 22296
imp 22132 22297
imp 22288 22298
= 55 142
imp 22300 89
all 22301
imp 22302 89
imp 398 2118
imp 527 22304
all 22305
imp 22306 89
imp 22303 22307
imp 22308 89
imp 22309 89
imp 22279 22310
imp 22311 89
= 59 8491
imp 22313 89
all 22314
imp 22315 89
imp 2603 22316
imp 2607 22317
imp 22312 22318
all 22319
imp 2585 527
imp 398 22321
all 22322
imp 22323 89
imp 2577 22324
imp 22325 89
imp 22326 89
imp 2581 22327
imp 22328 89
imp 2599 2607
imp 2603 22330
imp 22329 22331
all 22332
all 22333
spec 2614 1 4018
spec 2613 5 22335
spec 22334 51 22336
spec 22320 17 22337
spec 22299 1 22338
spec 2129 1 4018
spec 2128 5 22340
mp 2133 22341 4018
mp 22275 22339 22342
= 5118 70
spec 22264 17 4018
= 1 163
refl 70
law 22347
subst 22346 70 5118 5160 22348
mp 22344 22345 22349
intro 22350
mp 22266 22343 22351
mp 2619 22352 4018
subst 1638 8491 17 22262 22353
intro 22354
mp 2620 4018 22355
= 70 1579
imp 22357 89
all 22358
imp 22359 89
imp 1656 22360
spec 278 17 22248
spec 22361 5 22362
mp 446 22363 4018
intro 22364
mp 2621 22356 22365
intro 22366
intro 22367
gen 22368
gen 22369
gen 22370
mp 2628 22261 22371
intro 22372
= 59 11262
imp 22374 89
all 22375
imp 22376 89
= 59 11243
imp 22378 89
all 22379
imp 22380 89
= 59 15587
imp 22382 89
all 22383
imp 22384 89
* 142 542
= 59 22386
imp 22387 89
all 22388
imp 22389 89
imp 22390 298
imp 22385 22391
all 22392
imp 22393 89
imp 22381 22394
imp 22395 89
imp 22396 89
imp 22377 22397
imp 22398 89
imp 22399 89
all 22400
* 394 720
= 59 22402
imp 22403 89
all 22404
imp 22405 89
imp 22406 1957
all 22407
imp 22408 89
imp 298 22409
imp 22410 89
imp 22411 89
imp 22385 22412
imp 22413 89
imp 22414 89
all 22415
imp 22416 89
spec 2552 15390 4018
spec 22417 5144 22418
= 70 15570
imp 22420 89
all 22421
imp 22422 89
= 268 11243
imp 22424 89
all 22425
imp 22426 89
= 268 11262
imp 22428 89
all 22429
imp 22430 89
mp 22396 4018 4018
intro 22432
intro 22433
mp 22398 4018 22434
intro 22435
dne 22436
mp 22393 4018 4018
intro 22438
intro 22439
mp 22395 22437 22440
intro 22441
dne 22442
spec 22392 17 22443
= 2595 2595
spec 22429 394 4018
refl 2595
law 22447
mp 22445 22446 22448
intro 22449
mp 22431 22444 22450
= 2054 2054
spec 22425 142 4018
refl 2054
law 22454
mp 22452 22453 22455
intro 22456
mp 22427 22451 22457
= 268 11236
imp 22459 89
all 22460
imp 22461 89
= 70 11236
imp 22463 89
all 22464
imp 22465 89
imp 1759 4291
imp 1840 22467
all 4297
spec 2557 17 4018
spec 22469 5 22470
spec 22468 15570 22471
= 268 22386
imp 22473 89
all 22474
imp 22475 89
= 268 15587
imp 22477 89
all 22478
imp 22479 89
* 394 549
= 59 22481
imp 22482 89
all 22483
imp 22484 89
imp 22485 446
imp 22406 22486
= 70 22386
imp 22488 89
all 22489
imp 22490 89
all 22487
imp 22492 89
imp 22491 22493
= 70 15587
imp 22495 89
all 22496
imp 22497 89
imp 22494 89
imp 22499 89
imp 22498 22500
mp 22499 4018 4018
intro 22502
intro 22503
mp 22501 4018 22504
intro 22505
dne 22506
mp 22492 4018 4018
intro 22508
intro 22509
mp 22494 22507 22510
intro 22511
dne 22512
spec 22487 17 22513
mp 22480 22514 4018
mp 22476 22515 4018
mp 272 22472 22516
* 394 542
= 59 22518
imp 22519 89
all 22520
imp 22521 89
= 9978 1782
imp 22523 89
all 22524
imp 22525 89
imp 1638 22526
= 14232 2013
imp 22528 89
all 22529
imp 22530 89
imp 1638 22531
all 22532
spec 2566 127 4018
spec 22533 1 22534
spec 22527 142 22535
imp 9208 2585
imp 9293 22537
= 1784 542
imp 22539 89
all 22540
imp 22541 89
all 22538
imp 22543 89
imp 22542 22544
= 1784 549
imp 22546 89
all 22547
imp 22548 89
imp 22545 89
imp 22550 89
imp 22549 22551
mp 22550 4018 4018
intro 22553
intro 22554
mp 22552 4018 22555
intro 22556
dne 22557
mp 22543 4018 4018
intro 22559
intro 22560
mp 22545 22558 22561
intro 22562
dne 22563
spec 22538 1 22564
= 9807 15587
imp 22566 89
all 22567
imp 22568 89
imp 22526 1638
imp 4114 22570
= 394 0
imp 22572 89
imp 22531 1638
imp 22573 22574
all 22575
spec 2572 127 4018
spec 22576 1 22577
spec 22571 542 22578
mp 4052 22579 4018
= 1 1579
subst 22581 268 5 4018 5746
mp 22498 4018 4018
intro 22583
intro 22584
mp 22501 4018 22585
intro 22586
dne 22587
subst 22406 5 268 22582 22588
mp 22569 22580 22589
mp 9208 22565 22590
= 9807 22386
imp 22592 89
all 22593
imp 22594 89
spec 22571 394 22578
mp 4052 22596 4018
mp 22491 4018 4018
intro 22598
intro 22599
mp 22494 22507 22600
intro 22601
dne 22602
subst 22485 5 268 22582 22603
mp 22595 22597 22604
mp 2585 22591 22605
mp 398 22536 22606
subst 22522 268 5 4018 22607
mp 22466 22517 22608
mp 22462 4018 22609
intro 22610
gen 22611
mp 1758 22458 22612
intro 22613
dne 22614
mp 22423 4018 22615
intro 22616
gen 22617
mp 22401 22419 22618
intro 22619
dne 22620
mp 2607 4018 22621
intro 22622
= 1 2056
= 5157 0
spec 49 17 4018
subst 22625 0 5 7260 22626
refl 15271
law 22628
subst 22624 15271 0 22627 22629
spec 102 1 4018
subst 1638 0 15271 22630 22631
mp 2607 4018 22632
intro 22633
mp 2137 22623 22634
intro 22635
dne 22636
intro 22637
intro 22638
intro 22639
gen 22640
gen 22641
gen 22642
gen 22643
gen 22644
mp 2615 22373 22645
intro 22646
spec 270 1 4018
= 142 208
imp 22649 89
all 22650
spec 213 127 4018
mp 4052 22652 4018
= 163 17
* 163 208
= 22655 235
* 161 208
* 127 208
= 22657 22658
= 161 127
imp 22659 22660
* 1990 208
= 22662 236
= 1990 5
imp 22663 22664
all 22665
spec 244 163 4018
spec 22666 17 22667
spec 22661 1 22668
= 15373 268
= 11238 1
* 1050 5
* 13118 17
= 22673 1
subst 22674 161 2054 11255 4018
* 5 15570
= 1 22673
* 15570 5
* 11236 17
= 22679 1
* 127 15390
= 11261 1
* 5144 142
spec 15359 142 15360
* 163 142
= 11238 5148
refl 22685
law 22687
subst 22686 163 5144 15368 22688
= 1 11238
spec 15375 142 15381
subst 22690 22685 22681 22691 22688
subst 22682 22685 22683 22689 22692
subst 22682 22683 22676 22684 22693
* 127 1579
= 9804 1581
spec 5149 5 5150
refl 22695
law 22698
subst 22696 1579 15390 22697 22699
* 11236 1
* 142 1784
= 22701 22702
spec 15379 142 15380
spec 22703 5 22704
subst 22680 22695 22681 22700 22705
subst 22680 22681 22676 22694 22706
= 22673 5118
spec 5149 127 5150
refl 22672
law 22710
subst 22708 1050 15570 22709 22711
subst 22674 22678 22676 22707 22712
subst 22677 22672 22676 22713 22711
subst 22671 22683 22676 22684 22689
subst 22671 22676 22672 22714 22715
subst 22671 22672 2054 22675 22716
subst 22670 142 208 4018 22717
mp 22656 22669 22718
mp 22654 4018 22719
intro 22720
gen 22721
mp 22651 22653 22722
intro 22723
dne 22724
mp 1635 22648 22725
intro 22726
mp 272 4018 22727
intro 22728
gen 22729
mp 2562 4018 22730
intro 22731
dne 22732
intro 22733
intro 22734
gen 22735
gen 22736
gen 22737
mp 2573 22647 22738
intro 22739
= 15762 161
imp 22741 89
all 22742
imp 22743 89
spec 22742 1 4018
= 22672 1
* 142 163
= 22747 1581
refl 15306
law 22749
subst 22748 70 5 4018 22750
* 1 2056
= 1 22747
= 22747 1
* 127 5118
* 142 5144
= 22756 1
* 1 378
* 5 1050
= 22759 59
refl 22758
law 22761
subst 22760 378 2056 15682 22762
* 5157 17
spec 15393 17 15394
* 268 17
* 1579 127
= 22767 5157
refl 22766
law 22769
subst 22768 268 5157 15400 22770
= 1 22767
spec 11248 17 15405
subst 22772 22766 22755 22773 22770
subst 22757 22766 22764 22771 22774
subst 22757 22764 22758 22765 22775
subst 22757 22758 22752 22763 22776
subst 22748 70 5118 5160 22750
subst 22754 22755 22752 22777 22778
subst 22753 15306 22752 22779 22750
= 22678 1
* 17 5157
= 22681 1
* 5118 127
spec 15319 127 15321
* 70 127
= 22685 5119
refl 22786
law 22788
subst 22787 70 5118 5160 22789
= 1 22685
spec 15292 127 15331
subst 22791 22786 22782 22792 22789
subst 22783 22786 22784 22790 22793
subst 22783 22784 22752 22785 22794
= 22695 268
refl 15289
law 22797
subst 22796 268 5157 15400 22798
spec 15752 1 15753
subst 22781 15289 22782 22799 22800
subst 22781 22782 22752 22795 22801
= 22672 64
refl 2559
law 22804
subst 22803 378 2056 15682 22805
subst 22746 15288 22752 22802 22806
subst 22746 22752 15306 22780 22807
subst 22746 15306 163 22751 22808
mp 2560 22745 22809
intro 22810
mp 22744 4018 22811
intro 22812
gen 22813
mp 1637 4018 22814
intro 22815
dne 22816
intro 22817
gen 22818
gen 22819
gen 22820
mp 2567 22740 22821
intro 22822
= 1784 127
imp 22824 89
all 22825
imp 22826 89
= 11247 17
spec 22825 59 4018
* 394 69
= 22830 1
* 807 5
= 22832 1
= 22832 64
refl 9807
law 22835
subst 22834 1579 127 4018 22836
subst 22833 268 17 4018 22837
= 1 22832
* 394 70
= 9978 22840
spec 11269 5 11270
spec 22841 1 22842
subst 22839 9807 11247 22843 22836
subst 22831 9807 17 22838 22844
mp 22828 22829 22845
intro 22846
mp 22827 4018 22847
intro 22848
gen 22849
mp 271 4018 22850
intro 22851
dne 22852
mp 4287 4018 22853
intro 22854
gen 22855
mp 271 4018 22856
intro 22857
dne 22858
intro 22859
intro 22860
gen 22861
gen 22862
gen 22863
mp 2558 22823 22864
intro 22865
= 25 17
imp 22867 89
all 22868
imp 22869 89
= 128 127
imp 22871 89
all 22872
imp 22873 89
imp 398 1957
all 22875
imp 22876 89
imp 298 22877
imp 22878 89
imp 22879 89
imp 527 22880
imp 22881 89
imp 22882 89
all 22883
imp 22884 89
imp 22874 22885
imp 17016 2547
all 22887
spec 2550 5 4018
spec 22888 5 22889
spec 22886 1 22890
spec 107 5 4018
mp 22870 22891 22892
gen 22893
gen 22894
mp 2553 22866 22895
intro 22896
= 25 313
imp 22898 89
all 22899
imp 22900 89
imp 22901 2547
all 22902
all 22903
imp 2550 22904
all 22905
= 25 0
imp 22907 89
all 22908
imp 22909 89
imp 22910 2547
all 22911
all 22912
ind 2550
imp 446 1690
all 22915
imp 22916 89
imp 92 22917
imp 22918 89
imp 22919 89
imp 298 22920
imp 22921 89
spec 2545 1 4018
= 70 17
imp 22924 89
all 22925
imp 22926 89
imp 446 446
imp 298 22928
all 22929
imp 22930 89
imp 22927 22931
imp 22932 89
imp 22933 89
imp 1638 22934
imp 22935 89
spec 1688 5 4018
mp 22910 22937 4018
subst 843 5 0 22938 5113
spec 1698 1 4018
subst 22936 0 5 22939 22940
mp 22922 22923 22941
intro 22942
intro 22943
gen 22944
gen 22945
mp 22913 22914 22946
imp 1714 755
= 1716 17
imp 22949 89
all 22950
imp 22951 89
imp 22952 89
imp 453 22953
imp 22954 89
imp 523 22955
imp 22956 89
imp 22948 22957
imp 22958 89
imp 22959 89
all 22960
spec 1750 1 4018
spec 1749 5 22962
imp 1678 89
all 22964
imp 22965 89
imp 1866 89
all 22967
= 25 394
imp 22969 89
all 22970
imp 22971 89
imp 22972 2547
= 25 542
imp 22974 89
all 22975
imp 22976 89
imp 22977 2547
all 22978
spec 22979 1 4018
spec 22973 17 22980
= 128 591
imp 22982 89
all 22983
imp 22984 89
spec 20862 313 20863
mp 22956 4018 4018
intro 22987
intro 22988
mp 22958 4018 22989
intro 22990
dne 22991
mp 1714 4018 4059
intro 22993
mp 4035 4047 22994
mp 523 22992 22995
mp 22954 22996 16740
intro 22997
dne 22998
mp 453 22986 22999
mp 22985 23000 4018
mp 3195 17023 23001
mp 393 22981 23002
imp 2585 1850
all 23004
imp 23005 89
imp 527 23006
imp 23007 89
imp 23008 89
imp 398 23009
imp 23010 89
imp 23011 89
all 23012
imp 23013 89
spec 23012 1 4018
imp 4113 2953
+ 1784 127
= 23017 142
imp 23018 89
all 23019
imp 23020 89
imp 23021 89
imp 1908 23022
imp 23023 89
imp 4315 23024
imp 23025 89
imp 23016 23026
imp 23027 89
imp 2585 298
imp 527 23029
all 23030
imp 23031 89
imp 398 23032
imp 23033 89
imp 23034 89
imp 446 23035
imp 23036 89
imp 23037 23011
imp 23028 23038
imp 22572 17651
= 246 542
imp 23041 89
all 23042
imp 23043 89
+ 3173 17
= 23045 394
imp 23046 89
all 23047
imp 23048 89
imp 23049 89
imp 713 23050
imp 23051 89
imp 23044 23052
imp 23053 89
imp 23040 23054
imp 23055 89
imp 9208 298
imp 446 23057
all 23058
imp 23059 89
imp 2585 23060
imp 23061 89
imp 23062 89
imp 298 23063
imp 23064 89
imp 9208 23029
all 23066
imp 23067 89
imp 398 23068
imp 23069 89
imp 23070 89
imp 2585 23071
imp 23072 89
imp 23065 23073
imp 23056 23074
all 23075
= 542 0
imp 23077 2525
= 246 549
imp 23079 89
all 23080
imp 23081 89
+ 1012 17
= 23083 127
imp 23084 89
all 23085
imp 23086 89
imp 23087 89
imp 1426 23088
imp 23089 89
imp 23082 23090
imp 23091 89
imp 23078 23092
imp 23093 89
imp 9293 298
imp 446 23095
all 23096
imp 23097 89
imp 9208 23098
imp 23099 89
imp 23100 89
imp 298 23101
imp 23102 89
imp 9293 1670
all 23104
imp 23105 89
imp 446 23106
imp 23107 89
imp 23108 89
imp 9208 23109
imp 23110 89
imp 23103 23111
imp 23094 23112
all 23113
all 23114
spec 2543 127 4018
spec 23115 17 23116
spec 23076 5 23117
spec 23039 1 23118
mp 2538 23119 4018
mp 1866 23120 4018
mp 1678 23015 23121
intro 23122
mp 23014 4018 23123
intro 23124
gen 23125
mp 22968 23003 23126
intro 23127
dne 23128
mp 22966 4018 23129
intro 23130
gen 23131
mp 22961 22963 23132
intro 23133
dne 23134
mp 2547 4018 23135
intro 23136
subst 22936 0 5 7260 22940
mp 22922 22923 23138
intro 23139
mp 2547 4018 23140
intro 23141
mp 2137 23137 23142
intro 23143
dne 23144
intro 23145
gen 23146
gen 23147
intro 23148
gen 23149
mp 22906 22947 23150
mp 2551 22897 23151
intro 23152
imp 398 23029
all 23154
imp 23155 89
imp 398 23156
imp 23157 89
imp 23158 89
imp 527 23159
imp 23160 89
imp 23161 23011
imp 2585 1957
all 23163
imp 23164 89
imp 298 23165
imp 23166 89
imp 23167 89
imp 398 23168
imp 23169 89
imp 446 23029
all 23171
imp 23172 89
imp 398 23173
imp 23174 89
imp 23175 89
imp 298 23176
imp 23177 89
imp 23170 23178
all 23179
spec 1976 17 4018
spec 23180 127 23181
spec 23162 1 23182
imp 23037 23161
imp 7449 23184
imp 398 23057
all 23186
imp 23187 89
imp 2585 23188
imp 23189 89
imp 23190 89
imp 527 23191
imp 23192 89
imp 23193 23065
imp 9101 23194
all 23195
imp 527 23095
all 23197
imp 23198 89
imp 9208 23199
imp 23200 89
imp 23201 89
imp 446 23202
imp 23203 89
imp 23204 23103
imp 9129 23205
all 23206
all 23207
spec 1871 127 4018
spec 23208 5 23209
spec 23196 17 23210
spec 23185 1 23211
imp 4113 1359
+ 1784 5
= 23214 142
imp 23215 89
all 23216
imp 23217 89
imp 23218 89
imp 1034 23219
imp 23220 89
imp 4315 23221
imp 23222 89
imp 23213 23223
imp 23224 89
= 9193 7442
imp 23226 89
all 23227
imp 23228 89
imp 23229 89
all 23230
imp 23231 89
imp 23225 23232
imp 1733 3102
= 1735 394
imp 23235 89
all 23236
imp 23237 89
imp 23238 89
imp 409 23239
imp 23240 89
imp 255 23241
imp 23242 89
imp 23234 23243
imp 23244 89
+ 542 268
= 1770 23246
imp 23247 89
all 23248
imp 23249 89
imp 23250 89
all 23251
imp 23252 89
imp 23245 23253
all 23254
spec 1955 17 4018
spec 23255 127 23256
spec 23233 5 23257
mp 2538 23258 4018
mp 7277 23212 23259
mp 1866 23260 4018
mp 1858 23183 23261
intro 23262
intro 23263
gen 23264
gen 23265
gen 23266
gen 23267
mp 2544 23153 23268
intro 23269
= 16785 1794
imp 23271 89
all 23272
imp 23273 89
imp 23274 89
all 23275
imp 23276 89
subst 9067 59 64 15562 4018
subst 23277 51 51 4065 23278
mp 2513 21158 23279
intro 23280
mp 2516 21142 23281
intro 23282
intro 23283
mp 2224 23284 21139
intro 23285
mp 1577 23286 21147
intro 23287
mp 2317 23288 21155
intro 23289
mp 2241 23290 21163
intro 23291
mp 2320 23292 4018
intro 23293
gen 23294
gen 23295
gen 23296
mp 2523 23270 23297
intro 23298
* 17 0
+ 5 23300
+ 5 70
= 23301 23302
imp 23303 89
all 23304
imp 23305 89
spec 2501 0 4018
* 5 0
+ 1 23308
= 23309 23309
spec 23304 0 4018
refl 23309
law 23312
mp 23310 23311 23313
intro 23314
mp 23306 23307 23315
intro 23316
gen 23317
gen 23318
mp 2505 23299 23319
intro 23320
imp 1198 2477
all 23322
imp 23323 89
imp 1194 23324
imp 23325 89
imp 23326 89
imp 780 23327
imp 23328 89
imp 23329 89
all 23330
imp 23331 89
imp 23332 89
all 23333
imp 23334 89
imp 23335 753
all 23336
imp 2493 23337
all 23338
imp 784 8883
all 23340
imp 23341 89
imp 1476 23342
imp 23343 89
imp 23344 89
imp 780 23345
imp 23346 89
imp 23347 89
all 23348
imp 23349 89
imp 23350 89
all 23351
imp 23352 89
imp 23353 753
all 23354
ind 2493
imp 784 2477
all 23357
imp 23358 89
imp 1476 23359
imp 23360 89
imp 23361 89
imp 780 23362
imp 23363 89
imp 23364 89
all 23365
imp 23366 89
imp 23367 89
all 23368
imp 23369 89
imp 23370 753
imp 1125 1519
imp 23372 89
imp 23373 89
all 23374
imp 23375 89
imp 23376 843
imp 23376 89
imp 23378 753
imp 23379 89
imp 23377 23380
imp 23381 89
imp 23382 867
imp 23383 89
imp 23384 89
imp 499 23385
imp 23386 89
imp 23387 89
all 23388
imp 23389 89
imp 23390 89
all 23391
imp 23392 89
imp 784 23393
all 23394
imp 23395 89
imp 1476 23396
imp 23397 89
imp 23398 89
imp 780 23399
imp 23400 89
imp 23401 89
all 23402
imp 23403 89
imp 23404 89
all 23405
imp 23406 89
imp 23407 753
all 23408
spec 1558 5 4018
spec 23409 0 23410
spec 23371 1 23411
mp 23353 23412 4018
intro 23413
gen 23414
mp 23355 23356 23415
imp 946 2455
imp 23417 89
imp 23418 89
all 23419
imp 23420 89
imp 23421 843
imp 23421 89
imp 23423 753
imp 23424 89
imp 23422 23425
imp 23426 89
imp 23427 867
imp 23428 89
imp 23429 89
imp 499 23430
imp 23431 89
imp 23432 89
all 23433
imp 23434 89
imp 23435 89
all 23436
imp 23437 89
imp 833 23438
all 23439
imp 23440 89
imp 1227 23441
imp 23442 89
imp 23443 89
imp 780 23444
imp 23445 89
imp 23446 89
all 23447
imp 23448 89
imp 23449 89
all 23450
imp 23451 89
= 1345 0
imp 23453 89
all 23454
imp 23455 89
imp 23456 2437
imp 23457 89
imp 23458 89
imp 2785 23459
imp 23460 89
imp 23461 89
all 23462
imp 23463 89
imp 23464 1359
imp 23464 89
imp 23466 753
imp 23467 89
imp 23465 23468
imp 23469 89
imp 23470 1367
imp 23471 89
imp 23472 89
imp 23452 23473
imp 23474 89
imp 23475 89
all 23476
imp 23477 89
imp 23478 89
all 23479
imp 1073 8945
all 23481
imp 23482 89
imp 5387 23483
imp 23484 89
imp 23485 89
imp 780 23486
imp 23487 89
imp 23488 89
all 23489
imp 23490 89
imp 23491 89
all 23492
imp 23493 89
imp 1259 2455
imp 23495 89
imp 23496 89
all 23497
imp 23498 89
imp 23499 843
imp 23499 89
imp 23501 753
imp 23502 89
imp 23500 23503
imp 23504 89
imp 23505 867
imp 23506 89
imp 23507 89
imp 499 23508
imp 23509 89
imp 23510 89
all 23511
imp 23512 89
imp 23513 89
all 23514
imp 23515 89
imp 1515 23516
all 23517
imp 23518 89
imp 3574 23519
imp 23520 89
imp 23521 89
imp 780 23522
imp 23523 89
imp 23524 89
all 23525
imp 23526 89
imp 23527 89
all 23528
imp 23529 89
= 3302 0
imp 23531 89
all 23532
imp 23533 89
imp 23534 2437
imp 23535 89
imp 23536 89
imp 17106 23537
imp 23538 89
imp 23539 89
all 23540
imp 23541 89
imp 23542 3102
imp 23542 89
imp 23544 753
imp 23545 89
imp 23543 23546
imp 23547 89
imp 23548 1367
imp 23549 89
imp 23550 89
imp 23530 23551
imp 23552 89
imp 23553 89
all 23554
imp 23555 89
imp 23556 89
all 23557
imp 23558 89
imp 23494 23559
imp 1198 23438
all 23561
imp 23562 89
imp 1194 23563
imp 23564 89
imp 23565 89
imp 780 23566
imp 23567 89
imp 23568 89
all 23569
imp 23570 89
imp 23571 89
all 23572
imp 23573 89
imp 7397 2455
imp 23575 89
imp 23576 89
all 23577
imp 23578 89
imp 23579 843
imp 23579 89
imp 23581 753
imp 23582 89
imp 23580 23583
imp 23584 89
imp 23585 867
imp 23586 89
imp 23587 89
imp 499 23588
imp 23589 89
imp 23590 89
all 23591
imp 23592 89
imp 23593 89
all 23594
imp 23595 89
imp 833 23596
all 23597
imp 23598 89
imp 1227 23599
imp 23600 89
imp 23601 89
imp 780 23602
imp 23603 89
imp 23604 89
all 23605
imp 23606 89
imp 23607 89
all 23608
imp 23609 89
imp 8229 89
imp 1311 23611
imp 23612 89
+ 1327 809
= 23614 812
imp 23615 89
all 23616
imp 23617 89
imp 23618 89
all 23619
imp 23620 89
imp 23621 89
imp 806 23622
imp 23623 89
imp 23624 89
imp 23613 23625
imp 23626 89
imp 23627 23459
imp 23628 89
imp 23629 89
all 23630
imp 23631 89
imp 23632 1359
imp 23632 89
imp 23634 753
imp 23635 89
imp 23633 23636
imp 23637 89
imp 23638 1367
imp 23639 89
imp 23640 89
imp 23610 23641
imp 23642 89
imp 23643 89
all 23644
imp 23645 89
imp 23646 89
all 23647
imp 23648 89
imp 23574 23649
all 23650
imp 1198 9032
all 23652
imp 23653 89
imp 1194 23654
imp 23655 89
imp 23656 89
imp 780 23657
imp 23658 89
imp 23659 89
all 23660
imp 23661 89
imp 23662 89
all 23663
imp 23664 89
imp 3453 1271
imp 23666 89
imp 23667 89
all 23668
imp 23669 89
imp 23670 843
imp 23670 89
imp 23672 753
imp 23673 89
imp 23671 23674
imp 23675 89
imp 23676 867
imp 23677 89
imp 23678 89
imp 499 23679
imp 23680 89
imp 23681 89
all 23682
imp 23683 89
imp 23684 89
all 23685
imp 23686 89
imp 833 23687
all 23688
imp 23689 89
imp 1227 23690
imp 23691 89
imp 23692 89
imp 780 23693
imp 23694 89
imp 23695 89
all 23696
imp 23697 89
imp 23698 89
all 23699
imp 23700 89
= 1312 808
imp 23702 89
all 23703
imp 23704 89
imp 23705 89
imp 1311 23706
imp 23707 89
+ 1327 1491
= 23709 1494
imp 23710 89
all 23711
imp 23712 89
imp 23713 89
all 23714
imp 23715 89
imp 23716 89
imp 1490 23717
imp 23718 89
imp 23719 89
imp 23708 23720
imp 23721 89
imp 23722 1353
imp 23723 89
imp 23724 89
all 23725
imp 23726 89
imp 23727 1359
imp 23727 89
imp 23729 753
imp 23730 89
imp 23728 23731
imp 23732 89
imp 23733 1367
imp 23734 89
imp 23735 89
imp 23701 23736
imp 23737 89
imp 23738 89
all 23739
imp 23740 89
imp 23741 89
all 23742
imp 23743 89
imp 23665 23744
all 23745
all 23746
spec 1382 17 4018
spec 23747 0 23748
spec 23651 5 23749
spec 23560 1 23750
mp 23335 23751 4018
imp 3619 23519
imp 23753 89
imp 23754 89
imp 780 23755
imp 23756 89
imp 23757 89
all 23758
imp 23759 89
imp 23760 89
all 23761
imp 23762 89
imp 23763 753
spec 23764 5 4018
mp 23452 23765 4018
subst 843 5 51 23766 5113
mp 23467 4018 4018
intro 23768
intro 23769
mp 23469 4018 23770
intro 23771
dne 23772
imp 17188 2440
imp 23774 89
imp 23775 89
all 23776
imp 23777 89
imp 23778 89
spec 2447 142 4018
spec 23779 127 23780
mp 23466 23773 23781
subst 755 1 51 23782 5438
subst 17688 51 1 23783 17698
subst 17650 51 5 23767 23784
subst 17649 7048 51 7128 23785
subst 7258 59 51 23786 4018
intro 23787
mp 23471 4018 8718
intro 23789
dne 23790
mp 1366 23788 23791
intro 23792
mp 23470 4018 4018
intro 23794
intro 23795
mp 23471 4018 23796
intro 23797
dne 23798
mp 23470 23793 23799
intro 23800
mp 23472 4018 4018
intro 23802
intro 23803
mp 23474 4018 23804
intro 23805
dne 23806
mp 23472 23801 23807
intro 23808
mp 23452 4018 4018
intro 23810
intro 23811
mp 23474 4018 23812
intro 23813
dne 23814
mp 23452 23809 23815
intro 23816
mp 23475 23817 4018
mp 3369 4018 23818
intro 23819
gen 23820
mp 23477 4018 23821
intro 23822
dne 23823
mp 2793 4018 23824
intro 23825
gen 23826
mp 23480 23752 23827
intro 23828
dne 23829
intro 23830
gen 23831
intro 23832
gen 23833
mp 23339 23416 23834
gen 23835
mp 2495 23321 23836
intro 23837
mp 784 4018 4018
intro 23839
intro 23840
mp 2438 4018 23841
intro 23842
dne 23843
mp 784 7208 23844
intro 23845
mp 1617 4018 4018
intro 23847
intro 23848
mp 2438 4018 23849
intro 23850
dne 23851
mp 1617 23846 23852
intro 23853
mp 2439 4018 4018
intro 23855
intro 23856
mp 2441 4018 23857
intro 23858
dne 23859
mp 2439 23854 23860
intro 23861
mp 2320 4018 4018
intro 23863
intro 23864
mp 2441 4018 23865
intro 23866
dne 23867
mp 2320 23862 23868
intro 23869
mp 2442 23870 4018
mp 89 4018 23871
intro 23872
gen 23873
mp 2444 4018 23874
intro 23875
dne 23876
intro 23877
gen 23878
gen 23879
mp 2448 23838 23880
intro 23881
mp 2364 4018 4018
intro 23883
intro 23884
mp 2366 4018 23885
intro 23886
dne 23887
= 183 127
imp 4138 89
imp 21226 23890
spec 204 183 4018
spec 23891 127 23892
mp 2332 4018 4018
intro 23894
intro 23895
mp 2334 4018 23896
intro 23897
dne 23898
mp 2332 23893 23899
mp 23889 23900 4018
intro 23901
mp 2263 23902 17385
intro 23903
mp 2342 23904 17393
intro 23905
mp 2345 23906 17401
intro 23907
mp 2335 23908 17409
intro 23909
mp 2348 23910 4018
intro 23911
mp 2354 4018 11404
intro 23913
dne 23914
mp 1877 23912 23915
intro 23916
mp 2352 4018 4018
intro 23918
intro 23919
mp 2354 4018 23920
intro 23921
dne 23922
mp 2352 23917 23923
intro 23924
mp 2355 4018 4018
intro 23926
intro 23927
mp 2357 4018 23928
intro 23929
dne 23930
mp 2355 23925 23931
intro 23932
mp 2357 4018 16764
intro 23934
dne 23935
mp 2348 23933 23936
intro 23937
mp 2358 23938 4018
mp 89 4018 23939
intro 23940
gen 23941
mp 2360 4018 23942
intro 23943
dne 23944
intro 23945
mp 2363 23888 23946
intro 23947
intro 23948
gen 23949
gen 23950
gen 23951
mp 2436 23882 23952
intro 23953
s 798
+ 23955 1
= 23956 17
imp 23957 89
all 23958
imp 23959 89
s 1053
* 23961 5
s 23962
= 592 23963
imp 23964 89
all 23965
imp 23966 89
* 1 23963
+ 23968 142
= 17 23969
imp 23970 89
all 23971
imp 23972 89
imp 23973 89
imp 23967 23974
imp 23975 89
= 7 3278
imp 23977 89
all 23978
imp 23979 89
imp 23980 2408
all 23981
imp 23982 89
imp 23976 23983
imp 23984 89
imp 23985 89
imp 780 23986
imp 23987 89
imp 23988 89
all 23989
imp 23990 89
imp 23991 89
all 23992
imp 23993 89
imp 23994 5400
all 23995
all 23996
imp 23960 23997
imp 2427 23998
all 23999
* 747 5
s 24001
= 592 24002
imp 24003 89
all 24004
imp 24005 89
* 1 24002
+ 24007 142
= 17 24008
imp 24009 89
all 24010
imp 24011 89
imp 24012 89
imp 24006 24013
imp 24014 89
= 7 51
imp 24016 89
all 24017
imp 24018 89
imp 1507 1137
imp 24020 89
imp 24021 89
all 24022
imp 24023 89
imp 24024 843
imp 24024 89
imp 24026 753
imp 24027 89
imp 24025 24028
imp 24029 89
imp 24030 867
imp 24031 89
imp 24032 89
imp 499 24033
imp 24034 89
imp 24035 89
all 24036
imp 24037 89
imp 24038 89
all 24039
imp 24040 89
imp 24019 24041
all 24042
imp 24043 89
imp 24015 24044
imp 24045 89
imp 24046 89
imp 780 24047
imp 24048 89
imp 24049 89
all 24050
imp 24051 89
imp 24052 89
all 24053
imp 24054 89
imp 24055 5430
all 24056
all 24057
imp 752 24058
ind 2427
imp 784 7299
all 24061
imp 24062 89
imp 5417 24063
imp 24064 89
imp 24065 89
imp 780 24066
imp 24067 89
imp 24068 89
all 24069
imp 24070 89
imp 24071 89
all 24072
imp 24073 89
imp 3277 89
imp 1563 24075
imp 24076 89
+ 1578 1010
= 24078 1013
imp 24079 89
all 24080
imp 24081 89
imp 24082 89
all 24083
imp 24084 89
imp 24085 89
imp 1009 24086
imp 24087 89
imp 24088 89
imp 24077 24089
imp 24090 89
imp 23044 1350
imp 24092 89
imp 24093 89
imp 24091 24094
imp 24095 89
imp 24096 89
all 24097
imp 24098 89
imp 24099 206
imp 24099 89
imp 24101 753
imp 24102 89
imp 24100 24103
imp 24104 89
imp 24105 17847
imp 24106 89
imp 24107 89
imp 24074 24108
imp 24109 89
imp 24110 89
all 24111
imp 24112 89
imp 24113 89
all 24114
= 695 24002
imp 24116 89
all 24117
imp 24118 89
+ 24007 127
= 17 24120
imp 24121 89
all 24122
imp 24123 89
imp 24124 89
imp 24119 24125
imp 24126 89
imp 24019 2408
all 24128
imp 24129 89
imp 24127 24130
imp 24131 89
imp 24132 89
imp 780 24133
imp 24134 89
imp 24135 89
all 24136
imp 24137 89
imp 24138 89
all 24139
imp 24140 89
imp 784 7349
all 24142
imp 24143 89
imp 5417 24144
imp 24145 89
imp 24146 89
imp 780 24147
imp 24148 89
imp 24149 89
all 24150
imp 24151 89
imp 24152 89
all 24153
imp 24154 89
imp 3263 89
imp 1563 24156
imp 24157 89
+ 1578 1328
= 24159 1331
imp 24160 89
all 24161
imp 24162 89
imp 24163 89
all 24164
imp 24165 89
imp 24166 89
imp 1326 24167
imp 24168 89
imp 24169 89
imp 24158 24170
imp 24171 89
imp 23082 834
imp 24173 89
imp 24174 89
imp 24172 24175
imp 24176 89
imp 24177 89
all 24178
imp 24179 89
imp 24180 206
imp 24180 89
imp 24182 753
imp 24183 89
imp 24181 24184
imp 24185 89
imp 24186 1367
imp 24187 89
imp 24188 89
imp 24155 24189
imp 24190 89
imp 24191 89
all 24192
imp 24193 89
imp 24194 89
all 24195
imp 24196 89
imp 24141 24197
imp 1198 7299
all 24199
imp 24200 89
imp 1194 24201
imp 24202 89
imp 24203 89
imp 780 24204
imp 24205 89
imp 24206 89
all 24207
imp 24208 89
imp 24209 89
all 24210
imp 24211 89
imp 833 7471
all 24213
imp 24214 89
imp 1227 24215
imp 24216 89
imp 24217 89
imp 780 24218
imp 24219 89
imp 24220 89
all 24221
imp 24222 89
imp 24223 89
all 24224
imp 24225 89
= 1345 720
imp 24227 89
all 24228
imp 24229 89
imp 24230 1516
imp 24231 89
imp 24232 89
imp 23627 24233
imp 24234 89
imp 24235 89
all 24236
imp 24237 89
imp 24238 1359
imp 24238 89
imp 24240 753
imp 24241 89
imp 24239 24242
imp 24243 89
imp 24244 1367
imp 24245 89
imp 24246 89
imp 24226 24247
imp 24248 89
imp 24249 89
all 24250
imp 24251 89
imp 24252 89
all 24253
imp 24254 89
imp 24212 24255
all 24256
spec 23747 17 23748
spec 24257 0 24258
spec 24198 5 24259
mp 24055 24260 4018
= 7048 1
imp 11567 89
imp 1620 24263
imp 24264 89
imp 24265 89
imp 780 24266
imp 24267 89
imp 24268 89
all 24269
imp 24270 89
imp 24271 89
all 24272
imp 24273 89
spec 1633 17 4018
mp 24274 24275 4018
subst 1359 17 51 24276 5585
subst 24262 51 17 24277 7128
imp 1476 24144
imp 24279 89
imp 24280 89
imp 780 24281
imp 24282 89
imp 24283 89
all 24284
imp 24285 89
imp 24286 89
all 24287
imp 24288 89
imp 24289 753
imp 7397 1519
imp 24291 89
imp 24292 89
all 24293
imp 24294 89
imp 24295 843
imp 24295 89
imp 24297 753
imp 24298 89
imp 24296 24299
imp 24300 89
imp 24301 867
imp 24302 89
imp 24303 89
imp 499 24304
imp 24305 89
imp 24306 89
all 24307
imp 24308 89
imp 24309 89
all 24310
imp 24311 89
imp 784 24312
all 24313
imp 24314 89
imp 1476 24315
imp 24316 89
imp 24317 89
imp 780 24318
imp 24319 89
imp 24320 89
all 24321
imp 24322 89
imp 24323 89
all 24324
imp 24325 89
imp 24326 753
all 24327
spec 1558 142 4018
spec 24328 142 24329
spec 24290 5 24330
mp 24074 24331 4018
subst 843 5 51 24332 5113
imp 24186 753
spec 1612 142 4018
spec 24334 1 24335
mp 24105 24336 4018
subst 755 1 51 24337 5438
subst 17688 51 1 24338 17698
subst 17650 51 5 24333 24339
subst 17649 7048 17 24278 24340
subst 4135 59 17 24341 4018
intro 24342
mp 24106 4018 20660
intro 24344
dne 24345
mp 17846 24343 24346
intro 24347
mp 24105 4018 4018
intro 24349
intro 24350
mp 24106 4018 24351
intro 24352
dne 24353
mp 24105 24348 24354
intro 24355
mp 24107 4018 4018
intro 24357
intro 24358
mp 24109 4018 24359
intro 24360
dne 24361
mp 24107 24356 24362
intro 24363
mp 24074 4018 4018
intro 24365
intro 24366
mp 24109 4018 24367
intro 24368
dne 24369
mp 24074 24364 24370
intro 24371
mp 24110 24372 4018
mp 5575 4018 24373
intro 24374
gen 24375
mp 24112 4018 24376
intro 24377
dne 24378
mp 37 4018 24379
intro 24380
gen 24381
mp 24115 24261 24382
intro 24383
dne 24384
intro 24385
intro 24386
gen 24387
gen 24388
intro 24389
mp 24059 24060 24390
imp 11491 7548
imp 24392 89
imp 24393 89
imp 780 24394
imp 24395 89
imp 24396 89
all 24397
imp 24398 89
imp 24399 89
all 24400
imp 24401 89
= 748 1069
imp 24403 89
all 24404
imp 24405 89
s 3278
+ 24407 1
= 24408 549
imp 24409 89
all 24410
imp 24411 89
imp 24412 89
imp 24406 24413
imp 24414 89
* 3264 17
+ 24416 1328
= 24417 1331
imp 24418 89
all 24419
imp 24420 89
imp 24421 89
all 24422
imp 24423 89
imp 24424 89
imp 1326 24425
imp 24426 89
imp 24427 89
imp 24415 24428
imp 24429 89
imp 10705 834
imp 24431 89
imp 24432 89
imp 24430 24433
imp 24434 89
imp 24435 89
all 24436
imp 24437 89
imp 24438 7975
imp 24438 89
imp 24440 753
imp 24441 89
imp 24439 24442
imp 24443 89
imp 24444 17847
imp 24445 89
imp 24446 89
imp 24402 24447
imp 24448 89
imp 24449 89
all 24450
imp 24451 89
imp 24452 89
all 24453
* 24407 5
s 24455
= 695 24456
imp 24457 89
all 24458
imp 24459 89
* 1 24456
+ 24461 127
= 17 24462
imp 24463 89
all 24464
imp 24465 89
imp 24466 89
imp 24460 24467
imp 24468 89
= 7 3265
imp 24470 89
all 24471
imp 24472 89
imp 24473 7299
all 24474
imp 24475 89
imp 24469 24476
imp 24477 89
imp 24478 89
imp 780 24479
imp 24480 89
imp 24481 89
all 24482
imp 24483 89
imp 24484 89
all 24485
imp 24486 89
= 592 6006
imp 24488 89
all 24489
imp 24490 89
+ 6011 142
= 17 24492
imp 24493 89
all 24494
imp 24495 89
imp 24496 89
imp 24491 24497
imp 24498 89
imp 3702 7471
all 24500
imp 24501 89
imp 24499 24502
imp 24503 89
imp 24504 89
imp 780 24505
imp 24506 89
imp 24507 89
all 24508
imp 24509 89
imp 24510 89
all 24511
imp 24512 89
= 748 3264
imp 24514 89
all 24515
imp 24516 89
s 3265
+ 24518 1
= 24519 720
imp 24520 89
all 24521
imp 24522 89
imp 24523 89
imp 24517 24524
imp 24525 89
+ 19280 809
= 24527 812
imp 24528 89
all 24529
imp 24530 89
imp 24531 89
all 24532
imp 24533 89
imp 24534 89
imp 806 24535
imp 24536 89
imp 24537 89
imp 24526 24538
imp 24539 89
imp 3270 1516
imp 24541 89
imp 24542 89
imp 24540 24543
imp 24544 89
imp 24545 89
all 24546
imp 24547 89
= 1 593
imp 24548 24549
imp 24548 89
imp 24551 753
imp 24552 89
imp 24550 24553
imp 24554 89
imp 24555 1367
imp 24556 89
imp 24557 89
imp 24513 24558
imp 24559 89
imp 24560 89
all 24561
imp 24562 89
imp 24563 89
all 24564
imp 24565 89
imp 24487 24566
imp 1198 7349
all 24568
imp 24569 89
imp 1194 24570
imp 24571 89
imp 24572 89
imp 780 24573
imp 24574 89
imp 24575 89
all 24576
imp 24577 89
imp 24578 89
all 24579
imp 24580 89
imp 833 7593
all 24582
imp 24583 89
imp 1227 24584
imp 24585 89
imp 24586 89
imp 780 24587
imp 24588 89
imp 24589 89
all 24590
imp 24591 89
imp 24592 89
all 24593
imp 24594 89
imp 23722 19892
imp 24596 89
imp 24597 89
all 24598
imp 24599 89
imp 24600 1359
imp 24600 89
imp 24602 753
imp 24603 89
imp 24601 24604
imp 24605 89
imp 24606 1367
imp 24607 89
imp 24608 89
imp 24595 24609
imp 24610 89
imp 24611 89
all 24612
imp 24613 89
imp 24614 89
all 24615
imp 24616 89
imp 24581 24617
all 24618
imp 1198 7419
all 24620
imp 24621 89
imp 1194 24622
imp 24623 89
imp 24624 89
imp 780 24625
imp 24626 89
imp 24627 89
all 24628
imp 24629 89
imp 24630 89
all 24631
imp 24632 89
imp 7706 1271
imp 24634 89
imp 24635 89
all 24636
imp 24637 89
imp 24638 843
imp 24638 89
imp 24640 753
imp 24641 89
imp 24639 24642
imp 24643 89
imp 24644 867
imp 24645 89
imp 24646 89
imp 499 24647
imp 24648 89
imp 24649 89
all 24650
imp 24651 89
imp 24652 89
all 24653
imp 24654 89
imp 833 24655
all 24656
imp 24657 89
imp 1227 24658
imp 24659 89
imp 24660 89
imp 780 24661
imp 24662 89
imp 24663 89
all 24664
imp 24665 89
imp 24666 89
all 24667
imp 24668 89
imp 7775 1353
imp 24670 89
imp 24671 89
all 24672
imp 24673 89
imp 24674 1359
imp 24674 89
imp 24676 753
imp 24677 89
imp 24675 24678
imp 24679 89
imp 24680 1367
imp 24681 89
imp 24682 89
imp 24669 24683
imp 24684 89
imp 24685 89
all 24686
imp 24687 89
imp 24688 89
all 24689
imp 24690 89
imp 24633 24691
all 24692
all 24693
spec 1382 127 4018
spec 24694 127 24695
spec 24619 183 24696
spec 24567 5 24697
mp 23994 24698 4018
= 127 5563
imp 24700 89
imp 4606 24701
imp 24702 89
imp 24703 89
all 24704
imp 8118 89
imp 5535 24706
imp 24707 89
imp 24708 89
imp 780 24709
imp 24710 89
imp 24711 89
all 24712
imp 24713 89
imp 24714 89
all 24715
imp 24716 89
imp 11826 89
imp 6000 24718
imp 24719 89
imp 24720 89
imp 780 24721
imp 24722 89
imp 24723 89
all 24724
imp 24725 89
imp 24726 89
all 24727
imp 24728 89
* 1069 1
= 5 24730
imp 24731 89
imp 5637 24732
imp 24733 89
imp 24734 89
all 24735
imp 24736 89
imp 24729 24737
spec 1463 142 4018
spec 24738 17 24739
mp 24717 24740 4018
subst 2758 142 69 4018 15254
subst 3102 127 5563 4018 8469
= 5118 1213
= 1345 6006
imp 24745 89
all 24746
imp 24747 89
+ 6011 394
= 17 24749
imp 24750 89
all 24751
imp 24752 89
imp 24753 89
imp 24748 24754
imp 24755 89
imp 24756 24502
imp 24757 89
imp 24758 89
imp 780 24759
imp 24760 89
imp 24761 89
all 24762
imp 24763 89
imp 24764 89
all 24765
imp 24766 89
= 3302 8162
imp 24768 89
all 24769
imp 24770 89
+ 8167 542
= 17 24772
imp 24773 89
all 24774
imp 24775 89
imp 24776 89
imp 24771 24777
imp 24778 89
imp 2837 7593
all 24780
imp 24781 89
imp 24779 24782
imp 24783 89
imp 24784 89
imp 780 24785
imp 24786 89
imp 24787 89
all 24788
imp 24789 89
imp 24790 89
all 24791
imp 24792 89
imp 5637 7258
imp 24793 24794
= 592 12224
imp 24796 89
all 24797
imp 24798 89
+ 12229 142
= 17 24800
imp 24801 89
all 24802
imp 24803 89
imp 24804 89
imp 24799 24805
imp 24806 89
imp 9236 7740
all 24808
imp 24809 89
imp 24807 24810
imp 24811 89
imp 24812 89
imp 780 24813
imp 24814 89
imp 24815 89
all 24816
imp 24817 89
imp 24818 89
all 24819
imp 24820 89
= 184 929
imp 24822 89
all 24823
imp 24824 89
imp 24825 1407
all 24826
all 24827
imp 9963 89
imp 24828 24829
imp 24830 89
imp 24831 89
imp 780 24832
imp 24833 89
imp 24834 89
all 24835
imp 24836 89
imp 24837 89
all 24838
imp 24839 89
imp 24840 119
imp 24821 24841
all 24842
= 3279 3278
imp 24844 89
all 24845
imp 24846 89
= 3266 3265
imp 24848 89
all 24849
imp 24850 89
= 3266 5
imp 24852 89
all 24853
imp 24854 89
imp 24855 24855
imp 24851 24856
= 7608 17
imp 24858 89
all 24859
imp 24860 89
= 7608 5
imp 24862 89
all 24863
imp 24864 89
imp 123 24865
imp 24861 24866
all 24867
spec 140 1053 4018
spec 24868 1053 24869
spec 24857 542 24870
spec 107 1053 4018
mp 24847 24871 24872
= 3279 24407
imp 24874 89
all 24875
imp 24876 89
= 3266 24518
imp 24878 89
all 24879
imp 24880 89
= 24519 5
imp 24882 89
all 24883
imp 24884 89
imp 24885 24855
imp 24881 24886
spec 24868 23961 24869
spec 24887 542 24888
spec 117 1053 4018
mp 24877 24889 24890
mp 24412 24891 4018
mp 10705 24873 24892
mp 10705 4018 24893
spec 24843 17 24894
spec 24795 1 24895
mp 24767 24896 4018
mp 4606 24897 4018
subst 1359 17 1 24898 5585
= 59 1213
= 5 593
imp 24548 24901
imp 24551 2793
imp 24903 89
imp 24902 24904
imp 24905 89
= 593 0
imp 24907 89
= 1069 0
imp 24909 89
= 748 3348
imp 24911 89
all 24912
imp 24913 89
s 6004
+ 24915 1
= 24916 808
imp 24917 89
all 24918
imp 24919 89
imp 24920 89
imp 24914 24921
imp 24922 89
* 3694 17
+ 24924 1491
= 24925 1494
imp 24926 89
all 24927
imp 24928 89
imp 24929 89
all 24930
imp 24931 89
imp 24932 89
imp 1490 24933
imp 24934 89
imp 24935 89
imp 24923 24936
imp 24937 89
imp 7612 1134
imp 24939 89
imp 24940 89
imp 24938 24941
imp 24942 89
imp 24943 89
all 24944
imp 24945 89
= 1 1069
imp 24946 24947
imp 24946 89
imp 24949 753
imp 24950 89
imp 24948 24951
imp 24952 89
imp 24953 24947
imp 24523 24954
imp 24910 24955
imp 3259 24956
= 2328 947
imp 24958 89
all 24959
imp 24960 89
imp 24961 89
imp 1567 24962
imp 24963 89
+ 161 1109
= 24965 1112
imp 24966 89
all 24967
imp 24968 89
imp 24969 89
all 24970
imp 24971 89
imp 24972 89
imp 1108 24973
imp 24974 89
imp 24975 89
imp 24964 24976
imp 24977 89
imp 19079 956
imp 24979 89
imp 24980 89
imp 24978 24981
imp 24982 89
imp 24983 89
all 24984
imp 24985 89
imp 24986 755
imp 24986 89
imp 24988 753
imp 24989 89
imp 24987 24990
imp 24991 89
imp 24992 755
imp 10917 24993
imp 2137 24994
imp 10913 24995
all 24996
spec 2373 542 4018
spec 24997 593 24998
spec 24957 5 24999
mp 9299 25000 4018
nz 394
law 25002
mp 24908 25001 25003
mp 24412 25004 4018
mp 24906 25005 4018
subst 843 5 593 25006 5113
* 5 1069
= 25008 1
+ 1 5148
= 1 1213
= 1213 1
+ 51 394
* 25013 1
+ 51 542
* 25015 5
= 25016 1
+ 55 1784
+ 766 2013
= 25019 1
+ 1 1784
+ 5 2013
= 25022 8
refl 25021
law 25024
subst 25023 1784 5148 21889 25025
= 25019 21893
refl 25018
law 25028
subst 25027 55 1 5182 25029
subst 25020 25021 25010 25026 25030
* 25015 1
+ 55 3173
= 25032 25033
spec 5193 394 5194
spec 25034 1 25035
subst 25017 25018 25010 25031 25036
= 1213 64
= 1069 1
+ 1 542
= 11127 25040
spec 15 394 4018
spec 25041 51 25042
+ 542 51
= 1 25044
= 25044 1
+ 542 0
s 25047
= 25048 208
add0 394
law 25050
refl 4754
law 25052
subst 25049 4753 394 25051 25053
addS 394 0
law 25055
subst 25046 4754 593 25054 25056
refl 5214
law 25058
subst 25045 5214 593 25057 25059
subst 25039 5214 25013 25043 25060
refl 5563
law 25062
subst 25038 593 25013 25061 25063
subst 25012 25014 25010 25037 25064
subst 25011 5563 25010 25065 25063
* 1 25013
* 5 25015
= 25068 1
+ 52 5148
+ 5268 15430
+ 1 15430
= 25071 25072
refl 25070
law 25074
subst 25073 52 1 5286 25075
spec 5293 394 5294
subst 25069 25070 25010 25076 25077
= 25008 59
* 1 593
refl 25080
law 25081
subst 25079 593 25013 25061 25082
subst 25009 25067 25010 25078 25083
subst 25009 25010 5563 25066 25084
subst 24900 593 5 25007 25085
subst 24744 1 17 24899 25086
subst 8105 5563 127 24743 25087
subst 3102 69 142 24742 25088
intro 25089
mp 24700 4018 4018
intro 25091
intro 25092
mp 24702 4018 25093
intro 25094
dne 25095
mp 24700 25090 25096
intro 25097
mp 4606 4018 4018
intro 25099
intro 25100
mp 24702 4018 25101
intro 25102
dne 25103
mp 4606 25098 25104
intro 25105
mp 24703 25106 4018
mp 17609 4018 25107
intro 25108
gen 25109
mp 24705 24741 25110
intro 25111
dne 25112
intro 25113
mp 24445 4018 20660
intro 25115
dne 25116
mp 17846 25114 25117
intro 25118
mp 24444 4018 4018
intro 25120
intro 25121
mp 24445 4018 25122
intro 25123
dne 25124
mp 24444 25119 25125
intro 25126
mp 24446 4018 4018
intro 25128
intro 25129
mp 24448 4018 25130
intro 25131
dne 25132
mp 24446 25127 25133
intro 25134
mp 24402 4018 4018
intro 25136
intro 25137
mp 24448 4018 25138
intro 25139
dne 25140
mp 24402 25135 25141
intro 25142
mp 24449 25143 4018
mp 5575 4018 25144
intro 25145
gen 25146
mp 24451 4018 25147
intro 25148
dne 25149
mp 37 4018 25150
intro 25151
gen 25152
mp 24454 24699 25153
intro 25154
dne 25155
intro 25156
intro 25157
gen 25158
gen 25159
intro 25160
intro 25161
gen 25162
mp 24000 24391 25163
intro 25164
gen 25165
mp 2430 23954 25166
intro 25167
imp 2793 89
imp 2348 89
all 25170
imp 3187 89
all 25172
imp 25173 89
imp 2342 25174
imp 3155 25175
spec 2326 17 4018
spec 25176 5 25177
mp 2216 25178 4018
mp 2241 25179 4018
imp 9459 1038
imp 25181 89
imp 25182 89
all 25183
imp 25184 89
imp 25185 2525
imp 25185 89
imp 25187 2793
imp 25188 89
imp 25186 25189
mp 25186 4018 4018
intro 25191
intro 25192
mp 25190 4018 25193
intro 25194
dne 25195
spec 25183 1 4018
imp 7197 7197
imp 17936 25198
spec 11145 183 11146
spec 25199 127 25200
spec 107 183 4018
mp 17307 25201 25202
= 592 789
imp 25204 89
all 25205
imp 25206 89
imp 21226 7197
imp 25207 25208
spec 11145 1391 11146
spec 25209 127 25210
spec 117 183 4018
mp 17321 25211 25212
mp 2332 25213 23899
mp 2352 25203 25214
mp 2352 4018 25215
intro 17377
mp 2263 25217 17385
intro 25218
mp 2342 25219 17393
intro 25220
mp 2345 25221 17401
intro 25222
mp 2335 25223 17409
intro 25224
mp 2348 25225 4018
mp 1877 25216 25226
intro 25227
mp 2355 16762 25228
intro 25229
mp 2358 25197 25230
intro 25231
mp 25185 25196 25232
mp 2525 4018 25233
intro 25234
gen 25235
mp 25171 25180 25236
intro 25237
dne 25238
intro 25239
imp 21640 89
spec 4031 5 4032
= 0 5
imp 25243 89
spec 4043 5 4044
mp 7183 25245 7205
subst 206 0 5 4018 4058
mp 1733 4018 25247
intro 25248
mp 25244 25246 25249
mp 255 25242 25250
subst 753 51 5 4018 4065
mp 2793 4018 25252
intro 25253
mp 25241 25251 25254
mp 2233 4018 25255
mp 2238 25256 4018
intro 25257
mp 2241 25240 25258
mp 755 4018 25259
intro 25260
mp 2363 23888 4018
subst 119 51 5 21651 25262
mp 755 4018 25263
intro 25264
mp 2362 4018 4018
intro 25266
intro 25267
mp 2366 4018 25268
intro 25269
dne 25270
mp 2361 25271 4018
mp 755 4018 25272
intro 25273
mp 2363 25265 25274
intro 25275
dne 25276
mp 755 4018 25277
intro 25278
mp 25169 25261 25279
intro 25280
dne 25281
intro 25282
intro 25283
intro 25284
intro 25285
gen 25286
gen 25287
gen 25288
mp 2374 25168 25289
intro 25290
imp 453 2315
imp 25292 89
imp 25293 89
all 25294
= 55 51
imp 25296 89
all 25297
imp 25298 89
= 2070 1785
imp 25300 89
all 25301
imp 25302 89
imp 25303 89
all 25304
imp 25305 89
imp 25306 89
imp 1877 25307
imp 25308 89
imp 25309 89
all 25310
imp 25311 89
imp 523 25312
imp 97 25313
imp 22288 25314
imp 398 446
imp 527 25316
all 25317
imp 25318 89
imp 1656 25319
imp 25320 89
imp 25321 89
imp 1660 25322
imp 25323 89
= 9446 9068
imp 25325 89
all 25326
imp 25327 89
imp 25328 89
all 25329
imp 25330 89
imp 25331 89
imp 1034 25332
imp 25333 89
imp 25334 89
all 25335
imp 25336 89
imp 389 25337
imp 1638 25338
imp 25324 25339
all 25340
spec 2103 1 4018
spec 2102 5 25342
spec 25341 51 25343
spec 25315 51 25344
imp 527 2108
all 25346
imp 25347 2631
spec 2135 5 4018
spec 25348 1 25349
spec 2141 1 4018
spec 2140 5 25351
mp 207 25352 21202
spec 17346 5 17351
mp 17344 25354 17353
spec 17364 5 17366
mp 17358 25356 17368
mp 2311 4018 4018
intro 25358
intro 25359
mp 2313 4018 25360
intro 25361
dne 25362
mp 2311 25357 25363
mp 409 25355 25364
mp 409 25353 25365
mp 2281 25366 4018
mp 2110 25350 25367
mp 2133 22341 25368
mp 22275 25345 25369
spec 97 51 4018
mp 25299 25370 25371
spec 21184 5 21185
mp 21182 25373 21187
spec 8787 5 8792
mp 8785 25375 8794
spec 762 5 4018
mp 2281 25377 4018
mp 2233 25376 25378
mp 255 25374 25379
mp 255 25372 25380
imp 25171 89
spec 25170 1 4018
imp 2263 2342
imp 1877 25384
imp 2335 25385
imp 3155 25386
imp 3181 3171
imp 1034 25388
imp 3164 25389
imp 2764 25390
all 25391
spec 2306 17 4018
spec 25392 5 25393
spec 25387 1 25394
mp 2216 25395 4018
mp 2241 25396 4018
mp 453 25397 4018
mp 2224 25398 4018
mp 1577 4018 25399
mp 2224 25400 4018
intro 25401
mp 2317 21158 25402
intro 25403
mp 2320 25383 25404
intro 25405
intro 25406
mp 25292 4018 21136
intro 25408
dne 25409
mp 2224 25407 25410
intro 25411
mp 25292 4018 16740
intro 25413
dne 25414
mp 453 25412 25415
intro 25416
mp 25293 25417 4018
mp 25382 4018 25418
intro 25419
gen 25420
mp 25295 25381 25421
intro 25422
dne 25423
intro 25424
intro 25425
gen 25426
gen 25427
mp 2327 25291 25428
intro 25429
spec 4031 1 4032
imp 2263 207
imp 3155 25432
imp 3181 207
imp 2764 25434
all 25435
spec 2228 17 4018
spec 25436 5 25437
spec 25433 1 25438
mp 2216 25439 4018
mp 2224 25440 4018
mp 206 25441 4128
intro 25442
mp 4041 4104 25443
mp 259 25431 25444
imp 2263 754
imp 2335 25446
imp 3155 25447
imp 3181 754
imp 3164 25449
imp 2764 25450
all 25451
spec 2246 17 4018
spec 25452 5 25453
spec 25448 1 25454
mp 2216 25455 4018
mp 2241 25456 4018
mp 2224 25457 4018
subst 753 51 1 4018 4065
mp 753 25458 25459
intro 25460
mp 4029 25445 25461
mp 752 4018 25462
imp 4218 89
imp 17325 25464
spec 204 6 4018
spec 25465 17 25466
mp 2238 25467 21238
= 128 6
imp 25469 89
all 25470
imp 25471 89
= 8 183
imp 25473 89
all 25474
imp 25475 89
imp 25476 21504
imp 201 25477
spec 229 208 4018
spec 25478 17 25479
mp 453 25480 4018
imp 17362 89
imp 25482 25476
spec 2299 208 4018
spec 25483 17 25484
mp 1575 25485 4018
mp 25472 25481 25486
= 208 6
+ 2283 1579
= 25489 1582
imp 25490 89
all 25491
imp 25492 89
imp 25493 89
all 25494
imp 25495 89
imp 1877 1920
imp 2352 25497
imp 2711 25498
imp 16792 25499
imp 1034 119
imp 541 25501
imp 16827 25502
imp 16813 25503
all 25504
+ 1050 1010
= 25506 1013
imp 25507 89
all 25508
imp 25509 89
imp 25510 89
all 25511
imp 25512 89
imp 16994 17284
imp 25513 25514
all 25515
all 25516
spec 2274 17 4018
spec 25517 1 25518
spec 25505 5 25519
spec 25500 1 25520
mp 2513 25521 23279
= 208 17
= 208 127
imp 25524 21122
imp 3155 25525
spec 2295 17 4018
spec 25526 1 25527
mp 2216 25528 4018
mp 25523 25529 25487
mp 25496 25522 25530
mp 2204 25531 21634
mp 453 25532 4018
subst 843 5 1 25533 5113
refl 208
law 25535
subst 25488 1 5 25534 25536
subst 4218 208 17 25487 25537
mp 2431 25468 25538
intro 25539
dne 25540
intro 25541
dne 25542
mp 1574 25463 25543
intro 25544
intro 25545
intro 25546
intro 25547
intro 25548
gen 25549
gen 25550
gen 25551
mp 2307 25430 25552
intro 25553
imp 219 89
spec 589 1 4018
spec 588 5 25556
mp 25555 25557 4018
mp 201 4018 25558
intro 25559
dne 25560
intro 25561
gen 25562
gen 25563
mp 2300 25554 25564
intro 25565
mp 207 21175 4018
* 127 0
+ 2283 25568
= 25569 2285
imp 25570 89
all 25571
imp 25572 89
spec 21112 0 4018
+ 369 23300
+ 51 70
= 25575 25576
spec 25571 1 4018
* 1 0
+ 2283 25579
+ 51 64
= 25580 25581
subst 1359 17 6 7265 5585
* 208 0
+ 21362 25584
* 208 5
+ 51 25586
= 25585 25587
* 798 0
+ 21366 25589
= 25590 1
* 17365 1
+ 51 25592
* 798 5
+ 51 25594
= 1 25595
= 25595 246
= 25594 1
* 21432 1
* 21434 5
= 25600 1
* 246 1
+ 55 25602
* 3785 5
+ 766 25604
= 25605 1
+ 1 25602
+ 5 25604
= 25608 8
= 25604 1
+ 55 21362
+ 766 369
= 25612 21405
refl 25611
law 25614
subst 25613 55 1 5182 25615
spec 5192 1 21581
subst 25610 25611 21368 25616 25617
refl 25607
law 25619
subst 25609 25602 21368 25618 25620
+ 1 25604
= 25605 25622
refl 25603
law 25624
subst 25623 55 1 5182 25625
subst 25606 25607 21369 25621 25626
* 21434 1
+ 55 5190
= 25628 25629
spec 5193 246 5194
spec 25630 1 25631
subst 25601 25603 21369 25627 25632
= 25594 64
refl 25592
law 25635
subst 25634 17365 21432 21525 25636
subst 25598 25599 21369 25633 25637
refl 25593
law 25639
subst 25597 25592 21369 25638 25640
subst 25596 25593 21370 25641 25640
+ 21370 0
add0 21370
law 25644
* 17365 0
+ 21370 25646
+ 51 21379
+ 25648 25589
+ 25648 1
= 25649 25650
= 25589 1
* 21432 0
mul0 21432
law 25654
= 25589 25579
refl 25646
law 25657
subst 25656 17365 21432 21525 25658
subst 25652 25653 0 25655 25659
refl 25647
law 25661
subst 25651 25646 0 25660 25662
+ 1 25589
= 25590 25664
+ 21592 25646
refl 25666
law 25667
subst 25665 21592 21370 21597 25668
subst 25591 25647 25643 25663 25669
subst 25591 25643 21370 25645 25670
subst 25591 21370 25593 25642 25671
subst 25588 208 5 21365 25672
subst 25582 6 17 25583 25673
mp 25577 25578 25674
intro 25675
mp 25573 25574 25676
intro 25677
mp 21114 4018 25678
intro 25679
gen 25680
mp 211 25567 25681
intro 25682
dne 25683
intro 25684
spec 764 5 4018
mp 2281 25686 4018
= 1 6
subst 25688 208 5 4018 25536
subst 1920 208 51 21654 25689
mp 2793 25687 25690
intro 25691
mp 207 25685 25692
intro 25693
intro 25694
gen 25695
gen 25696
mp 2296 25566 25697
intro 25698
imp 9091 17272
imp 9110 17284
all 25701
spec 2209 127 4018
spec 25702 5 25703
spec 25700 1 25704
* 1050 17
+ 25706 1782
= 25707 1794
imp 25708 89
all 25709
imp 25710 89
imp 25711 89
all 25712
imp 25713 89
+ 25706 1784
= 1793 25715
imp 25716 89
all 25717
imp 25718 89
imp 25719 89
all 25720
imp 25721 89
* 13118 127
+ 25723 3173
= 7441 25724
imp 25725 89
all 25726
imp 25727 89
imp 25728 89
all 25729
imp 25730 89
+ 25723 2013
= 25732 9077
imp 25733 89
all 25734
imp 25735 89
imp 25736 89
all 25737
imp 25738 89
imp 25739 9091
imp 25731 25740
spec 9120 82 9151
spec 25741 1 25742
= 25707 1785
imp 25744 89
all 25745
imp 25746 89
imp 25747 89
all 25748
imp 25749 89
= 9193 25724
imp 25751 89
all 25752
imp 25753 89
imp 25754 89
all 25755
imp 25756 89
imp 25739 25757
imp 9110 9284
all 25759
spec 1835 127 4018
spec 25760 82 25761
spec 25758 5 25762
spec 56 5 4018
+ 6098 3173
= 9193 25765
imp 25766 89
all 25767
imp 25768 89
imp 25769 89
all 25770
imp 25771 89
* 70 5
* 163 17
= 25774 1
* 1 15271
* 378 5
= 1 25777
= 25777 1
* 2056 5
= 25780 1
* 5 5118
* 17 5144
= 25783 1
* 64 17
spec 15714 17 15715
* 59 17
* 69 127
= 25788 5157
refl 25787
law 25790
subst 25789 59 64 15562 25791
= 1 25788
spec 84 17 15725
subst 25793 25787 25782 25794 25791
subst 25784 25787 25785 25792 25795
subst 25784 25785 25776 25786 25796
* 17 163
= 25798 70
refl 15713
law 25800
subst 25799 70 5118 5160 25801
spec 15290 1 15295
subst 25781 15713 25782 25802 25803
subst 25781 25782 25776 25797 25804
= 25777 64
refl 82
law 25807
subst 25806 69 15271 15301 25808
subst 25779 15712 25776 25805 25809
subst 25778 82 25776 25810 25808
* 5144 17
= 25812 1
* 5 378
= 25814 59
refl 15566
law 25816
subst 25815 69 15271 15301 25817
spec 15319 5 15321
subst 25813 15566 25776 25818 25819
= 25774 5118
refl 25773
law 25822
subst 25821 70 5118 5160 25823
subst 25775 11619 25776 25820 25824
subst 25775 25776 82 25811 25825
+ 12123 2013
+ 6113 3173
= 25827 25828
imp 25829 89
all 25830
imp 25831 89
imp 25832 89
all 25833
imp 25834 89
imp 17056 25835
= 17063 9094
imp 25837 89
all 25838
imp 25839 89
imp 25840 89
all 25841
imp 25842 89
* 12595 17
+ 25844 1010
+ 378 1012
= 25845 25846
imp 25847 89
all 25848
imp 25849 89
imp 25850 89
all 25851
imp 25852 89
imp 25843 25853
all 25854
+ 378 1330
= 16874 25856
imp 25857 89
all 25858
imp 25859 89
imp 25860 89
all 25861
imp 25862 89
imp 9129 25863
all 25864
all 25865
spec 2082 127 4018
spec 25866 70 25867
spec 25855 51 25868
spec 25836 5 25869
mp 2263 25870 4018
subst 25772 25773 82 25826 25871
subst 25739 766 5 25764 25872
mp 25750 25763 25873
mp 25722 25743 25874
+ 6075 3173
= 9193 25876
imp 25877 89
all 25878
imp 25879 89
imp 25880 89
all 25881
imp 25882 89
+ 22673 2013
= 25884 25828
imp 25885 89
all 25886
imp 25887 89
imp 25888 89
all 25889
imp 25890 89
imp 17042 25891
+ 13122 1010
= 25893 9094
imp 25894 89
all 25895
imp 25896 89
imp 25897 89
all 25898
imp 25899 89
* 13122 17
+ 25901 1010
= 25902 25846
imp 25903 89
all 25904
imp 25905 89
imp 25906 89
all 25907
imp 25908 89
imp 25900 25909
all 25910
spec 25866 69 25867
spec 25911 51 25912
spec 25892 1 25913
mp 2256 25914 4018
subst 25883 82 82 25808 25915
subst 25739 55 1 5182 25916
mp 25714 25875 25917
mp 1801 25705 25918
mp 2267 25919 4018
mp 1877 25920 4018
intro 25921
intro 25922
intro 25923
intro 25924
gen 25925
gen 25926
gen 25927
gen 25928
mp 2275 25699 25929
intro 25930
= 1815 1582
imp 25932 89
all 25933
imp 25934 89
imp 25935 89
all 25936
imp 25937 89
imp 1808 25498
imp 9084 25502
all 25940
spec 2209 17 4018
spec 25941 5 25942
spec 25939 51 25943
subst 755 1 51 4018 5438
spec 53 5 4018
subst 22924 51 1 25945 25946
subst 9067 59 5 25947 4018
subst 1808 51 51 4065 25948
mp 25938 25944 25949
mp 2204 25950 21634
mp 1567 25951 8797
mp 2793 21653 25952
intro 25953
intro 25954
intro 25955
intro 25956
gen 25957
gen 25958
gen 25959
mp 2247 25931 25960
intro 25961
= 0 51
spec 21176 51 21177
mp 21182 25964 21187
+ 0 1579
= 25966 1582
imp 25967 89
all 25968
imp 25969 89
imp 25970 89
all 25971
imp 25972 89
+ 0 1782
= 25974 1794
imp 25975 89
all 25976
imp 25977 89
imp 25978 89
all 25979
imp 25980 89
imp 1877 4040
imp 389 25982
imp 25981 25983
spec 25941 0 25942
spec 25984 51 25985
= 70 0
mul0 5
law 25988
subst 25987 0 1 21200 25989
subst 9067 59 0 25990 4018
subst 25981 51 51 4065 25991
mp 25973 25986 25992
spec 21184 17 21185
mp 21182 25994 21187
mp 523 25995 8798
mp 523 25993 25996
mp 1567 25997 8797
mp 25963 25965 25998
intro 25999
intro 26000
intro 26001
gen 26002
gen 26003
gen 26004
mp 2229 25962 26005
intro 26006
imp 294 1920
imp 136 26008
spec 229 5 4018
spec 26009 1 26010
+ 5 142
= 695 26012
imp 26013 89
all 26014
imp 26015 89
imp 26016 136
imp 1808 26017
+ 5 394
= 184 26019
imp 26020 89
all 26021
imp 26022 89
imp 26023 123
imp 9084 26024
all 26025
spec 2199 17 4018
spec 26026 5 26027
spec 26018 1 26028
mp 1823 26029 4018
= 128 2191
imp 26031 89
all 26032
imp 26033 89
spec 20855 42 20856
mp 2204 26035 4018
spec 26032 1 4018
spec 4140 1 4141
mp 4220 26037 26038
intro 26039
mp 26034 26036 26040
mp 2195 26030 26041
mp 123 26011 26042
= 7 2145
imp 26044 89
all 26045
imp 26046 89
= 184 26012
imp 26048 89
all 26049
imp 26050 89
imp 26051 123
imp 1801 26052
spec 26026 1 26027
spec 26053 5 26054
= 1986 7270
imp 26056 89
all 26057
imp 26058 89
imp 26059 89
all 26060
imp 26061 89
imp 1808 26062
imp 9084 9200
all 26064
spec 1835 17 4018
spec 26065 5 26066
spec 26063 1 26067
mp 1823 26068 4018
mp 1832 26055 26069
= 128 2145
imp 26071 89
all 26072
imp 26073 89
+ 5 17
spec 20862 26075 20863
mp 453 26076 4018
= 18 26075
spec 26072 5 4018
spec 4140 5 4141
mp 26078 26079 26080
intro 26081
mp 26074 26077 26082
mp 26047 26070 26083
mp 219 26043 26084
intro 26085
intro 26086
intro 26087
gen 26088
gen 26089
gen 26090
mp 2210 26007 26091
intro 26092
+ 2191 1
= 26094 17
imp 26095 89
all 26096
imp 26097 89
= 695 2143
imp 26099 89
all 26100
imp 26101 89
= 5048 5
imp 26103 89
all 26104
imp 26105 89
imp 26106 6198
imp 26102 26107
spec 7200 42 7201
spec 26108 5 26109
mp 2195 26110 4018
imp 201 26106
imp 1801 26112
+ 17 394
+ 26114 1
= 26115 5
imp 26116 89
all 26117
imp 26118 89
imp 201 26119
imp 9084 26120
all 26121
spec 2189 17 4018
spec 26122 1 26123
spec 26113 5 26124
mp 1832 26125 26069
imp 302 453
spec 589 5 4018
spec 26127 1 26128
mp 215 26129 4018
mp 409 26126 26130
mp 26098 26111 26131
mp 7178 7179 26132
intro 26133
dne 26134
intro 26135
intro 26136
gen 26137
gen 26138
gen 26139
mp 2200 26093 26140
intro 26141
spec 21616 1 21625
mp 21614 26143 21627
mp 201 26144 4018
= 21880 17
imp 26146 89
all 26147
imp 26148 89
= 174 17
imp 26150 89
all 26151
imp 26152 89
= 21880 150
imp 26154 89
all 26155
imp 26156 89
+ 142 394
+ 26158 1
= 26159 148
imp 26160 89
all 26161
imp 26162 89
= 149 5
imp 26164 89
all 26165
imp 26166 89
= 26159 5
imp 26168 89
all 26169
imp 26170 89
imp 26167 26171
imp 26163 26172
+ 394 542
+ 26174 1
= 26175 17
imp 26176 89
all 26177
imp 26178 89
= 26175 5
imp 26180 89
all 26181
imp 26182 89
imp 123 26183
imp 26179 26184
all 26185
spec 140 2145 4018
spec 26186 25 26187
spec 26173 5 26188
= 143 142
imp 26190 89
all 26191
imp 26192 89
= 26159 5168
imp 26194 89
all 26195
imp 26196 89
imp 4396 26197
imp 26193 26198
= 4392 394
imp 26200 89
all 26201
imp 26202 89
+ 21721 1
= 26204 505
imp 26205 89
all 26206
imp 26207 89
imp 123 26208
imp 26203 26209
all 26210
= 11127 127
imp 26212 89
all 26213
imp 26214 89
+ 542 17
+ 26216 1
= 26217 150
imp 26218 89
all 26219
imp 26220 89
imp 123 26221
imp 26215 26222
all 26223
all 26224
spec 159 17 4018
spec 26225 17 26226
spec 26211 127 26227
spec 26199 1 26228
spec 107 17 4018
mp 22874 26229 26230
imp 207 4396
imp 4248 26232
spec 1641 127 4018
spec 26233 1 26234
+ 148 1784
= 1783 26236
imp 26237 89
all 26238
imp 26239 89
imp 26240 89
all 26241
imp 26242 89
imp 26243 4291
imp 4291 26243
imp 26245 89
imp 26244 26246
+ 21721 3173
= 21731 26248
imp 26249 89
all 26250
imp 26251 89
imp 26252 89
all 26253
imp 26254 89
imp 26255 4248
imp 4248 26255
imp 26257 89
imp 26256 26258
imp 26259 89
= 9102 21742
imp 26261 89
all 26262
imp 26263 89
imp 26264 89
all 26265
imp 26266 89
imp 26267 4305
imp 4305 26267
imp 26269 89
imp 26268 26270
imp 26271 89
all 26272
spec 2179 127 4018
spec 26273 17 26274
spec 26260 1 26275
mp 26244 4018 4018
intro 26277
intro 26278
mp 26247 26276 26279
intro 26280
dne 26281
= 21731 9077
imp 26283 89
all 26284
imp 26285 89
imp 26286 89
all 26287
imp 26288 89
= 1 150
refl 25
law 26291
subst 26290 25 5 4018 26292
subst 26289 5 25 26293 4018
mp 26243 26282 26294
mp 4291 26235 26295
mp 207 26296 4018
mp 665 26231 26297
mp 26157 26189 26298
= 150 1
imp 26300 26167
spec 125 25 4018
spec 26301 5 26302
mp 120 26303 4018
mp 26153 26299 26304
intro 26305
imp 7258 89
imp 7197 26307
spec 204 17 4018
spec 26308 5 26309
mp 3127 26310 4018
= 4148 1
= 4148 128
refl 4146
law 26314
subst 26313 0 1 21200 26315
subst 26312 25 5 4018 26316
= 1 4148
subst 26318 4146 17 4152 26315
subst 7258 4146 5 26317 26319
mp 37 26311 26320
intro 26321
mp 207 26306 26322
mp 26149 4018 26323
intro 26324
gen 26325
mp 122 26145 26326
intro 26327
dne 26328
intro 26329
intro 26330
gen 26331
gen 26332
gen 26333
mp 2190 26142 26334
intro 26335
= 1824 21677
imp 26337 89
all 26338
imp 26339 89
imp 26340 89
all 26341
imp 26342 89
spec 21693 1 21694
+ 4148 1581
= 2671 26345
imp 26346 89
all 26347
imp 26348 89
imp 26349 89
all 26350
imp 26351 89
+ 2145 1782
+ 4146 1784
= 26353 26354
imp 26355 89
all 26356
imp 26357 89
imp 26358 89
all 26359
imp 26360 89
= 1793 21685
imp 26362 89
all 26363
imp 26364 89
imp 26365 89
all 26366
imp 26367 89
imp 26361 26368
+ 2143 2013
+ 2145 3173
= 26370 26371
imp 26372 89
all 26373
imp 26374 89
imp 26375 89
all 26376
imp 26377 89
imp 26378 9075
all 26379
+ 2143 1010
+ 2145 1012
= 26381 26382
imp 26383 89
all 26384
imp 26385 89
imp 26386 89
all 26387
imp 26388 89
imp 26389 21756
all 26390
all 26391
spec 2157 17 4018
spec 26392 1 26393
spec 26380 0 26394
spec 26369 5 26395
= 1 4146
refl 4227
law 26398
subst 26397 4227 5 4231 26399
spec 26063 8 26067
mp 2172 26401 4018
subst 26062 8 8 21780 26402
subst 21772 5 4227 26400 26403
mp 26352 26396 26404
mp 26343 26344 26405
intro 26406
mp 2173 4018 26407
= 2671 1825
imp 26409 89
all 26410
imp 26411 89
imp 26412 89
all 26413
imp 26414 89
+ 21764 1784
= 1986 26416
imp 26417 89
all 26418
imp 26419 89
imp 26420 89
all 26421
imp 26422 89
imp 21772 26423
spec 26065 8 26066
spec 26424 5 26425
+ 142 0
+ 26427 1784
= 1986 26428
imp 26429 89
all 26430
imp 26431 89
imp 26432 89
all 26433
imp 26434 89
imp 26368 26361
imp 9075 26378
all 26437
imp 21756 26389
all 26439
all 26440
spec 2162 17 4018
spec 26441 1 26442
spec 26438 0 26443
spec 26436 5 26444
spec 21806 1 21807
mp 1759 26446 4018
mp 26343 26445 26447
subst 26435 8 8 21780 26448
subst 21772 4227 5 4231 26449
mp 26415 26426 26450
intro 26451
mp 2174 26408 26452
intro 26453
gen 26454
gen 26455
gen 26456
mp 2180 26336 26457
intro 26458
+ 5127 2013
+ 21860 3173
= 26460 26461
imp 26462 89
all 26463
imp 26464 89
imp 26465 89
all 26466
imp 26467 89
+ 142 542
+ 26469 1010
+ 26158 1012
= 26470 26471
imp 26472 89
all 26473
imp 26474 89
imp 26475 89
all 26476
imp 26477 89
= 21999 26461
imp 26479 89
all 26480
imp 26481 89
spec 26476 5 4018
spec 26480 1 4018
= 21999 1
= 1 21887
= 21887 1
subst 26487 21859 21855 21886 21892
subst 26486 2146 21855 26488 21891
subst 22078 21855 2146 26489 22083
subst 22089 1783 1785 4018 22091
subst 22075 22058 2146 26490 26491
= 1 22074
subst 26493 22057 21942 22093 22091
subst 26485 21980 21942 21998 22003
subst 26485 21942 22057 26494 26495
subst 26485 22057 2146 26492 26496
mp 2147 26484 26497
intro 26498
mp 26482 26483 26499
intro 26500
mp 26478 4018 26501
intro 26502
gen 26503
mp 1788 4018 26504
intro 26505
dne 26506
mp 26468 4018 26507
intro 26508
gen 26509
mp 1791 4018 26510
intro 26511
dne 26512
intro 26513
gen 26514
gen 26515
gen 26516
gen 26517
mp 2163 26459 26518
intro 26519
subst 26487 21855 22058 22084 26488
subst 26485 2146 22058 26521 4018
= 1 21999
subst 26523 2144 21942 26495 22002
subst 22075 21942 2144 26524 22093
subst 22075 2144 22058 26522 26525
mp 22059 22073 26526
mp 1786 22056 26527
intro 26528
mp 22054 22055 26529
intro 26530
mp 22050 4018 26531
intro 26532
gen 26533
mp 2149 4018 26534
intro 26535
dne 26536
mp 22042 4018 26537
intro 26538
gen 26539
mp 2152 4018 26540
intro 26541
dne 26542
intro 26543
gen 26544
gen 26545
gen 26546
gen 26547
mp 2158 26520 26548
intro 26549
= 592 127
imp 26551 89
all 26552
imp 26553 89
imp 136 7197
imp 26554 26555
spec 11145 5 11146
spec 26556 17 26557
mp 3127 26558 4018
imp 207 136
imp 1759 26560
spec 1641 5 4018
spec 26561 17 26562
mp 1660 26563 4018
mp 2568 26564 4018
mp 405 26559 26565
mp 3231 16735 26566
intro 26567
mp 2278 4018 4018
intro 26569
intro 26570
mp 2280 4018 26571
intro 26572
dne 26573
spec 2277 1 26574
mp 298 26575 4018
mp 754 26576 4018
subst 527 1 5 26577 4018
mp 1660 26568 26578
intro 26579
dne 26580
intro 26581
intro 26582
gen 26583
intro 26584
intro 26585
intro 26586
gen 26587
gen 26588
mp 2142 26550 26589
intro 26590
spec 22124 1 4018
mp 446 26592 4018
mp 298 26593 4018
intro 26594
intro 26595
gen 26596
intro 26597
gen 26598
gen 26599
mp 2136 26591 26600
intro 26601
spec 97 5 4018
mp 2114 4018 26603
mp 97 4018 7228
spec 2106 1 4018
spec 2105 51 26606
mp 753 26607 26594
intro 26608
intro 26609
gen 26610
mp 2121 26605 26611
intro 26612
mp 2124 26604 26613
intro 26614
intro 26615
gen 26616
gen 26617
mp 2130 26602 26618
intro 26619
spec 92 5 4018
subst 1759 5 1 4018 26621
intro 26622
gen 26623
gen 26624
mp 2107 26620 26625
intro 26626
+ 3314 2013
= 26628 9466
imp 26629 89
all 26630
imp 26631 89
imp 26632 89
all 26633
imp 26634 89
imp 26635 89
imp 1034 26636
imp 26637 89
imp 26638 89
all 26639
imp 26640 89
= 26628 7442
imp 26642 89
all 26643
imp 26644 89
imp 26645 89
all 26646
imp 26647 89
imp 26648 89
all 26649
+ 1981 1010
= 26651 9094
imp 26652 89
all 26653
imp 26654 89
imp 26655 89
all 26656
imp 26657 89
imp 26658 89
all 26659
imp 26660 89
imp 4315 26661
imp 23073 26662
imp 9293 1957
all 26664
imp 26665 89
imp 298 26666
imp 26667 89
imp 26668 89
imp 9208 26669
imp 26670 89
+ 7616 1579
= 26672 1825
imp 26673 89
all 26674
imp 26675 89
imp 26676 89
all 26677
imp 26678 89
imp 26679 89
all 26680
imp 26681 89
imp 255 26682
imp 26671 26683
all 26684
spec 2052 142 4018
spec 26685 127 26686
spec 26663 17 26687
mp 2594 26688 4018
mp 389 26689 4018
= 26651 9731
imp 26691 89
all 26692
imp 26693 89
imp 26694 89
all 26695
imp 26696 89
imp 26697 89
imp 913 26698
imp 26699 89
imp 26700 89
all 26701
imp 26702 89
= 1 15271
imp 22572 26704
+ 3173 5
= 26706 2056
imp 26707 89
all 26708
imp 26709 89
imp 26710 89
imp 913 26711
imp 26712 89
imp 23044 26713
imp 26714 89
imp 26705 26715
imp 26716 89
imp 26717 89
all 26718
imp 1733 22624
= 1735 15570
imp 26721 89
all 26722
imp 26723 89
imp 26724 89
imp 409 26725
imp 26726 89
imp 255 26727
imp 26728 89
imp 26720 26729
imp 26730 89
imp 26731 89
all 26732
imp 26733 89
spec 1750 64 4018
spec 26734 142 26735
+ 7616 1328
= 26737 9775
imp 26738 89
all 26739
imp 26740 89
imp 26741 89
all 26742
imp 26743 89
imp 26744 89
imp 833 26745
imp 26746 89
imp 26747 89
all 26748
imp 26749 89
spec 26748 1 4018
mp 26714 4018 4018
intro 26752
intro 26753
mp 26716 4018 26754
intro 26755
dne 26756
mp 23044 26757 4018
mp 913 4018 4018
intro 26759
intro 26760
mp 26712 26758 26761
intro 26762
dne 26763
mp 913 4018 26764
+ 15637 1010
= 26766 9731
imp 26767 89
all 26768
imp 26769 89
imp 26770 89
all 26771
imp 26772 89
+ 15637 1012
= 26651 26774
imp 26775 89
all 26776
imp 26777 89
imp 26778 89
all 26779
imp 26780 89
* 808 127
+ 26782 1328
* 808 11236
+ 26784 1330
= 26783 26785
imp 26786 89
all 26787
imp 26788 89
imp 26789 89
all 26790
imp 26791 89
+ 26784 1328
= 26793 9131
imp 26794 89
all 26795
imp 26796 89
imp 26797 89
all 26798
imp 26799 89
= 26783 9131
imp 26801 89
all 26802
imp 26803 89
imp 26804 89
all 26805
imp 26806 89
imp 26800 26807
imp 26792 26808
* 947 142
+ 26810 809
+ 127 811
= 26811 26812
imp 26813 89
all 26814
imp 26815 89
imp 26816 89
all 26817
imp 26818 89
+ 127 809
= 26820 9784
imp 26821 89
all 26822
imp 26823 89
imp 26824 89
all 26825
imp 26826 89
= 26811 9784
imp 26828 89
all 26829
imp 26830 89
imp 26831 89
all 26832
imp 26833 89
imp 26827 26834
imp 26819 26835
all 26836
* 542 15271
+ 142 1491
= 26839 11309
imp 26840 89
all 26841
imp 26842 89
imp 26843 89
all 26844
imp 26845 89
+ 127 1491
= 26847 8066
imp 26848 89
all 26849
imp 26850 89
imp 26851 89
all 26852
imp 26853 89
= 26839 8066
imp 26855 89
all 26856
imp 26857 89
imp 26858 89
all 26859
imp 26860 89
imp 26854 26861
imp 26846 26862
all 26863
all 26864
spec 1813 394 4018
spec 26865 3173 26866
spec 26837 26838 26867
spec 26809 127 26868
+ 15570 1012
= 9277 26870
imp 26871 89
all 26872
imp 26873 89
imp 26874 89
all 26875
imp 26876 89
+ 11236 1330
= 9130 26878
imp 26879 89
all 26880
imp 26881 89
imp 26882 89
all 26883
imp 26884 89
+ 11237 1330
= 17189 26886
imp 26887 89
all 26888
imp 26889 89
imp 26890 89
all 26891
imp 26892 89
imp 26885 26893
+ 142 809
= 26895 26812
imp 26896 89
all 26897
imp 26898 89
imp 26899 89
all 26900
imp 26901 89
+ 2054 809
+ 2056 811
= 26903 26904
imp 26905 89
all 26906
imp 26907 89
imp 26908 89
all 26909
imp 26910 89
imp 26902 26911
all 26912
+ 2054 1491
= 26914 11319
imp 26915 89
all 26916
imp 26917 89
imp 26918 89
all 26919
imp 26920 89
imp 26846 26921
all 26922
all 26923
spec 2068 394 4018
spec 26924 1 26925
spec 26913 15271 26926
spec 26894 542 26927
imp 23077 22624
+ 1012 5
= 26930 15570
imp 26931 89
all 26932
imp 26933 89
imp 26934 89
imp 833 26935
imp 26936 89
imp 23082 26937
imp 26938 89
imp 26929 26939
imp 26940 89
= 9354 26878
imp 26942 89
all 26943
imp 26944 89
imp 26945 89
all 26946
imp 26947 89
imp 26941 26948
= 1 15570
imp 1733 26950
= 1735 11236
imp 26952 89
all 26953
imp 26954 89
imp 26955 89
imp 409 26956
imp 26957 89
imp 255 26958
imp 26959 89
imp 26951 26960
imp 26961 89
+ 22518 268
= 1770 26963
imp 26964 89
all 26965
imp 26966 89
imp 26967 89
all 26968
imp 26969 89
imp 26962 26970
all 26971
spec 1955 15271 4018
spec 26972 394 26973
spec 26949 1 26974
mp 26717 26975 4018
mp 26877 26928 26976
mp 26781 26869 26977
+ 12598 1330
= 9354 26979
imp 26980 89
all 26981
imp 26982 89
imp 26983 89
all 26984
imp 26985 89
* 2013 17
= 15655 1
* 5 8489
= 1 15635
= 15635 1
* 5 1327
= 15641 70
refl 26992
law 26994
subst 26993 1327 8489 15622 26995
* 15430 17
spec 15434 17 15435
= 15655 5157
refl 26987
law 27000
subst 26999 2013 15430 15444 27001
= 1 15655
spec 15451 17 15456
subst 27003 26987 26838 27004 27001
subst 26991 26987 26997 27002 27005
subst 26991 26997 26992 26998 27006
subst 26991 26992 26989 26996 27007
refl 26838
law 27009
subst 26990 26838 26989 27008 27010
= 15648 1
subst 27012 26992 26989 26996 26998
subst 26988 26997 26989 27013 27002
subst 26988 26989 26838 27011 27014
+ 15656 1010
= 27016 7982
imp 27017 89
all 27018
imp 27019 89
imp 27020 89
all 27021
imp 27022 89
* 808 142
+ 27024 1328
= 27025 7991
imp 27026 89
all 27027
imp 27028 89
imp 27029 89
all 27030
imp 27031 89
* 27024 17
+ 27033 1328
+ 3314 1330
= 27034 27035
imp 27036 89
all 27037
imp 27038 89
imp 27039 89
all 27040
imp 27041 89
imp 27032 27042
* 947 394
+ 27044 809
= 27045 26812
imp 27046 89
all 27047
imp 27048 89
imp 27049 89
all 27050
imp 27051 89
* 27044 17
+ 27053 809
+ 378 811
= 27054 27055
imp 27056 89
all 27057
imp 27058 89
imp 27059 89
all 27060
imp 27061 89
imp 27052 27062
all 27063
+ 161 1491
+ 378 1493
= 27065 27066
imp 27067 89
all 27068
imp 27069 89
imp 27070 89
all 27071
imp 27072 89
imp 26846 27073
all 27074
all 27075
spec 2082 394 4018
spec 27076 2013 27077
spec 27064 142 27078
spec 27043 17 27079
mp 27023 27080 4018
subst 26986 26987 26838 27015 27081
subst 26800 161 127 4018 27082
mp 26773 26978 27083
mp 26697 26765 27084
intro 27085
mp 26700 26751 27086
intro 27087
mp 26750 4018 27088
intro 27089
gen 27090
mp 26719 26736 27091
intro 27092
dne 27093
mp 26703 4018 27094
intro 27095
gen 27096
mp 26650 26690 27097
intro 27098
dne 27099
mp 26641 4018 27100
intro 27101
gen 27102
mp 1637 4018 27103
intro 27104
dne 27105
intro 27106
intro 27107
intro 27108
gen 27109
gen 27110
gen 27111
gen 27112
mp 2104 26627 27113
intro 27114
+ 1050 3173
= 17049 27116
imp 27117 89
all 27118
imp 27119 89
imp 27120 89
all 27121
imp 27122 89
+ 13118 1012
= 17063 27124
imp 27125 89
all 27126
imp 27127 89
imp 27128 89
all 27129
imp 27130 89
* 542 378
+ 1990 27132
= 27133 27116
imp 27134 89
all 27135
imp 27136 89
spec 27129 69 4018
+ 161 22830
+ 378 22840
= 27139 27140
spec 27135 70 4018
= 27133 1
* 1783 17
* 21849 127
= 27145 1
* 1785 17
* 7441 127
= 27148 1
* 1 2595
+ 27150 2056
* 542 163
+ 1050 27152
= 1 27153
= 27153 1
+ 2056 27150
+ 15570 1
+ 1 15570
= 27157 27158
spec 15 2056 4018
spec 27159 27150 27160
+ 2056 22840
+ 15570 27152
= 27163 27157
= 27152 1
* 394 5118
* 542 5144
= 27167 1
* 1 807
* 5 2011
= 27170 59
refl 27169
law 27172
subst 27171 807 2595 11279 27173
* 5148 17
* 15430 1
* 5 3173
= 27176 27177
spec 85 394 15320
spec 27178 17 27179
* 1784 17
* 2013 127
= 27182 5157
refl 27181
law 27184
subst 27183 1784 5148 21889 27185
= 1 27182
all 15480
spec 86 394 4018
spec 27188 1 27189
spec 11268 17 27190
subst 27187 27181 27166 27191 27185
subst 27168 27181 27175 27186 27192
subst 27168 27175 27169 27180 27193
subst 27168 27169 27150 27174 27194
= 27152 3173
refl 22840
law 27197
subst 27196 70 5118 5160 27198
subst 27165 27166 27150 27195 27199
refl 27162
law 27201
subst 27164 22840 27150 27200 27202
+ 1 27152
= 27153 27204
refl 27140
law 27206
subst 27205 378 2056 15682 27207
subst 27155 27162 27156 27203 27208
subst 27155 27156 27151 27161 27209
subst 27154 27140 27151 27210 27207
* 21863 17
* 21903 127
= 27213 1
+ 27175 378
* 15430 127
+ 27216 1050
= 27217 1
+ 27150 378
* 5 11262
+ 27220 1050
+ 27220 1
= 27221 27222
refl 27219
law 27224
subst 27223 378 2056 15682 27225
+ 1 1050
= 27217 27227
= 27216 1
subst 27229 27169 27150 27174 27180
refl 27215
law 27231
subst 27228 27175 27150 27230 27232
subst 27218 27219 27151 27226 27233
* 21903 1
+ 27176 1581
= 27235 27236
* 21915 1
+ 15432 59
= 27238 27239
all 27240
spec 80 5148 4018
spec 27241 127 27242
spec 27237 17 27243
subst 27214 27215 27151 27234 27244
= 27148 5157
refl 27147
law 27247
subst 27246 1785 21863 21930 27248
subst 27149 27212 27151 27245 27249
subst 27149 27151 27140 27211 27250
= 27145 5157
refl 27144
law 27253
subst 27252 1783 1785 4018 27254
subst 27146 27147 27140 27251 27255
* 5 2595
+ 27257 2054
= 1 27145
* 21944 17
* 21946 127
= 27261 1
* 21941 17
+ 27263 161
* 8489 127
+ 27265 1990
= 27266 1
+ 27257 161
* 17 11262
+ 27269 1990
+ 27269 1
= 27270 27271
refl 27268
law 27273
subst 27272 161 2054 11255 27274
= 27266 1991
= 27265 1
* 5 807
* 17 2011
= 27279 70
refl 27278
law 27281
subst 27280 807 2595 11279 27282
= 15862 15881
spec 15293 394 15294
spec 27284 17 27285
subst 27277 27278 27257 27283 27286
refl 27264
law 27288
subst 27276 27263 27257 27287 27289
subst 27267 27268 27258 27275 27290
* 21946 1
+ 15862 1784
= 27292 27293
* 21959 1
+ 15613 59
= 27295 27296
all 27297
spec 80 21941 4018
spec 27298 142 27299
spec 27294 17 27300
subst 27262 27264 27258 27291 27301
subst 27252 1783 21944 21976 27254
subst 27146 27260 27258 27302 27303
subst 27259 27144 27258 27304 27254
+ 2054 27257
+ 11243 1
+ 1 11243
= 27307 27308
spec 15 2054 4018
spec 27309 27257 27310
+ 2054 22830
+ 11243 27132
= 27313 27307
= 27132 1
* 394 15271
* 542 2056
= 27317 1
* 1782 17
* 1327 127
= 27320 5157
refl 27319
law 27322
subst 27321 1782 21941 21972 27323
= 1 27320
* 542 70
= 14232 27326
spec 27188 5 27189
spec 27327 17 27328
subst 27325 27319 27316 27329 27323
subst 27318 27319 27263 27324 27330
subst 27318 27263 27278 27286 27331
subst 27318 27278 27257 27283 27332
= 27132 3173
refl 22830
law 27335
subst 27334 69 15271 15301 27336
subst 27315 27316 27257 27333 27337
refl 27312
law 27339
subst 27314 22830 27257 27338 27340
+ 1 27132
= 27133 27342
refl 27139
law 27344
subst 27343 161 2054 11255 27345
subst 27143 27312 27306 27341 27346
subst 27143 27306 27258 27311 27347
subst 27143 27258 27144 27305 27348
subst 27143 27144 27140 27256 27349
mp 27141 27142 27350
intro 27351
mp 27137 27138 27352
intro 27353
mp 27131 4018 27354
intro 27355
gen 27356
mp 1788 4018 27357
intro 27358
dne 27359
mp 27123 4018 27360
intro 27361
gen 27362
mp 1791 4018 27363
intro 27364
dne 27365
intro 27366
gen 27367
gen 27368
gen 27369
gen 27370
mp 2083 27115 27371
intro 27372
+ 11243 2013
+ 15570 3173
= 27374 27375
imp 27376 89
all 27377
imp 27378 89
imp 27379 89
all 27380
imp 27381 89
+ 22386 1010
+ 11236 1012
= 27383 27384
imp 27385 89
all 27386
imp 27387 89
imp 27388 89
all 27389
imp 27390 89
= 27313 27375
imp 27392 89
all 27393
imp 27394 89
spec 27389 69 4018
= 27312 27162
spec 27393 70 4018
= 27313 1
* 17 1783
* 127 21849
= 27401 1
* 17 1785
* 127 7441
= 27404 1
= 1 27163
= 27163 1
subst 27407 27156 27151 27161 27203
subst 27406 27162 27151 27408 27202
* 17 21863
* 127 21903
= 27411 1
* 17 5148
+ 27413 2056
* 127 15430
+ 27415 15570
= 27416 27158
= 27415 1
* 5118 394
spec 15319 394 15321
* 70 394
* 163 542
= 27422 11253
refl 27421
law 27424
subst 27423 70 5118 5160 27425
= 1 27422
spec 15292 394 15331
subst 27427 27421 27413 27428 27425
subst 27418 27421 27419 27426 27429
subst 27418 27419 27150 27420 27430
refl 27414
law 27432
subst 27417 27413 27150 27431 27433
* 127 21865
+ 27415 268
= 27435 27436
* 142 8
+ 1579 1581
= 27438 27439
all 27440
spec 74 17 4018
spec 27441 5148 27442
spec 27437 127 27443
subst 27412 27414 27151 27434 27444
= 27404 268
refl 27403
law 27447
subst 27446 1785 21863 21930 27448
subst 27405 27410 27151 27445 27449
subst 27405 27151 27162 27409 27450
= 27401 268
refl 27400
law 27453
subst 27452 1783 1785 4018 27454
subst 27402 27403 27162 27451 27455
= 1 27401
* 17 21944
* 127 21946
= 27459 1
* 17 21941
+ 27461 2054
* 127 8489
+ 27463 11243
= 27464 27308
= 27463 1
* 15271 394
spec 15290 394 15295
* 69 394
* 378 542
= 27470 11253
refl 27469
law 27472
subst 27471 69 15271 15301 27473
= 1 27470
spec 15307 394 15308
subst 27475 27469 27461 27476 27473
subst 27466 27469 27467 27474 27477
subst 27466 27467 27257 27468 27478
refl 27462
law 27480
subst 27465 27461 27257 27479 27481
* 127 21951
+ 27463 268
= 27483 27484
spec 27441 21941 27442
spec 27485 142 27486
subst 27460 27462 27258 27482 27487
subst 27452 1783 21944 21976 27454
subst 27402 27458 27258 27488 27489
subst 27457 27400 27258 27490 27454
subst 27399 27306 27258 27311 27341
subst 27399 27258 27400 27491 27492
subst 27399 27400 27162 27456 27493
mp 27397 27398 27494
intro 27495
mp 27395 27396 27496
intro 27497
mp 27391 4018 27498
intro 27499
gen 27500
mp 1788 4018 27501
intro 27502
dne 27503
mp 27382 4018 27504
intro 27505
gen 27506
mp 1791 4018 27507
intro 27508
dne 27509
intro 27510
gen 27511
gen 27512
gen 27513
gen 27514
mp 2069 27373 27515
intro 27516
+ 1988 1327
+ 1010 3173
+ 27519 142
= 27518 27520
imp 27521 89
all 27522
imp 27523 89
imp 27524 89
all 27525
imp 27526 89
imp 27527 89
all 27528
imp 27529 89
imp 27530 89
all 27531
imp 27532 89
imp 1678 27533
+ 15656 807
+ 1328 1784
+ 27536 142
= 27535 27537
imp 27538 89
all 27539
imp 27540 89
imp 27541 89
all 27542
imp 27543 89
imp 27544 89
all 27545
imp 27546 89
imp 27547 89
all 27548
imp 27549 89
imp 23170 27550
all 27551
spec 2036 17 4018
spec 27552 5 27553
spec 27534 1 27554
mp 1965 27555 4018
= 2084 7270
imp 27557 89
all 27558
imp 27559 89
imp 27560 89
all 27561
imp 27562 89
imp 27563 89
all 27564
imp 27565 89
imp 26650 89
= 26651 7982
imp 27568 89
all 27569
imp 27570 89
imp 27571 89
all 27572
imp 27573 89
imp 27574 89
all 27575
imp 27576 89
= 26737 7991
imp 27578 89
all 27579
imp 27580 89
imp 27581 89
all 27582
imp 27583 89
imp 27584 89
all 27585
imp 27586 89
= 542 208
imp 27588 89
all 27589
spec 367 394 4018
mp 23044 27591 4018
+ 8378 809
= 27593 8057
imp 27594 89
all 27595
imp 27596 89
imp 27597 89
all 27598
imp 27599 89
imp 27600 89
all 27601
imp 27602 89
+ 542 2054
* 808 27604
+ 27605 1328
= 27606 7991
imp 27607 89
all 27608
imp 27609 89
imp 27610 89
all 27611
imp 27612 89
+ 142 5118
spec 27601 27614 4018
+ 394 5144
* 720 27616
+ 27617 8086
= 27618 7982
imp 27619 89
all 27620
imp 27621 89
spec 27611 127 4018
* 549 27614
+ 27624 2011
+ 3314 5
* 542 27626
+ 394 27627
= 27625 27628
spec 27620 27626 4018
= 27618 1
+ 8086 2011
* 1012 17
+ 27632 27633
+ 1978 8086
* 1328 127
+ 27635 27636
= 27637 1
+ 26628 394
+ 27639 27633
+ 15656 5118
+ 27641 542
+ 27642 27636
+ 15656 17
* 1 27644
+ 542 27645
= 27643 27646
subst 2981 542 208 4018 8094
+ 15656 6456
+ 27649 542
+ 27650 27636
= 27651 1
* 1 8510
+ 8510 394
+ 5 27654
+ 27653 27655
+ 64 27656
* 208 27626
+ 394 27658
* 6 27644
+ 542 27660
= 1 27661
= 27661 1
+ 5 8510
+ 27653 27664
+ 64 27665
+ 394 27666
* 5 15649
+ 17 15649
+ 27668 27669
+ 15271 27670
+ 542 27671
= 27672 1
+ 394 27665
+ 64 27674
+ 542 27670
+ 15271 27676
+ 15271 1
= 27677 27678
= 27676 1
+ 394 27664
+ 27653 27681
+ 542 27669
+ 27668 27683
+ 27668 1
= 27684 27685
= 27683 1
+ 394 8510
+ 5 27688
+ 542 15649
+ 17 27690
= 27691 25
spec 25041 8510 25042
refl 27689
law 27694
subst 27692 27688 27654 27693 27695
+ 542 25
+ 17 11127
= 27697 27698
+ 549 8
+ 5 11132
= 27700 27701
all 27702
spec 34 394 4018
spec 27703 5 27704
spec 27699 8510 27705
subst 27687 27689 27655 27696 27706
refl 27682
law 27708
subst 27686 27681 27655 27707 27709
+ 542 27685
+ 27668 11127
= 27711 27712
spec 27703 27653 27704
spec 27713 27664 27714
subst 27680 27682 27656 27710 27715
refl 27675
law 27717
subst 27679 27674 27656 27716 27718
+ 542 27678
+ 15271 11127
= 27720 27721
spec 27703 64 27704
spec 27722 27665 27723
subst 27673 27675 27657 27719 27724
= 27661 11127
= 27660 1
* 246 27664
* 3785 27669
= 27729 1
+ 64 27653
+ 27664 27731
+ 15271 27668
+ 27669 27733
= 27734 1
+ 27653 8510
+ 64 27736
+ 5 27737
+ 27668 15649
+ 15271 27739
+ 17 27740
= 27741 1
+ 5 27736
+ 64 27743
+ 17 27739
+ 15271 27745
= 27746 27678
+ 17 27685
+ 27668 25
= 27748 27749
spec 5033 27653 5034
spec 27750 8510 27751
refl 27744
law 27753
subst 27747 27743 27665 27752 27754
+ 17 27678
+ 15271 25
= 27756 27757
spec 5033 64 5034
spec 27758 27736 27759
subst 27742 27744 27666 27755 27760
+ 8510 27731
+ 5 27762
+ 15649 27733
+ 17 27764
= 27765 25
= 27764 1
+ 8510 27653
+ 64 27768
+ 15649 27668
+ 15271 27770
= 27771 27678
+ 15649 1
+ 1 15649
= 27773 27774
spec 15 8510 4018
spec 27775 27653 27776
refl 27769
law 27778
subst 27772 27768 27736 27777 27779
+ 15649 27678
+ 15271 27773
= 27781 27782
* 142 808
+ 27784 8
+ 27784 1
+ 5 27786
= 27785 27787
all 27788
spec 34 8510 4018
spec 27789 64 27790
spec 27783 27653 27791
subst 27767 27769 27737 27780 27792
refl 27763
law 27794
subst 27766 27762 27737 27793 27795
+ 27669 1
+ 17 27773
= 27797 27798
spec 5052 8510 5053
spec 27799 27731 27800
subst 27735 27763 27738 27796 27801
subst 27735 27738 27666 27761 27802
* 51 27664
* 1 27664
+ 27804 27805
* 51 27669
* 5 27669
+ 27807 27808
= 27809 1
+ 27664 27805
+ 27669 27808
= 27812 27797
* 5 25
+ 15271 59
= 27814 27815
spec 73 5 5278
spec 27816 8510 27817
refl 27811
law 27819
subst 27813 27805 27731 27818 27820
+ 1 27808
= 27809 27822
= 27807 1
* 51 8510
+ 766 27825
* 51 15649
+ 6113 27827
= 27828 1
+ 5 27825
+ 17 27827
= 27831 25
spec 56 8510 4018
refl 27830
law 27834
subst 27832 27825 8510 27833 27835
+ 1 27827
= 27828 27837
refl 27826
law 27839
subst 27838 766 5 25764 27840
subst 27829 27830 27664 27836 27841
* 51 25
+ 6113 55
= 27843 27844
spec 21572 5 21573
spec 27845 8510 27846
subst 27824 27826 27664 27842 27847
refl 27806
law 27849
subst 27823 27804 27664 27848 27850
subst 27810 27811 27732 27821 27851
spec 5192 27664 21581
subst 27730 27806 27732 27852 27853
subst 27730 27732 27666 27803 27854
* 246 27626
* 3785 27644
= 27857 5190
= 27644 1
spec 27775 5 27776
= 27644 42
refl 27626
law 27862
subst 27861 3314 8510 15659 27863
subst 27859 21915 27664 27860 27864
refl 27856
law 27866
subst 27858 27626 27664 27865 27867
= 27660 27645
refl 27658
law 27870
subst 27869 208 246 21520 27871
subst 27727 27856 27728 27868 27872
subst 27727 27728 27666 27855 27873
refl 27659
law 27875
subst 27726 27658 27666 27874 27876
subst 27663 27667 27657 27725 27877
subst 27662 27659 27657 27878 27876
+ 64 27655
+ 27880 27653
+ 15649 542
+ 17 27882
+ 15271 27883
+ 27884 27668
= 27885 1
+ 27655 27653
+ 64 27887
+ 27883 27668
+ 15271 27889
= 27890 27678
= 27889 1
+ 27653 27654
+ 5 27893
spec 27750 27654 27751
+ 27654 27653
+ 5 27896
+ 27882 27668
+ 17 27898
= 27899 25
= 27898 1
+ 27653 394
+ 8510 27902
+ 15649 27685
+ 27668 27773
= 27904 27905
spec 27789 27653 27790
spec 27906 394 27907
+ 394 27653
+ 8510 27909
+ 542 27668
+ 15649 27911
= 27912 27773
spec 25041 27653 25042
refl 27910
law 27915
subst 27913 27909 27902 27914 27916
+ 27882 1
+ 15649 11127
= 27918 27919
+ 27784 5
+ 27921 1
= 27922 27785
all 27923
spec 23 8510 4018
spec 27924 394 27925
spec 27920 27653 27926
subst 27901 27910 27903 27917 27927
subst 27901 27903 27893 27908 27928
refl 27897
law 27930
subst 27900 27896 27893 27929 27931
+ 27883 1
+ 17 27918
= 27933 27934
spec 5052 27654 5053
spec 27935 27653 27936
subst 27892 27897 27894 27932 27937
subst 27892 27894 27656 27895 27938
refl 27888
law 27940
subst 27891 27887 27656 27939 27941
+ 27884 1
+ 15271 27933
= 27943 27944
+ 2056 5
+ 27946 1
+ 2056 8
= 27947 27948
all 27949
spec 23 64 4018
spec 27950 27655 27951
spec 27945 27653 27952
subst 27886 27888 27657 27942 27953
+ 27880 27633
+ 27884 27636
= 27956 27943
= 27636 1
* 15441 17
* 15503 127
= 27960 1
* 1 3314
* 5 15656
= 27963 59
refl 27962
law 27965
subst 27964 3314 8510 15659 27966
spec 15506 17 15507
subst 27961 27962 27653 27967 27968
= 27636 5157
refl 27633
law 27971
subst 27970 1012 15441 15512 27972
subst 27958 27959 27653 27969 27973
refl 27955
law 27975
subst 27957 27633 27653 27974 27976
+ 1 27636
= 27651 27978
+ 3314 25586
+ 27980 394
= 27650 1
+ 64 27664
+ 27983 394
+ 15271 27669
+ 27985 542
= 27986 1
+ 27664 394
+ 64 27988
+ 27669 542
+ 15271 27990
= 27991 27678
spec 27799 394 27800
refl 27989
law 27994
subst 27992 27988 27655 27993 27995
+ 27985 1
+ 15271 27797
= 27997 27998
spec 27950 27664 27951
spec 27999 394 28000
subst 27987 27989 27880 27996 28001
= 27650 25040
= 27649 1
+ 64 5
+ 8510 28005
+ 15271 17
+ 15649 28007
= 28008 1
+ 64 21915
+ 15649 17
+ 15271 28011
= 28012 27678
refl 28010
law 28014
subst 28013 21915 27664 27860 28015
spec 27783 5 27791
subst 28009 28010 27983 28016 28017
+ 8510 25586
+ 15649 6456
= 28020 27773
= 6456 1
* 246 5
* 3785 17
= 28024 1
+ 5 64
spec 4220 64 4221
+ 766 64
+ 6113 15271
+ 1 15271
= 28029 28030
refl 28028
law 28032
subst 28031 766 5 25764 28033
spec 5192 5 21581
subst 28025 28028 28026 28034 28035
subst 28025 28026 28005 28027 28036
= 6456 5118
refl 25586
law 28039
subst 28038 208 246 21520 28040
subst 28022 28023 28005 28037 28041
refl 28019
law 28043
subst 28021 25586 28005 28042 28044
+ 1 6456
= 27649 28046
refl 27980
law 28048
subst 28047 3314 8510 15659 28049
subst 28004 28019 28006 28045 28050
subst 28004 28006 27983 28018 28051
refl 27981
law 28053
subst 28003 27980 27983 28052 28054
subst 27982 27984 27880 28002 28055
+ 27981 27633
refl 28057
law 28058
subst 27979 27981 27880 28056 28059
subst 27652 27955 27881 27977 28060
subst 27652 27881 27657 27954 28061
subst 27652 27657 27659 27879 28062
subst 27647 208 542 27648 28063
= 27637 27978
refl 27634
law 28066
subst 28065 27632 27639 4018 28067
subst 27638 27640 27628 28064 28068
+ 11262 15587
+ 27653 28070
= 1 27637
+ 28070 27653
+ 15587 22402
+ 28074 27668
= 28075 1
+ 27653 15587
+ 11262 28077
+ 15587 27685
+ 15587 1
+ 27668 28080
= 28079 28081
+ 22402 8
+ 22402 1
+ 5 28084
= 28083 28085
all 28086
spec 34 11262 4018
spec 28087 27653 28088
spec 28082 15587 28089
+ 15587 27653
+ 11262 28091
+ 22402 27668
+ 15587 28093
= 28094 28080
+ 1 22402
= 28084 28096
spec 15 15587 4018
spec 28097 27653 28098
refl 28092
law 28100
subst 28095 28091 28077 28099 28101
+ 28074 1
+ 15587 28084
= 28103 28104
+ 22402 5
+ 28106 1
= 28107 28083
all 28108
spec 23 11262 4018
spec 28109 15587 28110
spec 28105 27653 28111
subst 28076 28092 28078 28102 28112
subst 28076 28078 28071 28090 28113
+ 28070 27633
+ 28074 27636
= 28116 28103
refl 28115
law 28118
subst 28117 27633 27653 27974 28119
= 27635 1
+ 15587 11262
spec 28097 11262 28098
+ 15587 2011
+ 22402 8086
= 28125 28084
refl 28124
law 28127
subst 28126 2011 11262 15596 28128
+ 1 8086
= 27635 28130
spec 15496 142 15497
refl 27632
law 28133
subst 28131 8086 15587 28132 28134
subst 28121 28124 28122 28129 28135
subst 28121 28122 28070 28123 28136
subst 28065 27632 28070 28137 28067
subst 27638 28115 28073 28120 28138
subst 27638 28073 28071 28114 28139
subst 28072 27634 28071 28140 28067
+ 28077 11262
+ 27668 22402
+ 28143 15587
= 28144 1
+ 27653 28122
+ 22402 15587
+ 27668 28147
= 28148 27685
refl 28146
law 28150
subst 28149 28122 28070 28123 28151
+ 28143 1
+ 27668 28084
= 28153 28154
* 17 27784
+ 28156 5
+ 28157 1
+ 28156 8
= 28158 28159
all 28160
spec 23 27653 4018
spec 28161 15587 28162
spec 28155 11262 28163
subst 28145 28146 28071 28152 28164
+ 28077 2011
+ 28143 8086
= 28167 28153
refl 28166
law 28169
subst 28168 2011 11262 15596 28170
= 27618 28130
= 27617 1
+ 5118 142
* 549 28174
+ 5144 394
* 720 28176
= 28177 1
* 549 5118
+ 28179 8086
* 720 5144
+ 28181 1978
= 28182 1
+ 27653 8086
+ 27668 1978
= 28185 27685
refl 28184
law 28187
subst 28186 8086 15587 28132 28188
+ 1 1978
= 28182 28190
= 28181 1
= 1 27636
spec 15453 17 15521
subst 28193 27633 28179 28194 27972
subst 28192 27633 27959 27973 28195
subst 28192 27959 27962 27968 28196
subst 28192 27962 27653 27967 28197
refl 28180
law 28199
subst 28191 28179 27653 28198 28200
subst 28183 28184 28077 28189 28201
* 720 5146
+ 28181 1330
= 28203 28204
* 808 8
+ 809 811
= 28206 28207
all 28208
spec 74 549 4018
spec 28209 5118 28210
spec 28205 142 28211
subst 28178 28180 28077 28202 28212
= 27617 1330
spec 5218 5118 5219
refl 27624
law 28216
subst 28214 27614 28174 28215 28217
subst 28173 28175 28077 28213 28218
refl 27625
law 28220
subst 28172 27624 28077 28219 28221
subst 27631 28166 28142 28171 28222
subst 27631 28142 28071 28165 28223
subst 27631 28071 27634 28141 28224
subst 27631 27634 27628 28069 28225
mp 27629 27630 28226
intro 28227
mp 27622 27623 28228
intro 28229
mp 27613 27615 28230
intro 28231
mp 27603 4018 28232
intro 28233
gen 28234
mp 27590 27592 28235
intro 28236
dne 28237
mp 27587 4018 28238
intro 28239
gen 28240
mp 2018 4018 28241
intro 28242
dne 28243
mp 27577 4018 28244
intro 28245
gen 28246
mp 2021 4018 28247
intro 28248
dne 28249
mp 27567 4018 28250
intro 28251
gen 28252
mp 2024 4018 28253
intro 28254
dne 28255
mp 27566 4018 28256
intro 28257
gen 28258
mp 2027 27556 28259
intro 28260
dne 28261
intro 28262
intro 28263
gen 28264
gen 28265
gen 28266
mp 2053 27517 28267
intro 28268
imp 26193 27534
imp 26203 27551
all 28271
= 128 542
imp 28273 89
all 28274
imp 28275 89
imp 28276 2029
all 28277
all 28278
spec 2033 17 4018
spec 28279 17 28280
spec 28272 5 28281
spec 28270 1 28282
mp 22874 28283 26230
mp 1965 28284 4018
intro 28285
gen 28286
gen 28287
gen 28288
mp 2037 28269 28289
intro 28290
imp 22985 2029
all 28292
all 28293
all 28294
imp 2033 28295
all 28296
= 128 0
imp 28298 89
all 28299
imp 28300 89
imp 28301 2029
all 28302
all 28303
all 28304
ind 2033
* 394 0
+ 28307 161
+ 1782 1581
+ 28309 127
= 28308 28310
imp 28311 89
all 28312
imp 28313 89
imp 28314 89
all 28315
imp 28316 89
imp 28317 89
all 28318
imp 28319 89
spec 2026 0 4018
* 142 0
+ 28322 16439
+ 1579 268
+ 28324 17
= 28323 28325
imp 28326 89
all 28327
imp 28328 89
imp 28329 89
all 28330
imp 28331 89
spec 28318 51 4018
+ 25568 8491
+ 25568 70
+ 28335 5
= 28334 28336
imp 28337 89
all 28338
imp 28339 89
spec 28330 0 4018
+ 23300 5268
+ 23300 23308
+ 28343 1
= 28342 28344
spec 28338 0 4018
+ 25568 23300
+ 28347 1
= 28334 28348
imp 527 22928
all 28350
imp 28351 89
imp 22927 28352
imp 28353 89
imp 28354 89
imp 1660 28355
imp 28356 89
imp 2585 25316
all 28358
imp 28359 89
imp 1656 28360
imp 28361 89
imp 28362 89
imp 4244 28363
imp 28364 89
imp 23011 119
imp 28365 28366
all 28367
= 70 542
imp 28369 89
all 28370
imp 28371 89
imp 9208 1661
all 28373
imp 28374 89
imp 1660 28375
imp 28376 89
imp 28377 89
imp 28372 28378
imp 28379 89
imp 9208 1670
all 28381
imp 28382 89
imp 446 28383
imp 28384 89
imp 28385 89
imp 2585 28386
imp 28387 89
imp 28388 119
imp 28380 28389
all 28390
all 28391
spec 1683 17 4018
spec 28392 5 28393
spec 28368 1 28394
spec 1680 5 28395
mp 1965 28396 4018
= 268 127
imp 28398 89
all 28399
imp 28400 89
imp 527 527
imp 298 28402
all 28403
imp 28404 89
imp 28401 28405
imp 28406 89
imp 28407 89
imp 1759 28408
imp 28409 89
spec 1688 17 4018
mp 28301 28411 4018
subst 1359 17 0 28412 5585
spec 1698 5 4018
subst 28410 0 17 28413 28414
mp 28357 28397 28415
subst 755 1 5 28416 5438
= 28334 1
+ 28343 5
+ 28347 17
= 1 28420
= 28420 1
spec 3 5 4018
= 28420 42
= 28347 1
+ 0 0
add0 0
law 28427
+ 0 23308
+ 0 23300
= 28430 2
refl 28429
law 28432
subst 28431 23308 0 25989 28433
+ 1 23300
= 28347 28435
mul0 17
law 28437
refl 28343
law 28439
subst 28436 23300 0 28438 28440
subst 28425 28429 28426 28434 28441
subst 28425 28426 0 28428 28442
refl 28419
law 28444
subst 28424 28343 0 28443 28445
subst 28422 21773 5 28423 28446
subst 28421 28419 5 28447 28445
+ 0 5268
+ 0 8491
= 28450 2
refl 28449
law 28452
subst 28451 5268 5 25946 28453
+ 1 8491
= 28334 28455
refl 28342
law 28457
subst 28456 23300 0 28438 28458
subst 28418 28449 21773 28454 28459
subst 28418 21773 5 28423 28460
subst 28418 5 28419 28448 28461
subst 28349 5 1 28417 28462
mp 28345 28346 28463
intro 28464
mp 28340 28341 28465
intro 28466
mp 28332 28333 28467
intro 28468
mp 28320 28321 28469
intro 28470
intro 28471
intro 28472
gen 28473
gen 28474
gen 28475
mp 28305 28306 28476
imp 2524 843
+ 1581 5
= 28479 127
imp 28480 89
all 28481
imp 28482 89
imp 28483 89
imp 1877 28484
imp 28485 89
imp 389 28486
imp 28487 89
imp 28478 28488
imp 28489 89
imp 28490 89
all 28491
imp 1733 1359
= 1735 142
imp 28494 89
all 28495
imp 28496 89
imp 28497 89
imp 409 28498
imp 28499 89
imp 255 28500
imp 28501 89
imp 28493 28502
imp 28503 89
imp 28504 89
all 28505
imp 28506 89
spec 1750 5 4018
spec 28507 17 28508
+ 27519 394
= 27518 28510
imp 28511 89
all 28512
imp 28513 89
imp 28514 89
all 28515
imp 28516 89
imp 28517 89
all 28518
imp 28519 89
imp 28520 89
all 28521
imp 28522 89
+ 15656 3314
+ 1328 1012
+ 28525 542
= 28524 28526
imp 28527 89
all 28528
imp 28529 89
imp 28530 89
all 28531
imp 28532 89
imp 28533 89
all 28534
imp 28535 89
imp 28536 89
all 28537
imp 28538 89
imp 541 28481
imp 28540 89
+ 1990 1981
+ 1782 1330
+ 28543 542
= 28542 28544
imp 28545 89
all 28546
imp 28547 89
imp 28548 89
all 28549
imp 28550 89
imp 28551 89
all 28552
imp 28553 89
imp 28554 89
all 28555
imp 446 22321
all 28557
imp 28558 89
imp 2577 28559
imp 28560 89
imp 28561 89
imp 272 28562
imp 28563 89
= 128 549
imp 28565 89
all 28566
imp 28567 89
imp 527 23057
all 28569
imp 28570 89
imp 2585 28571
imp 28572 89
imp 28573 89
imp 446 28574
imp 28575 89
+ 2011 7616
+ 2013 811
+ 28578 142
= 28577 28579
imp 28580 89
all 28581
imp 28582 89
imp 28583 89
all 28584
imp 28585 89
imp 28586 89
all 28587
imp 28588 89
imp 28589 89
all 28590
imp 28591 89
imp 28576 28592
imp 28568 28593
= 143 720
imp 28595 89
all 28596
imp 28597 89
+ 1988 807
+ 1010 1784
+ 28600 142
= 28599 28601
imp 28602 89
all 28603
imp 28604 89
imp 28605 89
all 28606
imp 28607 89
imp 28608 89
all 28609
imp 28610 89
imp 28611 89
all 28612
imp 28613 89
imp 22882 28614
imp 28598 28615
all 28616
= 128 808
imp 28618 89
all 28619
imp 28620 89
imp 28621 2029
all 28622
all 28623
spec 28624 5 4018
spec 28617 142 28625
spec 28594 17 28626
spec 6447 394 6448
= 4392 1069
imp 28629 89
all 28630
imp 28631 89
imp 17618 6198
imp 10701 28633
spec 7200 142 7201
spec 28634 593 28635
mp 541 28636 4018
mp 28632 28637 4018
mp 1387 28628 28638
mp 22977 28627 28639
+ 142 1012
= 22043 28641
imp 28642 89
all 28643
imp 28644 89
imp 28645 89
all 28646
imp 28647 89
imp 2585 23057
all 28649
imp 28650 89
imp 2585 28651
imp 28652 89
imp 28653 89
imp 398 28654
imp 28655 89
imp 28656 28576
imp 28648 28657
+ 549 1328
= 28659 9122
imp 28660 89
all 28661
imp 28662 89
imp 28663 89
all 28664
imp 28665 89
imp 9208 23095
all 28667
imp 28668 89
imp 9208 28669
imp 28670 89
imp 28671 89
imp 2585 28672
imp 28673 89
imp 28674 23103
imp 28666 28675
all 28676
imp 3253 298
imp 527 28678
all 28679
imp 28680 89
imp 9293 28681
imp 28682 89
imp 28683 89
imp 446 28684
imp 28685 89
imp 446 28678
all 28687
imp 28688 89
imp 9293 28689
imp 28690 89
imp 28691 89
imp 298 28692
imp 28693 89
imp 28686 28694
imp 26902 28695
all 28696
all 28697
spec 1871 142 4018
spec 28698 127 28699
spec 28677 5 28700
spec 28658 17 28701
= 9076 7442
imp 28703 89
all 28704
imp 28705 89
imp 28706 89
all 28707
imp 28708 89
= 9730 9103
imp 28710 89
all 28711
imp 28712 89
imp 28713 89
all 28714
imp 28715 89
= 9277 28641
imp 28717 89
all 28718
imp 28719 89
imp 28720 89
all 28721
imp 28722 89
imp 28716 28723
imp 9138 9361
all 28725
spec 1835 142 4018
spec 28726 5 28727
spec 28724 127 28728
imp 4113 17011
+ 1784 17
= 28731 142
imp 28732 89
all 28733
imp 28734 89
imp 28735 89
imp 541 28736
imp 28737 89
imp 4315 28738
imp 28739 89
imp 28730 28740
imp 28741 89
imp 22572 3102
= 26706 394
imp 28744 89
all 28745
imp 28746 89
imp 28747 89
imp 913 28748
imp 28749 89
imp 23044 28750
imp 28751 89
imp 28743 28752
imp 28753 89
= 9277 7982
imp 28755 89
all 28756
imp 28757 89
imp 28758 89
all 28759
imp 28760 89
imp 28754 28761
imp 1733 2758
= 1735 542
imp 28764 89
all 28765
imp 28766 89
imp 28767 89
imp 409 28768
imp 28769 89
imp 255 28770
imp 28771 89
imp 28763 28772
imp 28773 89
+ 549 268
= 1770 28775
imp 28776 89
all 28777
imp 28778 89
imp 28779 89
all 28780
imp 28781 89
imp 28774 28782
all 28783
spec 1955 127 4018
spec 28784 142 28785
spec 28762 5 28786
mp 28742 28787 4018
mp 28709 28729 28788
mp 21738 28702 28789
imp 23073 28656
imp 26671 23103
all 28792
spec 1976 142 4018
spec 28793 127 28794
spec 28791 17 28795
mp 2594 28796 4018
mp 22329 28790 28797
mp 28564 28640 28798
+ 26782 1981
+ 809 1330
+ 28801 549
= 28800 28802
imp 28803 89
all 28804
imp 28805 89
imp 28806 89
all 28807
imp 28808 89
imp 28809 89
all 28810
imp 28811 89
imp 28812 89
all 28813
imp 28814 89
+ 16230 7616
+ 1491 811
+ 28817 720
= 28816 28818
imp 28819 89
all 28820
imp 28821 89
imp 28822 89
all 28823
imp 28824 89
imp 28825 89
all 28826
imp 28827 89
imp 28828 89
all 28829
imp 28830 89
* 914 127
+ 28832 8378
+ 1109 1493
+ 28834 808
= 28833 28835
imp 28836 89
all 28837
imp 28838 89
imp 28839 89
all 28840
imp 28841 89
imp 28842 89
all 28843
imp 28844 89
imp 28845 89
all 28846
imp 28847 89
* 929 127
+ 28849 12152
+ 930 1111
+ 28851 947
= 28850 28852
imp 28853 89
all 28854
imp 28855 89
imp 28856 89
all 28857
imp 28858 89
imp 28859 89
all 28860
imp 28861 89
imp 28862 89
all 28863
imp 28864 89
+ 394 8086
* 914 28866
+ 28867 8378
= 28868 28835
imp 28869 89
all 28870
imp 28871 89
imp 28872 89
all 28873
imp 28874 89
imp 28875 89
all 28876
imp 28877 89
spec 28863 1824 4018
+ 142 2011
* 947 28880
* 808 394
+ 28881 28882
= 28883 28818
imp 28884 89
all 28885
imp 28886 89
imp 28887 89
all 28888
imp 28889 89
spec 28876 127 4018
+ 127 807
* 808 28892
+ 28893 13519
+ 5 13118
* 808 28895
+ 28896 1330
+ 28897 549
= 28894 28898
imp 28899 89
all 28900
imp 28901 89
spec 28888 27227 4018
* 720 1824
+ 28904 1988
* 720 27227
+ 28906 1010
+ 28907 542
= 28905 28908
spec 28900 5 4018
+ 13519 394
= 28911 549
+ 28882 542
= 28913 720
+ 12595 26782
+ 1327 811
+ 28916 549
= 28915 28917
+ 1 13118
* 808 28919
+ 28920 1981
+ 28921 549
= 28894 28922
imp 28918 28923
imp 28914 28924
* 947 542
+ 28926 549
= 28927 808
+ 12598 26810
+ 1010 1493
+ 28930 720
= 28929 28931
* 947 7441
+ 28933 28882
+ 1 13122
* 947 28935
+ 28936 809
+ 28937 720
= 28934 28938
imp 28932 28939
imp 28928 28940
all 28941
* 914 549
+ 28943 720
= 28944 947
+ 12831 12152
+ 1328 1111
+ 28947 808
= 28946 28948
* 914 9277
+ 28950 28926
+ 1 13111
* 914 28952
+ 28953 1491
+ 28954 808
= 28951 28955
imp 28949 28956
imp 28945 28957
all 28958
all 28959
* 929 720
+ 28961 808
= 28962 914
+ 26782 12279
+ 809 932
+ 28965 947
= 28964 28966
* 929 9354
+ 28968 28832
+ 1 15656
* 929 28970
+ 28971 1109
+ 28972 947
= 28969 28973
imp 28967 28974
imp 28963 28975
all 28976
all 28977
all 28978
* 1242 808
+ 28980 142
= 28981 929
+ 1050 20514
+ 1579 1245
+ 28984 914
= 28983 28985
* 1242 9794
+ 28987 28849
+ 1 26782
* 1242 28989
+ 28990 930
+ 28991 914
= 28988 28992
imp 28986 28993
imp 28982 28994
all 28995
all 28996
all 28997
all 28998
* 3421 394
+ 29000 142
= 29001 1242
* 3421 17
+ 1050 29003
+ 1579 7383
+ 29005 929
= 29004 29006
* 3421 1986
* 1242 127
+ 29008 29009
* 3421 1991
+ 29011 1243
+ 29012 929
= 29010 29013
imp 29007 29014
imp 29002 29015
all 29016
all 29017
all 29018
all 29019
all 29020
* 3436 394
+ 29022 142
= 29023 3421
+ 1050 14252
+ 1579 3439
+ 29026 542
= 29025 29027
* 3436 1986
* 3421 127
+ 29029 29030
* 3436 1991
+ 29032 7381
+ 29033 542
= 29031 29034
imp 29028 29035
imp 29024 29036
all 29037
all 29038
all 29039
all 29040
all 29041
all 29042
* 7689 394
+ 29044 142
= 29045 549
+ 1050 14418
+ 1579 7692
+ 29048 542
= 29047 29049
* 7689 1986
+ 29051 1988
* 7689 1991
+ 29053 1010
+ 29054 542
= 29052 29055
imp 29050 29056
imp 29046 29057
all 29058
all 29059
all 29060
all 29061
all 29062
all 29063
all 29064
spec 2005 720 4018
spec 29065 549 29066
spec 29043 542 29067
spec 29021 142 29068
spec 28999 394 29069
spec 28979 127 29070
spec 28960 17 29071
spec 28942 5 29072
spec 28925 1 29073
mp 28912 29074 4018
mp 28545 29075 4018
mp 28909 28910 29076
intro 29077
mp 28902 28903 29078
intro 29079
mp 28890 28891 29080
intro 29081
mp 28878 28879 29082
intro 29083
mp 28865 4018 29084
intro 29085
gen 29086
mp 28547 4018 29087
intro 29088
dne 29089
mp 28848 4018 29090
intro 29091
gen 29092
mp 28550 4018 29093
intro 29094
dne 29095
mp 28831 4018 29096
intro 29097
gen 29098
mp 28553 4018 29099
intro 29100
dne 29101
mp 28815 4018 29102
intro 29103
gen 29104
mp 28556 28799 29105
intro 29106
dne 29107
intro 29108
mp 541 4018 4018
mp 28480 29110 4018
intro 29111
mp 28541 29109 29112
mp 28539 4018 29113
intro 29114
gen 29115
mp 28482 4018 29116
intro 29117
dne 29118
intro 29119
mp 28483 4018 4018
intro 29121
intro 29122
mp 28485 4018 29123
intro 29124
dne 29125
mp 28483 29120 29126
intro 29127
mp 28485 4018 11404
intro 29129
dne 29130
mp 1877 29128 29131
intro 29132
mp 28487 4018 4018
intro 29134
intro 29135
mp 28489 4018 29136
intro 29137
dne 29138
mp 2524 4018 4192
intro 29140
mp 4184 4191 29141
mp 389 29139 29142
mp 28486 29133 29143
mp 28523 4018 29144
intro 29145
gen 29146
mp 28492 28509 29147
intro 29148
dne 29149
mp 2028 4018 29150
intro 29151
subst 1359 17 0 4018 5585
subst 28410 0 17 29153 28414
mp 28357 28397 29154
subst 755 1 5 29155 5438
subst 28349 5 1 29156 28462
mp 28345 28346 29157
intro 29158
mp 28340 28341 29159
intro 29160
mp 28332 28333 29161
intro 29162
mp 28320 28321 29163
intro 29164
mp 2028 4018 29165
intro 29166
mp 2568 29152 29167
intro 29168
dne 29169
intro 29170
intro 29171
gen 29172
gen 29173
gen 29174
intro 29175
gen 29176
mp 28297 28477 29177
mp 2034 28291 29178
intro 29179
+ 127 1327
* 808 29181
+ 29182 5119
+ 5 12595
* 808 29184
+ 29185 5118
+ 29186 549
= 29183 29187
+ 11307 394
= 1 29189
refl 1979
law 29191
subst 29190 1979 549 4018 29192
refl 549
law 29194
subst 2921 549 1979 29193 29195
* 29189 142
+ 29182 29197
= 29198 1
* 1978 150
+ 1982 29200
* 1979 5
+ 1992 29202
+ 29203 542
+ 13118 26782
* 11307 148
+ 29205 29206
= 29207 1
+ 1984 29200
+ 810 549
+ 29210 29206
= 29211 1
* 5 22402
* 127 22402
+ 29214 542
+ 29213 29215
+ 15390 29216
+ 15439 29217
* 29189 17
+ 29185 29219
+ 29220 549
= 1 29221
= 29221 1
+ 29213 29214
+ 15390 29224
+ 15439 29225
+ 29226 542
* 5 808
* 542 808
* 17 29229
* 142 29229
+ 29230 29231
+ 2595 29232
+ 29228 29233
+ 29234 549
= 29235 1
+ 29225 542
+ 15439 29237
+ 29233 549
+ 29228 29239
+ 29228 1
= 29240 29241
= 29239 1
+ 29224 542
+ 15390 29244
+ 29232 549
+ 2595 29246
+ 2595 1
= 29247 29248
+ 29232 1
+ 29231 1
+ 29230 29251
= 29250 29252
* 549 947
* 127 29254
+ 29255 5
+ 29256 1
+ 29255 8
= 29257 29258
all 29259
spec 23 29213 4018
spec 29260 29214 29261
spec 29253 542 29262
refl 29245
law 29264
subst 29249 29244 29216 29263 29265
+ 29233 1
+ 2595 29250
= 29267 29268
+ 11262 5
+ 29270 1
+ 11262 8
= 29271 29272
all 29273
spec 23 15390 4018
spec 29274 29224 29275
spec 29269 542 29276
subst 29243 29245 29217 29266 29277
refl 29238
law 29279
subst 29242 29237 29217 29278 29280
+ 29234 1
+ 29228 29267
= 29282 29283
* 17 947
+ 29285 5
+ 29286 1
+ 29285 8
= 29287 29288
all 29289
spec 23 15439 4018
spec 29290 29225 29291
spec 29284 542 29292
subst 29236 29238 29218 29281 29293
+ 1 549
= 29221 29295
= 29220 1
+ 15439 29214
+ 15390 29213
+ 29298 29299
+ 29228 29231
+ 2595 29230
+ 29301 29302
= 29303 1
+ 29214 29299
+ 15439 29305
+ 29231 29302
+ 29228 29307
= 29308 29241
= 29307 1
+ 29214 29213
+ 15390 29311
+ 29231 29230
+ 2595 29313
= 29314 29248
+ 1 29231
= 29251 29316
spec 15 29214 4018
spec 29317 29213 29318
refl 29312
law 29320
subst 29315 29311 29224 29319 29321
+ 29231 29248
+ 2595 29251
= 29323 29324
* 394 29254
+ 29326 8
+ 29326 1
+ 5 29328
= 29327 29329
all 29330
spec 34 29214 4018
spec 29331 15390 29332
spec 29325 29213 29333
subst 29310 29312 29225 29322 29334
refl 29306
law 29336
subst 29309 29305 29225 29335 29337
+ 29301 1
+ 29228 29251
= 29339 29340
spec 29290 29214 29291
spec 29341 29299 29342
subst 29304 29306 29226 29338 29343
+ 29298 29202
+ 29301 29219
= 29346 29339
= 29219 1
+ 142 22402
* 29349 5
+ 394 29229
* 29351 17
= 29352 1
* 22402 5
+ 1579 29354
* 29229 17
+ 807 29356
= 29357 1
+ 15390 29354
+ 2595 29356
= 29360 29248
= 29356 1
* 394 15503
* 542 16523
= 29364 1
* 21941 720
spec 27284 720 27285
* 1782 720
* 1327 808
* 1 808
= 29369 29370
refl 29368
law 29372
subst 29371 1782 21941 21972 29373
= 1 29369
spec 27327 720 27328
subst 29375 29368 29363 29376 29373
subst 29365 29368 29366 29374 29377
subst 29365 29366 29213 29367 29378
* 394 1328
* 542 7616
= 29381 3173
= 811 29370
spec 66 720 4018
spec 29383 5 29384
refl 29380
law 29386
subst 29382 1328 15503 29385 29387
* 29229 1
* 542 811
= 29389 29390
spec 27188 720 27189
spec 29391 5 29392
subst 29362 29380 29363 29388 29393
subst 29362 29363 29213 29379 29394
refl 29359
law 29396
subst 29361 29354 29213 29395 29397
+ 1 29356
= 29357 29399
refl 29355
law 29401
subst 29400 1579 15390 22697 29402
subst 29358 29359 29299 29398 29403
* 29351 1
+ 1784 29389
= 29405 29406
+ 542 5
* 29408 1
+ 3173 59
= 29409 29410
all 29411
spec 80 142 4018
spec 29412 22402 29413
spec 29407 5 29414
subst 29353 29355 29299 29404 29415
= 29219 5118
= 29189 1
+ 22402 142
+ 29229 1
+ 1 29229
= 29420 29421
spec 15 22402 4018
spec 29422 142 29423
= 29189 5217
spec 29383 394 29384
subst 29425 1978 22402 29426 29192
subst 29418 29419 29349 29424 29427
refl 29202
law 29429
subst 29417 1979 29349 29428 29430
subst 29348 29350 29299 29416 29431
refl 29345
law 29433
subst 29347 29202 29299 29432 29434
+ 1 29219
= 29220 29436
= 29185 1
* 720 27308
+ 5 22386
* 808 29440
= 29441 1
* 720 11243
+ 1330 29443
* 808 22386
+ 809 29445
= 29446 1
+ 15439 29443
+ 29228 29445
= 29449 29241
= 29445 1
* 127 1978
* 142 11307
= 29453 1581
refl 29452
law 29455
subst 29454 1978 22402 29426 29456
* 15649 394
* 27784 1
* 142 811
= 29459 29460
spec 15379 720 15380
spec 29461 394 29462
* 15656 394
* 27024 542
= 29465 11253
spec 29383 127 29384
refl 29464
law 29468
subst 29466 15656 15649 29467 29469
= 1 29465
* 27024 1
* 808 1581
= 29472 29473
* 947 59
= 13974 29475
all 29476
spec 86 720 4018
spec 29477 127 29478
spec 29474 394 29479
subst 29471 29464 29443 29480 29469
subst 29451 29464 29458 29470 29481
subst 29451 29458 29452 29463 29482
subst 29451 29452 29214 29457 29483
refl 29448
law 29485
subst 29450 29443 29214 29484 29486
+ 1 29445
= 29446 29488
spec 29383 1 29384
refl 29444
law 29491
subst 29489 1330 15439 29490 29492
subst 29447 29448 29298 29487 29493
* 947 8
+ 1491 1493
= 29495 29496
all 29497
spec 74 720 4018
spec 29498 1 29499
spec 28208 11243 29500
subst 29442 29444 29298 29494 29501
= 29185 811
= 29184 8
spec 11277 127 11278
refl 1991
law 29506
subst 29504 1990 11243 29505 29507
refl 1992
law 29509
subst 29503 1991 27308 29508 29510
subst 29438 29439 29298 29502 29511
refl 29203
law 29513
subst 29437 1992 29298 29512 29514
subst 29297 29345 29300 29435 29515
subst 29297 29300 29226 29344 29516
refl 29204
law 29518
subst 29296 29203 29226 29517 29519
subst 29223 29227 29218 29294 29520
subst 29222 29204 29218 29521 29519
+ 15390 542
+ 15439 29523
+ 29524 29224
+ 2595 549
+ 29228 29526
+ 29527 29232
= 29528 1
+ 29523 29224
+ 15439 29530
+ 29526 29232
+ 29228 29532
= 29533 29241
= 29532 1
+ 542 29224
+ 15390 29536
+ 549 29232
+ 2595 29538
= 29539 29248
= 29538 1
+ 542 29214
+ 29213 29542
+ 549 29231
+ 29230 29544
+ 29230 1
= 29545 29546
= 11132 29295
spec 15 542 4018
spec 29548 29214 29549
refl 29543
law 29551
subst 29547 29542 29215 29550 29552
+ 549 29546
+ 29230 11132
= 29554 29555
+ 720 8
+ 5 8613
= 29557 29558
all 29559
spec 34 542 4018
spec 29560 29213 29561
spec 29556 29214 29562
subst 29541 29543 29216 29553 29563
refl 29537
law 29565
subst 29540 29536 29216 29564 29566
+ 29526 1
+ 2595 11132
= 29568 29569
spec 29274 542 29275
spec 29570 29224 29571
subst 29535 29537 29217 29567 29572
refl 29531
law 29574
subst 29534 29530 29217 29573 29575
+ 29527 1
+ 29228 29568
= 29577 29578
spec 29290 29523 29291
spec 29579 29224 29580
subst 29529 29531 29218 29576 29581
+ 29524 29200
+ 29527 29206
= 29584 29577
= 29206 1
* 22402 2191
* 29229 2143
= 29588 1
* 22402 127
+ 29354 29590
* 29229 142
+ 29356 29592
= 29593 1
+ 29213 29590
+ 29230 29592
= 29596 29546
= 29592 1
* 394 15649
* 542 27784
= 29600 1
* 11243 720
* 22386 1
* 142 3173
= 29603 29604
spec 15379 394 15380
spec 29605 720 29606
* 1990 720
* 12595 808
= 29609 29370
refl 29608
law 29611
subst 29610 1990 11243 29505 29612
= 1 29609
* 12595 1
* 542 1581
= 29615 29616
spec 27188 127 27189
spec 29617 720 29618
subst 29614 29608 29599 29619 29612
subst 29601 29608 29602 29613 29620
subst 29601 29602 29214 29607 29621
* 394 15656
* 542 27024
= 29624 3173
refl 29623
law 29626
subst 29625 15656 15649 29467 29627
spec 29391 127 29392
subst 29598 29623 29599 29628 29629
subst 29598 29599 29214 29622 29630
refl 29595
law 29632
subst 29597 29590 29214 29631 29633
+ 1 29592
= 29593 29635
refl 29591
law 29637
subst 29636 29354 29213 29395 29638
subst 29594 29595 29224 29634 29639
* 29229 25
+ 29356 29389
= 29641 29642
* 29254 8
* 29254 5
* 29254 1
+ 29645 29646
= 29644 29647
all 29648
spec 74 22402 4018
spec 29649 5 29650
spec 29643 127 29651
subst 29589 29591 29224 29640 29652
* 22402 150
* 29229 148
= 29655 29389
refl 29654
law 29657
subst 29656 150 2191 5077 29658
* 1 148
= 29206 29660
refl 29200
law 29662
subst 29661 1978 22402 29426 29663
subst 29586 29654 29587 29659 29664
subst 29586 29587 29224 29653 29665
refl 29583
law 29667
subst 29585 29200 29224 29666 29668
+ 1 29206
= 29211 29670
= 29210 1
+ 15439 15390
+ 29673 542
+ 29228 2595
+ 29675 1
+ 29228 29248
= 29676 29677
spec 29290 15390 29291
spec 29678 542 29679
= 29210 29295
= 810 1
+ 15390 15439
+ 1 2595
= 29248 29684
spec 15 15390 4018
spec 29685 15439 29686
+ 15390 1330
+ 2595 809
= 29689 29248
refl 29688
law 29691
subst 29690 1330 15439 29490 29692
+ 1 809
= 810 29694
refl 1983
law 29696
subst 29695 1579 15390 22697 29697
subst 29682 29688 29683 29693 29698
subst 29682 29683 29673 29687 29699
refl 1984
law 29701
subst 29681 1983 29673 29700 29702
subst 29672 29674 29524 29680 29703
refl 29209
law 29705
subst 29671 1984 29524 29704 29706
subst 29212 29583 29525 29669 29707
subst 29212 29525 29218 29582 29708
subst 29212 29218 29204 29522 29709
= 29207 29670
refl 29201
law 29712
subst 29711 1982 1984 4018 29713
subst 29208 29209 29204 29710 29714
+ 15570 29214
+ 15420 29716
+ 29213 29717
= 1 29207
+ 15420 15570
+ 29720 29224
* 127 808
+ 29722 11236
+ 29723 29232
= 29724 1
+ 29213 29716
+ 15420 29726
+ 29722 29546
+ 29722 1
+ 29230 29729
= 29728 29730
* 142 947
+ 29732 8
+ 29732 1
+ 5 29734
= 29733 29735
all 29736
spec 34 15420 4018
spec 29737 29213 29738
spec 29731 29716 29739
+ 15570 29224
+ 15420 29741
+ 11236 29232
+ 29722 29743
= 29744 29729
+ 11236 29546
+ 11236 1
+ 29230 29747
= 29746 29748
+ 22518 8
+ 22518 1
+ 5 29751
= 29750 29752
all 29753
spec 34 15570 4018
spec 29754 29213 29755
spec 29749 29214 29756
refl 29742
law 29758
subst 29745 29741 29726 29757 29759
+ 29723 1
+ 29722 29747
= 29761 29762
+ 29732 5
+ 29764 1
= 29765 29733
all 29766
spec 23 15420 4018
spec 29767 15570 29768
spec 29763 29224 29769
subst 29725 29742 29727 29760 29770
subst 29725 29727 29718 29740 29771
+ 29720 29200
+ 29723 29206
= 29774 29761
refl 29773
law 29776
subst 29775 29200 29224 29666 29777
= 29205 1
+ 15570 15420
+ 1 11236
= 29747 29781
spec 15 15570 4018
spec 29782 15420 29783
+ 15570 1981
+ 11236 26782
= 29786 29747
spec 29383 17 29384
refl 29785
law 29789
subst 29787 1981 15420 29788 29790
= 29205 28989
refl 1982
law 29793
subst 29792 1050 15570 22709 29794
subst 29779 29785 29780 29791 29795
subst 29779 29780 29720 29784 29796
subst 29711 1982 29720 29797 29713
subst 29208 29773 29721 29778 29798
subst 29208 29721 29718 29772 29799
subst 29719 29201 29718 29800 29713
+ 29213 15420
+ 29802 29716
+ 29230 29722
+ 29804 1
= 29805 29730
spec 29260 15420 29261
spec 29806 29716 29807
* 1979 127
+ 29802 29809
+ 29804 29197
= 29811 29805
= 29197 1
* 29349 127
* 29351 142
= 29815 1
+ 1050 29590
+ 13118 29592
= 29818 1
+ 15570 29590
+ 11236 29592
= 29821 29747
refl 29820
law 29823
subst 29822 29590 29214 29631 29824
= 29818 29635
refl 29817
law 29827
subst 29826 1050 15570 22709 29828
subst 29819 29820 29716 29825 29829
spec 29407 127 29414
subst 29816 29817 29716 29830 29831
= 29197 5119
refl 29809
law 29834
subst 29833 1979 29349 29428 29835
subst 29813 29814 29716 29832 29836
refl 29810
law 29838
subst 29812 29809 29716 29837 29839
+ 1 29197
= 29198 29841
= 29182 1
+ 21941 17
* 720 29844
+ 8489 127
* 808 29846
= 29847 1
* 720 21941
+ 29849 1981
* 808 8489
+ 29851 26782
= 29852 1
+ 29213 1981
+ 29230 26782
= 29855 29546
refl 29854
law 29857
subst 29856 1981 15420 29788 29858
= 29852 28989
= 29851 1
* 5 1978
= 11317 70
refl 29862
law 29864
subst 29863 1978 22402 29426 29865
* 15503 394
* 16523 1
* 17 811
= 29868 29869
spec 15293 720 15294
spec 29870 394 29871
* 1328 394
* 7616 542
= 29874 11253
refl 29873
law 29876
subst 29875 1328 15503 29385 29877
= 1 29874
* 7616 1
* 808 70
= 29880 29881
spec 29477 5 29478
spec 29882 394 29883
subst 29879 29873 29849 29884 29877
subst 29861 29873 29867 29878 29885
subst 29861 29867 29862 29872 29886
subst 29861 29862 29213 29866 29887
refl 29850
law 29889
subst 29860 29849 29213 29888 29890
subst 29853 29854 29802 29859 29891
* 808 21951
+ 29851 811
= 29893 29894
spec 29498 21941 29499
spec 29895 17 29896
subst 29848 29850 29802 29892 29897
= 29182 811
= 29181 1
+ 17 21941
spec 4140 21941 4141
= 29181 128
refl 1986
law 29904
subst 29903 1782 21941 21972 29905
subst 29900 29901 29844 29902 29906
refl 1987
law 29908
subst 29899 1986 29844 29907 29909
subst 29843 29845 29802 29898 29910
+ 1987 29809
refl 29912
law 29913
subst 29842 1987 29802 29911 29914
subst 29199 29810 29803 29840 29915
subst 29199 29803 29718 29808 29916
subst 29199 29718 29201 29801 29917
subst 29199 29201 29204 29715 29918
subst 29188 1979 549 29196 29919
intro 29920
intro 29921
gen 29922
gen 29923
gen 29924
gen 29925
gen 29926
gen 29927
gen 29928
gen 29929
gen 29930
mp 2006 29180 29931
intro 29932
mp 1962 4018 4018
intro 29934
intro 29935
mp 1964 4018 29936
intro 29937
dne 29938
mp 298 4018 4018
intro 29940
intro 29941
mp 1961 29939 29942
intro 29943
dne 29944
mp 298 4018 29945
mp 446 4018 4018
intro 29947
intro 29948
mp 1964 4018 29949
intro 29950
dne 29951
mp 446 4018 29952
mp 1666 4018 4018
intro 29954
intro 29955
mp 1668 4018 29956
intro 29957
dne 29958
mp 1663 4018 4018
intro 29960
intro 29961
mp 1665 29959 29962
intro 29963
dne 29964
spec 1662 1 29965
mp 527 29966 4018
mp 446 29967 4018
intro 29968
intro 29969
gen 29970
mp 1967 29953 29971
intro 29972
mp 1970 29946 29973
intro 29974
intro 29975
gen 29976
gen 29977
gen 29978
mp 1977 29933 29979
intro 29980
imp 1714 206
+ 163 1
= 29983 142
imp 29984 89
imp 1877 29985
imp 29986 89
imp 29987 89
all 29988
imp 29989 89
imp 523 29990
imp 29991 89
imp 29982 29992
imp 29993 89
imp 29994 89
all 29995
= 1700 394
imp 29997 89
imp 453 29998
imp 29999 89
imp 30000 89
all 30001
imp 30002 89
imp 255 30003
imp 30004 89
imp 1895 30005
imp 30006 89
imp 30007 89
all 30008
imp 30009 89
spec 1903 17 4018
spec 30010 5 30011
+ 394 1581
= 1815 30013
imp 30014 89
all 30015
imp 30016 89
imp 30017 89
all 30018
imp 30019 89
spec 30018 1 4018
+ 127 23300
= 23302 30022
spec 1947 0 4018
= 1770 1
+ 163 17
= 30026 1
+ 142 25568
= 1 30028
= 30028 1
add0 127
law 30031
= 30028 143
refl 30022
law 30034
subst 30033 23300 0 28438 30035
subst 30030 4148 127 30032 30036
subst 30029 30022 127 30037 30035
imp 1714 17011
+ 268 17
= 30040 142
imp 30041 89
all 30042
imp 30043 89
imp 30044 89
imp 2204 30045
imp 30046 89
imp 523 30047
imp 30048 89
imp 30039 30049
imp 30050 89
imp 2524 1733
= 162 394
imp 30053 89
imp 1034 30054
imp 30055 89
imp 30056 89
all 30057
imp 30058 89
imp 389 30059
imp 30060 89
imp 30052 30061
imp 30062 89
imp 2524 3102
= 28479 394
imp 30065 89
all 30066
imp 30067 89
imp 30068 89
imp 1877 30069
imp 30070 89
imp 389 30071
imp 30072 89
imp 30064 30073
imp 30074 89
imp 30075 29984
imp 30063 30076
imp 4113 1733
+ 807 1
= 30079 542
imp 30080 89
imp 913 30081
imp 30082 89
imp 30083 89
all 30084
imp 30085 89
imp 4315 30086
imp 30087 89
imp 30078 30088
imp 30089 89
imp 4113 2758
= 23214 542
imp 30092 89
all 30093
imp 30094 89
imp 30095 89
imp 1034 30096
imp 30097 89
imp 4315 30098
imp 30099 89
imp 30091 30100
imp 30101 89
imp 30102 1915
imp 30090 30103
all 30104
= 1878 549
imp 30106 89
imp 1877 30107
imp 30108 89
imp 30109 89
all 30110
imp 30111 89
imp 523 30112
imp 30113 89
imp 1873 30114
imp 30115 89
imp 1714 3019
= 1716 549
imp 30118 89
all 30119
imp 30120 89
imp 30121 89
imp 453 30122
imp 30123 89
imp 523 30124
imp 30125 89
imp 30117 30126
imp 30127 89
= 1700 542
imp 30128 30129
imp 30116 30130
all 30131
all 30132
spec 1943 127 4018
spec 30133 17 30134
spec 30105 1 30135
spec 30077 5 30136
mp 29994 30137 4018
mp 30051 30138 4018
subst 30027 127 30022 30038 30139
+ 5118 5
= 1 30026
= 30026 42
refl 1735
law 30144
subst 30143 70 5118 5160 30145
subst 30142 1735 30141 30146 30145
+ 5 5118
spec 4220 5118 4221
= 1770 25
refl 23302
law 30151
subst 30150 70 5118 5160 30152
subst 30025 30148 30141 30149 30153
subst 30025 30141 1735 30147 30154
subst 30025 1735 30022 30140 30155
mp 30023 30024 30156
intro 30157
mp 1949 30021 30158
intro 30159
mp 30020 4018 30160
intro 30161
gen 30162
mp 29996 30012 30163
intro 30164
dne 30165
intro 30166
gen 30167
gen 30168
gen 30169
mp 1956 29981 30170
intro 30171
imp 2524 1714
+ 1050 1
= 30174 394
imp 30175 89
imp 1034 30176
imp 30177 89
imp 30178 89
all 30179
imp 30180 89
imp 389 30181
imp 30182 89
imp 30173 30183
imp 30184 89
imp 30075 1882
imp 30185 30186
imp 389 30187
imp 30102 1918
imp 30090 30189
imp 4315 30190
all 30191
imp 30129 89
imp 453 30193
imp 30194 89
imp 30128 30195
imp 30116 30196
imp 523 30197
all 30198
all 30199
spec 1937 127 4018
spec 30200 17 30201
spec 30192 5 30202
spec 30188 1 30203
mp 523 30204 22995
mp 1889 30205 4018
mp 1727 30206 4018
mp 1701 4018 4018
intro 30208
intro 30209
mp 1703 30207 30210
intro 30211
dne 30212
mp 1701 4018 30213
intro 30214
= 475 1
mp 1715 4018 4018
intro 30217
intro 30218
mp 1726 4018 30219
intro 30220
dne 30221
mp 1714 30222 4018
= 475 13
* 0 5
spec 49 5 4018
= 378 5118
subst 30227 17 0 4018 22241
subst 8105 30225 0 30226 30228
refl 1700
law 30230
subst 30224 69 0 30229 30231
subst 30216 2 1 21775 30232
subst 30216 1 127 30223 30233
mp 1701 4018 30234
intro 30235
mp 2568 30215 30236
intro 30237
dne 30238
intro 30239
intro 30240
gen 30241
gen 30242
gen 30243
gen 30244
mp 1944 30172 30245
intro 30246
mp 1886 4018 4018
intro 30248
intro 30249
mp 1888 4018 30250
intro 30251
dne 30252
mp 523 30253 4018
= 475 142
imp 30255 89
imp 2267 30256
imp 30257 89
= 2527 394
imp 30259 89
all 30260
imp 30261 89
imp 30262 89
imp 2267 30263
imp 30264 89
imp 1908 30260
imp 30266 89
+ 13118 1
= 30268 542
imp 30269 89
imp 913 30270
imp 30271 89
imp 7258 18477
+ 1050 5
= 30274 394
imp 30275 89
imp 541 30276
imp 30277 89
+ 13118 17
= 30279 542
imp 30280 89
imp 10701 30281
imp 30282 89
+ 1782 1
= 30284 542
imp 30285 89
imp 913 30286
imp 30287 89
= 142 5
imp 30289 1921
imp 30290 89
imp 30288 30291
imp 30283 30292
+ 13122 127
= 30294 549
imp 30295 89
imp 829 30296
imp 30297 89
+ 2013 1
= 30299 549
imp 30300 89
imp 833 30301
imp 30302 89
= 394 5
imp 30304 26307
imp 30305 89
imp 30303 30306
imp 30298 30307
all 30308
= 695 720
imp 30310 89
all 30311
imp 30312 89
+ 13111 17
= 30314 720
imp 30315 89
imp 30313 30316
imp 30317 89
+ 1010 1
= 30319 720
imp 30320 89
imp 1515 30321
imp 30322 89
= 542 5
imp 30324 1921
imp 30325 89
imp 30323 30326
imp 30318 30327
all 30328
all 30329
= 27644 808
imp 30331 89
imp 6211 30332
imp 30333 89
+ 1328 1
= 30335 808
imp 30336 89
imp 1133 30337
imp 30338 89
imp 30339 1923
imp 30334 30340
all 30341
all 30342
all 30343
= 1909 947
imp 30345 89
imp 1908 30346
imp 30347 89
= 1914 947
imp 30349 89
imp 1034 30350
imp 30351 89
imp 30352 1923
imp 30348 30353
all 30354
all 30355
all 30356
all 30357
spec 1930 394 4018
spec 30358 142 30359
spec 30344 127 30360
spec 30330 5 30361
spec 30309 1 30362
spec 30293 17 30363
mp 30278 30364 4018
mp 30267 30365 4018
intro 18487
mp 30273 30366 30367
intro 30368
dne 30369
subst 30272 5 17 30370 4018
intro 30371
mp 1908 4018 4018
mp 30259 30373 4018
intro 30374
mp 30267 30372 30375
mp 1913 4018 30376
intro 30377
gen 30378
mp 30261 4018 30379
intro 30380
dne 30381
intro 30382
mp 30262 4018 4018
intro 30384
intro 30385
mp 30264 4018 30386
intro 30387
dne 30388
mp 30262 30383 30389
intro 30390
mp 2267 4018 4018
intro 30392
intro 30393
mp 30264 4018 30394
intro 30395
dne 30396
mp 2267 30391 30397
intro 30398
imp 2524 17651
imp 389 30265
imp 30401 89
imp 30400 30402
mp 30401 4018 4018
intro 30404
intro 30405
mp 30403 4018 30406
intro 30407
dne 30408
mp 389 30409 4018
mp 30265 30399 30410
intro 30411
mp 1879 4018 4018
intro 30413
intro 30414
mp 1881 4018 30415
intro 30416
dne 30417
mp 1879 30412 30418
intro 30419
mp 1881 4018 11404
intro 30421
dne 30422
mp 1877 30420 30423
intro 30424
mp 1882 30425 4018
mp 30258 4018 30426
intro 30427
gen 30428
mp 1884 30254 30429
intro 30430
dne 30431
intro 30432
intro 30433
intro 30434
gen 30435
gen 30436
gen 30437
gen 30438
mp 1938 30247 30439
intro 30440
= 394 208
imp 30442 89
all 30443
spec 367 142 4018
= 246 313
imp 30446 89
all 30447
imp 30448 89
= 246 591
imp 30450 89
all 30451
imp 30452 89
imp 7197 259
imp 30453 30454
spec 8790 183 8791
spec 30455 142 30456
imp 112 250
spec 190 0 4018
spec 30458 17 30459
mp 4039 30460 4046
mp 30449 30457 30461
intro 30373
intro 30463
mp 1912 4018 30464
intro 30465
dne 30466
mp 1908 30462 30467
mp 4315 30445 30468
= 142 17
imp 1919 89
imp 30470 30471
imp 30472 89
= 592 6
imp 30474 89
all 30475
imp 30476 89
* 208 142
+ 30478 127
= 30479 542
imp 30480 89
imp 30477 30481
imp 30482 89
* 208 17
+ 30484 5
= 30485 542
imp 30486 89
imp 188 30487
imp 30488 89
= 128 394
imp 30490 89
all 30491
imp 30492 89
= 4392 127
imp 30494 89
all 30495
imp 30496 89
= 8 542
imp 30498 89
all 30499
imp 30500 89
imp 30501 17619
imp 17618 30502
spec 229 142 4018
spec 30503 17 30504
* 6 127
+ 30506 17
= 30507 549
+ 58 142
= 30509 549
imp 30510 393
imp 30508 30511
imp 17455 30512
+ 1388 127
= 30514 720
+ 1454 394
= 30516 720
imp 30517 219
imp 30515 30518
imp 17587 30519
all 30520
+ 4656 142
= 30522 808
= 617 808
imp 30524 219
imp 30523 30525
imp 17597 30526
all 30527
all 30528
= 599 947
= 602 947
imp 30531 219
imp 30530 30532
imp 597 30533
all 30534
all 30535
all 30536
= 599 914
= 602 914
imp 30539 219
imp 30538 30540
imp 597 30541
all 30542
all 30543
all 30544
all 30545
spec 611 542 4018
spec 30546 1 30547
spec 30537 5 30548
spec 30529 127 30549
spec 30521 17 30550
spec 30513 142 30551
mp 188 30552 4018
mp 30486 30553 4018
mp 30480 30554 4018
mp 30497 30505 30555
= 1345 183
imp 30557 89
all 30558
imp 30559 89
* 6 394
+ 30561 142
= 30562 549
+ 58 17
= 30564 549
imp 30565 30501
imp 30563 30566
imp 30560 30567
= 3302 313
imp 30569 89
all 30570
imp 30571 89
+ 1388 394
= 30573 720
+ 1454 127
= 30575 720
imp 30576 219
imp 30574 30577
imp 30572 30578
all 30579
= 6507 591
imp 30581 89
all 30582
imp 30583 89
+ 4656 542
= 30585 808
imp 30586 30525
imp 30584 30587
all 30588
all 30589
spec 30537 127 30548
spec 30590 5 30591
spec 30580 142 30592
spec 30568 17 30593
mp 30477 30594 4018
mp 30480 30595 4018
mp 30486 30596 4018
mp 30493 30556 30597
mp 30470 4018 30598
+ 30478 5
= 30479 30600
= 5041 42
imp 30602 30470
= 5217 13
imp 30604 30304
all 30605
spec 46 127 4018
spec 30606 5 30607
spec 30603 30478 30608
= 30562 1
= 30507 30564
subst 2758 142 17 30598 15254
refl 30485
law 30613
subst 30611 17 142 30612 30614
= 1 30507
subst 30616 30485 542 4018 30614
subst 6548 30485 30600 30615 30617
subst 30610 542 30600 30618 4018
mp 30601 30609 30619
mp 1919 30599 30620
intro 30621
intro 30622
mp 30486 4018 4018
intro 30624
intro 30625
mp 30488 4018 30626
intro 30627
dne 30628
mp 30486 30623 30629
intro 30630
mp 188 4018 4018
intro 30632
intro 30633
mp 30488 4018 30634
intro 30635
dne 30636
mp 188 30631 30637
intro 30638
+ 5157 17
= 30640 549
imp 30641 89
imp 6198 30642
imp 30643 89
subst 30644 394 208 4018 4018
mp 30489 30639 30645
intro 30646
mp 30480 4018 4018
intro 30648
intro 30649
mp 30482 4018 30650
intro 30651
dne 30652
mp 30480 30647 30653
intro 30654
mp 30477 4018 4018
intro 30656
intro 30657
mp 30482 4018 30658
intro 30659
dne 30660
mp 30477 30655 30661
intro 30662
+ 5148 142
= 30664 549
imp 30665 89
imp 11142 30666
imp 30667 89
subst 30668 394 208 4018 4018
mp 30483 30663 30669
mp 30473 4018 30670
intro 30671
gen 30672
mp 30444 30469 30673
intro 30674
dne 30675
intro 30676
intro 30677
gen 30678
gen 30679
gen 30680
gen 30681
gen 30682
gen 30683
mp 1931 30441 30684
intro 30685
= 1700 142
imp 30687 89
imp 453 30688
imp 30689 89
imp 30690 89
all 30691
imp 30692 89
imp 30693 89
all 30694
imp 30695 89
imp 259 30696
spec 1712 5 4018
spec 30697 1 30698
mp 206 4018 4128
intro 30700
mp 4041 4104 30701
mp 259 30699 30702
imp 29996 89
imp 2524 206
imp 1918 89
all 30706
imp 30707 89
imp 389 30708
imp 30709 89
imp 30705 30710
imp 30711 89
imp 30712 89
all 30713
imp 30714 89
spec 30713 5 4018
imp 1882 30185
imp 1918 30090
all 30718
imp 30195 30116
all 30720
all 30721
spec 1893 127 4018
spec 30722 17 30723
spec 30719 5 30724
spec 30717 1 30725
mp 1704 30726 4018
mp 1889 30716 30727
intro 30728
mp 30715 4018 30729
intro 30730
gen 30731
mp 1706 4018 30732
intro 30733
dne 30734
mp 30704 4018 30735
intro 30736
gen 30737
mp 1709 30703 30738
intro 30739
dne 30740
mp 1902 4018 30741
intro 30742
= 0 0
imp 206 30744
+ 23308 1
= 30746 17
imp 30747 89
imp 409 30748
imp 30749 89
imp 30750 89
all 30751
imp 30752 89
imp 259 30753
imp 30754 89
imp 30745 30755
imp 30756 89
spec 1900 0 4018
intro 4058
mp 30745 4018 30759
mp 259 21178 4018
mp 4040 30761 21200
intro 30762
dne 30763
intro 30764
mp 30754 30760 30765
intro 30766
mp 30757 30758 30767
intro 30768
mp 1902 4018 30769
intro 30770
mp 207 30743 30771
intro 30772
dne 30773
gen 30774
gen 30775
mp 1904 30686 30776
intro 30777
spec 21176 17 21177
= 246 183
imp 30780 89
all 30781
imp 30782 89
imp 201 259
imp 30783 30784
spec 8790 208 8791
spec 30785 17 30786
spec 30458 1 30459
mp 112 30788 4103
mp 250 30787 30789
mp 1703 4018 16740
intro 30791
dne 30792
mp 453 30790 30793
mp 523 30779 30794
mp 4034 30795 29153
intro 30796
dne 30797
intro 30798
mp 1873 4018 30799
spec 1883 1 4018
mp 1704 30801 4018
intro 30802
intro 30803
mp 1886 30800 30804
intro 30805
intro 30806
gen 30807
gen 30808
gen 30809
gen 30810
mp 1894 30778 30811
intro 30812
+ 127 69
+ 0 70
= 30814 30815
imp 30816 89
all 30817
imp 30818 89
imp 30819 89
all 30820
imp 30821 89
spec 1780 1 4018
spec 1779 5 30823
+ 142 69
= 30825 30815
imp 30826 89
all 30827
imp 30828 89
imp 30829 89
all 30830
imp 30831 89
+ 142 70
= 30814 30833
imp 30834 89
all 30835
imp 30836 89
imp 30837 89
all 30838
imp 30839 89
+ 142 163
+ 394 268
= 30841 30842
imp 30843 89
all 30844
imp 30845 89
imp 30846 89
all 30847
imp 30848 89
+ 394 163
= 30850 2496
imp 30851 89
all 30852
imp 30853 89
imp 30854 89
all 30855
imp 30856 89
= 30841 2496
imp 30858 89
all 30859
imp 30860 89
imp 30861 89
all 30862
imp 30863 89
imp 30857 30864
imp 30849 30865
+ 394 1579
= 30867 1825
imp 30868 89
all 30869
imp 30870 89
imp 30871 89
all 30872
imp 30873 89
= 30867 1816
imp 30875 89
all 30876
imp 30877 89
imp 30878 89
all 30879
imp 30880 89
imp 1823 30881
imp 30874 30882
all 30883
spec 1813 1 4018
spec 1812 5 30885
spec 30884 17 30886
spec 30866 0 30887
+ 127 70
= 30825 30889
imp 30890 89
all 30891
imp 30892 89
imp 30893 89
all 30894
imp 30895 89
= 1770 30842
imp 30897 89
all 30898
imp 30899 89
imp 30900 89
all 30901
imp 30902 89
imp 30857 30903
spec 1835 1 4018
spec 1834 17 30905
spec 30904 5 30906
imp 26289 30857
imp 4244 30908
= 268 542
imp 30910 89
all 30911
imp 30912 89
imp 9110 1823
imp 30913 30914
all 30915
spec 1845 1 4018
spec 1844 127 30917
spec 30916 17 30918
spec 30909 5 30919
mp 1855 4018 4018
intro 30921
intro 30922
mp 1857 4018 30923
intro 30924
dne 30925
mp 527 4018 4018
intro 30927
intro 30928
mp 1854 30926 30929
intro 30930
dne 30931
mp 527 30920 30932
mp 1792 30933 4018
mp 30896 30907 30934
mp 30840 30888 30935
spec 1848 1 4018
spec 1847 17 30937
mp 1857 4018 29949
intro 30939
dne 30940
mp 446 30938 30941
mp 30832 30936 30942
mp 30822 30824 30943
mp 298 4018 30944
mp 527 4018 30932
imp 2585 446
imp 398 30947
all 30948
imp 30949 89
imp 4244 30950
imp 30951 89
imp 30952 89
imp 1656 30953
mp 30952 4018 4018
intro 30955
intro 30956
mp 30954 4018 30957
intro 30958
dne 30959
mp 30949 4018 4018
intro 30961
intro 30962
mp 30951 30960 30963
intro 30964
dne 30965
spec 30948 1 30966
+ 394 69
= 30968 30815
imp 30969 89
all 30970
imp 30971 89
imp 30972 89
all 30973
imp 30974 89
spec 1779 127 30823
= 30968 30833
imp 30977 89
all 30978
imp 30979 89
imp 30980 89
all 30981
imp 30982 89
+ 542 163
= 30984 30842
imp 30985 89
all 30986
imp 30987 89
imp 30988 89
all 30989
imp 30990 89
= 30984 2496
imp 30992 89
all 30993
imp 30994 89
imp 30995 89
all 30996
imp 30997 89
imp 30857 30998
imp 30991 30999
+ 549 1579
= 31001 1825
imp 31002 89
all 31003
imp 31004 89
imp 31005 89
all 31006
imp 31007 89
= 31001 1816
imp 31009 89
all 31010
imp 31011 89
imp 31012 89
all 31013
imp 31014 89
imp 1823 31015
imp 31008 31016
all 31017
spec 1812 127 30885
spec 31018 17 31019
spec 31000 0 31020
+ 394 70
= 30825 31022
imp 31023 89
all 31024
imp 31025 89
imp 31026 89
all 31027
imp 31028 89
spec 30904 127 30906
imp 9117 30857
imp 28372 31031
= 268 549
imp 31033 89
all 31034
imp 31035 89
imp 9138 1823
imp 31036 31037
all 31038
spec 1844 142 30917
spec 31039 17 31040
spec 31032 127 31041
mp 398 31042 4018
= 22043 9103
imp 31044 89
all 31045
imp 31046 89
imp 31047 89
all 31048
imp 31049 89
imp 31050 28761
spec 28726 127 28727
spec 31051 17 31052
mp 22042 31053 4018
mp 7449 31043 31054
mp 31029 31030 31055
mp 30983 31021 31056
mp 446 30938 4018
mp 30832 31057 31058
mp 30975 30976 31059
mp 527 30967 31060
mp 398 31061 4018
intro 31062
intro 31063
gen 31064
mp 1860 30946 31065
intro 31066
mp 1863 30945 31067
intro 31068
intro 31069
intro 31070
gen 31071
gen 31072
gen 31073
gen 31074
mp 1872 30813 31075
intro 31076
+ 17 25568
= 31078 1771
imp 31079 89
all 31080
imp 31081 89
spec 21682 0 4018
= 23301 30815
spec 31080 1 4018
= 31078 1
= 163 1
+ 0 163
= 1 31088
= 31088 1
+ 0 5118
spec 3 5118 4018
= 31088 2
refl 30815
law 31094
subst 31093 70 5118 5160 31095
subst 31090 31091 5118 31092 31096
subst 31089 30815 5118 31097 31095
subst 31087 5118 30815 31098 5160
subst 22346 70 5 4018 22348
subst 1920 70 30815 31099 31100
= 31078 25
refl 23301
law 31103
subst 31102 23300 0 28438 31104
subst 31086 4227 5 4231 31105
subst 31086 5 30815 31101 31106
mp 31084 31085 31107
intro 31108
mp 31082 31083 31109
intro 31110
mp 21684 4018 31111
intro 31112
gen 31113
mp 1637 4018 31114
intro 31115
dne 31116
intro 31117
gen 31118
gen 31119
mp 1849 31077 31120
intro 31121
= 7981 28641
imp 31123 89
all 31124
imp 31125 89
imp 31126 89
all 31127
imp 31128 89
+ 394 1330
= 7990 31130
imp 31131 89
all 31132
imp 31133 89
imp 31134 89
all 31135
imp 31136 89
* 549 378
+ 394 31138
= 31139 28641
imp 31140 89
all 31141
imp 31142 89
spec 31135 69 4018
* 542 69
+ 142 31145
+ 127 27326
= 31146 31147
spec 31141 70 4018
= 31139 1
* 1327 5
+ 142 31151
* 1988 17
+ 394 31153
= 31154 1
+ 127 14232
+ 142 13137
= 31157 1
+ 15701 127
* 549 163
+ 142 31160
= 1 31161
= 31161 1
+ 127 15701
spec 5042 15701 5043
= 31161 143
= 31160 1
* 542 5118
* 549 5144
= 31169 1
* 1 1327
* 5 1988
= 31172 59
refl 31171
law 31174
subst 31173 1327 8489 15622 31175
* 11253 17
spec 15467 17 15468
* 3173 17
* 1010 127
= 31180 5157
refl 31179
law 31182
subst 31181 3173 11253 15474 31183
= 1 31180
spec 15480 17 15481
subst 31185 31179 31168 31186 31183
subst 31170 31179 31177 31184 31187
subst 31170 31177 31171 31178 31188
subst 31170 31171 15701 31176 31189
= 31160 1012
refl 27326
law 31192
subst 31191 70 5118 5160 31193
subst 31167 31168 15701 31190 31194
refl 31147
law 31196
subst 31166 27326 15701 31195 31197
subst 31163 31164 31159 31165 31198
subst 31162 31147 31159 31199 31197
= 31157 143
refl 31156
law 31202
subst 31201 14232 15701 15894 31203
subst 31158 31164 31159 31165 31204
subst 31158 31159 31147 31200 31205
+ 142 64
= 7441 31207
= 1 1988
refl 1327
law 31210
subst 31209 1327 394 4018 31211
subst 31208 394 1327 31212 21928
subst 21925 31156 31147 31206 31213
subst 21968 1785 31147 31214 4018
+ 394 5118
= 31154 31216
refl 31152
law 31218
subst 31217 1327 394 4018 31219
subst 31155 1783 31147 31215 31220
+ 26989 142
= 1 31154
+ 142 26989
spec 5218 26989 5219
= 31154 4392
= 31153 1
* 8489 5
* 15573 17
= 31229 1
* 17 15430
* 127 8510
= 31232 1
* 15271 542
spec 15290 542 15295
* 69 542
* 378 549
= 31237 15441
refl 31236
law 31239
subst 31238 69 15271 15301 31240
= 1 31237
spec 15307 542 15308
subst 31242 31236 31231 31243 31240
subst 31233 31236 31234 31241 31244
subst 31233 31234 26989 31235 31245
* 17 2013
* 127 3314
= 31248 268
refl 31247
law 31250
subst 31249 2013 15430 15444 31251
spec 15615 5 15616
subst 31230 31247 31231 31252 31253
subst 31230 31231 26989 31246 31254
= 31153 5118
refl 31151
law 31257
subst 31256 1327 8489 15622 31258
subst 31227 31228 26989 31255 31259
subst 31226 31151 26989 31260 31219
subst 31155 31224 31222 31225 31261
subst 31223 31152 31222 31262 31219
= 31139 4392
= 31138 1
= 31138 1012
refl 31145
law 31267
subst 31266 69 15271 15301 31268
subst 31265 26838 26989 27008 31269
refl 31146
law 31271
subst 31264 31145 26989 31270 31272
subst 31150 31224 31222 31225 31273
subst 31150 31222 31152 31263 31274
subst 31150 31152 31147 31221 31275
mp 31148 31149 31276
intro 31277
mp 31143 31144 31278
intro 31279
mp 31137 4018 31280
intro 31281
gen 31282
mp 1788 4018 31283
intro 31284
dne 31285
mp 31129 4018 31286
intro 31287
gen 31288
mp 1791 4018 31289
intro 31290
dne 31291
mp 9075 4018 31292
intro 31293
gen 31294
mp 1839 4018 31295
intro 31296
dne 31297
intro 31298
intro 31299
gen 31300
gen 31301
gen 31302
gen 31303
mp 1846 31122 31304
intro 31305
spec 7447 1 4018
= 1816 1815
spec 7272 5 4018
+ 142 807
= 1 31310
refl 1815
law 31312
subst 31311 1815 1816 4018 31313
mp 31308 31309 31314
intro 31315
mp 7274 31307 31316
intro 31317
mp 7449 4018 31318
intro 31319
gen 31320
mp 1819 4018 31321
intro 31322
dne 31323
mp 7277 4018 31324
intro 31325
gen 31326
mp 1822 4018 31327
intro 31328
dne 31329
intro 31330
gen 31331
gen 31332
gen 31333
mp 1836 31306 31334
intro 31335
= 28659 31130
imp 31337 89
all 31338
imp 31339 89
imp 31340 89
all 31341
imp 31342 89
+ 720 809
+ 542 811
= 31344 31345
imp 31346 89
all 31347
imp 31348 89
imp 31349 89
all 31350
imp 31351 89
* 720 148
+ 549 31353
= 31354 31130
imp 31355 89
all 31356
imp 31357 89
spec 31350 150 4018
* 549 150
+ 542 31360
* 549 25
+ 142 31362
= 31361 31363
spec 31356 25 4018
= 31354 1
+ 22065 1010
+ 549 13519
+ 31368 1981
= 31369 1
+ 394 3314
+ 31371 1010
+ 542 15656
+ 31373 1981
= 31374 1
+ 7981 3314
+ 542 1981
+ 31377 15656
= 31378 1
+ 28641 3314
+ 9774 15656
= 31381 1
+ 8510 142
+ 15441 31383
* 720 150
+ 394 31385
= 1 31386
= 31386 1
+ 15441 8510
+ 142 31389
+ 15503 15649
+ 394 31391
= 31392 1
+ 142 8510
+ 15441 31394
+ 394 15649
+ 15503 31396
+ 15503 1
= 31397 31398
spec 5218 8510 5219
refl 31395
law 31401
subst 31399 31394 31383 31400 31402
+ 394 31398
+ 15503 4392
= 31404 31405
+ 542 8
+ 5 11127
= 31407 31408
all 31409
spec 34 142 4018
spec 31410 15441 31411
spec 31406 8510 31412
subst 31393 31395 31384 31403 31413
= 31386 4392
= 31385 1
* 549 42
* 720 2191
= 31418 1
+ 1012 3314
+ 1328 15656
= 31421 1
+ 15441 3314
+ 15503 15656
= 31424 31398
refl 31423
law 31426
subst 31425 3314 8510 15659 31427
= 31421 28970
refl 31420
law 31430
subst 31429 1012 15441 15512 31431
subst 31422 31423 31389 31428 31432
* 720 8
+ 1328 1330
= 31434 31435
spec 28209 1 28210
spec 31436 17 31437
subst 31419 31420 31389 31433 31438
= 31385 1330
refl 31362
law 31441
subst 31440 25 42 26038 31442
subst 31416 31417 31389 31439 31443
refl 31363
law 31445
subst 31415 31362 31389 31444 31446
subst 31388 31390 31384 31414 31447
subst 31387 31363 31384 31448 31446
+ 15441 142
+ 31450 8510
+ 15503 394
+ 31452 15649
= 31453 1
+ 31452 1
= 31455 31405
+ 16523 5
+ 31457 1
+ 16523 8
= 31458 31459
all 31460
spec 23 15441 4018
spec 31461 142 31462
spec 31456 8510 31463
subst 31454 31395 31384 31403 31464
+ 31450 3314
+ 31452 15656
= 31467 31455
refl 31466
law 31469
subst 31468 3314 8510 15659 31470
= 31381 28970
= 9774 1
+ 142 15441
spec 5218 15441 5219
= 9774 4392
refl 28641
law 31477
subst 31476 1012 15441 15512 31478
subst 31473 31474 31450 31475 31479
refl 31380
law 31481
subst 31472 28641 31450 31480 31482
subst 31382 31466 31451 31471 31483
subst 31382 31451 31384 31465 31484
subst 31382 31384 31363 31449 31485
= 31378 28970
refl 31376
law 31488
subst 31487 7981 28641 4018 31489
subst 31379 31380 31363 31486 31490
+ 15417 27654
= 1 31378
+ 15417 394
+ 31494 8510
+ 15420 542
+ 31496 15649
= 31497 1
+ 15417 27688
+ 15420 27690
+ 15420 1
= 31500 31501
refl 31499
law 31503
subst 31502 27688 27654 27693 31504
+ 31496 1
+ 15420 11127
= 31506 31507
+ 29722 5
+ 31509 1
+ 29722 8
= 31510 31511
all 31512
spec 23 15417 4018
spec 31513 394 31514
spec 31508 8510 31515
subst 31498 31499 31492 31505 31516
+ 31494 3314
+ 31496 15656
= 31519 31506
refl 31518
law 31521
subst 31520 3314 8510 15659 31522
= 31377 1
+ 394 15417
spec 25041 15417 25042
= 31377 11127
refl 7981
law 31528
subst 31527 1010 15417 15498 31529
subst 31524 31525 31494 31526 31530
subst 31487 7981 31494 31531 31489
subst 31379 31518 31495 31523 31532
subst 31379 31495 31492 31517 31533
subst 31493 31376 31492 31534 31489
+ 27654 15417
+ 27882 15420
= 31537 1
+ 8510 31494
+ 15649 31501
+ 15420 27773
= 31540 31541
spec 27789 15417 27790
spec 31542 394 31543
+ 8510 31525
+ 542 15420
+ 15649 31546
= 31547 27773
refl 31545
law 31549
subst 31548 31525 31494 31526 31550
spec 27920 15417 27926
subst 31538 31545 31539 31551 31552
subst 31538 31539 31492 31544 31553
+ 27654 1010
+ 27882 1981
= 31556 27918
refl 31555
law 31558
subst 31557 1010 15417 15498 31559
+ 1 1981
= 31374 31561
= 31373 1
= 31373 11127
refl 31371
law 31565
subst 31564 3314 8510 15659 31566
subst 31563 27688 27654 27693 31567
refl 31372
law 31569
subst 31562 31371 27654 31568 31570
subst 31375 31555 31536 31560 31571
subst 31375 31536 31492 31554 31572
subst 31375 31492 31376 31535 31573
subst 31375 31376 31363 31491 31574
= 31369 31561
refl 31367
law 31577
subst 31576 22065 31371 4018 31578
subst 31370 31372 31363 31575 31579
+ 15573 542
+ 15417 31581
= 1 31369
+ 31581 15417
+ 15576 549
+ 31585 15420
= 31586 1
+ 15417 542
+ 15573 31588
+ 15576 31501
+ 15576 1
+ 15420 31591
= 31590 31592
* 394 808
+ 31594 8
+ 31594 1
+ 5 31596
= 31595 31597
all 31598
spec 34 15573 4018
spec 31599 15417 31600
spec 31593 542 31601
+ 542 15417
+ 15573 31603
+ 549 15420
+ 15576 31605
= 31606 31591
spec 29548 15417 29549
refl 31604
law 31609
subst 31607 31603 31588 31608 31610
+ 31585 1
+ 15576 11132
= 31612 31613
+ 31594 5
+ 31615 1
= 31616 31595
all 31617
spec 23 15573 4018
spec 31618 542 31619
spec 31614 15417 31620
subst 31587 31604 31589 31611 31621
subst 31587 31589 31582 31602 31622
+ 31581 1010
+ 31585 1981
= 31625 31612
refl 31624
law 31627
subst 31626 1010 15417 15498 31628
= 31368 1
+ 542 15573
spec 29548 15573 29549
= 31368 11132
refl 22065
law 31634
subst 31633 1988 15573 15644 31635
subst 31630 31631 31581 31632 31636
subst 31576 22065 31581 31637 31578
subst 31370 31624 31584 31629 31638
subst 31370 31584 31582 31623 31639
subst 31583 31367 31582 31640 31578
+ 15417 15573
+ 542 31642
+ 15420 15576
+ 549 31644
= 31645 1
+ 15417 31631
+ 549 15576
+ 15420 31648
= 31649 31501
refl 31647
law 31651
subst 31650 31631 31581 31632 31652
+ 549 31501
+ 15420 11132
= 31654 31655
spec 29560 15417 29561
spec 31656 15573 31657
subst 31646 31647 31582 31653 31658
= 31354 11132
= 31353 1
* 549 2191
* 720 2143
= 31663 1
+ 1010 1988
+ 1981 13519
= 31666 1
+ 15417 1988
+ 15420 13519
= 31669 31501
refl 31668
law 31671
subst 31670 1988 15573 15644 31672
+ 1 13519
= 31666 31674
refl 31665
law 31676
subst 31675 1010 15417 15498 31677
subst 31667 31668 31642 31673 31678
* 720 25
+ 1981 1330
= 31680 31681
spec 28209 5 28210
spec 31682 127 31683
subst 31664 31665 31642 31679 31684
= 31353 1330
refl 31360
law 31687
subst 31686 150 2191 5077 31688
subst 31661 31662 31642 31685 31689
refl 31361
law 31691
subst 31660 31360 31642 31690 31692
subst 31366 31643 31582 31659 31693
subst 31366 31582 31367 31641 31694
subst 31366 31367 31363 31580 31695
mp 31364 31365 31696
intro 31697
mp 31358 31359 31698
intro 31699
mp 31352 4018 31700
intro 31701
gen 31702
mp 31125 4018 31703
intro 31704
dne 31705
mp 31343 4018 31706
intro 31707
gen 31708
mp 31128 4018 31709
intro 31710
dne 31711
mp 28648 4018 31712
intro 31713
gen 31714
mp 1788 4018 31715
intro 31716
dne 31717
mp 21738 4018 31718
intro 31719
gen 31720
mp 1791 4018 31721
intro 31722
dne 31723
intro 31724
intro 31725
gen 31726
gen 31727
gen 31728
gen 31729
mp 1814 31336 31730
intro 31731
+ 127 161
= 1581 31733
imp 31734 89
all 31735
imp 31736 89
= 1581 161
imp 31738 89
all 31739
imp 31740 89
= 1784 5168
imp 31742 89
all 31743
imp 31744 89
= 1784 142
imp 31746 89
all 31747
imp 31748 89
imp 31745 31749
imp 4248 31750
= 3173 18
imp 31752 89
all 31753
imp 31754 89
imp 31755 4301
imp 4305 31756
all 31757
spec 1768 127 4018
spec 31758 17 31759
spec 31751 163 31760
= 163 163
spec 31739 5 4018
refl 163
law 31764
mp 31762 31763 31765
intro 31766
mp 31741 31761 31767
= 268 1770
spec 31735 1 4018
= 1 31733
refl 1770
law 31772
subst 31771 1770 1771 4018 31773
= 1 25966
= 25966 1
+ 0 5157
spec 3 5157 4018
= 25966 2
refl 1771
law 31780
subst 31779 268 5157 15400 31781
subst 31776 31777 5157 31778 31782
subst 31775 1771 5157 31783 31781
subst 5742 5157 1771 31784 15400
subst 5742 1771 1770 31774 31785
mp 31769 31770 31786
intro 31787
mp 31737 31768 31788
mp 1840 4018 31789
intro 31790
gen 31791
mp 1774 4018 31792
intro 31793
dne 31794
mp 272 4018 31795
intro 31796
gen 31797
mp 1777 4018 31798
intro 31799
dne 31800
intro 31801
gen 31802
gen 31803
mp 1781 31732 31804
intro 31805
= 268 26075
imp 31807 89
all 31808
imp 31809 89
= 1581 18
imp 31811 89
all 31812
imp 31813 89
imp 31814 4291
imp 4287 31815
= 1784 18
imp 31817 89
all 31818
imp 31819 89
imp 31820 4248
imp 4295 31821
all 31822
spec 1763 17 4018
spec 31823 1 31824
spec 31816 5 31825
mp 1759 31826 4018
spec 4220 1 4221
subst 4291 8 13 31828 4018
mp 31810 31827 31829
intro 31830
intro 31831
gen 31832
gen 31833
gen 31834
mp 1769 31806 31835
intro 31836
= 1581 2164
imp 31838 89
all 31839
+ 21764 1
= 31841 142
imp 31842 89
all 31843
imp 31844 89
spec 102 142 4018
subst 4305 0 17 29153 31846
intro 31847
+ 0 142
= 21880 31849
imp 31850 89
all 31851
imp 31852 89
= 5227 21773
imp 31854 89
all 31855
imp 31856 89
= 143 0
imp 31858 89
all 31859
imp 31860 89
imp 31857 31861
+ 505 1
= 31863 18
imp 31864 89
all 31865
imp 31866 89
imp 31867 9409
all 31868
spec 181 17 4018
spec 31869 0 31870
spec 31862 127 31871
= 31841 31849
imp 31873 89
all 31874
imp 31875 89
= 21880 21764
imp 31877 89
all 31878
imp 31879 89
= 26159 21831
imp 31881 89
all 31882
imp 31883 89
+ 21831 1
= 31885 5
imp 31886 89
all 31887
imp 31888 89
imp 31889 26171
imp 31884 31890
spec 26186 2164 26187
spec 31891 21787 31892
= 2145 2164
= 21860 1
imp 31895 26171
spec 125 2145 4018
spec 31896 2164 31897
= 1 21764
refl 2164
law 31900
subst 31899 2164 2145 21895 31901
mp 31894 31898 31902
mp 31880 31893 31903
= 143 31849
imp 31905 89
all 31906
imp 31907 89
= 31885 394
imp 31909 89
all 31910
imp 31911 89
imp 4396 31889
imp 31912 31913
+ 542 394
+ 31915 1
= 31916 17
imp 31917 89
all 31918
imp 31919 89
= 31916 5
imp 31921 89
all 31922
imp 31923 89
imp 123 31924
imp 31920 31925
all 31926
spec 140 2164 4018
spec 31927 127 31928
spec 31914 21787 31929
mp 31845 31930 4018
= 127 21787
imp 4135 4396
spec 125 127 4018
spec 31933 21787 31934
= 1 31849
spec 3 127 4018
refl 21787
law 31938
subst 31936 21787 127 31937 31939
mp 31932 31935 31940
mp 31908 31931 31941
mp 31876 31904 31942
mp 31853 31872 31943
mp 28301 28411 31944
mp 1714 31848 31945
intro 31946
= 30284 142
imp 31948 89
all 31949
imp 31950 89
= 31841 1782
imp 31952 89
all 31953
imp 31954 89
= 31885 1327
imp 31956 89
all 31957
imp 31958 89
+ 1327 1
= 31960 5
imp 31961 89
all 31962
imp 31963 89
imp 31964 31889
imp 31959 31965
spec 31927 1581 31928
spec 31966 127 31967
= 2164 1581
= 21764 1
imp 31970 31889
spec 125 2164 4018
spec 31971 1581 31972
= 1 1782
refl 1581
law 31975
subst 31974 1581 2164 4018 31976
mp 31969 31973 31977
mp 31955 31968 31978
= 30079 142
imp 31980 89
all 31981
imp 31982 89
= 30284 807
imp 31984 89
all 31985
imp 31986 89
= 31960 2011
imp 31988 89
all 31989
imp 31990 89
+ 2011 1
= 31992 5
imp 31993 89
all 31994
imp 31995 89
imp 31996 31964
imp 31991 31997
+ 1988 1
= 31999 17
imp 32000 89
all 32001
imp 32002 89
= 31999 5
imp 32004 89
all 32005
imp 32006 89
imp 123 32007
imp 32003 32008
all 32009
spec 140 1581 4018
spec 32010 1579 32011
spec 31998 127 32012
= 11127 542
imp 32014 89
all 32015
imp 32016 89
= 31960 2013
imp 32018 89
all 32019
imp 32020 89
imp 123 32021
imp 32017 32022
= 11132 549
imp 32024 89
all 32025
imp 32026 89
+ 3314 1
= 32028 1010
imp 32029 89
all 32030
imp 32031 89
imp 123 32032
imp 32027 32033
all 32034
= 8613 127
imp 32036 89
all 32037
imp 32038 89
+ 1981 1
= 32040 163
imp 32041 89
all 32042
imp 32043 89
imp 123 32044
imp 32039 32045
all 32046
all 32047
spec 172 142 4018
spec 32048 142 32049
spec 32035 1 32050
spec 32023 5 32051
spec 107 142 4018
mp 26203 32052 32053
imp 302 294
spec 221 5 4018
spec 32055 1 32056
mp 215 32057 4018
mp 219 32054 32058
mp 31987 32013 32059
= 1579 127
= 807 1
imp 32062 31996
spec 125 1579 4018
spec 32063 127 32064
mp 32061 32065 4018
mp 31983 32060 32066
mp 31951 31979 32067
mp 31845 31947 32068
mp 22827 4018 32069
intro 32070
= 3173 142
imp 32072 89
all 32073
imp 32074 89
spec 32073 1 4018
= 7270 21764
= 21893 5041
= 2013 142
imp 32078 32079
+ 1 3314
= 32081 13
= 3314 5
imp 32082 32083
all 32084
spec 46 1784 4018
spec 32085 127 32086
spec 32080 142 32087
= 21731 1
+ 807 1784
+ 2011 2013
= 32091 1
* 394 25
* 542 150
= 32094 1
= 32094 3173
refl 32093
law 32097
subst 32096 25 5 4018 32098
subst 32095 1782 21764 4018 32099
= 1 32094
* 542 128
+ 2011 3173
= 32102 32103
* 549 8
+ 1010 1012
= 32105 32106
all 32107
spec 74 394 4018
spec 32108 17 32109
spec 32104 1 32110
subst 32101 32093 32090 32111 32098
subst 32092 32093 21764 32100 32112
= 21731 21893
= 1 2011
refl 807
law 32116
subst 32115 807 142 4018 32117
refl 7270
law 32119
subst 32114 142 807 32118 32120
subst 32089 32090 21764 32113 32121
mp 32077 32088 32122
mp 22824 32076 32123
intro 32124
mp 32075 4018 32125
intro 32126
gen 32127
mp 122 4018 32128
intro 32129
dne 32130
mp 22827 4018 32131
intro 32132
mp 215 32071 32133
intro 32134
dne 32135
mp 22827 4018 32136
intro 32137
gen 32138
mp 31840 4018 32139
intro 32140
dne 32141
mp 4287 4018 32142
intro 32143
gen 32144
mp 271 4018 32145
intro 32146
dne 32147
intro 32148
intro 32149
gen 32150
gen 32151
gen 32152
mp 1764 31837 32153
intro 32154
imp 1727 89
all 32156
imp 32157 89
imp 30075 89
all 32159
imp 32160 89
spec 32159 1 4018
imp 1882 30075
imp 1918 30102
all 32164
imp 30195 30128
all 32166
all 32167
spec 1731 127 4018
spec 32168 17 32169
spec 32165 5 32170
spec 32163 1 32171
mp 1704 32172 4018
mp 1727 32162 32173
intro 32174
mp 32161 4018 32175
intro 32176
gen 32177
mp 1706 4018 32178
intro 32179
dne 32180
mp 32158 4018 32181
intro 32182
gen 32183
mp 1709 30703 32184
intro 32185
dne 32186
mp 1749 4018 32187
intro 32188
= 5 5
imp 206 32190
+ 59 17
= 32192 17
imp 32193 89
all 32194
imp 32195 89
imp 32196 89
imp 201 32197
imp 32198 89
imp 259 32199
imp 32200 89
imp 32191 32201
imp 32202 89
spec 1747 5 4018
intro 5113
mp 32191 4018 32205
mp 32200 32206 30765
intro 32207
mp 32203 32204 32208
intro 32209
mp 1749 4018 32210
intro 32211
mp 207 32189 32212
intro 32213
dne 32214
gen 32215
gen 32216
mp 1751 32155 32217
intro 32218
mp 1715 4018 30799
mp 453 4018 30793
spec 1718 5 4018
mp 1703 4018 30210
intro 32223
dne 32224
mp 1701 32222 32225
intro 32226
mp 1720 32221 32227
intro 32228
intro 32229
mp 1724 32220 32230
intro 32231
intro 32232
gen 32233
gen 32234
gen 32235
gen 32236
mp 1732 32219 32237
intro 32238
spec 367 1 4018
mp 259 32240 4018
imp 29990 89
all 32242
imp 32243 89
imp 30003 89
all 32245
imp 32246 89
+ 1454 5
= 32248 142
imp 32249 89
all 32250
imp 32251 89
imp 32252 89
imp 21041 32253
imp 32254 89
imp 32255 89
all 32256
spec 330 1 4018
spec 329 17 32258
+ 4656 1
= 32260 394
imp 32261 89
imp 3195 32262
imp 32263 89
imp 32264 89
all 32265
imp 32266 89
imp 32267 89
all 32268
imp 32269 89
+ 598 1
= 32271 542
imp 32272 89
imp 1198 32273
imp 32274 89
imp 32275 89
all 32276
imp 32277 89
imp 32278 89
all 32279
imp 32280 89
spec 32279 1 4018
imp 616 32250
imp 32283 89
spec 32265 5 4018
mp 32249 21070 4018
intro 32286
mp 32284 32285 32287
intro 32288
mp 32267 32282 32289
intro 32290
mp 32281 4018 32291
intro 32292
gen 32293
mp 32251 4018 32294
intro 32295
dne 32296
intro 32297
mp 32252 4018 4018
intro 32299
intro 32300
mp 32254 4018 32301
intro 32302
dne 32303
mp 32252 32298 32304
intro 32305
mp 21041 4018 4018
intro 32307
intro 32308
mp 32254 4018 32309
intro 32310
dne 32311
mp 21041 32306 32312
intro 32313
mp 32255 32314 4018
mp 32270 4018 32315
intro 32316
gen 32317
mp 32257 32259 32318
intro 32319
dne 32320
subst 32247 208 5 21365 32321
mp 32244 4018 32322
intro 32323
gen 32324
mp 211 32241 32325
intro 32326
dne 32327
intro 32328
gen 32329
gen 32330
mp 1713 32239 32331
intro 32332
mp 102 4018 22631
spec 92 1 4018
mp 92 4018 32335
intro 4018
intro 32337
gen 32338
mp 1692 32336 32339
intro 32340
mp 1695 32334 32341
intro 32342
gen 32343
mp 1699 32333 32344
intro 32345
spec 229 1 4018
spec 228 0 32347
mp 1687 32348 4018
mp 112 32349 4103
intro 32350
gen 32351
mp 1689 32346 32352
intro 32353
imp 446 1920
imp 1759 32355
spec 1651 5 4018
spec 32356 1 32357
mp 1675 4018 4018
intro 32359
intro 32360
mp 1677 4018 32361
intro 32362
dne 32363
mp 1672 4018 4018
intro 32365
intro 32366
mp 1674 32364 32367
intro 32368
dne 32369
spec 1671 5 32370
mp 1656 4018 4018
intro 32372
intro 32373
mp 1668 4018 32374
intro 32375
dne 32376
mp 1656 32371 32377
mp 1660 4018 4018
intro 32379
intro 32380
mp 1665 29959 32381
intro 32382
dne 32383
mp 1660 32378 32384
mp 1638 32358 32385
mp 1677 4018 30929
intro 32387
dne 32388
mp 527 29966 32389
mp 1674 32364 29949
intro 32391
dne 32392
mp 446 32390 32393
mp 298 32386 32394
intro 32395
intro 32396
gen 32397
gen 32398
gen 32399
gen 32400
mp 1684 32354 32401
intro 32402
spec 26561 1 26562
mp 1638 32404 4018
mp 207 32405 4018
mp 123 26011 32406
spec 1640 5 4203
mp 298 32408 4018
mp 2137 32409 4018
mp 219 32407 32410
mp 119 4018 32411
intro 32412
subst 119 0 5 7260 4018
intro 32414
= 48 17
imp 32416 89
all 32417
imp 32418 89
spec 1647 5 4018
subst 446 1 0 4018 4018
mp 32419 32420 32421
mp 1733 32415 32422
subst 755 1 5 32423 5438
mp 119 4018 32424
intro 32425
mp 207 32413 32426
intro 32427
dne 32428
mp 119 4018 32429
intro 32430
subst 1920 0 1 21200 4018
intro 32432
spec 1647 1 4018
subst 298 5 0 4018 4018
mp 1646 32434 32435
mp 206 32433 32436
mp 119 4018 32437
intro 32438
mp 2137 32431 32439
intro 32440
dne 32441
intro 32442
intro 32443
gen 32444
gen 32445
mp 1652 32403 32446
intro 32447
spec 49 1 4018
= 1 30225
refl 48
law 32451
subst 32450 48 5 4018 32452
subst 1920 48 0 32449 32453
mp 1733 4018 32454
intro 32455
gen 32456
mp 1645 4018 32457
intro 32458
dne 32459
intro 32460
gen 32461
mp 1648 32448 32462
intro 32463
= 29983 17
imp 32465 89
all 32466
imp 32467 89
= 128 163
imp 32469 89
all 32470
imp 32471 89
= 143 161
imp 32473 89
all 32474
imp 32475 89
= 162 5
imp 32477 89
all 32478
imp 32479 89
imp 32480 665
imp 32476 32481
spec 9412 70 9413
spec 32482 5 32483
= 143 1579
imp 32485 89
all 32486
imp 32487 89
imp 259 32488
spec 289 17 4018
spec 32489 1 32490
mp 259 32491 30702
mp 32472 32484 32492
imp 31087 32480
spec 125 70 4018
spec 32494 5 32495
mp 1635 32496 4018
mp 32468 32493 32497
intro 32498
= 163 268
subst 32500 1 0 4018 22348
subst 31087 23300 0 28438 32501
subst 1920 70 0 32502 31100
mp 1733 4018 32503
intro 32504
mp 207 32499 32505
mp 132 4018 32506
intro 32507
gen 32508
mp 1637 4018 32509
intro 32510
dne 32511
intro 32512
intro 32513
gen 32514
gen 32515
mp 1642 32464 32516
intro 32517
mp 1622 4018 18421
intro 32519
dne 32520
mp 1476 18410 32521
intro 32522
mp 1620 4018 4018
intro 32524
intro 32525
mp 1622 4018 32526
intro 32527
dne 32528
mp 1620 32523 32529
intro 32530
mp 1623 4018 4018
intro 32532
intro 32533
mp 1625 4018 32534
intro 32535
dne 32536
mp 1623 32531 32537
intro 32538
mp 1625 4018 6760
intro 32540
dne 32541
mp 780 32539 32542
intro 32543
mp 1626 32544 4018
mp 3369 4018 32545
intro 32546
gen 32547
mp 1628 4018 32548
intro 32549
dne 32550
mp 2793 4018 32551
intro 32552
gen 32553
mp 1631 4018 32554
intro 32555
dne 32556
intro 32557
gen 32558
mp 1634 32518 32559
intro 32560
mp 1607 4018 4018
intro 32562
intro 32563
mp 1609 4018 32564
intro 32565
dne 32566
= 748 51
imp 32568 89
all 32569
imp 32570 89
spec 196 51 4018
= 2 51
imp 32573 89
all 32574
imp 32575 89
imp 112 752
imp 1563 32577
imp 123 752
imp 2233 32579
all 32580
spec 140 747 4018
spec 32581 0 32582
spec 32578 51 32583
mp 1563 4018 4018
intro 32585
intro 32586
mp 1569 4018 32587
intro 32588
dne 32589
mp 1563 32584 32590
spec 112 51 4018
mp 32576 32591 32592
mp 32571 32572 32593
intro 32594
mp 1589 4018 4018
intro 32596
intro 32597
mp 1591 4018 32598
intro 32599
dne 32600
mp 1589 32595 32601
intro 32602
mp 1591 4018 21144
intro 32604
dne 32605
mp 1577 32603 32606
intro 32607
mp 1592 4018 4018
intro 32609
intro 32610
mp 1594 4018 32611
intro 32612
dne 32613
mp 1592 32608 32614
intro 32615
mp 1570 4018 4018
intro 32617
intro 32618
mp 1594 4018 32619
intro 32620
dne 32621
mp 1570 32616 32622
intro 32623
mp 1595 32624 4018
intro 32625
mp 1597 4018 16740
intro 32627
dne 32628
mp 453 32626 32629
intro 32630
mp 523 4018 4018
intro 32632
intro 32633
mp 1597 4018 32634
intro 32635
dne 32636
mp 523 32631 32637
intro 32638
mp 1598 4018 4018
intro 32640
intro 32641
mp 1600 4018 32642
intro 32643
dne 32644
mp 1598 32639 32645
intro 32646
mp 1595 4018 4018
intro 32648
intro 32649
mp 1600 4018 32650
intro 32651
dne 32652
mp 1595 32647 32653
intro 32654
mp 1601 32655 4018
mp 89 4018 32656
intro 32657
gen 32658
mp 1603 4018 32659
intro 32660
dne 32661
intro 32662
mp 1606 32567 32663
intro 32664
gen 32665
gen 32666
mp 1613 32561 32667
intro 32668
mp 1543 4018 4018
intro 32670
intro 32671
mp 1545 4018 32672
intro 32673
dne 32674
mp 1543 18410 32675
intro 32676
mp 1545 4018 18421
intro 32678
dne 32679
mp 1476 32677 32680
intro 32681
mp 1546 4018 4018
intro 32683
intro 32684
mp 1548 4018 32685
intro 32686
dne 32687
mp 1546 32682 32688
intro 32689
mp 1548 4018 6760
intro 32691
dne 32692
mp 780 32690 32693
intro 32694
mp 1549 32695 4018
mp 3369 4018 32696
intro 32697
gen 32698
mp 1551 4018 32699
intro 32700
dne 32701
mp 2793 4018 32702
intro 32703
gen 32704
mp 1554 4018 32705
intro 32706
dne 32707
intro 32708
gen 32709
gen 32710
gen 32711
mp 1559 32669 32712
intro 32713
imp 5453 89
= 127 601
imp 32716 89
imp 4334 32717
imp 32718 89
imp 32719 89
all 32720
imp 32721 89
s 5576
= 7 32723
imp 32724 89
all 32725
imp 32726 89
* 1 32723
+ 32728 5
= 127 32729
imp 32730 89
all 32731
imp 32732 89
imp 32733 89
imp 32727 32734
imp 32735 89
imp 32736 89
all 32737
imp 6045 89
all 32739
imp 32740 89
all 32741
spec 365 5 4018
spec 32742 1 32743
spec 363 127 32744
= 142 5563
imp 32746 89
imp 4606 32747
imp 32748 89
imp 32749 89
all 32750
imp 32751 89
spec 32750 1 4018
= 142 773
imp 32754 89
all 32755
imp 32756 89
imp 32757 89
imp 771 32758
imp 32759 89
= 542 348
imp 32761 89
all 32762
imp 32763 89
imp 32764 89
imp 337 32765
imp 32766 89
= 542 1399
imp 32768 89
all 32769
imp 32770 89
imp 32771 89
imp 1397 32772
imp 32773 89
imp 32767 32774
imp 3974 32775
all 32776
all 32777
= 184 1214
imp 32779 89
all 32780
imp 32781 89
+ 1219 17
= 142 32783
imp 32784 89
all 32785
imp 32786 89
imp 32787 89
imp 32782 32788
imp 32789 89
imp 32790 89
imp 32778 32791
imp 32792 89
imp 32793 89
imp 32760 32794
imp 32795 89
imp 32796 89
all 32797
imp 32798 89
spec 4332 17 4018
= 748 6114
imp 32801 89
all 32802
imp 32803 89
+ 6119 51
= 127 32805
imp 32806 89
all 32807
imp 32808 89
imp 32809 89
imp 32804 32810
imp 32811 89
* 1391 142
s 32813
= 1390 32814
imp 32815 89
all 32816
imp 32817 89
* 1 32814
+ 32819 1388
= 394 32820
imp 32821 89
all 32822
imp 32823 89
imp 32824 89
imp 32818 32825
imp 32826 89
imp 3863 32827
imp 1426 32828
all 32829
all 32830
imp 32831 32737
imp 32832 89
imp 32833 89
imp 32812 32834
imp 32835 89
spec 32797 5 4018
mp 32812 4018 4018
= 695 3348
imp 32839 89
all 32840
imp 32841 89
= 6227 19157
imp 32843 89
all 32844
imp 32845 89
+ 19162 4656
= 542 32847
imp 32848 89
all 32849
imp 32850 89
imp 32851 89
imp 32846 32852
imp 32853 89
imp 6869 32854
imp 32842 32855
* 1391 542
s 32857
= 1390 32858
imp 32859 89
all 32860
imp 32861 89
* 1 32858
+ 32863 1388
= 549 32864
imp 32865 89
all 32866
imp 32867 89
imp 32868 89
imp 32862 32869
imp 32870 89
imp 558 32871
imp 5532 32872
all 32873
spec 32874 5 4018
spec 32856 1 32875
imp 11171 6198
imp 30313 32877
spec 7200 542 7201
spec 32878 1069 32879
mp 1426 32880 4018
mp 11157 32881 16569
mp 5360 32876 32882
mp 3863 32883 4018
intro 32884
intro 32885
gen 32886
gen 32887
mp 32831 4018 32888
mp 32736 32889 4018
intro 32890
mp 32833 32838 32891
intro 32892
mp 32836 32837 32893
intro 32894
mp 32799 32800 32895
intro 32896
mp 4334 4018 32897
+ 896 1
* 1053 17
s 32900
= 32899 32901
imp 32902 89
all 32903
imp 32904 89
* 1 32901
+ 32906 895
= 127 32907
imp 32908 89
all 32909
imp 32910 89
imp 32911 89
imp 32905 32912
imp 32913 89
= 592 32901
imp 32915 89
all 32916
imp 32917 89
+ 32906 142
= 127 32919
imp 32920 89
all 32921
imp 32922 89
imp 32923 89
imp 32918 32924
imp 32925 89
= 7 17908
imp 32927 89
all 32928
imp 32929 89
+ 17913 5
= 142 32931
imp 32932 89
all 32933
imp 32934 89
imp 32935 89
imp 32930 32936
imp 32937 89
imp 32938 4135
imp 18177 32939
= 184 18179
imp 32941 89
all 32942
imp 32943 89
+ 18184 17
= 394 32945
imp 32946 89
all 32947
imp 32948 89
imp 32949 89
imp 32944 32950
imp 32951 89
imp 18204 119
imp 32952 32953
all 32954
imp 6869 119
imp 6857 32956
all 32957
all 32958
= 549 492
imp 32960 89
all 32961
imp 32962 89
imp 32963 89
imp 490 32964
imp 32965 89
= 549 647
imp 32967 89
all 32968
imp 32969 89
imp 32970 89
imp 646 32971
imp 32972 89
imp 32973 119
imp 32966 32974
all 32975
all 32976
all 32977
spec 660 17 4018
spec 32978 5 32979
spec 32959 591 32980
spec 32955 127 32981
spec 32940 601 32982
mp 32926 32983 4018
= 1345 593
imp 32985 89
all 32986
imp 32987 89
= 3302 1069
imp 32989 89
all 32990
imp 32991 89
= 7 17893
imp 32993 89
all 32994
imp 32995 89
+ 17898 5
= 142 32997
imp 32998 89
all 32999
imp 33000 89
imp 33001 89
imp 32996 33002
imp 33003 89
+ 1214 1
= 33005 17908
imp 33006 89
all 33007
imp 33008 89
+ 17913 1213
= 142 33010
imp 33011 89
all 33012
imp 33013 89
imp 33014 89
imp 33009 33015
imp 33016 89
imp 33004 33017
imp 32992 33018
imp 5360 32828
all 33020
spec 33021 142 4018
spec 33019 1 33022
spec 107 591 4018
mp 32988 33023 33024
mp 32736 33025 4018
mp 32914 32984 33026
mp 32716 32898 33027
intro 33028
mp 32719 32753 33029
intro 33030
mp 32752 4018 33031
intro 33032
gen 33033
mp 32738 32745 33034
intro 33035
dne 33036
intro 33037
mp 1412 4018 18305
intro 33039
dne 33040
mp 1194 33038 33041
intro 33042
mp 1410 4018 4018
intro 33044
intro 33045
mp 1412 4018 33046
intro 33047
dne 33048
mp 1410 33043 33049
intro 33050
mp 1413 4018 4018
intro 33052
intro 33053
mp 1415 4018 33054
intro 33055
dne 33056
mp 1413 33051 33057
intro 33058
mp 1415 4018 6760
intro 33060
dne 33061
mp 780 33059 33062
intro 33063
mp 1416 33064 4018
mp 32722 4018 33065
intro 33066
gen 33067
mp 1418 4018 33068
intro 33069
dne 33070
mp 32715 4018 33071
intro 33072
gen 33073
mp 1421 4018 33074
intro 33075
dne 33076
intro 33077
gen 33078
gen 33079
mp 1464 32714 33080
intro 33081
imp 19806 89
imp 19845 17880
imp 33084 89
imp 33085 89
imp 19834 33086
imp 33087 89
imp 33088 89
all 33089
imp 33090 89
imp 33091 89
all 33092
imp 33093 89
imp 19845 17922
imp 33095 89
imp 33096 89
imp 17906 33097
imp 33098 89
imp 33099 89
all 33100
imp 33101 89
imp 33102 89
all 33103
spec 1199 127 4018
mp 17936 33105 17727
imp 4418 20266
imp 33107 89
imp 33108 89
imp 780 33109
imp 33110 89
imp 33111 89
all 33112
imp 33113 89
imp 33114 89
all 33115
imp 33116 89
imp 20346 3019
imp 20348 753
imp 33119 89
imp 33118 33120
imp 33121 89
imp 33122 11804
imp 33123 89
imp 33124 89
imp 33117 33125
imp 33126 89
imp 33127 89
all 33128
imp 33129 89
imp 33130 89
all 33131
imp 33132 89
imp 11852 20280
imp 33134 89
imp 33135 89
imp 780 33136
imp 33137 89
imp 33138 89
all 33139
imp 33140 89
imp 33141 89
all 33142
imp 33143 89
imp 20390 2981
imp 20393 753
imp 33146 89
imp 33145 33147
imp 33148 89
imp 33149 12186
imp 33150 89
imp 33151 89
imp 33144 33152
imp 33153 89
imp 33154 89
all 33155
imp 33156 89
imp 33157 89
all 33158
imp 33159 89
imp 18014 20266
imp 33161 89
imp 33162 89
imp 780 33163
imp 33164 89
imp 33165 89
all 33166
imp 33167 89
imp 33168 89
all 33169
imp 33170 89
imp 33122 18027
imp 33172 89
imp 33173 89
imp 33171 33174
imp 33175 89
imp 33176 89
all 33177
imp 33178 89
spec 33158 5 4018
spec 33177 1 4018
imp 9500 18059
imp 33182 89
imp 33183 89
imp 6603 33184
imp 33185 89
imp 33186 89
all 33187
imp 33188 89
imp 33189 89
all 33190
imp 33191 89
imp 1515 33192
all 33193
imp 33194 89
imp 18051 33195
imp 33196 89
imp 33197 89
imp 18044 33198
imp 33199 89
imp 33200 89
all 33201
imp 33202 89
spec 19832 127 4018
imp 1282 18095
imp 33205 89
imp 33206 89
imp 6592 33207
imp 33208 89
imp 33209 89
all 33210
imp 33211 89
imp 33212 89
all 33213
imp 33214 89
imp 833 33215
all 33216
imp 33217 89
imp 17906 33218
imp 33219 89
imp 33220 89
imp 6089 33221
imp 33222 89
spec 33201 17 4018
imp 9500 18133
imp 33225 89
imp 33226 89
imp 6829 33227
imp 33228 89
imp 33229 89
all 33230
imp 33231 89
imp 33232 89
all 33233
imp 33234 89
imp 3356 33235
spec 33236 1 4018
mp 7531 33237 18152
intro 33238
gen 33239
mp 33217 18117 33240
intro 33241
mp 33220 18116 33242
intro 33243
mp 33223 33224 33244
intro 33245
mp 33203 33204 33246
intro 33247
mp 19834 4018 33248
mp 19845 4018 4018
mp 17879 33250 18241
intro 33251
mp 33085 33249 33252
intro 33253
mp 33088 33181 33254
intro 33255
mp 33179 33180 33256
intro 33257
intro 33258
mp 33095 4018 18253
intro 33260
dne 33261
mp 17921 33259 33262
intro 33263
intro 33250
intro 33265
mp 33095 4018 33266
intro 33267
dne 33268
mp 19845 33264 33269
intro 33270
mp 33096 4018 4018
intro 33272
intro 33273
mp 33098 4018 33274
intro 33275
dne 33276
mp 33096 33271 33277
intro 33278
mp 33098 4018 18275
intro 33280
dne 33281
mp 17906 33279 33282
intro 33283
mp 33099 33284 4018
mp 33160 4018 33285
intro 33286
gen 33287
mp 33101 4018 33288
intro 33289
dne 33290
mp 33133 4018 33291
intro 33292
gen 33293
mp 33104 33106 33294
intro 33295
dne 33296
intro 33297
mp 1200 4018 4018
intro 33299
intro 33300
mp 1202 4018 33301
intro 33302
dne 33303
mp 1200 33298 33304
intro 33305
mp 1202 4018 18305
intro 33307
dne 33308
mp 1194 33306 33309
intro 33310
mp 1203 4018 4018
intro 33312
intro 33313
mp 1205 4018 33314
intro 33315
dne 33316
mp 1203 33311 33317
intro 33318
mp 1205 4018 6760
intro 33320
dne 33321
mp 780 33319 33322
intro 33323
mp 1206 33324 4018
mp 33094 4018 33325
intro 33326
gen 33327
mp 1208 4018 33328
intro 33329
dne 33330
mp 33083 4018 33331
intro 33332
gen 33333
mp 1211 4018 33334
intro 33335
dne 33336
intro 33337
gen 33338
gen 33339
gen 33340
gen 33341
mp 1383 33082 33342
intro 33343
imp 1212 89
all 33345
imp 33346 89
imp 1176 33347
all 33348
imp 1555 89
all 33350
imp 33351 89
ind 1176
spec 33350 51 4018
imp 1507 837
imp 33355 89
imp 33356 89
all 33357
imp 33358 89
imp 33359 843
imp 33359 89
imp 33361 753
imp 33362 89
imp 33360 33363
imp 33364 89
imp 33365 867
imp 33366 89
imp 33367 89
imp 499 33368
imp 33369 89
imp 33370 89
all 33371
imp 33372 89
imp 33373 89
all 33374
imp 33375 89
imp 784 33376
all 33377
imp 33378 89
imp 780 33379
imp 33380 89
imp 33381 89
imp 780 33382
imp 33383 89
imp 33384 89
all 33385
imp 33386 89
imp 33387 89
all 33388
imp 33389 89
spec 893 5 4018
spec 33390 1 33391
mp 892 33354 33392
intro 33393
mp 33352 33353 33394
imp 5387 1076
imp 33396 89
imp 33397 89
imp 780 33398
imp 33399 89
imp 33400 89
all 33401
imp 33402 89
imp 33403 89
all 33404
imp 33405 89
imp 33406 89
all 33407
imp 33408 89
imp 1049 89
all 33410
imp 20940 89
imp 33411 89
imp 20940 21640
imp 33412 18480
imp 33415 89
imp 33414 33416
imp 33417 89
spec 33410 51 4018
mp 20940 4018 4018
intro 33420
dne 33421
intro 33422
mp 33414 4018 33423
mp 33415 33424 18491
intro 33425
mp 33418 33419 33426
intro 33427
mp 33413 4018 33428
intro 33429
imp 20940 32190
imp 33412 2793
imp 33432 89
imp 33431 33433
imp 33434 89
spec 33410 5 4018
mp 33431 4018 32205
mp 33432 33437 33423
intro 33438
mp 33435 33436 33439
intro 33440
mp 33413 4018 33441
intro 33442
mp 33412 33430 33443
intro 33444
dne 33445
imp 19820 89
all 33447
imp 33448 89
spec 33447 59 4018
imp 4799 1296
imp 33451 89
imp 33452 89
imp 780 33453
imp 33454 89
imp 33455 89
all 33456
imp 33457 89
imp 33458 89
all 33459
imp 33460 89
imp 18558 19809
imp 33462 89
imp 33463 89
imp 780 33464
imp 33465 89
imp 33466 89
all 33467
imp 33468 89
imp 33469 89
all 33470
imp 33471 89
imp 1365 33472
imp 33461 33473
imp 3356 9511
all 33475
imp 33476 89
imp 18583 33477
imp 33478 89
imp 33479 89
imp 780 33480
imp 33481 89
imp 33482 89
all 33483
imp 33484 89
imp 33485 89
all 33486
imp 33487 89
imp 19796 33488
imp 19768 33489
all 33490
imp 913 3487
all 33492
imp 33493 89
imp 909 33494
imp 33495 89
imp 33496 89
imp 780 33497
imp 33498 89
imp 33499 89
all 33500
imp 33501 89
imp 33502 89
all 33503
imp 33504 89
imp 1073 3487
all 33506
imp 33507 89
imp 1068 33508
imp 33509 89
imp 33510 89
imp 780 33511
imp 33512 89
imp 33513 89
all 33514
imp 33515 89
imp 33516 89
all 33517
imp 33518 89
imp 1530 33519
imp 33505 33520
all 33521
all 33522
imp 7706 959
imp 33524 89
imp 33525 89
all 33526
imp 33527 89
imp 33528 843
imp 33528 89
imp 33530 753
imp 33531 89
imp 33529 33532
imp 33533 89
imp 33534 867
imp 33535 89
imp 33536 89
imp 499 33537
imp 33538 89
imp 33539 89
all 33540
imp 33541 89
imp 33542 89
all 33543
imp 33544 89
imp 913 33545
all 33546
imp 33547 89
imp 909 33548
imp 33549 89
imp 33550 89
imp 780 33551
imp 33552 89
imp 33553 89
all 33554
imp 33555 89
imp 33556 89
all 33557
imp 33558 89
imp 1125 1038
imp 33560 89
imp 33561 89
all 33562
imp 33563 89
imp 33564 843
imp 33564 89
imp 33566 753
imp 33567 89
imp 33565 33568
imp 33569 89
imp 1073 33545
all 33571
imp 33572 89
imp 1068 33573
imp 33574 89
imp 33575 89
imp 780 33576
imp 33577 89
imp 33578 89
all 33579
imp 33580 89
imp 33581 89
all 33582
imp 33583 89
imp 33570 33584
imp 33559 33585
all 33586
all 33587
all 33588
spec 1093 142 4018
spec 33589 127 33590
spec 33523 17 33591
spec 33491 5 33592
spec 33474 1 33593
mp 995 33594 4018
mp 1049 33595 4018
mp 1087 33450 33596
intro 33597
mp 33449 4018 33598
intro 33599
gen 33600
mp 33411 33446 33601
intro 33602
dne 33603
mp 33409 4018 33604
intro 33605
gen 33606
mp 1175 4018 33607
intro 33608
dne 33609
intro 33610
gen 33611
mp 33349 33395 33612
gen 33613
gen 33614
mp 1179 33344 33615
intro 33616
imp 18669 19809
imp 33618 89
imp 33619 89
imp 780 33620
imp 33621 89
imp 33622 89
all 33623
imp 33624 89
imp 33625 89
all 33626
imp 33627 89
imp 18694 33477
imp 33629 89
imp 33630 89
imp 780 33631
imp 33632 89
imp 33633 89
all 33634
imp 33635 89
imp 33636 89
all 33637
imp 33638 89
imp 3702 3487
all 33640
imp 33641 89
imp 18744 33642
imp 33643 89
imp 33644 89
imp 780 33645
imp 33646 89
imp 33647 89
all 33648
imp 33649 89
imp 33650 89
all 33651
imp 33652 89
imp 2837 10017
all 33654
imp 33655 89
imp 18772 33656
imp 33657 89
imp 33658 89
imp 780 33659
imp 33660 89
imp 33661 89
all 33662
imp 33663 89
imp 33664 89
all 33665
imp 33666 89
imp 3476 18801
imp 33668 89
imp 33669 89
imp 18390 33670
imp 33671 89
imp 33672 89
all 33673
imp 33674 89
imp 33675 89
all 33676
imp 33677 89
imp 3702 33678
all 33679
imp 33680 89
imp 18793 33681
imp 33682 89
imp 33683 89
imp 6038 33684
imp 33685 89
imp 33686 89
all 33687
imp 33688 89
spec 33665 5 4018
spec 33687 1 4018
imp 9500 18095
imp 33692 89
imp 33693 89
imp 6592 33694
imp 33695 89
imp 33696 89
all 33697
imp 33698 89
imp 33699 89
all 33700
imp 3476 18133
imp 33702 89
imp 33703 89
imp 6829 33704
imp 33705 89
imp 33706 89
all 33707
imp 33708 89
imp 33709 89
all 33710
imp 33711 89
imp 1133 33712
spec 33713 1 4018
mp 1515 33714 4018
= 1345 1242
imp 33716 89
all 33717
imp 33718 89
imp 33719 3462
imp 33720 89
imp 33721 89
imp 12090 33722
imp 33723 89
imp 33724 89
all 33725
imp 33726 89
imp 33727 1359
imp 33727 89
imp 33729 753
imp 33730 89
imp 33728 33731
imp 33732 89
imp 33733 18899
imp 33734 89
imp 33735 89
imp 18876 33736
imp 33737 89
imp 33738 89
all 33739
imp 33740 89
imp 33741 89
all 33742
imp 33743 89
= 3279 3436
imp 33745 89
all 33746
imp 33747 89
imp 33748 89
imp 3277 33749
imp 33750 89
+ 3314 7690
= 33752 7693
imp 33753 89
all 33754
imp 33755 89
imp 33756 89
all 33757
imp 33758 89
imp 33759 89
imp 7688 33760
imp 33761 89
imp 33762 89
imp 33751 33763
imp 33764 89
= 3302 3421
imp 33766 89
all 33767
imp 33768 89
imp 33769 7568
imp 33770 89
imp 33771 89
imp 33765 33772
imp 33773 89
imp 33774 89
all 33775
imp 33776 89
imp 33777 3102
imp 33777 89
imp 33779 753
imp 33780 89
imp 33778 33781
imp 33782 89
imp 33783 18947
imp 33784 89
imp 33785 89
imp 18925 33786
imp 33787 89
imp 33788 89
all 33789
imp 33790 89
imp 33791 89
all 33792
imp 33793 89
imp 33733 18985
imp 33795 89
imp 33796 89
imp 18970 33797
imp 33798 89
imp 33799 89
all 33800
imp 33801 89
spec 33792 5 4018
spec 33800 1 4018
mp 9500 4018 4018
mp 866 33805 19089
intro 33806
mp 9502 19035 33807
intro 33808
mp 9505 33804 33809
intro 33810
mp 33802 33803 33811
intro 33812
intro 33813
mp 33692 4018 19101
intro 33815
dne 33816
mp 18094 33814 33817
intro 33818
intro 33805
intro 33820
mp 33692 4018 33821
intro 33822
dne 33823
mp 9500 33819 33824
intro 33825
mp 33693 4018 4018
intro 33827
intro 33828
mp 33695 4018 33829
intro 33830
dne 33831
mp 33693 33826 33832
intro 33833
mp 33695 4018 19124
intro 33835
dne 33836
mp 6592 33834 33837
intro 33838
mp 33696 33839 4018
mp 33794 4018 33840
intro 33841
gen 33842
mp 33698 4018 33843
intro 33844
dne 33845
mp 33744 4018 33846
intro 33847
gen 33848
mp 33701 33715 33849
intro 33850
dne 33851
intro 33852
mp 1515 33853 19152
mp 9511 4018 33854
intro 33855
imp 3476 19171
imp 33857 89
imp 33858 89
imp 6857 33859
imp 33860 89
imp 33861 89
all 33862
imp 33863 89
imp 33864 89
all 33865
imp 33866 89
imp 20461 2921
imp 20464 753
imp 33869 89
imp 33868 33870
imp 33871 89
imp 33872 19223
imp 33873 89
imp 33874 89
imp 19198 33875
imp 33876 89
imp 33877 89
all 33878
imp 33879 89
= 12271 1242
imp 33881 89
all 33882
imp 33883 89
imp 33884 89
imp 12269 33885
imp 33886 89
+ 12279 7381
= 33888 7384
imp 33889 89
all 33890
imp 33891 89
imp 33892 89
all 33893
imp 33894 89
imp 33895 89
imp 7380 33896
imp 33897 89
imp 33898 89
imp 33887 33899
imp 33900 89
= 12294 929
imp 33902 89
all 33903
imp 33904 89
imp 33905 7324
imp 33906 89
imp 33907 89
imp 33901 33908
imp 33909 89
imp 33910 89
all 33911
imp 33912 89
imp 33913 3069
imp 33913 89
imp 33915 753
imp 33916 89
imp 33914 33917
imp 33918 89
imp 33919 19269
imp 33920 89
imp 33921 89
imp 19246 33922
imp 33923 89
imp 33924 89
all 33925
imp 33926 89
imp 33927 89
spec 33928 542 4018
= 394 549
imp 20390 33930
imp 20393 14468
imp 33932 89
imp 33931 33933
imp 33934 89
imp 33935 19316
imp 33936 89
imp 33937 89
imp 19294 33938
imp 33939 89
spec 33878 394 4018
mp 33935 4018 4018
mp 19315 33942 4018
intro 33943
mp 33937 19374 33944
intro 33945
mp 33940 33941 33946
intro 33947
mp 33880 33929 33948
intro 33949
subst 33867 549 1 19183 33950
mp 9511 4018 33951
intro 33952
mp 16175 33856 33953
intro 33954
dne 33955
intro 33956
gen 33957
mp 33476 18837 33958
intro 33959
mp 33630 18836 33960
intro 33961
mp 33633 33691 33962
intro 33963
mp 33689 33690 33964
intro 33965
intro 33966
mp 18708 33967 19406
intro 33968
mp 18694 33969 19413
intro 33970
mp 18711 33971 4018
mp 33667 4018 33972
intro 33973
gen 33974
mp 18713 4018 33975
intro 33976
dne 33977
mp 33653 4018 33978
intro 33979
gen 33980
mp 18716 18730 33981
intro 33982
dne 33983
intro 33984
mp 983 4018 4018
intro 33986
intro 33987
mp 985 4018 33988
intro 33989
dne 33990
mp 983 33985 33991
intro 33992
mp 985 4018 19440
intro 33994
dne 33995
mp 909 33993 33996
intro 33997
mp 986 4018 4018
intro 33999
intro 34000
mp 988 4018 34001
intro 34002
dne 34003
mp 986 33998 34004
intro 34005
mp 988 4018 6760
intro 34007
dne 34008
mp 780 34006 34009
intro 34010
mp 989 34011 4018
mp 33639 4018 34012
intro 34013
gen 34014
mp 991 4018 34015
intro 34016
dne 34017
mp 33628 4018 34018
intro 34019
gen 34020
mp 994 4018 34021
intro 34022
dne 34023
intro 34024
intro 34025
gen 34026
gen 34027
gen 34028
gen 34029
gen 34030
mp 1094 33617 34031
intro 34032
= 790 549
imp 34034 89
all 34035
imp 34036 89
imp 34037 89
imp 788 34038
imp 34039 89
+ 807 1328
= 34041 1331
imp 34042 89
all 34043
imp 34044 89
imp 34045 89
all 34046
imp 34047 89
imp 34048 89
imp 1326 34049
imp 34050 89
imp 34051 89
imp 34040 34052
imp 34053 89
= 592 542
imp 34055 89
all 34056
imp 34057 89
imp 34058 1350
imp 34059 89
imp 34060 89
imp 34054 34061
imp 34062 89
imp 34063 89
all 34064
imp 34065 89
imp 34066 843
imp 34066 89
imp 34068 753
imp 34069 89
imp 34067 34070
imp 34071 89
imp 34072 19500
imp 34073 89
imp 34074 89
imp 19486 34075
imp 34076 89
imp 34077 89
all 34078
imp 34079 89
imp 34080 89
all 34081
imp 34082 89
imp 784 34083
all 34084
imp 34085 89
imp 7019 34086
imp 34087 89
imp 34088 89
imp 7019 34089
imp 34090 89
imp 34091 89
all 34092
imp 34093 89
spec 890 51 4018
imp 1049 19554
imp 34096 89
imp 34097 89
imp 19538 34098
imp 34099 89
imp 34100 89
all 34101
imp 34102 89
imp 34103 89
all 34104
imp 34105 89
imp 784 34106
all 34107
imp 34108 89
imp 7062 34109
imp 34110 89
imp 34111 89
imp 7062 34112
imp 34113 89
spec 34092 51 4018
mp 34108 19585 19597
intro 34116
mp 34111 19585 34117
intro 34118
mp 34114 34115 34119
intro 34120
mp 34094 34095 34121
intro 34122
gen 34123
gen 34124
mp 894 34033 34125
intro 34126
spec 21641 1 21642
mp 760 4018 21193
intro 34129
dne 34130
mp 752 34128 34131
mp 4028 34132 25945
intro 34133
intro 34134
gen 34135
mp 765 34127 34136
intro 34137
intro 34131
gen 34139
mp 763 34138 34140
intro 34141
imp 393 298
imp 259 34143
all 34144
= 26204 5
imp 34146 89
all 34147
imp 34148 89
imp 34149 89
imp 34145 34150
imp 34151 89
imp 34152 89
imp 259 34153
imp 34154 89
imp 34155 89
all 34156
+ 542 127
+ 34158 1
= 34159 5
imp 34160 89
all 34161
imp 34162 89
imp 34163 89
imp 301 34164
imp 34165 89
imp 34166 89
imp 259 34167
imp 34168 89
imp 34169 89
all 34170
imp 34171 89
spec 311 128 4018
spec 34172 5 34173
imp 3852 355
imp 1426 34175
all 34176
all 34177
imp 34178 89
imp 909 34179
imp 34180 89
imp 34181 89
all 34182
imp 34183 89
imp 34184 89
all 34185
imp 34186 89
imp 729 680
imp 713 34188
all 34189
all 34190
imp 34191 89
all 34192
= 8 394
imp 34194 89
all 34195
imp 34196 89
imp 34197 298
imp 259 34198
all 34199
imp 3852 680
imp 1426 34201
all 34202
all 34203
imp 34204 89
all 34205
imp 34206 89
imp 17618 34207
imp 34200 34208
imp 259 34209
imp 6298 680
imp 541 34211
all 34212
all 34213
imp 34214 89
all 34215
imp 34216 89
imp 11136 34217
imp 301 34218
imp 259 34219
all 34220
= 914 551
imp 34222 89
all 34223
imp 34224 89
imp 34225 89
imp 548 34226
imp 34227 89
imp 34228 680
imp 541 34229
all 34230
all 34231
imp 34232 89
all 34233
imp 34234 89
imp 11171 34235
imp 301 34236
imp 259 34237
all 34238
all 34239
spec 693 142 4018
spec 34240 127 34241
spec 34221 17 34242
spec 34210 1 34243
mp 259 34244 4018
mp 34145 34245 4018
= 4392 21721
imp 34247 89
all 34248
imp 34249 89
= 11127 34158
imp 34251 89
all 34252
imp 34253 89
imp 34163 17618
imp 34254 34255
= 11132 17
imp 34257 89
all 34258
imp 34259 89
imp 123 11136
imp 34260 34261
all 34262
spec 140 142 4018
spec 34263 5168 34264
spec 34256 1 34265
= 5168 5168
spec 34248 5 4018
refl 5168
law 34269
mp 34267 34268 34270
intro 34271
mp 34250 34266 34272
mp 34149 34273 4018
mp 4396 34246 34274
imp 6298 355
imp 3974 34276
all 34277
all 34278
imp 34279 89
imp 4799 34280
imp 34281 89
imp 34282 89
all 34283
imp 34284 89
imp 34285 89
all 34286
imp 34287 89
= 592 5805
imp 34289 89
all 34290
imp 34291 89
* 1 5805
+ 34293 142
= 5 34294
imp 34295 89
all 34296
imp 34297 89
imp 34298 89
imp 34292 34299
imp 34300 89
= 142 5907
imp 34302 89
all 34303
imp 34304 89
imp 34305 89
imp 5905 34306
imp 34307 89
= 127 5907
imp 34309 89
all 34310
imp 34311 89
imp 34312 89
imp 5905 34313
imp 34314 89
imp 34308 34315
imp 1426 34316
all 34317
all 34318
imp 34319 89
imp 34301 34320
imp 34321 89
imp 34322 89
all 34323
imp 34197 446
imp 259 34325
all 34326
imp 30501 527
imp 259 34328
all 34329
* 1069 142
s 34331
= 184 34332
imp 34333 89
all 34334
imp 34335 89
* 1 34332
+ 34337 17
= 5 34338
imp 34339 89
all 34340
imp 34341 89
imp 34342 89
imp 34336 34343
imp 34344 89
= 394 551
imp 34346 89
all 34347
imp 34348 89
imp 34349 89
imp 548 34350
imp 34351 89
imp 34352 565
imp 3974 34353
all 34354
all 34355
imp 34356 89
imp 34345 34357
imp 34358 89
imp 34359 89
all 34360
imp 34361 89
imp 294 34362
imp 34330 34363
imp 523 34364
imp 294 398
imp 259 34366
all 34367
= 5 6850
imp 34369 89
all 34370
imp 34371 89
imp 34372 89
imp 6848 34373
imp 34374 89
= 542 722
imp 34376 89
all 34377
imp 34378 89
imp 34379 89
imp 719 34380
imp 34381 89
= 127 722
imp 34383 89
all 34384
imp 34385 89
imp 34386 89
imp 719 34387
imp 34388 89
imp 34382 34389
imp 541 34390
all 34391
all 34392
imp 34393 89
imp 34375 34394
imp 34395 89
imp 34396 89
all 34397
imp 34398 89
imp 393 34399
imp 34368 34400
imp 389 34401
all 34402
spec 581 1 4018
spec 580 5 34404
spec 34403 127 34405
spec 34365 17 34406
mp 255 34407 4018
mp 34327 34408 4018
= 34159 17
imp 34410 89
all 34411
imp 34412 89
= 128 34158
imp 34414 89
all 34415
imp 34416 89
+ 549 142
= 143 34418
imp 34419 89
all 34420
imp 34421 89
+ 34418 1
= 34423 5
imp 34424 89
all 34425
imp 34426 89
imp 34427 665
imp 34422 34428
spec 9412 21721 9413
spec 34429 5 34430
= 26114 21721
spec 34415 394 4018
spec 4140 394 4141
mp 34432 34433 34434
intro 34435
mp 34417 34431 34436
mp 34413 34437 4018
mp 132 34409 34438
imp 6321 355
imp 4319 34440
all 34441
all 34442
imp 34443 89
imp 3420 34444
imp 34445 89
imp 34446 89
all 34447
imp 34448 89
imp 34449 89
all 34450
imp 34451 89
spec 34450 1 4018
imp 3852 34315
imp 1426 34454
all 34455
all 34456
imp 34457 89
imp 34301 34458
imp 34459 89
spec 34283 17 4018
mp 34301 4018 4018
= 394 6219
imp 34463 89
all 34464
imp 34465 89
imp 34466 89
imp 6217 34467
imp 34468 89
= 142 6219
imp 34470 89
all 34471
imp 34472 89
imp 34473 89
imp 6217 34474
imp 34475 89
imp 34469 34476
imp 30313 34477
= 394 722
imp 34479 89
all 34480
imp 34481 89
imp 34482 89
imp 719 34483
imp 34484 89
imp 34382 34485
imp 4319 34486
all 34487
spec 34488 5 4018
spec 34478 1 34489
mp 1426 34490 4018
* 313 808
s 34492
= 7 34493
imp 34494 89
all 34495
imp 34496 89
* 1 34493
+ 34498 5
= 947 34499
imp 34500 89
all 34501
imp 34502 89
imp 34503 89
imp 34497 34504
imp 34505 89
imp 34506 34469
imp 30313 34507
imp 6321 34382
imp 4319 34509
all 34510
spec 34511 5 4018
spec 34508 1 34512
mp 1426 34513 4018
mp 3852 34514 4018
mp 34308 34491 34515
intro 34516
intro 34517
gen 34518
gen 34519
mp 34457 34462 34520
intro 34521
mp 34460 34461 34522
intro 34523
mp 34285 34453 34524
intro 34525
intro 34526
mp 34319 4018 4018
intro 34528
intro 34529
mp 34321 4018 34530
intro 34531
dne 34532
mp 34319 34527 34533
intro 34534
intro 34462
intro 34536
mp 34321 4018 34537
intro 34538
dne 34539
mp 34301 34535 34540
intro 34541
mp 34322 34542 4018
mp 34452 4018 34543
intro 34544
gen 34545
mp 34324 34439 34546
intro 34547
dne 34548
mp 34288 4018 34549
intro 34550
gen 34551
mp 34193 34275 34552
intro 34553
dne 34554
intro 34555
mp 34149 4018 4018
intro 34557
intro 34558
mp 34151 4018 34559
intro 34560
dne 34561
mp 34149 34556 34562
intro 34563
mp 34145 4018 4018
intro 34565
intro 34566
mp 34151 4018 34567
intro 34568
dne 34569
mp 34145 34564 34570
intro 34571
mp 34152 4018 4018
intro 34573
intro 34574
mp 34154 4018 34575
intro 34576
dne 34577
mp 34152 34572 34578
intro 34579
mp 259 4018 4018
intro 34581
intro 34582
mp 34154 4018 34583
intro 34584
dne 34585
mp 259 34580 34586
intro 34587
mp 34155 34588 4018
mp 34187 4018 34589
intro 34590
gen 34591
mp 34157 34174 34592
intro 34593
dne 34594
gen 34595
gen 34596
gen 34597
gen 34598
mp 746 34142 34599
intro 34600
imp 729 34315
imp 2267 34602
all 34603
all 34604
imp 34605 89
all 34606
imp 34607 89
imp 294 34608
all 34609
spec 34609 5 4018
mp 22870 34611 22892
intro 34612
imp 3191 34602
all 34614
all 34615
imp 34616 89
all 34617
imp 34618 89
imp 453 34619
imp 34609 34620
all 34621
imp 1617 681
all 34623
all 34624
imp 34625 89
all 34626
imp 34627 89
imp 7183 34628
ind 34609
= 0 348
imp 34631 89
all 34632
imp 34633 89
imp 34634 89
imp 337 34635
imp 34636 89
imp 5914 34637
imp 1617 34638
all 34639
all 34640
spec 34626 0 4018
mp 34641 34642 7213
intro 34643
intro 34644
mp 34629 34630 34645
mp 294 4018 4018
imp 3852 565
imp 5706 34648
all 34649
all 34650
imp 34651 89
all 34652
imp 34653 89
imp 6226 89
all 34655
imp 729 89
all 34657
imp 34658 89
= 808 348
imp 34660 89
all 34661
imp 34662 89
imp 34663 89
imp 337 34664
imp 34665 89
imp 34666 89
all 34667
imp 34668 89
all 34669
spec 365 394 4018
spec 34670 142 34671
spec 34659 5 34672
imp 6298 34389
imp 1387 34674
all 34675
all 34676
imp 34677 89
all 34678
imp 34679 89
= 5 18869
imp 34681 89
all 34682
imp 34683 89
imp 34684 89
imp 18867 34685
imp 34686 89
imp 34485 34389
imp 713 34688
all 34689
all 34690
imp 34691 89
imp 34687 34692
imp 34693 89
imp 34694 89
all 34695
imp 34197 2585
imp 259 34697
all 34698
= 5 18918
imp 34700 89
all 34701
imp 34702 89
imp 34703 89
imp 18916 34704
imp 34705 89
= 542 3845
imp 34707 89
all 34708
imp 34709 89
imp 34710 89
imp 3843 34711
imp 34712 89
= 127 3845
imp 34714 89
all 34715
imp 34716 89
imp 34717 89
imp 3843 34718
imp 34719 89
imp 34713 34720
imp 1426 34721
all 34722
all 34723
imp 34724 89
imp 34706 34725
imp 34726 89
imp 34727 89
all 34728
imp 34729 89
imp 34197 34730
imp 34699 34731
imp 4315 34732
imp 294 9208
imp 259 34734
all 34735
= 5 6822
imp 34737 89
all 34738
imp 34739 89
imp 34740 89
imp 6821 34741
imp 34742 89
= 549 6291
imp 34744 89
all 34745
imp 34746 89
imp 34747 89
imp 6289 34748
imp 34749 89
= 127 6291
imp 34751 89
all 34752
imp 34753 89
imp 34754 89
imp 6289 34755
imp 34756 89
imp 34750 34757
imp 541 34758
all 34759
all 34760
imp 34761 89
imp 34743 34762
imp 34763 89
imp 34764 89
all 34765
imp 34766 89
imp 30501 34767
imp 34736 34768
imp 23044 34769
all 34770
= 720 551
imp 34772 89
all 34773
imp 34774 89
imp 34775 89
imp 548 34776
imp 34777 89
imp 34778 565
imp 541 34779
all 34780
all 34781
imp 34782 89
imp 537 34783
imp 34784 89
imp 34785 89
all 34786
imp 34787 89
imp 294 34788
imp 530 34789
imp 523 34790
all 34791
all 34792
spec 581 5 4018
spec 34793 127 34794
spec 34771 17 34795
spec 34733 1 34796
mp 389 34797 4018
= 8 549
imp 34799 89
all 34800
imp 34801 89
imp 34802 2585
imp 259 34803
spec 34804 1 4018
mp 259 34805 4018
= 143 542
imp 34807 89
all 34808
imp 34809 89
imp 4396 123
imp 22972 34811
spec 140 1 4018
spec 139 127 34813
spec 34812 394 34814
mp 393 34815 4018
mp 34810 34816 4018
mp 30501 34806 34817
intro 34818
intro 34819
gen 34820
mp 401 34798 34821
= 11132 142
imp 34823 89
all 34824
imp 34825 89
imp 11171 123
imp 6438 34827
spec 139 542 34813
spec 34828 127 34829
imp 19014 19147
imp 3852 8621
all 34832
= 8 947
imp 34834 89
all 34835
imp 34836 89
imp 6810 34837
all 34838
all 34839
spec 586 542 4018
spec 34840 394 34841
spec 34833 17 34842
spec 34831 1 34843
mp 6226 34844 4018
mp 34802 34830 34845
mp 34826 34846 4018
mp 393 34822 34847
imp 6321 34720
imp 5360 34849
all 34850
all 34851
imp 34852 89
all 34853
imp 34854 89
spec 34853 1 4018
imp 3375 89
= 542 6948
imp 34858 89
all 34859
imp 34860 89
imp 34861 89
imp 6947 34862
imp 34863 89
= 142 6948
imp 34865 89
all 34866
imp 34867 89
imp 34868 89
imp 6947 34869
imp 34870 89
imp 34864 34871
imp 9303 34872
= 394 6291
imp 34874 89
all 34875
imp 34876 89
imp 34877 89
imp 6289 34878
imp 34879 89
imp 34750 34880
imp 3974 34881
all 34882
spec 34883 5 4018
spec 34873 1 34884
mp 713 34885 4018
* 313 947
s 34887
= 7 34888
imp 34889 89
all 34890
imp 34891 89
* 1 34888
+ 34893 5
= 914 34894
imp 34895 89
all 34896
imp 34897 89
imp 34898 89
imp 34892 34899
imp 34900 89
imp 34901 34864
imp 9303 34902
imp 6345 34750
imp 3974 34904
all 34905
spec 34906 5 4018
spec 34903 1 34907
mp 713 34908 4018
mp 6298 34909 4018
mp 34485 34886 34910
intro 34911
spec 6440 394 6441
mp 1387 28628 4018
mp 22977 34913 34914
mp 34857 34915 4018
mp 713 34912 34916
mp 34389 4018 34917
intro 34918
* 6 720
s 34920
= 184 34921
imp 34922 89
all 34923
imp 34924 89
* 1 34921
+ 34926 17
= 142 34927
imp 34928 89
all 34929
imp 34930 89
imp 34931 89
imp 34925 34932
imp 34933 89
subst 843 5 394 4018 5113
* 1069 808
s 34936
= 7 34937
imp 34938 89
all 34939
imp 34940 89
* 1 34937
+ 34942 5
= 947 34943
imp 34944 89
all 34945
imp 34946 89
imp 34947 89
imp 34941 34948
imp 34949 89
* 3264 720
s 34951
= 7 34952
imp 34953 89
all 34954
imp 34955 89
* 1 34952
+ 34957 5
= 142 34958
imp 34959 89
all 34960
imp 34961 89
imp 34962 89
imp 34956 34963
imp 34964 89
= 592 34937
imp 34966 89
all 34967
imp 34968 89
+ 34942 142
= 947 34970
imp 34971 89
all 34972
imp 34973 89
imp 34974 89
imp 34969 34975
imp 34976 89
* 3264 947
s 34978
= 1345 34979
imp 34980 89
all 34981
imp 34982 89
* 1 34979
+ 34984 394
= 914 34985
imp 34986 89
all 34987
imp 34988 89
imp 34989 89
imp 34983 34990
imp 34991 89
= 7 34979
imp 34993 89
all 34994
imp 34995 89
+ 34984 5
= 914 34997
imp 34998 89
all 34999
imp 35000 89
imp 35001 89
imp 34996 35002
imp 35003 89
imp 35004 4135
imp 34992 35005
* 3348 914
s 35007
= 184 35008
imp 35009 89
all 35010
imp 35011 89
* 1 35008
+ 35013 17
= 929 35014
imp 35015 89
all 35016
imp 35017 89
imp 35018 89
imp 35012 35019
imp 35020 89
= 7 35008
imp 35022 89
all 35023
imp 35024 89
+ 35013 5
= 929 35026
imp 35027 89
all 35028
imp 35029 89
imp 35030 89
imp 35025 35031
imp 35032 89
imp 35033 119
imp 35021 35034
all 35035
* 313 929
s 35037
= 184 35038
imp 35039 89
all 35040
imp 35041 89
* 1 35038
+ 35043 17
= 1242 35044
imp 35045 89
all 35046
imp 35047 89
imp 35048 89
imp 35042 35049
imp 35050 89
= 7 35038
imp 35052 89
all 35053
imp 35054 89
+ 35043 5
= 1242 35056
imp 35057 89
all 35058
imp 35059 89
imp 35060 89
imp 35055 35061
imp 35062 89
imp 35063 119
imp 35051 35064
all 35065
all 35066
= 3421 492
imp 35068 89
all 35069
imp 35070 89
imp 35071 89
imp 490 35072
imp 35073 89
= 3421 647
imp 35075 89
all 35076
imp 35077 89
imp 35078 89
imp 646 35079
imp 35080 89
imp 35081 119
imp 35074 35082
all 35083
all 35084
all 35085
spec 660 808 4018
spec 35086 720 35087
spec 35067 394 35088
spec 35036 127 35089
spec 35006 1 35090
mp 34977 35091 4018
mp 34950 35092 4018
subst 34965 127 1 35093 4018
intro 35094
* 6 947
s 35096
= 184 35097
imp 35098 89
all 35099
imp 35100 89
* 1 35097
+ 35102 17
= 914 35103
imp 35104 89
all 35105
imp 35106 89
imp 35107 89
imp 35101 35108
imp 35109 89
subst 3019 394 5 34935 8102
subst 35110 5 394 35111 4018
mp 34950 35095 35112
subst 34934 394 5 34935 35113
mp 34389 4018 35114
intro 35115
mp 34857 34919 35116
intro 35117
dne 35118
intro 35119
intro 35120
gen 35121
gen 35122
mp 34677 34856 35123
intro 35124
intro 35125
mp 34691 4018 4018
intro 35127
intro 35128
mp 34693 4018 35129
intro 35130
dne 35131
mp 34691 35126 35132
intro 35133
mp 34687 4018 4018
intro 35135
intro 35136
mp 34693 4018 35137
intro 35138
dne 35139
mp 34687 35134 35140
intro 35141
mp 34694 35142 4018
mp 34855 4018 35143
intro 35144
gen 35145
mp 34696 34848 35146
intro 35147
dne 35148
mp 34680 4018 35149
intro 35150
gen 35151
mp 34656 34673 35152
intro 35153
dne 35154
mp 34654 4018 35155
intro 35156
gen 35157
mp 34607 34647 35158
intro 35159
dne 35160
intro 35161
imp 201 123
imp 21614 35163
spec 139 208 34813
spec 35164 17 35165
spec 117 1 4018
mp 117 35166 35167
mp 453 35168 4018
mp 294 35162 35169
intro 35170
intro 35171
gen 35172
mp 34622 34646 35173
mp 34610 34613 35174
intro 35175
intro 35176
intro 35177
gen 35178
gen 35179
gen 35180
gen 35181
mp 694 34601 35182
intro 35183
+ 500 5
= 35185 394
imp 35186 89
all 35187
imp 35188 89
imp 35189 89
imp 646 35190
imp 35191 89
+ 500 17
= 35193 394
imp 35194 89
all 35195
imp 35196 89
imp 35197 89
imp 490 35198
imp 35199 89
* 18863 1
+ 35201 127
= 35202 542
imp 35203 89
all 35204
imp 35205 89
imp 35206 89
imp 18962 35207
imp 35208 89
+ 35201 5
= 35210 542
imp 35211 89
all 35212
imp 35213 89
imp 35214 89
imp 19018 35215
imp 35216 89
imp 35217 1920
imp 35209 35218
* 18912 1
+ 35220 17
= 35221 549
imp 35222 89
all 35223
imp 35224 89
imp 35225 89
imp 18916 35226
imp 35227 89
= 7 18912
imp 35229 89
all 35230
imp 35231 89
+ 35220 5
= 35233 549
imp 35234 89
all 35235
imp 35236 89
imp 35237 89
imp 35232 35238
imp 35239 89
imp 35240 119
imp 35228 35241
all 35242
= 617 720
imp 35244 89
all 35245
imp 35246 89
imp 35247 89
imp 616 35248
imp 35249 89
= 319 720
imp 35251 89
all 35252
imp 35253 89
imp 35254 89
imp 317 35255
imp 35256 89
imp 35257 119
imp 35250 35258
all 35259
all 35260
spec 636 142 4018
spec 35261 332 35262
spec 35243 5 35263
spec 35219 1 35264
imp 19026 35217
* 544 1
+ 35267 5
= 35268 549
imp 35269 89
all 35270
imp 35271 89
imp 35272 89
imp 548 35273
imp 35274 89
imp 558 35275
all 35276
= 720 348
imp 35278 89
all 35279
imp 35280 89
imp 35281 89
imp 337 35282
imp 35283 89
= 339 720
imp 35285 89
all 35286
imp 35287 89
imp 35288 89
imp 337 35289
imp 35290 89
imp 35284 35291
all 35292
all 35293
spec 641 142 4018
spec 35294 127 35295
spec 35277 17 35296
spec 35266 5 35297
mp 499 35298 4018
mp 35200 35265 35299
spec 35266 1 35297
mp 654 35301 4018
mp 35192 35300 35302
intro 35303
intro 35304
gen 35305
gen 35306
gen 35307
gen 35308
gen 35309
mp 661 35184 35310
intro 35311
mp 337 4018 4018
intro 35313
intro 35314
mp 354 4018 35315
intro 35316
dne 35317
mp 337 4018 35318
mp 352 4018 4018
intro 35320
intro 35321
mp 354 4018 35322
intro 35323
dne 35324
spec 35195 1 4018
* 458 5
+ 35327 17
= 35328 1
subst 2758 142 348 4018 15254
= 35328 42
= 500 491
spec 66 333 4018
spec 35332 1 35333
refl 339
law 35335
subst 35331 338 347 35334 35336
subst 35329 348 142 35330 35337
mp 340 35326 35338
intro 35339
mp 35197 4018 35340
intro 35341
gen 35342
mp 351 35325 35343
intro 35344
dne 35345
mp 343 35319 35346
intro 35347
intro 35348
gen 35349
gen 35350
gen 35351
gen 35352
mp 642 35312 35353
intro 35354
imp 603 89
all 35356
+ 598 17
= 599 35358
= 5041 4139
imp 35360 17609
spec 30606 17 30607
spec 35361 598 35362
+ 5576 142
= 35364 1
+ 5563 127
+ 5576 127
= 35366 35367
= 695 593
imp 35369 89
all 35370
imp 35371 89
= 592 1069
imp 35373 89
all 35374
imp 35375 89
+ 895 127
= 35377 542
+ 5563 142
= 35379 542
imp 35380 219
imp 35378 35381
imp 35376 35382
= 1345 3264
imp 35384 89
all 35385
imp 35386 89
+ 1213 142
= 35388 549
+ 24730 394
= 35390 549
imp 35391 219
imp 35389 35392
imp 35387 35393
all 35394
+ 3406 394
= 35396 720
* 3264 1
+ 35398 17
= 35399 720
imp 35400 219
imp 35397 35401
imp 3352 35402
all 35403
all 35404
+ 4362 127
= 35406 808
* 3348 1
+ 35408 17
= 35409 808
imp 35410 219
imp 35407 35411
imp 3698 35412
all 35413
all 35414
all 35415
all 30537
spec 611 394 4018
spec 35417 142 35418
spec 35416 17 35419
spec 35405 127 35420
spec 35395 1 35421
spec 35383 5 35422
mp 35372 35423 4018
mp 603 35424 4018
mp 600 35425 4018
mp 123 26011 35426
= 1345 1069
imp 35428 89
all 35429
imp 35430 89
= 35364 542
= 35366 542
imp 35433 294
imp 35432 35434
imp 35431 35435
+ 1213 394
= 35437 549
+ 24730 142
= 35439 549
imp 35440 219
imp 35438 35441
imp 16487 35442
all 35443
+ 3406 542
= 35445 720
imp 35446 35401
imp 16515 35447
all 35448
all 35449
spec 35416 127 35419
spec 35450 17 35451
spec 35444 5 35452
spec 35436 1 35453
mp 597 35454 4018
mp 600 35455 4018
mp 603 35456 4018
mp 219 35427 35457
subst 843 5 1 35458 5113
subst 755 1 5 35459 5438
refl 35358
law 35461
subst 35368 5 1 35460 35462
= 1 35377
refl 602
law 35465
subst 35464 602 394 4018 35466
subst 8088 602 35358 35463 35467
subst 35365 394 35358 35468 4018
mp 35359 35363 35469
mp 5575 4018 35470
intro 35471
gen 35472
mp 35357 4018 35473
intro 35474
dne 35475
mp 37 4018 35476
intro 35477
gen 35478
mp 620 4018 35479
intro 35480
dne 35481
intro 35482
mp 628 4018 4018
intro 35484
intro 35485
mp 630 4018 35486
intro 35487
dne 35488
mp 628 35483 35489
intro 35490
mp 630 4018 21064
intro 35492
dne 35493
mp 317 35491 35494
intro 35495
mp 631 35496 4018
intro 35497
mp 621 4018 4018
intro 35499
intro 35500
mp 623 4018 35501
intro 35502
dne 35503
mp 621 35498 35504
intro 35505
mp 623 4018 21072
intro 35507
dne 35508
mp 616 35506 35509
intro 35510
mp 624 35511 4018
intro 35512
intro 35513
gen 35514
gen 35515
gen 35516
gen 35517
mp 637 35355 35518
intro 35519
s 35364
+ 35521 1
= 35522 35364
imp 35523 89
all 35524
imp 35525 89
spec 196 599 4018
+ 35377 1
= 35528 35364
imp 35529 89
all 35530
imp 35531 89
= 35522 35377
imp 35533 89
all 35534
imp 35535 89
+ 17892 394
s 35537
+ 35538 1
* 1069 17
+ 35540 142
= 35539 35541
imp 35542 89
all 35543
imp 35544 89
+ 35541 1
= 35546 5
imp 35547 89
all 35548
imp 35549 89
= 35539 5
imp 35551 89
all 35552
imp 35553 89
imp 35550 35554
imp 35545 35555
* 3264 142
+ 35557 542
s 35558
+ 35559 1
= 35560 17
imp 35561 89
all 35562
imp 35563 89
= 35560 5
imp 35565 89
all 35566
imp 35567 89
imp 123 35568
imp 35564 35569
all 35570
s 599
spec 140 35572 4018
spec 35571 602 35573
spec 35556 599 35574
+ 5576 593
+ 35576 1
= 35577 35377
imp 35578 89
all 35579
imp 35580 89
= 35522 35576
imp 35582 89
all 35583
imp 35584 89
+ 17892 1069
= 35539 35586
imp 35587 89
all 35588
imp 35589 89
+ 35586 1
= 35591 5
imp 35592 89
all 35593
imp 35594 89
imp 35595 35554
imp 35590 35596
+ 598 591
spec 35571 35598 35573
spec 35597 602 35599
+ 5576 591
+ 35601 1
= 35602 35576
imp 35603 89
all 35604
imp 35605 89
= 35522 35601
imp 35607 89
all 35608
imp 35609 89
+ 17892 593
= 35539 35611
imp 35612 89
all 35613
imp 35614 89
+ 35611 1
= 35616 5
imp 35617 89
all 35618
imp 35619 89
imp 35620 35554
imp 35615 35621
+ 598 313
spec 35571 35623 35573
spec 35622 35598 35624
= 35572 35623
= 35521 1
imp 35627 35554
spec 125 35572 4018
spec 35628 35623 35629
= 1 35601
addS 598 127
law 35632
refl 35623
law 35634
subst 35631 35623 35572 35633 35635
mp 35626 35630 35636
mp 35610 35625 35637
+ 5576 1
= 35639 5576
imp 35640 89
all 35641
imp 35642 89
+ 17892 1
= 35644 17892
imp 35645 89
all 35646
imp 35647 89
+ 17892 5
= 35616 35649
imp 35650 89
all 35651
imp 35652 89
imp 11142 35653
imp 35648 35654
+ 35557 1
= 35656 35557
imp 35657 89
all 35658
imp 35659 89
+ 35557 17
+ 35661 1
+ 35557 5
= 35662 35663
imp 35664 89
all 35665
imp 35666 89
imp 123 35667
imp 35660 35668
all 35669
+ 6621 1
= 35671 127
imp 35672 89
all 35673
imp 35674 89
+ 6621 17
+ 35676 1
= 35677 150
imp 35678 89
all 35679
imp 35680 89
imp 123 35681
imp 35675 35682
all 35683
all 35684
spec 159 598 4018
spec 35685 598 35686
spec 35670 313 35687
spec 35655 591 35688
spec 107 598 4018
mp 35643 35689 35690
mp 597 35691 4018
mp 35606 35638 35692
mp 35585 35600 35693
+ 895 1
= 35695 35377
imp 35696 89
all 35697
imp 35698 89
= 35577 895
imp 35700 89
all 35701
imp 35702 89
= 35591 35540
imp 35704 89
all 35705
imp 35706 89
+ 35540 1
= 35708 5
imp 35709 89
all 35710
imp 35711 89
imp 35712 35595
imp 35707 35713
+ 35557 3264
+ 35715 1
= 35716 17
imp 35717 89
all 35718
imp 35719 89
= 35716 5
imp 35721 89
all 35722
imp 35723 89
imp 123 35724
imp 35720 35725
all 35726
spec 140 35598 4018
spec 35727 601 35728
spec 35714 602 35729
* 593 183
+ 35731 1
= 35732 895
imp 35733 89
all 35734
imp 35735 89
= 35577 35731
imp 35737 89
all 35738
imp 35739 89
* 1069 313
= 35591 35741
imp 35742 89
all 35743
imp 35744 89
+ 35741 1
= 35746 5
imp 35747 89
all 35748
imp 35749 89
imp 35750 35595
imp 35745 35751
* 591 6
spec 35727 35753 35728
spec 35752 601 35754
= 35598 35753
= 35576 1
imp 35757 35595
spec 125 35598 4018
spec 35758 35753 35759
= 1 35731
mulS 591 5
law 35762
refl 35753
law 35764
subst 35761 35753 35598 35763 35765
mp 35756 35760 35766
mp 35740 35755 35767
= 35746 1213
imp 35769 89
all 35770
imp 35771 89
imp 6198 35772
imp 32992 35773
+ 24416 1
= 35775 3406
imp 35776 89
all 35777
imp 35778 89
imp 123 35779
imp 16491 35780
all 35781
= 6520 127
imp 35783 89
all 35784
imp 35785 89
+ 19280 1
= 35787 163
imp 35788 89
all 35789
imp 35790 89
imp 123 35791
imp 35786 35792
all 35793
all 35794
spec 172 591 4018
spec 35795 591 35796
spec 35782 6 35797
spec 35774 1 35798
mp 32988 35799 33024
mp 201 35800 4018
mp 35736 35768 35801
mp 35703 35730 35802
= 602 602
spec 35697 17 4018
mp 35804 35805 35466
intro 35806
mp 35699 35803 35807
mp 35581 35694 35808
mp 35536 35575 35809
= 602 599
= 35377 1
imp 35812 35550
spec 125 602 4018
spec 35813 599 35814
= 1 35364
refl 599
law 35817
subst 35816 599 394 4018 35818
subst 35812 394 599 35819 4018
mp 35811 35815 35820
mp 35532 35810 35821
mp 35526 35527 35822
intro 35823
mp 201 35824 25558
intro 35825
dne 35826
intro 35827
intro 35828
intro 35829
gen 35830
gen 35831
gen 35832
gen 35833
gen 35834
gen 35835
mp 612 35520 35836
intro 35837
mp 219 21037 32058
imp 1920 136
spec 125 5 4018
spec 35840 1 35841
mp 119 35842 21047
mp 123 4018 35843
intro 35844
mp 3157 35839 35845
intro 35846
gen 35847
gen 35848
mp 590 35838 35849
intro 35850
+ 5 347
= 35852 142
spec 22970 347 4018
* 5 458
+ 17 35855
= 35856 1
spec 4220 347 4221
subst 35857 348 142 35330 35858
mp 35853 35854 35859
intro 35860
mp 22972 4018 35861
intro 35862
gen 35863
mp 351 35325 35864
intro 35865
dne 35866
intro 35867
gen 35868
gen 35869
gen 35870
gen 35871
mp 587 35851 35872
intro 35873
s 30561
* 35875 1
* 18863 17
s 35877
= 35876 35878
imp 35879 89
all 35880
imp 35881 89
imp 1877 35882
all 35883
imp 35884 89
all 35885
imp 219 398
imp 259 35887
all 35888
* 6 542
s 35890
* 35891 1
* 6213 17
s 35893
= 35892 35894
imp 35895 89
all 35896
imp 35897 89
imp 453 35898
all 35899
imp 35900 89
all 35901
imp 35902 89
imp 35889 35903
imp 389 35904
spec 472 17 4018
spec 35905 5 35906
mp 523 35907 4018
mp 530 35908 4018
= 5 18963
imp 35910 89
all 35911
imp 35912 89
imp 35913 89
imp 18962 35914
imp 35915 89
imp 729 34389
imp 713 35917
all 35918
all 35919
imp 35920 89
imp 35916 35921
imp 35922 89
imp 35923 89
all 35924
imp 35925 89
s 35327
* 457 394
+ 35928 17
* 35927 35929
+ 394 35930
= 35931 492
imp 35932 89
all 35933
imp 35934 89
imp 35935 89
imp 490 35936
imp 35937 89
* 18912 127
s 35939
* 18911 549
+ 35941 142
* 35940 35942
+ 549 35943
= 35944 551
imp 35945 89
all 35946
imp 35947 89
imp 35948 89
imp 548 35949
imp 35950 89
imp 558 35951
imp 541 35952
all 35953
all 35954
imp 35955 89
imp 35938 35956
imp 35957 89
s 338
* 332 142
+ 35960 5
* 35959 35961
+ 142 35962
spec 35924 35963 4018
= 25 457
imp 35965 89
all 35966
imp 35967 89
imp 136 6446
spec 190 5 4018
spec 35969 332 35970
= 143 457
imp 35972 89
all 35973
imp 35974 89
imp 4396 136
imp 30493 35976
spec 21623 127 21624
spec 35977 332 35978
mp 17016 35979 4018
+ 6098 1
= 35981 457
imp 35982 89
all 35983
imp 35984 89
= 143 6098
imp 35986 89
all 35987
imp 35988 89
= 4392 16595
imp 35990 89
all 35991
imp 35992 89
+ 16595 1
= 35994 5
imp 35995 89
all 35996
imp 35997 89
imp 35998 4396
imp 35993 35999
= 11127 17
imp 36001 89
all 36002
imp 36003 89
imp 123 17618
imp 36004 36005
all 36006
spec 140 127 4018
spec 36007 6075 36008
spec 36000 332 36009
= 127 6075
spec 31933 6075 31934
= 1 6098
spec 56 127 4018
refl 6075
law 36015
subst 36013 6075 127 36014 36016
mp 36011 36012 36017
mp 35989 36010 36018
= 35994 598
imp 36020 89
all 36021
imp 36022 89
imp 4396 36023
imp 30453 36024
= 246 593
imp 36026 89
all 36027
imp 36028 89
+ 6113 1
= 36030 895
imp 36031 89
all 36032
imp 36033 89
imp 123 36034
imp 36029 36035
all 36036
= 36030 163
imp 36038 89
all 36039
imp 36040 89
imp 123 36041
imp 523 36042
all 36043
all 36044
spec 172 51 4018
spec 36045 183 36046
spec 36037 127 36047
spec 36025 127 36048
spec 250 17 4018
mp 30449 36049 36050
spec 107 127 4018
mp 26193 36051 36052
mp 35985 36019 36053
mp 35975 35980 36054
mp 35968 35971 36055
mp 490 4018 36056
* 1 35961
+ 36058 142
* 36059 333
+ 36060 5
= 35963 36061
spec 35933 36059 4018
s 500
* 36064 35929
+ 394 36065
* 1 35929
+ 36067 394
* 36068 458
+ 36069 17
= 36066 36070
s 35201
* 18862 542
+ 36073 5
* 36072 36074
+ 542 36075
* 1 36074
+ 36077 542
* 36078 18863
+ 36079 5
= 36076 36080
all 36081
s 35220
* 18911 17
+ 36084 5
* 36083 36085
+ 17 36086
* 1 36085
+ 36088 17
* 36089 18912
+ 36090 5
= 36087 36091
all 36092
all 36093
spec 485 332 4018
spec 36094 142 36095
spec 36082 5 36096
spec 36071 1 36097
mp 36062 36063 36098
intro 36099
mp 35935 36057 36100
intro 36101
mp 35938 4018 36102
= 35267 35943
imp 36104 89
all 36105
imp 36106 89
* 6785 1
= 36108 5
imp 36109 89
all 36110
imp 36111 89
+ 720 5
= 36113 6822
imp 36114 89
all 36115
imp 36116 89
imp 36117 89
imp 6821 36118
imp 36119 89
imp 36112 36120
imp 6829 36121
+ 36073 127
* 35878 36123
= 184 6831
imp 36125 89
all 36126
imp 36127 89
+ 6836 17
= 808 36129
imp 36130 89
all 36131
imp 36132 89
imp 36133 89
imp 36128 36134
imp 36135 89
* 6831 1
= 36137 5
imp 36138 89
all 36139
imp 36140 89
+ 808 5
= 36142 36129
imp 36143 89
all 36144
imp 36145 89
imp 36146 89
imp 36128 36147
imp 36148 89
imp 36141 36149
imp 36136 36150
all 36151
= 184 34493
imp 36153 89
all 36154
imp 36155 89
+ 34498 17
= 947 36157
imp 36158 89
all 36159
imp 36160 89
imp 36161 89
imp 36156 36162
imp 36163 89
* 34493 1
= 36165 5
imp 36166 89
all 36167
imp 36168 89
+ 947 5
= 36170 36157
imp 36171 89
all 36172
imp 36173 89
imp 36174 89
imp 36156 36175
imp 36176 89
imp 36169 36177
imp 36164 36178
all 36179
all 36180
= 914 492
imp 36182 89
all 36183
imp 36184 89
imp 36185 89
imp 490 36186
imp 36187 89
+ 914 5
= 36189 492
imp 36190 89
all 36191
imp 36192 89
imp 36193 89
imp 490 36194
imp 36195 89
imp 504 36196
imp 36188 36197
all 36198
all 36199
all 36200
spec 518 542 4018
spec 36201 394 36202
spec 36181 5 36203
spec 36152 1 36204
spec 36122 36124 36205
mp 558 36206 4018
= 35267 35940
imp 36208 89
all 36209
imp 36210 89
* 1069 549
s 36212
* 36213 142
s 36214
= 36108 36215
imp 36216 89
all 36217
imp 36218 89
* 36215 5
= 36108 36220
imp 36221 89
all 36222
imp 36223 89
imp 36219 36224
= 36137 17
imp 36226 89
all 36227
imp 36228 89
= 36137 69
imp 36230 89
all 36231
imp 36232 89
imp 36229 36233
all 36234
spec 279 35875 4018
spec 36235 35878 36236
spec 36225 36123 36237
* 6 549
s 36239
* 36240 1
= 36241 36215
imp 36242 89
all 36243
imp 36244 89
imp 913 36245
spec 36246 5 4018
mp 541 36247 4018
mp 36211 36238 36248
mp 36107 36207 36249
intro 36250
intro 36251
gen 36252
gen 36253
mp 35955 36103 36254
intro 36255
mp 35958 35964 36256
intro 36257
mp 35926 4018 36258
intro 36259
gen 36260
mp 35886 35909 36261
intro 36262
dne 36263
intro 36264
intro 36265
intro 36266
gen 36267
gen 36268
gen 36269
gen 36270
mp 582 35874 36271
intro 36272
mp 490 4018 4018
intro 36274
intro 36275
mp 498 4018 36276
intro 36277
dne 36278
mp 490 4018 36279
mp 496 4018 4018
intro 36281
intro 36282
mp 498 4018 36283
intro 36284
dne 36285
= 26216 18963
imp 36287 89
all 36288
imp 36289 89
= 35201 17
imp 36291 89
all 36292
+ 18917 142
= 4465 36294
imp 36295 89
all 36296
imp 36297 89
* 8 18863
+ 36299 127
= 26216 36300
spec 36296 8 4018
* 18 18912
+ 36303 142
= 4139 36304
* 5 18863
+ 36306 127
subst 2981 542 36307 4018 8094
* 17 18912
+ 36309 142
+ 36310 1
= 36311 36304
* 18912 5
= 1 36313
refl 35201
law 36315
subst 36314 35201 17 4018 36316
subst 1359 17 35201 36317 5585
+ 36310 36313
= 36319 1
* 1 11236
* 5 11236
+ 21941 127
+ 36322 36323
+ 5 36324
+ 5148 36325
+ 36321 36326
+ 1 36327
= 1 36304
= 36304 1
+ 36322 21941
+ 5 36331
+ 5148 36332
+ 36321 36333
+ 1 36334
+ 36335 127
* 5 22518
* 17 22518
+ 36338 8489
+ 17 36339
+ 15430 36340
+ 36337 36341
+ 5 36342
+ 36343 142
= 36344 1
+ 36334 127
+ 1 36346
+ 36342 142
+ 5 36348
= 36349 8
= 36348 1
+ 36333 127
+ 36321 36352
+ 36341 142
+ 36337 36354
+ 36337 1
= 36355 36356
= 36354 1
+ 36332 127
+ 5148 36359
+ 36340 142
+ 15430 36361
= 36362 21865
= 36361 1
+ 36331 127
+ 5 36365
+ 36339 142
+ 17 36367
= 36368 25
+ 36339 1
+ 36338 21951
= 36370 36371
+ 15259 5
+ 36373 1
+ 15259 8
= 36374 36375
all 36376
spec 23 36322 4018
spec 36377 21941 36378
spec 36372 127 36379
refl 36366
law 36381
subst 36369 36365 36324 36380 36382
+ 36340 1
+ 17 36370
= 36384 36385
spec 5052 36331 5053
spec 36386 127 36387
subst 36364 36366 36325 36383 36388
refl 36360
law 36390
subst 36363 36359 36325 36389 36391
+ 36341 1
+ 15430 36384
= 36393 36394
spec 21919 36332 21920
spec 36395 127 36396
subst 36358 36360 36326 36392 36397
refl 36353
law 36399
subst 36357 36352 36326 36398 36400
+ 36342 1
+ 36337 36393
= 36402 36403
+ 15736 5
+ 36405 1
+ 15736 8
= 36406 36407
all 36408
spec 23 36321 4018
spec 36409 36333 36410
spec 36404 127 36411
subst 36351 36353 36327 36401 36412
refl 36347
law 36414
subst 36350 36346 36327 36413 36415
+ 36343 1
+ 5 36402
= 36417 36418
spec 22 36334 21415
spec 36419 127 36420
subst 36345 36347 36328 36416 36421
= 36304 5041
= 36303 1
+ 11236 394
+ 51 36425
* 13 36426
+ 22518 542
+ 51 36428
* 26075 36429
= 36430 1
+ 36321 5148
+ 1 36432
+ 36433 36332
+ 36337 15430
+ 5 36435
+ 36436 36340
= 36437 1
+ 36432 36332
+ 1 36439
+ 36435 36340
+ 5 36441
= 36442 8
+ 36435 1
+ 36337 21865
= 36444 36445
spec 36409 5148 36410
spec 36446 36332 36447
refl 36440
law 36449
subst 36443 36439 36334 36448 36450
+ 36436 1
+ 5 36444
= 36452 36453
spec 22 36432 21415
spec 36454 36332 36455
subst 36438 36440 36335 36451 36456
* 1 36426
* 5 36426
+ 36458 36459
* 5 36429
* 17 36429
+ 36461 36462
= 36463 1
+ 36433 36459
+ 36436 36462
= 36466 36452
= 36462 1
* 5 36425
+ 5268 36469
* 17 36428
+ 8491 36471
= 36472 1
+ 5 36469
+ 17 36471
= 36475 25
* 17 29751
+ 36338 70
= 36477 36478
* 127 8
+ 163 268
= 36480 36481
all 36482
spec 74 5 4018
spec 36483 11236 36484
spec 36479 394 36485
refl 36474
law 36487
subst 36476 36469 36331 36486 36488
+ 1 36471
= 36472 36490
refl 36470
law 36492
subst 36491 5268 5 25946 36493
subst 36473 36474 36332 36489 36494
* 17 246
+ 8491 70
= 36496 36497
spec 36483 51 36484
spec 36498 36425 36499
subst 36468 36470 36332 36495 36500
refl 36465
law 36502
subst 36467 36459 36332 36501 36503
+ 1 36462
= 36463 36505
= 36461 1
* 1 36425
+ 52 36508
* 5 36428
+ 5268 36510
= 36511 1
+ 1 36508
+ 5 36510
= 36514 8
* 5 29751
+ 36337 59
= 36516 36517
spec 73 11236 5278
spec 36518 394 36519
refl 36513
law 36521
subst 36515 36508 36432 36520 36522
+ 1 36510
= 36511 36524
refl 36509
law 36526
subst 36525 52 1 5286 36527
subst 36512 36513 36433 36523 36528
spec 5293 36425 5294
subst 36507 36509 36433 36529 36530
refl 36460
law 36532
subst 36506 36458 36433 36531 36533
subst 36464 36465 36434 36504 36534
* 26075 1
+ 59 70
= 36536 36537
spec 80 1 4018
spec 79 5 36539
spec 36538 36426 36540
subst 36431 36460 36434 36535 36541
subst 36431 36434 36335 36457 36542
* 13 18863
* 26075 18912
= 36545 36536
= 18912 1
+ 36425 51
+ 36428 51
= 36549 1
+ 11236 25013
+ 22518 246
+ 51 29751
= 36552 36553
+ 15258 8
+ 15258 1
+ 5 36556
= 36555 36557
all 36558
spec 34 11236 4018
spec 36559 51 36560
spec 36554 394 36561
+ 11236 5214
+ 22518 25044
= 36564 29751
refl 36563
law 36566
subst 36565 5214 25013 25043 36567
+ 36428 1
+ 22518 11127
= 36569 36570
+ 15258 5
+ 36572 1
= 36573 36555
all 36574
spec 23 11236 4018
spec 36575 394 36576
spec 36571 51 36577
subst 36550 36563 36551 36568 36578
subst 36550 36551 36426 36562 36579
s 36425
= 1 36549
+ 36425 0
s 36583
+ 36428 0
s 36585
= 36586 208
add0 36425
law 36588
refl 36584
law 36590
subst 36587 36583 36425 36589 36591
addS 36425 0
law 36593
subst 36550 36584 36581 36592 36594
refl 36548
law 36596
subst 36582 36548 36581 36595 36597
= 18912 208
= 18911 1
* 5202 394
* 25013 542
= 36602 1
+ 394 11236
spec 25041 11236 25042
+ 16595 11236
+ 16590 22518
+ 1 22518
= 36607 36608
refl 36606
law 36610
subst 36609 16595 394 16601 36611
= 25014 25018
spec 5193 142 5194
spec 36613 394 36614
subst 36603 36606 36604 36612 36615
subst 36603 36604 36425 36605 36616
= 18911 11253
= 593 1
= 1 5214
= 5214 1
s 26427
= 4754 208
add0 142
law 36624
refl 36622
law 36626
subst 36623 26427 142 36625 36627
addS 142 0
law 36629
subst 36621 36622 591 36628 36630
refl 5038
law 36632
subst 36620 5038 591 36631 36633
subst 36619 5038 5202 5220 36634
refl 18862
law 36636
subst 36618 591 5202 36635 36637
subst 36600 36601 36425 36617 36638
refl 18863
law 36640
subst 36599 18862 36425 36639 36641
subst 36547 36581 36548 36598 36642
subst 36547 36548 36426 36580 36643
refl 36544
law 36645
subst 36546 18863 36426 36644 36646
= 36303 18917
refl 36299
law 36649
subst 36648 8 13 31828 36650
subst 36424 36544 36427 36647 36651
subst 36424 36427 36335 36543 36652
refl 36300
law 36654
subst 36423 36299 36335 36653 36655
subst 36330 36336 36328 36422 36656
subst 36329 36300 36328 36657 36655
+ 36325 36433
+ 8489 142
+ 36338 36660
+ 17 36661
+ 36662 36436
= 36663 1
+ 5148 36324
+ 36321 36665
+ 1 36666
+ 5 36667
+ 15430 36661
+ 36337 36669
+ 5 36670
+ 17 36671
= 36672 1
+ 5 36666
+ 1 36674
+ 17 36670
+ 5 36676
= 36677 8
= 36676 1
+ 5 36665
+ 36321 36680
+ 17 36669
+ 36337 36682
= 36683 36356
+ 17 21865
+ 15430 25
= 36685 36686
spec 5033 5148 5034
spec 36687 36324 36688
refl 36681
law 36690
subst 36684 36680 36326 36689 36691
+ 17 36356
+ 36337 25
= 36693 36694
spec 5033 36321 5034
spec 36695 36665 36696
subst 36679 36681 36327 36692 36697
refl 36675
law 36699
subst 36678 36674 36327 36698 36700
spec 5033 1 5034
spec 32 36666 36702
subst 36673 36675 36328 36701 36703
+ 36324 36433
+ 5 36705
+ 36661 36436
+ 17 36707
= 36708 25
= 36707 1
+ 5148 36323
+ 36321 36711
+ 1 36712
+ 36322 36713
+ 15430 36660
+ 36337 36715
+ 5 36716
+ 36338 36717
= 36718 1
+ 36322 36712
+ 1 36720
+ 36338 36716
+ 5 36722
= 36723 8
= 36722 1
+ 36322 36711
+ 36321 36726
+ 36338 36715
+ 36337 36728
= 36729 36356
+ 36338 21865
+ 36338 1
+ 15430 36732
= 36731 36733
+ 15259 1
+ 5 36735
= 36375 36736
all 36737
spec 34 36322 4018
spec 36738 5148 36739
spec 36734 36323 36740
refl 36727
law 36742
subst 36730 36726 36665 36741 36743
+ 36338 36356
+ 36337 36732
= 36745 36746
spec 36738 36321 36739
spec 36747 36711 36748
subst 36725 36727 36666 36744 36749
refl 36721
law 36751
subst 36724 36720 36666 36750 36752
+ 36338 8
+ 5 36732
= 36754 36755
spec 36738 1 36739
spec 36756 36712 36757
subst 36719 36721 36667 36753 36758
+ 36323 36433
+ 36322 36760
+ 36660 36436
+ 36338 36762
= 36763 36732
= 36762 1
+ 36321 21863
+ 1 36766
+ 21941 36767
+ 36337 21903
+ 5 36769
+ 8489 36770
= 36771 1
+ 21941 36766
+ 1 36773
+ 8489 36769
+ 5 36775
= 36776 8
= 36775 1
+ 21941 21863
+ 36321 36779
+ 8489 21903
+ 36337 36781
= 36782 36356
+ 8489 21865
+ 15430 21951
= 36784 36785
+ 15573 1
+ 5 36787
= 21961 36788
all 36789
spec 34 21941 4018
spec 36790 5148 36791
spec 36786 127 36792
refl 36780
law 36794
subst 36783 36779 36711 36793 36795
+ 8489 36356
+ 36337 21951
= 36797 36798
spec 36790 36321 36791
spec 36799 21863 36800
subst 36778 36780 36712 36796 36801
refl 36774
law 36803
subst 36777 36773 36712 36802 36804
+ 8489 8
+ 5 21951
= 36806 36807
spec 36790 1 36791
spec 36808 36766 36809
subst 36772 36774 36713 36805 36810
+ 127 36433
+ 21941 36812
+ 142 36436
+ 8489 36814
= 36815 21951
= 36814 1
+ 127 36432
+ 1 36818
+ 142 36435
+ 5 36820
= 36821 8
= 36820 1
+ 36321 21871
+ 36337 21873
= 36825 36356
refl 36824
law 36827
subst 36826 21871 21863 21876 36828
+ 142 36356
+ 36337 143
= 36830 36831
spec 5099 36321 5100
spec 36832 5148 36833
subst 36823 36824 36766 36829 36834
refl 36819
law 36836
subst 36822 36818 36766 36835 36837
spec 5099 1 5100
spec 5209 36432 36839
subst 36817 36819 36767 36838 36840
refl 36813
law 36842
subst 36816 36812 36767 36841 36843
+ 36660 1
+ 8489 143
= 36845 36846
spec 21963 127 21964
spec 36847 36433 36848
subst 36765 36813 36768 36844 36849
subst 36765 36768 36713 36811 36850
refl 36761
law 36852
subst 36764 36760 36713 36851 36853
+ 36661 1
+ 36338 36845
= 36855 36856
spec 36377 36323 36378
spec 36857 36433 36858
subst 36710 36761 36714 36854 36859
subst 36710 36714 36667 36759 36860
refl 36706
law 36862
subst 36709 36705 36667 36861 36863
+ 36662 1
+ 17 36855
= 36865 36866
spec 5052 36324 5053
spec 36867 36433 36868
subst 36664 36706 36668 36864 36869
subst 36664 36668 36328 36704 36870
+ 36325 35201
+ 36662 36313
= 36873 36865
= 36313 1
* 36426 1
* 36429 5
= 36877 1
* 36425 1
+ 55 36879
* 36428 5
+ 766 36881
= 36882 1
+ 1 36879
+ 5 36881
= 36885 8
= 36881 1
+ 22701 1784
* 22518 5
+ 36889 2013
= 36890 1
+ 36321 1784
+ 36337 2013
= 36893 36356
refl 36892
law 36895
subst 36894 1784 5148 21889 36896
= 36890 21893
= 36889 1
* 142 5148
* 394 15430
= 36901 1
* 5119 394
* 21941 1
* 5 1784
= 36904 36905
spec 85 142 15320
spec 36906 394 36907
* 1581 394
* 1782 542
= 36910 11253
refl 36909
law 36912
subst 36911 1581 5119 5151 36913
= 1 36910
spec 11269 1 11270
spec 15378 394 36916
subst 36915 36909 36900 36917 36913
subst 36902 36909 36903 36914 36918
subst 36902 36903 36321 36908 36919
* 394 2013
= 36921 1784
refl 22702
law 36923
subst 36922 1784 5148 21889 36924
* 22518 1
* 394 3173
= 36926 36927
spec 11269 394 11270
spec 36928 1 36929
subst 36899 22702 36900 36925 36930
subst 36899 36900 36321 36920 36931
refl 36888
law 36933
subst 36898 22701 36321 36932 36934
subst 36891 36892 36432 36897 36935
* 36428 1
+ 36926 3173
= 36937 36938
* 36572 1
* 15258 1
+ 36941 59
= 36940 36942
all 36943
spec 80 11236 4018
spec 36944 394 36945
spec 36939 1 36946
subst 36887 36888 36432 36936 36947
refl 36884
law 36949
subst 36886 36879 36432 36948 36950
+ 1 36881
= 36882 36952
refl 36880
law 36954
subst 36953 55 1 5182 36955
subst 36883 36884 36433 36951 36956
* 36429 1
+ 55 36937
= 36958 36959
spec 5193 36425 5194
spec 36960 1 36961
subst 36878 36880 36433 36957 36962
= 36313 64
subst 36964 18863 36426 36644 36316
subst 36875 36876 36433 36963 36965
refl 36872
law 36967
subst 36874 35201 36433 36966 36968
+ 1 36313
= 36319 36970
= 36310 1
= 36310 5041
= 36309 1
= 36309 70
refl 36306
law 36976
subst 36975 18863 36426 36644 36977
subst 36974 36459 36332 36501 36978
refl 36307
law 36980
subst 36973 36306 36332 36979 36981
subst 36972 36359 36325 36389 36982
+ 36307 35201
refl 36984
law 36985
subst 36971 36307 36325 36983 36986
subst 36320 36872 36659 36969 36987
subst 36320 36659 36328 36871 36988
subst 36320 36328 36300 36658 36989
subst 36312 35201 17 36318 36990
subst 36305 36307 542 36308 36991
mp 36301 36302 36992
intro 36993
mp 36298 4018 36994
intro 36995
gen 36996
mp 36293 4018 36997
intro 36998
dne 36999
mp 36290 4018 37000
intro 37001
gen 37002
mp 495 36286 37003
intro 37004
dne 37005
mp 509 36280 37006
intro 37007
intro 37008
intro 37009
gen 37010
gen 37011
gen 37012
gen 37013
gen 37014
mp 519 36273 37015
intro 37016
* 696 1909
+ 127 37018
= 37019 1
* 1 5144
* 17 21106
* 1 37022
+ 17 2056
+ 5 37024
+ 37023 37025
+ 22752 37026
+ 37021 37027
+ 64 37028
* 5 1909
+ 37030 127
* 37031 591
+ 37032 17
= 1 37033
= 37033 1
+ 37023 37024
+ 22752 37036
+ 37021 37037
+ 64 37038
+ 37039 5
* 5 2054
* 142 142
* 127 37042
* 5 37043
+ 127 15570
+ 37044 37045
+ 22676 37046
+ 37041 37047
+ 15271 37048
+ 37049 17
= 37050 1
+ 37038 5
+ 64 37052
+ 37048 17
+ 15271 37054
= 37055 27678
= 37054 1
+ 37037 5
+ 37021 37058
+ 37047 17
+ 37041 37060
+ 37041 1
= 37061 37062
= 37060 1
+ 37036 5
+ 22752 37065
+ 37046 17
+ 22676 37067
+ 22676 1
= 37068 37069
= 37067 1
+ 37024 5
+ 37023 37072
+ 37045 17
+ 37044 37074
+ 37044 1
= 37075 37076
= 37074 1
+ 5 2056
+ 17 37079
+ 127 25
+ 17 128
= 37081 37082
spec 5210 5 5211
spec 37083 2056 37084
+ 17 27946
+ 15570 17
+ 127 37087
= 37088 128
spec 27159 5 27160
refl 37086
law 37091
subst 37089 27946 37079 37090 37092
+ 37045 1
+ 127 27157
= 37094 37095
spec 5229 2056 5230
spec 37096 5 37097
subst 37078 37086 37080 37093 37098
subst 37078 37080 37025 37085 37099
refl 37073
law 37101
subst 37077 37072 37025 37100 37102
+ 37046 1
+ 37044 37094
= 37104 37105
* 394 394
* 142 37107
* 17 37108
+ 37109 5
+ 37110 1
+ 37109 8
= 37111 37112
all 37113
spec 23 37023 4018
spec 37114 37024 37115
spec 37106 5 37116
subst 37071 37073 37026 37103 37117
refl 37066
law 37119
subst 37070 37065 37026 37118 37120
+ 37047 1
+ 22676 37104
= 37122 37123
+ 11237 5
+ 37125 1
+ 11237 8
= 37126 37127
all 37128
spec 23 22752 4018
spec 37129 37036 37130
spec 37124 5 37131
subst 37064 37066 37027 37121 37132
refl 37059
law 37134
subst 37063 37058 37027 37133 37135
+ 37048 1
+ 37041 37122
= 37137 37138
* 17 11243
+ 37140 5
+ 37141 1
+ 37140 8
= 37142 37143
all 37144
spec 23 37021 4018
spec 37145 37037 37146
spec 37139 5 37147
subst 37057 37059 37028 37136 37148
refl 37053
law 37150
subst 37056 37052 37028 37149 37151
+ 37049 1
+ 15271 37137
= 37153 37154
spec 27950 37038 27951
spec 37155 5 37156
subst 37051 37053 37029 37152 37157
= 37033 42
= 37032 1
+ 22752 17
+ 64 37161
* 37162 4166
+ 22676 127
+ 15271 37164
* 37165 5202
= 37166 1
+ 64 37021
+ 37168 37037
+ 15271 37041
+ 37170 1
+ 15271 37062
= 37171 37172
spec 27950 37021 27951
spec 37173 37037 37174
* 64 4166
* 37161 4166
+ 37176 37177
* 15271 5202
* 37164 5202
+ 37179 37180
= 37181 1
+ 37168 37177
+ 37170 37180
= 37184 37171
= 37180 1
+ 22752 37023
+ 37187 37024
+ 22676 37044
+ 37189 1
+ 22676 37076
= 37190 37191
spec 37129 37023 37130
spec 37192 37024 37193
* 22752 4166
* 17 4166
+ 37195 37196
* 22676 5202
* 127 5202
+ 37198 37199
= 37200 1
+ 37187 37196
+ 37189 37199
= 37203 37190
= 37199 1
+ 8491 2056
+ 16439 15570
= 37207 27158
refl 37206
law 37209
subst 37208 8491 17 22262 37210
* 127 246
+ 16439 268
= 37212 37213
spec 27441 51 27442
spec 37214 127 37215
subst 37205 37206 37024 37211 37216
refl 37202
law 37218
subst 37204 37196 37024 37217 37219
+ 1 37199
= 37200 37221
= 37198 1
* 22752 51
* 22752 127
+ 37224 37225
* 22676 51
* 22676 142
+ 37227 37228
= 37229 1
+ 22752 37225
+ 22676 37228
= 37232 37069
= 37228 1
* 2056 127
* 1 37235
* 15570 142
* 5 37237
= 37238 59
spec 15752 127 15753
refl 37236
law 37241
subst 37239 37235 37022 37240 37242
* 22676 1
* 5 15750
= 37244 37245
spec 85 2056 15320
spec 37246 127 37247
subst 37234 37236 37023 37243 37248
refl 37231
law 37250
subst 37233 37225 37023 37249 37251
+ 1 37228
= 37229 37253
spec 53 22752 4018
refl 37226
law 37256
subst 37254 37224 22752 37255 37257
subst 37230 37231 37187 37252 37258
* 22676 246
+ 37227 37244
= 37260 37261
* 11237 8
* 11237 5
* 11237 1
+ 37264 37265
= 37263 37266
all 37267
spec 74 22752 4018
spec 37268 51 37269
spec 37262 127 37270
subst 37223 37226 37187 37259 37271
refl 37197
law 37273
subst 37222 37195 37187 37272 37274
subst 37201 37202 37188 37220 37275
* 37164 1
+ 37244 268
= 37277 37278
* 37125 1
+ 37265 59
= 37280 37281
all 37282
spec 80 22752 4018
spec 37283 17 37284
spec 37279 4166 37285
subst 37186 37197 37188 37276 37286
subst 37186 37188 37037 37194 37287
refl 37183
law 37289
subst 37185 37177 37037 37288 37290
+ 1 37180
= 37181 37292
= 37179 1
* 64 51
* 64 127
+ 37295 37296
* 15271 51
* 15271 142
+ 37298 37299
= 37300 1
+ 64 37296
+ 15271 37299
= 37303 27678
spec 15714 127 15715
refl 37302
law 37306
subst 37304 37296 37021 37305 37307
+ 1 37299
= 37300 37309
spec 53 64 4018
refl 37297
law 37312
subst 37310 37295 64 37311 37313
subst 37301 37302 37168 37308 37314
* 15271 246
+ 37298 15712
= 37316 37317
* 2056 8
+ 25780 15288
= 37319 37320
all 37321
spec 74 64 4018
spec 37322 51 37323
spec 37318 127 37324
subst 37294 37297 37168 37315 37325
refl 37178
law 37327
subst 37293 37176 37168 37326 37328
subst 37182 37183 37169 37291 37329
* 37165 1
+ 15712 37277
= 37331 37332
* 27946 1
+ 15288 59
= 37334 37335
all 37336
spec 80 64 4018
spec 37337 37161 37338
spec 37333 4166 37339
subst 37167 37178 37169 37330 37340
subst 37167 37169 37039 37175 37341
* 37162 313
* 37165 591
= 37344 37331
= 591 1
= 1 5038
= 5038 1
= 36622 208
refl 4149
law 37350
subst 37349 4148 127 30032 37351
addS 127 0
law 37353
subst 37348 4149 313 37352 37354
refl 4143
law 37356
subst 37347 4143 313 37355 37357
subst 37346 4143 4166 5044 37358
refl 37343
law 37360
subst 37345 313 4166 37359 37361
* 1 591
= 37032 37363
= 37031 1
+ 64 22752
+ 37366 17
+ 15271 22676
+ 37368 1
+ 15271 37069
= 37369 37370
spec 27950 22752 27951
spec 37371 17 37372
= 37031 4139
= 37030 1
* 1 37079
spec 27816 2056 27817
= 37030 59
= 1909 1
= 1909 42
refl 475
law 37381
subst 37380 378 2056 15682 37382
subst 37379 27946 37079 37090 37383
refl 478
law 37385
subst 37378 475 37079 37384 37386
subst 37375 37376 37366 37377 37387
refl 479
law 37389
subst 37374 478 37366 37388 37390
subst 37365 37367 37162 37373 37391
refl 480
law 37393
subst 37364 479 37162 37392 37394
subst 37160 37343 37163 37362 37395
subst 37160 37163 37039 37342 37396
refl 481
law 37398
subst 37159 480 37039 37397 37399
subst 37035 37040 37029 37158 37400
subst 37034 481 37029 37401 37399
+ 37023 37079
+ 22752 37403
+ 37021 37404
+ 64 37405
+ 17 37406
+ 17 15570
+ 37044 37408
+ 22676 37409
+ 37041 37410
+ 15271 37411
+ 127 37412
= 37413 1
+ 17 37405
+ 64 37415
+ 127 37411
+ 15271 37417
= 37418 27678
= 37417 1
+ 17 37404
+ 37021 37421
+ 127 37410
+ 37041 37423
= 37424 37062
= 37423 1
+ 17 37403
+ 22752 37427
+ 127 37409
+ 22676 37429
= 37430 37069
= 37429 1
+ 37023 37080
+ 127 37408
+ 37044 37434
= 37435 37076
refl 37433
law 37437
subst 37436 37080 37025 37085 37438
+ 127 37076
+ 37044 128
= 37440 37441
spec 5210 37023 5211
spec 37442 37079 37443
subst 37432 37433 37026 37439 37444
refl 37428
law 37446
subst 37431 37427 37026 37445 37447
+ 127 37069
+ 22676 128
= 37449 37450
spec 5210 22752 5211
spec 37451 37403 37452
subst 37426 37428 37027 37448 37453
refl 37422
law 37455
subst 37425 37421 37027 37454 37456
+ 127 37062
+ 37041 128
= 37458 37459
spec 5210 37021 5211
spec 37460 37404 37461
subst 37420 37422 37028 37457 37462
refl 37416
law 37464
subst 37419 37415 37028 37463 37465
+ 127 27678
+ 15271 128
= 37467 37468
spec 5210 64 5211
spec 37469 37405 37470
subst 37414 37416 37029 37466 37471
= 37019 128
= 37018 1
+ 1 5157
+ 51 37475
* 37476 37079
+ 5 15390
+ 51 37478
* 37479 37408
= 37480 1
+ 37021 37187
+ 64 37482
+ 37079 37483
+ 37041 37189
+ 15271 37485
+ 37408 37486
= 37487 1
+ 37023 2056
+ 22752 37489
+ 37021 37490
+ 64 37491
+ 5 37492
+ 37044 15570
+ 22676 37494
+ 37041 37495
+ 15271 37496
+ 17 37497
= 37498 1
+ 5 37491
+ 64 37500
+ 17 37496
+ 15271 37502
= 37503 27678
= 37502 1
+ 5 37490
+ 37021 37506
+ 17 37495
+ 37041 37508
= 37509 37062
= 37508 1
+ 5 37489
+ 22752 37512
+ 17 37494
+ 22676 37514
= 37515 37069
+ 17 37076
+ 37044 25
= 37517 37518
spec 5033 37023 5034
spec 37519 2056 37520
refl 37513
law 37522
subst 37516 37512 37403 37521 37523
+ 17 37069
+ 22676 25
= 37525 37526
spec 5033 22752 5034
spec 37527 37489 37528
subst 37511 37513 37404 37524 37529
refl 37507
law 37531
subst 37510 37506 37404 37530 37532
+ 17 37062
+ 37041 25
= 37534 37535
spec 5033 37021 5034
spec 37536 37490 37537
subst 37505 37507 37405 37533 37538
refl 37501
law 37540
subst 37504 37500 37405 37539 37541
spec 27758 37491 27759
subst 37499 37501 37406 37542 37543
+ 2056 37483
+ 5 37545
+ 15570 37486
+ 17 37547
= 37548 25
= 37547 1
+ 2056 37482
+ 64 37551
+ 15570 37485
+ 15271 37553
= 37554 27678
= 37553 1
+ 2056 37187
+ 37021 37557
+ 15570 37189
+ 37041 37559
= 37560 37062
= 37559 1
+ 2056 37023
+ 22752 37563
+ 15570 37044
+ 22676 37565
= 37566 37069
spec 27159 37023 27160
refl 37564
law 37569
subst 37567 37563 37489 37568 37570
+ 15570 37069
+ 22676 27157
= 37572 37573
+ 11236 8
+ 5 29747
= 37575 37576
all 37577
spec 34 2056 4018
spec 37578 22752 37579
spec 37574 37023 37580
subst 37562 37564 37490 37571 37581
refl 37558
law 37583
subst 37561 37557 37490 37582 37584
+ 15570 37062
+ 37041 27157
= 37586 37587
spec 37578 37021 37579
spec 37588 37187 37589
subst 37556 37558 37491 37585 37590
refl 37552
law 37592
subst 37555 37551 37491 37591 37593
+ 15570 27678
+ 15271 27157
= 37595 37596
spec 37578 64 37579
spec 37597 37482 37598
subst 37550 37552 37492 37594 37599
refl 37546
law 37601
subst 37549 37545 37492 37600 37602
+ 37408 1
+ 17 27157
= 37604 37605
spec 5052 2056 5053
spec 37606 37483 37607
subst 37488 37546 37493 37603 37608
subst 37488 37493 37406 37544 37609
* 51 37079
* 37475 37079
+ 37611 37612
* 51 37408
* 37478 37408
+ 37614 37615
= 37616 1
+ 37079 37612
+ 37408 37615
= 37619 37604
= 37615 1
+ 37021 37023
+ 37366 37622
+ 37041 37044
+ 37368 37624
= 37625 1
+ 22752 37622
+ 64 37627
+ 22676 37624
+ 15271 37629
= 37630 27678
+ 22676 37062
+ 37041 37069
= 37632 37633
+ 11237 1
+ 5 37635
= 37127 37636
all 37637
spec 34 22752 4018
spec 37638 37021 37639
spec 37634 37023 37640
refl 37628
law 37642
subst 37631 37627 37482 37641 37643
spec 37371 37622 37372
subst 37626 37628 37483 37644 37645
* 5157 37079
+ 37376 37647
* 5 37408
* 15390 37408
+ 37649 37650
= 37651 1
+ 37366 37647
+ 37368 37650
= 37654 37369
= 37650 1
* 5157 5
* 5157 2056
+ 37657 37658
* 15390 17
* 15390 15570
+ 37660 37661
= 37662 1
+ 37021 37658
+ 37041 37661
= 37665 37062
= 37661 1
* 127 2056
* 1 37668
* 142 15570
* 5 37670
= 37671 59
= 37670 1
* 378 127
* 1050 142
= 37675 5119
refl 37674
law 37677
subst 37676 378 2056 15682 37678
= 1 37675
spec 15764 127 15765
subst 37680 37674 37668 37681 37678
subst 37673 37674 37235 37679 37682
subst 37673 37235 37022 37240 37683
refl 37669
law 37685
subst 37672 37668 37022 37684 37686
spec 15393 2056 15394
subst 37667 37669 37023 37687 37688
refl 37664
law 37690
subst 37666 37658 37023 37689 37691
+ 1 37661
= 37662 37693
= 37660 1
* 1 163
* 5 161
= 37697 59
refl 37696
law 37699
subst 37698 163 5144 15368 37700
spec 15393 5 15394
subst 37695 37696 37021 37701 37702
refl 37659
law 37704
subst 37694 37657 37021 37703 37705
subst 37663 37664 37622 37692 37706
* 15390 25
+ 37660 15391
= 37708 37709
* 2595 8
* 2595 5
* 2595 1
+ 37712 37713
= 37711 37714
all 37715
spec 74 5157 4018
spec 37716 5 37717
spec 37710 2056 37718
subst 37656 37659 37622 37707 37719
refl 37653
law 37721
subst 37655 37647 37622 37720 37722
+ 1 37650
= 37651 37724
refl 37648
law 37726
subst 37725 37376 37366 37377 37727
subst 37652 37653 37623 37723 37728
* 37478 1
+ 59 15391
= 37730 37731
spec 79 5157 36539
spec 37732 37079 37733
subst 37621 37648 37623 37729 37734
subst 37621 37623 37483 37646 37735
refl 37618
law 37737
subst 37620 37612 37483 37736 37738
+ 1 37615
= 37616 37740
= 37614 1
* 51 2056
+ 766 37743
* 51 15570
+ 6113 37745
= 37746 1
+ 5 37743
+ 17 37745
= 37749 25
spec 56 2056 4018
refl 37748
law 37752
subst 37750 37743 2056 37751 37753
+ 1 37745
= 37746 37755
refl 37744
law 37757
subst 37756 766 5 25764 37758
subst 37747 37748 37079 37754 37759
spec 27845 2056 27846
subst 37742 37744 37079 37760 37761
refl 37613
law 37763
subst 37741 37611 37079 37762 37764
subst 37617 37618 37484 37739 37765
* 37479 1
+ 55 37730
= 37767 37768
spec 5193 37475 5194
spec 37769 37079 37770
subst 37481 37613 37484 37766 37771
subst 37481 37484 37406 37610 37772
* 37476 475
* 37479 1909
= 37775 37767
refl 37774
law 37777
subst 37776 475 37079 37384 37778
* 1 1909
= 37018 37780
= 696 1
+ 37475 51
+ 37478 51
= 37784 1
+ 51 5157
+ 1 37786
spec 21386 5157 21388
+ 5157 51
+ 1 37789
+ 15390 51
+ 5 37791
= 37792 8
+ 15390 1
+ 1 15390
= 37794 37795
spec 15 5157 4018
spec 37796 51 37797
refl 37790
law 37799
subst 37793 37789 37786 37798 37800
+ 37478 1
+ 5 37794
= 37802 37803
spec 22 5157 21415
spec 37804 51 37805
subst 37785 37790 37787 37801 37806
subst 37785 37787 37476 37788 37807
s 37475
= 1 37784
+ 37475 0
s 37811
+ 37478 0
s 37813
= 37814 208
add0 37475
law 37816
refl 37812
law 37818
subst 37815 37811 37475 37817 37819
addS 37475 0
law 37821
subst 37785 37812 37809 37820 37822
refl 37783
law 37824
subst 37810 37783 37809 37823 37825
= 696 208
= 598 1
* 4166 1
* 5202 5
= 37830 1
+ 55 268
+ 766 1579
= 37833 1
+ 1 268
+ 5 1579
= 37836 8
refl 37835
law 37838
subst 37837 268 5157 15400 37839
+ 1 1579
= 37833 37841
refl 37832
law 37843
subst 37842 55 1 5182 37844
subst 37834 37835 37475 37840 37845
* 5202 1
+ 55 1581
= 37847 37848
spec 5193 127 5194
spec 37849 1 37850
subst 37831 37832 37475 37846 37851
= 598 64
refl 318
law 37854
subst 37853 313 4166 37359 37855
subst 37828 37829 37475 37852 37856
refl 474
law 37858
subst 37827 318 37475 37857 37859
subst 37782 37809 37783 37826 37860
subst 37782 37783 37476 37808 37861
refl 476
law 37863
subst 37781 474 37476 37862 37864
subst 37474 37774 37477 37779 37865
subst 37474 37477 37406 37773 37866
refl 477
law 37868
subst 37473 476 37406 37867 37869
subst 37020 37407 37029 37472 37870
subst 37020 37029 481 37402 37871
gen 37872
gen 37873
gen 37874
gen 37875
mp 486 37017 37876
intro 37877
imp 453 35882
all 37879
imp 37880 89
all 37881
imp 37882 89
imp 219 37883
all 37884
spec 37884 1 4018
spec 107 1 4018
mp 107 37886 37887
intro 37888
imp 317 35882
all 37890
imp 37891 89
all 37892
imp 37893 89
imp 409 37894
imp 37884 37895
all 37896
imp 784 464
all 37898
imp 37899 89
all 37900
imp 37901 89
imp 112 37902
ind 37884
s 30506
* 37905 1
* 333 0
s 37907
= 37906 37908
imp 37909 89
all 37910
imp 37911 89
imp 784 37912
all 37913
spec 37900 0 4018
mp 37914 37915 19597
intro 37916
intro 37917
mp 37903 37904 37918
spec 35164 5 35165
mp 117 37920 35167
mp 409 37921 4018
mp 219 4018 37922
* 18912 17
s 37924
= 35892 37925
imp 37926 89
all 37927
imp 37928 89
imp 3195 37929
all 37930
imp 37931 89
all 37932
imp 37933 89
* 414 5
= 37935 36072
imp 37936 89
all 37937
imp 37938 89
imp 37939 89
all 37940
* 544 5
= 37942 36083
imp 37943 89
all 37944
imp 37945 89
imp 37946 89
all 37947
imp 37948 89
imp 1877 37949
imp 26193 37950
imp 34699 37951
imp 4315 37952
imp 30501 9208
imp 259 37954
all 37955
* 715 5
s 36108
= 37957 37958
imp 37959 89
all 37960
imp 37961 89
imp 37962 89
all 37963
imp 37964 89
imp 409 37965
imp 22972 37966
imp 37956 37967
imp 23044 37968
all 37969
imp 393 9293
imp 259 37971
all 37972
* 3839 5
* 6930 1
s 37975
= 37974 37976
imp 37977 89
all 37978
imp 37979 89
imp 37980 89
all 37981
imp 37982 89
imp 409 37983
imp 405 37984
imp 37973 37985
imp 23082 37986
all 37987
all 37988
spec 430 127 4018
spec 37989 17 37990
spec 37970 17 37991
spec 37953 5 37992
mp 389 37993 4018
mp 401 37994 4018
mp 22874 37995 26230
mp 2204 37996 4018
* 36213 17
s 37998
= 36241 37999
imp 38000 89
all 38001
imp 38002 89
imp 1198 38003
all 38004
imp 38005 89
all 38006
imp 38007 89
* 34921 1
* 34952 17
s 38010
= 38009 38011
imp 38012 89
all 38013
imp 38014 89
imp 1073 38015
all 38016
imp 38017 89
all 38018
imp 38019 89
* 142 37999
+ 38021 17
* 36213 38022
s 38023
= 36241 38024
imp 38025 89
all 38026
imp 38027 89
imp 1198 38028
all 38029
* 17 36072
+ 38031 1
spec 38018 38032 4018
* 3839 1
= 38034 5
imp 38035 89
all 38036
imp 38037 89
s 36313
* 35940 38039
* 127 38039
+ 38041 5
* 18912 38042
s 38043
= 1 38024
* 36213 1
s 38046
* 142 38047
+ 38048 1
* 36213 38049
s 38050
* 36215 38047
= 38051 38052
* 34952 1
s 38054
* 5 38055
+ 38056 1
* 34952 38057
s 38058
* 34952 5
s 38060
* 38061 38055
= 38059 38062
all 38063
spec 441 18912 4018
spec 38064 127 38065
spec 38053 5 38066
refl 38044
law 38068
subst 38045 38044 38040 38067 38069
imp 3102 89
* 36215 37999
= 36241 38072
imp 38073 89
all 38074
imp 38075 89
* 34952 394
s 38077
= 38034 38078
imp 38079 89
all 38080
imp 38081 89
* 38078 5
= 38034 38083
imp 38084 89
all 38085
imp 38086 89
imp 38082 38087
= 36165 17
imp 38089 89
all 38090
imp 38091 89
= 36165 69
imp 38093 89
all 38094
imp 38095 89
imp 38092 38096
all 38097
* 208 542
s 38099
spec 279 38100 4018
spec 38098 35940 38101
spec 38088 38039 38102
= 38009 38078
imp 38104 89
all 38105
imp 38106 89
imp 913 38107
spec 38108 1 4018
spec 224 142 4201
spec 281 142 4133
mp 1198 38111 4018
mp 34197 38110 38112
mp 38071 38113 4018
mp 1034 38109 38114
mp 36245 38103 38115
mp 38076 4018 38116
intro 38117
* 34952 127
s 38119
* 38078 38120
= 38009 38121
imp 38122 89
all 38123
imp 38124 89
subst 755 1 142 4018 5438
* 1069 720
s 38127
* 38128 1
= 38129 5
imp 38130 89
all 38131
imp 38132 89
* 38039 35940
= 1 38072
* 36215 1
* 1 36215
= 38136 38137
spec 66 35940 4018
spec 38138 38039 38139
refl 38040
law 38141
subst 38135 38040 38134 38140 38142
* 6900 1
= 38144 37999
imp 38145 89
all 38146
imp 38147 89
= 38129 38120
imp 38149 89
all 38150
imp 38151 89
* 38120 5
= 38129 38153
imp 38154 89
all 38155
imp 38156 89
imp 38152 38157
* 3264 808
s 38159
* 38160 1
= 38161 17
imp 38162 89
all 38163
imp 38164 89
= 38161 69
imp 38166 89
all 38167
imp 38168 89
imp 38165 38169
all 38170
spec 279 6871 4018
spec 38171 38039 38172
spec 38158 35940 38173
* 6871 17
= 38175 38039
spec 38146 17 4018
mp 38176 38177 4018
intro 38178
mp 38148 38174 38179
subst 38133 38134 38040 38143 38180
subst 38125 142 1 38126 38181
mp 38076 4018 38182
intro 38183
mp 38071 38118 38184
intro 38185
dne 38186
subst 38038 38040 38044 38070 38187
intro 38188
gen 38189
mp 38030 38033 38190
intro 38191
mp 38020 4018 38192
intro 38193
gen 38194
mp 37938 4018 38195
intro 38196
dne 38197
mp 38008 4018 38198
intro 38199
gen 38200
mp 37941 37997 38201
intro 38202
dne 38203
mp 37934 4018 38204
intro 38205
gen 38206
mp 37882 37923 38207
intro 38208
dne 38209
intro 38210
intro 38211
gen 38212
mp 37897 37919 38213
mp 37885 37889 38214
intro 38215
intro 38216
gen 38217
gen 38218
mp 473 37878 38219
intro 38220
* 17 18971
+ 38222 5
* 127 38223
s 38224
= 38225 1
* 5 2283
* 1 38227
+ 5118 15271
+ 38228 38229
+ 51 38230
s 378
* 38232 18971
= 1 38233
= 38233 1
+ 51 15271
+ 51 5118
* 38236 38237
+ 51 2056
+ 51 5144
* 38239 38240
= 38241 1
+ 38228 15271
+ 38237 38243
* 5 37022
+ 38245 2056
+ 38240 38246
= 38247 1
+ 5118 38243
+ 51 38249
+ 5144 38246
+ 51 38251
= 38252 246
+ 38245 1
+ 5144 38254
+ 38245 5146
= 38255 38256
+ 2054 8
+ 2054 1
+ 5 38259
= 38258 38260
all 38261
spec 34 5118 4018
spec 38262 38228 38263
spec 38257 15271 38264
refl 38250
law 38266
subst 38253 38249 38230 38265 38267
+ 38240 1
+ 51 5146
= 38269 38270
spec 21480 5118 21481
spec 38271 38243 38272
subst 38248 38250 38231 38268 38273
* 51 38237
* 15271 38237
+ 38275 38276
* 51 38240
* 2056 38240
+ 38278 38279
= 38280 1
+ 38237 38276
+ 38240 38279
= 38283 38269
= 38279 1
+ 15271 38228
+ 2056 1
+ 1 2056
= 38287 38288
spec 15 15271 4018
spec 38289 38228 38290
* 15271 5118
+ 37298 38292
* 2056 51
* 2056 5144
+ 38294 38295
= 38296 1
+ 15271 38292
+ 2056 38295
= 38299 38287
= 38295 1
* 1 2283
* 5 38302
* 5 21106
* 17 38304
= 38305 1
* 64 2283
spec 15714 2283 15715
* 59 2283
* 69 21106
* 1 21106
= 38310 38311
refl 38309
law 38313
subst 38312 59 64 15562 38314
= 1 38310
spec 84 2283 15725
subst 38316 38309 38303 38317 38314
subst 38306 38309 38307 38315 38318
subst 38306 38307 38228 38308 38319
* 17 5118
* 5 38321
* 127 5144
* 17 38323
= 38324 70
= 38323 1
* 5118 17
spec 15319 17 15321
* 70 17
* 163 127
= 38330 5157
refl 38329
law 38332
subst 38331 70 5118 5160 38333
= 1 38330
spec 15292 17 15331
subst 38335 38329 38321 38336 38333
subst 38326 38329 38327 38334 38337
subst 38326 38327 38302 38328 38338
refl 38322
law 38340
subst 38325 38321 38302 38339 38341
spec 15290 5118 15295
subst 38301 38322 38303 38342 38343
subst 38301 38303 38228 38320 38344
refl 38298
law 38346
subst 38300 38292 38228 38345 38347
+ 1 38295
= 38296 38349
spec 53 15271 4018
refl 38293
law 38352
subst 38350 37298 15271 38351 38353
subst 38297 38298 38286 38348 38354
* 2056 246
+ 38294 15288
= 38356 38357
* 15570 8
+ 22678 15750
= 38359 38360
all 38361
spec 74 15271 4018
spec 38362 51 38363
spec 38358 5118 38364
subst 38285 38293 38286 38355 38365
subst 38285 38286 38243 38291 38366
refl 38282
law 38368
subst 38284 38276 38243 38367 38369
+ 1 38279
= 38280 38371
= 38278 1
* 51 5118
+ 7048 38374
* 51 5144
+ 7048 38376
= 38377 1
+ 51 38374
+ 51 38376
= 38380 246
spec 56 5118 4018
refl 38379
law 38383
subst 38381 38374 5118 38382 38384
+ 1 38376
= 38377 38386
refl 38375
law 38388
subst 38387 7048 51 7128 38389
subst 38378 38379 38237 38385 38390
spec 21568 5118 21574
subst 38373 38375 38237 38391 38392
refl 38277
law 38394
subst 38372 38275 38237 38393 38395
subst 38281 38282 38244 38370 38396
* 38239 1
+ 55 15288
= 38398 38399
spec 5193 15271 5194
spec 38400 38237 38401
subst 38242 38277 38244 38397 38402
subst 38242 38244 38231 38274 38403
* 38236 432
* 38239 18971
= 38406 38398
= 18971 1
+ 5118 51
+ 1 5144
= 5146 38410
spec 15 5118 4018
spec 38411 51 38412
s 5118
+ 5144 51
= 1 38415
= 38415 1
+ 5118 0
s 38418
+ 5144 0
s 38420
= 38421 208
add0 5118
law 38423
refl 38419
law 38425
subst 38422 38418 5118 38424 38426
addS 5118 0
law 38428
subst 38417 38419 38414 38427 38429
refl 38409
law 38431
subst 38416 38409 38414 38430 38432
= 18971 208
refl 432
law 38435
subst 38434 70 5118 5160 38436
subst 38408 38414 38409 38433 38437
subst 38408 38409 38237 38413 38438
refl 38405
law 38440
subst 38407 432 38237 38439 38441
* 1 18971
= 38233 38443
= 38232 1
+ 15271 51
spec 38289 51 38290
s 15271
+ 2056 51
= 1 38449
= 38449 1
+ 15271 0
s 38452
+ 2056 0
s 38454
= 38455 208
add0 15271
law 38457
refl 38453
law 38459
subst 38456 38452 15271 38458 38460
addS 15271 0
law 38462
subst 38451 38453 38448 38461 38463
refl 38446
law 38465
subst 38450 38446 38448 38464 38466
= 38232 208
refl 437
law 38469
subst 38468 69 15271 15301 38470
subst 38445 38448 38446 38467 38471
subst 38445 38446 38236 38447 38472
refl 438
law 38474
subst 38444 437 38236 38473 38475
subst 38235 38405 38238 38442 38476
subst 38235 38238 38231 38404 38477
subst 38234 438 38231 38478 38475
+ 38230 51
+ 5144 2056
+ 38245 38481
+ 38482 51
= 38483 1
+ 51 38229
+ 38228 38485
+ 38245 246
+ 51 38254
= 38487 38488
* 17 37043
+ 38490 8
+ 38490 1
+ 5 38492
= 38491 38493
all 38494
spec 34 38228 4018
spec 38495 51 38496
spec 38489 38229 38497
+ 38229 51
+ 38228 38499
+ 38481 51
+ 38245 38501
= 38502 38254
= 38501 1
+ 5118 38236
+ 5144 246
= 38506 38270
spec 38262 51 38263
spec 38507 15271 38508
+ 5118 38446
+ 5144 38449
= 38511 5146
refl 38510
law 38513
subst 38512 38446 38236 38447 38514
+ 38481 1
+ 5144 38287
= 38516 38517
+ 2054 5
+ 38519 1
= 38520 38258
all 38521
spec 23 5118 4018
spec 38522 15271 38523
spec 38518 51 38524
subst 38504 38510 38505 38515 38525
subst 38504 38505 38485 38509 38526
refl 38500
law 38528
subst 38503 38499 38485 38527 38529
+ 38482 1
+ 38245 38516
= 38531 38532
+ 38490 5
+ 38534 1
= 38535 38491
all 38536
spec 23 38228 4018
spec 38537 38229 38538
spec 38533 51 38539
subst 38484 38500 38486 38530 38540
subst 38484 38486 38231 38498 38541
s 38230
= 1 38483
+ 38230 0
s 38545
+ 38482 0
s 38547
= 38548 208
add0 38230
law 38550
refl 38546
law 38552
subst 38549 38545 38230 38551 38553
addS 38230 0
law 38555
subst 38484 38546 38543 38554 38556
refl 38480
law 38558
subst 38544 38480 38543 38557 38559
= 38225 208
= 38224 1
+ 25776 5
+ 1 38563
* 17 38564
* 5 2056
+ 38566 17
+ 5 38567
* 127 38568
= 38569 1
* 17 38563
+ 70 38571
* 127 38567
+ 163 38573
= 38574 1
+ 5118 38571
+ 5144 38573
= 38577 5146
= 38573 1
* 17 25776
+ 38580 69
* 127 38566
+ 38582 378
= 38583 1
+ 38228 69
+ 38245 378
= 38586 38254
refl 38585
law 38588
subst 38587 69 15271 15301 38589
+ 1 378
= 38583 38591
= 38582 1
* 17 15271
* 1 38594
* 5 37668
= 38596 59
= 37668 1
* 15271 17
spec 15290 17 15295
* 69 17
= 37674 5157
refl 38601
law 38603
subst 38602 69 15271 15301 38604
= 1 37674
spec 15307 17 15308
subst 38606 38601 38594 38607 38604
subst 38598 38601 38599 38605 38608
subst 38598 38599 38227 38600 38609
refl 38595
law 38611
subst 38597 38594 38227 38610 38612
* 5118 15271
spec 15319 15271 15321
* 70 15271
* 163 2056
= 38617 22752
refl 38616
law 38619
subst 38618 70 5118 5160 38620
= 1 38617
spec 15292 15271 15331
subst 38622 38616 38580 38623 38620
subst 38593 38616 38614 38621 38624
subst 38593 38614 38595 38615 38625
subst 38593 38595 38228 38613 38626
refl 38581
law 38628
subst 38592 38580 38228 38627 38629
subst 38584 38585 38243 38590 38630
+ 38566 1
* 127 38632
+ 38582 268
= 38633 38634
spec 27441 25776 27442
spec 38635 5 38636
subst 38579 38581 38243 38631 38637
refl 38576
law 38639
subst 38578 38571 38243 38638 38640
+ 1 38573
= 38574 38642
refl 38572
law 38644
subst 38643 70 5118 5160 38645
subst 38575 38576 38249 38641 38646
spec 27441 1 27442
spec 36482 38563 38648
subst 38570 38572 38249 38647 38649
subst 38570 38249 38230 38265 38650
= 38224 268
= 38223 1
+ 38563 1
+ 38567 5
= 38655 1
+ 25776 13
+ 38566 8
+ 5 38632
= 38658 38659
* 17 15570
+ 38661 8
+ 38661 1
+ 5 38663
= 38662 38664
all 38665
spec 34 25776 4018
spec 38666 1 38667
spec 38660 5 38668
+ 25776 8
+ 38566 18
= 38671 38632
refl 38670
law 38673
subst 38672 8 13 31828 38674
+ 38567 1
+ 38566 25
= 38676 38677
+ 38661 5
+ 38679 1
= 38680 38662
all 38681
spec 23 25776 4018
spec 38682 5 38683
spec 38678 1 38684
subst 38656 38670 38657 38675 38685
subst 38656 38657 38564 38669 38686
= 38223 13
= 38222 1
* 5 38237
* 17 38240
= 38691 1
+ 5 25776
spec 4220 25776 4221
+ 5268 25782
+ 8491 25783
= 38696 1
+ 5 25782
+ 17 25783
= 38699 25
refl 38698
law 38701
subst 38700 25782 25776 25797 38702
+ 1 25783
= 38696 38704
refl 38695
law 38706
subst 38705 5268 5 25946 38707
subst 38697 38698 38693 38703 38708
spec 36498 5118 36499
subst 38692 38695 38693 38709 38710
subst 38692 38693 38563 38694 38711
= 38222 70
refl 433
law 38714
subst 38713 432 38237 38439 38715
subst 38689 38690 38563 38712 38716
refl 434
law 38718
subst 38688 433 38563 38717 38719
subst 38653 38654 38564 38687 38720
refl 435
law 38722
subst 38652 434 38564 38721 38723
subst 38562 38565 38230 38651 38724
refl 436
law 38726
subst 38561 435 38230 38725 38727
subst 38226 38543 38480 38560 38728
subst 38226 38480 38231 38542 38729
subst 38226 38231 438 38479 38730
gen 38731
gen 38732
gen 38733
mp 442 38221 38734
intro 38735
* 6213 5
* 6871 1
s 38738
= 38737 38739
imp 38740 89
all 38741
imp 38742 89
imp 38743 89
all 38744
imp 38745 89
= 58 394
imp 38747 89
all 38748
spec 34698 208 4018
spec 250 1 4018
mp 250 38750 38751
spec 20862 127 20863
+ 208 5
= 38754 17
spec 451 5 4018
+ 6 17
= 38757 1
+ 51 13
+ 183 5
= 1 38760
= 38760 1
+ 4136 5
= 38763 1
+ 51 18
= 38765 246
refl 21385
law 38767
subst 38766 8 13 31828 38768
+ 4136 1
= 38770 5028
spec 21480 5 21481
spec 38771 1 38772
subst 38764 21385 38759 38769 38773
= 38760 13
refl 7
law 38776
subst 38775 6 3785 4239 38777
subst 38762 21478 38759 38774 38778
subst 38761 7 38759 38779 38777
+ 246 5
spec 21479 5 21482
= 38757 42
refl 38754
law 38784
subst 38783 208 246 21520 38785
subst 38758 38781 38759 38782 38786
subst 38758 38759 7 38780 38787
subst 38758 7 17 4018 38788
mp 38755 38756 38789
intro 38790
mp 453 38753 38791
mp 2010 38792 4018
mp 1877 38752 38793
* 19001 5
s 38144
= 38795 38796
imp 38797 89
all 38798
imp 38799 89
imp 38800 89
all 38801
imp 38802 89
* 6213 1
* 6212 6212
* 6212 38805
s 38806
= 38804 38807
imp 38808 89
all 38809
= 246 6212
imp 38811 89
all 38812
imp 38813 89
spec 376 410 4018
= 246 598
imp 38816 89
all 38817
imp 38818 89
imp 259 38819
imp 30453 38820
spec 266 183 4018
spec 38821 394 38822
mp 30449 38823 36050
mp 23044 38824 4018
mp 38814 38815 38825
* 593 720
s 38827
* 38828 5
s 38129
= 38829 38830
imp 38831 89
all 38832
imp 38833 89
imp 38834 89
all 38835
imp 38836 89
* 591 17
* 591 19000
* 38838 38839
+ 38840 5
* 19001 38841
= 38842 38796
imp 38843 89
all 38844
imp 38845 89
* 313 6212
* 4656 38847
+ 38848 1
spec 38835 38849 4018
* 6213 38849
* 6871 38848
s 38852
= 38851 38853
spec 38844 38848 4018
= 38842 1
* 6213 38848
+ 38857 38804
* 19001 38840
+ 38859 38795
= 38860 1
+ 38857 38807
* 19000 19000
* 19000 38863
s 38864
+ 38859 38865
= 38866 1
* 543 38848
s 38868
+ 38857 38869
* 6784 38840
s 38871
+ 38859 38872
= 38873 1
+ 6213 543
* 38875 38848
s 38876
+ 19001 6784
* 38878 38840
s 38879
* 1 38840
s 38881
= 38880 38882
= 1 6900
= 6900 1
+ 313 183
* 38886 542
s 38887
+ 591 313
* 38889 549
s 38890
= 38891 1
+ 6212 543
s 38893
= 1 38878
+ 19001 1
+ 19000 1
s 38897
= 38896 38898
spec 11 6212 4018
spec 38899 543 38900
refl 38875
law 38902
subst 38895 38875 38894 38901 38903
= 38891 208
* 38889 1
+ 601 318
= 38906 38907
+ 593 5
* 38909 1
+ 5563 59
= 38910 38911
all 38912
spec 80 313 4018
spec 38913 183 38914
spec 38908 542 38915
refl 38888
law 38917
subst 38905 38887 38893 38916 38918
subst 38892 38894 38875 38904 38919
s 15441
= 6900 38921
+ 313 17
s 38923
= 1 38889
addS 313 17
law 38926
refl 38886
law 38928
subst 38925 38886 38924 38927 38929
= 593 208
+ 591 127
= 1 38932
refl 38923
law 38934
subst 38933 38923 142 4018 38935
refl 591
law 38937
subst 38931 142 38923 38936 38938
subst 36619 38924 38886 38930 38939
refl 6871
law 38941
subst 38922 591 38886 38940 38942
subst 38885 38888 38875 38920 38943
subst 38884 6871 38875 38944 38942
refl 38877
law 38946
subst 38883 38875 6871 38945 38947
+ 38857 38868
s 38949
+ 38859 38871
s 38951
= 38952 208
= 1 38879
* 38878 1
* 19001 1
* 6784 1
+ 38956 38957
= 38955 38958
+ 38828 5
* 38960 1
* 38828 1
+ 38962 59
= 38961 38963
all 38964
spec 80 6213 4018
spec 38965 543 38966
spec 38959 38848 38967
refl 38876
law 38969
subst 38954 38876 38949 38968 38970
refl 38950
law 38972
subst 38953 38949 38876 38971 38973
addS 38857 38868
law 38975
subst 38874 38950 38877 38974 38976
subst 38874 38877 38853 38948 38977
+ 38859 208
= 38866 38979
= 1 38871
= 38871 1
* 183 4656
* 542 38847
* 38983 38984
* 549 38839
* 1 38986
= 38987 38864
* 313 38838
= 1 38989
= 38989 1
* 313 1388
* 591 5940
= 38993 601
refl 38992
law 38995
subst 38994 1388 542 4018 38996
+ 38566 5144
+ 15271 38998
+ 5 38999
= 1 38993
= 38993 1
+ 5 15271
* 4166 39003
* 5202 37024
= 39005 1
+ 39003 38998
+ 37024 1
+ 17 38287
= 39008 39009
spec 5052 15271 5053
spec 39010 38998 39011
* 51 39003
* 127 39003
+ 39013 39014
* 51 37024
* 142 37024
+ 39016 39017
= 39018 1
+ 39003 39014
+ 37024 39017
= 39021 39008
= 39017 1
+ 5144 38566
+ 1 2054
= 38259 39025
spec 15 5144 4018
spec 39026 38566 39027
* 127 15271
+ 163 39029
* 142 2056
+ 161 39031
= 39032 1
+ 5144 39029
+ 2054 39031
= 39035 38259
= 39031 1
* 17 1050
= 39038 70
refl 25814
law 39040
subst 39039 378 2056 15682 39041
spec 15359 17 15360
* 161 127
= 39044 5157
refl 25774
law 39046
subst 39045 163 5144 15368 39047
= 1 39044
spec 15375 17 15381
subst 39049 25774 39029 39050 39047
subst 39037 25774 25812 39048 39051
subst 39037 25812 25814 39043 39052
subst 39037 25814 38566 39042 39053
refl 39034
law 39055
subst 39036 39029 38566 39054 39056
+ 1 39031
= 39032 39058
refl 39030
law 39060
subst 39059 163 5144 15368 39061
subst 39033 39034 39024 39057 39062
* 142 25
+ 161 1581
= 39064 39065
* 394 8
+ 1782 1784
= 39067 39068
all 39069
spec 74 127 4018
spec 39070 5 39071
spec 39066 15271 39072
subst 39023 39030 39024 39063 39073
subst 39023 39024 38998 39028 39074
refl 39020
law 39076
subst 39022 39014 38998 39075 39077
+ 1 39017
= 39018 39079
= 39016 1
* 51 15271
+ 766 39082
+ 6113 37743
= 39084 1
+ 5 39082
+ 17 37743
= 39087 25
spec 56 15271 4018
refl 39086
law 39090
subst 39088 39082 15271 39089 39091
+ 1 37743
= 39084 39093
refl 39083
law 39095
subst 39094 766 5 25764 39096
subst 39085 39086 39003 39092 39097
spec 27845 15271 27846
subst 39081 39083 39003 39098 39099
refl 39015
law 39101
subst 39080 39013 39003 39100 39102
subst 39019 39020 39007 39078 39103
spec 37849 39003 37850
subst 39006 39015 39007 39104 39105
subst 39006 39007 39000 39012 39106
* 4166 1388
* 5202 5940
= 39109 37847
= 5940 1
* 4136 5
* 4166 17
= 39113 1
+ 766 69
+ 6113 378
= 39116 1
+ 5 69
+ 17 378
= 39119 25
refl 39118
law 39121
subst 39120 69 15271 15301 39122
= 39116 38591
refl 39115
law 39125
subst 39124 766 5 25764 39126
subst 39117 39118 39003 39123 39127
= 37829 37832
spec 5193 17 5194
spec 39129 5 39130
subst 39114 39115 39003 39128 39131
= 5940 5118
refl 1388
law 39134
subst 39133 183 4136 4162 39135
subst 39111 39112 39003 39132 39136
refl 39108
law 39138
subst 39110 1388 39003 39137 39139
* 1 5940
= 38993 39141
subst 39142 313 4166 37359 38996
subst 39002 39108 39004 39140 39143
subst 39002 39004 39000 39107 39144
subst 39001 38992 39000 39145 38996
+ 5 5144
* 4136 39147
+ 17 2054
* 4166 39149
= 39150 1
+ 15271 38566
+ 39147 39152
+ 2056 38661
+ 39149 39154
= 39155 1
+ 5144 39152
+ 5 39157
+ 2054 39154
+ 17 39159
= 39160 25
= 39159 1
+ 15271 39024
+ 2054 38661
+ 2056 39164
= 39165 38287
refl 39163
law 39167
subst 39166 39024 38998 39028 39168
+ 2054 38287
+ 2056 38259
= 39170 39171
+ 11243 8
+ 5 27307
= 39173 39174
all 39175
spec 34 5144 4018
spec 39176 15271 39177
spec 39172 38566 39178
subst 39162 39163 38999 39169 39179
refl 39158
law 39181
subst 39161 39157 38999 39180 39182
+ 39149 1
+ 17 38259
= 39184 39185
spec 5052 5144 5053
spec 39186 39152 39187
subst 39156 39158 39000 39183 39188
* 51 39147
* 17 39147
+ 39190 39191
* 51 39149
* 127 39149
+ 39193 39194
= 39195 1
+ 39147 39191
+ 39149 39194
= 39198 39184
= 39194 1
+ 69 25783
* 127 2054
+ 378 39202
= 39203 1
+ 15271 25783
+ 2056 39202
= 39206 38287
= 39202 1
* 15271 127
spec 15290 127 15295
* 378 142
= 39211 5119
refl 25788
law 39213
subst 39212 69 15271 15301 39214
= 1 39211
spec 15307 127 15308
subst 39216 25788 25783 39217 39214
subst 39208 25788 39209 39215 39218
subst 39208 39209 38566 39210 39219
refl 39205
law 39221
subst 39207 25783 38566 39220 39222
+ 1 39202
= 39203 39224
refl 39201
law 39226
subst 39225 69 15271 15301 39227
subst 39204 39205 39152 39223 39228
* 127 25
+ 378 268
= 39230 39231
spec 27441 5 27442
spec 39232 5144 39233
subst 39200 39201 39152 39229 39234
refl 39197
law 39236
subst 39199 39191 39152 39235 39237
+ 1 39194
= 39195 39239
= 39193 1
+ 766 38376
* 51 2054
+ 6113 39243
= 39244 1
+ 5 38376
+ 17 39243
= 39247 25
spec 56 5144 4018
refl 39246
law 39250
subst 39248 38376 5144 39249 39251
+ 1 39243
= 39244 39253
refl 39242
law 39255
subst 39254 766 5 25764 39256
subst 39245 39246 39147 39252 39257
spec 27845 5144 27846
subst 39241 39242 39147 39258 39259
refl 39192
law 39261
subst 39240 39190 39147 39260 39262
subst 39196 39197 39153 39238 39263
spec 39129 39147 39130
subst 39151 39192 39153 39264 39265
subst 39151 39153 39000 39189 39266
* 4136 4656
* 4166 38838
= 39269 37829
= 38838 1
* 4166 5
* 5202 17
= 39273 1
+ 766 163
+ 6113 161
= 39276 1
+ 5 163
+ 17 161
= 39279 25
refl 39278
law 39281
subst 39280 163 5144 15368 39282
+ 1 161
= 39276 39284
refl 39275
law 39286
subst 39285 766 5 25764 39287
subst 39277 39278 39147 39283 39288
spec 37849 5 37850
subst 39274 39275 39147 39289 39290
= 38838 5118
refl 4656
law 39293
subst 39292 313 4166 37359 39294
subst 39271 39272 39147 39291 39295
refl 39268
law 39297
subst 39270 4656 39147 39296 39298
* 1 38838
= 38989 39300
refl 38983
law 39302
subst 39301 183 4136 4162 39303
subst 38991 39268 39148 39299 39304
subst 38991 39148 39000 39267 39305
subst 38991 39000 38992 39146 39306
subst 38991 38992 6212 38997 39307
subst 38990 38983 6212 39308 39303
* 19000 1
= 39310 38864
= 1 38986
= 38986 1
* 542 313
* 39314 6212
* 549 591
* 39316 19000
* 1 19000
= 39317 39318
spec 15442 313 15443
refl 39315
law 39321
subst 39319 39314 6212 39320 39322
= 1 39317
* 39316 1
* 549 601
= 39325 39326
spec 15454 313 15455
spec 39327 6212 39328
subst 39324 39315 38984 39329 39322
subst 39313 39315 38805 39323 39330
refl 38984
law 39332
subst 39312 38984 38805 39331 39333
refl 38806
law 39335
subst 39311 38805 38984 39334 39336
subst 38988 6212 38983 39309 39337
* 38838 1
* 6784 39339
* 38989 1012
= 39340 39341
* 6830 59
* 598 1330
= 39343 39344
all 39345
* 5576 59
* 895 70
= 39347 39348
all 39349
all 39350
spec 384 183 4018
spec 39351 542 39352
spec 39346 4656 39353
spec 39342 38847 39354
subst 38982 38985 38806 39338 39355
refl 38868
law 39357
subst 38981 38868 38806 39356 39358
refl 38862
law 39360
subst 38980 38806 38868 39359 39361
subst 38867 38870 38853 38978 39362
+ 38859 1
= 38860 39364
refl 38858
law 39366
subst 39365 38804 38807 4018 39367
subst 38861 38862 38853 39363 39368
+ 38840 1
* 19001 39370
+ 38859 38956
= 39371 39372
* 38828 8
+ 38829 38962
= 39374 39375
all 39376
spec 74 6213 4018
spec 39377 38848 39378
spec 39373 1 39379
subst 38856 38858 38853 39369 39380
mp 38854 38855 39381
intro 39382
mp 38846 38850 39383
intro 39384
mp 38837 4018 39385
intro 39386
gen 39387
mp 38810 38826 39388
intro 39389
dne 39390
mp 38803 4018 39391
intro 39392
gen 39393
mp 38749 38794 39394
intro 39395
dne 39396
mp 38746 4018 39397
intro 39398
gen 39399
mp 408 4018 39400
intro 39401
dne 39402
intro 39403
intro 39404
intro 39405
intro 39406
gen 39407
gen 39408
gen 39409
gen 39410
mp 431 38736 39411
intro 39412
* 1050 69
= 39414 1
* 127 83
* 127 69
* 142 39417
= 39418 1
* 127 15713
* 161 163
= 1 39421
spec 15375 70 15381
refl 380
law 39424
subst 39422 380 39420 39423 39425
= 39418 1581
= 39417 1
= 1 25798
= 25798 1
subst 39430 25782 25776 25797 25802
subst 39429 15713 25776 39431 25801
* 17 64
= 39029 1
= 1 25774
spec 15292 5 15331
subst 39435 25773 39433 39436 25823
subst 39434 25773 11619 25824 39437
subst 39434 11619 15566 25819 39438
subst 39434 15566 25776 25818 39439
= 39417 268
refl 83
law 39442
subst 39441 59 64 15562 39443
subst 39428 39433 25776 39440 39444
subst 39428 25776 15713 39432 39445
refl 39416
law 39447
subst 39427 83 15713 39446 39448
subst 39419 39420 380 39426 39449
spec 15764 59 15765
subst 39415 39416 380 39450 39451
gen 39452
gen 39453
gen 39454
gen 39455
mp 385 39413 39456
intro 39457
* 17 2283
s 39459
= 1454 39460
imp 39461 89
all 39462
imp 39463 89
s 59
* 6 39465
= 39466 371
spec 39462 39465 4018
s 64
* 208 39469
* 1 21362
s 39471
= 39470 39472
* 6 5
s 39474
* 798 39475
= 39476 1
+ 21362 39471
+ 21362 39478
+ 21362 39479
+ 1 39480
+ 1 39481
+ 1 39482
+ 51 39483
+ 51 39484
* 208 21592
s 39486
* 6 21366
s 39488
= 1 39489
= 39489 1
+ 39484 51
+ 369 370
+ 369 39493
+ 369 39494
+ 5 39495
+ 5 39496
+ 5 39497
+ 51 39498
+ 39499 51
= 39500 1
+ 39483 51
+ 51 39502
+ 39498 51
+ 51 39504
= 39505 246
= 39504 1
+ 51 39482
+ 1 39508
spec 21386 39482 21388
+ 39482 51
+ 1 39511
+ 39497 51
+ 5 39513
= 39514 8
= 39513 1
+ 51 39481
+ 1 39517
spec 21386 39481 21388
+ 39481 51
+ 1 39520
+ 39496 51
+ 5 39522
= 39523 8
= 39522 1
+ 51 39480
+ 1 39526
spec 21386 39480 21388
+ 39480 51
+ 1 39529
+ 39495 51
+ 5 39531
= 39532 8
= 39531 1
+ 51 39479
+ 21362 39535
+ 369 246
+ 51 21404
= 39537 39538
+ 2283 8
+ 2283 1
+ 5 39541
= 39540 39542
all 39543
spec 34 21362 4018
spec 39544 51 39545
spec 39539 39479 39546
+ 39479 51
+ 21362 39548
+ 39494 51
+ 369 39550
= 39551 21404
= 39550 1
+ 51 39478
+ 21362 39554
spec 39539 39478 39546
+ 39478 51
+ 21362 39557
+ 39493 51
+ 369 39559
= 39560 21404
= 39559 1
+ 51 39471
+ 21362 39563
spec 39539 39471 39546
+ 39471 51
+ 21362 39566
+ 370 51
+ 369 39568
= 39569 21404
+ 370 1
+ 1 370
= 39571 39572
spec 15 39471 4018
spec 39573 51 39574
refl 39567
law 39576
subst 39570 39566 39563 39575 39577
+ 39493 1
+ 369 39571
= 39579 39580
+ 2283 5
+ 39582 1
= 39583 39540
all 39584
spec 23 21362 4018
spec 39585 39471 39586
spec 39581 51 39587
subst 39562 39567 39564 39578 39588
subst 39562 39564 39554 39565 39589
refl 39558
law 39591
subst 39561 39557 39554 39590 39592
+ 39494 1
+ 369 39579
= 39594 39595
spec 39585 39478 39586
spec 39596 51 39597
subst 39553 39558 39555 39593 39598
subst 39553 39555 39535 39556 39599
refl 39549
law 39601
subst 39552 39548 39535 39600 39602
+ 39495 1
+ 369 39594
= 39604 39605
spec 39585 39479 39586
spec 39606 51 39607
subst 39534 39549 39536 39603 39608
subst 39534 39536 39526 39547 39609
refl 39530
law 39611
subst 39533 39529 39526 39610 39612
+ 39496 1
+ 5 39604
= 39614 39615
spec 22 39480 21415
spec 39616 51 39617
subst 39525 39530 39527 39613 39618
subst 39525 39527 39517 39528 39619
refl 39521
law 39621
subst 39524 39520 39517 39620 39622
+ 39497 1
+ 5 39614
= 39624 39625
spec 22 39481 21415
spec 39626 51 39627
subst 39516 39521 39518 39623 39628
subst 39516 39518 39508 39519 39629
refl 39512
law 39631
subst 39515 39511 39508 39630 39632
+ 39498 1
+ 5 39624
= 39634 39635
spec 22 39482 21415
spec 39636 51 39637
subst 39507 39512 39509 39633 39638
subst 39507 39509 39484 39510 39639
refl 39503
law 39641
subst 39506 39502 39484 39640 39642
+ 39499 1
+ 51 39634
= 39644 39645
spec 21480 39483 21481
spec 39646 51 39647
subst 39501 39503 39485 39643 39648
s 39484
= 1 39500
+ 39484 0
s 39652
+ 39499 0
s 39654
= 39655 208
add0 39484
law 39657
refl 39653
law 39659
subst 39656 39652 39484 39658 39660
addS 39484 0
law 39662
subst 39501 39653 39650 39661 39663
refl 39492
law 39665
subst 39651 39492 39650 39664 39666
= 39489 208
= 39488 1
* 246 21370
* 3785 25648
= 39671 1
+ 1 39479
+ 21370 39673
+ 5 39494
+ 25648 39675
= 39676 1
+ 21369 39673
+ 51 39678
+ 21379 39675
+ 51 39680
= 39681 246
= 39680 1
+ 21368 39673
+ 1 39684
+ 21378 39675
+ 5 39686
= 39687 8
= 39686 1
+ 21362 39673
+ 1 39690
+ 369 39675
+ 5 39692
= 39693 8
+ 369 8
= 39695 21413
spec 39544 1 39545
spec 39696 39479 39697
refl 39691
law 39699
subst 39694 39690 39481 39698 39700
spec 21414 39673 21416
subst 39689 39691 39482 39701 39702
refl 39685
law 39704
subst 39688 39684 39482 39703 39705
spec 21425 39673 21426
subst 39683 39685 39483 39706 39707
refl 39679
law 39709
subst 39682 39678 39483 39708 39710
+ 51 21423
= 25650 39712
spec 21480 21369 21481
spec 39713 39673 39714
subst 39677 39679 39484 39711 39715
* 51 21370
* 1 21370
+ 39717 39718
* 51 25648
* 5 25648
+ 39720 39721
= 39722 1
+ 21370 39718
+ 25648 39721
= 39725 25650
= 39721 1
* 1 21369
+ 52 39728
* 5 21379
+ 5268 39730
= 39731 1
+ 1 39728
+ 5 39730
= 39734 8
= 39730 1
* 1 21368
+ 21362 39737
* 5 21378
+ 369 39739
= 39740 21404
* 5 8
+ 369 59
= 39742 39743
spec 73 1 5278
spec 39744 21362 39745
refl 39738
law 39747
subst 39741 39737 39478 39746 39748
spec 39744 21368 39745
subst 39736 39738 39479 39749 39750
refl 39733
law 39752
subst 39735 39728 39479 39751 39753
+ 1 39730
= 39731 39755
refl 39729
law 39757
subst 39756 52 1 5286 39758
subst 39732 39733 39673 39754 39759
spec 5293 21369 5294
subst 39727 39729 39673 39760 39761
refl 39724
law 39763
subst 39726 39718 39673 39762 39764
+ 1 39721
= 39722 39766
= 39720 1
* 51 21369
+ 7048 39769
* 51 21379
+ 7048 39771
= 39772 1
+ 51 39769
+ 51 39771
= 39775 246
= 39771 1
* 51 21368
+ 55 39778
* 51 21378
+ 766 39780
= 39781 1
+ 1 39778
+ 5 39780
= 39784 8
= 39780 1
* 51 21362
+ 55 39787
* 51 369
+ 766 39789
= 39790 1
+ 1 39787
+ 5 39789
= 39793 8
spec 56 21362 4018
refl 39792
law 39796
subst 39794 39787 21362 39795 39797
+ 1 39789
= 39790 39799
refl 39788
law 39801
subst 39800 55 1 5182 39802
subst 39791 39792 21368 39798 39803
spec 21572 1 21573
spec 21571 21362 39805
subst 39786 39788 21368 39804 39806
refl 39783
law 39808
subst 39785 39778 21368 39807 39809
+ 1 39780
= 39781 39811
refl 39779
law 39813
subst 39812 55 1 5182 39814
subst 39782 39783 21369 39810 39815
spec 21571 21368 39805
subst 39777 39779 21369 39816 39817
refl 39774
law 39819
subst 39776 39769 21369 39818 39820
+ 1 39771
= 39772 39822
refl 39770
law 39824
subst 39823 7048 51 7128 39825
subst 39773 39774 21370 39821 39826
spec 21568 21369 21574
subst 39768 39770 21370 39827 39828
refl 39719
law 39830
subst 39767 39717 21370 39829 39831
subst 39723 39724 39674 39765 39832
spec 5192 21370 21581
subst 39672 39719 39674 39833 39834
subst 39672 39674 39484 39716 39835
* 246 21592
* 3785 21366
= 39838 5190
refl 39837
law 39840
subst 39839 21592 21370 21597 39841
* 1 21366
= 39488 39843
refl 39486
law 39845
subst 39844 208 246 21520 39846
subst 39669 39837 39670 39842 39847
subst 39669 39670 39484 39836 39848
refl 39487
law 39850
subst 39668 39486 39484 39849 39851
subst 39491 39650 39492 39667 39852
subst 39491 39492 39485 39649 39853
subst 39490 39487 39485 39854 39851
* 21432 21382
+ 51 21378
* 21434 39857
= 39858 1
+ 1 39673
+ 51 39860
+ 21382 39861
+ 5 39675
+ 51 39863
+ 39857 39864
= 39865 1
+ 21368 39861
+ 51 39867
+ 21378 39864
+ 51 39869
= 39870 246
= 39869 1
+ 21362 39861
+ 1 39873
+ 369 39864
+ 5 39875
= 39876 8
= 39875 1
+ 21362 39860
+ 51 39879
+ 369 39863
+ 51 39881
= 39882 246
= 39881 1
spec 39696 39673 39697
subst 39884 39691 39482 39701 39885
refl 39880
law 39887
subst 39883 39879 39482 39886 39888
spec 39539 39860 39546
subst 39878 39880 39508 39889 39890
refl 39874
law 39892
subst 39877 39873 39508 39891 39893
spec 21414 39861 21416
subst 39872 39874 39509 39894 39895
subst 39872 39509 39484 39510 39896
refl 39868
law 39898
subst 39871 39867 39484 39897 39899
+ 39857 1
+ 51 21412
= 39901 39902
spec 21480 21368 21481
spec 39903 39861 39904
subst 39866 39868 39485 39900 39905
* 51 21382
* 246 21382
+ 39907 39908
* 51 39857
* 3785 39857
+ 39910 39911
= 39912 1
+ 21382 39908
+ 39857 39911
= 39915 39901
= 39911 1
+ 1 39478
+ 21382 39918
+ 5 39493
+ 39857 39920
= 39921 1
+ 21368 39918
+ 51 39923
+ 21378 39920
+ 51 39925
= 39926 246
= 39925 1
+ 21362 39918
+ 1 39929
+ 369 39920
+ 5 39931
= 39932 8
spec 39696 39478 39697
refl 39930
law 39935
subst 39933 39929 39673 39934 39936
spec 21414 39918 21416
subst 39928 39930 39860 39937 39938
refl 39924
law 39940
subst 39927 39923 39860 39939 39941
spec 39903 39918 39904
subst 39922 39924 39861 39942 39943
* 1 21382
+ 39907 39945
* 5 39857
+ 39910 39947
= 39948 1
+ 21382 39945
+ 39857 39947
= 39951 39901
= 39947 1
+ 52 39737
+ 5268 39739
= 39955 1
+ 1 39737
+ 5 39739
= 39958 8
refl 39957
law 39960
subst 39959 39737 39478 39746 39961
+ 1 39739
= 39955 39963
refl 39954
law 39965
subst 39964 52 1 5286 39966
subst 39956 39957 39918 39962 39967
spec 5293 21368 5294
subst 39953 39954 39918 39968 39969
refl 39950
law 39971
subst 39952 39945 39918 39970 39972
+ 1 39947
= 39948 39974
= 39910 1
+ 7048 39778
+ 7048 39780
= 39978 1
+ 51 39778
+ 51 39780
= 39981 246
refl 39980
law 39983
subst 39982 39778 21368 39807 39984
= 39978 39811
refl 39977
law 39987
subst 39986 7048 51 7128 39988
subst 39979 39980 21382 39985 39989
spec 21568 21368 21574
subst 39976 39977 21382 39990 39991
refl 39946
law 39993
subst 39975 39907 21382 39992 39994
subst 39949 39950 39919 39973 39995
spec 5192 21382 21581
subst 39917 39946 39919 39996 39997
subst 39917 39919 39861 39944 39998
refl 39914
law 40000
subst 39916 39908 39861 39999 40001
+ 1 39911
= 39912 40003
refl 39909
law 40005
subst 40004 39907 21382 39992 40006
subst 39913 39914 39862 40002 40007
spec 25630 21382 25631
subst 39859 39909 39862 40008 40009
subst 39859 39862 39485 39906 40010
* 208 1
s 40012
* 21432 40013
* 21434 39475
= 40015 25628
= 39475 1
s 21368
= 1 21392
+ 21368 0
s 40020
+ 21378 0
s 40022
= 40023 208
add0 21368
law 40025
refl 40021
law 40027
subst 40024 40020 21368 40026 40028
addS 21368 0
law 40030
subst 21395 40021 40018 40029 40031
refl 21390
law 40033
subst 40019 21390 40018 40032 40034
= 39475 208
= 39474 1
= 39474 64
refl 40012
law 40039
subst 40038 208 246 21520 40040
subst 40037 25602 21368 25618 40041
refl 40013
law 40043
subst 40036 40012 21368 40042 40044
subst 40017 40018 21390 40035 40045
subst 40017 21390 21382 21419 40046
refl 40014
law 40048
subst 40016 40013 21382 40047 40049
* 1 39475
= 39476 40051
* 17365 40013
refl 40053
law 40054
subst 40052 17365 21432 21525 40055
subst 39477 40014 39856 40050 40056
subst 39477 39856 39485 40011 40057
subst 39477 39485 39487 39855 40058
subst 39473 208 5 21365 40059
mp 39467 39468 40060
intro 40061
mp 39464 4018 40062
intro 40063
gen 40064
mp 211 32241 40065
intro 40066
dne 40067
intro 40068
gen 40069
mp 377 39458 40070
intro 40071
mp 207 21175 30763
intro 40073
gen 40074
mp 368 40072 40075
intro 40076
imp 346 89
all 40078
= 35185 17
imp 40080 89
all 40081
imp 40082 89
imp 40083 89
imp 646 40084
imp 40085 89
imp 40086 89
all 40087
imp 40088 89
spec 330 25586 4018
spec 40089 17 40090
imp 654 89
all 40092
imp 40093 89
spec 40092 1 4018
imp 35192 654
* 411 1
+ 40097 5
= 40098 542
imp 40099 89
all 40100
imp 40101 89
imp 40102 89
imp 5905 40103
imp 40104 89
imp 40105 5914
all 40106
= 339 549
imp 40108 89
all 40109
imp 40110 89
imp 40111 89
imp 337 40112
imp 40113 89
= 549 348
imp 40115 89
all 40116
imp 40117 89
imp 40118 89
imp 337 40119
imp 40120 89
imp 40114 40121
all 40122
all 40123
spec 359 127 4018
spec 40124 17 40125
spec 40107 5 40126
spec 40096 1 40127
mp 346 40128 4018
mp 355 40095 40129
intro 40130
mp 40094 4018 40131
intro 40132
gen 40133
mp 40079 40091 40134
intro 40135
dne 40136
gen 40137
gen 40138
gen 40139
mp 366 40077 40140
intro 40141
mp 345 4018 35315
intro 40143
dne 40144
mp 337 4018 40145
mp 343 4018 4018
intro 40147
intro 40148
mp 345 4018 40149
intro 40150
dne 40151
spec 494 1 4018
= 1 35328
subst 40154 339 142 4018 35336
subst 17619 339 348 35337 40155
mp 349 40153 40156
intro 40157
mp 496 4018 40158
intro 40159
gen 40160
mp 342 40152 40161
intro 40162
dne 40163
mp 352 40146 40164
intro 40165
intro 40166
gen 40167
gen 40168
gen 40169
gen 40170
mp 360 40142 40171
intro 40172
= 319 183
imp 40174 89
all 40175
imp 40176 89
imp 40177 89
imp 317 40178
imp 40179 89
imp 40180 89
all 40181
imp 40182 89
imp 329 40183
all 40184
= 32248 0
imp 40186 89
all 40187
imp 40188 89
imp 40189 89
imp 21041 40190
imp 40191 89
imp 40192 89
all 40193
imp 40194 89
ind 329
+ 58 0
= 40197 0
imp 40198 89
all 40199
imp 40200 89
imp 40201 89
imp 250 40202
imp 40203 89
spec 40193 0 4018
mp 250 4018 38751
+ 25584 0
= 40207 0
spec 40199 0 4018
* 6 0
+ 40210 0
= 40211 1
mul0 208
law 40213
add0 25584
law 40215
subst 40212 25584 0 40214 40216
mp 40208 40209 40217
intro 40218
mp 40201 40206 40219
intro 40220
mp 40204 40205 40221
intro 40222
mp 40195 40196 40223
+ 601 5
= 40225 313
imp 40226 89
all 40227
imp 40228 89
imp 40229 89
imp 3195 40230
imp 40231 89
imp 40232 89
all 40233
imp 40234 89
mp 323 4018 4018
intro 40236
intro 40237
mp 325 4018 40238
intro 40239
dne 40240
+ 5563 5
= 40242 591
imp 40243 89
all 40244
imp 40245 89
imp 40246 89
imp 1198 40247
imp 40248 89
imp 40249 89
all 40250
imp 40251 89
= 6 313
imp 40253 89
= 2234 591
imp 40255 89
all 40256
imp 40257 89
+ 601 183
= 40259 313
imp 40260 89
all 40261
imp 40262 89
imp 40263 89
imp 40258 40264
imp 40265 89
spec 40250 6 4018
imp 25464 17325
imp 6198 40268
spec 225 6 4018
spec 40269 313 40270
mp 3191 40271 4018
mp 40254 40272 4018
mp 40258 4018 40273
+ 318 6
= 40275 183
spec 40261 1 4018
+ 598 183
= 40278 1
s 319
s 35358
= 40281 208
refl 40280
law 40283
subst 40282 319 17 4018 40284
addS 318 5
law 40286
subst 40279 40280 183 40285 40287
mp 40276 40277 40288
intro 40289
mp 40263 40274 40290
intro 40291
mp 40266 40267 40292
intro 40293
mp 40252 4018 40294
intro 40295
+ 601 0
= 40297 313
imp 40298 89
all 40299
imp 40300 89
imp 40301 89
imp 30453 40302
imp 40303 89
spec 40250 0 4018
spec 250 127 4018
mp 30453 4018 40306
* 313 208
+ 40308 0
= 40309 183
spec 40299 208 4018
+ 35753 0
= 40312 1
+ 318 313
= 35598 1
+ 64 1
+ 64 183
= 40316 40317
subst 7262 6 313 4018 7264
subst 7975 313 6 40319 7977
+ 58 6
refl 40321
law 40322
subst 40318 6 313 40320 40323
subst 40315 40275 183 40288 40324
mulS 313 1
law 40326
add0 40308
law 40328
subst 40313 40308 40314 40327 40329
subst 40313 40314 183 40325 40330
mp 40310 40311 40331
intro 40332
mp 40301 40307 40333
intro 40334
mp 40304 40305 40335
intro 40336
mp 40252 4018 40337
intro 40338
mp 40254 40296 40339
intro 40340
dne 40341
mp 40252 4018 40342
intro 40343
gen 40344
mp 322 40241 40345
intro 40346
dne 40347
intro 40348
mp 325 4018 21064
intro 40350
dne 40351
mp 317 40349 40352
mp 40235 4018 40353
intro 40354
gen 40355
mp 328 4018 40356
intro 40357
dne 40358
intro 40359
gen 40360
mp 40185 40224 40361
gen 40362
mp 331 40173 40363
intro 40364
= 8 313
imp 40366 89
all 40367
imp 40368 89
imp 40369 298
imp 259 40370
all 40371
imp 40372 302
imp 40373 89
imp 40374 89
imp 259 40375
imp 40376 89
imp 40377 89
all 40378
imp 40379 89
imp 310 40380
all 40381
imp 1687 298
imp 259 40383
all 40384
imp 40385 215
imp 40386 89
imp 40387 89
imp 259 40388
imp 40389 89
imp 40390 89
all 40391
imp 40392 89
ind 310
imp 1687 7245
imp 259 40395
all 40396
imp 117 89
imp 40397 40398
imp 40399 89
imp 40400 89
imp 250 40401
imp 40402 89
spec 40391 208 4018
= 246 0
imp 40405 89
all 40406
imp 40407 89
spec 196 0 4018
spec 8790 1 8791
spec 8789 0 40410
mp 259 40411 4018
mp 1687 40412 4018
mp 40408 40409 40413
intro 40414
dne 40415
intro 40416
intro 40417
gen 40418
mp 40397 4018 40419
mp 117 40420 35167
intro 40421
mp 40400 40206 40422
intro 40423
mp 40403 40404 40424
intro 40425
mp 40393 40394 40426
= 8 591
imp 40428 89
all 40429
imp 40430 89
imp 40431 298
imp 259 40432
all 40433
imp 665 89
imp 40434 40435
imp 40436 89
imp 40437 89
imp 259 40438
imp 40439 89
imp 40440 89
all 40441
imp 40442 89
= 246 21254
imp 40444 89
all 40445
imp 40446 89
= 59 21295
imp 40448 89
all 40449
imp 40450 89
imp 40369 40451
imp 259 40452
all 40453
= 128 21254
imp 40455 89
all 40456
imp 40457 89
imp 40458 89
imp 40454 40459
imp 40460 89
imp 40461 89
imp 40447 40462
imp 40463 89
spec 40441 21342 4018
spec 266 1 4018
spec 265 6 40466
mp 259 40467 4018
spec 250 5 4018
mp 30783 40468 40469
mp 40447 4018 40470
imp 7262 89
spec 22247 183 22249
imp 393 446
imp 259 40474
spec 40475 1 4018
mp 259 40476 4018
spec 224 183 4201
mp 40369 40478 4018
mp 40472 40479 4018
mp 317 4134 40480
mp 294 40477 40481
mp 298 40473 40482
mp 40451 4018 40483
intro 40484
= 64 21254
spec 40449 5 4018
= 5118 21295
subst 755 1 183 4018 5438
* 1 313
= 318 40490
spec 66 183 4018
spec 40491 5 40492
subst 40488 183 1 40489 40493
mp 40486 40487 40494
intro 40495
mp 40451 4018 40496
intro 40497
mp 40472 40485 40498
intro 40499
dne 40500
intro 40501
intro 40502
gen 40503
mp 40454 4018 40504
= 8 21254
imp 40506 89
all 40507
imp 40508 89
spec 9412 1 9413
spec 21622 21342 40510
mp 136 40511 4018
spec 289 1 4018
spec 288 6 40513
mp 30783 40514 40469
mp 40509 40512 40515
mp 40458 40505 40516
intro 40517
mp 40461 40471 40518
intro 40519
mp 40464 40465 40520
intro 40521
intro 40522
mp 136 4018 4018
intro 40524
intro 40525
mp 303 4018 40526
intro 40527
dne 40528
mp 136 40523 40529
intro 40530
mp 301 4018 4018
intro 40532
intro 40533
mp 303 4018 40534
intro 40535
dne 40536
mp 301 40531 40537
intro 40538
mp 304 4018 4018
intro 40540
intro 40541
mp 306 4018 40542
intro 40543
dne 40544
mp 304 40539 40545
intro 40546
mp 306 4018 34583
intro 40548
dne 40549
mp 259 40547 40550
intro 40551
mp 307 40552 4018
mp 40443 4018 40553
intro 40554
gen 40555
mp 309 4018 40556
intro 40557
dne 40558
intro 40559
gen 40560
mp 40382 40427 40561
gen 40562
mp 312 40365 40563
intro 40564
+ 8491 1
= 40566 69
imp 40567 89
all 40568
imp 40569 89
= 25 8491
imp 40571 89
all 40572
imp 40573 89
= 128 16439
imp 40575 89
all 40576
imp 40577 89
+ 16439 1
= 40579 5
imp 40580 89
all 40581
imp 40582 89
imp 40583 136
imp 40578 40584
spec 21623 5268 21624
spec 40585 59 40586
= 5 5268
spec 35840 5268 35841
= 1 8491
refl 5268
law 40591
subst 40590 5268 5 25946 40592
mp 40588 40589 40593
mp 40574 40587 40594
= 40579 163
imp 40596 89
all 40597
imp 40598 89
imp 259 40599
imp 22874 40600
= 162 1579
imp 40602 89
all 40603
imp 40604 89
imp 123 40605
imp 26193 40606
all 40607
= 30079 163
imp 40609 89
all 40610
imp 40611 89
imp 123 40612
imp 30497 40613
all 40614
all 40615
spec 172 5 4018
spec 40616 5 40617
spec 40608 51 40618
spec 40601 1 40619
mp 22870 40620 22892
mp 259 40621 4018
mp 40570 40595 40622
intro 40623
gen 40624
gen 40625
mp 290 40565 40626
intro 40627
+ 4073 1
= 40629 4217
imp 40630 89
all 40631
imp 40632 89
= 5227 18
imp 40634 89
all 40635
imp 40636 89
imp 40637 21620
all 40638
spec 181 5 4018
spec 40639 1 40640
spec 179 51 40641
= 184 4217
imp 40643 89
all 40644
imp 40645 89
= 40629 183
imp 40647 89
all 40648
imp 40649 89
+ 4143 1
= 40651 313
imp 40652 89
all 40653
imp 40654 89
= 40651 5
imp 40656 89
all 40657
imp 40658 89
imp 6198 40659
imp 40655 40660
+ 5038 1
= 40662 17
imp 40663 89
all 40664
imp 40665 89
= 40662 5
imp 40667 89
all 40668
imp 40669 89
imp 123 40670
imp 40666 40671
all 40672
spec 140 4217 4018
spec 40673 6 40674
spec 40661 7155 40675
= 4217 6
imp 4226 40659
spec 125 4217 4018
spec 40678 6 40679
subst 4226 3785 6 8774 4222
mp 40677 40680 40681
mp 40650 40676 40682
= 7 4217
imp 40684 89
all 40685
imp 40686 89
imp 201 6198
imp 17455 40688
spec 7200 208 7201
spec 40689 7155 40690
mp 188 40691 4018
= 208 7155
imp 21504 201
spec 125 208 4018
spec 40694 7155 40695
subst 21505 7155 246 21474 21518
subst 21504 246 7155 40697 21520
mp 40693 40696 40698
mp 40687 40692 40699
mp 40646 40683 40700
mp 40633 40642 40701
intro 40702
gen 40703
gen 40704
mp 283 40628 40705
intro 40706
= 1581 378
imp 40708 89
all 40709
imp 40710 89
* 127 64
= 40712 69
spec 40709 64 4018
* 142 15271
= 40715 1
* 268 5
* 1579 17
= 40718 5118
refl 40717
law 40720
subst 40719 268 17 4018 40721
= 1 40718
spec 11248 5 15405
subst 40723 40717 40712 40724 40721
subst 40716 40717 69 40722 40725
mp 40713 40714 40726
intro 40727
mp 40711 4018 40728
intro 40729
gen 40730
mp 271 4018 40731
intro 40732
dne 40733
intro 40734
gen 40735
gen 40736
gen 40737
mp 280 40707 40738
intro 40739
+ 7048 1
= 40741 69
imp 40742 89
all 40743
imp 40744 89
= 246 7048
imp 40746 89
all 40747
imp 40748 89
= 40741 5
imp 40750 89
all 40751
imp 40752 89
imp 40753 259
imp 40749 40754
spec 8790 7048 8791
spec 40755 59 40756
= 51 7048
imp 4028 259
spec 125 51 4018
spec 40759 7048 40760
= 1 7048
subst 40762 7048 51 7128 17698
mp 40758 40761 40763
mp 40749 40757 40764
= 40741 163
imp 40766 89
all 40767
imp 40768 89
imp 259 40769
imp 523 40770
= 36030 1579
imp 40772 89
all 40773
imp 40774 89
imp 123 40775
imp 389 40776
all 40777
spec 36045 5 36046
spec 40778 51 40779
spec 40771 1 40780
mp 255 40781 4018
mp 259 40782 4018
mp 40745 40765 40783
intro 40784
intro 40785
gen 40786
gen 40787
mp 267 40740 40788
intro 40789
gen 30789
mp 251 40790 40791
intro 40792
imp 132 89
= 236 235
= 235 22658
imp 40796 2953
imp 2010 40797
= 22658 236
imp 40799 1919
imp 21620 40800
all 40801
spec 241 5 4018
spec 40802 17 40803
spec 40798 1 40804
imp 40435 393
spec 221 17 4018
spec 40806 5 40807
mp 40794 40808 4018
mp 405 40805 40809
* 127 6
= 1 40811
refl 235
law 40813
subst 40812 235 236 4018 40814
mp 40795 40810 40815
subst 843 5 17 40816 5113
mp 37 4018 40817
intro 40818
= 22658 235
imp 40820 5575
imp 147 40821
* 142 208
= 40823 236
imp 40824 30289
imp 9409 40825
all 40826
spec 241 17 4018
spec 40827 5 40828
spec 40822 1 40829
mp 132 40830 4018
mp 237 40831 4018
mp 37 4018 40832
intro 40833
mp 40794 40819 40834
intro 40835
dne 40836
intro 40837
gen 40838
gen 40839
gen 40840
mp 245 40793 40841
intro 40842
= 21342 0
= 142 143
= 1 26427
refl 4148
law 40847
subst 40846 4148 127 30032 40848
subst 40845 0 1 21200 40849
subst 4135 128 17 4018 40850
intro 40851
= 40316 0
= 27678 0
imp 40854 206
spec 233 64 4018
spec 40855 1 40856
+ 15271 5
= 40858 1
= 1 21254
mulS 1 5
law 40861
refl 21342
law 40863
subst 40860 21342 40316 40862 40864
subst 40859 21342 0 4018 40865
mp 40853 40857 40866
mp 206 40852 40867
intro 40868
+ 40811 21342
+ 40811 0
= 40870 40871
+ 1 21254
= 40873 7137
= 21254 0
imp 40874 40875
+ 1 21295
= 40877 13
= 21295 5
imp 40878 40879
all 40880
spec 46 21342 4018
spec 40881 0 40882
spec 40876 40811 40883
* 142 183
+ 40885 21254
= 40886 1
* 128 6
* 5168 183
= 40889 1
* 17 6
* 127 183
= 40892 1
+ 40885 0
= 1 40894
add0 40811
law 40896
refl 40871
law 40898
subst 40895 40871 40811 40897 40899
= 1 40885
refl 40811
law 40902
subst 40901 40811 40891 4018 40903
subst 40893 40811 40871 40900 40904
* 1 183
= 40889 40906
refl 40888
law 40908
subst 40907 128 17 4018 40909
subst 40890 40891 40871 40905 40910
+ 5144 127
+ 64 40912
+ 1 40913
= 1 40889
* 4139 3785
* 26012 4136
= 40917 1
+ 1 64
+ 40919 40912
+ 39003 1
+ 5 27678
= 40921 40922
spec 22 64 21415
spec 40923 40912 40924
* 1 3785
* 127 3785
+ 40926 40927
* 5 4136
* 142 4136
+ 40929 40930
= 40931 1
+ 40919 40927
+ 39003 40930
= 40934 40921
= 40930 1
+ 127 5144
spec 5042 5144 5043
+ 16439 163
+ 9792 161
= 40940 1
+ 127 163
+ 142 161
= 40943 143
refl 40942
law 40945
subst 40944 163 5144 15368 40946
= 40940 39284
refl 40939
law 40949
subst 40948 16439 127 16442 40950
subst 40941 40942 40937 40947 40951
* 142 246
+ 9792 1581
= 40953 40954
spec 39070 51 39071
spec 40955 5 40956
subst 40936 40939 40937 40952 40957
subst 40936 40937 40912 40938 40958
refl 40933
law 40960
subst 40935 40927 40912 40959 40961
+ 1 40930
= 40931 40963
= 40929 1
+ 52 64
+ 5268 15271
= 40967 28030
refl 40966
law 40969
subst 40968 52 1 5286 40970
spec 5293 5 5294
subst 40965 40966 40919 40971 40972
refl 40928
law 40974
subst 40964 40926 40919 40973 40975
subst 40932 40933 40920 40962 40976
* 26012 1
+ 59 1581
= 40978 40979
spec 79 127 36539
spec 40980 3785 40981
subst 40918 40928 40920 40977 40982
subst 40918 40920 40914 40925 40983
* 4139 6
* 26012 183
= 40986 40978
refl 40985
law 40988
subst 40987 6 3785 4239 40989
spec 5042 1 5043
subst 40907 128 4139 40991 40909
subst 40890 40985 40916 40990 40992
subst 40890 40916 40914 40984 40993
subst 40915 40888 40914 40994 40909
+ 40912 40919
+ 2054 142
+ 40997 39003
= 40998 1
+ 64 127
+ 1 41000
+ 5144 41001
+ 15271 142
+ 5 41003
+ 2054 41004
= 41005 1
+ 5144 41000
+ 1 41007
+ 2054 41003
+ 5 41009
= 41010 8
+ 2054 27678
+ 15271 38259
= 41012 41013
spec 39176 64 39177
spec 41014 127 41015
refl 41008
law 41017
subst 41011 41007 40913 41016 41018
spec 39176 1 39177
spec 38261 41000 41020
subst 41006 41008 40914 41019 41021
+ 127 40919
+ 5144 41023
+ 142 39003
+ 2054 41025
= 41026 38259
= 41025 1
+ 127 64
+ 1 41029
+ 142 15271
+ 5 41031
= 41032 8
spec 5042 64 5043
refl 41030
law 41035
subst 41033 41029 41000 41034 41036
spec 5209 64 36839
subst 41028 41030 41001 41037 41038
refl 41024
law 41040
subst 41027 41023 41001 41039 41041
+ 40997 1
+ 2054 143
= 41043 41044
+ 11243 5
+ 41046 1
= 41047 39173
all 41048
spec 23 5144 4018
spec 41049 127 41050
spec 41045 40919 41051
subst 40999 41024 41002 41042 41052
subst 40999 41002 40914 41022 41053
+ 40912 21342
+ 40997 21254
= 41056 41043
= 21254 1
= 21254 59
subst 41059 6 3785 4239 40864
subst 41058 40926 40919 40973 41060
refl 41055
law 41062
subst 41057 21342 40919 41061 41063
= 40886 40873
= 40885 1
= 40885 1581
subst 41067 6 3785 4239 40903
subst 41066 40927 40912 40959 41068
refl 40870
law 41070
subst 41065 40811 40912 41069 41071
subst 40887 41055 40996 41064 41072
subst 40887 40996 40914 41054 41073
subst 40887 40914 40888 40995 41074
subst 40887 40888 40871 40911 41075
mp 40872 40884 41076
mp 40844 40869 41077
mp 5575 4018 41078
intro 41079
gen 41080
mp 131 4018 41081
intro 41082
dne 41083
intro 41084
intro 41085
gen 41086
gen 41087
gen 41088
mp 242 40843 41089
intro 41090
+ 5 208
= 41092 0
imp 41093 7234
imp 232 41094
all 41095
= 7137 0
imp 41097 30744
ind 232
mp 41098 41099 30759
= 9 0
nz 8
law 41102
s 18
= 41104 1
+ 17 6
= 1 41106
addS 5 1
law 41108
refl 41092
law 41110
subst 41107 41092 9 41109 41111
subst 41105 41092 0 4018 41112
mp 41101 41103 41113
intro 41114
dne 41115
intro 41116
intro 41117
gen 41118
mp 41096 41100 41119
gen 41120
mp 234 41091 41121
intro 41122
spec 7200 1 7201
spec 17348 5 41124
mp 123 21002 4018
mp 202 41126 4018
mp 201 41125 41127
mp 219 41128 4018
mp 7178 7179 41129
intro 41130
dne 41131
intro 41132
intro 41133
gen 41134
gen 41135
mp 230 41123 41136
intro 41137
spec 26552 1 4018
+ 591 5
= 41140 1
= 1 148
refl 150
law 41143
subst 41142 150 17 4018 41144
subst 1359 17 150 41145 5585
= 41140 143
+ 51 4139
+ 127 208
+ 142 6
= 1 41150
= 41150 1
+ 142 3785
= 41153 1
+ 51 5168
= 41155 246
refl 5205
law 41157
subst 41156 128 4139 40991 41158
spec 5095 1 5101
subst 41154 5205 41148 41159 41160
= 41150 143
refl 41149
law 41163
subst 41162 208 246 21520 41164
subst 41152 5204 41148 41161 41165
subst 41151 41149 41148 41166 41164
+ 4166 1
+ 5202 5
= 41169 1
+ 5202 1
= 41171 5094
spec 21480 127 21481
spec 41172 1 41173
subst 41170 5205 41148 41159 41174
= 41140 13
refl 695
law 41177
subst 41176 313 4166 37359 41178
subst 41141 41168 41148 41175 41179
subst 41141 41148 41149 41167 41180
subst 41147 208 5 21365 41181
subst 41141 150 17 41146 41182
mp 3124 41139 41183
intro 41184
mp 26554 4018 41185
intro 41186
gen 41187
mp 211 25567 41188
intro 41189
dne 41190
mp 3127 4018 41191
intro 41192
= 127 128
subst 41194 0 1 21200 26319
subst 7258 25 5 4018 41195
mp 37 4018 41196
intro 41197
dne 41198
mp 3127 4018 41199
intro 41200
mp 207 41193 41201
intro 41202
dne 41203
mp 3127 4018 41204
intro 41205
gen 41206
mp 122 4018 41207
intro 41208
dne 41209
intro 41210
intro 41211
gen 41212
gen 41213
mp 226 41138 41214
intro 41215
imp 2297 25476
all 41217
imp 221 41218
all 41219
imp 112 89
imp 41221 1687
all 41222
ind 221
mp 112 4018 4103
intro 41225
dne 41226
intro 41227
gen 41228
mp 41223 41224 41229
spec 190 1 4018
spec 189 17 41231
spec 40806 1 4018
imp 665 30477
spec 190 17 4018
spec 41234 1 41235
mp 136 41236 4018
subst 7197 208 5 21365 41237
mp 3127 4018 41238
intro 41239
mp 302 41233 41240
mp 294 41232 41241
subst 40431 208 5 21365 41242
mp 22901 4018 41243
intro 41244
gen 41245
mp 211 25567 41246
intro 41247
dne 41248
mp 25476 4018 41249
intro 41250
spec 112 6 4018
subst 40369 0 1 21200 41252
mp 25476 4018 41253
intro 41254
mp 207 41251 41255
intro 41256
dne 41257
intro 41258
gen 41259
intro 41260
gen 41261
mp 41220 41230 41262
mp 222 41216 41263
intro 41264
imp 7234 89
= 6 208
imp 41267 89
all 41268
imp 41269 89
imp 41266 41270
imp 213 41271
all 41272
imp 30744 89
= 0 208
imp 41275 89
all 41276
imp 41277 89
imp 41274 41278
ind 213
mp 30744 4018 4058
intro 41281
dne 41282
intro 41283
mp 41279 41280 41284
= 208 208
spec 41268 1 4018
mp 41286 41287 25536
intro 41288
intro 41289
intro 41290
gen 41291
mp 41273 41285 41292
mp 214 41265 41293
intro 41294
mp 201 41125 4018
spec 125 1 4018
spec 124 5 41297
mp 755 41298 21130
mp 219 41296 41299
mp 7178 7179 41300
intro 41301
intro 41302
gen 41303
gen 41304
mp 205 41295 41305
intro 41306
= 41092 4227
+ 1 6
= 41309 7137
imp 41310 21240
+ 1 183
= 41312 13
= 183 5
imp 41313 41314
all 41315
spec 46 208 4018
spec 41316 0 41317
spec 41311 5 41318
= 41106 1
subst 38762 5 4227 26400 4018
+ 17 3785
= 41322 1
spec 5029 1 5035
subst 41323 21385 38759 38769 41324
= 41106 25
subst 41326 208 246 21520 41111
subst 41320 21384 38759 41325 41327
subst 41320 38759 7 38780 41328
subst 41320 7 4227 41321 41329
mp 41308 41319 41330
mp 7234 7236 41331
mp 89 4018 41332
intro 41333
gen 41334
mp 194 4018 41335
intro 41336
dne 41337
intro 41338
gen 41339
mp 197 41307 41340
intro 41341
spec 17453 1 4018
+ 313 5
= 41344 208
subst 843 5 25 26293 5113
= 41344 1
+ 51 42
s 25
= 1 5017
= 5017 1
+ 42 51
= 5023 1
+ 1 4136
spec 21386 17 21388
+ 1 4073
= 5037 8
refl 41356
law 41358
subst 41357 4073 4136 4142 41359
= 26094 5031
spec 22 17 21415
spec 41361 51 41362
subst 41353 41356 41354 41360 41363
subst 41353 41354 41348 41355 41364
s 42
= 1 5023
+ 42 0
s 41368
= 5061 208
add0 42
law 41371
refl 41369
law 41373
subst 41370 41368 42 41372 41374
addS 42 0
law 41376
subst 41353 41369 41366 41375 41377
refl 41352
law 41379
subst 41367 41352 41366 41378 41380
= 5017 208
refl 41349
law 41383
subst 41382 25 42 26038 41384
subst 41351 41366 41352 41381 41385
subst 41351 41352 41348 41365 41386
subst 41350 41349 41348 41387 41384
+ 4166 5
= 41389 1
= 5087 246
refl 5028
law 41392
subst 41391 25 42 26038 41393
= 41168 5205
spec 21480 17 21481
spec 41395 1 41396
subst 41390 5028 41348 41394 41397
= 41344 13
refl 184
law 41400
subst 41399 183 4136 4162 41401
subst 41347 38770 41348 41398 41402
subst 41347 41348 41349 41388 41403
subst 41345 25 5 41346 41404
mp 185 41343 41405
intro 41406
mp 17455 4018 41407
intro 41408
gen 41409
mp 122 4018 41410
intro 41411
dne 41412
intro 41413
gen 41414
gen 41415
mp 191 41342 41416
intro 41417
spec 145 1 4018
+ 128 5
= 41420 18
= 5227 128
= 5168 127
imp 41422 41423
= 26204 8
= 21721 5
imp 41425 41426
all 41427
spec 40 128 4018
spec 41428 17 41429
spec 41424 5 41430
+ 5168 17
= 41432 1
+ 1 2191
+ 148 5
= 1 41435
= 41435 1
+ 2143 5
= 41438 1
+ 5 4139
spec 32 127 36702
+ 17 5168
= 41442 25
refl 5031
law 41444
subst 41443 128 4139 40991 41445
spec 5050 1 5054
subst 41439 5031 41440 41446 41447
subst 41439 41440 41434 41441 41448
= 41435 13
refl 174
law 41451
subst 41450 150 2191 5077 41452
subst 41437 26094 41434 41449 41453
subst 41436 174 41434 41454 41452
+ 4139 5
+ 26012 17
= 41457 1
+ 1 150
+ 5 148
= 41460 8
refl 41459
law 41462
subst 41461 150 2191 5077 41463
+ 26012 1
= 41465 5208
spec 22 127 21415
spec 41466 5 41467
subst 41458 41459 41434 41464 41468
= 41432 42
refl 41420
law 41471
subst 41470 128 4139 40991 41472
subst 41433 41456 41434 41469 41473
subst 41433 41434 174 41455 41474
subst 41433 174 18 4018 41475
mp 41421 41431 41476
mp 129 41419 41477
intro 41478
mp 147 4018 41479
intro 41480
gen 41481
mp 177 4018 41482
intro 41483
dne 41484
intro 41485
gen 41486
gen 41487
gen 41488
mp 182 41418 41489
intro 41490
+ 1990 1
= 41492 161
imp 41493 89
all 41494
imp 41495 89
+ 12595 1
= 41497 1990
imp 41498 89
all 41499
imp 41500 89
+ 5144 1581
+ 1990 41502
= 41503 161
spec 41499 41502 4018
+ 2054 64
+ 12595 41506
= 41507 5157
= 1 26216
refl 505
law 41510
subst 41509 505 142 4018 41511
subst 2758 142 505 41512 15254
* 26216 5
+ 2054 41514
+ 12595 41515
* 26216 1
= 41516 41517
= 1 5168
refl 128
law 41520
subst 41519 128 17 4018 41521
subst 1359 17 128 41522 5585
= 41516 1
+ 5144 11243
+ 5148 41525
+ 64 41526
* 505 128
* 26216 5168
= 1 41529
= 41529 1
* 26019 4139
+ 17 542
* 41533 26012
= 41534 1
+ 64 5144
+ 5148 11243
+ 41536 41537
+ 15271 2054
+ 15430 22386
+ 41539 41540
= 41541 1
+ 5144 41537
+ 64 41543
+ 2054 41540
+ 15271 41545
= 41546 27678
+ 2054 21865
+ 15430 38259
= 41548 41549
spec 39176 5148 39177
spec 41550 11243 41551
refl 41544
law 41553
subst 41547 41543 41526 41552 41554
+ 41539 1
= 41556 41013
spec 27950 5144 27951
spec 41557 41537 41558
subst 41542 41544 41527 41555 41559
* 5 4139
* 394 4139
+ 41561 41562
* 17 26012
* 542 26012
+ 41564 41565
= 41566 1
+ 41536 41562
+ 41539 41565
= 41569 41556
= 41565 1
+ 1784 1990
+ 2013 12595
= 41573 1
+ 5148 1990
+ 15430 12595
= 41576 21865
refl 41575
law 41578
subst 41577 1990 11243 29505 41579
+ 1 12595
= 41573 41581
refl 41572
law 41583
subst 41582 1784 5148 21889 41584
subst 41574 41575 41537 41580 41585
* 542 8
+ 2013 3173
= 41587 41588
spec 32108 1 32109
spec 41589 127 41590
subst 41571 41572 41537 41586 41591
refl 41568
law 41593
subst 41570 41562 41537 41592 41594
+ 1 41565
= 41566 41596
= 41564 1
+ 59 5144
+ 69 2054
= 41600 39025
refl 41599
law 41602
subst 41601 59 64 15562 41603
spec 36483 1 36484
spec 72 127 41605
subst 41598 41599 41536 41604 41606
refl 41563
law 41608
subst 41597 41561 41536 41607 41609
subst 41567 41568 41538 41595 41610
* 41533 1
+ 70 3173
= 41612 41613
* 150 1
+ 268 59
= 41615 41616
all 41617
spec 80 5 4018
spec 41618 394 41619
spec 41614 4139 41620
subst 41535 41563 41538 41611 41621
subst 41535 41538 41527 41560 41622
* 26019 128
* 41533 5168
= 41625 41612
refl 41624
law 41627
subst 41626 128 4139 40991 41628
* 1 5168
= 41529 41630
spec 25041 5 25042
refl 41528
law 41633
subst 41631 505 26019 41632 41634
subst 41531 41624 41532 41629 41635
subst 41531 41532 41527 41623 41636
subst 41530 41528 41527 41637 41634
+ 5148 5144
+ 64 41639
+ 11243 41640
+ 15430 2054
+ 15271 41642
+ 22386 41643
= 41644 1
+ 11243 41639
+ 64 41646
+ 22386 41642
+ 15271 41648
= 41649 27678
= 41648 1
+ 11243 5144
+ 5148 41652
+ 22386 2054
+ 15430 41654
= 41655 21865
+ 22386 1
+ 1 22386
= 41657 41658
spec 15 11243 4018
spec 41659 5144 41660
refl 41653
law 41662
subst 41656 41652 41525 41661 41663
+ 22386 21865
+ 15430 41657
= 41665 41666
+ 22481 8
+ 22481 1
+ 5 41669
= 41668 41670
all 41671
spec 34 11243 4018
spec 41672 5148 41673
spec 41667 5144 41674
subst 41651 41653 41526 41664 41675
refl 41647
law 41677
subst 41650 41646 41526 41676 41678
+ 22386 27678
+ 15271 41657
= 41680 41681
spec 41672 64 41673
spec 41682 41639 41683
subst 41645 41647 41527 41679 41684
* 505 1
+ 5144 41686
+ 11243 41687
+ 22386 41515
= 41689 41657
= 41515 1
+ 64 5148
+ 5144 41692
+ 15271 15430
+ 2054 41694
= 41695 1
+ 5144 5148
+ 64 41697
+ 2054 15430
+ 15271 41699
= 41700 27678
spec 39026 5148 39027
refl 41698
law 41703
subst 41701 41697 41639 41702 41704
spec 41014 5148 41015
subst 41696 41698 41640 41705 41706
= 41515 38259
= 41514 1
* 26019 1
* 41533 5
= 41711 1
+ 59 1784
+ 69 2013
= 41714 1
+ 64 1784
+ 15271 2013
= 41717 27678
refl 41716
law 41719
subst 41718 1784 5148 21889 41720
= 41714 21893
refl 41713
law 41723
subst 41722 59 64 15562 41724
subst 41715 41716 41692 41721 41725
spec 41614 1 41620
subst 41712 41713 41692 41726 41727
= 41514 64
refl 41686
law 41730
subst 41729 505 26019 41632 41731
subst 41709 41710 41692 41728 41732
refl 41687
law 41734
subst 41708 41686 41692 41733 41735
subst 41691 41693 41640 41707 41736
refl 41688
law 41738
subst 41690 41687 41640 41737 41739
+ 1 41515
= 41516 41741
+ 1990 41687
refl 41743
law 41744
subst 41742 1990 11243 29505 41745
subst 41524 41688 41641 41740 41746
subst 41524 41641 41527 41685 41747
subst 41524 41527 41528 41638 41748
subst 41518 128 17 41523 41749
subst 41508 505 142 41513 41750
mp 41504 41505 41751
intro 41752
mp 41501 4018 41753
intro 41754
gen 41755
mp 131 4018 41756
intro 41757
dne 41758
mp 41496 4018 41759
intro 41760
gen 41761
mp 146 4018 41762
intro 41763
dne 41764
intro 41765
intro 41766
gen 41767
gen 41768
gen 41769
gen 41770
mp 173 41491 41771
intro 41772
+ 5003 1
= 41774 148
imp 41775 89
all 41776
imp 41777 89
+ 3936 1
= 41779 5003
imp 41780 89
all 41781
imp 41782 89
+ 5003 8
= 41784 148
spec 41781 8 4018
+ 3936 18
= 41787 4139
= 41787 26217
= 41787 1
+ 5 5127
+ 1 41791
+ 505 128
+ 26216 5168
= 1 41794
= 41794 1
+ 26019 4139
+ 41533 26012
= 41798 1
+ 1 5127
+ 5 41800
spec 32 5127 36702
+ 394 4139
+ 5 41803
+ 542 26012
+ 17 41805
= 41806 25
= 41805 1
+ 1 5003
+ 5 3936
= 41810 8
spec 25041 127 25042
refl 41809
law 41813
subst 41811 5003 5127 41812 41814
spec 27703 1 27704
spec 31409 127 41816
subst 41808 41809 41800 41815 41817
refl 41804
law 41819
subst 41807 41803 41800 41818 41820
+ 41533 1
= 41822 27698
spec 5052 394 5053
spec 41823 4139 41824
subst 41799 41804 41801 41821 41825
subst 41799 41801 41792 41802 41826
+ 26019 128
+ 41533 5168
= 41829 41822
refl 41828
law 41831
subst 41830 128 4139 40991 41832
+ 1 5168
= 41794 41834
refl 41793
law 41836
subst 41835 505 26019 41632 41837
subst 41796 41828 41797 41833 41838
subst 41796 41797 41792 41827 41839
subst 41795 41793 41792 41840 41837
+ 5127 13
+ 26469 26075
= 41843 1
+ 1 26019
+ 127 41845
+ 5 41533
+ 142 41847
= 41848 1
+ 127 26019
+ 1 41850
+ 142 41533
+ 5 41852
= 41853 8
+ 142 25
= 41855 5049
spec 5099 5 5100
spec 41856 394 41857
refl 41851
law 41859
subst 41854 41850 41791 41858 41860
spec 5209 26019 36839
subst 41849 41851 41792 41861 41862
+ 394 13
+ 127 41864
+ 542 26075
+ 142 41866
= 41867 143
= 41866 1
+ 1 505
+ 5 26216
= 41871 8
refl 41870
law 41873
subst 41872 505 26019 41632 41874
spec 31409 5 41816
subst 41869 41870 41845 41875 41876
refl 41865
law 41878
subst 41868 41864 41845 41877 41879
+ 26469 1
+ 142 11127
= 41881 41882
= 31863 5096
all 41884
spec 23 127 4018
spec 41885 394 41886
spec 41883 13 41887
subst 41844 41865 41846 41880 41888
subst 41844 41846 41792 41863 41889
+ 5127 8
+ 26469 18
= 41892 41881
refl 41891
law 41894
subst 41893 8 13 31828 41895
+ 1 18
= 41787 41897
refl 41784
law 41899
subst 41898 5003 5127 41812 41900
subst 41790 41891 41842 41896 41901
subst 41790 41842 41792 41890 41902
subst 41790 41792 41793 41841 41903
subst 41789 128 17 41523 41904
subst 41788 505 142 41513 41905
mp 41785 41786 41906
intro 41907
mp 41783 4018 41908
intro 41909
gen 41910
mp 131 4018 41911
intro 41912
dne 41913
mp 41778 4018 41914
intro 41915
gen 41916
mp 146 4018 41917
intro 41918
dne 41919
intro 41920
intro 41921
gen 41922
gen 41923
gen 41924
gen 41925
mp 160 41773 41926
intro 41927
= 5207 17
spec 30495 8 4018
+ 394 18
= 41931 1
= 41931 13
= 1 21721
subst 41934 5168 127 4018 34270
subst 3102 127 5168 41935 8469
+ 1 26012
+ 21721 5
= 1 41938
= 41938 1
+ 26114 5
= 41941 1
+ 5 5041
spec 32 142 36702
+ 17 505
= 41945 25
spec 5218 1 5219
refl 5208
law 41948
subst 41946 143 5041 41947 41949
+ 17 4392
= 26115 41951
spec 5052 142 5053
spec 41952 1 41953
subst 41942 5208 41943 41950 41954
subst 41942 41943 41937 41944 41955
= 41938 13
spec 5218 5 5219
refl 5227
law 41959
subst 41957 5168 26012 41958 41960
subst 41940 41465 41937 41956 41961
subst 41939 5227 41937 41962 41960
+ 142 13
+ 394 26075
= 41965 1
+ 5 21721
= 41967 8
refl 41834
law 41969
subst 41968 5168 26012 41958 41970
spec 31410 1 31411
spec 5098 5 41972
subst 41966 41834 41937 41971 41973
= 41931 4392
refl 5207
law 41976
subst 41975 8 13 31828 41977
subst 41932 41964 41937 41974 41978
subst 41932 41937 5227 41963 41979
subst 41933 5168 127 41936 41980
subst 41932 128 17 41523 41981
mp 41929 41930 41982
intro 41983
mp 30497 4018 41984
intro 41985
gen 41986
mp 131 4018 41987
intro 41988
dne 41989
mp 21620 4018 41990
intro 41991
gen 41992
mp 131 4018 41993
intro 41994
dne 41995
intro 41996
intro 41997
gen 41998
gen 41999
gen 42000
mp 141 41928 42001
intro 42002
= 4227 1
spec 121 0 4018
= 4146 1
subst 42006 5 1 4018 4231
mp 42004 42005 42007
intro 42008
intro 42009
gen 42010
gen 42011
mp 126 42003 42012
intro 42013
= 7155 208
spec 115 51 4018
subst 25688 208 246 21520 25536
subst 21506 246 208 42017 21474
mp 42015 42016 42018
intro 42019
gen 42020
mp 118 42014 42021
intro 42022
spec 110 1 4018
mp 3 42024 21775
intro 42025
gen 42026
mp 113 42023 42027
intro 42028
= 7137 1
spec 105 0 4018
mp 42030 42031 21510
intro 42032
gen 42033
mp 108 42029 42034
intro 42035
= 25579 0
spec 100 0 4018
mul0 1
law 42039
mp 42037 42038 42040
intro 42041
gen 42042
mp 103 42036 42043
intro 42044
spec 95 1 4018
mp 56 42046 5182
intro 42047
gen 42048
mp 98 42045 42049
intro 42050
spec 90 51 4018
mp 53 42052 5286
intro 42053
gen 42054
mp 93 42051 42055
intro 42056
* 69 208
* 17 236
= 42058 42059
imp 84 42060
all 42061
* 59 0
* 5 25579
= 42063 42064
ind 84
* 69 0
= 42067 1
= 23300 70
= 1 23308
refl 25579
law 42071
subst 42070 25579 0 42040 42072
refl 23308
law 42074
subst 42069 0 25579 42073 42075
= 1 23300
subst 42077 23308 0 25989 42075
subst 4040 23308 42064 42076 42078
mul0 59
law 42080
subst 42068 0 42064 42079 42081
mp 42065 42066 42082
* 378 6
= 42084 1
+ 82 69
+ 25777 378
= 42087 1
+ 83 69
+ 39417 378
= 42090 1
+ 59 5
* 17 42092
+ 69 17
* 127 42094
= 42095 268
= 1 40891
mulS 5 1
law 42098
refl 236
law 42100
subst 42097 236 42092 42099 42101
refl 42093
law 42103
subst 42096 42092 236 42102 42104
= 1 42095
* 127 1700
+ 39417 268
= 42107 42108
spec 27441 59 27442
spec 42109 5 42110
subst 42106 42093 42089 42111 42104
subst 42091 42093 42059 42105 42112
= 42087 38591
refl 42086
law 42115
subst 42114 82 83 4018 42116
subst 42088 42089 42059 42113 42117
mulS 69 1
law 42119
subst 42085 42086 42059 42118 42120
intro 42121
gen 42122
mp 42062 42083 42123
gen 42124
gen 42125
mp 87 42057 42126
intro 42127
* 2164 5
= 42129 1
* 1 18
* 5 2164
= 42132 1
+ 5118 64
+ 5144 15271
= 42135 1
+ 70 64
+ 163 15271
= 42138 29983
spec 66 1 4018
spec 65 5 42140
refl 42137
law 42142
subst 42139 64 59 42141 42143
= 42135 28030
spec 65 17 42140
refl 42134
law 42147
subst 42145 5118 70 42146 42148
subst 42136 42137 77 42144 42149
spec 5277 5 5279
subst 42133 42134 77 42150 42151
* 2164 1
* 1 2164
= 42153 42154
spec 66 18 4018
spec 42155 1 42156
subst 42130 42131 77 42152 42157
gen 42158
gen 42159
gen 42160
mp 81 42128 42161
intro 42162
* 17 41092
+ 69 235
= 42164 42165
imp 72 42166
all 42167
* 5 7137
+ 59 23308
= 42169 42170
ind 72
* 17 4227
= 42173 1
+ 59 0
+ 69 0
= 42176 1700
refl 42175
law 42178
subst 42177 0 23308 42078 42179
= 1 42176
add0 59
law 42182
subst 42181 42175 59 42183 42179
subst 17649 42175 42170 42180 42184
= 42173 70
refl 42169
law 42187
subst 42186 7137 1 21510 42188
subst 42174 59 42170 42185 42189
mp 42171 42172 42190
* 127 41106
= 42192 1
* 17 9
* 127 41104
= 42195 1
+ 68 17
* 127 18
+ 42198 127
= 42199 1
+ 71 17
+ 378 163
+ 42202 127
= 42203 1
+ 70 17
+ 69 42205
+ 163 127
+ 378 42207
= 42208 1878
mulS 17 1
law 42210
subst 40812 235 42205 42211 40814
refl 42206
law 42213
subst 42209 42205 235 42212 42214
+ 42202 1
+ 378 29983
= 42216 42217
+ 30274 1
+ 1050 8
= 42219 42220
all 42221
spec 23 69 4018
spec 42222 70 42223
spec 42218 17 42224
subst 42204 42206 42165 42215 42225
= 42199 4139
refl 42197
law 42228
subst 42227 68 71 4018 42229
subst 42200 42201 42165 42226 42230
mulS 17 8
law 42232
subst 42196 42197 42165 42231 42233
= 42192 268
refl 42164
law 42236
subst 42235 41092 9 41109 42237
subst 42193 42194 42165 42234 42238
intro 42239
gen 42240
mp 42168 42191 42241
gen 42242
gen 42243
mp 75 42163 42244
intro 42245
= 236 25586
imp 65 42247
all 42248
= 25579 48
ind 65
= 23308 1
subst 32450 48 0 32449 32452
subst 42252 0 48 42253 42040
mp 42250 42251 42254
= 40891 1
= 42094 1
= 1 6456
spec 62 1 4018
spec 61 5 42259
subst 42258 25586 28005 42260 28040
= 42094 42
refl 42092
law 42263
subst 42262 59 64 4018 42264
subst 42257 28005 25586 42261 42265
subst 42256 42092 25586 42266 42099
intro 42267
gen 42268
mp 42249 42255 42269
gen 42270
mp 67 42246 42271
intro 42272
* 6 208
+ 236 208
= 42274 42275
imp 61 42276
all 42277
+ 25579 0
= 25584 42279
ind 61
= 40210 1
+ 23308 0
= 1 42283
add0 25579
law 42285
refl 42279
law 42287
subst 42284 42279 25579 42286 42288
subst 4040 25579 42279 42289 42073
subst 42282 0 42279 42290 40214
mp 42280 42281 42291
* 183 6
= 42293 1
+ 1388 183
= 42295 1
+ 60 6
+ 69 5
+ 42298 183
= 42299 1
+ 60 5
s 42301
+ 42298 17
s 42303
= 42304 1
+ 42092 1
s 42306
+ 42094 5
s 42308
= 42309 1
+ 42092 208
+ 42094 6
= 42312 41309
refl 42311
law 42314
subst 42313 42092 236 42102 42315
= 1 42312
addS 42092 1
law 42318
subst 42317 42311 42307 42319 42315
subst 42310 42311 42275 42316 42320
= 42304 208
+ 42298 1
+ 1700 5
= 42323 42324
+ 475 1
+ 1878 5
= 42326 42327
all 42328
spec 29 59 4018
spec 42329 1 42330
spec 42325 5 42331
refl 42302
law 42333
subst 42322 42301 42306 42332 42334
subst 42305 42307 42275 42321 42335
addS 60 5
law 42337
subst 42300 42302 42275 42336 42338
= 42295 41312
subst 42340 58 60 4018 40323
subst 42296 42297 42275 42339 42341
mulS 6 1
law 42343
subst 42294 40321 42275 42342 42344
intro 42345
gen 42346
mp 42278 42292 42347
gen 42348
mp 63 42273 42349
intro 42350
* 51 208
= 42352 208
imp 56 42353
all 42354
* 51 0
= 42356 0
ind 56
mul0 51
law 42359
mp 42357 42358 42360
* 51 6
= 42362 1
+ 55 51
+ 766 51
= 42365 1
+ 55 0
s 42367
+ 766 0
s 42369
= 42370 1
s 55
= 767 208
refl 42372
law 42374
subst 42373 55 1 4018 42375
= 42370 208
add0 55
law 42378
refl 42368
law 42380
subst 42377 42367 55 42379 42381
subst 42371 42372 208 42376 42382
addS 55 0
law 42384
subst 42366 42368 208 42383 42385
mulS 51 1
law 42387
subst 42363 42364 208 42386 42388
intro 42389
gen 42390
mp 42355 42361 42391
mp 57 42351 42392
intro 42393
= 5268 1
+ 25579 1
+ 23308 5
= 42397 1
= 42397 13
refl 42396
law 42400
subst 42399 25579 0 42040 42401
subst 42398 2 1 21775 42402
mulS 1 0
law 42404
subst 42395 42396 1 42403 42405
gen 42406
mp 54 42394 42407
intro 42408
* 0 208
= 42410 0
imp 49 42411
all 42412
* 0 0
= 42414 0
ind 49
mul0 0
law 42417
mp 42415 42416 42418
* 0 6
= 42420 1
+ 48 0
+ 30225 0
= 42423 1
add0 48
law 42425
subst 42424 48 0 4018 42426
mulS 0 1
law 42428
subst 42421 42422 0 42427 42429
intro 42430
gen 42431
mp 42413 42419 42432
mp 50 42409 42433
intro 42434
= 128 25
imp 42436 5575
= 143 8
imp 42438 30289
all 42439
spec 40 17 4018
spec 42440 5 42441
spec 42437 1 42442
= 2191 1
spec 14 5 21473
subst 42444 13 8 42445 4018
subst 26300 42 8 42446 26038
mp 36 42443 42447
intro 42448
gen 42449
gen 42450
gen 42451
mp 47 42435 42452
intro 42453
+ 17 208
= 42455 41092
imp 42456 37
imp 38 42457
all 42458
= 4227 7137
imp 42460 119
ind 38
subst 42006 7137 1 21510 4018
subst 1920 4227 1 42463 26400
intro 42464
mp 42461 42462 42465
= 41349 9
inj 25 8
law 42468
= 5016 1
subst 42470 41092 9 41109 4018
= 1 5016
addS 17 1
law 42473
refl 42455
law 42475
subst 42472 42455 41349 42474 42476
subst 41351 42455 9 42471 42477
mp 42467 42469 42478
mp 36 4018 42479
intro 42480
intro 42481
gen 42482
mp 42459 42466 42483
gen 42484
gen 42485
mp 41 42454 42486
intro 42487
+ 127 18
= 42489 1
+ 2164 5
= 42491 1
+ 26075 1
= 2181 37082
spec 5052 17 5053
spec 42494 1 42495
= 42491 13
refl 19
law 42498
subst 42497 18 26075 26080 42499
subst 42492 42493 31 42496 42500
= 1 42491
+ 2164 1
= 42503 37081
spec 5229 5 5230
spec 42504 1 42505
subst 42502 19 20 42506 42499
subst 42490 19 31 42501 42507
gen 42508
gen 42509
gen 42510
mp 35 42488 42511
intro 42512
+ 17 13
+ 150 17
= 1 42515
spec 5229 1 5230
spec 5051 5 42517
refl 26
law 42519
subst 42516 26 42514 42518 42520
= 42489 128
refl 20
law 42523
subst 42522 8 13 31828 42524
subst 42490 42514 26 42521 42525
subst 42492 20 26 42526 42506
gen 42527
gen 42528
gen 42529
mp 30 42513 42530
intro 42531
+ 18 208
+ 17 41092
= 42533 42534
imp 21 42535
all 42536
+ 8 0
+ 5 7137
= 42538 42539
ind 21
+ 18 0
= 42542 1
= 18 25
= 1 4227
refl 7137
law 42546
subst 42545 7137 1 21510 42547
subst 42544 1 7137 42548 21780
add0 8
law 42550
subst 42543 8 42539 42549 42551
mp 42540 42541 42552
+ 2164 6
= 42554 1
s 19
s 42491
= 42557 1
s 20
s 42489
= 42560 1
+ 17 9
+ 127 41104
= 42563 128
refl 42562
law 42565
subst 42564 9 41092 41112 42566
= 1 42563
addS 17 8
law 42569
subst 42568 42562 42559 42570 42566
subst 42561 42562 42534 42567 42571
= 42557 208
refl 42556
law 42574
subst 42573 19 20 4018 42575
subst 42558 42559 42534 42572 42576
addS 18 1
law 42578
subst 42555 42556 42534 42577 42579
intro 42580
gen 42581
mp 42537 42553 42582
gen 42583
gen 42584
mp 24 42532 42585
intro 42586
= 41092 38754
imp 14 42588
all 42589
= 7137 2
ind 14
subst 42004 1 2 21778 21510
mp 42591 42592 42593
s 13
= 1 38757
spec 11 1 4018
spec 10 5 42597
subst 42596 38754 42595 42598 38785
= 41104 208
refl 9
law 42601
subst 42600 8 13 4018 42602
subst 41105 42595 38754 42599 42603
subst 41320 9 38754 42604 41109
intro 42605
gen 42606
mp 42590 42594 42607
gen 42608
mp 16 42587 42609
intro 42610
+ 6 208
s 41092
= 42612 42613
imp 10 42614
all 42615
+ 208 0
= 42617 21507
ind 10
+ 6 0
= 42620 1
subst 41267 1 7137 42548 25536
add0 208
law 42623
subst 42621 208 21507 42622 42624
mp 42618 42619 42625
+ 183 6
= 42627 1
s 7
s 38760
= 42630 1
s 9
s 41104
= 42633 208
refl 42632
law 42635
subst 42634 9 41092 41112 42636
= 42630 208
refl 42629
law 42639
subst 42638 7 9 4018 42640
subst 42631 42632 42613 42637 42641
addS 6 1
law 42643
subst 42628 42629 42613 42642 42644
intro 42645
gen 42646
mp 42616 42626 42647
gen 42648
mp 12 42611 42649
intro 42650
+ 0 208
= 42652 208
imp 3 42653
all 42654
= 28426 0
ind 3
mp 42656 42657 28428
+ 0 6
= 42659 1
s 2
s 21773
= 42662 208
refl 42661
law 42664
subst 42663 2 1 4018 42665
addS 0 1
law 42667
subst 42660 42661 208 42666 42668
intro 42669
gen 42670
mp 42655 42658 42671
mp 4 42651 42672"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((Nat.succ 0) + n1) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + (n0 * n3)) = (n1 + (n0 * n4))) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((Nat.succ 0) + n1) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((n0 * n3) = (Nat.succ n2)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False)))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n2 + (n0 * n3)) = (n1 + (n0 * n4))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → ((∃ n3 : Nat, ((n0 * n3) = (Nat.succ n2))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))))))))))))) :=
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
